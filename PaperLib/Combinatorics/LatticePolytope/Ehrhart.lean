module

public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ehrhart Theory for Lattice Polytopes and Bounded Subsets

This module develops general Layer 3 Ehrhart theory for bounded subsets and lattice polytopes
$P \subseteq \mathbb{R}^\iota$ indexed by a finite coordinate type $\iota$. It provides the
integer-dilation lattice-point set $L_q(P) = qP \cap \mathbb{Z}^\iota$, its cardinality
$\mathrm{ehr}_P(q)$, affine dimension $\dim_{\mathrm{aff}}(P)$, Cartesian products, reindexing,
unimodular affine equivalences, constant-integer coordinate extensions, the formal Ehrhart power
series $\mathrm{Ehr}_P(t)$, the intrinsic $h^*$-polynomial $h^*(P; t)$, rationality and
polynomiality equivalences, convergent power-series evaluation for $|x| < 1$, the universal
polynomial Ehrhart reciprocity identity, and the exact bridge to Stanley's order polytope Ehrhart
theory in `PaperLib.Combinatorics.OrderPolytope.Ehrhart`.

## Main declarations

- `LatticePolytope.latticeSet`, `LatticePolytope.ehrCount`: integer lattice points in the $q$-th
  dilation of $P \subseteq \mathbb{R}^\iota$ and their cardinality, with finiteness for bounded
  sets, dilation scaling, and exact identification with `Order.orderPolytopeLatticeCount`.
- `LatticePolytope.prodPolytope`, `LatticePolytope.reindexPolytope`,
  `LatticePolytope.constCoordPolytope`: Cartesian product in $\mathbb{R}^{\iota \oplus \kappa}$,
  coordinate reindexing, and constant-integer coordinate extension, with lattice-count and
  affine-dimension formulas.
- `LatticePolytope.affineDim`: affine dimension
  $\dim_{\mathbb{R}}(\mathrm{vectorSpan}_{\mathbb{R}}(P))$,
  bounded by $|\iota|$, equal to $|\iota|$ when $P$ has nonempty interior (in particular for
  `Order.orderPolytope`), additive on products, and invariant under positive dilations and affine
  equivalences.
- `LatticePolytope.IsUnimodularAffineEquiv`: affine equivalences preserving the integer lattice in
  both directions, preserving `ehrCount` and `affineDim`.
- `LatticePolytope.ehrhartSeries`, `LatticePolytope.hStarPolyAt`, `LatticePolytope.hStarPoly`,
  `LatticePolytope.HasEhrhartRationalSeries`: the formal Ehrhart series, intrinsic $h^*$-polynomial,
  rationality predicate, equivalence with polynomiality of degree $\le \dim_{\mathrm{aff}}(P)$,
  closure under order polytopes, products, dilations, unimodular equivalences, and constant-integer
  extensions.
- `LatticePolytope.hasSum_ehrCount_mul_pow`, `LatticePolytope.tsum_ehrCount_mul_pow`: analytic
  evaluation $\sum_{q=0}^{\infty} \mathrm{ehr}_P(q)\, x^q = h^*(P; x)/(1 - x)^{d + 1}$ for
  $|x| < 1$.
- `LatticePolytope.one_sub_X_pow_mul_neg_eval_series`,
  `LatticePolytope.ehrhartReciprocity_poly`: algebraic Ehrhart–Macdonald reciprocity relating the
  negative-integer evaluations $-p(-q)$ of a degree-$\le d$ Ehrhart polynomial to the reflected
  $h^*$-polynomial $(-1)^{d+1} X \cdot h^{\mathrm{rev}, d}(X)$.

## References

* Abdulrahman Alajmi, Sayok Chakravarty, Zachary Kaplan, Jenya Soprunova, *Lattice Size in
  Higher Dimension*, arXiv:2209.00712 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Polynomial

namespace LatticePolytope

/-! ### Integer lattice points and Ehrhart counts -/

section LatticePoints

/-- Canonical inclusion of integer vectors $\mathbb{Z}^\iota$ into $\mathbb{R}^\iota$. -/
def intCast {ι : Type*} (z : ι → ℤ) : ι → ℝ := fun i ↦ (z i : ℝ)

/-- Definitional characterization of `LatticePolytope.intCast`. -/
theorem intCast_def {ι : Type*} (z : ι → ℤ) : intCast z = fun i ↦ (z i : ℝ) := rfl

@[simp, grind =] lemma intCast_apply {ι : Type*} (z : ι → ℤ) (i : ι) :
    intCast z i = (z i : ℝ) := rfl

/-- The inclusion `LatticePolytope.intCast` is injective. -/
theorem intCast_injective {ι : Type*} : Function.Injective (intCast (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

@[simp] lemma intCast_zero {ι : Type*} : intCast (0 : ι → ℤ) = 0 := by funext i; simp [intCast]

@[simp] lemma intCast_add {ι : Type*} (z w : ι → ℤ) :
    intCast (z + w) = intCast z + intCast w := by funext i; simp [intCast]

@[simp] lemma intCast_sub {ι : Type*} (z w : ι → ℤ) :
    intCast (z - w) = intCast z - intCast w := by funext i; simp [intCast]

lemma intCast_smul_nat {ι : Type*} (k : ℕ) (z : ι → ℤ) :
    intCast (k • z) = (k : ℝ) • intCast z := by funext i; simp [intCast]

/-- The set of integer lattice points in the $q$-th dilation $qP$ of $P \subseteq \mathbb{R}^\iota$.
-/
def latticeSet {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) : Set (ι → ℤ) :=
  {z : ι → ℤ | (fun i ↦ (z i : ℝ)) ∈ (q : ℝ) • P}

/-- Definitional characterization of `LatticePolytope.latticeSet`. -/
theorem latticeSet_def {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    latticeSet P q = {z : ι → ℤ | (fun i ↦ (z i : ℝ)) ∈ (q : ℝ) • P} := rfl

@[simp, grind =] lemma mem_latticeSet {ι : Type*} {P : Set (ι → ℝ)} {q : ℕ} {z : ι → ℤ} :
    z ∈ latticeSet P q ↔ (fun i ↦ (z i : ℝ)) ∈ (q : ℝ) • P := Iff.rfl

/-- For a nonempty set $P \subseteq \mathbb{R}^\iota$, the $0$-th dilation contains only the zero
lattice vector. -/
theorem latticeSet_zero_of_nonempty {ι : Type*} {P : Set (ι → ℝ)} (hP : P.Nonempty) :
    latticeSet P 0 = {0} := by
  ext z
  simp only [mem_latticeSet, Nat.cast_zero, Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, h0⟩ ↦ funext fun i ↦ Int.cast_eq_zero.mp (congrFun h0 i).symm, ?_⟩
  rintro rfl
  rcases hP with ⟨x, hx⟩
  exact ⟨x, hx, by funext i; simp⟩

/-- Every integer dilation of a bounded subset of $\mathbb{R}^\iota$ ($\iota$ finite) contains
finitely many integer lattice points. -/
theorem finite_latticeSet_of_isBounded {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (q : ℕ) : (latticeSet P q).Finite := by
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP
  let M : ℤ := ⌈max R 0 * (q : ℝ)⌉ + 1
  refine (Set.Finite.pi fun _ : ι ↦ Set.finite_Icc (-M) M).subset fun z hz i _ ↦ ?_
  rcases hz with ⟨x, hx, hqx⟩
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hzi : |(z i : ℝ)| ≤ (q : ℝ) * max R 0 := by
    rw [show (z i : ℝ) = (q : ℝ) * x i from (congrFun hqx i).symm, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm x i).trans (hxR.trans (le_max_left R 0))) (Nat.cast_nonneg q)
  have hM : (q : ℝ) * max R 0 ≤ (M : ℝ) := by
    have hceil : max R 0 * (q : ℝ) ≤ (⌈max R 0 * (q : ℝ)⌉ : ℝ) := Int.le_ceil _
    have hMcast : (M : ℝ) = (⌈max R 0 * (q : ℝ)⌉ : ℝ) + 1 := by simp [M]
    linarith
  have habs := abs_le.mp (hzi.trans hM)
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

/-- Dilating $P$ by a natural scalar $k$ multiplies the Ehrhart dilation parameter by $k$. -/
theorem latticeSet_smul {ι : Type*} (P : Set (ι → ℝ)) (k q : ℕ) :
    latticeSet ((k : ℝ) • P) q = latticeSet P (k * q) := by
  ext z
  simp only [mem_latticeSet, Nat.cast_mul, mul_comm (k : ℝ) (q : ℝ), smul_smul]

/-- The Ehrhart lattice-point count $|qP \cap \mathbb{Z}^\iota|$ of $P \subseteq \mathbb{R}^\iota$.
-/
noncomputable def ehrCount {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) : ℕ :=
  Set.ncard (latticeSet P q)

/-- Definitional characterization of `LatticePolytope.ehrCount`. -/
theorem ehrCount_def {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    ehrCount P q = Set.ncard (latticeSet P q) := rfl

/-- Any nonempty subset $P \subseteq \mathbb{R}^\iota$ satisfies $\mathrm{ehr}_P(0) = 1$. -/
theorem ehrCount_zero {ι : Type*} {P : Set (ι → ℝ)} (hP : P.Nonempty) :
    ehrCount P 0 = 1 := by
  rw [ehrCount_def, latticeSet_zero_of_nonempty hP, Set.ncard_singleton]

/-- Dilation scaling of `LatticePolytope.ehrCount`: $\mathrm{ehr}_{kP}(q) = \mathrm{ehr}_P(kq)$. -/
theorem ehrCount_smul {ι : Type*} (P : Set (ι → ℝ)) (k q : ℕ) :
    ehrCount ((k : ℝ) • P) q = ehrCount P (k * q) := by
  rw [ehrCount_def, latticeSet_smul, ehrCount_def]

/-- Exact bridge to order polytopes: `LatticePolytope.ehrCount (Order.orderPolytope P) q` coincides
with `Order.orderPolytopeLatticeCount P q`. -/
theorem ehrCount_orderPolytope (P : Type*) [LE P] (q : ℕ) :
    ehrCount (Order.orderPolytope P) q = Order.orderPolytopeLatticeCount P q := by
  have hset : latticeSet (Order.orderPolytope P) q = Order.orderPolytopeLatticeSet P q :=
    Set.ext fun _ ↦ (Order.mem_orderPolytopeLatticeSet_iff_mem_smul (P := P)).symm
  rw [ehrCount_def, hset, ← Nat.card_coe_set_eq, Order.orderPolytopeLatticeCount_def]

end LatticePoints

/-! ### Polytope constructions and invariances -/

section Constructions

/-- The Cartesian product of $P \subseteq \mathbb{R}^\iota$ and $Q \subseteq \mathbb{R}^\kappa$
embedded in $\mathbb{R}^{\iota \oplus \kappa}$. -/
def prodPolytope {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) : Set (ι ⊕ κ → ℝ) :=
  {x | x ∘ Sum.inl ∈ P ∧ x ∘ Sum.inr ∈ Q}

/-- Definitional characterization of `LatticePolytope.prodPolytope`. -/
theorem prodPolytope_def {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    prodPolytope P Q = {x | x ∘ Sum.inl ∈ P ∧ x ∘ Sum.inr ∈ Q} := rfl

@[simp, grind =] lemma mem_prodPolytope {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    {x : ι ⊕ κ → ℝ} : x ∈ prodPolytope P Q ↔ x ∘ Sum.inl ∈ P ∧ x ∘ Sum.inr ∈ Q := Iff.rfl

/-- The Cartesian product of two nonempty sets is nonempty. -/
theorem prodPolytope_nonempty {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : P.Nonempty) (hQ : Q.Nonempty) : (prodPolytope P Q).Nonempty := by
  rcases hP with ⟨x, hx⟩; rcases hQ with ⟨y, hy⟩
  exact ⟨Sum.elim x y, hx, hy⟩

/-- The Cartesian product of two bounded sets is bounded. -/
theorem isBounded_prodPolytope {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : Bornology.IsBounded P) (hQ : Bornology.IsBounded Q) :
    Bornology.IsBounded (prodPolytope P Q) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP
  obtain ⟨R₂, hR₂⟩ := (Metric.isBounded_iff_subset_closedBall (0 : κ → ℝ)).mp hQ
  refine (Metric.isBounded_iff_subset_closedBall (0 : ι ⊕ κ → ℝ)).mpr ⟨max (max R₁ R₂) 0, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  rintro (i | j)
  · have h1 : ‖x ∘ Sum.inl‖ ≤ R₁ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR₁ hx.1
    exact (norm_le_pi_norm (x ∘ Sum.inl) i).trans
      (h1.trans ((le_max_left R₁ R₂).trans (le_max_left _ _)))
  · have h2 : ‖x ∘ Sum.inr‖ ≤ R₂ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR₂ hx.2
    exact (norm_le_pi_norm (x ∘ Sum.inr) j).trans
      (h2.trans ((le_max_right R₁ R₂).trans (le_max_left _ _)))

/-- The Cartesian product of two convex sets is convex. -/
theorem convex_prodPolytope {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : Convex ℝ P) (hQ : Convex ℝ Q) : Convex ℝ (prodPolytope P Q) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨hP hx.1 hy.1 ha hb hab, hQ hx.2 hy.2 ha hb hab⟩

/-- Scalar multiplication distributes over `LatticePolytope.prodPolytope`. -/
theorem smul_prodPolytope {ι κ : Type*} (c : ℝ) (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    c • prodPolytope P Q = prodPolytope (c • P) (c • Q) := by
  ext x
  simp only [Set.mem_smul_set, mem_prodPolytope]
  refine ⟨fun ⟨z, ⟨hz₁, hz₂⟩, hcz⟩ ↦
      ⟨⟨z ∘ Sum.inl, hz₁, by funext i; exact congrFun hcz (Sum.inl i)⟩,
       ⟨z ∘ Sum.inr, hz₂, by funext j; exact congrFun hcz (Sum.inr j)⟩⟩,
    fun ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩ ↦
      ⟨Sum.elim u v, ⟨hu, hv⟩, funext fun t ↦ by
        cases t with
        | inl i => exact congrFun hcu i
        | inr j => exact congrFun hcv j⟩⟩

/-- `LatticePolytope.prodPolytope` commutes with `convexHull ℝ`. -/
theorem prodPolytope_convexHull {ι κ : Type*} (S : Set (ι → ℝ)) (T : Set (κ → ℝ)) :
    prodPolytope (convexHull ℝ S) (convexHull ℝ T) = convexHull ℝ (prodPolytope S T) := by
  let e : (ι ⊕ κ → ℝ) ≃ₗ[ℝ] (ι → ℝ) × (κ → ℝ) := LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ
  have hpre : ∀ (A : Set (ι → ℝ)) (B : Set (κ → ℝ)),
      prodPolytope A B = e.symm.toLinearMap '' (A ×ˢ B) := by
    intro A B
    ext x
    refine ⟨fun hx ↦ ⟨(x ∘ Sum.inl, x ∘ Sum.inr), hx, funext fun t ↦ by cases t <;> rfl⟩,
      fun ⟨⟨_, _⟩, ⟨ha, hb⟩, h⟩ ↦ h ▸ ⟨ha, hb⟩⟩
  rw [hpre S T, hpre (convexHull ℝ S) (convexHull ℝ T), ← convexHull_prod,
    e.symm.toLinearMap.image_convexHull]

/-- Multiplicativity of `LatticePolytope.ehrCount` on Cartesian products of bounded sets. -/
theorem ehrCount_prodPolytope {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : Bornology.IsBounded P) (hQ : Bornology.IsBounded Q) (q : ℕ) :
    ehrCount (prodPolytope P Q) q = ehrCount P q * ehrCount Q q := by
  have heq : latticeSet (prodPolytope P Q) q ≃ latticeSet P q × latticeSet Q q :=
    { toFun := fun z ↦
        ⟨⟨z.val ∘ Sum.inl, by
            have hz := z.property
            rw [mem_latticeSet, smul_prodPolytope, mem_prodPolytope] at hz
            exact hz.1⟩,
          ⟨z.val ∘ Sum.inr, by
            have hz := z.property
            rw [mem_latticeSet, smul_prodPolytope, mem_prodPolytope] at hz
            exact hz.2⟩⟩
      invFun := fun p ↦
        ⟨Sum.elim p.1.val p.2.val, by
          rw [mem_latticeSet, smul_prodPolytope, mem_prodPolytope]
          exact ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun z ↦ by ext t; cases t <;> rfl
      right_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; ext i <;> rfl }
  have := finite_latticeSet_of_isBounded hP q
  have := finite_latticeSet_of_isBounded hQ q
  rw [ehrCount_def, ehrCount_def, ehrCount_def,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr heq, Nat.card_prod]

/-- The indexed Cartesian product $\prod_{a \in \alpha} P_a \subseteq \mathbb{R}^{\Sigma_a \iota_a}$
of a family $P : (a : \alpha) \to \mathrm{Set}(\mathbb{R}^{\iota_a})$. -/
def piPolytope {α : Type*} {ι : α → Type*} (P : ∀ a, Set (ι a → ℝ)) : Set ((Σ a, ι a) → ℝ) :=
  {x | ∀ a, (fun i ↦ x ⟨a, i⟩) ∈ P a}

/-- Definitional characterization of `LatticePolytope.piPolytope`. -/
theorem piPolytope_def {α : Type*} {ι : α → Type*} (P : ∀ a, Set (ι a → ℝ)) :
    piPolytope P = {x | ∀ a, (fun i ↦ x ⟨a, i⟩) ∈ P a} := rfl

@[simp, grind =] lemma mem_piPolytope {α : Type*} {ι : α → Type*} {P : ∀ a, Set (ι a → ℝ)}
    {x : (Σ a, ι a) → ℝ} : x ∈ piPolytope P ↔ ∀ a, (fun i ↦ x ⟨a, i⟩) ∈ P a := Iff.rfl

/-- Scalar multiplication distributes over `LatticePolytope.piPolytope`. -/
theorem smul_piPolytope {α : Type*} {ι : α → Type*} (c : ℝ) (P : ∀ a, Set (ι a → ℝ)) :
    c • piPolytope P = piPolytope (fun a ↦ c • P a) := by
  ext x
  simp only [Set.mem_smul_set, mem_piPolytope]
  refine ⟨fun ⟨z, hz, hcz⟩ a ↦ ⟨fun i ↦ z ⟨a, i⟩, hz a, funext fun i ↦ congrFun hcz ⟨a, i⟩⟩,
    fun hx ↦ ?_⟩
  choose u hu hcu using hx
  exact ⟨fun p ↦ u p.1 p.2, fun a ↦ hu a, funext fun p ↦ congrFun (hcu p.1) p.2⟩

/-- Multiplicativity of `LatticePolytope.ehrCount` on finite indexed Cartesian products of bounded
sets. -/
theorem ehrCount_piPolytope {α : Type*} [Fintype α] {ι : α → Type*} [∀ a, Finite (ι a)]
    {P : ∀ a, Set (ι a → ℝ)} (hP : ∀ a, Bornology.IsBounded (P a)) (q : ℕ) :
    ehrCount (piPolytope P) q = ∏ a, ehrCount (P a) q := by
  have heq : latticeSet (piPolytope P) q ≃ ∀ a, latticeSet (P a) q :=
    { toFun := fun z a ↦
        ⟨fun i ↦ z.val ⟨a, i⟩, by
          have hz := z.property
          rw [mem_latticeSet, smul_piPolytope, mem_piPolytope] at hz
          exact hz a⟩
      invFun := fun f ↦
        ⟨fun p ↦ (f p.1).val p.2, by
          rw [mem_latticeSet, smul_piPolytope, mem_piPolytope]
          exact fun a ↦ (f a).property⟩
      left_inv := fun z ↦ by ext ⟨a, i⟩; rfl
      right_inv := fun f ↦ by ext a i; rfl }
  have : ∀ a, Finite (latticeSet (P a) q) := fun a ↦ finite_latticeSet_of_isBounded (hP a) q
  rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_pi]
  exact Finset.prod_congr rfl fun a _ ↦ Nat.card_coe_set_eq _

/-- Coordinate reindexing of $P \subseteq \mathbb{R}^\iota$ along a bijection
$e : \iota \simeq \kappa$. -/
def reindexPolytope {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) : Set (κ → ℝ) := {y | y ∘ e ∈ P}

/-- Definitional characterization of `LatticePolytope.reindexPolytope`. -/
theorem reindexPolytope_def {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    reindexPolytope e P = {y | y ∘ e ∈ P} := rfl

@[simp, grind =] lemma mem_reindexPolytope {ι κ : Type*} {e : ι ≃ κ} {P : Set (ι → ℝ)}
    {y : κ → ℝ} : y ∈ reindexPolytope e P ↔ y ∘ e ∈ P := Iff.rfl

/-- Reindexing preserves nonemptiness. -/
theorem reindexPolytope_nonempty {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)} (hP : P.Nonempty) :
    (reindexPolytope e P).Nonempty := by
  rcases hP with ⟨x, hx⟩
  exact ⟨x ∘ e.symm, by simpa [Function.comp_def] using hx⟩

/-- Reindexing preserves boundedness. -/
theorem isBounded_reindexPolytope {ι κ : Type*} [Finite ι] [Finite κ] (e : ι ≃ κ)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) : Bornology.IsBounded (reindexPolytope e P) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP
  refine (Metric.isBounded_iff_subset_closedBall (0 : κ → ℝ)).mpr ⟨max R 0, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
  intro k
  have h1 : ‖y k‖ = ‖(y ∘ e) (e.symm k)‖ := by simp
  have h3 : ‖y ∘ e‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hy
  exact h1.le.trans ((norm_le_pi_norm (y ∘ e) (e.symm k)).trans (h3.trans (le_max_left R 0)))

/-- Reindexing preserves `LatticePolytope.ehrCount`. -/
theorem ehrCount_reindexPolytope {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) (q : ℕ) :
    ehrCount (reindexPolytope e P) q = ehrCount P q := by
  have heq : latticeSet (reindexPolytope e P) q ≃ latticeSet P q :=
    { toFun := fun z ↦
        ⟨z.val ∘ e, by
          rcases z.property with ⟨y, hy, hqy⟩
          exact ⟨y ∘ e, hy, funext fun i ↦ congrFun hqy (e i)⟩⟩
      invFun := fun z ↦
        ⟨z.val ∘ e.symm, by
          rcases z.property with ⟨x, hx, hqx⟩
          exact ⟨x ∘ e.symm, by simpa [mem_reindexPolytope, Function.comp_def] using hx,
            funext fun k ↦ congrFun hqx (e.symm k)⟩⟩
      left_inv := fun z ↦ by ext k; simp
      right_inv := fun z ↦ by ext i; simp }
  rw [ehrCount_def, ehrCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr heq]

/-- Adjoining a constant integer coordinate $c \in \mathbb{Z}$ at `none : Option ι`. -/
def constCoordPolytope {ι : Type*} (P : Set (ι → ℝ)) (c : ℤ) : Set (Option ι → ℝ) :=
  {y | (fun i ↦ y (some i)) ∈ P ∧ y none = (c : ℝ)}

/-- Definitional characterization of `LatticePolytope.constCoordPolytope`. -/
theorem constCoordPolytope_def {ι : Type*} (P : Set (ι → ℝ)) (c : ℤ) :
    constCoordPolytope P c = {y | (fun i ↦ y (some i)) ∈ P ∧ y none = (c : ℝ)} := rfl

@[simp, grind =] lemma mem_constCoordPolytope {ι : Type*} {P : Set (ι → ℝ)} {c : ℤ}
    {y : Option ι → ℝ} :
    y ∈ constCoordPolytope P c ↔ (fun i ↦ y (some i)) ∈ P ∧ y none = (c : ℝ) := Iff.rfl

/-- Adjoining a constant coordinate preserves nonemptiness. -/
theorem constCoordPolytope_nonempty {ι : Type*} {P : Set (ι → ℝ)} (hP : P.Nonempty) (c : ℤ) :
    (constCoordPolytope P c).Nonempty := by
  rcases hP with ⟨x, hx⟩
  exact ⟨Option.elim' (c : ℝ) x, hx, rfl⟩

/-- Adjoining a constant coordinate preserves boundedness. -/
theorem isBounded_constCoordPolytope {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) (c : ℤ) : Bornology.IsBounded (constCoordPolytope P c) := by
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP
  refine (Metric.isBounded_iff_subset_closedBall (0 : Option ι → ℝ)).mpr
    ⟨max (max R |(c : ℝ)|) 0, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  rintro (_ | i)
  · rw [hy.2, Real.norm_eq_abs]; exact (le_max_right R _).trans (le_max_left _ _)
  · have h1 : ‖fun j ↦ y (some j)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hy.1
    exact (norm_le_pi_norm (fun j ↦ y (some j)) i).trans
      (h1.trans ((le_max_left R _).trans (le_max_left _ _)))

/-- Adjoining a constant integer coordinate preserves `LatticePolytope.ehrCount`. -/
theorem ehrCount_constCoordPolytope {ι : Type*} (P : Set (ι → ℝ)) (c : ℤ) (q : ℕ) :
    ehrCount (constCoordPolytope P c) q = ehrCount P q := by
  have heq : latticeSet (constCoordPolytope P c) q ≃ latticeSet P q :=
    { toFun := fun z ↦
        ⟨fun i ↦ z.val (some i), by
          rcases z.property with ⟨y, hy, hqy⟩
          exact ⟨fun i ↦ y (some i), hy.1, funext fun i ↦ congrFun hqy (some i)⟩⟩
      invFun := fun z ↦
        ⟨Option.elim' ((q : ℤ) * c) z.val, by
          rcases z.property with ⟨x, hx, hqx⟩
          refine ⟨Option.elim' (c : ℝ) x, ⟨hx, rfl⟩, funext fun o ↦ ?_⟩
          cases o with
          | none => simp
          | some i => exact congrFun hqx i⟩
      left_inv := fun z ↦ by
        rcases z with ⟨z, ⟨y, hy, hqy⟩⟩
        ext o
        cases o with
        | none =>
          have h0 : (q : ℝ) * (c : ℝ) = (z none : ℝ) := hy.2 ▸ congrFun hqy none
          change (q : ℤ) * c = z none
          exact Int.cast_injective (α := ℝ) (by rw [Int.cast_mul, Int.cast_natCast]; exact h0)
        | some i => rfl
      right_inv := fun _ ↦ by ext i; rfl }
  rw [ehrCount_def, ehrCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr heq]

/-- An affine equivalence $f : \mathbb{R}^\iota \simeq_{\mathrm{aff}} \mathbb{R}^\kappa$ is
unimodular if it maps $\mathbb{Z}^\iota$ into $\mathbb{Z}^\kappa$ and its inverse maps
$\mathbb{Z}^\kappa$ into $\mathbb{Z}^\iota$. -/
def IsUnimodularAffineEquiv {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) : Prop :=
  (∀ z : ι → ℤ, ∃ w : κ → ℤ, f (intCast z) = intCast w) ∧
    (∀ w : κ → ℤ, ∃ z : ι → ℤ, f.symm (intCast w) = intCast z)

/-- Definitional characterization of `LatticePolytope.IsUnimodularAffineEquiv`. -/
theorem isUnimodularAffineEquiv_def {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) :
    IsUnimodularAffineEquiv f =
      ((∀ z : ι → ℤ, ∃ w : κ → ℤ, f (intCast z) = intCast w) ∧
        (∀ w : κ → ℤ, ∃ z : ι → ℤ, f.symm (intCast w) = intCast z)) := rfl

@[simp, grind =] lemma isUnimodularAffineEquiv_iff {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)} :
    IsUnimodularAffineEquiv f ↔
      (∀ z : ι → ℤ, ∃ w : κ → ℤ, f (intCast z) = intCast w) ∧
        (∀ w : κ → ℤ, ∃ z : ι → ℤ, f.symm (intCast w) = intCast z) := Iff.rfl

private lemma affineEquiv_apply_eq_linear_add {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ))
    (x : ι → ℝ) : f x = f.linear x + f 0 := by
  have h := f.toAffineMap.linear_apply_vsub x 0
  simp only [AffineEquiv.coe_toAffineMap, vsub_eq_sub, sub_zero] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

private lemma isUnimodularAffineEquiv_dilation {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (q : ℕ) (z : ι → ℤ) :
    ∃ w : κ → ℤ, f.linear (intCast z) + (q : ℝ) • f 0 = intCast w := by
  obtain ⟨w₁, hw₁⟩ := hf.1 z
  obtain ⟨w₀, hw₀⟩ := hf.1 0
  refine ⟨w₁ - w₀ + q • w₀, ?_⟩
  rw [intCast_add, intCast_sub, intCast_smul_nat, ← hw₁, ← hw₀, intCast_zero,
    affineEquiv_apply_eq_linear_add f (intCast z), add_sub_cancel_right]

/-- Unimodular affine equivalences preserve `LatticePolytope.ehrCount`. -/
theorem ehrCount_image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) (q : ℕ) :
    ehrCount (f '' P) q = ehrCount P q := by
  have hf_symm : IsUnimodularAffineEquiv f.symm := ⟨hf.2, hf.1⟩
  have hmap : ∀ x : ι → ℝ, (q : ℝ) • f x = f.linear ((q : ℝ) • x) + (q : ℝ) • f 0 := fun x ↦ by
    rw [affineEquiv_apply_eq_linear_add f x, smul_add, map_smul]
  have hsymm_map : ∀ y : κ → ℝ,
      (q : ℝ) • f.symm y = f.symm.linear ((q : ℝ) • y) + (q : ℝ) • f.symm 0 := fun y ↦ by
    rw [affineEquiv_apply_eq_linear_add f.symm y, smul_add, map_smul]
  have hinv_lin : ∀ y : κ → ℝ, f.linear (f.symm.linear y) = y := fun y ↦ by simp
  have hinv_lin' : ∀ x : ι → ℝ, f.symm.linear (f.linear x) = x := fun x ↦ by simp
  have hf0_symm : f.linear (f.symm 0) + f 0 = 0 := by
    have h := affineEquiv_apply_eq_linear_add f (f.symm 0)
    simp only [AffineEquiv.apply_symm_apply] at h
    exact h.symm
  have hsymm0_f : f.symm.linear (f 0) + f.symm 0 = 0 := by
    have h := affineEquiv_apply_eq_linear_add f.symm (f 0)
    simp only [AffineEquiv.symm_apply_apply] at h
    exact h.symm
  let phi : (ι → ℤ) → (κ → ℤ) := fun z ↦ (isUnimodularAffineEquiv_dilation hf q z).choose
  let psi : (κ → ℤ) → (ι → ℤ) := fun w ↦ (isUnimodularAffineEquiv_dilation hf_symm q w).choose
  have hphi : ∀ z : ι → ℤ, intCast (phi z) = f.linear (intCast z) + (q : ℝ) • f 0 := fun z ↦
    (isUnimodularAffineEquiv_dilation hf q z).choose_spec.symm
  have hpsi : ∀ w : κ → ℤ, intCast (psi w) = f.symm.linear (intCast w) + (q : ℝ) • f.symm 0 :=
    fun w ↦ (isUnimodularAffineEquiv_dilation hf_symm q w).choose_spec.symm
  have heq : latticeSet (f '' P) q ≃ latticeSet P q :=
    { toFun := fun w ↦
        ⟨psi w.val, by
          rcases w.property with ⟨_, ⟨x, hx, rfl⟩, hqw⟩
          refine ⟨x, hx, ?_⟩
          have hqw' : (q : ℝ) • f x = intCast w.val := hqw
          change (q : ℝ) • x = intCast (psi w.val)
          rw [hpsi w.val, ← hqw', ← hsymm_map (f x), AffineEquiv.symm_apply_apply]⟩
      invFun := fun z ↦
        ⟨phi z.val, by
          rcases z.property with ⟨x, hx, hqx⟩
          refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
          have hqx' : (q : ℝ) • x = intCast z.val := hqx
          change (q : ℝ) • f x = intCast (phi z.val)
          rw [hphi z.val, hmap x, hqx']⟩
      left_inv := fun w ↦ by
        apply Subtype.ext; apply intCast_injective
        change intCast (phi (psi w.val)) = intCast w.val
        rw [hphi, hpsi, map_add, map_smul, hinv_lin, add_assoc, ← smul_add, hf0_symm, smul_zero,
          add_zero]
      right_inv := fun z ↦ by
        apply Subtype.ext; apply intCast_injective
        change intCast (psi (phi z.val)) = intCast z.val
        rw [hpsi, hphi, map_add, map_smul, hinv_lin', add_assoc, ← smul_add, hsymm0_f, smul_zero,
          add_zero] }
  rw [ehrCount_def, ehrCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr heq]

end Constructions

/-! ### Affine dimension -/

section AffineDim

/-- The affine dimension of $P \subseteq \mathbb{R}^\iota$, defined as the real vector-space
dimension of its direction space $\mathrm{vectorSpan}_{\mathbb{R}}(P)$. -/
noncomputable def affineDim {ι : Type*} (P : Set (ι → ℝ)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ P)

/-- Definitional characterization of `LatticePolytope.affineDim`. -/
theorem affineDim_def {ι : Type*} (P : Set (ι → ℝ)) :
    affineDim P = Module.finrank ℝ (vectorSpan ℝ P) := rfl

/-- The affine dimension of any subset of $\mathbb{R}^\iota$ ($\iota$ finite) is at most $|\iota|$.
-/
theorem affineDim_le_card {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    affineDim P ≤ Fintype.card ι := by
  rw [affineDim_def, ← Module.finrank_fintype_fun_eq_card ℝ (η := ι)]
  exact Submodule.finrank_le (vectorSpan ℝ P)

/-- Any subset $P \subseteq \mathbb{R}^\iota$ with nonempty interior is full-dimensional:
$\dim_{\mathrm{aff}}(P) = |\iota|$. -/
theorem affineDim_eq_card_of_nonempty_interior {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : (interior P).Nonempty) : affineDim P = Fintype.card ι := by
  rcases hP with ⟨x₀, hx₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have htop : vectorSpan ℝ P = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_cases hv : v = 0
    · rw [hv]; exact Submodule.zero_mem _
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let t : ℝ := ε / (2 * ‖v‖)
      have ht : 0 < t := div_pos hε (by positivity)
      have hmem : x₀ + t • v ∈ P := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le, show t * ‖v‖ = ε / 2 by simp only [t]; field_simp [hnorm.ne']]
        linarith
      have hdiff : t • v ∈ vectorSpan ℝ P := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hmem (interior_subset hx₀)
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ hdiff
  rw [affineDim_def, htop, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- Affine dimension of the image under any affine map $f : \mathbb{R}^\iota \to \mathbb{R}^\kappa$.
-/
theorem affineDim_image_affineMap {ι κ : Type*} (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)) (P : Set (ι → ℝ)) :
    affineDim (f '' P) = Module.finrank ℝ (Submodule.map f.linear (vectorSpan ℝ P)) := by
  rw [affineDim_def, AffineMap.map_vectorSpan]

/-- Rank-nullity formula for the affine image of a full-dimensional subset: if
$\mathrm{vectorSpan}_{\mathbb{R}}(P) = \top$, then
$\dim_{\mathrm{aff}}(f(P)) + \dim \ker(f_{\mathrm{lin}}) = |\iota|$. -/
theorem affineDim_image_affineMap_add_finrank_ker {ι κ : Type*} [Fintype ι]
    (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)) {P : Set (ι → ℝ)} (hP : vectorSpan ℝ P = ⊤) :
    affineDim (f '' P) + Module.finrank ℝ (LinearMap.ker f.linear) = Fintype.card ι := by
  rw [affineDim_image_affineMap, hP, Submodule.map_top, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

/-- Affine equivalences preserve `LatticePolytope.affineDim`. -/
theorem affineDim_image_affineEquiv {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) (P : Set (ι → ℝ)) :
    affineDim (f '' P) = affineDim P := by
  have himg : f '' P = f.toAffineMap '' P := rfl
  rw [himg, affineDim_image_affineMap, affineDim_def]
  exact LinearEquiv.finrank_map_eq f.linear (vectorSpan ℝ P)

/-- Positive natural dilations preserve `LatticePolytope.affineDim`. -/
theorem affineDim_smul {ι : Type*} (P : Set (ι → ℝ)) {k : ℕ} (hk : 0 < k) :
    affineDim ((k : ℝ) • P) = affineDim P := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := (LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (k : ℝ) hk0).toAffineEquiv
  have himg : (k : ℝ) • P = f '' P := by ext y; simp [Set.mem_smul_set, f]
  rw [himg]
  exact affineDim_image_affineEquiv f P

/-- Additivity of `LatticePolytope.affineDim` on Cartesian products of nonempty sets. -/
theorem affineDim_prodPolytope {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    affineDim (prodPolytope P Q) = affineDim P + affineDim Q := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  let e : (ι ⊕ κ → ℝ) ≃ₗ[ℝ] (ι → ℝ) × (κ → ℝ) := LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ
  have hmap : Submodule.map (e : (ι ⊕ κ → ℝ) →ₗ[ℝ] (ι → ℝ) × (κ → ℝ))
      (vectorSpan ℝ (prodPolytope P Q)) = (vectorSpan ℝ P).prod (vectorSpan ℝ Q) := by
    have himg : e '' (prodPolytope P Q -ᵥ prodPolytope P Q) = (P -ᵥ P) ×ˢ (Q -ᵥ Q) := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩
        have hu : x ∘ Sum.inl - y ∘ Sum.inl = u := funext fun i ↦ congrArg (fun p ↦ p.1 i) h
        have hv : x ∘ Sum.inr - y ∘ Sum.inr = v := funext fun j ↦ congrArg (fun p ↦ p.2 j) h
        exact ⟨⟨x ∘ Sum.inl, hx.1, y ∘ Sum.inl, hy.1, hu⟩,
          ⟨x ∘ Sum.inr, hx.2, y ∘ Sum.inr, hy.2, hv⟩⟩
      · rintro ⟨⟨u₁, hu₁, u₂, hu₂, rfl⟩, ⟨v₁, hv₁, v₂, hv₂, rfl⟩⟩
        refine ⟨Sum.elim u₁ v₁ - Sum.elim u₂ v₂,
          ⟨Sum.elim u₁ v₁, ⟨hu₁, hv₁⟩, Sum.elim u₂ v₂, ⟨hu₂, hv₂⟩, rfl⟩, ?_⟩
        exact Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
    rw [vectorSpan_def, Submodule.map_span, LinearEquiv.coe_toLinearMap, himg,
      Submodule.span_prod_eq ℝ hP.zero_mem_vsub_self hQ.zero_mem_vsub_self,
      ← vectorSpan_def, ← vectorSpan_def]
  have hprod_equiv :
      ((vectorSpan ℝ P).prod (vectorSpan ℝ Q) : Submodule ℝ ((ι → ℝ) × (κ → ℝ))) ≃ₗ[ℝ]
        (vectorSpan ℝ P) × (vectorSpan ℝ Q) :=
    { toFun := fun v ↦ (⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩)
      invFun := fun v ↦ ⟨(v.1.val, v.2.val), ⟨v.1.property, v.2.property⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [affineDim_def, ← LinearEquiv.finrank_map_eq e, hmap,
    LinearEquiv.finrank_eq hprod_equiv, Module.finrank_prod, affineDim_def, affineDim_def]

/-- Reindexing preserves `LatticePolytope.affineDim`. -/
theorem affineDim_reindexPolytope {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    affineDim (reindexPolytope e P) = affineDim P := by
  let f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv
  have himg : reindexPolytope e P = f '' P := by
    ext y
    exact ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun k ↦ by simp [f]⟩,
      fun ⟨_, hx, h⟩ ↦ h ▸ by simpa [mem_reindexPolytope, f, Function.comp_def] using hx⟩
  rw [himg]
  exact affineDim_image_affineEquiv f P

/-- Adjoining a constant integer coordinate preserves `LatticePolytope.affineDim`. -/
theorem affineDim_constCoordPolytope {ι : Type*} (P : Set (ι → ℝ)) (c : ℤ) :
    affineDim (constCoordPolytope P c) = affineDim P := by
  let emb : (ι → ℝ) →ₗ[ℝ] (Option ι → ℝ) :=
    { toFun := fun x o ↦ Option.elim' 0 x o
      map_add' := fun x y ↦ by funext o; cases o <;> simp
      map_smul' := fun r x ↦ by funext o; cases o <;> simp }
  let f : (ι → ℝ) →ᵃ[ℝ] (Option ι → ℝ) :=
    { toFun := fun x ↦ Option.elim' (c : ℝ) x
      linear := emb
      map_vadd' := fun p v ↦ funext fun o ↦ by
        cases o with
        | none => simp [emb]
        | some i => simp [emb, add_comm] }
  have himg : constCoordPolytope P c = f '' P := by
    ext y
    exact ⟨fun hy ↦ ⟨fun i ↦ y (some i), hy.1, funext fun o ↦ by
        cases o with
        | none => exact hy.2.symm
        | some i => rfl⟩,
      fun ⟨_, hx, h⟩ ↦ h ▸ ⟨hx, rfl⟩⟩
  have hinj : Function.Injective (f.linear.comp (vectorSpan ℝ P).subtype) := fun x y h ↦
    Subtype.ext (funext fun i ↦ congrFun h (some i))
  have hrange : LinearMap.range (f.linear.comp (vectorSpan ℝ P).subtype) =
      Submodule.map f.linear (vectorSpan ℝ P) := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map, Subtype.exists, exists_prop]
  rw [himg, affineDim_image_affineMap, affineDim_def, ← hrange]
  exact LinearMap.finrank_range_of_inj hinj

/-- Every order polytope $\mathcal{O}(P)$ of a finite partial order $P$ is full-dimensional:
$\dim_{\mathrm{aff}}(\mathcal{O}(P)) = |P|$. -/
theorem affineDim_orderPolytope (P : Type*) [PartialOrder P] [Fintype P] :
    affineDim (Order.orderPolytope P) = Fintype.card P := by
  obtain ⟨ω, hω⟩ := Order.exists_isNaturalLabeling P
  let n : ℕ := Fintype.card P
  let x₀ : P → ℝ := fun p ↦ ((ω p : ℕ) + 1 : ℝ) / ((n + 2 : ℕ) : ℝ)
  have hden : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  let ε : ℝ := 1 / (2 * ((n + 2 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  refine affineDim_eq_card_of_nonempty_interior
    ⟨x₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε, hε, ?_⟩)⟩
  intro y hy
  have hdist : ∀ p : P, |y p - x₀ p| < ε := fun p ↦
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (y - x₀) p)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  refine ⟨fun p ↦ ⟨?_, ?_⟩, fun p q hpq ↦ ?_⟩
  · have h1 := (abs_lt.mp (hdist p)).1
    have h2 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ x₀ p :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (ω p : ℕ)]) hden.le
    have hε' : ε < 1 / ((n + 2 : ℕ) : ℝ) := by
      dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) hden]; linarith
    linarith
  · have h1 := (abs_lt.mp (hdist p)).2
    have h2 : x₀ p ≤ (n : ℝ) / ((n + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (ω p).isLt) hden.le
    have h3 : (n : ℝ) / ((n + 2 : ℕ) : ℝ) + ε ≤ 1 := by
      dsimp only [ε]
      rw [div_add_div _ _ hden.ne' (by positivity), div_le_one (by positivity)]
      push_cast; nlinarith
    linarith
  · rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · have hgap : 1 / ((n + 2 : ℕ) : ℝ) ≤ x₀ q - x₀ p := by
        dsimp only [x₀]
        rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ hden.le
        have hcast : ((ω p : ℕ) : ℝ) + 1 ≤ ((ω q : ℕ) : ℝ) := by exact_mod_cast hω hlt
        linarith
      have h2ε : 2 * ε = 1 / ((n + 2 : ℕ) : ℝ) := by dsimp only [ε]; field_simp [hden.ne']
      linarith [(abs_lt.mp (hdist p)).2, (abs_lt.mp (hdist q)).1]

end AffineDim

/-! ### Ehrhart series, intrinsic $h^*$-polynomial, and rationality -/

section EhrhartSeries

/-- The formal Ehrhart power series $\mathrm{Ehr}_P(X) = \sum_{q \ge 0} \mathrm{ehr}_P(q)\, X^q$.
-/
noncomputable def ehrhartSeries {ι : Type*} (P : Set (ι → ℝ)) : PowerSeries ℝ :=
  PowerSeries.mk fun q ↦ (ehrCount P q : ℝ)

/-- Definitional characterization of `LatticePolytope.ehrhartSeries`. -/
theorem ehrhartSeries_def {ι : Type*} (P : Set (ι → ℝ)) :
    ehrhartSeries P = PowerSeries.mk fun q ↦ (ehrCount P q : ℝ) := rfl

@[simp, grind =] lemma coeff_ehrhartSeries {ι : Type*} (P : Set (ι → ℝ)) (q : ℕ) :
    PowerSeries.coeff q (ehrhartSeries P) = (ehrCount P q : ℝ) := by
  rw [ehrhartSeries_def, PowerSeries.coeff_mk]

/-- The degree-$\le d$ truncation of $(1 - X)^{d + 1} \mathrm{Ehr}_P(X)$. -/
noncomputable def hStarPolyAt {ι : Type*} (d : ℕ) (P : Set (ι → ℝ)) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (PowerSeries.coeff j ((1 - PowerSeries.X) ^ (d + 1) * ehrhartSeries P)) *
      Polynomial.X ^ j

/-- Definitional characterization of `LatticePolytope.hStarPolyAt`. -/
theorem hStarPolyAt_def {ι : Type*} (d : ℕ) (P : Set (ι → ℝ)) :
    hStarPolyAt d P =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (PowerSeries.coeff j ((1 - PowerSeries.X) ^ (d + 1) * ehrhartSeries P)) *
          Polynomial.X ^ j := rfl

/-- The intrinsic $h^*$-polynomial $h^*(P; X)$ of $P \subseteq \mathbb{R}^\iota$, defined at
$d = \dim_{\mathrm{aff}}(P)$. -/
noncomputable def hStarPoly {ι : Type*} (P : Set (ι → ℝ)) : ℝ[X] :=
  hStarPolyAt (affineDim P) P

/-- Definitional characterization of `LatticePolytope.hStarPoly`. -/
theorem hStarPoly_def {ι : Type*} (P : Set (ι → ℝ)) :
    hStarPoly P = hStarPolyAt (affineDim P) P := rfl

/-- For $j \le d$, the $j$-th coefficient of `LatticePolytope.hStarPolyAt d P` equals the $j$-th
coefficient of $(1 - X)^{d + 1} \mathrm{Ehr}_P(X)$. -/
theorem coeff_hStarPolyAt_of_le {ι : Type*} (d : ℕ) (P : Set (ι → ℝ)) {j : ℕ} (hj : j ≤ d) :
    (hStarPolyAt d P).coeff j =
      PowerSeries.coeff j ((1 - PowerSeries.X) ^ (d + 1) * ehrhartSeries P) := by
  rw [hStarPolyAt_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hmem

/-- For $j > d$, the $j$-th coefficient of `LatticePolytope.hStarPolyAt d P` vanishes. -/
theorem coeff_hStarPolyAt_of_gt {ι : Type*} (d : ℕ) (P : Set (ι → ℝ)) {j : ℕ} (hj : d < j) :
    (hStarPolyAt d P).coeff j = 0 := by
  rw [hStarPolyAt_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i < d + 1 := Finset.mem_range.mp hi
  simp [show j ≠ i by omega]

/-- The natural degree of `LatticePolytope.hStarPolyAt d P` is at most $d$. -/
theorem natDegree_hStarPolyAt_le {ι : Type*} (d : ℕ) (P : Set (ι → ℝ)) :
    (hStarPolyAt d P).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_hStarPolyAt_of_gt d P hj

/-- The natural degree of `LatticePolytope.hStarPoly P` is at most $\dim_{\mathrm{aff}}(P)$. -/
theorem natDegree_hStarPoly_le {ι : Type*} (P : Set (ι → ℝ)) :
    (hStarPoly P).natDegree ≤ affineDim P :=
  natDegree_hStarPolyAt_le (affineDim P) P

/-- For any nonempty $P \subseteq \mathbb{R}^\iota$, evaluating `LatticePolytope.hStarPolyAt d P`
at $0$ gives $1$. -/
theorem eval_zero_hStarPolyAt {ι : Type*} (d : ℕ) {P : Set (ι → ℝ)} (hP : P.Nonempty) :
    (hStarPolyAt d P).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hStarPolyAt_of_le d P (Nat.zero_le d),
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_sub, map_one,
    PowerSeries.constantCoeff_X, sub_zero, one_pow, one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ehrhartSeries, ehrCount_zero hP,
    Nat.cast_one]

/-- Exact bridge: the general Ehrhart series of `Order.orderPolytope P` agrees with
`Order.orderPolytopeEhrhartSeries P`. -/
theorem ehrhartSeries_orderPolytope (P : Type*) [LE P] :
    ehrhartSeries (Order.orderPolytope P) = Order.orderPolytopeEhrhartSeries P := by
  ext q
  rw [coeff_ehrhartSeries, Order.coeff_orderPolytopeEhrhartSeries, ehrCount_orderPolytope]

/-- Exact bridge: the general intrinsic $h^*$-polynomial of `Order.orderPolytope P` agrees with
`Order.orderPolytopeHStarPoly P`. -/
theorem hStarPoly_orderPolytope (P : Type*) [PartialOrder P] [Fintype P] :
    hStarPoly (Order.orderPolytope P) = Order.orderPolytopeHStarPoly P := by
  rw [hStarPoly_def, affineDim_orderPolytope, hStarPolyAt_def, Order.orderPolytopeHStarPoly_def,
    ehrhartSeries_orderPolytope]

/-- Rationality of the Ehrhart series of $P \subseteq \mathbb{R}^\iota$ with respect to its affine
dimension $d = \dim_{\mathrm{aff}}(P)$:
$(1 - X)^{d + 1} \mathrm{Ehr}_P(X) = h^*(P; X)$ in $\mathbb{R}\llbracket X \rrbracket$. -/
def HasEhrhartRationalSeries {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1) * ehrhartSeries P =
    (hStarPoly P : PowerSeries ℝ)

/-- Definitional characterization of `LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_def {ι : Type*} (P : Set (ι → ℝ)) :
    HasEhrhartRationalSeries P =
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1) * ehrhartSeries P =
        (hStarPoly P : PowerSeries ℝ)) := rfl

@[simp, grind =] lemma hasEhrhartRationalSeries_iff {ι : Type*} {P : Set (ι → ℝ)} :
    HasEhrhartRationalSeries P ↔
      (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1) * ehrhartSeries P =
        (hStarPoly P : PowerSeries ℝ) := Iff.rfl

/-- If $(1 - X)^{d + 1} \mathrm{Ehr}_P(X) = h(X)$ for a polynomial $h$ of degree at most
$d = \dim_{\mathrm{aff}}(P)$, then $h^*(P; X) = h(X)$. -/
theorem hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries {ι : Type*} {P : Set (ι → ℝ)}
    {d : ℕ} {h : ℝ[X]} (hd : affineDim P = d) (hdeg : h.natDegree ≤ d)
    (hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * ehrhartSeries P =
      (h : PowerSeries ℝ)) : hStarPoly P = h := by
  rw [hStarPoly_def, hd]
  ext j
  by_cases hj : j ≤ d
  · rw [coeff_hStarPolyAt_of_le d P hj, hser, Polynomial.coeff_coe]
  · rw [coeff_hStarPolyAt_of_gt d P (Nat.lt_of_not_ge hj),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hj))]

/-- If $(1 - X)^{d + 1} \mathrm{Ehr}_P(X) = h(X)$ for a polynomial $h$ of degree at most
$d = \dim_{\mathrm{aff}}(P)$, then $P$ satisfies `LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries {ι : Type*} {P : Set (ι → ℝ)}
    {d : ℕ} {h : ℝ[X]} (hd : affineDim P = d) (hdeg : h.natDegree ≤ d)
    (hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * ehrhartSeries P =
      (h : PowerSeries ℝ)) : HasEhrhartRationalSeries P := by
  rw [hasEhrhartRationalSeries_iff,
    hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries hd hdeg hser, hd]
  exact hser

private lemma preHilbertPoly_eval_nat_eq_choose_add_sub (d j q : ℕ) (hj : j ≤ d) :
    (Polynomial.preHilbertPoly ℝ d j).eval (q : ℝ) = ((q + d - j).choose d : ℝ) :=
  Polynomial.preHilbertPoly_eq_choose_add_sub ℝ d (hj.trans (Nat.le_add_left d q))

private lemma one_sub_X_pow_mul_choose_series_shifted (d j : ℕ) (hj : j ≤ d) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun q ↦ ((q + d - j).choose d : ℝ)) = PowerSeries.X ^ j := by
  have hshift : PowerSeries.mk (fun q ↦ ((q + d - j).choose d : ℝ)) =
      PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    ext q
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hjq
    · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        show d + (q - j) = q + d - j by omega]
    · simp [Nat.choose_eq_zero_of_lt (show q + d - j < d by omega)]
  rw [hshift, ← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)),
    mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.inv_val, mul_one]

private lemma one_sub_X_pow_mul_preHilbertPoly_series (d j : ℕ) (hj : j ≤ d) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun q ↦ (Polynomial.preHilbertPoly ℝ d j).eval (q : ℝ)) =
      PowerSeries.X ^ j := by
  have hfun : (fun q : ℕ ↦ (Polynomial.preHilbertPoly ℝ d j).eval (q : ℝ)) =
      fun q : ℕ ↦ ((q + d - j).choose d : ℝ) := funext fun q ↦
    preHilbertPoly_eval_nat_eq_choose_add_sub d j q hj
  rw [hfun]
  exact one_sub_X_pow_mul_choose_series_shifted d j hj

private lemma poly_coe_eq_sum_range {d : ℕ} {h : ℝ[X]} (hdeg : h.natDegree ≤ d) :
    (h : PowerSeries ℝ) =
      ∑ j ∈ Finset.range (d + 1), PowerSeries.C (h.coeff j) * PowerSeries.X ^ j := by
  ext k
  rw [Polynomial.coeff_coe, map_sum]
  by_cases hk : k < d + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j < d + 1 := Finset.mem_range.mp hj
    simp [show k ≠ j by omega]

private lemma ehrCount_eq_sum_hStar_choose {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (q : ℕ) :
    (ehrCount P q : ℝ) =
      ∑ j ∈ Finset.range (affineDim P + 1),
        (hStarPoly P).coeff j * ((q + affineDim P - j).choose (affineDim P) : ℝ) := by
  set d := affineDim P
  set h := hStarPoly P
  have hmul : ehrhartSeries P =
      (h : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    calc
      ehrhartSeries P = 1 * ehrhartSeries P := (one_mul _).symm
      _ = ((PowerSeries.invOneSubPow ℝ (d + 1)).val *
            (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) * ehrhartSeries P := by
          rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.val_inv]
      _ = (PowerSeries.invOneSubPow ℝ (d + 1)).val *
            ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * ehrhartSeries P) := mul_assoc ..
      _ = (h : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by rw [hP, mul_comm]
  have hq := congrArg (PowerSeries.coeff q) hmul
  rw [coeff_ehrhartSeries, poly_coe_eq_sum_range (natDegree_hStarPoly_le P), Finset.sum_mul,
    map_sum] at hq
  rw [hq]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hjq
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show d + (q - j) = q + d - j by omega]
  · simp [Nat.choose_eq_zero_of_lt (show q + d - j < d by omega)]

private lemma exists_poly_coeff_preHilbertPoly_basis (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    ∃ c : Fin (d + 1) → ℝ,
      p = ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.preHilbertPoly ℝ d j.val := by
  have hbasis_indep : LinearIndependent ℝ (fun j : Fin (d + 1) ↦
      (⟨Polynomial.preHilbertPoly ℝ d j.val,
        Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt
          (Polynomial.degree_le_natDegree.trans
            (WithBot.coe_le_coe.mpr (Polynomial.natDegree_preHilbertPoly ℝ d j.val).le))
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)))⟩ :
        Polynomial.degreeLT ℝ (d + 1))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpoly : ∑ j : Fin (d + 1), c j • Polynomial.preHilbertPoly ℝ d j.val = 0 := by
      simpa using congrArg Subtype.val hc
    have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
        PowerSeries.mk (fun q ↦
          (∑ j : Fin (d + 1), c j • Polynomial.preHilbertPoly ℝ d j.val).eval (q : ℝ)) =
        ∑ j : Fin (d + 1), PowerSeries.C (c j) * PowerSeries.X ^ j.val := by
      have hmk : PowerSeries.mk (fun q ↦
          (∑ j : Fin (d + 1), c j • Polynomial.preHilbertPoly ℝ d j.val).eval (q : ℝ)) =
          ∑ j : Fin (d + 1), PowerSeries.C (c j) *
            PowerSeries.mk (fun q ↦ (Polynomial.preHilbertPoly ℝ d j.val).eval (q : ℝ)) := by
        ext q; simp [Polynomial.eval_finsetSum]
      rw [hmk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, one_sub_X_pow_mul_preHilbertPoly_series d j.val (Nat.le_of_lt_succ j.isLt)]
    rw [hpoly] at hser
    have hzero : (∑ j : Fin (d + 1), PowerSeries.C (c j) * PowerSeries.X ^ j.val) = 0 := by
      have h0 : PowerSeries.mk (fun _ : ℕ ↦ (0 : ℝ)) = 0 := by ext q; simp
      simpa [h0] using hser.symm
    intro i
    have hci := congrArg (PowerSeries.coeff i.val) hzero
    rw [map_sum, map_zero, Finset.sum_eq_single i] at hci
    · simpa using hci
    · intro j _ hji
      simp [show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hfin : Module.finrank ℝ (Polynomial.degreeLT ℝ (d + 1)) = Fintype.card (Fin (d + 1)) := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ (d + 1)),
      Module.finrank_fintype_fun_eq_card]
  let b := basisOfLinearIndependentOfCardEqFinrank hbasis_indep hfin.symm
  have hp_mem : p ∈ Polynomial.degreeLT ℝ (d + 1) :=
    Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt
      (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)))
  refine ⟨fun j ↦ b.repr ⟨p, hp_mem⟩ j, ?_⟩
  simpa [b, Polynomial.C_mul'] using (congrArg Subtype.val (b.sum_repr ⟨p, hp_mem⟩)).symm

/-- Rationality–polynomiality equivalence: $(1 - X)^{d + 1} \mathrm{Ehr}_P(X) = h^*(P; X)$ holds
if and only if $\mathrm{ehr}_P(q)$ agrees with a real polynomial of degree at most
$d = \dim_{\mathrm{aff}}(P)$ for all $q \in \mathbb{N}$. -/
theorem hasEhrhartRationalSeries_iff_exists_poly {ι : Type*} {P : Set (ι → ℝ)} :
    HasEhrhartRationalSeries P ↔
      ∃ p : ℝ[X], p.natDegree ≤ affineDim P ∧ ∀ q : ℕ, (ehrCount P q : ℝ) = p.eval (q : ℝ) := by
  set d := affineDim P
  constructor
  · intro hrat
    refine ⟨∑ j ∈ Finset.range (d + 1),
        Polynomial.C ((hStarPoly P).coeff j) * Polynomial.preHilbertPoly ℝ d j, ?_, fun q ↦ ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_preHilbertPoly ℝ d j).le
    · rw [ehrCount_eq_sum_hStar_choose hrat q, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        preHilbertPoly_eval_nat_eq_choose_add_sub d j q
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  · rintro ⟨p, hpdeg, hpeval⟩
    obtain ⟨c, rfl⟩ := exists_poly_coeff_preHilbertPoly_basis d p hpdeg
    let h : ℝ[X] := ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
    have hdeg : h.natDegree ≤ d :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le j.val).trans (Nat.le_of_lt_succ j.isLt))
    have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * ehrhartSeries P =
        (h : PowerSeries ℝ) := by
      have hehr : ehrhartSeries P = ∑ j : Fin (d + 1), PowerSeries.C (c j) *
          PowerSeries.mk (fun q ↦ (Polynomial.preHilbertPoly ℝ d j.val).eval (q : ℝ)) := by
        ext q
        rw [coeff_ehrhartSeries, hpeval q, Polynomial.eval_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp
      have hcoe : (h : PowerSeries ℝ) =
          ∑ j : Fin (d + 1), PowerSeries.C (c j) * PowerSeries.X ^ j.val := by
        ext k; simp [h]
      rw [hehr, Finset.mul_sum, hcoe]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, one_sub_X_pow_mul_preHilbertPoly_series d j.val (Nat.le_of_lt_succ j.isLt)]
    exact hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries rfl hdeg hser

/-- Every finite partial order's order polytope satisfies
`LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_orderPolytope (P : Type*) [PartialOrder P] [Finite P] :
    HasEhrhartRationalSeries (Order.orderPolytope P) := by
  have := Fintype.ofFinite P
  rw [hasEhrhartRationalSeries_iff, affineDim_orderPolytope, ehrhartSeries_orderPolytope,
    hStarPoly_orderPolytope]
  exact Order.one_sub_X_pow_mul_orderPolytopeEhrhartSeries P

/-- Closure of `LatticePolytope.HasEhrhartRationalSeries` under Cartesian products of bounded
nonempty sets. -/
theorem HasEhrhartRationalSeries.prodPolytope {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hPne : P.Nonempty) (hQne : Q.Nonempty)
    (hPbdd : Bornology.IsBounded P) (hQbdd : Bornology.IsBounded Q)
    (hP : HasEhrhartRationalSeries P) (hQ : HasEhrhartRationalSeries Q) :
    HasEhrhartRationalSeries (LatticePolytope.prodPolytope P Q) := by
  rw [hasEhrhartRationalSeries_iff_exists_poly] at hP hQ ⊢
  rcases hP with ⟨p, hpdeg, hpeval⟩; rcases hQ with ⟨r, hrdeg, hreval⟩
  refine ⟨p * r, ?_, fun q ↦ ?_⟩
  · rw [affineDim_prodPolytope hPne hQne]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hpdeg hrdeg)
  · rw [ehrCount_prodPolytope hPbdd hQbdd, Nat.cast_mul, hpeval q, hreval q, Polynomial.eval_mul]

/-- Closure of `LatticePolytope.HasEhrhartRationalSeries` under positive integer dilations. -/
theorem HasEhrhartRationalSeries.smul {ι : Type*} {P : Set (ι → ℝ)} {k : ℕ} (hk : 0 < k)
    (hP : HasEhrhartRationalSeries P) : HasEhrhartRationalSeries ((k : ℝ) • P) := by
  rw [hasEhrhartRationalSeries_iff_exists_poly] at hP ⊢
  rcases hP with ⟨p, hpdeg, hpeval⟩
  refine ⟨p.comp (Polynomial.C (k : ℝ) * Polynomial.X), ?_, fun q ↦ ?_⟩
  · rw [affineDim_smul P hk]
    have hdeg1 : (Polynomial.C (k : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    exact Polynomial.natDegree_comp_le.trans (by nlinarith)
  · rw [ehrCount_smul, hpeval (k * q), Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Nat.cast_mul]

/-- Closure of `LatticePolytope.HasEhrhartRationalSeries` under unimodular affine equivalences. -/
theorem HasEhrhartRationalSeries.image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : HasEhrhartRationalSeries P) :
    HasEhrhartRationalSeries (f '' P) := by
  rw [hasEhrhartRationalSeries_iff_exists_poly] at hP ⊢
  rcases hP with ⟨p, hpdeg, hpeval⟩
  exact ⟨p, (affineDim_image_affineEquiv f P).symm ▸ hpdeg,
    fun q ↦ (ehrCount_image_affineEquiv hf P q).symm ▸ hpeval q⟩

/-- Closure of `LatticePolytope.HasEhrhartRationalSeries` under coordinate reindexing. -/
theorem HasEhrhartRationalSeries.reindexPolytope {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) :
    HasEhrhartRationalSeries (LatticePolytope.reindexPolytope e P) := by
  rw [hasEhrhartRationalSeries_iff_exists_poly] at hP ⊢
  rcases hP with ⟨p, hpdeg, hpeval⟩
  exact ⟨p, (affineDim_reindexPolytope e P).symm ▸ hpdeg,
    fun q ↦ (ehrCount_reindexPolytope e P q).symm ▸ hpeval q⟩

/-- Closure of `LatticePolytope.HasEhrhartRationalSeries` under adjoining a constant integer
coordinate. -/
theorem HasEhrhartRationalSeries.constCoordPolytope {ι : Type*} {P : Set (ι → ℝ)} (c : ℤ)
    (hP : HasEhrhartRationalSeries P) :
    HasEhrhartRationalSeries (LatticePolytope.constCoordPolytope P c) := by
  rw [hasEhrhartRationalSeries_iff_exists_poly] at hP ⊢
  rcases hP with ⟨p, hpdeg, hpeval⟩
  exact ⟨p, (affineDim_constCoordPolytope P c).symm ▸ hpdeg,
    fun q ↦ (ehrCount_constCoordPolytope P c q).symm ▸ hpeval q⟩

end EhrhartSeries

/-! ### Convergent Ehrhart series evaluation for $|x| < 1$ -/

section AnalyticEval

private lemma hasSum_shifted_choose_mul_pow {d j : ℕ} (hj : j ≤ d) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun q : ℕ ↦ ((q + d - j).choose d : ℝ) * x ^ q)
      (x ^ j / (1 - x) ^ (d + 1)) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hscaled := (hasSum_choose_mul_geometric_of_norm_lt_one d hnorm).mul_left (x ^ j)
  rw [mul_one_div] at hscaled
  rw [← hasSum_nat_add_iff' j]
  have hzero : ∑ i ∈ Finset.range j, ((i + d - j).choose d : ℝ) * x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hij : i < j := Finset.mem_range.mp hi
      simp [Nat.choose_eq_zero_of_lt (show i + d - j < d by omega)]
  rw [hzero, sub_zero]
  refine hscaled.congr_fun fun n ↦ ?_
  rw [show n + j + d - j = n + d by omega, pow_add]; ring

/-- For any set $P \subseteq \mathbb{R}^\iota$ satisfying `LatticePolytope.HasEhrhartRationalSeries`
and any $x \in \mathbb{R}$ with $|x| < 1$, the Ehrhart power series converges to
$h^*(P; x) / (1 - x)^{\dim_{\mathrm{aff}}(P) + 1}$. -/
theorem hasSum_ehrCount_mul_pow {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun q : ℕ ↦ (ehrCount P q : ℝ) * x ^ q)
      ((hStarPoly P).eval x / (1 - x) ^ (affineDim P + 1)) := by
  set d := affineDim P
  set h := hStarPoly P
  have hdeg : h.natDegree ≤ d := natDegree_hStarPoly_le P
  have hsum : HasSum
      (fun q : ℕ ↦ ∑ j ∈ Finset.range (d + 1), h.coeff j * (((q + d - j).choose d : ℝ) * x ^ q))
      (∑ j ∈ Finset.range (d + 1), h.coeff j * (x ^ j / (1 - x) ^ (d + 1))) :=
    hasSum_sum fun j hj ↦
      (hasSum_shifted_choose_mul_pow (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hx).mul_left _
  have heval : h.eval x = ∑ j ∈ Finset.range (d + 1), h.coeff j * x ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x
  have hrhs : ∑ j ∈ Finset.range (d + 1), h.coeff j * (x ^ j / (1 - x) ^ (d + 1)) =
      h.eval x / (1 - x) ^ (d + 1) := by
    rw [heval, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc ..).symm
  rw [hrhs] at hsum
  refine hsum.congr_fun fun q ↦ ?_
  rw [ehrCount_eq_sum_hStar_choose hP q, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Summability of the Ehrhart series at $|x| < 1$. -/
theorem summable_ehrCount_mul_pow {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) {x : ℝ} (hx : |x| < 1) :
    Summable (fun q : ℕ ↦ (ehrCount P q : ℝ) * x ^ q) :=
  (hasSum_ehrCount_mul_pow hP hx).summable

/-- Value of the convergent Ehrhart series at $|x| < 1$:
$\sum_{q=0}^\infty \mathrm{ehr}_P(q)\, x^q = h^*(P; x) / (1 - x)^{\dim_{\mathrm{aff}}(P) + 1}$. -/
theorem tsum_ehrCount_mul_pow {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) {x : ℝ} (hx : |x| < 1) :
    ∑' q : ℕ, (ehrCount P q : ℝ) * x ^ q =
      (hStarPoly P).eval x / (1 - x) ^ (affineDim P + 1) :=
  (hasSum_ehrCount_mul_pow hP hx).tsum_eq

end AnalyticEval

/-! ### Algebraic Ehrhart reciprocity -/

section Reciprocity

private lemma preHilbertPoly_eval_neg_nat (d j q : ℕ) (hq : 0 < q) :
    -(Polynomial.preHilbertPoly ℝ d j).eval (-(q : ℝ)) =
      (-1 : ℝ) ^ (d + 1) * ((q + j - 1).choose d : ℝ) := by
  have hd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [Polynomial.preHilbertPoly, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  have harg : -(q : ℝ) - (j : ℝ) + 1 = -(((q + j - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q + j), Nat.cast_add, Nat.cast_one]; ring
  rw [harg, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, pow_succ]
  field_simp [hd_ne]

private lemma reflect_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  ext k; simp

/-- Algebraic Ehrhart–Macdonald reciprocity in $\mathbb{R}\llbracket X \rrbracket$: if
$p \in \mathbb{R}[X]$ has degree at most $d$ and
$(1 - X)^{d + 1} \sum_{q \ge 0} p(q)\, X^q = h(X)$, then
$(1 - X)^{d + 1} \sum_{q \ge 1} (-p(-q))\, X^q = (-1)^{d + 1} X \cdot \mathrm{reflect}_d(h)$.
-/
theorem one_sub_X_pow_mul_neg_eval_series {d : ℕ} {p h : ℝ[X]}
    (hp : p.natDegree ≤ d)
    (hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
        PowerSeries.mk (fun q : ℕ ↦ p.eval (q : ℝ)) = (h : PowerSeries ℝ)) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
        PowerSeries.mk (fun q : ℕ ↦ if q = 0 then 0 else -p.eval (-(q : ℝ))) =
      (((-1 : ℝ) ^ (d + 1) • (Polynomial.X * h.reflect d) : ℝ[X]) : PowerSeries ℝ) := by
  obtain ⟨c, rfl⟩ := exists_poly_coeff_preHilbertPoly_basis d p hp
  let psum : ℝ[X] := ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.preHilbertPoly ℝ d j.val
  let hsum : ℝ[X] := ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  have hh_eq : h = hsum := by
    have hser2 : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
        PowerSeries.mk (fun q : ℕ ↦ psum.eval (q : ℝ)) = (hsum : PowerSeries ℝ) := by
      have hmk : PowerSeries.mk (fun q : ℕ ↦ psum.eval (q : ℝ)) =
          ∑ j : Fin (d + 1), PowerSeries.C (c j) *
            PowerSeries.mk (fun q ↦ (Polynomial.preHilbertPoly ℝ d j.val).eval (q : ℝ)) := by
        ext q; simp [psum, Polynomial.eval_finsetSum]
      have hcoe : (hsum : PowerSeries ℝ) =
          ∑ j : Fin (d + 1), PowerSeries.C (c j) * PowerSeries.X ^ j.val := by
        ext k; simp [hsum]
      rw [hmk, Finset.mul_sum, hcoe]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, one_sub_X_pow_mul_preHilbertPoly_series d j.val (Nat.le_of_lt_succ j.isLt)]
    ext k
    simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff k) (hser.symm.trans hser2)
  subst hh_eq
  have hmk_neg : PowerSeries.mk (fun q : ℕ ↦ if q = 0 then 0 else -psum.eval (-(q : ℝ))) =
      ∑ j : Fin (d + 1), PowerSeries.C (c j) *
        PowerSeries.mk (fun q : ℕ ↦ if q = 0 then 0 else
          -(Polynomial.preHilbertPoly ℝ d j.val).eval (-(q : ℝ))) := by
    ext q
    by_cases hq : q = 0
    · simp [hq]
    · simp [psum, hq, Polynomial.eval_finsetSum, Finset.sum_neg_distrib, mul_neg]
  have href : ((-1 : ℝ) ^ (d + 1) • (Polynomial.X * hsum.reflect d) : ℝ[X]) =
      ∑ j : Fin (d + 1), Polynomial.C ((-1 : ℝ) ^ (d + 1) * c j) *
        Polynomial.X ^ (d + 1 - j.val) := by
    dsimp only [hsum]
    rw [reflect_finset_sum, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
    rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hj, Polynomial.smul_eq_C_mul,
      show d + 1 - j.val = (d - j.val) + 1 by omega, pow_succ' Polynomial.X, map_mul]
    ring
  have hcoe_rhs : ((∑ j : Fin (d + 1), Polynomial.C ((-1 : ℝ) ^ (d + 1) * c j) *
      Polynomial.X ^ (d + 1 - j.val) : ℝ[X]) : PowerSeries ℝ) =
      ∑ j : Fin (d + 1), PowerSeries.C ((-1 : ℝ) ^ (d + 1) * c j) *
        PowerSeries.X ^ (d + 1 - j.val) := by
    ext k
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow, PowerSeries.coeff_C_mul_X_pow]
  change (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun q : ℕ ↦ if q = 0 then 0 else -psum.eval (-(q : ℝ))) = _
  rw [hmk_neg, Finset.mul_sum, href, hcoe_rhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
  have hseries_j : PowerSeries.mk (fun q : ℕ ↦ if q = 0 then 0 else
      -(Polynomial.preHilbertPoly ℝ d j.val).eval (-(q : ℝ))) =
      PowerSeries.C ((-1 : ℝ) ^ (d + 1)) *
        (PowerSeries.X ^ (d + 1 - j.val) * (PowerSeries.invOneSubPow ℝ (d + 1)).val) := by
    ext q
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hq : q = 0
    · subst hq
      have hnot : ¬ (d + 1 - j.val ≤ 0) := by omega
      simp [hnot]
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      rw [ite_eq_right hq, preHilbertPoly_eval_neg_nat d j.val q hqpos]
      split_ifs with hle
      · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
          show d + (q - (d + 1 - j.val)) = q + j.val - 1 by omega]
      · have hlt : q + j.val - 1 < d := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
  have hinv : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      (PowerSeries.invOneSubPow ℝ (d + 1)).val = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.inv_val]
  rw [hseries_j]
  calc
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
        (PowerSeries.C (c j) * (PowerSeries.C ((-1 : ℝ) ^ (d + 1)) *
          (PowerSeries.X ^ (d + 1 - j.val) * (PowerSeries.invOneSubPow ℝ (d + 1)).val)))
      = PowerSeries.C ((-1 : ℝ) ^ (d + 1) * c j) * PowerSeries.X ^ (d + 1 - j.val) *
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
            (PowerSeries.invOneSubPow ℝ (d + 1)).val) := by rw [map_mul]; ring
    _ = PowerSeries.C ((-1 : ℝ) ^ (d + 1) * c j) * PowerSeries.X ^ (d + 1 - j.val) := by
        rw [hinv, mul_one]

/-- Polynomial-evaluation corollary of algebraic Ehrhart reciprocity: for any polynomial $h$ of
degree at most $d$ and any $t \ne 0$, evaluating the reflected numerator
$(-1)^{d + 1} X \cdot \mathrm{reflect}_d(h)$ at $t$ equals $(-1)^{d + 1} t^{d + 1} h(t^{-1})$. -/
theorem ehrhartReciprocity_poly {d : ℕ} {h : ℝ[X]} (hh : h.natDegree ≤ d)
    {t : ℝ} (ht : t ≠ 0) :
    ((-1 : ℝ) ^ (d + 1) • (Polynomial.X * h.reflect d)).eval t =
      (-1 : ℝ) ^ (d + 1) * t ^ (d + 1) * h.eval t⁻¹ := by
  have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have hinv : ⅟(t⁻¹) = t := by simp [invOf_eq_inv]
  have href := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) t⁻¹ d h hh
  simp only [Polynomial.eval₂_id, hinv] at href
  have hmul : (h.reflect d).eval t = t ^ d * h.eval t⁻¹ := by
    have h1 := congrArg (· * t ^ d) href
    simp only [mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one] at h1
    rw [mul_comm (h.eval t⁻¹) (t ^ d)] at h1
    exact h1
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X, hmul, pow_succ']
  ring

end Reciprocity

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness on the nontrivial carrier `Fin 2 → ℝ`: the unit square $[0, 1]^2$ satisfies
`LatticePolytope.HasEhrhartRationalSeries`, with affine dimension $2$ and
$\mathrm{ehr}_{[0,1]^2}(q) = (q + 1)^2$. -/
theorem unitSquare_hasEhrhartRationalSeries :
    HasEhrhartRationalSeries {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  let po : PartialOrder (ULift.{0} (Fin 2)) :=
    { le := Eq
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h, hn⟩ ↦ hn h.symm⟩
      le_antisymm := fun _ _ h _ ↦ h }
  let e : ULift.{0} (Fin 2) ≃ Fin 2 := Equiv.ulift
  have heq : {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} =
      reindexPolytope e (@Order.orderPolytope (ULift.{0} (Fin 2)) po.toLE) :=
    Set.ext fun x ↦ ⟨fun h ↦ ⟨fun u ↦ h (e u), fun _ _ huv ↦ huv ▸ le_rfl⟩,
      fun h i ↦ h.1 (e.symm i)⟩
  rw [heq]
  exact (@hasEhrhartRationalSeries_orderPolytope
    (ULift.{0} (Fin 2)) po inferInstance).reindexPolytope e

/-- Non-tautology witness on the nontrivial carrier `Fin 2 → ℝ`: the irrational-width rectangle
$[0, \sqrt{2}] \times [0, 1]$ does not satisfy `LatticePolytope.HasEhrhartRationalSeries`, because
its Ehrhart count is $(\lfloor q\sqrt{2}\rfloor + 1)(q + 1)$, which cannot agree with a polynomial
on all $q \in \mathbb{N}$. -/
theorem irrationalInterval_not_hasEhrhartRationalSeries :
    ¬ HasEhrhartRationalSeries
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ Real.sqrt 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  let S : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ Real.sqrt 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  intro hrat
  rcases hasEhrhartRationalSeries_iff_exists_poly.mp hrat with ⟨p, hpdeg, hpeval⟩
  have hcount : ∀ q : ℕ, ehrCount S q = (⌊(q : ℝ) * Real.sqrt 2⌋₊ + 1) * (q + 1) := fun q ↦ by
    have hset : latticeSet S q =
        {z : Fin 2 → ℤ | 0 ≤ z 0 ∧ (z 0 : ℝ) ≤ (q : ℝ) * Real.sqrt 2 ∧
          0 ≤ z 1 ∧ z 1 ≤ (q : ℤ)} := by
      ext z; rw [mem_latticeSet, Set.mem_smul_set]
      constructor
      · rintro ⟨x, hx, hqx⟩
        have h0 : (z 0 : ℝ) = (q : ℝ) * x 0 := (congrFun hqx 0).symm
        have h1 : (z 1 : ℝ) = (q : ℝ) * x 1 := (congrFun hqx 1).symm
        have h1u : (z 1 : ℝ) ≤ (q : ℝ) := by
          rw [h1]; linarith [mul_le_mul_of_nonneg_left hx.2.2.2 (Nat.cast_nonneg q)]
        exact ⟨by exact_mod_cast (h0 ▸ mul_nonneg (Nat.cast_nonneg q) hx.1 : (0 : ℝ) ≤ (z 0 : ℝ)),
          h0 ▸ mul_le_mul_of_nonneg_left hx.2.1 (Nat.cast_nonneg q),
          by exact_mod_cast (h1 ▸ mul_nonneg (Nat.cast_nonneg q) hx.2.2.1 : (0 : ℝ) ≤ (z 1 : ℝ)),
          by exact_mod_cast h1u⟩
      · rintro ⟨hz0, hz0u, hz1, hz1u⟩
        by_cases hq : q = 0
        · subst hq
          refine ⟨0, ⟨le_rfl, Real.sqrt_nonneg 2, le_rfl, zero_le_one⟩, funext fun i ↦ ?_⟩
          fin_cases i
          · have hzi : z 0 = 0 :=
              le_antisymm (by exact_mod_cast (by simpa using hz0u : (z 0 : ℝ) ≤ 0)) hz0
            simp [hzi]
          · simp [le_antisymm hz1u hz1]
        · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
          exact ⟨fun i ↦ (z i : ℝ) / (q : ℝ), ⟨div_nonneg (by exact_mod_cast hz0) hqpos.le,
            (div_le_iff₀ hqpos).mpr (by linarith), div_nonneg (by exact_mod_cast hz1) hqpos.le,
            (div_le_one hqpos).mpr (by exact_mod_cast hz1u)⟩,
            funext fun i ↦ mul_div_cancel₀ _ hqpos.ne'⟩
    have heq : latticeSet S q ≃ Fin (⌊(q : ℝ) * Real.sqrt 2⌋₊ + 1) × Fin (q + 1) :=
      { toFun := fun z ↦
          ⟨⟨(z.val 0).toNat, by
            have hz := (Set.ext_iff.mp hset z.val).mp z.property
            have hcast : (((z.val 0).toNat : ℕ) : ℝ) = (z.val 0 : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hz.1
            exact Nat.lt_succ_of_le (Nat.le_floor (hcast ▸ hz.2.1))⟩,
           ⟨(z.val 1).toNat, by
            have hz := (Set.ext_iff.mp hset z.val).mp z.property
            have := hz.2.2
            omega⟩⟩
        invFun := fun p ↦
          ⟨fun i ↦ if i = 0 then ((p.1 : ℕ) : ℤ) else ((p.2 : ℕ) : ℤ),
            (Set.ext_iff.mp hset _).mpr ⟨Int.natCast_nonneg _,
              by exact_mod_cast (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_lt_succ p.1.isLt),
              Int.natCast_nonneg _, by simp; omega⟩⟩
        left_inv := fun z ↦ by
          have hz := (Set.ext_iff.mp hset z.val).mp z.property
          ext i; fin_cases i
          · exact Int.toNat_of_nonneg hz.1
          · exact Int.toNat_of_nonneg hz.2.2.1
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdeg2 : p.natDegree ≤ 2 := hpdeg.trans ((affineDim_le_card S).trans (Fintype.card_fin 2).le)
  have hpeq : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg2) x]; simp [Finset.sum_range_succ]
  have h2a_int :
      2 * p.coeff 2 = (ehrCount S 2 : ℝ) - 2 * (ehrCount S 1 : ℝ) + (ehrCount S 0 : ℝ) := by
    have h0 := hpeval 0; have h1 := hpeval 1; have h2 := hpeval 2
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hpeq] at h0 h1 h2; linarith
  have hne : p.coeff 2 ≠ Real.sqrt 2 := by
    intro h
    refine irrational_sqrt_two
      ⟨(((ehrCount S 2 : ℤ) - 2 * (ehrCount S 1 : ℤ) + (ehrCount S 0 : ℤ) : ℤ) : ℚ) / 2, ?_⟩
    push_cast; linarith
  have hbounds : ∀ q : ℕ,
      (q : ℝ) * Real.sqrt 2 * ((q : ℝ) + 1) < p.eval (q : ℝ) ∧
        p.eval (q : ℝ) ≤ ((q : ℝ) * Real.sqrt 2 + 1) * ((q : ℝ) + 1) := fun q ↦ by
    rw [← hpeval q, hcount q]; push_cast
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hfl : (⌊(q : ℝ) * Real.sqrt 2⌋₊ : ℝ) ≤ (q : ℝ) * Real.sqrt 2 :=
      Nat.floor_le (by positivity)
    exact ⟨mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hq1,
      mul_le_mul_of_nonneg_right (by linarith) hq1.le⟩
  have hdiff_bound : ∀ q : ℕ, 1 ≤ q →
      |p.coeff 2 - Real.sqrt 2| * (q : ℝ) ≤ |p.coeff 0| + |p.coeff 1| + Real.sqrt 2 + 2 := by
    intro q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hb := hbounds q; rw [hpeq] at hb
    have hupper : |p.coeff 2 - Real.sqrt 2| * (q : ℝ) ^ 2 ≤
        (|p.coeff 0| + |p.coeff 1| + Real.sqrt 2 + 2) * (q : ℝ) := by
      have := le_abs_self (p.coeff 0); have := neg_le_abs (p.coeff 0)
      have := le_abs_self (p.coeff 1); have := neg_le_abs (p.coeff 1)
      have := Real.sqrt_nonneg 2
      rcases le_total 0 (p.coeff 2 - Real.sqrt 2) with hge | hle
      · rw [abs_of_nonneg hge]; nlinarith
      · rw [abs_of_nonpos hle]; nlinarith
    exact le_of_mul_le_mul_right (by linarith : (|p.coeff 2 - Real.sqrt 2| * (q : ℝ)) * (q : ℝ) ≤
      (|p.coeff 0| + |p.coeff 1| + Real.sqrt 2 + 2) * (q : ℝ)) hqpos
  have hpos : 0 < |p.coeff 2 - Real.sqrt 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|p.coeff 0| + |p.coeff 1| + Real.sqrt 2 + 2) /
    |p.coeff 2 - Real.sqrt 2|)
  have hbd := hdiff_bound (max N 1) (le_max_right N 1)
  have hN' : (|p.coeff 0| + |p.coeff 1| + Real.sqrt 2 + 2) / |p.coeff 2 - Real.sqrt 2| <
      ((max N 1 : ℕ) : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  rw [div_lt_iff₀ hpos, mul_comm] at hN'
  linarith

end Witnesses

end LatticePolytope
