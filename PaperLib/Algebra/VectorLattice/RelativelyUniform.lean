module

public import PaperLib.Algebra.VectorLattice.Completeness
public import PaperLib.Algebra.VectorLattice.DedekindCompletion
public import PaperLib.Algebra.VectorLattice.Subspace

import Mathlib.NumberTheory.Real.Irrational

/-!
# Relatively Uniform Convergence, Closures, and Uniform Completion of Vector Lattices

Foundational Riesz-space theory of relatively uniform convergence
(`VectorLattice.IsRelUniformlyConvergent`), relatively uniformly closed sets and closures
(`VectorLattice.IsRelUniformlyClosed`, `VectorLattice.relUniformClosure`,
`VectorLattice.relUniformClosureSubspace`), and the relatively uniform completion
(`VectorLattice.uniformCompletion`) of an Archimedean real vector lattice inside its Dedekind
completion:

1. **Relatively uniform convergence (`VectorLattice.IsRelUniformlyConvergent`)**:
   existence of a nonnegative regulator $u \in E^+$ with $|x_n - a| \le \varepsilon u$ eventually,
   algebraic and lattice stability (constants, addition, negation, subtraction, scalar
   multiplication, binary joins and meets, lattice moduli, Riesz homomorphisms), and equivalence
   of uniqueness of relatively uniform limits with the Archimedean property.
2. **Relatively uniformly closed sets and closures (`VectorLattice.IsRelUniformlyClosed`,
   `VectorLattice.relUniformClosure`, `VectorLattice.relUniformClosureSubspace`)**:
   closure under arbitrary intersections and preimages under Riesz homomorphisms, hull properties
   of `relUniformClosure`, and construction of the relatively uniform closure `RieszSubspace`.
3. **Relative uniform completeness in Dedekind complete spaces**:
   every Dedekind complete real vector lattice is relatively uniformly complete
   (`VectorLattice.IsDedekindComplete.isRelUniformlyComplete`), and a majorizing Riesz subspace of
   an Archimedean space is relatively uniformly complete if and only if it is relatively uniformly
   closed.
4. **Relatively uniform completion (`VectorLattice.uniformCompletion`)**:
   defined as `relUniformClosureSubspace (RieszSubspace.range DedekindCompletion.ofRieszHom)` in
   `DedekindCompletion E`, with canonical embedding `VectorLattice.uniformCompletionHom`,
   majorizing and order-dense range, relative uniform completeness, and universal minimality /
   uniqueness among relatively uniformly complete intermediate Riesz subspaces.
5. **Principal order ideals (`VectorLattice.DedekindCompletion.principalOrderIdealHom`,
   `VectorLattice.uniformCompletion_principalOrderIdeal_subset`)**:
   Dedekind completeness of principal order ideals in Dedekind complete spaces, canonical order
   embedding `DedekindCompletion (principalOrderIdeal x) → DedekindCompletion E`, and the
   one-sided inclusion $(E_x)^{ru} \subseteq (E^{ru})_x$.
6. **Non-vacuity and separation witnesses**:
   `uniformCompletion ℝ = ⊤`, `uniformCompletion (ℝ × ℝ) = ⊤`, relative uniform completeness of
   `uniformCompletion ℝ`, and density / non-closedness of `ℚ` in `ℝ`.

## Main declarations

- `VectorLattice.IsRelUniformlyConvergent`, `VectorLattice.isRelUniformlyConvergent_def`,
  `VectorLattice.isRelUniformlyConvergent_iff`, `VectorLattice.IsRelUniformlyConvergent.of_within`,
  `VectorLattice.isRelUniformlyConvergent_const`, `VectorLattice.IsRelUniformlyConvergent.add`,
  `VectorLattice.IsRelUniformlyConvergent.neg`, `VectorLattice.IsRelUniformlyConvergent.sub`,
  `VectorLattice.IsRelUniformlyConvergent.smul`, `VectorLattice.IsRelUniformlyConvergent.sup`,
  `VectorLattice.IsRelUniformlyConvergent.inf`, `VectorLattice.IsRelUniformlyConvergent.abs`,
  `VectorLattice.IsRelUniformlyConvergent.eq_of_isArchimedean`,
  `VectorLattice.isArchimedean_of_unique_relUniform_limit`
- `VectorLattice.IsRelUniformlyClosed`, `VectorLattice.isRelUniformlyClosed_univ`,
  `VectorLattice.isRelUniformlyClosed_sInter`, `VectorLattice.isRelUniformlyClosed_iInter`,
  `VectorLattice.IsRelUniformlyClosed.inter`, `VectorLattice.IsRelUniformlyClosed.comap_rieszHom`,
  `VectorLattice.relUniformClosure`, `VectorLattice.subset_relUniformClosure`,
  `VectorLattice.isRelUniformlyClosed_relUniformClosure`, `VectorLattice.relUniformClosure_minimal`,
  `VectorLattice.relUniformClosure_mono`, `VectorLattice.relUniformClosure_eq_self_iff`,
  `VectorLattice.relUniformClosureSubspace`
- `VectorLattice.IsDedekindComplete.isRelUniformlyComplete`,
  `VectorLattice.IsRelUniformlyComplete.of_isRelUniformlyClosed`,
  `VectorLattice.IsRelUniformlyComplete.isRelUniformlyClosed_of_majorizes`
- `VectorLattice.uniformCompletion`, `VectorLattice.uniformCompletionHom`,
  `VectorLattice.uniformCompletionHom_injective`, `VectorLattice.uniformCompletionHom_le_iff`,
  `VectorLattice.majorizes_range_uniformCompletionHom`,
  `VectorLattice.isOrderDense_range_uniformCompletionHom`,
  `VectorLattice.isRelUniformlyComplete_uniformCompletion`,
  `VectorLattice.uniformCompletion_le_of_isRelUniformlyComplete`,
  `VectorLattice.uniformCompletion_eq_of_isRelUniformlyComplete_of_dense`
- `VectorLattice.isDedekindComplete_principalOrderIdeal`,
  `VectorLattice.DedekindCompletion.principalOrderIdealHom`,
  `VectorLattice.DedekindCompletion.principalOrderIdealHom_injective`,
  `VectorLattice.DedekindCompletion.principalOrderIdealHom_le_iff`,
  `VectorLattice.uniformCompletion_principalOrderIdeal_subset`
- `VectorLattice.uniformCompletion_eq_top_real`, `VectorLattice.isRelUniformlyClosed_rat_iff`,
  `VectorLattice.isRelUniformlyComplete_uniformCompletion_real`

## References

* Elmiloud Chil, *About the relatively uniform completion of a principal ideal*,
  arXiv:2507.01507 (2025) (source licensed under CC0 1.0).
-/

public section

namespace VectorLattice

open PaperLib (RieszHom)
open PaperLib.VectorLattice

/-! ### Section 1: Relatively Uniform Convergence and Archimedean Uniqueness -/

section RelUniformConvergence

section Defs
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- A sequence `x : ℕ → E` converges *relatively uniformly* to `a : E` if there exists a
nonnegative regulator `u : E` (`0 ≤ u`) such that `x` converges `u`-uniformly to `a`. -/
def IsRelUniformlyConvergent (x : ℕ → E) (a : E) : Prop :=
  ∃ u : E, IsUniformlyConvergentWithin x a u

/-- Definitional unfolding of `VectorLattice.IsRelUniformlyConvergent`. -/
lemma isRelUniformlyConvergent_def (x : ℕ → E) (a : E) :
    IsRelUniformlyConvergent x a = (∃ u : E, IsUniformlyConvergentWithin x a u) := by rfl

/-- Unfolding characterization of `VectorLattice.IsRelUniformlyConvergent`. -/
@[simp, grind =]
lemma isRelUniformlyConvergent_iff {x : ℕ → E} {a : E} :
    IsRelUniformlyConvergent x a ↔ ∃ u : E, IsUniformlyConvergentWithin x a u := by rfl

/-- Constructor from `IsUniformlyConvergentWithin`. -/
theorem IsRelUniformlyConvergent.of_within {x : ℕ → E} {a u : E}
    (h : IsUniformlyConvergentWithin x a u) : IsRelUniformlyConvergent x a :=
  ⟨u, h⟩

/-- Dot-notation constructor from `IsUniformlyConvergentWithin`. -/
theorem IsUniformlyConvergentWithin.isRelUniformlyConvergent {x : ℕ → E} {a u : E}
    (h : IsUniformlyConvergentWithin x a u) : IsRelUniformlyConvergent x a :=
  ⟨u, h⟩

/-- Relatively uniform convergence is preserved by negation. -/
theorem IsRelUniformlyConvergent.neg {x : ℕ → E} {a : E}
    (hx : IsRelUniformlyConvergent x a) :
    IsRelUniformlyConvergent (fun n ↦ -x n) (-a) := by
  obtain ⟨u, hu0, hu⟩ := hx
  refine ⟨u, hu0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hEq : -x n - -a = -(x n - a) := by abel
  rw [hEq, abs_neg]
  exact hN n hn

end Defs

section OrderedGroup
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- Every constant sequence converges relatively uniformly to its constant value. -/
theorem isRelUniformlyConvergent_const (a : E) :
    IsRelUniformlyConvergent (fun _ : ℕ ↦ a) a := by
  refine ⟨0, le_rfl, fun _ _ ↦ ⟨0, fun _ _ ↦ ?_⟩⟩
  rw [sub_self, abs_zero, smul_zero]

omit [Module ℝ E] in
private lemma abs_sup_sub_sup_le (x y a b : E) :
    |(x ⊔ y) - (a ⊔ b)| ≤ |x - a| + |y - b| := by
  have h1 : (x ⊔ y) - (a ⊔ b) ≤ |x - a| + |y - b| := by
    refine sub_le_iff_le_add'.mpr (sup_le ?_ ?_)
    · calc x = a + (x - a) := (add_sub_cancel a x).symm
        _ ≤ (a ⊔ b) + |x - a| := add_le_add le_sup_left (le_abs_self _)
        _ ≤ (a ⊔ b) + (|x - a| + |y - b|) := by
          rw [← add_assoc]
          exact le_add_of_nonneg_right (abs_nonneg _)
    · calc y = b + (y - b) := (add_sub_cancel b y).symm
        _ ≤ (a ⊔ b) + |y - b| := add_le_add le_sup_right (le_abs_self _)
        _ ≤ (a ⊔ b) + (|x - a| + |y - b|) := by
          rw [add_comm |x - a| |y - b|, ← add_assoc]
          exact le_add_of_nonneg_right (abs_nonneg _)
  have h2 : (a ⊔ b) - (x ⊔ y) ≤ |x - a| + |y - b| := by
    refine sub_le_iff_le_add'.mpr (sup_le ?_ ?_)
    · calc a = x + (a - x) := (add_sub_cancel x a).symm
        _ ≤ (x ⊔ y) + |a - x| := add_le_add le_sup_left (le_abs_self _)
        _ = (x ⊔ y) + |x - a| := by rw [abs_sub_comm]
        _ ≤ (x ⊔ y) + (|x - a| + |y - b|) := by
          rw [← add_assoc]
          exact le_add_of_nonneg_right (abs_nonneg _)
    · calc b = y + (b - y) := (add_sub_cancel y b).symm
        _ ≤ (x ⊔ y) + |b - y| := add_le_add le_sup_right (le_abs_self _)
        _ = (x ⊔ y) + |y - b| := by rw [abs_sub_comm]
        _ ≤ (x ⊔ y) + (|x - a| + |y - b|) := by
          rw [add_comm |x - a| |y - b|, ← add_assoc]
          exact le_add_of_nonneg_right (abs_nonneg _)
  have hneg : -((x ⊔ y) - (a ⊔ b)) = (a ⊔ b) - (x ⊔ y) := neg_sub _ _
  exact sup_le h1 (hneg ▸ h2)

/-- Every `u`-uniformly convergent sequence is `u`-uniformly Cauchy. -/
theorem IsUniformlyConvergentWithin.isUniformlyCauchyWithin {x : ℕ → E} {a u : E}
    (h : IsUniformlyConvergentWithin x a u) : IsUniformlyCauchyWithin x u := by
  obtain ⟨hu0, hu⟩ := h
  refine ⟨hu0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  calc |x m - x n| = |(x m - a) + (a - x n)| := by abel_nf
    _ ≤ |x m - a| + |a - x n| := abs_add_le _ _
    _ = |x m - a| + |x n - a| := by rw [abs_sub_comm a (x n)]
    _ ≤ (ε / 2) • u + (ε / 2) • u := add_le_add (hN m hm) (hN n hn)
    _ = ε • u := by rw [← add_smul, add_halves]

/-- Bundled `RieszHom` preserves `u`-uniform convergence. -/
theorem IsUniformlyConvergentWithin.map {F : Type*} [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [Module ℝ F] (f : RieszHom ℝ E F) {x : ℕ → E} {a u : E}
    (h : IsUniformlyConvergentWithin x a u) :
    IsUniformlyConvergentWithin (fun n ↦ f (x n)) (f a) (f u) := by
  obtain ⟨hu0, hu⟩ := h
  refine ⟨by simpa using f.toPositiveLinearMap.monotone hu0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← map_sub, ← RieszHom.map_abs, ← map_smul]
  exact f.toPositiveLinearMap.monotone (hN n hn)

/-- Bundled `RieszHom` preserves relatively uniform convergence. -/
theorem IsRelUniformlyConvergent.map {F : Type*} [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [Module ℝ F] (f : RieszHom ℝ E F) {x : ℕ → E} {a : E}
    (hx : IsRelUniformlyConvergent x a) :
    IsRelUniformlyConvergent (fun n ↦ f (x n)) (f a) := by
  obtain ⟨u, hu⟩ := hx
  exact ⟨f u, IsUniformlyConvergentWithin.map f hu⟩

/-- Relatively uniform convergence is preserved by addition. -/
theorem IsRelUniformlyConvergent.add {x y : ℕ → E} {a b : E}
    (hx : IsRelUniformlyConvergent x a) (hy : IsRelUniformlyConvergent y b) :
    IsRelUniformlyConvergent (fun n ↦ x n + y n) (a + b) := by
  obtain ⟨u₁, hu₁0, hu₁⟩ := hx
  obtain ⟨u₂, hu₂0, hu₂⟩ := hy
  refine ⟨u₁ + u₂, add_nonneg hu₁0 hu₂0, fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hu₁ ε hε
  obtain ⟨N₂, hN₂⟩ := hu₂ ε hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  calc |x n + y n - (a + b)| = |(x n - a) + (y n - b)| := by abel_nf
    _ ≤ |x n - a| + |y n - b| := abs_add_le _ _
    _ ≤ ε • u₁ + ε • u₂ :=
      add_le_add (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ n ((le_max_right _ _).trans hn))
    _ = ε • (u₁ + u₂) := (smul_add ε u₁ u₂).symm

/-- Relatively uniform convergence is preserved by subtraction. -/
theorem IsRelUniformlyConvergent.sub {x y : ℕ → E} {a b : E}
    (hx : IsRelUniformlyConvergent x a) (hy : IsRelUniformlyConvergent y b) :
    IsRelUniformlyConvergent (fun n ↦ x n - y n) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Relatively uniform convergence is preserved by real scalar multiplication. -/
theorem IsRelUniformlyConvergent.smul [PosSMulMono ℝ E] (r : ℝ) {x : ℕ → E} {a : E}
    (hx : IsRelUniformlyConvergent x a) :
    IsRelUniformlyConvergent (fun n ↦ r • x n) (r • a) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa only [zero_smul] using isRelUniformlyConvergent_const (0 : E)
  · obtain ⟨u, hu0, hu⟩ := hx
    have hrpos : 0 < |r| := abs_pos.mpr hr
    refine ⟨u, hu0, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hu (ε / |r|) (div_pos hε hrpos)
    refine ⟨N, fun n hn ↦ ?_⟩
    calc |r • x n - r • a| = |r • (x n - a)| := by rw [← smul_sub]
      _ = |r| • |x n - a| := VectorLattice.abs_smul r (x n - a)
      _ ≤ |r| • ((ε / |r|) • u) := smul_le_smul_of_nonneg_left (hN n hn) hrpos.le
      _ = (|r| * (ε / |r|)) • u := smul_smul _ _ _
      _ = ε • u := by rw [mul_div_cancel₀ ε hrpos.ne']

/-- Relatively uniform convergence is preserved by binary joins `⊔`. -/
theorem IsRelUniformlyConvergent.sup {x y : ℕ → E} {a b : E}
    (hx : IsRelUniformlyConvergent x a) (hy : IsRelUniformlyConvergent y b) :
    IsRelUniformlyConvergent (fun n ↦ x n ⊔ y n) (a ⊔ b) := by
  obtain ⟨u₁, hu₁0, hu₁⟩ := hx
  obtain ⟨u₂, hu₂0, hu₂⟩ := hy
  refine ⟨u₁ + u₂, add_nonneg hu₁0 hu₂0, fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hu₁ ε hε
  obtain ⟨N₂, hN₂⟩ := hu₂ ε hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  calc |(x n ⊔ y n) - (a ⊔ b)| ≤ |x n - a| + |y n - b| := abs_sup_sub_sup_le _ _ _ _
    _ ≤ ε • u₁ + ε • u₂ :=
      add_le_add (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ n ((le_max_right _ _).trans hn))
    _ = ε • (u₁ + u₂) := (smul_add ε u₁ u₂).symm

/-- Relatively uniform convergence is preserved by binary meets `⊓`. -/
theorem IsRelUniformlyConvergent.inf {x y : ℕ → E} {a b : E}
    (hx : IsRelUniformlyConvergent x a) (hy : IsRelUniformlyConvergent y b) :
    IsRelUniformlyConvergent (fun n ↦ x n ⊓ y n) (a ⊓ b) := by
  have h := (hx.neg.sup hy.neg).neg
  simpa only [neg_sup, neg_neg] using h

/-- Relatively uniform convergence is preserved by lattice moduli `|·|`. -/
theorem IsRelUniformlyConvergent.abs {x : ℕ → E} {a : E}
    (hx : IsRelUniformlyConvergent x a) :
    IsRelUniformlyConvergent (fun n ↦ |x n|) |a| :=
  hx.sup hx.neg

/-- In an Archimedean real vector lattice, relatively uniform limits are unique. -/
theorem IsRelUniformlyConvergent.eq_of_isArchimedean [PosSMulMono ℝ E]
    [IsArchimedeanLatticeGroup E] {x : ℕ → E} {a b : E}
    (hx : IsRelUniformlyConvergent x a) (hy : IsRelUniformlyConvergent x b) : a = b := by
  obtain ⟨u₁, hu₁0, hu₁⟩ := hx
  obtain ⟨u₂, hu₂0, hu₂⟩ := hy
  refine IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul (add_nonneg hu₁0 hu₂0) fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := hu₁ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hu₂ (ε / 2) (half_pos hε)
  let n : ℕ := max N₁ N₂
  calc |a - b| = |(a - x n) + (x n - b)| := by abel_nf
    _ ≤ |a - x n| + |x n - b| := abs_add_le _ _
    _ = |x n - a| + |x n - b| := by rw [abs_sub_comm a (x n)]
    _ ≤ (ε / 2) • u₁ + (ε / 2) • u₂ :=
      add_le_add (hN₁ n (le_max_left _ _)) (hN₂ n (le_max_right _ _))
    _ = (ε / 2) • (u₁ + u₂) := (smul_add (ε / 2) u₁ u₂).symm
    _ ≤ ε • (u₁ + u₂) :=
      smul_le_smul_of_nonneg_right (half_le_self hε.le) (add_nonneg hu₁0 hu₂0)

/-- Conversely, uniqueness of relatively uniform limits implies the Archimedean property. -/
theorem isArchimedean_of_unique_relUniform_limit [PosSMulMono ℝ E]
    (huniq : ∀ (x : ℕ → E) (a b : E),
      IsRelUniformlyConvergent x a → IsRelUniformlyConvergent x b → a = b) :
    IsArchimedeanLatticeGroup E := by
  rw [isArchimedeanLatticeGroup_iff]
  intro x y hx0 hy0 hb
  refine huniq (fun _ : ℕ ↦ x) x 0 (isRelUniformlyConvergent_const x) ⟨y, hy0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ε⁻¹
  let M : ℕ := max N 1
  have hMpos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right N 1))
  have hMinv : (M : ℝ)⁻¹ ≤ ε :=
    inv_le_of_inv_le₀ hε (hN.trans (Nat.cast_le.mpr (le_max_left N 1)))
  refine ⟨0, fun _ _ ↦ ?_⟩
  rw [sub_zero, abs_of_nonneg hx0]
  have hMx : (M : ℝ) • x ≤ y := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hb M
  calc x = (M : ℝ)⁻¹ • ((M : ℝ) • x) := (inv_smul_smul₀ hMpos.ne' x).symm
    _ ≤ (M : ℝ)⁻¹ • y := smul_le_smul_of_nonneg_left hMx (inv_nonneg.mpr hMpos.le)
    _ ≤ ε • y := smul_le_smul_of_nonneg_right hMinv hy0

end OrderedGroup

end RelUniformConvergence

/-! ### Section 2: Relatively Uniformly Closed Sets, Closures, and Riesz Subspaces -/

section RelUniformClosure

section Basic
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- A subset `D : Set E` is *relatively uniformly closed* if every relatively uniform limit in `E`
of a sequence taking values in `D` lies in `D`. -/
def IsRelUniformlyClosed (D : Set E) : Prop :=
  ∀ (x : ℕ → E) (a u : E), (∀ n, x n ∈ D) → IsUniformlyConvergentWithin x a u → a ∈ D

/-- Definitional unfolding of `VectorLattice.IsRelUniformlyClosed`. -/
lemma isRelUniformlyClosed_def (D : Set E) :
    IsRelUniformlyClosed D =
      (∀ (x : ℕ → E) (a u : E), (∀ n, x n ∈ D) → IsUniformlyConvergentWithin x a u → a ∈ D) := by
  rfl

/-- Unfolding characterization of `VectorLattice.IsRelUniformlyClosed`. -/
@[simp, grind =]
lemma isRelUniformlyClosed_iff {D : Set E} :
    IsRelUniformlyClosed D ↔
      ∀ (x : ℕ → E) (a u : E), (∀ n, x n ∈ D) → IsUniformlyConvergentWithin x a u → a ∈ D := by
  rfl

/-- Characterization of `IsRelUniformlyClosed` in terms of `IsRelUniformlyConvergent`. -/
theorem isRelUniformlyClosed_iff_isRelUniformlyConvergent {D : Set E} :
    IsRelUniformlyClosed D ↔
      ∀ (x : ℕ → E) (a : E), (∀ n, x n ∈ D) → IsRelUniformlyConvergent x a → a ∈ D :=
  ⟨fun h x a hx ⟨u, hu⟩ ↦ h x a u hx hu, fun h x a u hx hu ↦ h x a hx ⟨u, hu⟩⟩

/-- `Set.univ` is relatively uniformly closed. -/
theorem isRelUniformlyClosed_univ : IsRelUniformlyClosed (Set.univ : Set E) :=
  fun _ _ _ _ _ ↦ trivial

/-- Arbitrary intersections (`Set.sInter`) of relatively uniformly closed sets are relatively
uniformly closed. -/
theorem isRelUniformlyClosed_sInter {𝒟 : Set (Set E)}
    (h𝒟 : ∀ D ∈ 𝒟, IsRelUniformlyClosed D) : IsRelUniformlyClosed (⋂₀ 𝒟) :=
  fun x a u hx hu D hD ↦ h𝒟 D hD x a u (fun n ↦ hx n D hD) hu

/-- Indexed intersections (`Set.iInter`) of relatively uniformly closed sets are relatively
uniformly closed. -/
theorem isRelUniformlyClosed_iInter {ι : Sort*} {D : ι → Set E}
    (hD : ∀ i, IsRelUniformlyClosed (D i)) : IsRelUniformlyClosed (⋂ i, D i) :=
  fun x a u hx hu ↦ Set.mem_iInter.mpr fun i ↦
    hD i x a u (fun n ↦ Set.mem_iInter.mp (hx n) i) hu

/-- Binary intersections of relatively uniformly closed sets are relatively uniformly closed. -/
theorem IsRelUniformlyClosed.inter {D₁ D₂ : Set E}
    (h₁ : IsRelUniformlyClosed D₁) (h₂ : IsRelUniformlyClosed D₂) :
    IsRelUniformlyClosed (D₁ ∩ D₂) :=
  fun x a u hx hu ↦ ⟨h₁ x a u (fun n ↦ (hx n).1) hu, h₂ x a u (fun n ↦ (hx n).2) hu⟩

/-- Preimages of relatively uniformly closed sets under a `RieszHom` are relatively uniformly
closed. -/
theorem IsRelUniformlyClosed.comap_rieszHom [IsOrderedAddMonoid E]
    {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    (f : RieszHom ℝ E F) {D : Set F} (hD : IsRelUniformlyClosed D) :
    IsRelUniformlyClosed (f ⁻¹' D) :=
  fun x a u hx hu ↦ hD (fun n ↦ f (x n)) (f a) (f u) hx (IsUniformlyConvergentWithin.map f hu)

/-- The *relatively uniform closure* of `S : Set E`: the smallest relatively uniformly closed
subset of `E` containing `S`. -/
def relUniformClosure (S : Set E) : Set E :=
  ⋂₀ {D : Set E | S ⊆ D ∧ IsRelUniformlyClosed D}

/-- Definitional unfolding of `VectorLattice.relUniformClosure`. -/
lemma relUniformClosure_def (S : Set E) :
    relUniformClosure S = ⋂₀ {D : Set E | S ⊆ D ∧ IsRelUniformlyClosed D} := by rfl

/-- Membership characterization for `VectorLattice.relUniformClosure`. -/
theorem mem_relUniformClosure_iff {S : Set E} {a : E} :
    a ∈ relUniformClosure S ↔ ∀ D : Set E, S ⊆ D → IsRelUniformlyClosed D → a ∈ D := by
  rw [relUniformClosure_def, Set.mem_sInter]
  exact ⟨fun h D hSD hD ↦ h D ⟨hSD, hD⟩, fun h D ⟨hSD, hD⟩ ↦ h D hSD hD⟩

/-- Every subset is contained in its relatively uniform closure. -/
theorem subset_relUniformClosure (S : Set E) : S ⊆ relUniformClosure S :=
  fun _ hx _ ⟨hSD, _⟩ ↦ hSD hx

/-- `relUniformClosure S` is relatively uniformly closed. -/
theorem isRelUniformlyClosed_relUniformClosure (S : Set E) :
    IsRelUniformlyClosed (relUniformClosure S) :=
  isRelUniformlyClosed_sInter fun _ ⟨_, hD⟩ ↦ hD

/-- Minimality of `relUniformClosure S`: any relatively uniformly closed superset of `S` contains
`relUniformClosure S`. -/
theorem relUniformClosure_minimal {S D : Set E} (hSD : S ⊆ D) (hD : IsRelUniformlyClosed D) :
    relUniformClosure S ⊆ D :=
  fun _ ha ↦ mem_relUniformClosure_iff.mp ha D hSD hD

/-- Monotonicity of `relUniformClosure`. -/
theorem relUniformClosure_mono {S T : Set E} (hST : S ⊆ T) :
    relUniformClosure S ⊆ relUniformClosure T :=
  relUniformClosure_minimal (hST.trans (subset_relUniformClosure T))
    (isRelUniformlyClosed_relUniformClosure T)

/-- `relUniformClosure D = D` if and only if `D` is relatively uniformly closed. -/
theorem relUniformClosure_eq_self_iff {D : Set E} :
    relUniformClosure D = D ↔ IsRelUniformlyClosed D :=
  ⟨fun h ↦ h ▸ isRelUniformlyClosed_relUniformClosure D,
    fun h ↦ Set.Subset.antisymm (relUniformClosure_minimal Set.Subset.rfl h)
      (subset_relUniformClosure D)⟩

end Basic

section SubspaceClosure
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

omit [PosSMulMono ℝ E] in
private lemma isRelUniformlyClosed_preimage_add_left (S : Set E) (c : E) :
    IsRelUniformlyClosed {x : E | c + x ∈ relUniformClosure S} := by
  rw [isRelUniformlyClosed_iff_isRelUniformlyConvergent]
  intro x a hx hconv
  exact (isRelUniformlyClosed_iff_isRelUniformlyConvergent.mp
    (isRelUniformlyClosed_relUniformClosure S))
    (fun n ↦ c + x n) (c + a) hx ((isRelUniformlyConvergent_const c).add hconv)

omit [PosSMulMono ℝ E] in
private lemma isRelUniformlyClosed_preimage_add_right (S : Set E) (c : E) :
    IsRelUniformlyClosed {x : E | x + c ∈ relUniformClosure S} := by
  rw [isRelUniformlyClosed_iff_isRelUniformlyConvergent]
  intro x a hx hconv
  exact (isRelUniformlyClosed_iff_isRelUniformlyConvergent.mp
    (isRelUniformlyClosed_relUniformClosure S))
    (fun n ↦ x n + c) (a + c) hx (hconv.add (isRelUniformlyConvergent_const c))

omit [PosSMulMono ℝ E] in
private lemma isRelUniformlyClosed_preimage_sup_left (S : Set E) (c : E) :
    IsRelUniformlyClosed {x : E | c ⊔ x ∈ relUniformClosure S} := by
  rw [isRelUniformlyClosed_iff_isRelUniformlyConvergent]
  intro x a hx hconv
  exact (isRelUniformlyClosed_iff_isRelUniformlyConvergent.mp
    (isRelUniformlyClosed_relUniformClosure S))
    (fun n ↦ c ⊔ x n) (c ⊔ a) hx ((isRelUniformlyConvergent_const c).sup hconv)

omit [PosSMulMono ℝ E] in
private lemma isRelUniformlyClosed_preimage_sup_right (S : Set E) (c : E) :
    IsRelUniformlyClosed {x : E | x ⊔ c ∈ relUniformClosure S} := by
  rw [isRelUniformlyClosed_iff_isRelUniformlyConvergent]
  intro x a hx hconv
  exact (isRelUniformlyClosed_iff_isRelUniformlyConvergent.mp
    (isRelUniformlyClosed_relUniformClosure S))
    (fun n ↦ x n ⊔ c) (a ⊔ c) hx (hconv.sup (isRelUniformlyConvergent_const c))

/-- The relatively uniform closure of a `RieszSubspace E`, bundled as a `RieszSubspace E`. -/
def relUniformClosureSubspace (L : RieszSubspace E) : RieszSubspace E where
  carrier := relUniformClosure (L : Set E)
  zero_mem' := subset_relUniformClosure (L : Set E) L.zero_mem
  add_mem' {x y} hx hy := by
    have hL_sub : (L : Set E) ⊆ {z : E | z + y ∈ relUniformClosure (L : Set E)} := by
      intro x₀ hx₀
      have hL_sub₀ : (L : Set E) ⊆ {w : E | x₀ + w ∈ relUniformClosure (L : Set E)} :=
        fun y₀ hy₀ ↦ subset_relUniformClosure (L : Set E) (L.add_mem hx₀ hy₀)
      exact relUniformClosure_minimal hL_sub₀
        (isRelUniformlyClosed_preimage_add_left (L : Set E) x₀) hy
    exact relUniformClosure_minimal hL_sub
      (isRelUniformlyClosed_preimage_add_right (L : Set E) y) hx
  smul_mem' r {x} hx := by
    have hclosed : IsRelUniformlyClosed {z : E | r • z ∈ relUniformClosure (L : Set E)} := by
      rw [isRelUniformlyClosed_iff_isRelUniformlyConvergent]
      intro y a hy hconv
      exact (isRelUniformlyClosed_iff_isRelUniformlyConvergent.mp
        (isRelUniformlyClosed_relUniformClosure (L : Set E)))
        (fun n ↦ r • y n) (r • a) hy (hconv.smul r)
    have hL_sub : (L : Set E) ⊆ {z : E | r • z ∈ relUniformClosure (L : Set E)} :=
      fun x₀ hx₀ ↦ subset_relUniformClosure (L : Set E) (L.smul_mem r hx₀)
    exact relUniformClosure_minimal hL_sub hclosed hx
  sup_mem' {x y} hx hy := by
    have hL_sub : (L : Set E) ⊆ {z : E | z ⊔ y ∈ relUniformClosure (L : Set E)} := by
      intro x₀ hx₀
      have hL_sub₀ : (L : Set E) ⊆ {w : E | x₀ ⊔ w ∈ relUniformClosure (L : Set E)} :=
        fun y₀ hy₀ ↦ subset_relUniformClosure (L : Set E) (L.sup_mem hx₀ hy₀)
      exact relUniformClosure_minimal hL_sub₀
        (isRelUniformlyClosed_preimage_sup_left (L : Set E) x₀) hy
    exact relUniformClosure_minimal hL_sub
      (isRelUniformlyClosed_preimage_sup_right (L : Set E) y) hx

/-- Definitional unfolding of `VectorLattice.relUniformClosureSubspace`. -/
lemma relUniformClosureSubspace_def (L : RieszSubspace E) :
    (relUniformClosureSubspace L : Set E) = relUniformClosure (L : Set E) := by rfl

/-- Coercion of `relUniformClosureSubspace L` to `Set E` is `relUniformClosure (L : Set E)`. -/
@[simp, grind =]
lemma coe_relUniformClosureSubspace (L : RieszSubspace E) :
    (relUniformClosureSubspace L : Set E) = relUniformClosure (L : Set E) := by rfl

/-- Membership in `relUniformClosureSubspace L`. -/
@[simp, grind =]
lemma mem_relUniformClosureSubspace {L : RieszSubspace E} {x : E} :
    x ∈ relUniformClosureSubspace L ↔ x ∈ relUniformClosure (L : Set E) := by rfl

/-- Every Riesz subspace is contained in its relatively uniform closure. -/
theorem le_relUniformClosureSubspace (L : RieszSubspace E) : L ≤ relUniformClosureSubspace L :=
  subset_relUniformClosure (L : Set E)

/-- Monotonicity of `relUniformClosureSubspace`. -/
theorem relUniformClosureSubspace_mono {L₁ L₂ : RieszSubspace E} (h : L₁ ≤ L₂) :
    relUniformClosureSubspace L₁ ≤ relUniformClosureSubspace L₂ :=
  relUniformClosure_mono h

/-- Minimality of `relUniformClosureSubspace L` among relatively uniformly closed Riesz
subspaces containing `L`. -/
theorem relUniformClosureSubspace_minimal {L F : RieszSubspace E} (hLF : L ≤ F)
    (hF : IsRelUniformlyClosed (F : Set E)) :
    relUniformClosureSubspace L ≤ F :=
  relUniformClosure_minimal hLF hF

/-- `relUniformClosureSubspace L` is relatively uniformly closed. -/
theorem isRelUniformlyClosed_relUniformClosureSubspace (L : RieszSubspace E) :
    IsRelUniformlyClosed (relUniformClosureSubspace L : Set E) :=
  isRelUniformlyClosed_relUniformClosure (L : Set E)

/-- `relUniformClosureSubspace L = L` if and only if `L` is relatively uniformly closed. -/
theorem relUniformClosureSubspace_eq_self_iff {L : RieszSubspace E} :
    relUniformClosureSubspace L = L ↔ IsRelUniformlyClosed (L : Set E) :=
  ⟨fun h ↦ h ▸ isRelUniformlyClosed_relUniformClosureSubspace L,
    fun h ↦ SetLike.coe_injective (relUniformClosure_eq_self_iff.mpr h)⟩

end SubspaceClosure

end RelUniformClosure

/-! ### Section 3: Relative Uniform Completeness in Dedekind Complete Spaces -/

section DedekindRelUniformComplete

private lemma exists_bdd_prefix {L : Type*} [Lattice L] (x : ℕ → L) :
    ∀ N : ℕ, ∃ B U : L, ∀ k ≤ N, B ≤ x k ∧ x k ≤ U
  | 0 => ⟨x 0, x 0, fun k hk ↦ by
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact ⟨le_rfl, le_rfl⟩⟩
  | N + 1 => by
      obtain ⟨B, U, hBU⟩ := exists_bdd_prefix x N
      refine ⟨B ⊓ x (N + 1), U ⊔ x (N + 1), fun k hk ↦ ?_⟩
      rcases Nat.of_le_succ hk with hk' | rfl
      · exact ⟨inf_le_left.trans (hBU k hk').1, (hBU k hk').2.trans le_sup_left⟩
      · exact ⟨inf_le_right, le_sup_right⟩

/-- Every Dedekind complete real vector lattice is relatively uniformly complete. -/
theorem IsDedekindComplete.isRelUniformlyComplete {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] [Module ℝ L] (hD : IsDedekindComplete L) :
    IsRelUniformlyComplete L := by
  intro x u ⟨hu0, hC⟩
  obtain ⟨N₀, hN₀⟩ := hC 1 one_pos
  obtain ⟨B₀, U₀, hBU₀⟩ := exists_bdd_prefix x N₀
  let M_lo : L := (x N₀ - u) ⊓ B₀
  let M_up : L := (x N₀ + u) ⊔ U₀
  have h_bdd : ∀ k : ℕ, M_lo ≤ x k ∧ x k ≤ M_up := fun k ↦ by
    rcases le_total k N₀ with hk | hk
    · exact ⟨inf_le_right.trans (hBU₀ k hk).1, (hBU₀ k hk).2.trans le_sup_right⟩
    · have hdiff : |x k - x N₀| ≤ u := by simpa using hN₀ k hk N₀ le_rfl
      have h1 : x k ≤ x N₀ + u := sub_le_iff_le_add'.mp ((le_abs_self _).trans hdiff)
      have h2 : x N₀ - u ≤ x k := by
        have hneg : x N₀ - x k ≤ u := by
          rw [← neg_sub]
          exact (neg_le_abs _).trans hdiff
        exact sub_le_comm.mp hneg
      exact ⟨inf_le_left.trans h2, h1.trans le_sup_left⟩
  let T : ℕ → Set L := fun n ↦ {y : L | ∃ k ≥ n, y = x k}
  have hs_ex : ∀ n : ℕ, ∃ s : L, IsLUB (T n) s := fun n ↦
    hD.exists_isLUB ⟨x n, n, le_rfl, rfl⟩ ⟨M_up, by rintro _ ⟨k, _, rfl⟩; exact (h_bdd k).2⟩
  choose s hs using hs_ex
  have hs_bdd : BddBelow (Set.range s) := ⟨M_lo, by
    rintro _ ⟨n, rfl⟩
    exact (h_bdd n).1.trans ((hs n).1 ⟨n, le_rfl, rfl⟩)⟩
  obtain ⟨a, ha⟩ := hD.exists_isGLB (Set.range_nonempty s) hs_bdd
  refine ⟨a, hu0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hC ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h_upper : a - x n ≤ ε • u := by
    have hsn : s n ≤ x n + ε • u := (hs n).2 (by
      rintro _ ⟨k, hkn, rfl⟩
      have hdiff : |x k - x n| ≤ ε • u := hN k (hn.trans hkn) n hn
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hdiff))
    exact sub_le_iff_le_add'.mpr ((ha.1 ⟨n, rfl⟩).trans hsn)
  have h_lower : x n - a ≤ ε • u := by
    have hle_a : x n - ε • u ≤ a := ha.2 (by
      rintro _ ⟨m, rfl⟩
      let k : ℕ := max m n
      have hdiff : |x n - x k| ≤ ε • u := hN n hn k (hn.trans (le_max_right m n))
      have hxk : x n - ε • u ≤ x k := sub_le_comm.mp ((le_abs_self _).trans hdiff)
      exact hxk.trans ((hs m).1 ⟨k, le_max_left m n, rfl⟩))
    exact sub_le_comm.mp hle_a
  have hneg : -(x n - a) = a - x n := neg_sub _ _
  exact sup_le h_lower (hneg ▸ h_upper)

/-- A relatively uniformly closed Riesz subspace of a relatively uniformly complete vector
lattice is relatively uniformly complete. -/
theorem IsRelUniformlyComplete.of_isRelUniformlyClosed {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] [Module ℝ L] (hL : IsRelUniformlyComplete L)
    {S : RieszSubspace L} (hS : IsRelUniformlyClosed (S : Set L)) :
    IsRelUniformlyComplete S := by
  intro x u ⟨hu0, hC⟩
  have hCL : IsUniformlyCauchyWithin (fun n ↦ (x n : L)) (u : L) :=
    ⟨Subtype.coe_le_coe.mp hu0, fun ε hε ↦ (hC ε hε).imp fun N hN m hm n hn ↦ by
      simpa only [RieszSubspace.coe_sub, RieszSubspace.coe_abs, RieszSubspace.coe_smul] using
        Subtype.coe_le_coe.mpr (hN m hm n hn)⟩
  obtain ⟨a, ha0, ha⟩ := hL _ _ hCL
  have haS : a ∈ S := hS (fun n ↦ (x n : L)) a (u : L) (fun n ↦ (x n).property) ⟨ha0, ha⟩
  refine ⟨⟨a, haS⟩, hu0, fun ε hε ↦ (ha ε hε).imp fun N hN n hn ↦ Subtype.coe_le_coe.mp ?_⟩
  simpa only [RieszSubspace.coe_sub, RieszSubspace.coe_abs, RieszSubspace.coe_smul] using hN n hn

/-- A majorizing, relatively uniformly complete Riesz subspace of an Archimedean real vector
lattice is relatively uniformly closed. -/
theorem IsRelUniformlyComplete.isRelUniformlyClosed_of_majorizes {L : Type*} [AddCommGroup L]
    [Lattice L] [IsOrderedAddMonoid L] [Module ℝ L] [PosSMulMono ℝ L]
    [IsArchimedeanLatticeGroup L] {F : RieszSubspace L} (hmaj : Majorizes (F : Set L))
    (hF : IsRelUniformlyComplete F) : IsRelUniformlyClosed (F : Set L) := by
  intro x a u hx ⟨hu0, hconv⟩
  obtain ⟨y, hyF, huy⟩ := hmaj u
  let w : L := |y|
  have hwF : w ∈ F := F.abs_mem hyF
  have huw : u ≤ w := huy.trans (le_abs_self y)
  have hw0 : (0 : F) ≤ ⟨w, hwF⟩ := Subtype.coe_le_coe.mp (hu0.trans huw)
  have hCauchy : IsUniformlyCauchyWithin (fun n ↦ (⟨x n, hx n⟩ : F)) ⟨w, hwF⟩ := by
    refine ⟨hw0, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hconv (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ Subtype.coe_le_coe.mp ?_⟩
    change |x m - x n| ≤ ε • w
    calc |x m - x n| = |(x m - a) + (a - x n)| := by abel_nf
      _ ≤ |x m - a| + |a - x n| := abs_add_le _ _
      _ = |x m - a| + |x n - a| := by rw [abs_sub_comm a (x n)]
      _ ≤ (ε / 2) • u + (ε / 2) • u := add_le_add (hN m hm) (hN n hn)
      _ = ε • u := by rw [← add_smul, add_halves]
      _ ≤ ε • w := smul_le_smul_of_nonneg_left huw hε.le
  obtain ⟨b, _, hb⟩ := hF _ _ hCauchy
  have hconv_b : IsUniformlyConvergentWithin x (b : L) w :=
    ⟨hu0.trans huw, fun ε hε ↦ (hb ε hε).imp fun N hN n hn ↦ by
      simpa only [RieszSubspace.coe_sub, RieszSubspace.coe_abs, RieszSubspace.coe_smul] using
        Subtype.coe_le_coe.mpr (hN n hn)⟩
  have hab : a = (b : L) :=
    (IsRelUniformlyConvergent.of_within ⟨hu0, hconv⟩).eq_of_isArchimedean
      (IsRelUniformlyConvergent.of_within hconv_b)
  exact hab ▸ b.property

end DedekindRelUniformComplete

/-! ### Section 4: Relatively Uniform Completion of an Archimedean Vector Lattice -/

section UniformCompletion

universe u

variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

namespace DedekindCompletion

/-- Canonical embedding `E → DedekindCompletion E` bundled as a
`RieszHom ℝ E (DedekindCompletion E)`. -/
noncomputable def ofRieszHom : RieszHom ℝ E (DedekindCompletion E) :=
  RieszHom.ofIsRieszHom of of_isLatticeHom

/-- Definitional unfolding of `DedekindCompletion.ofRieszHom`. -/
lemma ofRieszHom_def :
    (ofRieszHom : RieszHom ℝ E (DedekindCompletion E)) =
      RieszHom.ofIsRieszHom of of_isLatticeHom := by rfl

/-- Evaluating `DedekindCompletion.ofRieszHom` at `x` agrees with `DedekindCompletion.of x`. -/
@[simp, grind =]
lemma ofRieszHom_apply (x : E) :
    (ofRieszHom : RieszHom ℝ E (DedekindCompletion E)) x = of x := by rfl

/-- Underlying linear map of `DedekindCompletion.ofRieszHom`. -/
lemma ofRieszHom_toLinearMap :
    (ofRieszHom : RieszHom ℝ E (DedekindCompletion E)).toLinearMap = of := by rfl

end DedekindCompletion

variable (E) in
/-- The *relatively uniform completion* of an Archimedean real vector lattice `E`, realized as
the relatively uniform closure of the image of `E` inside `DedekindCompletion E`. -/
noncomputable def uniformCompletion : RieszSubspace (DedekindCompletion E) :=
  relUniformClosureSubspace (RieszSubspace.range DedekindCompletion.ofRieszHom)

/-- Definitional unfolding of `VectorLattice.uniformCompletion`. -/
lemma uniformCompletion_def :
    uniformCompletion E =
      relUniformClosureSubspace (RieszSubspace.range DedekindCompletion.ofRieszHom) := by rfl

/-- Membership characterization for `VectorLattice.uniformCompletion E`. -/
theorem mem_uniformCompletion_iff {A : DedekindCompletion E} :
    A ∈ uniformCompletion E ↔
      A ∈ relUniformClosure (Set.range (DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E)) :=
  Iff.rfl

/-- Canonical Riesz homomorphism `E → uniformCompletion E` factoring `DedekindCompletion.of`. -/
noncomputable def uniformCompletionHom : RieszHom ℝ E (uniformCompletion E) where
  toFun x := ⟨DedekindCompletion.of x, by
    exact le_relUniformClosureSubspace _ (RieszSubspace.mem_range_self _ x)⟩
  map_add' x y := Subtype.ext (map_add DedekindCompletion.of x y)
  map_smul' r x := Subtype.ext (map_smul DedekindCompletion.of r x)
  map_sup' x y := Subtype.ext (DedekindCompletion.of_sup x y)

/-- Definitional unfolding of `VectorLattice.uniformCompletionHom`. -/
lemma uniformCompletionHom_def :
    (uniformCompletionHom : RieszHom ℝ E (uniformCompletion E)) =
      { toFun := fun x ↦ ⟨DedekindCompletion.of x, by
          exact le_relUniformClosureSubspace _ (RieszSubspace.mem_range_self _ x)⟩
        map_add' := fun x y ↦ Subtype.ext (map_add DedekindCompletion.of x y)
        map_smul' := fun r x ↦ Subtype.ext (map_smul DedekindCompletion.of r x)
        map_sup' := fun x y ↦ Subtype.ext (DedekindCompletion.of_sup x y) } := by rfl

/-- Coercing `uniformCompletionHom x` to `DedekindCompletion E` yields `DedekindCompletion.of x`. -/
@[simp, grind =]
lemma coe_uniformCompletionHom_apply (x : E) :
    ((uniformCompletionHom x : uniformCompletion E) : DedekindCompletion E) =
      DedekindCompletion.of x := by rfl

/-- `VectorLattice.uniformCompletionHom` is injective. -/
theorem uniformCompletionHom_injective :
    Function.Injective (uniformCompletionHom (E := E)) := fun _ _ h ↦
  DedekindCompletion.of_injective (congrArg Subtype.val h)

/-- `VectorLattice.uniformCompletionHom` preserves and reflects order. -/
theorem uniformCompletionHom_le_iff {x y : E} :
    uniformCompletionHom x ≤ uniformCompletionHom y ↔ x ≤ y :=
  Subtype.coe_le_coe.symm.trans DedekindCompletion.of_le_iff

/-- The image of `E` under `uniformCompletionHom` majorizes `uniformCompletion E`. -/
theorem majorizes_range_uniformCompletionHom :
    Majorizes (RieszSubspace.range (uniformCompletionHom (E := E)) :
      Set (uniformCompletion E)) := by
  intro A
  obtain ⟨x, hx⟩ := DedekindCompletion.exists_of_ge (A : DedekindCompletion E)
  exact ⟨uniformCompletionHom x, RieszSubspace.mem_range_self _ x, Subtype.coe_le_coe.mp hx⟩

/-- The image of `E` under `uniformCompletionHom` is order dense in `uniformCompletion E`. -/
theorem isOrderDense_range_uniformCompletionHom :
    PaperLib.VectorLattice.IsOrderDense
      (RieszSubspace.range (uniformCompletionHom (E := E))).toSubmodule := by
  intro A hA
  obtain ⟨y, ⟨x, rfl⟩, hy0, hyA⟩ :=
    DedekindCompletion.isOrderDense_range_of (Subtype.coe_lt_coe.mpr hA)
  exact ⟨uniformCompletionHom x, RieszSubspace.mem_range_self _ x,
    Subtype.coe_lt_coe.mp hy0, Subtype.coe_le_coe.mp hyA⟩

/-- `VectorLattice.uniformCompletion E` is relatively uniformly complete. -/
theorem isRelUniformlyComplete_uniformCompletion :
    IsRelUniformlyComplete (uniformCompletion E) :=
  IsRelUniformlyComplete.of_isRelUniformlyClosed
    (IsDedekindComplete.isRelUniformlyComplete DedekindCompletion.instIsDedekindComplete)
    (isRelUniformlyClosed_relUniformClosureSubspace _)

/-- **Minimality of the relatively uniform completion**: any relatively uniformly complete Riesz
subspace `F` of `DedekindCompletion E` containing the image of `E` contains
`uniformCompletion E`. -/
theorem uniformCompletion_le_of_isRelUniformlyComplete {F : RieszSubspace (DedekindCompletion E)}
    (hrange : RieszSubspace.range DedekindCompletion.ofRieszHom ≤ F)
    (hF : IsRelUniformlyComplete F) :
    uniformCompletion E ≤ F := by
  have hmaj : Majorizes (F : Set (DedekindCompletion E)) := fun A ↦ by
    obtain ⟨x, hx⟩ := DedekindCompletion.exists_of_ge A
    exact ⟨DedekindCompletion.of x, hrange (RieszSubspace.mem_range_self _ x), hx⟩
  exact relUniformClosureSubspace_minimal hrange
    (IsRelUniformlyComplete.isRelUniformlyClosed_of_majorizes hmaj hF)

/-- **Uniqueness of the relatively uniform completion**: any relatively uniformly complete Riesz
subspace `F` of `DedekindCompletion E` containing `E` in which `E` is relatively uniformly dense
coincides with `uniformCompletion E`. -/
theorem uniformCompletion_eq_of_isRelUniformlyComplete_of_dense
    {F : RieszSubspace (DedekindCompletion E)}
    (hrange : RieszSubspace.range DedekindCompletion.ofRieszHom ≤ F)
    (hF : IsRelUniformlyComplete F)
    (hdense : ∀ A ∈ F, ∃ x : ℕ → DedekindCompletion E,
      (∀ n, x n ∈ RieszSubspace.range DedekindCompletion.ofRieszHom) ∧
      IsRelUniformlyConvergent x A) :
    uniformCompletion E = F := by
  refine le_antisymm (uniformCompletion_le_of_isRelUniformlyComplete hrange hF) fun A hAF ↦ ?_
  obtain ⟨x, hx, hconv⟩ := hdense A hAF
  exact (isRelUniformlyClosed_iff_isRelUniformlyConvergent.mp
    (isRelUniformlyClosed_relUniformClosureSubspace _))
    x A (fun n ↦ le_relUniformClosureSubspace _ (hx n)) hconv

/-- Bundled Riesz isomorphism `uniformCompletion E ≃ₗ F` onto any relatively uniformly complete
Riesz subspace `F` of `DedekindCompletion E` in which `E` is relatively uniformly dense. -/
noncomputable def uniformCompletionEquivOfDense {F : RieszSubspace (DedekindCompletion E)}
    (hrange : RieszSubspace.range DedekindCompletion.ofRieszHom ≤ F)
    (hF : IsRelUniformlyComplete F)
    (hdense : ∀ A ∈ F, ∃ x : ℕ → DedekindCompletion E,
      (∀ n, x n ∈ RieszSubspace.range DedekindCompletion.ofRieszHom) ∧
      IsRelUniformlyConvergent x A) :
    RieszEquiv ℝ (uniformCompletion E) F :=
  have hle : uniformCompletion E ≤ F :=
    uniformCompletion_le_of_isRelUniformlyComplete hrange hF
  have heq : uniformCompletion E = F :=
    uniformCompletion_eq_of_isRelUniformlyComplete_of_dense hrange hF hdense
  RieszEquiv.ofBijective (RieszSubspace.inclusion hle)
    ⟨RieszSubspace.inclusion_injective hle, fun y ↦ ⟨⟨y.val, heq ▸ y.property⟩, Subtype.ext rfl⟩⟩

end UniformCompletion

/-! ### Section 5: Principal Order Ideals and One-Sided Inclusion -/

section PrincipalOrderIdealCompletion

/-- Every principal order ideal in a Dedekind complete real vector lattice is Dedekind complete. -/
theorem isDedekindComplete_principalOrderIdeal {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] [Module ℝ L] [PosSMulMono ℝ L]
    (hL : IsDedekindComplete L) (y : L) :
    IsDedekindComplete (principalOrderIdeal y) := by
  refine isDedekindComplete_of_isOrderIdeal_range (principalOrderIdeal y).subtype.toLinearMap
    Subtype.coe_le_coe (fun _ _ ↦ rfl) ?_ hL
  have hrange : LinearMap.range (principalOrderIdeal y).subtype.toLinearMap =
      (principalOrderIdeal y).toSubmodule :=
    Submodule.range_subtype (principalOrderIdeal y).toSubmodule
  rw [hrange]
  exact isOrderIdeal_principalOrderIdeal y

namespace DedekindCompletion

universe u

variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- `principalOrderIdeal (DedekindCompletion.of x)` is Dedekind complete. -/
theorem isDedekindComplete_principalOrderIdeal_of (x : E) :
    IsDedekindComplete (principalOrderIdeal ((of : E →ₗ[ℝ] DedekindCompletion E) x)) :=
  isDedekindComplete_principalOrderIdeal instIsDedekindComplete _

private lemma of_mem_principalOrderIdeal_of {x y : E} (hy : y ∈ principalOrderIdeal x) :
    (of : E →ₗ[ℝ] DedekindCompletion E) y ∈ principalOrderIdeal (of x) := by
  obtain ⟨c, hc, hyc⟩ := mem_principalOrderIdeal_iff.mp hy
  refine mem_principalOrderIdeal_iff.mpr ⟨c, hc, ?_⟩
  rw [← of_abs, ← of_abs, ← map_smul]
  exact of_le_iff.mpr hyc

/-- Restriction of `DedekindCompletion.of` to the principal order ideal generated by `x`. -/
noncomputable def ofPrincipalOrderIdeal (x : E) :
    RieszHom ℝ (principalOrderIdeal x) (principalOrderIdeal (of x)) where
  toFun y := ⟨of y.val, by exact of_mem_principalOrderIdeal_of y.property⟩
  map_add' y z := Subtype.ext (map_add of y.val z.val)
  map_smul' r y := Subtype.ext (map_smul of r y.val)
  map_sup' y z := Subtype.ext (of_sup y.val z.val)

/-- Definitional unfolding of `DedekindCompletion.ofPrincipalOrderIdeal`. -/
lemma ofPrincipalOrderIdeal_def (x : E) :
    ofPrincipalOrderIdeal x =
      { toFun := fun y ↦ ⟨of y.val, by exact of_mem_principalOrderIdeal_of y.property⟩
        map_add' := fun y z ↦ Subtype.ext (map_add of y.val z.val)
        map_smul' := fun r y ↦ Subtype.ext (map_smul of r y.val)
        map_sup' := fun y z ↦ Subtype.ext (of_sup y.val z.val) } := by rfl

/-- Coercing `ofPrincipalOrderIdeal x y` to `DedekindCompletion E` yields `of y.1`. -/
lemma coe_ofPrincipalOrderIdeal_apply (x : E) (y : principalOrderIdeal x) :
    ((ofPrincipalOrderIdeal x y : principalOrderIdeal (of x)) : DedekindCompletion E) =
      of y.val := by rfl

/-- `DedekindCompletion.ofPrincipalOrderIdeal x` is injective. -/
theorem ofPrincipalOrderIdeal_injective (x : E) :
    Function.Injective (ofPrincipalOrderIdeal x) := fun _ _ h ↦
  Subtype.ext (of_injective (congrArg Subtype.val h))

/-- `DedekindCompletion.ofPrincipalOrderIdeal x` preserves and reflects order. -/
theorem ofPrincipalOrderIdeal_le_iff {x : E} {y z : principalOrderIdeal x} :
    ofPrincipalOrderIdeal x y ≤ ofPrincipalOrderIdeal x z ↔ y ≤ z :=
  Subtype.coe_le_coe.symm.trans (of_le_iff.trans Subtype.coe_le_coe)

/-- The image of `principalOrderIdeal x` majorizes
`principalOrderIdeal (DedekindCompletion.of x)`. -/
theorem majorizes_range_ofPrincipalOrderIdeal (x : E) :
    Majorizes (RieszSubspace.range (ofPrincipalOrderIdeal x) :
      Set (principalOrderIdeal (of x))) := by
  intro B
  obtain ⟨c, hc, hBc⟩ := mem_principalOrderIdeal_iff.mp B.property
  have hcx : c • |x| ∈ principalOrderIdeal x :=
    mem_principalOrderIdeal_iff.mpr ⟨c, hc, by rw [abs_of_nonneg (smul_nonneg hc (abs_nonneg x))]⟩
  refine ⟨ofPrincipalOrderIdeal x ⟨c • |x|, hcx⟩, RieszSubspace.mem_range_self _ _, ?_⟩
  refine Subtype.coe_le_coe.mp ((le_abs_self (B : DedekindCompletion E)).trans (hBc.trans ?_))
  rw [← of_abs, ← map_smul]
  rfl

/-- The image of `principalOrderIdeal x` is order dense in
`principalOrderIdeal (DedekindCompletion.of x)`. -/
theorem isOrderDense_range_ofPrincipalOrderIdeal (x : E) :
    PaperLib.VectorLattice.IsOrderDense
      (RieszSubspace.range (ofPrincipalOrderIdeal x)).toSubmodule := by
  intro B hB
  obtain ⟨y, ⟨z, rfl⟩, hz0, hzB⟩ := isOrderDense_range_of (Subtype.coe_lt_coe.mpr hB)
  obtain ⟨c, hc, hBc⟩ := mem_principalOrderIdeal_iff.mp B.property
  have hz_mem : z ∈ principalOrderIdeal x := by
    refine mem_principalOrderIdeal_iff.mpr ⟨c, hc, of_le_iff.mp ?_⟩
    rw [of_abs, abs_of_nonneg hz0.le, map_smul, of_abs]
    exact hzB.trans ((le_abs_self (B : DedekindCompletion E)).trans hBc)
  exact ⟨ofPrincipalOrderIdeal x ⟨z, hz_mem⟩, RieszSubspace.mem_range_self _ _,
    Subtype.coe_lt_coe.mp hz0, Subtype.coe_le_coe.mp hzB⟩

private noncomputable def idealCutEval (x : E) (A : DedekindCompletion (principalOrderIdeal x)) :
    DedekindCompletion E :=
  sSup ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) '' A.cut.left)

private lemma idealCutEval_bddAbove (x : E) (A : DedekindCompletion (principalOrderIdeal x)) :
    BddAbove ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) ''
      A.cut.left) := by
  obtain ⟨b₀, hb₀⟩ := A.right_nonempty
  refine ⟨of b₀.val, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact of_le_iff.mpr ((A.cut.upperBounds_left ▸ hb₀) ha)

private lemma isLUB_idealCutEval (x : E) (A : DedekindCompletion (principalOrderIdeal x)) :
    IsLUB ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) ''
      A.cut.left) (idealCutEval x A) :=
  isLUB_csSup (A.left_nonempty.image _) (idealCutEval_bddAbove x A)

private lemma isGLB_idealCutEval (x : E) (A : DedekindCompletion (principalOrderIdeal x)) :
    IsGLB ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) ''
      A.cut.right) (idealCutEval x A) := by
  refine ⟨?_, fun W hW ↦ ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    refine (isLUB_idealCutEval x A).2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact of_le_iff.mpr ((A.cut.upperBounds_left ▸ hb) ha)
  · refine (isLUB_principalCut_left W).2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a₀, ha₀⟩ := A.left_nonempty
    obtain ⟨b₀, hb₀⟩ := A.right_nonempty
    have hwb₀ : w ≤ b₀.val := of_le_iff.mp
      (((isLUB_principalCut_left W).1 ⟨w, hw, rfl⟩).trans (hW ⟨b₀, hb₀, rfl⟩))
    let z : E := (w ⊔ a₀.val) ⊓ b₀.val
    have ha₀z : a₀.val ≤ z := le_inf le_sup_right ((A.cut.upperBounds_left ▸ hb₀) ha₀)
    have hzb₀ : z ≤ b₀.val := inf_le_right
    have hz_mem : z ∈ principalOrderIdeal x := by
      have habs : |z| ≤ |(|a₀.val| ⊔ |b₀.val|)| := by
        rw [abs_of_nonneg (le_sup_of_le_left (abs_nonneg a₀.val))]
        refine sup_le (hzb₀.trans ((le_abs_self b₀.val).trans le_sup_right)) ?_
        have hneg : -z ≤ -a₀.val := neg_le_neg ha₀z
        exact hneg.trans ((neg_le_abs a₀.val).trans le_sup_left)
      exact isOrderIdeal_principalOrderIdeal x habs ((principalOrderIdeal x).sup_mem
        ((principalOrderIdeal x).abs_mem a₀.property) ((principalOrderIdeal x).abs_mem b₀.property))
    have hz_left : (⟨z, hz_mem⟩ : principalOrderIdeal x) ∈ A.cut.left := by
      rw [← A.cut.lowerBounds_right]
      intro b hb
      have hwb : w ≤ b.val := of_le_iff.mp
        (((isLUB_principalCut_left W).1 ⟨w, hw, rfl⟩).trans (hW ⟨b, hb, rfl⟩))
      exact inf_le_left.trans (sup_le hwb ((A.cut.upperBounds_left ▸ hb) ha₀))
    have hwz : w ≤ z := le_inf le_sup_left hwb₀
    exact (of_le_iff.mpr hwz).trans ((isLUB_idealCutEval x A).1 ⟨⟨z, hz_mem⟩, hz_left, rfl⟩)

private lemma le_sup_of_forall_le_sup_isGLB {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] {S : Set L} {m a y : L} (hm : IsGLB S m)
    (h : ∀ s ∈ S, y ≤ a ⊔ s) : y ≤ a ⊔ m := by
  have hle : y - (a ⊔ m) + m ≤ m := hm.2 fun s hs ↦ by
    have hms : m ≤ s := hm.1 hs
    have has : a ⊔ s ≤ (a ⊔ m) + (s - m) := by
      refine sup_le ?_ ?_
      · exact le_add_of_le_of_nonneg le_sup_left (sub_nonneg.mpr hms)
      · calc s = m + (s - m) := (add_sub_cancel m s).symm
          _ ≤ (a ⊔ m) + (s - m) := add_le_add le_sup_right le_rfl
    have hy : y ≤ (a ⊔ m) + (s - m) := (h s hs).trans has
    have hy' : y - (a ⊔ m) ≤ s - m := sub_le_iff_le_add'.mpr hy
    exact add_le_of_le_sub_right hy'
  exact sub_nonpos.mp (add_le_iff_nonpos_left.mp hle)

omit [IsArchimedeanLatticeGroup E] in
private lemma cut_left_add_ideal (x : E) (A B : DedekindCompletion (principalOrderIdeal x)) :
    (A + B).cut.left =
      Order.dmClosure (principalOrderIdeal x) (Set.image2 (· + ·) A.cut.left B.cut.left) := rfl

omit [IsArchimedeanLatticeGroup E] in
private lemma cut_right_add_ideal (x : E) (A B : DedekindCompletion (principalOrderIdeal x)) :
    (A + B).cut.right = upperBounds (Set.image2 (· + ·) A.cut.left B.cut.left) :=
  (DedekindCut.right_normalCutOrderIso_symm_apply _).trans (Order.upperBounds_dmClosure _)

private lemma cut_left_smul_of_pos (x : E) {s : ℝ} (hs : 0 < s)
    (C : DedekindCompletion (principalOrderIdeal x)) :
    (s • C).cut.left = (s • ·) '' C.cut.left := by
  ext y
  have hmem : ∀ {z : principalOrderIdeal x}
      {D : DedekindCompletion (principalOrderIdeal x)},
      z ∈ D.cut.left ↔
        (of : principalOrderIdeal x →ₗ[ℝ] DedekindCompletion (principalOrderIdeal x)) z ≤ D :=
    fun {_ _} ↦ DedekindCut.principal_le_iff.symm
  rw [hmem, Set.mem_image]
  constructor
  · intro hy
    refine ⟨s⁻¹ • y, ?_, smul_inv_smul₀ hs.ne' y⟩
    rw [hmem, map_smul]
    exact (inv_smul_le_iff_of_pos hs).mpr hy
  · rintro ⟨a, ha, rfl⟩
    rw [map_smul]
    exact smul_le_smul_of_nonneg_left (hmem.mp ha) hs.le

private lemma idealCutEval_add (x : E) (A B : DedekindCompletion (principalOrderIdeal x)) :
    idealCutEval x (A + B) = idealCutEval x A + idealCutEval x B := by
  refine le_antisymm ?_ ?_
  · have h1 : ∀ u ∈ A.cut.right, idealCutEval x (A + B) - of u.val ≤ idealCutEval x B :=
      fun u hu ↦ (isGLB_idealCutEval x B).2 (by
        rintro _ ⟨v, hv, rfl⟩
        have huv : u + v ∈ (A + B).cut.right := by
          rw [cut_right_add_ideal]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact add_le_add ((A.cut.upperBounds_left ▸ hu) ha) ((B.cut.upperBounds_left ▸ hv) hb)
        have hle : idealCutEval x (A + B) ≤ of u.val + of v.val := by
          rw [← map_add]
          exact (isGLB_idealCutEval x (A + B)).1 ⟨u + v, huv, rfl⟩
        exact sub_le_iff_le_add'.mpr hle)
    have h2 : idealCutEval x (A + B) - idealCutEval x B ≤ idealCutEval x A :=
      (isGLB_idealCutEval x A).2 (by
        rintro _ ⟨u, hu, rfl⟩
        exact sub_le_comm.mp (h1 u hu))
    exact sub_le_iff_le_add.mp h2
  · have h1 : ∀ a ∈ A.cut.left, idealCutEval x B ≤ idealCutEval x (A + B) - of a.val :=
      fun a ha ↦ (isLUB_idealCutEval x B).2 (by
        rintro _ ⟨b, hb, rfl⟩
        have hab : a + b ∈ (A + B).cut.left := by
          rw [cut_left_add_ideal]
          exact Order.subset_dmClosure _ ⟨a, ha, b, hb, rfl⟩
        have hle : of a.val + of b.val ≤ idealCutEval x (A + B) := by
          rw [← map_add]
          exact (isLUB_idealCutEval x (A + B)).1 ⟨a + b, hab, rfl⟩
        exact le_sub_iff_add_le'.mpr hle)
    have h2 : idealCutEval x A ≤ idealCutEval x (A + B) - idealCutEval x B :=
      (isLUB_idealCutEval x A).2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact le_sub_comm.mp (h1 a ha))
    exact add_le_of_le_sub_right h2

/-- Canonical Riesz homomorphism `DedekindCompletion (principalOrderIdeal x) → DedekindCompletion E`
sending a Dedekind cut `A` of `principalOrderIdeal x` to the supremum of its lower cut in
`DedekindCompletion E`. -/
noncomputable def principalOrderIdealHom (x : E) :
    RieszHom ℝ (DedekindCompletion (principalOrderIdeal x)) (DedekindCompletion E) where
  toFun := idealCutEval x
  map_add' A B := idealCutEval_add x A B
  map_smul' r A := by
    dsimp only [RingHom.id_apply]
    have hzero : idealCutEval x 0 = 0 := by
      refine (isLUB_idealCutEval x 0).unique ⟨?_, fun W hW ↦ hW ⟨0, le_rfl, rfl⟩⟩
      rintro _ ⟨a, ha, rfl⟩
      exact of_le_iff.mpr ha
    have hpos : ∀ {s : ℝ} (hs : 0 < s) (C : DedekindCompletion (principalOrderIdeal x)),
        idealCutEval x (s • C) = s • idealCutEval x C := fun {s} hs C ↦ by
      have himg : ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) ''
          (s • C).cut.left) =
          (s • ·) '' ((fun y : principalOrderIdeal x ↦
            (of : E →ₗ[ℝ] DedekindCompletion E) y.val) '' C.cut.left) := by
        rw [cut_left_smul_of_pos x hs C]
        ext z
        simp only [Set.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          refine ⟨of a.val, ⟨a, ha, rfl⟩, ?_⟩
          rw [RieszSubspace.coe_smul, map_smul]
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          refine ⟨s • a, ⟨a, ha, rfl⟩, ?_⟩
          rw [RieszSubspace.coe_smul, map_smul]
      have hlub : IsLUB ((s • ·) '' ((fun y : principalOrderIdeal x ↦
          (of : E →ₗ[ℝ] DedekindCompletion E) y.val) '' C.cut.left)) (s • idealCutEval x C) :=
        isLUB_image_smul_of_pos hs (isLUB_idealCutEval x C)
      rw [← himg] at hlub
      exact (isLUB_idealCutEval x (s • C)).unique hlub
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hneg : ∀ C : DedekindCompletion (principalOrderIdeal x),
          idealCutEval x (-C) = -idealCutEval x C := fun C ↦ by
        have hsum : idealCutEval x C + idealCutEval x (-C) = 0 := by
          rw [← idealCutEval_add x C (-C), add_neg_cancel, hzero]
        exact eq_neg_of_add_eq_zero_right hsum
      have hsmul : r • A = -((-r) • A) := by rw [neg_smul, neg_neg]
      calc idealCutEval x (r • A) = idealCutEval x (-((-r) • A)) := by rw [hsmul]
        _ = -idealCutEval x ((-r) • A) := hneg ((-r) • A)
        _ = -((-r) • idealCutEval x A) := by rw [hpos (neg_pos.mpr hr) A]
        _ = r • idealCutEval x A := by rw [neg_smul, neg_neg]
    · rw [zero_smul, zero_smul, hzero]
    · exact hpos hr A
  map_sup' A B := by
    refine le_antisymm ?_ ?_
    · have h1 : ∀ u ∈ A.cut.right, idealCutEval x (A ⊔ B) ≤ of u.val ⊔ idealCutEval x B :=
        fun u hu ↦ le_sup_of_forall_le_sup_isGLB (isGLB_idealCutEval x B) (by
          rintro _ ⟨v, hv, rfl⟩
          have huv : u ⊔ v ∈ (A ⊔ B).cut.right := by
            have hcut : (A ⊔ B).cut ≤ DedekindCut.principal (u ⊔ v) :=
              sup_le ((DedekindCut.le_principal_iff.mpr hu).trans
                  (DedekindCut.principal_le_principal.mpr le_sup_left))
                ((DedekindCut.le_principal_iff.mpr hv).trans
                  (DedekindCut.principal_le_principal.mpr le_sup_right))
            exact DedekindCut.le_principal_iff.mp hcut
          calc idealCutEval x (A ⊔ B) ≤ of (u ⊔ v).val :=
                (isGLB_idealCutEval x (A ⊔ B)).1 ⟨u ⊔ v, huv, rfl⟩
            _ = of u.val ⊔ of v.val := of_sup u.val v.val)
      have h2 : idealCutEval x (A ⊔ B) ≤ idealCutEval x B ⊔ idealCutEval x A :=
        le_sup_of_forall_le_sup_isGLB (isGLB_idealCutEval x A) (by
          rintro _ ⟨u, hu, rfl⟩
          exact (h1 u hu).trans_eq (sup_comm _ _))
      exact h2.trans_eq (sup_comm _ _)
    · refine sup_le ((isLUB_idealCutEval x A).2 ?_) ((isLUB_idealCutEval x B).2 ?_)
      · rintro _ ⟨a, ha, rfl⟩
        exact (isLUB_idealCutEval x (A ⊔ B)).1
          ⟨a, DedekindCut.left_subset_left_iff.mpr le_sup_left ha, rfl⟩
      · rintro _ ⟨b, hb, rfl⟩
        exact (isLUB_idealCutEval x (A ⊔ B)).1
          ⟨b, DedekindCut.left_subset_left_iff.mpr le_sup_right hb, rfl⟩

/-- Definitional unfolding of `DedekindCompletion.principalOrderIdealHom`. -/
lemma principalOrderIdealHom_def (x : E) (A : DedekindCompletion (principalOrderIdeal x)) :
    principalOrderIdealHom x A =
      sSup ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) ''
        A.cut.left) := by rfl

/-- Evaluating `principalOrderIdealHom x A` equals the supremum of
`(of ∘ Subtype.val) '' A.cut.left`. -/
@[simp, grind =]
lemma principalOrderIdealHom_apply (x : E) (A : DedekindCompletion (principalOrderIdeal x)) :
    principalOrderIdealHom x A =
      sSup ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) ''
        A.cut.left) := by rfl

/-- `principalOrderIdealHom x A` is the least upper bound of its lower-cut image. -/
theorem isLUB_principalOrderIdealHom (x : E) (A : DedekindCompletion (principalOrderIdeal x)) :
    IsLUB ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) ''
      A.cut.left) (principalOrderIdealHom x A) :=
  isLUB_idealCutEval x A

/-- `principalOrderIdealHom x A` is the greatest lower bound of its upper-cut image. -/
theorem isGLB_principalOrderIdealHom (x : E) (A : DedekindCompletion (principalOrderIdeal x)) :
    IsGLB ((fun y : principalOrderIdeal x ↦ (of : E →ₗ[ℝ] DedekindCompletion E) y.val) ''
      A.cut.right) (principalOrderIdealHom x A) :=
  isGLB_idealCutEval x A

/-- `principalOrderIdealHom x` agrees with `DedekindCompletion.of ∘ Subtype.val` on principal
cuts. -/
theorem principalOrderIdealHom_of (x : E) (y : principalOrderIdeal x) :
    principalOrderIdealHom x (of y) = of y.val := by
  refine (isLUB_principalOrderIdealHom x (of y)).unique ⟨?_, fun W hW ↦ hW ⟨y, le_rfl, rfl⟩⟩
  rintro _ ⟨a, ha, rfl⟩
  exact of_le_iff.mpr ha

/-- `DedekindCompletion.principalOrderIdealHom x` preserves and reflects order. -/
theorem principalOrderIdealHom_le_iff {x : E} {A B : DedekindCompletion (principalOrderIdeal x)} :
    principalOrderIdealHom x A ≤ principalOrderIdealHom x B ↔ A ≤ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ (principalOrderIdealHom x).toPositiveLinearMap.monotone h⟩
  rw [le_iff_cut_le, ← DedekindCut.left_subset_left_iff]
  intro a ha
  rw [← B.cut.lowerBounds_right]
  intro b hb
  have hle : (of : E →ₗ[ℝ] DedekindCompletion E) a.val ≤ of b.val :=
    ((isLUB_principalOrderIdealHom x A).1 ⟨a, ha, rfl⟩).trans
      (h.trans ((isGLB_principalOrderIdealHom x B).1 ⟨b, hb, rfl⟩))
  exact (of_le_iff (E := E)).mp hle

/-- `DedekindCompletion.principalOrderIdealHom x` is injective. -/
theorem principalOrderIdealHom_injective (x : E) :
    Function.Injective (principalOrderIdealHom x) := fun _ _ h ↦
  le_antisymm (principalOrderIdealHom_le_iff.mp h.le) (principalOrderIdealHom_le_iff.mp h.ge)

/-- Every element in the image of `principalOrderIdealHom x` lies in
`principalOrderIdeal (DedekindCompletion.of x)`. -/
theorem principalOrderIdealHom_mem_principalOrderIdeal (x : E)
    (A : DedekindCompletion (principalOrderIdeal x)) :
    principalOrderIdealHom x A ∈ principalOrderIdeal ((of : E →ₗ[ℝ] DedekindCompletion E) x) := by
  obtain ⟨y, hy⟩ := exists_of_ge A
  obtain ⟨z, hz⟩ := exists_of_le A
  have hy' : principalOrderIdealHom x A ≤ of y.val := by
    rw [← principalOrderIdealHom_of x y]
    exact principalOrderIdealHom_le_iff.mpr hy
  have hz' : of z.val ≤ principalOrderIdealHom x A := by
    rw [← principalOrderIdealHom_of x z]
    exact principalOrderIdealHom_le_iff.mpr hz
  have habs : |principalOrderIdealHom x A| ≤ |of (|y.val| ⊔ |z.val|)| := by
    have hnonneg : (0 : DedekindCompletion E) ≤ of (|y.val| ⊔ |z.val|) :=
      of_le_iff.mpr (le_sup_of_le_left (abs_nonneg y.val))
    rw [abs_of_nonneg hnonneg, of_sup, of_abs, of_abs]
    refine sup_le (hy'.trans ((le_abs_self (of y.val)).trans le_sup_left)) ?_
    exact (neg_le_neg hz').trans ((neg_le_abs (of z.val)).trans le_sup_right)
  exact isOrderIdeal_principalOrderIdeal _ habs
    (of_mem_principalOrderIdeal_of ((principalOrderIdeal x).sup_mem
      ((principalOrderIdeal x).abs_mem y.property) ((principalOrderIdeal x).abs_mem z.property)))

end DedekindCompletion

universe u

variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- **One-sided principal-ideal inclusion** $(E_x)^{ru} \subseteq (E^{ru})_x$: the image of
`uniformCompletion (principalOrderIdeal x)` under `DedekindCompletion.principalOrderIdealHom x` is
contained in the principal order ideal generated by `uniformCompletionHom x` inside
`uniformCompletion E`. -/
theorem uniformCompletion_principalOrderIdeal_subset (x : E) :
    (uniformCompletion (principalOrderIdeal x)).map
        (DedekindCompletion.principalOrderIdealHom x) ≤
      (principalOrderIdeal (uniformCompletionHom x)).map (uniformCompletion E).subtype := by
  rw [RieszSubspace.map_le_iff_le_comap]
  let φ : RieszHom ℝ (DedekindCompletion (principalOrderIdeal x)) (DedekindCompletion E) :=
    DedekindCompletion.principalOrderIdealHom x
  let K : RieszSubspace (DedekindCompletion E) :=
    (principalOrderIdeal (uniformCompletionHom x)).map (uniformCompletion E).subtype
  have hrange : RieszSubspace.range DedekindCompletion.ofRieszHom ≤ K.comap φ := by
    rintro _ ⟨y, rfl⟩
    rw [RieszSubspace.mem_comap, DedekindCompletion.ofRieszHom_apply]
    change φ (DedekindCompletion.of y) ∈ K
    rw [DedekindCompletion.principalOrderIdealHom_of]
    have hyU : (DedekindCompletion.of : E →ₗ[ℝ] DedekindCompletion E) y.val ∈ uniformCompletion E :=
      le_relUniformClosureSubspace _ (RieszSubspace.mem_range_self _ y.val)
    have hyIdeal : (⟨DedekindCompletion.of y.val, hyU⟩ : uniformCompletion E) ∈
        principalOrderIdeal (uniformCompletionHom x) := by
      obtain ⟨c, hc, hyc⟩ := mem_principalOrderIdeal_iff.mp y.property
      refine mem_principalOrderIdeal_iff.mpr ⟨c, hc, Subtype.coe_le_coe.mp ?_⟩
      simpa only [RieszSubspace.coe_abs, RieszSubspace.coe_smul,
        coe_uniformCompletionHom_apply, ← DedekindCompletion.of_abs, ← map_smul] using
        DedekindCompletion.of_le_iff.mpr hyc
    exact ⟨⟨DedekindCompletion.of y.val, hyU⟩, hyIdeal, rfl⟩
  have hcomap_eq : (K.comap φ : Set (DedekindCompletion (principalOrderIdeal x))) =
      φ ⁻¹' (uniformCompletion E : Set (DedekindCompletion E)) := by
    ext A
    simp only [RieszSubspace.mem_comap, SetLike.mem_coe, Set.mem_preimage, K,
      RieszSubspace.mem_map, RieszSubspace.subtype_apply]
    refine ⟨fun ⟨B, _, hB⟩ ↦ hB ▸ B.property, fun hA ↦ ⟨⟨φ A, hA⟩, ?_, rfl⟩⟩
    obtain ⟨c, hc, hcA⟩ := mem_principalOrderIdeal_iff.mp
      (DedekindCompletion.principalOrderIdealHom_mem_principalOrderIdeal x A)
    refine mem_principalOrderIdeal_iff.mpr ⟨c, hc, Subtype.coe_le_coe.mp ?_⟩
    simpa only [RieszSubspace.coe_abs, RieszSubspace.coe_smul,
      coe_uniformCompletionHom_apply] using hcA
  have hclosed :
      IsRelUniformlyClosed (K.comap φ : Set (DedekindCompletion (principalOrderIdeal x))) := by
    rw [hcomap_eq]
    exact (isRelUniformlyClosed_relUniformClosureSubspace _).comap_rieszHom φ
  exact relUniformClosureSubspace_minimal hrange hclosed

end PrincipalOrderIdealCompletion

/-! ### Section 6: Concrete Witnesses (`ℝ`, `ℚ`, `ℝ × ℝ`) -/

section Witnesses

/-- Positive witness: `uniformCompletion ℝ = ⊤` inside `DedekindCompletion ℝ`. -/
theorem uniformCompletion_eq_top_real : uniformCompletion ℝ = ⊤ := by
  refine eq_top_iff.mpr fun A _ ↦ ?_
  have hsub_ex : ∀ n : ℕ, ∃ a ∈ A.cut.left, ∃ b ∈ A.cut.right, b - a < (n + 1 : ℝ)⁻¹ := by
    intro n
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    by_contra hall
    push Not at hall
    have hle : (n + 1 : ℝ)⁻¹ ≤ 0 := (DedekindCompletion.isGLB_sub_right_left A).2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hall a ha b hb)
    exact not_lt_of_ge hle hpos
  choose a ha b hb hba using hsub_ex
  have hconv : IsUniformlyConvergentWithin
      (fun n ↦ (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) (a n))
      A ((DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) 1) := by
    refine ⟨DedekindCompletion.of_le_iff.mpr zero_le_one, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    have ha_le : (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) (a n) ≤ A :=
      (DedekindCompletion.isLUB_principalCut_left A).1 ⟨a n, ha n, rfl⟩
    have hA_le : A ≤ (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) (b n) :=
      (DedekindCompletion.isGLB_principalCut_right A).1 ⟨b n, hb n, rfl⟩
    have hinv_le : (n + 1 : ℝ)⁻¹ ≤ ε :=
      inv_le_of_inv_le₀ hε (hN.trans (by exact_mod_cast Nat.le_succ_of_le hn))
    have hdiff_le : b n - a n ≤ ε • (1 : ℝ) := by
      rw [smul_eq_mul, mul_one]
      exact (hba n).le.trans hinv_le
    rw [abs_of_nonpos (sub_nonpos.mpr ha_le), neg_sub]
    calc A - (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) (a n)
        ≤ (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) (b n) -
            DedekindCompletion.of (a n) :=
          sub_le_sub_right hA_le _
      _ = (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) (b n - a n) :=
          (map_sub DedekindCompletion.of (b n) (a n)).symm
      _ ≤ (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) (ε • (1 : ℝ)) :=
          DedekindCompletion.of_le_iff.mpr hdiff_le
      _ = ε • (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) 1 :=
          map_smul DedekindCompletion.of ε (1 : ℝ)
  exact isRelUniformlyClosed_relUniformClosureSubspace _
    (fun n ↦ (DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) (a n))
    A ((DedekindCompletion.of : ℝ →ₗ[ℝ] DedekindCompletion ℝ) 1)
    (fun n ↦ le_relUniformClosureSubspace _ (RieszSubspace.mem_range_self _ (a n))) hconv

/-- Positive witness: `uniformCompletion (ℝ × ℝ) = ⊤` inside `DedekindCompletion (ℝ × ℝ)`. -/
theorem uniformCompletion_eq_top_real_prod : uniformCompletion (ℝ × ℝ) = ⊤ := by
  refine eq_top_iff.mpr fun A _ ↦ ?_
  have hsub_ex : ∀ n : ℕ, ∃ a ∈ A.cut.left, ∃ b ∈ A.cut.right,
      b - a ≤ ((n + 1 : ℝ)⁻¹, (n + 1 : ℝ)⁻¹) := by
    intro n
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have h1 : ∃ a₁ ∈ A.cut.left, ∃ b₁ ∈ A.cut.right, b₁.1 - a₁.1 < (n + 1 : ℝ)⁻¹ := by
      by_contra hall
      push Not at hall
      have hle : ((n + 1 : ℝ)⁻¹, (0 : ℝ)) ≤ 0 :=
        (DedekindCompletion.isGLB_sub_right_left A).2 (by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨hall a ha b hb, sub_nonneg.mpr ((A.cut.upperBounds_left ▸ hb) ha).2⟩)
      exact not_lt_of_ge hle.1 hpos
    have h2 : ∃ a₂ ∈ A.cut.left, ∃ b₂ ∈ A.cut.right, b₂.2 - a₂.2 < (n + 1 : ℝ)⁻¹ := by
      by_contra hall
      push Not at hall
      have hle : ((0 : ℝ), (n + 1 : ℝ)⁻¹) ≤ 0 :=
        (DedekindCompletion.isGLB_sub_right_left A).2 (by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨sub_nonneg.mpr ((A.cut.upperBounds_left ▸ hb) ha).1, hall a ha b hb⟩)
      exact not_lt_of_ge hle.2 hpos
    obtain ⟨a₁, ha₁, b₁, hb₁, hba₁⟩ := h1
    obtain ⟨a₂, ha₂, b₂, hb₂, hba₂⟩ := h2
    have ha_sup : a₁ ⊔ a₂ ∈ A.cut.left := by
      rw [← A.cut.lowerBounds_right]
      intro b hb
      exact sup_le ((A.cut.upperBounds_left ▸ hb) ha₁) ((A.cut.upperBounds_left ▸ hb) ha₂)
    have hb_inf : b₁ ⊓ b₂ ∈ A.cut.right := by
      rw [← A.cut.upperBounds_left]
      intro a ha
      exact le_inf ((A.cut.upperBounds_left ▸ hb₁) ha) ((A.cut.upperBounds_left ▸ hb₂) ha)
    refine ⟨a₁ ⊔ a₂, ha_sup, b₁ ⊓ b₂, hb_inf, ?_, ?_⟩
    · have hle1 : (b₁ ⊓ b₂).1 ≤ b₁.1 := inf_le_left
      have hge1 : a₁.1 ≤ (a₁ ⊔ a₂).1 := le_sup_left
      calc (b₁ ⊓ b₂ - a₁ ⊔ a₂).1 = (b₁ ⊓ b₂).1 - (a₁ ⊔ a₂).1 := rfl
        _ ≤ b₁.1 - a₁.1 := sub_le_sub hle1 hge1
        _ ≤ ((n + 1 : ℝ)⁻¹, (n + 1 : ℝ)⁻¹).1 := hba₁.le
    · have hle2 : (b₁ ⊓ b₂).2 ≤ b₂.2 := inf_le_right
      have hge2 : a₂.2 ≤ (a₁ ⊔ a₂).2 := le_sup_right
      calc (b₁ ⊓ b₂ - a₁ ⊔ a₂).2 = (b₁ ⊓ b₂).2 - (a₁ ⊔ a₂).2 := rfl
        _ ≤ b₂.2 - a₂.2 := sub_le_sub hle2 hge2
        _ ≤ ((n + 1 : ℝ)⁻¹, (n + 1 : ℝ)⁻¹).2 := hba₂.le
  choose a ha b hb hba using hsub_ex
  let onePair : ℝ × ℝ := ((1 : ℝ), (1 : ℝ))
  have hone0 : (0 : ℝ × ℝ) ≤ onePair := ⟨zero_le_one, zero_le_one⟩
  have hconv : IsUniformlyConvergentWithin
      (fun n ↦ (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) (a n))
      A ((DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) onePair) := by
    refine ⟨DedekindCompletion.of_le_iff.mpr hone0, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    have ha_le : (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) (a n) ≤ A :=
      (DedekindCompletion.isLUB_principalCut_left A).1 ⟨a n, ha n, rfl⟩
    have hA_le : A ≤ (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) (b n) :=
      (DedekindCompletion.isGLB_principalCut_right A).1 ⟨b n, hb n, rfl⟩
    have hinv_le : (n + 1 : ℝ)⁻¹ ≤ ε :=
      inv_le_of_inv_le₀ hε (hN.trans (by exact_mod_cast Nat.le_succ_of_le hn))
    have hdiff_le : b n - a n ≤ ε • onePair :=
      ⟨(hba n).1.trans (by simpa [onePair] using hinv_le),
        (hba n).2.trans (by simpa [onePair] using hinv_le)⟩
    rw [abs_of_nonpos (sub_nonpos.mpr ha_le), neg_sub]
    calc A - (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) (a n)
        ≤ (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) (b n) -
            DedekindCompletion.of (a n) :=
          sub_le_sub_right hA_le _
      _ = (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) (b n - a n) :=
          (map_sub DedekindCompletion.of (b n) (a n)).symm
      _ ≤ (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) (ε • onePair) :=
          DedekindCompletion.of_le_iff.mpr hdiff_le
      _ = ε • (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) onePair :=
          map_smul DedekindCompletion.of ε onePair
  exact isRelUniformlyClosed_relUniformClosureSubspace _
    (fun n ↦ (DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) (a n))
    A ((DedekindCompletion.of : (ℝ × ℝ) →ₗ[ℝ] DedekindCompletion (ℝ × ℝ)) onePair)
    (fun n ↦ le_relUniformClosureSubspace _ (RieszSubspace.mem_range_self _ (a n))) hconv

/-- Positive witness: `uniformCompletion ℝ` is relatively uniformly complete. -/
theorem isRelUniformlyComplete_uniformCompletion_real :
    IsRelUniformlyComplete (uniformCompletion ℝ) :=
  isRelUniformlyComplete_uniformCompletion (E := ℝ)

/-- The relatively uniform closure of `ℚ` inside `ℝ` is `Set.univ`. -/
theorem relUniformClosure_range_ratCast :
    relUniformClosure (Set.range ((↑) : ℚ → ℝ)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hrat_ex : ∀ n : ℕ, ∃ q : ℚ,
      x - (n + 1 : ℝ)⁻¹ < (q : ℝ) ∧ (q : ℝ) < x + (n + 1 : ℝ)⁻¹ := fun n ↦
    exists_rat_btwn
      (by have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity); linarith)
  choose q hq1 hq2 using hrat_ex
  have hconv : IsUniformlyConvergentWithin (fun n ↦ (q n : ℝ)) x (1 : ℝ) := by
    refine ⟨zero_le_one, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    have hinv_le : (n + 1 : ℝ)⁻¹ ≤ ε :=
      inv_le_of_inv_le₀ hε (hN.trans (by exact_mod_cast Nat.le_succ_of_le hn))
    rw [smul_eq_mul, mul_one, abs_le]
    exact ⟨by linarith [hq1 n], by linarith [hq2 n]⟩
  exact isRelUniformlyClosed_relUniformClosure _ (fun n ↦ (q n : ℝ)) x 1
    (fun n ↦ subset_relUniformClosure _ ⟨q n, rfl⟩) hconv

/-- A subset of `ℝ` containing `ℚ` is relatively uniformly closed if and only if it is
`Set.univ`. -/
theorem isRelUniformlyClosed_rat_iff {D : Set ℝ} (hQ : Set.range ((↑) : ℚ → ℝ) ⊆ D) :
    IsRelUniformlyClosed D ↔ D = Set.univ :=
  ⟨fun hD ↦ Set.Subset.antisymm (Set.subset_univ D)
      (relUniformClosure_range_ratCast ▸ relUniformClosure_minimal hQ hD),
    fun h ↦ h ▸ isRelUniformlyClosed_univ⟩

/-- Negative witness: `ℚ` is not relatively uniformly closed inside `ℝ`. -/
theorem not_isRelUniformlyClosed_range_ratCast :
    ¬ IsRelUniformlyClosed (Set.range ((↑) : ℚ → ℝ)) := by
  rw [isRelUniformlyClosed_rat_iff Set.Subset.rfl]
  intro huniv
  have hmem : Real.sqrt 2 ∈ Set.range ((↑) : ℚ → ℝ) := huniv ▸ Set.mem_univ _
  exact irrational_sqrt_two hmem

end Witnesses

end VectorLattice
