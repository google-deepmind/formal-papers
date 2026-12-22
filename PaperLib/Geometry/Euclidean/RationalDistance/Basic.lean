/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Planar Rational and Integral Distance Point Sets: Foundations and Anning--Erdős

Foundational predicates, isometry and scaling invariances, denominator clearing, line--circle
incidence and unique circumcircles, line--circle general-position characterizations, the
unconditional `S.card ≤ 6` base case, the sharp four-point intersection bound for confocal
hyperbola loci, and the Anning--Erdős theorem under standard Lean axioms.

## Main declarations

* `PaperLib.EuclideanGeometry.IsIntegralDistanceSet`,
  `PaperLib.EuclideanGeometry.IsRationalDistanceSet`,
  `PaperLib.EuclideanGeometry.isIntegralDistanceSet_iff_exists_nat`,
  `PaperLib.EuclideanGeometry.IsIntegralDistanceSet.isRationalDistanceSet`,
  `PaperLib.EuclideanGeometry.IsRationalDistanceSet.exists_pos_nat_smul_isIntegralDistanceSet`,
  `PaperLib.EuclideanGeometry.IsRationalDistanceSet.exists_pos_nat_smul_of_finite`,
  `PaperLib.EuclideanGeometry.Isometry.isIntegralDistanceSet_image_iff`,
  `PaperLib.EuclideanGeometry.Isometry.isRationalDistanceSet_image_iff`,
  `PaperLib.EuclideanGeometry.isRationalDistanceSet_image_rat_smul_add_iff`,
  `PaperLib.EuclideanGeometry.IsIntegralDistanceSet.image_nat_smul_add`.
* `PaperLib.EuclideanGeometry.existsUnique_affineSubspace_finrank_one_of_ne`,
  `PaperLib.EuclideanGeometry.card_le_two_of_collinear_of_cospherical`,
  `PaperLib.EuclideanGeometry.finite_and_ncard_le_two_of_collinear_of_cospherical`,
  `PaperLib.EuclideanGeometry.finite_and_ncard_le_two_inter_sphere_of_finrank_le_one`,
  `PaperLib.EuclideanGeometry.existsUnique_sphere_pos_radius_of_not_collinear`.
* Line--circle general position in `PaperLib.EuclideanGeometry`:
  `InLineCircleGeneralPosition`, `not_inLineCircleGeneralPosition_iff`,
  `inLineCircleGeneralPosition_iff_forall_le_card`,
  `inLineCircleGeneralPosition_iff_forall_card_sub`,
  `exists_collinear_sdiff_le_four_of_card_le_six`,
  `exists_cospherical_sdiff_le_three_of_card_le_six_of_no_three_collinear`,
  `not_inLineCircleGeneralPosition_of_card_le_six`.
* `PaperLib.EuclideanGeometry.finite_and_ncard_le_four_of_abs_dist_sub_eq`,
  `PaperLib.EuclideanGeometry.finite_and_ncard_le_of_int_dist_three`,
  `PaperLib.EuclideanGeometry.finite_and_ncard_le_of_int_dist_three_of_dist_eq_nat`,
  `PaperLib.EuclideanGeometry.collinear_of_infinite_isIntegralDistanceSet`.
## References

* N. H. Anning and P. Erdős, *Integral distances*, Bull. Amer. Math. Soc. **51** (1945),
  598--600, DOI `10.1090/s0002-9904-1945-08407-9`.
* P. Erdős, *Integral distances*, Bull. Amer. Math. Soc. **51** (1945), 996,
  DOI `10.1090/s0002-9904-1945-08490-0`.
* P. Brass, W. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005,
  DOI `10.1007/0-387-29929-7`.
* R. K. Guy, *Unsolved Problems in Number Theory*, Springer, 2004,
  DOI `10.1007/978-0-387-26677-0`.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  DOI `10.1007/978-1-4613-0039-7`.
* Jozsef Solymosi, *Integral and rational graphs in the plane*, arXiv:2402.08215 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

/-! ### Section 1: Integral and Rational Distance Sets -/

/-- A subset $S$ of a type with `Dist` is an **integral distance set** if every pairwise distance
is an integer. -/
@[expose] def IsIntegralDistanceSet {P : Type*} [Dist P] (S : Set P) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ d : ℤ, dist x y = d

theorem isIntegralDistanceSet_def {P : Type*} [Dist P] (S : Set P) :
    IsIntegralDistanceSet S = ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ d : ℤ, dist x y = d := rfl

@[grind =] theorem isIntegralDistanceSet_iff {P : Type*} [Dist P] {S : Set P} :
    IsIntegralDistanceSet S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ d : ℤ, dist x y = d := Iff.rfl

/-- The empty set is an integral distance set. -/
theorem isIntegralDistanceSet_empty {P : Type*} [Dist P] : IsIntegralDistanceSet (∅ : Set P) := by
  simp [isIntegralDistanceSet_iff]

/-- Any singleton in a pseudometric space is an integral distance set. -/
theorem isIntegralDistanceSet_singleton {P : Type*} [PseudoMetricSpace P] (x : P) :
    IsIntegralDistanceSet ({x} : Set P) := by rintro _ rfl _ rfl; exact ⟨0, by simp⟩

/-- Any subset of an integral distance set is an integral distance set. -/
theorem IsIntegralDistanceSet.subset {P : Type*} [Dist P] {S₁ S₂ : Set P}
    (hS₂ : IsIntegralDistanceSet S₂) (hsub : S₁ ⊆ S₂) : IsIntegralDistanceSet S₁ :=
  fun _ hx _ hy ↦ hS₂ (hsub hx) (hsub hy)

/-- In a pseudometric space, $S$ is an integral distance set iff every pairwise distance is in
$\mathbb{N}$. -/
theorem isIntegralDistanceSet_iff_exists_nat {P : Type*} [PseudoMetricSpace P] {S : Set P} :
    IsIntegralDistanceSet S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ n : ℕ, dist x y = n := by
  rw [isIntegralDistanceSet_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ let ⟨n, hn⟩ := h hx hy; ⟨n, by simpa using hn⟩⟩
  obtain ⟨d, hd⟩ := h hx hy
  have hd_nn : 0 ≤ d := by exact_mod_cast (hd ▸ dist_nonneg : (0 : ℝ) ≤ d)
  lift d to ℕ using hd_nn; exact ⟨d, by simpa using hd⟩

/-- Isometric images preserve integral distance sets. -/
theorem Isometry.isIntegralDistanceSet_image {P Q : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Q] {f : P → Q} (hf : Isometry f) {S : Set P}
    (hS : IsIntegralDistanceSet S) : IsIntegralDistanceSet (f '' S) := by
  rw [isIntegralDistanceSet_iff] at hS ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hf.dist_eq x y ▸ hS hx hy

/-- Under an isometry $f$, $f(S)$ is an integral distance set if and only if $S$ is an integral
distance set. -/
theorem Isometry.isIntegralDistanceSet_image_iff {P Q : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Q] {f : P → Q} (hf : Isometry f) {S : Set P} :
    IsIntegralDistanceSet (f '' S) ↔ IsIntegralDistanceSet S := by
  refine ⟨fun h ↦ isIntegralDistanceSet_iff.mpr fun x hx y hy ↦ ?_,
    Isometry.isIntegralDistanceSet_image hf⟩
  rw [← hf.dist_eq x y]
  exact isIntegralDistanceSet_iff.mp h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- A subset $S$ of a type with `Dist` is a **rational distance set** if every pairwise distance
is rational. -/
@[expose] def IsRationalDistanceSet {P : Type*} [Dist P] (S : Set P) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ q : ℚ, dist x y = q

theorem isRationalDistanceSet_def {P : Type*} [Dist P] (S : Set P) :
    IsRationalDistanceSet S = ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ q : ℚ, dist x y = q := rfl

@[grind =] theorem isRationalDistanceSet_iff {P : Type*} [Dist P] {S : Set P} :
    IsRationalDistanceSet S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ q : ℚ, dist x y = q := Iff.rfl

/-- The empty set is a rational distance set. -/
theorem isRationalDistanceSet_empty {P : Type*} [Dist P] : IsRationalDistanceSet (∅ : Set P) := by
  simp [isRationalDistanceSet_iff]

/-- Any singleton in a pseudometric space is a rational distance set. -/
theorem isRationalDistanceSet_singleton {P : Type*} [PseudoMetricSpace P] (x : P) :
    IsRationalDistanceSet ({x} : Set P) := by rintro _ rfl _ rfl; exact ⟨0, by simp⟩

/-- Any subset of a rational distance set is a rational distance set. -/
theorem IsRationalDistanceSet.subset {P : Type*} [Dist P] {S₁ S₂ : Set P}
    (hS₂ : IsRationalDistanceSet S₂) (hsub : S₁ ⊆ S₂) : IsRationalDistanceSet S₁ :=
  fun _ hx _ hy ↦ hS₂ (hsub hx) (hsub hy)

/-- Every integral distance set is a rational distance set. -/
theorem IsIntegralDistanceSet.isRationalDistanceSet {P : Type*} [Dist P] {S : Set P}
    (hS : IsIntegralDistanceSet S) : IsRationalDistanceSet S := by
  rw [isIntegralDistanceSet_iff] at hS
  exact isRationalDistanceSet_iff.mpr fun _ hx _ hy ↦
    let ⟨d, hd⟩ := hS hx hy; ⟨d, by simpa using hd⟩

/-- Isometric images preserve rational distance sets. -/
theorem Isometry.isRationalDistanceSet_image {P Q : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Q] {f : P → Q} (hf : Isometry f) {S : Set P}
    (hS : IsRationalDistanceSet S) : IsRationalDistanceSet (f '' S) := by
  rw [isRationalDistanceSet_iff] at hS ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hf.dist_eq x y ▸ hS hx hy

/-- Under an isometry $f$, $f(S)$ is a rational distance set if and only if $S$ is a rational
distance set. -/
theorem Isometry.isRationalDistanceSet_image_iff {P Q : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Q] {f : P → Q} (hf : Isometry f) {S : Set P} :
    IsRationalDistanceSet (f '' S) ↔ IsRationalDistanceSet S := by
  refine ⟨fun h ↦ isRationalDistanceSet_iff.mpr fun x hx y hy ↦ ?_,
    Isometry.isRationalDistanceSet_image hf⟩
  rw [← hf.dist_eq x y]
  exact isRationalDistanceSet_iff.mp h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma dist_smul_add_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v x y : E) : dist (c • x + v) (c • y + v) = |c| * dist x y := by
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    ← dist_eq_norm]

private lemma injective_nsmul_of_one_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m : ℕ} (hm : 1 ≤ m) : Function.Injective (fun x : E ↦ m • x) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro x y hxy
  have hreal : (m : ℝ) • x = (m : ℝ) • y := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using hxy
  calc x = ((m : ℝ)⁻¹ * (m : ℝ)) • x := by rw [inv_mul_cancel₀ hm_ne, one_smul]
    _ = (m : ℝ)⁻¹ • ((m : ℝ) • x) := mul_smul _ _ _
    _ = (m : ℝ)⁻¹ • ((m : ℝ) • y) := by rw [hreal]
    _ = ((m : ℝ)⁻¹ * (m : ℝ)) • y := (mul_smul _ _ _).symm
    _ = y := by rw [inv_mul_cancel₀ hm_ne, one_smul]

/-- In a real seminormed vector space, for any nonzero rational $q \ne 0$ and translation vector
$v$, $q S + v$ is a rational distance set if and only if $S$ is a rational distance set. -/
theorem isRationalDistanceSet_image_rat_smul_add_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℚ} (hq : q ≠ 0) (v : E) {S : Set E} :
    IsRationalDistanceSet ((fun x ↦ (q : ℝ) • x + v) '' S) ↔ IsRationalDistanceSet S := by
  rw [isRationalDistanceSet_iff, isRationalDistanceSet_iff]
  have hq_abs : |(q : ℝ)| ≠ 0 := abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hq)
  constructor
  · intro h x hx y hy
    obtain ⟨r, hr⟩ := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [dist_smul_add_eq] at hr
    exact ⟨r / |q|, by push_cast; field_simp [hq_abs]; linarith⟩
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr⟩ := h hx hy
    exact ⟨|q| * r, by rw [dist_smul_add_eq, hr, ← Rat.cast_abs, ← Rat.cast_mul]⟩

/-- In a real seminormed vector space, for any nonzero rational $q \ne 0$, $q S$ is a rational
distance set if and only if $S$ is a rational distance set. -/
theorem isRationalDistanceSet_image_rat_smul_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℚ} (hq : q ≠ 0) {S : Set E} :
    IsRationalDistanceSet ((fun x ↦ (q : ℝ) • x) '' S) ↔ IsRationalDistanceSet S := by
  simpa using isRationalDistanceSet_image_rat_smul_add_iff hq (0 : E) (S := S)

/-- In a real seminormed vector space, scaling an integral distance set by $k \in \mathbb{N}$ and
translating by $v \in E$ yields an integral distance set. -/
theorem IsIntegralDistanceSet.image_nat_smul_add {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (v : E) {S : Set E} (hS : IsIntegralDistanceSet S) :
    IsIntegralDistanceSet ((fun x ↦ k • x + v) '' S) := by
  rw [isIntegralDistanceSet_iff] at hS ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨d, hd⟩ := hS hx hy
  refine ⟨(k : ℤ) * d, ?_⟩
  simp only [← Nat.cast_smul_eq_nsmul ℝ k]
  rw [dist_smul_add_eq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), hd]
  push_cast; rfl

/-- In a real seminormed vector space, scaling an integral distance set by $k \in \mathbb{N}$
yields an integral distance set. -/
theorem IsIntegralDistanceSet.image_nat_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) {S : Set E} (hS : IsIntegralDistanceSet S) :
    IsIntegralDistanceSet ((fun x ↦ k • x) '' S) := by
  simpa using hS.image_nat_smul_add k 0

/-- Finite denominator clearing on `Set E`: if $S \subseteq E$ is a finite rational distance set in
a real seminormed vector space, there exists a positive integer $m \ge 1$ such that $m S$ is a
finite integral distance set of the same cardinality as $S$. -/
theorem IsRationalDistanceSet.exists_pos_nat_smul_of_finite {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hfin : S.Finite)
    (hS : IsRationalDistanceSet S) :
    ∃ m : ℕ, 1 ≤ m ∧ IsIntegralDistanceSet ((fun x ↦ m • x) '' S) ∧
      ((fun x ↦ m • x) '' S).Finite ∧ ((fun x ↦ m • x) '' S).ncard = S.ncard := by
  classical
  let F : Finset E := hfin.toFinset
  let qOf : E × E → ℚ := fun p ↦
    if hp : p.1 ∈ S ∧ p.2 ∈ S then (hS hp.1 hp.2).choose else 0
  let m : ℕ := ∏ p ∈ F ×ˢ F, (qOf p).den
  have hm_pos : 1 ≤ m := Finset.one_le_prod fun p _ ↦ Nat.succ_le_of_lt (qOf p).den_pos
  refine ⟨m, hm_pos, isIntegralDistanceSet_iff.mpr ?_, hfin.image _,
    Set.ncard_image_of_injective S (injective_nsmul_of_one_le hm_pos)⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hxy_mem : (x, y) ∈ F ×ˢ F :=
    Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hx, hfin.mem_toFinset.mpr hy⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun p : E × E ↦ (qOf p).den) hxy_mem
  change m = (qOf (x, y)).den * k at hk
  have hq : dist x y = ((qOf (x, y)).num : ℝ) / ((qOf (x, y)).den : ℝ) := by
    have hq₀ : dist x y = (qOf (x, y) : ℝ) := by
      simp only [qOf, hx, hy, and_self, ↓reduceDIte]
      exact (hS hx hy).choose_spec
    rw [hq₀, Rat.cast_def]
  have hden_ne : ((qOf (x, y)).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qOf (x, y)).den_nz
  refine ⟨(qOf (x, y)).num * (k : ℤ), ?_⟩
  have hdist : dist (m • x) (m • y) = (m : ℝ) * dist x y := by
    simpa [Nat.cast_smul_eq_nsmul ℝ, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using
      dist_smul_add_eq (m : ℝ) 0 x y
  rw [hdist, hq, hk]
  push_cast
  field_simp [hden_ne]

/-- Finite denominator clearing on `Finset E`: if $S$ is a finite rational distance set in a real
seminormed vector space, there exists a positive integer $m \ge 1$ such that the scaled finset
$S.\mathrm{image}(m \bullet \cdot)$ is an integral distance set of cardinality $|S|$. -/
theorem IsRationalDistanceSet.exists_pos_nat_smul_isIntegralDistanceSet {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {S : Finset E}
    (hS : IsRationalDistanceSet (S : Set E)) :
    ∃ m : ℕ, 1 ≤ m ∧ IsIntegralDistanceSet ((S.image (fun x ↦ m • x) : Finset E) : Set E) ∧
      (S.image (fun x ↦ m • x)).card = S.card := by
  obtain ⟨m, hm, hint, -, -⟩ := hS.exists_pos_nat_smul_of_finite S.finite_toSet
  exact ⟨m, hm, by simpa [Finset.coe_image] using hint,
    Finset.card_image_of_injective S (injective_nsmul_of_one_le hm)⟩

/-! ### Section 2: Line--Circle Incidence, General Position, and the `card ≤ 6` Base Case -/

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

@[simp] private lemma vec2_zero (x y : ℝ) : (!₂[x, y] : R2) 0 = x := rfl

@[simp] private lemma vec2_one (x y : ℝ) : (!₂[x, y] : R2) 1 = y := rfl

private lemma r2_ext {u v : R2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma r2_inner_eq (u v : R2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma r2_norm_sq (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma r2_dist_sq (u v : R2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, r2_norm_sq]; simp

private lemma exists_three_mem_of_two_lt_card {T : Finset R2} (h : 2 < T.card) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Set R2) ⊆ (T : Set R2) := by
  obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := 3) h
  obtain ⟨x, y, z, hxy, hxz, hyz, hT'eq⟩ := Finset.card_eq_three.mp hT'c; subst hT'eq
  refine ⟨x, hT'T (by simp), y, hT'T (by simp), z, hT'T (by simp), hxy, hxz, hyz, ?_⟩
  rintro p (rfl | rfl | rfl) <;> exact hT'T (by simp)

/-- Every pair of distinct points $p \ne q$ in $\mathbb{R}^2$ lies on a unique $1$-dimensional
affine subspace (namely `line[ℝ, p, q]`). -/
theorem existsUnique_affineSubspace_finrank_one_of_ne {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) :
    ∃! L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ L.direction = 1 ∧ p ∈ L ∧ q ∈ L := by
  have hfin_line : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan]
    have hle : Module.finrank ℝ (vectorSpan ℝ ({p, q} : Set R2)) ≤ 1 :=
      (collinear_pair ℝ p q).finrank_le_one
    have hne_bot : vectorSpan ℝ ({p, q} : Set R2) ≠ ⊥ := by
      intro hbot
      have hmem : q -ᵥ p ∈ vectorSpan ℝ ({p, q} : Set R2) :=
        vsub_mem_vectorSpan ℝ (by simp) (by simp)
      rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
      exact hpq hmem.symm
    exact Nat.le_antisymm hle (Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hne_bot))
  refine ⟨line[ℝ, p, q], ⟨hfin_line, left_mem_affineSpan_pair ℝ p q,
    right_mem_affineSpan_pair ℝ p q⟩, fun L ⟨hLfin, hpL, hqL⟩ ↦ ?_⟩
  have hsub : line[ℝ, p, q] ≤ L :=
    affineSpan_le.mpr (Set.insert_subset hpL (Set.singleton_subset_iff.mpr hqL))
  have hdir : (line[ℝ, p, q]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hsub) (hfin_line.trans hLfin.symm)
  exact ((AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ p q) hpL).mpr hdir).symm

/-- Every finite planar set that is simultaneously collinear and cospherical has cardinality at
most $2$. -/
theorem card_le_two_of_collinear_of_cospherical {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcol : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))))
    (hcosph : Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) : T.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hsub⟩ := exists_three_mem_of_two_lt_card hgt
  exact affineIndependent_iff_not_collinear_set.mp
    (hcosph.affineIndependent_of_mem_of_ne hx hy hz hxy hxz hyz) (hcol.subset hsub)

/-- Every planar subset $S \subseteq \mathbb{R}^2$ that is both collinear and cospherical is finite
of cardinality at most $2$. -/
theorem finite_and_ncard_le_two_of_collinear_of_cospherical
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hcol : Collinear ℝ S) (hcosph : Cospherical S) :
    S.Finite ∧ S.ncard ≤ 2 := by
  by_cases hS : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hS
    have hsub : S ⊆ ({x, y} : Finset R2) := by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra! hne
      have hsub3 : ({x, y, z} : Set R2) ⊆ S := by
        rintro p (rfl | rfl | rfl) <;> assumption
      exact affineIndependent_iff_not_collinear_set.mp
        (hcosph.affineIndependent_of_mem_of_ne hx hy hz hxy hne.1.symm hne.2.symm)
        (hcol.subset hsub3)
    exact ⟨({x, y} : Finset R2).finite_toSet.subset hsub,
      (Set.ncard_le_ncard hsub ({x, y} : Finset R2).finite_toSet).trans
        (by rw [Set.ncard_coe_finset]; exact (Finset.card_insert_le x {y}).trans (by simp))⟩
  · push Not at hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨Set.finite_empty, by simp⟩
    · have hsub : S ⊆ ({x} : Set R2) := fun y hy ↦ Set.mem_singleton_iff.mpr (hS y hy x hx)
      exact ⟨(Set.finite_singleton x).subset hsub,
        (Set.ncard_le_ncard hsub (Set.finite_singleton x)).trans (by simp)⟩

/-- The intersection of any affine subspace $L \subseteq \mathbb{R}^2$ of dimension at most $1$
(in particular any affine line) with any sphere `Metric.sphere c r` is finite of cardinality at
most $2$. -/
theorem finite_and_ncard_le_two_inter_sphere_of_finrank_le_one
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : Module.finrank ℝ L.direction ≤ 1)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere c r).Finite ∧
      ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere c r).ncard ≤ 2 := by
  have hcol : Collinear ℝ (L : Set R2) := by
    rw [collinear_iff_finrank_le_one, ← AffineSubspace.direction_eq_vectorSpan L]
    exact hL
  exact finite_and_ncard_le_two_of_collinear_of_cospherical (hcol.subset Set.inter_subset_left)
    ((⟨c, r⟩ : Sphere R2).cospherical.subset Set.inter_subset_right)

/-- Every non-collinear triple $A, B, C \in \mathbb{R}^2$ lies on a unique positive-radius circle
`cs : Sphere (EuclideanSpace ℝ (Fin 2))`. -/
theorem existsUnique_sphere_pos_radius_of_not_collinear {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃! cs : Sphere (EuclideanSpace ℝ (Fin 2)),
      0 < cs.radius ∧
        ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (cs : Set (EuclideanSpace ℝ (Fin 2))) := by
  let s : Affine.Simplex ℝ R2 2 := ⟨![A, B, C], affineIndependent_iff_not_collinear_set.mpr hABC⟩
  have hrange : Set.range s.points = ({A, B, C} : Set R2) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [s]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ :=
    s.affineSpan_eq_top (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  refine ⟨s.circumsphere, ⟨?_, ?_⟩, fun cs ⟨_, hsub⟩ ↦ ?_⟩
  · rw [s.circumsphere_radius]; exact s.circumradius_pos
  · rw [← hrange]; exact s.circumsphere_unique_dist_eq.1.2
  · exact s.circumsphere_unique_dist_eq.2 cs ⟨by rw [hspan]; trivial, hrange ▸ hsub⟩

/-- A finite planar set $S \subseteq \mathbb{R}^2$ is in **line--circle general position** if every
collinear subset misses $> 4$ points of $S$ and every cospherical subset misses $> 3$ points. -/
@[expose] def InLineCircleGeneralPosition (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ T ⊆ S, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) → 4 < (S \ T).card) ∧
    (∀ T ⊆ S, Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) → 3 < (S \ T).card)

theorem inLineCircleGeneralPosition_def (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    InLineCircleGeneralPosition S =
      ((∀ T ⊆ S, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) → 4 < (S \ T).card) ∧
        (∀ T ⊆ S, Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) → 3 < (S \ T).card)) := rfl

@[grind =] theorem inLineCircleGeneralPosition_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    InLineCircleGeneralPosition S ↔
      (∀ T ⊆ S, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) → 4 < (S \ T).card) ∧
        (∀ T ⊆ S, Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) → 3 < (S \ T).card) := Iff.rfl

/-- Negation of `InLineCircleGeneralPosition`: either all but $\le 4$ points of $S$ are collinear,
or all but $\le 3$ points of $S$ are cospherical. -/
theorem not_inLineCircleGeneralPosition_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    ¬ InLineCircleGeneralPosition S ↔
      (∃ T ⊆ S, (S \ T).card ≤ 4 ∧ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ∨
        (∃ T ⊆ S, (S \ T).card ≤ 3 ∧ Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [inLineCircleGeneralPosition_iff, not_and_or]; push Not; simp only [and_comm]

/-- For $|S| \ge 4$, `InLineCircleGeneralPosition S` is equivalent to non-collinearity of every
$(|S| - 4)$-subset and non-cosphericality of every $(|S| - 3)$-subset. -/
theorem inLineCircleGeneralPosition_iff_forall_card_sub {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : 4 ≤ S.card) :
    InLineCircleGeneralPosition S ↔
      (∀ T ⊆ S, T.card = S.card - 4 → ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ T ⊆ S, T.card = S.card - 3 → ¬ Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [inLineCircleGeneralPosition_iff]
  refine and_congr ⟨fun h T hTS _ hcol ↦ ?_, fun h T hTS hcol ↦ ?_⟩
    ⟨fun h T hTS _ hcosph ↦ ?_, fun h T hTS hcosph ↦ ?_⟩
  · have := h T hTS hcol; have := Finset.card_sdiff_add_card_eq_card hTS; omega
  · by_contra! hle; have := Finset.card_sdiff_add_card_eq_card hTS
    obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := S.card - 4) (by omega)
    exact h T' (hT'T.trans hTS) hT'c (hcol.subset (Finset.coe_subset.mpr hT'T))
  · have := h T hTS hcosph; have := Finset.card_sdiff_add_card_eq_card hTS; omega
  · by_contra! hle; have := Finset.card_sdiff_add_card_eq_card hTS
    obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := S.card - 3) (by omega)
    exact h T' (hT'T.trans hTS) hT'c (hcosph.subset (Finset.coe_subset.mpr hT'T))

/-- For $|S| \ge 4$, `InLineCircleGeneralPosition S` is equivalent to $S$ having no collinear
subset of cardinality at least $|S| - 4$ and no cospherical subset of cardinality at least
$|S| - 3$. -/
theorem inLineCircleGeneralPosition_iff_forall_le_card {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : 4 ≤ S.card) :
    InLineCircleGeneralPosition S ↔
      (∀ T ⊆ S, S.card - 4 ≤ T.card → ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ T ⊆ S, S.card - 3 ≤ T.card → ¬ Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [inLineCircleGeneralPosition_iff_forall_card_sub hS]
  refine and_congr ⟨fun h T hTS hle hcol ↦ ?_, fun h T hTS hc ↦ h T hTS hc.ge⟩
    ⟨fun h T hTS hle hcosph ↦ ?_, fun h T hTS hc ↦ h T hTS hc.ge⟩
  · obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq hle
    exact h T' (hT'T.trans hTS) hT'c (hcol.subset (Finset.coe_subset.mpr hT'T))
  · obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq hle
    exact h T' (hT'T.trans hTS) hT'c (hcosph.subset (Finset.coe_subset.mpr hT'T))

/-- Every finite planar set $S$ with $|S| \le 6$ contains a collinear subset $T \subseteq S$ with
$|S \setminus T| \le 4$. -/
theorem exists_collinear_sdiff_le_four_of_card_le_six {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.card ≤ 6) :
    ∃ T ⊆ S, (S \ T).card ≤ 4 ∧ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases h4 : S.card ≤ 4
  · exact ⟨∅, Finset.empty_subset S, by simpa using h4,
      by simpa using collinear_empty ℝ (EuclideanSpace ℝ (Fin 2))⟩
  · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (s := S) (n := 2) (by omega)
    obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.mp hTcard
    have := Finset.card_sdiff_add_card_eq_card hTS
    exact ⟨{p, q}, hTS, by omega, by simpa using collinear_pair ℝ p q⟩

/-- Every finite planar set $S$ with $|S| \le 6$ and no three distinct collinear points contains a
cospherical subset $T \subseteq S$ with $|S \setminus T| \le 3$. -/
theorem exists_cospherical_sdiff_le_three_of_card_le_six_of_no_three_collinear
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.card ≤ 6)
    (hnc : ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ T ⊆ S, (S \ T).card ≤ 3 ∧ Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases h3 : S.card ≤ 3
  · exact ⟨∅, Finset.empty_subset S, by simpa using h3, by simpa using cospherical_empty⟩
  · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (s := S) (n := 3) (by omega)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTcard
    obtain ⟨cs, ⟨-, hcs⟩, -⟩ := existsUnique_sphere_pos_radius_of_not_collinear
      (hnc (hTS (by simp)) (hTS (by simp)) (hTS (by simp)) hxy hxz hyz)
    have := Finset.card_sdiff_add_card_eq_card hTS
    exact ⟨{x, y, z}, hTS, by omega,
      cospherical_iff_exists_sphere.mpr ⟨cs, by simpa using hcs⟩⟩

/-- No finite planar set of cardinality at most $6$ is in line--circle general position. -/
theorem not_inLineCircleGeneralPosition_of_card_le_six {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.card ≤ 6) : ¬ InLineCircleGeneralPosition S :=
  not_inLineCircleGeneralPosition_iff.mpr
    (Or.inl (exists_collinear_sdiff_le_four_of_card_le_six hS))

/-! ### Section 3: Confocal Hyperbola Intersection Bound and the Anning--Erdős Theorem -/

private def planarCollinearDet (A B C : R2) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

private lemma planarCollinearDet_eq_zero_iff_collinear {A B C : R2} :
    planarCollinearDet A B C = 0 ↔ Collinear ℝ ({A, B, C} : Set R2) := by
  constructor
  · intro hdet; dsimp only [planarCollinearDet] at hdet
    by_cases hAB : B = A
    · subst hAB; simpa using collinear_pair ℝ B C
    · have hnb : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 ≠ 0 := by
        have := r2_norm_sq (B - A)
        simpa [PiLp.sub_apply] using
          this ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB))
      let r := ((C 0 - A 0) * (B 0 - A 0) + (C 1 - A 1) * (B 1 - A 1)) /
        ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
      have hr : C = r • (B - A) +ᵥ A := r2_ext
        (by simp only [r, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]; field_simp [hnb]; linear_combination -(B 1 - A 1) * hdet)
        (by simp only [r, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]; field_simp [hnb]; linear_combination (B 0 - A 0) * hdet)
      rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨A, B - A, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨r, hr⟩
  · intro hcol
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R2))).mp hcol
    obtain ⟨rB, rfl⟩ := hv B (by simp); obtain ⟨rC, rfl⟩ := hv C (by simp)
    simp only [planarCollinearDet, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private noncomputable def cramerVec (b c : R2) (α β : ℝ) : R2 :=
  !₂[(α * c 1 - β * b 1) / (b 0 * c 1 - b 1 * c 0), (b 0 * β - c 0 * α) / (b 0 * c 1 - b 1 * c 0)]

private lemma inner_cramerVec_left {b c : R2} (hdet : b 0 * c 1 - b 1 * c 0 ≠ 0) (α β : ℝ) :
    ⟪b, cramerVec b c α β⟫ = α := by
  rw [r2_inner_eq, cramerVec, vec2_zero, vec2_one, mul_div_assoc', mul_div_assoc', ← add_div]
  calc (b 0 * (α * c 1 - β * b 1) + b 1 * (b 0 * β - c 0 * α)) / (b 0 * c 1 - b 1 * c 0)
      = α * (b 0 * c 1 - b 1 * c 0) / (b 0 * c 1 - b 1 * c 0) := by congr 1; ring
    _ = α := mul_div_cancel_right₀ α hdet

private lemma inner_cramerVec_right {b c : R2} (hdet : b 0 * c 1 - b 1 * c 0 ≠ 0) (α β : ℝ) :
    ⟪c, cramerVec b c α β⟫ = β := by
  rw [r2_inner_eq, cramerVec, vec2_zero, vec2_one, mul_div_assoc', mul_div_assoc', ← add_div]
  calc (c 0 * (α * c 1 - β * b 1) + c 1 * (b 0 * β - c 0 * α)) / (b 0 * c 1 - b 1 * c 0)
      = β * (b 0 * c 1 - b 1 * c 0) / (b 0 * c 1 - b 1 * c 0) := by congr 1; ring
    _ = β := mul_div_cancel_right₀ β hdet

private lemma eq_of_inner_eq_of_det_ne_zero {b c x y : R2} (hdet : b 0 * c 1 - b 1 * c 0 ≠ 0)
    (hb : ⟪b, x⟫ = ⟪b, y⟫) (hc : ⟪c, x⟫ = ⟪c, y⟫) : x = y := by
  rw [r2_inner_eq, r2_inner_eq] at hb hc
  have hx0 : (b 0 * c 1 - b 1 * c 0) * (x 0 - y 0) = 0 := by linear_combination c 1 * hb - b 1 * hc
  have hx1 : (b 0 * c 1 - b 1 * c 0) * (x 1 - y 1) = 0 := by linear_combination b 0 * hc - c 0 * hb
  exact r2_ext (sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp hx1).resolve_left hdet))

private noncomputable def quadRootsFinset (a b c : ℝ) : Finset ℝ :=
  if a = 0 then {-c / b}
  else {(-b + √(b ^ 2 - 4 * a * c)) / (2 * a), (-b - √(b ^ 2 - 4 * a * c)) / (2 * a)}

private lemma card_quadRootsFinset_le_two (a b c : ℝ) : (quadRootsFinset a b c).card ≤ 2 := by
  dsimp only [quadRootsFinset]; split_ifs
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)

private lemma mem_quadRootsFinset_of_eq_zero {a b c ρ : ℝ} (h_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hρ : a * ρ ^ 2 + b * ρ + c = 0) : ρ ∈ quadRootsFinset a b c := by
  dsimp only [quadRootsFinset]; split_ifs with ha
  · rw [ha, zero_mul, zero_add] at hρ; by_cases hb : b = 0
    · rw [hb, zero_mul, zero_add] at hρ
      exact False.elim (h_ne.elim (· ha) (·.elim (· hb) (· hρ)))
    · simp only [Finset.mem_singleton]; field_simp [hb]; linarith
  · have hsq : (2 * a * ρ + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination 4 * a * hρ
    have hsq' : (2 * a * ρ + b) ^ 2 = (√(b ^ 2 - 4 * a * c)) ^ 2 := by
      rw [hsq, Real.sq_sqrt (hsq ▸ sq_nonneg _)]
    have ha2 : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
    · left; field_simp [ha2]; linarith
    · right; field_simp [ha2]; linarith

private lemma cross_eq_zero_of_inner_sq_eq {v u : R2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    (hvu : (v 0 * u 0 + v 1 * u 1) ^ 2 = ‖v‖ ^ 2) : v 0 * u 1 - v 1 * u 0 = 0 := by
  refine sq_eq_zero_iff.mp ?_; have hv := r2_norm_sq v
  calc (v 0 * u 1 - v 1 * u 0) ^ 2
      = (v 0 ^ 2 + v 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) - (v 0 * u 0 + v 1 * u 1) ^ 2 := by ring
    _ = ‖v‖ ^ 2 * 1 - ‖v‖ ^ 2 := by rw [← hv, hu, hvu]
    _ = 0 := by ring

private lemma exists_sign_inner_of_abs_dist_sub {A B X : R2} {D : ℝ} (hD₀ : 0 ≤ D)
    (h : |dist A X - dist B X| = D) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s ^ 2 = 1 ∧
      ⟪B - A, X - A⟫ = (‖B - A‖ ^ 2 - D ^ 2) / 2 + (s * ‖X - A‖) * (-D) := by
  have hxA : dist A X = ‖X - A‖ := by rw [dist_comm, dist_eq_norm]
  have hxB : dist B X = ‖(X - A) - (B - A)‖ := by rw [dist_comm, dist_eq_norm]; congr 1; abel
  rw [hxA, hxB] at h
  obtain ⟨s, hs_pm, hxb⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖(X - A) - (B - A)‖ = ‖X - A‖ + s * D := by
    rcases (abs_eq hD₀).mp h with h1 | h1
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hs_sq : s ^ 2 = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
  have h1 : ‖(X - A) - (B - A)‖ ^ 2 = ‖X - A‖ ^ 2 - 2 * ⟪B - A, X - A⟫ + ‖B - A‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have h2 : ‖(X - A) - (B - A)‖ ^ 2 = ‖X - A‖ ^ 2 + 2 * D * (s * ‖X - A‖) + D ^ 2 := by
    rw [hxb]; linear_combination D ^ 2 * hs_sq
  exact ⟨s, hs_pm, hs_sq, by linarith⟩

/-- For non-collinear $A, B, C \in \mathbb{R}^2$ and $0 \le D \le \mathrm{dist}(A, B)$,
$0 \le H \le \mathrm{dist}(A, C)$, the two confocal hyperbolas meet in at most $4$ points. -/
theorem finite_and_ncard_le_four_of_abs_dist_sub_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) {D H : ℝ}
    (hD₀ : 0 ≤ D) (hD : D ≤ dist A B) (hH₀ : 0 ≤ H) (hH : H ≤ dist A C) :
    {X : EuclideanSpace ℝ (Fin 2) |
      |dist A X - dist B X| = D ∧ |dist A X - dist C X| = H}.Finite ∧
    {X : EuclideanSpace ℝ (Fin 2) |
      |dist A X - dist B X| = D ∧ |dist A X - dist C X| = H}.ncard ≤ 4 := by
  let b : R2 := B - A; let c : R2 := C - A
  have hdet : b 0 * c 1 - b 1 * c 0 ≠ 0 :=
    fun h0 ↦ hABC (planarCollinearDet_eq_zero_iff_collinear.mp h0)
  have hb_dist : ‖b‖ = dist A B := by rw [dist_comm, dist_eq_norm]
  have hc_dist : ‖c‖ = dist A C := by rw [dist_comm, dist_eq_norm]
  let u₀ : R2 := cramerVec b c ((‖b‖ ^ 2 - D ^ 2) / 2) ((‖c‖ ^ 2 - H ^ 2) / 2)
  let uEps : ℝ → R2 := fun ε ↦ cramerVec b c (-D) (-ε * H)
  let rootsFor : ℝ → Finset ℝ := fun ε ↦
    quadRootsFinset (‖uEps ε‖ ^ 2 - 1) (2 * ⟪u₀, uEps ε⟫) (‖u₀‖ ^ 2)
  let ptsFor : ℝ → Finset R2 := fun ε ↦ (rootsFor ε).image fun ρ ↦ A + (u₀ + ρ • uEps ε)
  let F : Finset R2 := ptsFor 1 ∪ ptsFor (-1)
  have hF_card : F.card ≤ 4 :=
    (Finset.card_union_le _ _).trans <| (add_le_add Finset.card_image_le Finset.card_image_le).trans
      (add_le_add (card_quadRootsFinset_le_two _ _ _) (card_quadRootsFinset_le_two _ _ _))
  have hquad_nontriv : ∀ ε : ℝ, ε ^ 2 = 1 →
      ‖uEps ε‖ ^ 2 - 1 ≠ 0 ∨ 2 * ⟪u₀, uEps ε⟫ ≠ 0 ∨ ‖u₀‖ ^ 2 ≠ 0 := by
    intro ε hεsq; rcases lt_or_eq_of_le hD with hD_lt | hD_eq
    · right; right; refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun hu0 ↦ ?_)
      have hb0 := inner_cramerVec_left hdet ((‖b‖ ^ 2 - D ^ 2) / 2) ((‖c‖ ^ 2 - H ^ 2) / 2)
      change ⟪b, u₀⟫ = _ at hb0; rw [hu0, inner_zero_right] at hb0; nlinarith [norm_nonneg b]
    · rcases lt_or_eq_of_le hH with hH_lt | hH_eq
      · right; right; refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun hu0 ↦ ?_)
        have hc0 := inner_cramerVec_right hdet ((‖b‖ ^ 2 - D ^ 2) / 2) ((‖c‖ ^ 2 - H ^ 2) / 2)
        change ⟪c, u₀⟫ = _ at hc0; rw [hu0, inner_zero_right] at hc0; nlinarith [norm_nonneg c]
      · left; intro hnorm1
        have hu_sq : (uEps ε 0) ^ 2 + (uEps ε 1) ^ 2 = 1 := by rw [← r2_norm_sq]; linarith
        have hbu : b 0 * uEps ε 0 + b 1 * uEps ε 1 = -‖b‖ := by
          rw [← r2_inner_eq, inner_cramerVec_left hdet, hD_eq, hb_dist]
        have hcu : c 0 * uEps ε 0 + c 1 * uEps ε 1 = -ε * ‖c‖ := by
          rw [← r2_inner_eq, inner_cramerVec_right hdet, hH_eq, hc_dist]
        have hcb := cross_eq_zero_of_inner_sq_eq hu_sq (by rw [hbu]; ring)
        have hcc := cross_eq_zero_of_inner_sq_eq hu_sq
          (by rw [hcu]; linear_combination ‖c‖ ^ 2 * hεsq)
        have h0 : (b 0 * c 1 - b 1 * c 0) * uEps ε 0 = 0 := by
          linear_combination c 0 * hcb - b 0 * hcc
        have h1 : (b 0 * c 1 - b 1 * c 0) * uEps ε 1 = 0 := by
          linear_combination c 1 * hcb - b 1 * hcc
        rw [(mul_eq_zero.mp h0).resolve_left hdet, (mul_eq_zero.mp h1).resolve_left hdet] at hu_sq
        norm_num at hu_sq
  have hsub : {X : R2 | |dist A X - dist B X| = D ∧ |dist A X - dist C X| = H} ⊆ (F : Set R2) := by
    rintro X ⟨hXD, hXH⟩
    obtain ⟨s₁, hs₁_pm, hs₁_sq, hbx⟩ := exists_sign_inner_of_abs_dist_sub hD₀ hXD
    obtain ⟨s₂, hs₂_pm, hs₂_sq, hcx₀⟩ := exists_sign_inner_of_abs_dist_sub hH₀ hXH
    let ε : ℝ := s₁ * s₂; let ρ : ℝ := s₁ * ‖X - A‖
    have hε_pm : ε = 1 ∨ ε = -1 := by
      rcases hs₁_pm with rfl | rfl <;> rcases hs₂_pm with rfl | rfl <;> simp [ε]
    have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; rw [mul_pow, hs₁_sq, hs₂_sq, one_mul]
    have hρ_sq : ρ ^ 2 = ‖X - A‖ ^ 2 := by dsimp only [ρ]; rw [mul_pow, hs₁_sq, one_mul]
    have hcx : ⟪c, X - A⟫ = (‖c‖ ^ 2 - H ^ 2) / 2 + ρ * (-ε * H) := by
      change ⟪c, X - A⟫ = _ at hcx₀; rw [hcx₀]; dsimp only [ε, ρ]
      linear_combination s₂ * ‖X - A‖ * H * hs₁_sq
    have hx_eq : X - A = u₀ + ρ • uEps ε :=
      eq_of_inner_eq_of_det_ne_zero hdet
        (by rw [inner_add_right, inner_smul_right, inner_cramerVec_left hdet,
              inner_cramerVec_left hdet]; exact hbx)
        (by rw [inner_add_right, inner_smul_right, inner_cramerVec_right hdet,
              inner_cramerVec_right hdet]; exact hcx)
    have hρ_quad : (‖uEps ε‖ ^ 2 - 1) * ρ ^ 2 + 2 * ⟪u₀, uEps ε⟫ * ρ + ‖u₀‖ ^ 2 = 0 := by
      have hnorm_x : ‖u₀ + ρ • uEps ε‖ ^ 2 = ρ ^ 2 := by rw [← hx_eq, hρ_sq]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        at hnorm_x; linarith
    have hX_pts : X ∈ ptsFor ε :=
      Finset.mem_image.mpr ⟨ρ, mem_quadRootsFinset_of_eq_zero (hquad_nontriv ε hε_sq) hρ_quad,
        by rw [← hx_eq]; abel⟩
    simp only [F, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact hε_pm.elim (fun h1 ↦ Or.inl (h1 ▸ hX_pts)) (fun h1 ↦ Or.inr (h1 ▸ hX_pts))
  exact ⟨F.finite_toSet.subset hsub,
    (Set.ncard_le_ncard hsub F.finite_toSet).trans (by simpa using hF_card)⟩

/-- For non-collinear $A, B, C \in \mathbb{R}^2$, the set of planar points at integer distances
from $A, B, C$ is finite of size $\le 4(\lfloor \mathrm{dist}(A, B) \rfloor + 1)(\lfloor
\mathrm{dist}(A, C) \rfloor + 1)$. -/
theorem finite_and_ncard_le_of_int_dist_three {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    {X : EuclideanSpace ℝ (Fin 2) |
      (∃ d : ℤ, dist A X = d) ∧ (∃ d : ℤ, dist B X = d) ∧ (∃ d : ℤ, dist C X = d)}.Finite ∧
    {X : EuclideanSpace ℝ (Fin 2) |
      (∃ d : ℤ, dist A X = d) ∧ (∃ d : ℤ, dist B X = d) ∧ (∃ d : ℤ, dist C X = d)}.ncard ≤
        4 * (⌊dist A B⌋₊ + 1) * (⌊dist A C⌋₊ + 1) := by
  let idx : Finset (ℕ × ℕ) :=
    Finset.range (⌊dist A B⌋₊ + 1) ×ˢ Finset.range (⌊dist A C⌋₊ + 1)
  let piece : ℕ × ℕ → Set R2 := fun p ↦
    {X : R2 | |dist A X - dist B X| = (p.1 : ℝ) ∧ |dist A X - dist C X| = (p.2 : ℝ)}
  have hpiece : ∀ p ∈ idx, (piece p).Finite ∧ (piece p).ncard ≤ 4 := by
    rintro ⟨m, n⟩ hp; simp only [idx, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
    exact finite_and_ncard_le_four_of_abs_dist_sub_eq hABC
      (Nat.cast_nonneg m) ((Nat.cast_le.mpr hp.1).trans (Nat.floor_le dist_nonneg))
      (Nat.cast_nonneg n) ((Nat.cast_le.mpr hp.2).trans (Nat.floor_le dist_nonneg))
  let U : Finset R2 := idx.attach.biUnion fun q ↦ (hpiece q.val q.property).1.toFinset
  have hsub : {X : R2 |
      (∃ d : ℤ, dist A X = d) ∧ (∃ d : ℤ, dist B X = d) ∧ (∃ d : ℤ, dist C X = d)} ⊆
        (U : Set R2) := by
    rintro X ⟨⟨da, hda⟩, ⟨db, hdb⟩, ⟨dc, hdc⟩⟩
    let m : ℕ := (da - db).natAbs; let n : ℕ := (da - dc).natAbs
    have hm_eq : |dist A X - dist B X| = (m : ℝ) := by
      rw [hda, hdb, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hn_eq : |dist A X - dist C X| = (n : ℝ) := by
      rw [hda, hdc, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hmn : (m, n) ∈ idx := by
      simp only [idx, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨Nat.le_floor (hm_eq ▸ abs_dist_sub_le A B X),
        Nat.le_floor (hn_eq ▸ abs_dist_sub_le A C X)⟩
    exact Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr
      ⟨⟨(m, n), hmn⟩, Finset.mem_attach _ _, (hpiece (m, n) hmn).1.mem_toFinset.mpr ⟨hm_eq, hn_eq⟩⟩
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  calc {X : R2 |
          (∃ d : ℤ, dist A X = d) ∧ (∃ d : ℤ, dist B X = d) ∧ (∃ d : ℤ, dist C X = d)}.ncard
      ≤ (U : Set R2).ncard := Set.ncard_le_ncard hsub U.finite_toSet
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ ∑ q ∈ idx.attach, ((hpiece q.val q.property).1.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ idx.attach, 4 := Finset.sum_le_sum fun q _ ↦ by
        rw [← Set.ncard_eq_toFinset_card _ (hpiece q.val q.property).1]; exact
          (hpiece q.val q.property).2
    _ = 4 * (⌊dist A B⌋₊ + 1) * (⌊dist A C⌋₊ + 1) := by
        simp only [Finset.sum_const, Finset.card_attach, idx, Finset.card_product,
          Finset.card_range, smul_eq_mul]; ring

/-- Specialization of `finite_and_ncard_le_of_int_dist_three` when $\mathrm{dist}(A, B) = m$ and
$\mathrm{dist}(A, C) = n$ for $m, n \in \mathbb{N}$. -/
theorem finite_and_ncard_le_of_int_dist_three_of_dist_eq_nat {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) {m n : ℕ}
    (hAB : dist A B = m) (hAC : dist A C = n) :
    {X : EuclideanSpace ℝ (Fin 2) |
      (∃ d : ℤ, dist A X = d) ∧ (∃ d : ℤ, dist B X = d) ∧ (∃ d : ℤ, dist C X = d)}.Finite ∧
    {X : EuclideanSpace ℝ (Fin 2) |
      (∃ d : ℤ, dist A X = d) ∧ (∃ d : ℤ, dist B X = d) ∧ (∃ d : ℤ, dist C X = d)}.ncard ≤
        4 * (m + 1) * (n + 1) := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_le_of_int_dist_three hABC
  rw [hAB, Nat.floor_natCast, hAC, Nat.floor_natCast] at hcard; exact ⟨hfin, hcard⟩

/-- **Anning--Erdős Theorem**: every infinite planar integral distance set is collinear. -/
theorem collinear_of_infinite_isIntegralDistanceSet
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hInf : P.Infinite) (hInt : IsIntegralDistanceSet P) :
    Collinear ℝ P := by
  by_contra hnotCol
  have hex : ∃ A ∈ P, ∃ B ∈ P, ∃ C ∈ P, ¬ Collinear ℝ ({A, B, C} : Set R2) := by
    by_contra! hallCol; obtain ⟨A, hA, B, hB, hAB⟩ := hInf.nontrivial
    have hsub_line : P ⊆ (line[ℝ, A, B] : Set R2) := fun X hX ↦
      (hallCol A hA B hB X hX).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB
    have hspan_le : vectorSpan ℝ P ≤ vectorSpan ℝ ({A, B} : Set R2) := by
      rw [← direction_affineSpan, ← direction_affineSpan]
      exact AffineSubspace.direction_le (affineSpan_le.mpr hsub_line)
    exact hnotCol ((Submodule.rank_mono hspan_le).trans (collinear_pair ℝ A B))
  obtain ⟨A, hA, B, hB, C, hC, hABC⟩ := hex; rw [isIntegralDistanceSet_iff] at hInt
  exact hInf <| (finite_and_ncard_le_of_int_dist_three hABC).1.subset fun X hX ↦
    ⟨hInt hA hX, hInt hB hX, hInt hC hX⟩

end PaperLib.EuclideanGeometry
