module

public import PaperLib.Combinatorics.LatticePolytope.ConvexScaling
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real

/-!
# Primitive Integer Vectors, Lattice Segments, and Unimodular Equivalences

Reusable Layer 3 theory of primitive integer vectors in $\mathbb{Z}^\iota$, unimodular matrix
preservation via $\mathrm{GL}(\iota, \mathbb{Z})$, lattice polytopes, primitive lattice segments
and lattice lengths, empty lattice polytopes, linear-functional extrema on lattice polytopes, and
matrix presentations $x \mapsto A x + v$ of unimodular affine equivalences.

## Main declarations

- Primitive vectors and $\mathrm{GL}(\iota, \mathbb{Z})$ invariance:
  `LatticePolytope.IsPrimitiveVec`, `LatticePolytope.transposeGL`,
  `LatticePolytope.IsPrimitiveVec.mulVec_gl`, `LatticePolytope.IsPrimitiveVec.vecMul_gl`,
  `LatticePolytope.isPrimitiveVec_row_of_gl`, `LatticePolytope.isPrimitiveVec_sum_rows_of_gl`,
  `LatticePolytope.exists_primitiveVec_direction`,
  `LatticePolytope.IsPrimitiveVec.exists_int_smul_of_intCast_eq`.
- Lattice polytopes, primitive segments, and emptiness: `LatticePolytope.IsLatticePolytope`,
  `LatticePolytope.IsPrimitiveSegment`, `LatticePolytope.latticeSegmentLength`,
  `LatticePolytope.ncard_latticePoints_segment`, `LatticePolytope.latticeSegmentLength_eq_gcd`,
  `LatticePolytope.isPrimitiveSegment_iff_latticeSegmentLength_eq_one`,
  `LatticePolytope.isPrimitiveSegment_iff_isPrimitiveVec_sub`,
  `LatticePolytope.IsEmptyLatticePolytope`, `LatticePolytope.affineEquiv_image_extremePoints`.
- Linear functional extrema on polytopes: `LatticePolytope.isBounded_image_linear`,
  `LatticePolytope.sSup_image_linear_convexHull_finset`,
  `LatticePolytope.sInf_image_linear_convexHull_finset`,
  `LatticePolytope.IsCompact.exists_mem_eq_sSup_linear`,
  `LatticePolytope.IsCompact.exists_mem_eq_sInf_linear`,
  `LatticePolytope.IsLatticePolytope.exists_int_eq_sSup_sInf_linear`.
- Matrix unimodular equivalences and row operations: `LatticePolytope.matrixAffineEquiv`,
  `LatticePolytope.isUnimodularAffineEquiv_matrixAffineEquiv`,
  `LatticePolytope.isUnimodularAffineEquiv_iff_exists_gl`,
  `LatticePolytope.exists_gl_of_abs_det_eq_one`, `LatticePolytope.permMatrixGL`,
  `LatticePolytope.negRowGL`, `LatticePolytope.rowReplaceNegSum`.

## References

* Abdulrahman Alajmi, Sayok Chakravarty, Zachary Kaplan, Jenya Soprunova, *Lattice Size in
  Higher Dimension*, arXiv:2209.00712 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Pointwise

namespace LatticePolytope

/-! ### Integer-cast, matrix, and linear-bound utilities -/

section IntCastHelpers

@[simp] theorem intCast_neg {ι : Type*} (z : ι → ℤ) : intCast (-z) = -intCast z := by
  funext i; simp

/-- Integer scalar multiplication commutes with `LatticePolytope.intCast`. -/
theorem intCast_zsmul {ι : Type*} (k : ℤ) (z : ι → ℤ) :
    intCast (k • z) = (k : ℝ) • intCast z := by
  funext i; simp [intCast_apply]

@[simp] theorem intCast_sum {α ι : Type*} (s : Finset α) (f : α → ι → ℤ) :
    intCast (∑ a ∈ s, f a) = ∑ a ∈ s, intCast (f a) := by
  funext i; simp [intCast_apply]

/-- Matrix multiplication over `ℤ` commutes with `LatticePolytope.intCast`. -/
theorem intCast_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℤ) (z : ι → ℤ) :
    intCast (A *ᵥ z) = (A.map (Int.cast : ℤ → ℝ)) *ᵥ intCast z := by
  funext i
  simp [intCast_apply, Matrix.mulVec, dotProduct]

private lemma linear_image_abs_le {ι : Type*} [Fintype ι] (c : ι → ℝ) {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    ∃ M : ℝ, ∀ x ∈ P, |∑ i, c i * x i| ≤ M := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP
  refine ⟨∑ i, |c i| * max R 0, fun x hx ↦ ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans (hxR.trans (le_max_left R 0)))
    (abs_nonneg _)

/-- The image of a bounded set in `ℝ^ι` under any linear functional is bounded above and below.
-/
theorem isBounded_image_linear {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    BddAbove ((fun x ↦ ∑ i, c i * x i) '' P) ∧
      BddBelow ((fun x ↦ ∑ i, c i * x i) '' P) := by
  obtain ⟨M, hM⟩ := linear_image_abs_le c hP
  refine ⟨⟨M, ?_⟩, ⟨-M, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hM x hx)).2
  · rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hM x hx)).1

end IntCastHelpers

/-! ### Primitive integer vectors and unimodular matrix invariance -/

section PrimitiveVec

variable {ι : Type*} [Fintype ι]

/-- An integer vector $v \in \mathbb{Z}^\iota$ is primitive if the gcd of its entries is $1$. -/
@[expose] def IsPrimitiveVec (v : ι → ℤ) : Prop :=
  Finset.univ.gcd (fun i ↦ (v i).natAbs) = 1

/-- Definitional characterization of `LatticePolytope.IsPrimitiveVec`. -/
theorem isPrimitiveVec_def (v : ι → ℤ) :
    IsPrimitiveVec v = (Finset.univ.gcd (fun i ↦ (v i).natAbs) = 1) := rfl

@[grind =] theorem isPrimitiveVec_iff {v : ι → ℤ} :
    IsPrimitiveVec v ↔ Finset.univ.gcd (fun i ↦ (v i).natAbs) = 1 := Iff.rfl

/-- Every primitive integer vector is nonzero. -/
theorem IsPrimitiveVec.ne_zero {v : ι → ℤ} (hv : IsPrimitiveVec v) : v ≠ 0 := by
  intro h0
  subst h0
  rw [isPrimitiveVec_iff] at hv
  have hz : Finset.univ.gcd (fun i : ι ↦ ((0 : ι → ℤ) i).natAbs) = 0 :=
    Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
  rw [hz] at hv
  exact one_ne_zero hv.symm

@[simp, grind =] theorem isPrimitiveVec_neg_iff {v : ι → ℤ} :
    IsPrimitiveVec (-v) ↔ IsPrimitiveVec v := by
  simp [isPrimitiveVec_iff]

/-- If a coordinate of $v \in \mathbb{Z}^\iota$ has absolute value $1$, then $v$ is primitive. -/
theorem IsPrimitiveVec.of_natAbs_apply_eq_one {v : ι → ℤ} {i : ι}
    (hi : (v i).natAbs = 1) : IsPrimitiveVec v := by
  rw [isPrimitiveVec_iff]
  exact Nat.eq_one_of_dvd_one (hi ▸ Finset.gcd_dvd (Finset.mem_univ i))

/-- If a coordinate of $v \in \mathbb{Z}^\iota$ equals $1$, then $v$ is primitive. -/
theorem IsPrimitiveVec.of_apply_eq_one {v : ι → ℤ} {i : ι} (hi : v i = 1) :
    IsPrimitiveVec v :=
  IsPrimitiveVec.of_natAbs_apply_eq_one (by rw [hi]; rfl)

/-- Standard basis integer vectors $e_i \in \mathbb{Z}^\iota$ are primitive. -/
theorem isPrimitiveVec_pi_single_one [DecidableEq ι] (i : ι) :
    IsPrimitiveVec (Pi.single i (1 : ℤ)) :=
  IsPrimitiveVec.of_apply_eq_one (Pi.single_eq_same i 1)

/-- If a primitive vector is an integer multiple $k \cdot w$, then $k = 1$ or $k = -1$. -/
theorem IsPrimitiveVec.eq_one_or_neg_one_of_eq_smul {v w : ι → ℤ} {k : ℤ}
    (hv : IsPrimitiveVec v) (h : v = k • w) : k = 1 ∨ k = -1 := by
  have hdvd : k.natAbs ∣ 1 := by
    rw [← hv]
    refine Finset.dvd_gcd fun i _ ↦ ?_
    have hi : v i = k * w i := by simpa using congrFun h i
    rw [hi, Int.natAbs_mul]
    exact dvd_mul_right _ _
  exact Int.natAbs_eq_iff.mp (Nat.eq_one_of_dvd_one hdvd)

/-- Transpose of a unimodular matrix in $\mathrm{GL}(\iota, R)$. -/
@[expose] def transposeGL {R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix.GeneralLinearGroup ι R) : Matrix.GeneralLinearGroup ι R where
  val := (A : Matrix ι ι R)ᵀ
  inv := ((A⁻¹ : Matrix.GeneralLinearGroup ι R) : Matrix ι ι R)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

@[simp] theorem coe_transposeGL {R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix.GeneralLinearGroup ι R) :
    ((transposeGL A : Matrix.GeneralLinearGroup ι R) : Matrix ι ι R) = (A : Matrix ι ι R)ᵀ := rfl

@[simp] theorem transposeGL_inv {R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix.GeneralLinearGroup ι R) :
    transposeGL A⁻¹ = (transposeGL A)⁻¹ := Units.ext rfl

/-- Left multiplication by an integer unimodular matrix preserves primitivity. -/
theorem IsPrimitiveVec.mulVec_gl [DecidableEq ι] {v : ι → ℤ} (hv : IsPrimitiveVec v)
    (A : Matrix.GeneralLinearGroup ι ℤ) : IsPrimitiveVec ((A : Matrix ι ι ℤ) *ᵥ v) := by
  let u : ι → ℤ := (A : Matrix ι ι ℤ) *ᵥ v
  let g : ℕ := Finset.univ.gcd fun i ↦ (u i).natAbs
  have hgu : ∀ i, (g : ℤ) ∣ u i := fun i ↦
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have hv_eq : v = ((A⁻¹ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) *ᵥ u := by
    simp [u, Matrix.mulVec_mulVec]
  have hgv : ∀ j, (g : ℤ) ∣ v j := fun j ↦ by
    have hj := congrFun hv_eq j
    simp only [Matrix.mulVec, dotProduct] at hj
    rw [hj]
    exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hgu i) _
  rw [isPrimitiveVec_iff] at hv ⊢
  exact Nat.eq_one_of_dvd_one (hv ▸ Finset.dvd_gcd fun j _ ↦ Int.natCast_dvd.mp (hgv j))

@[simp, grind =] theorem isPrimitiveVec_mulVec_gl_iff [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ) :
    IsPrimitiveVec ((A : Matrix ι ι ℤ) *ᵥ v) ↔ IsPrimitiveVec v :=
  ⟨fun h ↦ by simpa [Matrix.mulVec_mulVec] using h.mulVec_gl A⁻¹, fun h ↦ h.mulVec_gl A⟩

/-- Right multiplication by an integer unimodular matrix preserves primitivity. -/
theorem IsPrimitiveVec.vecMul_gl [DecidableEq ι] {v : ι → ℤ} (hv : IsPrimitiveVec v)
    (A : Matrix.GeneralLinearGroup ι ℤ) : IsPrimitiveVec (v ᵥ* (A : Matrix ι ι ℤ)) := by
  rw [← Matrix.mulVec_transpose]
  exact hv.mulVec_gl (transposeGL A)

@[simp, grind =] theorem isPrimitiveVec_vecMul_gl_iff [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ) :
    IsPrimitiveVec (v ᵥ* (A : Matrix ι ι ℤ)) ↔ IsPrimitiveVec v := by
  rw [← Matrix.mulVec_transpose, ← coe_transposeGL, isPrimitiveVec_mulVec_gl_iff]

/-- Every row of an integer unimodular matrix $A \in \mathrm{GL}(\iota, \mathbb{Z})$ is
primitive. -/
theorem isPrimitiveVec_row_of_gl [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ) (i : ι) :
    IsPrimitiveVec (fun j ↦ (A : Matrix ι ι ℤ) i j) := by
  have heq : (fun j ↦ (A : Matrix ι ι ℤ) i j) =
      Pi.single i (1 : ℤ) ᵥ* (A : Matrix ι ι ℤ) := by
    funext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [heq]
  exact (isPrimitiveVec_pi_single_one i).vecMul_gl A

/-- The sum of any nonempty finite collection of rows of an integer unimodular matrix
$A \in \mathrm{GL}(\iota, \mathbb{Z})$ is primitive. -/
theorem isPrimitiveVec_sum_rows_of_gl [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ)
    {S : Finset ι} (hS : S.Nonempty) :
    IsPrimitiveVec (fun j ↦ ∑ i ∈ S, (A : Matrix ι ι ℤ) i j) := by
  classical
  let e : ι → ℤ := fun i ↦ if i ∈ S then 1 else 0
  have heq : (fun j ↦ ∑ i ∈ S, (A : Matrix ι ι ℤ) i j) = e ᵥ* (A : Matrix ι ι ℤ) := by
    funext j
    simp [Matrix.vecMul, dotProduct, e]
  rcases hS with ⟨i₀, hi₀⟩
  rw [heq]
  exact (IsPrimitiveVec.of_apply_eq_one (v := e) (i := i₀) (by simp [e, hi₀])).vecMul_gl A

/-- Factors any nonzero integer vector $v \in \mathbb{Z}^\iota$ as $v = g \cdot w$ with $g > 0$
and $w$ primitive, such that every integer vector on $\mathbb{R} \cdot w$ is an integer
multiple of $w$. -/
theorem exists_primitiveVec_direction {v : ι → ℤ} (hv : v ≠ 0) :
    ∃ (g : ℕ) (w : ι → ℤ), 0 < g ∧ IsPrimitiveVec w ∧ v = (g : ℤ) • w ∧
      ∀ (r : ℝ) (z : ι → ℤ),
        intCast z = r • intCast w → ∃ k : ℤ, (k : ℝ) = r ∧ z = k • w := by
  rcases exists_primitive_direction hv with ⟨g, w, hg, hw_ne, hvw, hprim⟩
  have hw_prim : IsPrimitiveVec w := by
    let g₀ : ℕ := Finset.univ.gcd fun i ↦ (w i).natAbs
    have hg₀_pos : 0 < g₀ := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hw_ne (funext fun i ↦ ?_)
      have hd := Finset.gcd_dvd (f := fun j ↦ (w j).natAbs) (Finset.mem_univ i)
      dsimp only [g₀] at h0
      rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
      exact hd
    let u : ι → ℤ := fun i ↦ w i / (g₀ : ℤ)
    have hwu : w = (g₀ : ℤ) • u := funext fun i ↦ by
      have hdvd : (g₀ : ℤ) ∣ w i :=
        Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j ↦ (w j).natAbs) (Finset.mem_univ i))
      simpa only [Pi.smul_apply, smul_eq_mul] using (Int.mul_ediv_cancel' hdvd).symm
    have hcast : intCast u = ((g₀ : ℝ)⁻¹) • intCast w := by
      rw [hwu, intCast_zsmul, Int.cast_natCast, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hg₀_pos.ne'), one_smul]
    rcases hprim _ u hcast with ⟨k, hk, _⟩
    have hmul : (g₀ : ℤ) * k = 1 := by
      exact_mod_cast (by
        rw [hk, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hg₀_pos.ne')] :
          (g₀ : ℝ) * (k : ℝ) = 1)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ⟨k, hmul.symm⟩)
  exact ⟨g, w, hg, hw_prim, hvw, hprim⟩

/-- Every integer vector lying on the real line spanned by a primitive vector $w$ is an integer
multiple of $w$. -/
theorem IsPrimitiveVec.exists_int_smul_of_intCast_eq {w : ι → ℤ} (hw : IsPrimitiveVec w)
    {r : ℝ} {z : ι → ℤ} (hz : intCast z = r • intCast w) :
    ∃ k : ℤ, (k : ℝ) = r ∧ z = k • w := by
  rcases exists_primitiveVec_direction hw.ne_zero with ⟨g, w', _, _, hgw, hprim⟩
  rcases hw.eq_one_or_neg_one_of_eq_smul hgw with hg1 | hg1
  · have hg_eq1 : g = 1 := by omega
    have hw_eq : w' = w := by simpa [hg_eq1] using hgw.symm
    rw [← hw_eq] at hz
    rcases hprim r z hz with ⟨k, hk, rfl⟩
    exact ⟨k, hk, by rw [hw_eq]⟩
  · omega

end PrimitiveVec

/-! ### Lattice polytopes, primitive segments, and empty lattice polytopes -/

section LatticePolytopes

variable {ι : Type*}

/-- A subset $P \subseteq \mathbb{R}^\iota$ is a lattice polytope if it is the convex hull of a
finite set of integer lattice points. -/
@[expose] def IsLatticePolytope (P : Set (ι → ℝ)) : Prop :=
  ∃ S : Finset (ι → ℤ), P = convexHull ℝ (intCast '' (S : Set (ι → ℤ)))

/-- Definitional characterization of `LatticePolytope.IsLatticePolytope`. -/
theorem isLatticePolytope_def (P : Set (ι → ℝ)) :
    IsLatticePolytope P =
      ∃ S : Finset (ι → ℤ), P = convexHull ℝ (intCast '' (S : Set (ι → ℤ))) := rfl

@[simp, grind =] theorem isLatticePolytope_iff {P : Set (ι → ℝ)} :
    IsLatticePolytope P ↔
      ∃ S : Finset (ι → ℤ), P = convexHull ℝ (intCast '' (S : Set (ι → ℤ))) := Iff.rfl

/-- The convex hull of a finite set of integer lattice points is a lattice polytope. -/
theorem isLatticePolytope_convexHull (S : Finset (ι → ℤ)) :
    IsLatticePolytope (convexHull ℝ (intCast '' (S : Set (ι → ℤ)))) := ⟨S, rfl⟩

/-- The empty set is a lattice polytope. -/
theorem isLatticePolytope_empty : IsLatticePolytope (∅ : Set (ι → ℝ)) := ⟨∅, by simp⟩

/-- Every lattice polytope is convex over $\mathbb{R}$. -/
theorem IsLatticePolytope.convex {P : Set (ι → ℝ)} (hP : IsLatticePolytope P) :
    Convex ℝ P := by
  rcases hP with ⟨S, rfl⟩
  exact convex_convexHull ℝ _

/-- Every lattice polytope is compact. -/
theorem IsLatticePolytope.isCompact {P : Set (ι → ℝ)} (hP : IsLatticePolytope P) :
    IsCompact P := by
  rcases hP with ⟨S, rfl⟩
  exact (S.finite_toSet.image intCast).isCompact_convexHull ℝ

/-- Every lattice polytope is closed. -/
theorem IsLatticePolytope.isClosed {P : Set (ι → ℝ)} (hP : IsLatticePolytope P) : IsClosed P :=
  hP.isCompact.isClosed

/-- Every lattice polytope is bounded. -/
theorem IsLatticePolytope.isBounded {P : Set (ι → ℝ)} (hP : IsLatticePolytope P) :
    Bornology.IsBounded P :=
  Bornology.forall_isBounded_image_eval_iff.mp fun i ↦
    (hP.isCompact.image (continuous_apply i)).isBounded

/-- Natural-number dilations preserve `LatticePolytope.IsLatticePolytope`. -/
theorem IsLatticePolytope.nsmul {P : Set (ι → ℝ)} (hP : IsLatticePolytope P) (n : ℕ) :
    IsLatticePolytope ((n : ℝ) • P) := by
  classical
  rcases hP with ⟨S, rfl⟩
  refine ⟨S.image (fun z : ι → ℤ ↦ (n : ℤ) • z), ?_⟩
  rw [← convexHull_smul]
  congr 1
  ext x
  simp only [Set.mem_smul_set, Set.mem_image, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(n : ℤ) • z, ⟨z, hz, rfl⟩, by rw [intCast_zsmul, Int.cast_natCast]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨intCast z, ⟨z, hz, rfl⟩, by rw [intCast_zsmul, Int.cast_natCast]⟩

/-- The inverse of a unimodular affine equivalence is unimodular. -/
theorem IsUnimodularAffineEquiv.symm {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) : IsUnimodularAffineEquiv f.symm := by
  rw [isUnimodularAffineEquiv_iff] at hf ⊢; exact ⟨hf.2, hf.1⟩

/-- Unimodular affine equivalences preserve `LatticePolytope.IsLatticePolytope`. -/
theorem IsLatticePolytope.image_affineEquiv {κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : IsLatticePolytope P) :
    IsLatticePolytope (f '' P) := by
  classical
  rw [isUnimodularAffineEquiv_iff] at hf
  rcases hP with ⟨S, rfl⟩
  refine ⟨S.image (fun z ↦ (hf.1 z).choose), ?_⟩
  change f.toAffineMap '' convexHull ℝ (intCast '' (S : Set (ι → ℤ))) = _
  rw [f.toAffineMap.image_convexHull]
  congr 1
  ext y
  simp only [AffineEquiv.coe_toAffineMap, Set.mem_image, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(hf.1 z).choose, ⟨z, hz, rfl⟩, (hf.1 z).choose_spec.symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨intCast z, ⟨z, hz, rfl⟩, (hf.1 z).choose_spec⟩

/-- Every extreme point of a lattice polytope lies in the integer lattice. -/
theorem IsLatticePolytope.extremePoints_subset_range_intCast {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) : P.extremePoints ℝ ⊆ Set.range intCast := by
  rcases hP with ⟨S, rfl⟩
  intro x hx
  rcases extremePoints_convexHull_subset hx with ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

/-- Affine equivalences preserve extreme points. -/
theorem affineEquiv_image_extremePoints {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E ≃ᵃ[ℝ] F) (s : Set E) :
    f '' s.extremePoints ℝ = (f '' s).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  have hseg : ∀ a b : E, f '' openSegment ℝ a b = openSegment ℝ (f a) (f b) :=
    image_openSegment ℝ f.toAffineMap
  simp only [mem_extremePoints_iff_left, f.injective.mem_set_image]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y₁ hy₁ y₂ hy₂ hy_seg ↦ ?_⟩
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    rw [← hseg x₁ x₂] at hy_seg
    rcases hy_seg with ⟨z, hz, hfz⟩
    have hzx : z = x := f.injective hfz
    exact congrArg f (h x₁ hx₁ x₂ hx₂ (hzx ▸ hz))
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun x₁ hx₁ x₂ hx₂ hx_seg ↦ ?_⟩
    have hfx_seg : f x ∈ openSegment ℝ (f x₁) (f x₂) := by
      rw [← hseg x₁ x₂]
      exact ⟨x, hx_seg, rfl⟩
    exact f.injective (h (f x₁) ⟨x₁, hx₁, rfl⟩ (f x₂) ⟨x₂, hx₂, rfl⟩ hfx_seg)

/-- Supremum of a linear functional on the convex hull of a nonempty finset equals the finset
maximum. -/
theorem sSup_image_linear_convexHull_finset [Fintype ι] (c : ι → ℝ) {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) :
    sSup ((fun x ↦ ∑ i, c i * x i) '' convexHull ℝ (S : Set (ι → ℝ))) =
      S.sup' hS (fun x ↦ ∑ i, c i * x i) := by
  let L : (ι → ℝ) → ℝ := fun x ↦ ∑ i, c i * x i
  let M : ℝ := S.sup' hS L
  obtain ⟨v, hvS, hvM⟩ := Finset.exists_mem_eq_sup' hS L
  refine le_antisymm (csSup_le ?_ ?_)
    (le_csSup ?_ ⟨v, subset_convexHull ℝ _ hvS, hvM.symm⟩)
  · exact ⟨M, v, subset_convexHull ℝ _ hvS, hvM.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hconv : Convex ℝ {z : ι → ℝ | L z ≤ M} := by
      intro a ha b hb u v hu hv huv
      have hlin : L (u • a + v • b) = u * L a + v * L b := by
        simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      calc L (u • a + v • b) = u * L a + v * L b := hlin
        _ ≤ u * M + v * M := add_le_add (mul_le_mul_of_nonneg_left ha hu)
            (mul_le_mul_of_nonneg_left hb hv)
        _ = M := by rw [← add_mul, huv, one_mul]
    exact convexHull_min (fun z hz ↦ Finset.le_sup' L hz) hconv hx
  · exact (isBounded_image_linear c (S.finite_toSet.isCompact_convexHull ℝ).isBounded).1

/-- Infimum of a linear functional on the convex hull of a nonempty finset equals the finset
minimum. -/
theorem sInf_image_linear_convexHull_finset [Fintype ι] (c : ι → ℝ) {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) :
    sInf ((fun x ↦ ∑ i, c i * x i) '' convexHull ℝ (S : Set (ι → ℝ))) =
      S.inf' hS (fun x ↦ ∑ i, c i * x i) := by
  have hneg := sSup_image_linear_convexHull_finset (-c) hS
  have himg : ((fun x ↦ ∑ i, (-c) i * x i) '' convexHull ℝ (S : Set (ι → ℝ))) =
      -((fun x ↦ ∑ i, c i * x i) '' convexHull ℝ (S : Set (ι → ℝ))) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩
  rw [himg, Real.sSup_neg] at hneg
  have hinf : -(S.sup' hS fun x ↦ ∑ i, (-c) i * x i) = S.inf' hS fun x ↦ ∑ i, c i * x i := by
    obtain ⟨v₁, hv₁, hv₁_eq⟩ := Finset.exists_mem_eq_sup' hS (fun x ↦ ∑ i, (-c) i * x i)
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := Finset.exists_mem_eq_inf' hS (fun x ↦ ∑ i, c i * x i)
    have h1 : -(∑ i, c i * v₂ i) ≤ S.sup' hS fun x ↦ ∑ i, (-c) i * x i := by
      calc -(∑ i, c i * v₂ i) = ∑ i, (-c) i * v₂ i := by
            simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        _ ≤ S.sup' hS fun x ↦ ∑ i, (-c) i * x i :=
            Finset.le_sup' (fun x ↦ ∑ i, (-c) i * x i) hv₂
    have h2 : S.inf' hS (fun x ↦ ∑ i, c i * x i) ≤ ∑ i, c i * v₁ i :=
      Finset.inf'_le (fun x ↦ ∑ i, c i * x i) hv₁
    have hv₁_eq' : S.sup' hS (fun x ↦ ∑ i, (-c) i * x i) = -(∑ i, c i * v₁ i) := by
      calc S.sup' hS (fun x ↦ ∑ i, (-c) i * x i) = ∑ i, (-c) i * v₁ i := hv₁_eq
        _ = -(∑ i, c i * v₁ i) := by simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linarith
  linarith

/-- On a nonempty compact subset $P \subseteq \mathbb{R}^\iota$, every linear functional attains its
supremum in $P$. -/
theorem IsCompact.exists_mem_eq_sSup_linear [Fintype ι] {P : Set (ι → ℝ)} (hK : IsCompact P)
    (hP : P.Nonempty) (c : ι → ℝ) :
    ∃ x ∈ P, (∑ i, c i * x i) = sSup ((fun y ↦ ∑ i, c i * y i) '' P) := by
  have hcont : Continuous fun y : ι → ℝ ↦ ∑ i, c i * y i := by fun_prop
  obtain ⟨x, hxP, hx⟩ := hK.exists_isMaxOn hP hcont.continuousOn
  refine ⟨x, hxP, le_antisymm
    (le_csSup (isBounded_image_linear c hK.isBounded).1 ⟨x, hxP, rfl⟩)
    (csSup_le (hP.image _) fun _ ⟨y, hyP, hy⟩ ↦ hy ▸ hx hyP)⟩

/-- On a nonempty compact subset $P \subseteq \mathbb{R}^\iota$, every linear functional attains its
infimum in $P$. -/
theorem IsCompact.exists_mem_eq_sInf_linear [Fintype ι] {P : Set (ι → ℝ)} (hK : IsCompact P)
    (hP : P.Nonempty) (c : ι → ℝ) :
    ∃ x ∈ P, (∑ i, c i * x i) = sInf ((fun y ↦ ∑ i, c i * y i) '' P) := by
  obtain ⟨x, hxP, hx⟩ := IsCompact.exists_mem_eq_sSup_linear hK hP (-c)
  refine ⟨x, hxP, ?_⟩
  have himg : ((fun y : ι → ℝ ↦ ∑ i, (-c) i * y i) '' P) =
      -((fun y : ι → ℝ ↦ ∑ i, c i * y i) '' P) := by
    ext t
    simp only [Set.mem_image, Set.mem_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by linarith⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by linarith⟩⟩
  rw [himg, Real.sSup_neg] at hx
  have hx' : -(∑ i, c i * x i) = -sInf ((fun y ↦ ∑ i, c i * y i) '' P) := by
    simpa [neg_mul, Finset.sum_neg_distrib] using hx
  linarith

/-- On a nonempty lattice polytope $P \subseteq \mathbb{R}^\iota$, the supremum and infimum of
any integer linear functional $\langle h, \cdot \rangle$ are integers attained at vertices. -/
theorem IsLatticePolytope.exists_int_eq_sSup_sInf_linear [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) (hne : P.Nonempty) (h : ι → ℤ) :
    ∃ a b : ℤ,
      sSup ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) = (a : ℝ) ∧
        sInf ((fun x ↦ ∑ i, (h i : ℝ) * x i) '' P) = (b : ℝ) := by
  classical
  rcases hP with ⟨S, rfl⟩
  have hS : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hne
    simp at hne
  have hSimg : (S.image intCast).Nonempty := hS.image intCast
  have hconv : convexHull ℝ (intCast '' (S : Set (ι → ℤ))) =
      convexHull ℝ ((S.image intCast : Finset (ι → ℝ)) : Set (ι → ℝ)) := by
    rw [Finset.coe_image]
  rw [hconv, sSup_image_linear_convexHull_finset _ hSimg,
    sInf_image_linear_convexHull_finset _ hSimg]
  obtain ⟨_, h1, he1⟩ := Finset.exists_mem_eq_sup' hSimg fun x ↦ ∑ i, (h i : ℝ) * x i
  obtain ⟨_, h2, he2⟩ := Finset.exists_mem_eq_inf' hSimg fun x ↦ ∑ i, (h i : ℝ) * x i
  rcases Finset.mem_image.mp h1 with ⟨z₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨z₂, _, rfl⟩
  refine ⟨∑ i, h i * z₁ i, ∑ i, h i * z₂ i, ?_, ?_⟩
  · push_cast [intCast_apply]; exact he1
  · push_cast [intCast_apply]; exact he2

/-- Two distinct lattice points $u, v \in \mathbb{Z}^\iota$ span a primitive lattice segment if the
only lattice points on $[u, v]$ are its endpoints. -/
@[expose] def IsPrimitiveSegment (u v : ι → ℤ) : Prop :=
  u ≠ v ∧ ∀ z : ι → ℤ, intCast z ∈ segment ℝ (intCast u) (intCast v) → z = u ∨ z = v

/-- Definitional characterization of `LatticePolytope.IsPrimitiveSegment`. -/
theorem isPrimitiveSegment_def (u v : ι → ℤ) :
    IsPrimitiveSegment u v =
      (u ≠ v ∧ ∀ z : ι → ℤ, intCast z ∈ segment ℝ (intCast u) (intCast v) → z = u ∨ z = v) := rfl

@[simp, grind =] theorem isPrimitiveSegment_iff {u v : ι → ℤ} :
    IsPrimitiveSegment u v ↔
      u ≠ v ∧ ∀ z : ι → ℤ, intCast z ∈ segment ℝ (intCast u) (intCast v) → z = u ∨ z = v :=
  Iff.rfl

/-- The lattice length of $[u, v]$ ($u, v \in \mathbb{Z}^\iota$), defined as one less than the
number of lattice points it contains. -/
@[expose] noncomputable def latticeSegmentLength (u v : ι → ℤ) : ℕ :=
  Set.ncard {z : ι → ℤ | intCast z ∈ segment ℝ (intCast u) (intCast v)} - 1

/-- Definitional characterization of `LatticePolytope.latticeSegmentLength`. -/
theorem latticeSegmentLength_def (u v : ι → ℤ) :
    latticeSegmentLength u v =
      Set.ncard {z : ι → ℤ | intCast z ∈ segment ℝ (intCast u) (intCast v)} - 1 := rfl

/-- The set of integer lattice points on a closed lattice segment $[u, v]$ is finite. -/
theorem finite_latticePoints_segment [Finite ι] (u v : ι → ℤ) :
    {z : ι → ℤ | intCast z ∈ segment ℝ (intCast u) (intCast v)}.Finite := by
  let _ := Fintype.ofFinite ι
  have hcomp : IsCompact (segment ℝ (intCast u) (intCast v)) := by
    simpa [convexHull_pair] using
      (({intCast u, intCast v} : Set (ι → ℝ)).toFinite).isCompact_convexHull ℝ
  have hsub : {z : ι → ℤ | intCast z ∈ segment ℝ (intCast u) (intCast v)} ⊆
      latticeSet (segment ℝ (intCast u) (intCast v)) 1 := fun z hz ↦ by
    simpa [mem_latticeSet, intCast_def] using hz
  exact (finite_latticeSet_of_isBounded hcomp.isBounded 1).subset hsub

/-- Number of integer lattice points on the closed segment $[u, v]$ is $\gcd_i |v_i - u_i| + 1$. -/
theorem ncard_latticePoints_segment [Fintype ι] (u v : ι → ℤ) :
    Set.ncard {z : ι → ℤ | intCast z ∈ segment ℝ (intCast u) (intCast v)} =
      Finset.univ.gcd (fun i ↦ (v i - u i).natAbs) + 1 := by
  classical
  by_cases huv : u = v
  · subst huv
    have hset : {z : ι → ℤ | intCast z ∈ segment ℝ (intCast u) (intCast u)} = {u} := by
      ext z
      simp only [Set.mem_ofPred_eq, segment_same, Set.mem_singleton_iff]
      exact ⟨fun h ↦ intCast_injective h, fun h ↦ h ▸ rfl⟩
    have hgcd0 : Finset.univ.gcd (fun i : ι ↦ (u i - u i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ ↦ by simp
    rw [hset, Set.ncard_singleton, hgcd0]
  · have hdiff : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    rcases exists_primitiveVec_direction hdiff with ⟨g, w, hg_pos, hw_prim, hvu, hprim⟩
    have hgcd : Finset.univ.gcd (fun i ↦ (v i - u i).natAbs) = g := by
      have heq : (fun i ↦ (v i - u i).natAbs) = fun i ↦ g * (w i).natAbs := funext fun i ↦ by
        have hi : v i - u i = (g : ℤ) * w i := by simpa using congrFun hvu i
        rw [hi, Int.natAbs_mul, Int.natAbs_natCast]
      rw [heq, Finset.gcd_mul_left, hw_prim]
      simp
    have hmem : ∀ z : ι → ℤ, intCast z ∈ segment ℝ (intCast u) (intCast v) ↔
        ∃ k : ℕ, k ≤ g ∧ z = u + (k : ℤ) • w := fun z ↦ by
      rw [segment_eq_image']
      have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
      constructor
      · rintro ⟨t, ht, htz⟩
        dsimp only at htz
        have hdiff_cast : intCast (z - u) = (t * (g : ℝ)) • intCast w := by
          rw [intCast_sub, ← htz, add_sub_cancel_left, ← intCast_sub, hvu, intCast_zsmul,
            Int.cast_natCast, smul_smul]
        rcases hprim _ _ hdiff_cast with ⟨k, hk, hzk⟩
        have hk0 : 0 ≤ k := by exact_mod_cast (hk ▸ mul_nonneg ht.1 hg_posR.le)
        have hkg : k ≤ (g : ℤ) := by exact_mod_cast (hk ▸ mul_le_of_le_one_left hg_posR.le ht.2)
        refine ⟨k.toNat, by omega, ?_⟩
        rw [Int.toNat_of_nonneg hk0, ← hzk, add_sub_cancel]
      · rintro ⟨k, hkg, rfl⟩
        refine ⟨(k : ℝ) / g, ⟨by positivity, (div_le_one hg_posR).mpr (by exact_mod_cast hkg)⟩,
          ?_⟩
        dsimp only
        rw [intCast_add, intCast_zsmul, Int.cast_natCast, ← intCast_sub, hvu, intCast_zsmul,
          Int.cast_natCast, smul_smul, div_mul_cancel₀ _ hg_posR.ne']
    have hset : {z : ι → ℤ | intCast z ∈ segment ℝ (intCast u) (intCast v)} =
        ((fun k : ℕ ↦ u + (k : ℤ) • w) '' {k : ℕ | k ≤ g}) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_image, hmem z]
      exact ⟨fun ⟨k, hk, hz⟩ ↦ ⟨k, hk, hz.symm⟩, fun ⟨k, hk, hz⟩ ↦ ⟨k, hk, hz.symm⟩⟩
    have hinj : Function.Injective (fun k : ℕ ↦ u + (k : ℤ) • w) := fun k₁ k₂ h ↦ by
      have hsub : ((k₁ : ℤ) - k₂) • w = 0 := by
        simpa [sub_smul] using sub_eq_zero.mpr (add_left_cancel h)
      rcases smul_eq_zero.mp hsub with hk | hw0
      · exact Nat.cast_injective (sub_eq_zero.mp hk)
      · exact False.elim (hw_prim.ne_zero hw0)
    rw [hset, Set.ncard_image_of_injective _ hinj, hgcd]
    have hfin : {k : ℕ | k ≤ g} = ((Finset.range (g + 1) : Finset ℕ) : Set ℕ) := by
      ext k; simp
    rw [hfin, Set.ncard_coe_finset, Finset.card_range]

/-- The lattice length of $[u, v]$ ($u, v \in \mathbb{Z}^\iota$) equals $\gcd_i |v_i - u_i|$. -/
theorem latticeSegmentLength_eq_gcd [Fintype ι] (u v : ι → ℤ) :
    latticeSegmentLength u v = Finset.univ.gcd (fun i ↦ (v i - u i).natAbs) := by
  rw [latticeSegmentLength_def, ncard_latticePoints_segment, Nat.add_sub_cancel]

/-- A lattice segment is primitive if and only if its lattice length is $1$. -/
theorem isPrimitiveSegment_iff_latticeSegmentLength_eq_one [Finite ι] {u v : ι → ℤ} :
    IsPrimitiveSegment u v ↔ latticeSegmentLength u v = 1 := by
  let _ := Fintype.ofFinite ι
  rw [latticeSegmentLength_eq_gcd]
  constructor
  · rintro ⟨huv, hseg⟩
    have hdiff : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    rcases exists_primitiveVec_direction hdiff with ⟨g, w, hg_pos, hw_prim, hvu, _⟩
    have hgcd : Finset.univ.gcd (fun i ↦ (v i - u i).natAbs) = g := by
      have heq : (fun i ↦ (v i - u i).natAbs) = fun i ↦ g * (w i).natAbs := funext fun i ↦ by
        have hi : v i - u i = (g : ℤ) * w i := by simpa using congrFun hvu i
        rw [hi, Int.natAbs_mul, Int.natAbs_natCast]
      rw [heq, Finset.gcd_mul_left, hw_prim]
      simp
    rw [hgcd]
    by_contra hg1
    have hg2 : 2 ≤ g := by omega
    have hmem1 : intCast (u + w) ∈ segment ℝ (intCast u) (intCast v) := by
      rw [segment_eq_image']
      have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
      refine ⟨1 / (g : ℝ), ⟨by positivity, (div_le_one hg_posR).mpr (by exact_mod_cast hg_pos)⟩,
        ?_⟩
      dsimp only
      rw [intCast_add, ← intCast_sub, hvu, intCast_zsmul, Int.cast_natCast, smul_smul,
        div_mul_cancel₀ _ hg_posR.ne', one_smul]
    rcases hseg (u + w) hmem1 with hzu | hzv
    · exact hw_prim.ne_zero (add_left_cancel (hzu.trans (add_zero u).symm))
    · have h1 : w = v - u := by
        have h2 : u + w = u + (v - u) := by rw [hzv, add_sub_cancel]
        exact add_left_cancel h2
      have hmul : ((1 : ℤ) - g) • w = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact hvu ▸ h1
      rcases smul_eq_zero.mp hmul with _ | hw0
      · omega
      · exact hw_prim.ne_zero hw0
  · intro hgcd
    have hne : u ≠ v := fun h ↦ by
      subst h
      have h0 : Finset.univ.gcd (fun i : ι ↦ (u i - u i).natAbs) = 0 :=
        Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ by simp
      rw [h0] at hgcd
      exact one_ne_zero hgcd.symm
    refine ⟨hne, fun z hz ↦ ?_⟩
    have hset_sub : {u, v} ⊆ {w : ι → ℤ | intCast w ∈ segment ℝ (intCast u) (intCast v)} := by
      rintro w (rfl | rfl)
      · exact left_mem_segment _ _ _
      · exact right_mem_segment _ _ _
    have hncard : {w : ι → ℤ | intCast w ∈ segment ℝ (intCast u) (intCast v)}.ncard = 2 := by
      rw [ncard_latticePoints_segment, hgcd]
    have heq := Set.eq_of_subset_of_ncard_le hset_sub ((Set.ncard_pair hne).symm ▸ hncard.le)
      (finite_latticePoints_segment u v)
    have hz' : z ∈ ({u, v} : Set (ι → ℤ)) := by rw [heq]; exact hz
    exact hz'

/-- A lattice segment $[u, v]$ is primitive if and only if $v - u$ is a primitive vector. -/
theorem isPrimitiveSegment_iff_isPrimitiveVec_sub [Fintype ι] {u v : ι → ℤ} :
    IsPrimitiveSegment u v ↔ IsPrimitiveVec (v - u) := by
  rw [isPrimitiveSegment_iff_latticeSegmentLength_eq_one, latticeSegmentLength_eq_gcd,
    isPrimitiveVec_iff]
  simp only [Pi.sub_apply]

/-- A lattice polytope $P \subseteq \mathbb{R}^\iota$ is empty if its only integer lattice points
are its extreme points (vertices). -/
@[expose] def IsEmptyLatticePolytope (P : Set (ι → ℝ)) : Prop :=
  IsLatticePolytope P ∧ ∀ z : ι → ℤ, intCast z ∈ P → intCast z ∈ P.extremePoints ℝ

/-- Definitional characterization of `LatticePolytope.IsEmptyLatticePolytope`. -/
theorem isEmptyLatticePolytope_def (P : Set (ι → ℝ)) :
    IsEmptyLatticePolytope P =
      (IsLatticePolytope P ∧ ∀ z : ι → ℤ, intCast z ∈ P → intCast z ∈ P.extremePoints ℝ) := rfl

@[simp, grind =] theorem isEmptyLatticePolytope_iff {P : Set (ι → ℝ)} :
    IsEmptyLatticePolytope P ↔
      IsLatticePolytope P ∧ ∀ z : ι → ℤ, intCast z ∈ P → intCast z ∈ P.extremePoints ℝ := Iff.rfl

/-- Unimodular affine equivalences preserve `LatticePolytope.IsEmptyLatticePolytope`. -/
theorem IsEmptyLatticePolytope.image_affineEquiv {κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : IsEmptyLatticePolytope P) :
    IsEmptyLatticePolytope (f '' P) := by
  have hf_map := hf
  rw [isUnimodularAffineEquiv_iff] at hf
  refine ⟨hP.1.image_affineEquiv hf_map, fun w hw ↦ ?_⟩
  rcases hf.2 w with ⟨z, hz⟩
  rcases hw with ⟨x, hxP, hfx⟩
  have hx_eq : x = intCast z := f.injective (by rw [hfx, ← hz, AffineEquiv.apply_symm_apply])
  rw [← affineEquiv_image_extremePoints]
  exact ⟨intCast z, hP.2 z (hx_eq ▸ hxP), by rw [← hz, AffineEquiv.apply_symm_apply]⟩

end LatticePolytopes

/-! ### Matrix presentations of unimodular affine equivalences -/

section MatrixAffineEquiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The affine unimodular map $x \mapsto A x + v$ associated to
$A \in \mathrm{GL}(\iota, \mathbb{Z})$ and $v \in \mathbb{Z}^\iota$. -/
@[expose] noncomputable def matrixAffineEquiv (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ) :
    (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) :=
  ((Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) A)).toLinearEquiv).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ (intCast v))

/-- Definitional characterization of `LatticePolytope.matrixAffineEquiv`. -/
theorem matrixAffineEquiv_def (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ) :
    matrixAffineEquiv A v =
      ((Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) A)).toLinearEquiv).toAffineEquiv.trans
        (AffineEquiv.vaddConst ℝ (intCast v)) := rfl

@[simp, grind =] theorem matrixAffineEquiv_apply (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ)
    (x : ι → ℝ) :
    matrixAffineEquiv A v x =
      ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ x + intCast v := by
  simp only [matrixAffineEquiv, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Matrix.GeneralLinearGroup.toLin_apply,
    AffineEquiv.vaddConst_apply, vadd_eq_add]
  ext i
  simp [Matrix.mulVec, dotProduct, add_comm]

@[simp] theorem matrixAffineEquiv_symm_apply (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ)
    (y : ι → ℝ) :
    (matrixAffineEquiv A v).symm y =
      (((A⁻¹ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
        (y - intCast v) := by
  have hmul : ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) *
      (((A⁻¹ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
    simpa [Units.mul_inv] using
      (Matrix.map_mul (L := (A : Matrix ι ι ℤ))
        (M := ((A⁻¹ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ))
        (f := Int.castRingHom ℝ)).symm
  rw [AffineEquiv.symm_apply_eq, matrixAffineEquiv_apply, Matrix.mulVec_mulVec, hmul,
    Matrix.one_mulVec, sub_add_cancel]

/-- Evaluating `LatticePolytope.matrixAffineEquiv` on an integer vector. -/
theorem matrixAffineEquiv_intCast (A : Matrix.GeneralLinearGroup ι ℤ) (v z : ι → ℤ) :
    matrixAffineEquiv A v (intCast z) = intCast ((A : Matrix ι ι ℤ) *ᵥ z + v) := by
  rw [matrixAffineEquiv_apply, intCast_add, intCast_mulVec]

/-- Every `LatticePolytope.matrixAffineEquiv` is a unimodular affine equivalence. -/
theorem isUnimodularAffineEquiv_matrixAffineEquiv (A : Matrix.GeneralLinearGroup ι ℤ)
    (v : ι → ℤ) : IsUnimodularAffineEquiv (matrixAffineEquiv A v) := by
  rw [isUnimodularAffineEquiv_iff]
  refine ⟨fun z ↦ ⟨(A : Matrix ι ι ℤ) *ᵥ z + v, matrixAffineEquiv_intCast A v z⟩,
    fun w ↦ ⟨((A⁻¹ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) *ᵥ (w - v), ?_⟩⟩
  rw [matrixAffineEquiv_symm_apply, intCast_mulVec, intCast_sub]

/-- Every unimodular affine equivalence on $\mathbb{R}^\iota$ is of the form $x \mapsto A x + v$
for some $A \in \mathrm{GL}(\iota, \mathbb{Z})$ and $v \in \mathbb{Z}^\iota$. -/
theorem isUnimodularAffineEquiv_iff_exists_gl (f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)) :
    IsUnimodularAffineEquiv f ↔
      ∃ (A : Matrix.GeneralLinearGroup ι ℤ) (v : ι → ℤ), f = matrixAffineEquiv A v := by
  refine ⟨fun hf ↦ ?_, fun ⟨A, v, hfv⟩ ↦ hfv ▸ isUnimodularAffineEquiv_matrixAffineEquiv A v⟩
  classical
  rw [isUnimodularAffineEquiv_iff] at hf
  obtain ⟨v, hv⟩ := hf.1 0
  obtain ⟨v', hv'⟩ := hf.2 0
  have hf0 : f 0 = intCast v := by simpa only [intCast_zero] using hv
  have hfsymm0 : f.symm 0 = intCast v' := by simpa only [intCast_zero] using hv'
  let colF : ι → (ι → ℤ) := fun j ↦ (hf.1 (Pi.single j 1)).choose - v
  let colG : ι → (ι → ℤ) := fun j ↦ (hf.2 (Pi.single j 1)).choose - v'
  have hlin_zero : ∀ (g : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)) (x : ι → ℝ), g x = g.linear x + g 0 :=
    fun g x ↦ by simpa only [vadd_eq_add, add_zero] using g.map_vadd 0 x
  have hcolF : ∀ j, intCast (colF j) = f.linear (intCast (Pi.single j (1 : ℤ))) := fun j ↦ by
    have h1 := (hf.1 (Pi.single j 1)).choose_spec
    rw [intCast_sub, ← h1, ← hf0, hlin_zero f, add_sub_cancel_right]
  have hcolG : ∀ j, intCast (colG j) = f.symm.linear (intCast (Pi.single j (1 : ℤ))) := fun j ↦ by
    have h1 := (hf.2 (Pi.single j 1)).choose_spec
    rw [intCast_sub, ← h1, ← hfsymm0, hlin_zero f.symm, add_sub_cancel_right]
  let M : Matrix ι ι ℤ := Matrix.of fun i j ↦ colF j i
  let N : Matrix ι ι ℤ := Matrix.of fun i j ↦ colG j i
  have hM_single : ∀ j, (M.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.single j (1 : ℝ) =
      f.linear (Pi.single j (1 : ℝ)) := fun j ↦ by
    have hpi : intCast (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) := by
      funext k; simp [Pi.single_apply, intCast_apply]
    rw [← hpi, ← hcolF j]
    funext i; simp [Matrix.mulVec, dotProduct, M, Pi.single_apply, intCast_apply]
  have hN_single : ∀ j, (N.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.single j (1 : ℝ) =
      f.symm.linear (Pi.single j (1 : ℝ)) := fun j ↦ by
    have hpi : intCast (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) := by
      funext k; simp [Pi.single_apply, intCast_apply]
    rw [← hpi, ← hcolG j]
    funext i; simp [Matrix.mulVec, dotProduct, N, Pi.single_apply, intCast_apply]
  have hM_lin : ∀ x : ι → ℝ, f.linear x = (M.map (Int.cast : ℤ → ℝ)) *ᵥ x := fun x ↦ by
    have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by funext i; simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    conv_rhs => rw [hx, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Matrix.mulVec_smul, hM_single j]
  have hN_lin : ∀ y : ι → ℝ, f.symm.linear y = (N.map (Int.cast : ℤ → ℝ)) *ᵥ y := fun y ↦ by
    have hy : y = ∑ j : ι, y j • Pi.single j (1 : ℝ) := by funext i; simp [Pi.single_apply]
    conv_lhs => rw [hy, map_sum]
    conv_rhs => rw [hy, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Matrix.mulVec_smul, hN_single j]
  have hMN : M * N = 1 := by
    have hmap : (M.map (Int.cast : ℤ → ℝ)) * (N.map (Int.cast : ℤ → ℝ)) =
        (M * N).map Int.cast := by
      simpa using (Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom ℝ)).symm
    ext i j
    refine Int.cast_injective (α := ℝ) ?_
    have h1 := congrFun (hM_lin (f.symm.linear (Pi.single j 1))) i
    have h2 : f.linear (f.symm.linear (Pi.single j (1 : ℝ))) = Pi.single j 1 := by simp
    rw [h2, hN_lin, Matrix.mulVec_mulVec, hmap] at h1
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h1.symm
  have hNM : N * M = 1 := by
    have hmap : (N.map (Int.cast : ℤ → ℝ)) * (M.map (Int.cast : ℤ → ℝ)) =
        (N * M).map Int.cast := by
      simpa using (Matrix.map_mul (L := N) (M := M) (f := Int.castRingHom ℝ)).symm
    ext i j
    refine Int.cast_injective (α := ℝ) ?_
    have h1 := congrFun (hN_lin (f.linear (Pi.single j 1))) i
    have h2 : f.symm.linear (f.linear (Pi.single j (1 : ℝ))) = Pi.single j 1 := by simp
    rw [h2, hM_lin, Matrix.mulVec_mulVec, hmap] at h1
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h1.symm
  refine ⟨⟨M, N, hMN, hNM⟩, v, ?_⟩
  ext x i
  rw [hlin_zero f x, hf0, hM_lin x]
  simp [matrixAffineEquiv_apply]

/-- An integer matrix with determinant $\pm 1$ represents an element of
$\mathrm{GL}(\iota, \mathbb{Z})$. -/
theorem exists_gl_of_abs_det_eq_one {M : Matrix ι ι ℤ} (hM : M.det = 1 ∨ M.det = -1) :
    ∃ A : Matrix.GeneralLinearGroup ι ℤ, (A : Matrix ι ι ℤ) = M :=
  ⟨Matrix.GeneralLinearGroup.mk'' M (Int.isUnit_iff.mpr hM), rfl⟩

/-- Permutation matrix as an element of $\mathrm{GL}(\iota, \mathbb{Z})$. -/
@[expose] def permMatrixGL (σ : Equiv.Perm ι) : Matrix.GeneralLinearGroup ι ℤ where
  val := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ⁻¹ i = j then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp only [Matrix.of_apply]
      by_cases h : σ i = k
      · exact False.elim (hk h.symm)
      · simp only [h, ↓reduceIte, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp only [Matrix.of_apply]
      by_cases h : σ⁻¹ i = k
      · exact False.elim (hk h.symm)
      · simp only [h, ↓reduceIte, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

@[simp] theorem permMatrixGL_mul_apply (σ : Equiv.Perm ι) (A : Matrix.GeneralLinearGroup ι ℤ)
    (i j : ι) :
    ((permMatrixGL σ * A : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) i j =
      (A : Matrix ι ι ℤ) (σ i) j := by
  simp [Matrix.mul_apply, permMatrixGL]

/-- Unimodular matrix negating row `i₀` and leaving all other rows unchanged. -/
@[expose] def negRowGL (i₀ : ι) : Matrix.GeneralLinearGroup ι ℤ where
  val := Matrix.of fun i j ↦ if i = j then (if i = i₀ then -1 else 1) else 0
  inv := Matrix.of fun i j ↦ if i = j then (if i = i₀ then -1 else 1) else 0
  val_inv := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.mul_apply, Matrix.one_apply, hij]
    by_cases hi : j = i₀ <;> simp [hi]
  inv_val := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.mul_apply, Matrix.one_apply, hij]
    by_cases hi : j = i₀ <;> simp [hi]

@[simp] theorem negRowGL_mul_apply_self (i₀ : ι) (A : Matrix.GeneralLinearGroup ι ℤ) (j : ι) :
    ((negRowGL i₀ * A : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) i₀ j =
      - (A : Matrix ι ι ℤ) i₀ j := by
  simp [Matrix.mul_apply, negRowGL]

@[simp] theorem negRowGL_mul_apply_of_ne {i₀ i : ι} (hi : i ≠ i₀)
    (A : Matrix.GeneralLinearGroup ι ℤ) (j : ι) :
    ((negRowGL i₀ * A : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) i j =
      (A : Matrix ι ι ℤ) i j := by
  simp [Matrix.mul_apply, negRowGL, hi]

/-- Unimodular matrix obtained from $A \in \mathrm{GL}(\iota, \mathbb{Z})$ by replacing row `i₀`
with the negated sum of all rows of $A$. -/
@[expose] def rowReplaceNegSum (A : Matrix.GeneralLinearGroup ι ℤ) (i₀ : ι) :
    Matrix.GeneralLinearGroup ι ℤ :=
  let E : Matrix ι ι ℤ := Matrix.of fun i j ↦ if i = i₀ then -1 else if i = j then 1 else 0
  have hsq : E * E = 1 := by
    ext i k
    by_cases hi : i = i₀
    · simp only [Matrix.mul_apply, E, Matrix.of_apply, hi, ↓reduceIte, neg_mul, one_mul]
      rw [Finset.sum_neg_distrib]
      by_cases hk : k = i₀
      · rw [hk, Finset.sum_eq_single i₀]
        · simp [Matrix.one_apply, hi]
        · intro j _ hji
          simp [hji]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · have hterm : ∀ j : ι,
            (if j = i₀ then (-1 : ℤ) else if j = k then 1 else 0) =
              (if j = k then (1 : ℤ) else 0) - (if j = i₀ then 1 else 0) := fun j ↦ by
          by_cases hji : j = i₀
          · simp [hji, Ne.symm hk]
          · by_cases hjk : j = k
            · simp [hjk, hk]
            · simp [hji, hjk]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib]
        simp [show i ≠ k from fun h ↦ hk (h.symm.trans hi)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [E, Matrix.of_apply, hi, ↓reduceIte, one_mul]
        by_cases hik : i = k <;> simp [hik, Matrix.one_apply]
      · intro j _ hji
        simp [E, hi, Ne.symm hji]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
  ⟨E, E, hsq, hsq⟩ * A

@[simp] theorem rowReplaceNegSum_apply_self (A : Matrix.GeneralLinearGroup ι ℤ) (i₀ j : ι) :
    ((rowReplaceNegSum A i₀ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) i₀ j =
      -∑ r : ι, (A : Matrix ι ι ℤ) r j := by
  simp [rowReplaceNegSum, Matrix.mul_apply, Finset.sum_neg_distrib]

@[simp] theorem rowReplaceNegSum_apply_of_ne (A : Matrix.GeneralLinearGroup ι ℤ) {i₀ i : ι}
    (hi : i ≠ i₀) (j : ι) :
    ((rowReplaceNegSum A i₀ : Matrix.GeneralLinearGroup ι ℤ) : Matrix ι ι ℤ) i j =
      (A : Matrix ι ι ℤ) i j := by
  simp [rowReplaceNegSum, Matrix.mul_apply, hi]

end MatrixAffineEquiv

end LatticePolytope
