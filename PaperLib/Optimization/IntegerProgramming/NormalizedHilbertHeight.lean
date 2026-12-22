module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularLattice
public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor

import PaperLib.Algebra.AffineMonoid.Gordan
import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Normalized Extreme-Ray Generators, Hilbert Basis Height, and Strong Hilbert Basis Conjecture

This module develops normalized extreme-ray generators and Hilbert basis height for rational
polyhedral cones defined by full-column-rank integer matrices, together with canonical formal
statements of the Strong, Full-Dimensional Strong, and Weak Hilbert Basis Conjectures under
standard Lean axioms.

## Source correspondence

References: A. Schrijver (1986), *Theory of Linear and Integer Programming*, Wiley;
B. Sturmfels (1996), *Gröbner Bases and Convex Polytopes*, AMS; M. Henk, S. Kuhlmann, and
R. Weismantel (2022), "On lattice width of lattice-free polyhedra and height of Hilbert bases",
*SIAM Journal on Discrete Mathematics* 36(3), 1895–1911.
-/

public section
namespace Matrix
variable {m n : Type*}

/-- The pointed cone `{x : n → ℝ | 0 ≤ A *ᵥ x}` associated to a real matrix `A`. -/
def nonnegPointedCone [Fintype n] (A : Matrix m n ℝ) : PointedCone ℝ (n → ℝ) :=
  (PointedCone.positive ℝ (m → ℝ)).comap A.mulVecLin

lemma nonnegPointedCone_def [Fintype n] (A : Matrix m n ℝ) :
    (A.nonnegPointedCone : Set (n → ℝ)) = {x : n → ℝ | 0 ≤ A *ᵥ x} := by rfl

@[simp, grind =] lemma mem_nonnegPointedCone_iff [Fintype n] {A : Matrix m n ℝ} {x : n → ℝ} :
    x ∈ A.nonnegPointedCone ↔ 0 ≤ A *ᵥ x := by rfl

/-- The set-valued nonnegative cone `{x : n → ℝ | 0 ≤ A *ᵥ x}`. -/
def nonnegCone [Fintype n] (A : Matrix m n ℝ) : Set (n → ℝ) := A.nonnegPointedCone

lemma nonnegCone_def [Fintype n] (A : Matrix m n ℝ) :
    A.nonnegCone = (A.nonnegPointedCone : Set (n → ℝ)) := by rfl

@[simp, grind =] lemma mem_nonnegCone_iff [Fintype n] {A : Matrix m n ℝ} {x : n → ℝ} :
    x ∈ A.nonnegCone ↔ 0 ≤ A *ᵥ x := by rfl

theorem nonnegCone_eq_halfspacePolyhedron_neg [Fintype n] (A : Matrix m n ℝ) :
    A.nonnegCone = (-A).halfspacePolyhedron 0 := by ext x; simp [neg_mulVec]

theorem convex_nonnegCone [Fintype n] (A : Matrix m n ℝ) : Convex ℝ A.nonnegCone :=
  A.nonnegCone_eq_halfspacePolyhedron_neg ▸ (-A).convex_halfspacePolyhedron 0

theorem isClosed_nonnegCone [Fintype n] (A : Matrix m n ℝ) : IsClosed A.nonnegCone :=
  A.nonnegCone_eq_halfspacePolyhedron_neg ▸ (-A).isClosed_halfspacePolyhedron 0

private lemma exists_finset_int_hull_nonnegPointedCone [Finite m] [Fintype n] (A : Matrix m n ℤ) :
    ∃ G : Finset (n → ℤ), ((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone : Set (n → ℝ)) =
      (PointedCone.hull ℝ ((fun g : n → ℤ ↦ fun j ↦ (g j : ℝ)) '' (G : Set (n → ℤ))) :
        Set (n → ℝ)) := by
  classical obtain ⟨G, -, hR⟩ := exists_finset_int_pointedCone_hull_eq (-A.map (Int.cast : ℤ → ℚ))
  refine ⟨G, ?_⟩; rw [← hR, nonnegPointedCone_def]; ext x
  simp [show (-A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
    -A.map (Int.cast : ℤ → ℝ) by ext; simp, neg_mulVec]

/-- The nonnegative pointed cone of a finite integer matrix is finitely generated. -/
theorem fg_nonnegPointedCone_intCast [Finite m] [Fintype n] (A : Matrix m n ℤ) :
    ((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone).FG := by
  classical obtain ⟨G, hG⟩ := exists_finset_int_hull_nonnegPointedCone A
  exact ⟨G.image (fun g : n → ℤ ↦ fun j ↦ (g j : ℝ)), SetLike.ext' (by rw [Finset.coe_image, hG])⟩

/-- If `A.mulVecLin` is injective, then `A.nonnegPointedCone` is salient. -/
theorem salient_nonnegPointedCone_of_injective [Fintype n] {A : Matrix m n ℝ}
    (hinj : Function.Injective A.mulVecLin) :
    (A.nonnegPointedCone : ConvexCone ℝ (n → ℝ)).Salient := fun x hx hx0 hnegx ↦ by
  have hx2 : A *ᵥ x ≤ 0 := by
    have hneg : 0 ≤ A *ᵥ (-x) := hnegx; rwa [mulVec_neg, Left.nonneg_neg_iff] at hneg
  exact hx0 (hinj (by simpa using le_antisymm hx2 hx))

/-- Interior characterization of `A.nonnegCone` handling zero rows cleanly. -/
theorem mem_interior_nonnegCone_iff [Finite m] [Fintype n] {A : Matrix m n ℝ} {x : n → ℝ} :
    x ∈ interior A.nonnegCone ↔ ∀ i : m, A i ≠ 0 → 0 < (A *ᵥ x) i := by
  let _ := Fintype.ofFinite m; classical
  rw [show A.nonnegCone = ⋂ i : m, {y : n → ℝ | 0 ≤ (A *ᵥ y) i} by ext y; simp [Pi.le_def],
    interior_iInter_of_finite, Set.mem_iInter]
  refine ⟨fun hx i hAi ↦ ?_, fun hx i ↦ ?_⟩
  · by_contra hle; push Not at hle; obtain ⟨j, hAij⟩ := Function.ne_iff.mp hAi
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hx i))
    have hδ := half_pos hε; let s : ℝ := if 0 < A i j then -(ε / 2) else ε / 2
    have hnorm : ‖(x + s • Pi.single j 1) - x‖ < ε := ((pi_norm_le_iff_of_nonneg (abs_nonneg s)).mpr
      fun k ↦ by by_cases hkj : k = j <;> simp [hkj]).trans_lt
      ((by dsimp [s]; split_ifs <;> simp [abs_of_pos hδ] : |s| = ε / 2) ▸ half_lt_self hε)
    have hy_nn := hball (Metric.mem_ball.mpr ((dist_eq_norm _ x).trans_lt hnorm))
    have hneg : A i j * s < 0 := by
      dsimp [s]; split_ifs with hp
      · exact mul_neg_of_pos_of_neg hp (neg_lt_zero.mpr hδ)
      · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hp) hAij) hδ
    have hsingle : (A *ᵥ Pi.single j (1 : ℝ)) i = A i j := by
      rw [mulVec, dotProduct, Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp
    simp only [Set.mem_ofPred_eq, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hsingle] at hy_nn
    rw [mul_comm s (A i j)] at hy_nn; linarith
  · by_cases hAi : A i = 0
    · simp [show {y : n → ℝ | 0 ≤ (A *ᵥ y) i} = Set.univ by ext y; simp [mulVec, dotProduct, hAi]]
    · let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • ContinuousLinearMap.proj j
      have hsub : {y : n → ℝ | 0 < (A *ᵥ y) i} ⊆ {y : n → ℝ | 0 ≤ (A *ᵥ y) i} :=
        fun _ (hy : 0 < _) ↦ hy.le
      exact interior_maximal hsub ((show {y : n → ℝ | 0 < (A *ᵥ y) i} = ℓ ⁻¹' Set.Ioi 0 by
        ext y; simp [ℓ, mulVec, dotProduct]) ▸ isOpen_Ioi.preimage ℓ.continuous) (hx i hAi)

section ColMinors
variable [Fintype m] [Fintype n]

theorem minorGcd_transpose_dvd_det_submatrix [DecidableEq n] (A : Matrix m n ℤ) (e : n ↪ m) :
    Aᵀ.minorGcd ∣ (A.submatrix e id).det := by
  have hdvd := minorGcd_dvd Aᵀ e
  rwa [← det_transpose, show (Aᵀ.submatrix id e)ᵀ = A.submatrix e id from rfl] at hdvd

private lemma exists_col_submatrix_det_ne_zero_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    ∃ e : Fin n ↪ Fin m, (A.submatrix e id).det ≠ 0 := by
  obtain ⟨r, c, hdet⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp hr.symm.le
  let ec := Equiv.ofBijective c ⟨c.injective, Finite.surjective_of_injective c.injective⟩
  refine ⟨r, fun h0 ↦ hdet ?_⟩; let B := (Int.castRingHom ℝ).mapMatrix (A.submatrix r id)
  rw [show (A.map (Int.cast : ℤ → ℝ)).submatrix r c = B.submatrix id ec by ext; simp [B, ec]; rfl,
    ← det_transpose, show (B.submatrix id ec)ᵀ = Bᵀ.submatrix ec id from rfl, det_permute ec,
    det_transpose, ← RingHom.map_det, h0, map_zero, mul_zero]

/-- If `A` has full column rank `n`, then `0 < Aᵀ.minorGcd`. -/
theorem minorGcd_transpose_pos_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) : 0 < Aᵀ.minorGcd := by
  obtain ⟨e, he⟩ := exists_col_submatrix_det_ne_zero_of_rank_eq hr
  have hdet : ((Aᵀ.map (Int.cast : ℤ → ℚ)).submatrix id e).det ≠ 0 := by
    rw [show (Aᵀ.map (Int.cast : ℤ → ℚ)).submatrix id e =
      ((Int.castRingHom ℚ).mapMatrix (A.submatrix e id))ᵀ by ext; simp,
      det_transpose, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr he
  have := one_le_minorGcd (linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨e, hdet⟩)
  omega

/-- The maximum absolute value of an `n × n` column minor `det (A.submatrix e id)`. -/
noncomputable def maxFullColMinor [DecidableEq n] {R : Type*} [CommRing R] [LinearOrder R]
    (A : Matrix m n R) : R :=
  by classical exact Finset.univ.fold max 0 fun e : n ↪ m ↦ |(A.submatrix e id).det|

lemma maxFullColMinor_def [DecidableEq n] {R : Type*} [CommRing R] [LinearOrder R]
    (A : Matrix m n R) : A.maxFullColMinor = by
      classical exact Finset.univ.fold max 0 fun e : n ↪ m ↦ |(A.submatrix e id).det| := by rfl

theorem maxFullColMinor_nonneg [DecidableEq n] {R : Type*} [CommRing R] [LinearOrder R]
    (A : Matrix m n R) : 0 ≤ A.maxFullColMinor := by
  classical rw [maxFullColMinor_def, Finset.le_fold_max]; exact Or.inl le_rfl

theorem abs_det_submatrix_le_maxFullColMinor [DecidableEq n] {R : Type*} [CommRing R]
    [LinearOrder R] (A : Matrix m n R) (e : n ↪ m) :
    |(A.submatrix e id).det| ≤ A.maxFullColMinor := by
  classical rw [maxFullColMinor_def, Finset.le_fold_max]
  exact Or.inr ⟨e, Finset.mem_univ e, le_rfl⟩

theorem exists_abs_det_eq_maxFullColMinor [DecidableEq n] {R : Type*} [CommRing R] [LinearOrder R]
    [AddLeftMono R] (A : Matrix m n R) (hne : Nonempty (n ↪ m)) :
    ∃ e : n ↪ m, |(A.submatrix e id).det| = A.maxFullColMinor := by
  classical
  obtain ⟨e, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun e : n ↪ m ↦ |(A.submatrix e id).det|) (Finset.univ_nonempty_iff.mpr hne)
  refine ⟨e, le_antisymm (A.abs_det_submatrix_le_maxFullColMinor e) ?_⟩
  rw [maxFullColMinor_def, Finset.fold_max_le]
  exact ⟨abs_nonneg _, fun e' _ ↦ hmax e' (Finset.mem_univ e')⟩

theorem maxFullColMinor_mul_right [DecidableEq n] {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : Matrix m n R) (B : Matrix n n R) :
    (A * B).maxFullColMinor = |B.det| * A.maxFullColMinor := by
  classical
  have hd (e : n ↪ m) : ((A * B).submatrix e id).det = (A.submatrix e id).det * B.det :=
    by rw [submatrix_mul A B e id id Function.bijective_id, submatrix_id_id, det_mul]
  refine le_antisymm (by rw [maxFullColMinor_def, Finset.fold_max_le]; exact
    ⟨mul_nonneg (abs_nonneg _) A.maxFullColMinor_nonneg, fun e _ ↦ by
      rw [hd e, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left
        (A.abs_det_submatrix_le_maxFullColMinor e) (abs_nonneg _)⟩) ?_
  by_cases hne : Nonempty (n ↪ m)
  · obtain ⟨e, he⟩ := A.exists_abs_det_eq_maxFullColMinor hne
    rw [← he, mul_comm, ← abs_mul, ← hd e]; exact (A * B).abs_det_submatrix_le_maxFullColMinor e
  · simp [maxFullColMinor_def, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)]

theorem minorGcd_transpose_dvd_maxFullColMinor [DecidableEq n] (A : Matrix m n ℤ) :
    Aᵀ.minorGcd ∣ A.maxFullColMinor := by
  by_cases hne : Nonempty (n ↪ m)
  · obtain ⟨e, he⟩ := A.exists_abs_det_eq_maxFullColMinor hne
    rw [← he, dvd_abs]; exact A.minorGcd_transpose_dvd_det_submatrix e
  · classical simp [maxFullColMinor_def, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)]

private lemma maxFullColMinor_map_ringHom [DecidableEq n] {R S : Type*} [CommRing R]
    [LinearOrder R] [AddLeftMono R] [CommRing S] [LinearOrder S] (f : R →+* S)
    (hmono : ∀ {a b : R}, a ≤ b → f a ≤ f b) (habs : ∀ a : R, f |a| = |f a|) (A : Matrix m n R) :
    (A.map f).maxFullColMinor = f A.maxFullColMinor := by
  have hd (e : n ↪ m) : ((A.map f).submatrix e id).det = f (A.submatrix e id).det := by
    rw [show (A.map f).submatrix e id = f.mapMatrix (A.submatrix e id) by ext; simp,
      ← RingHom.map_det]
  refine le_antisymm (by classical rw [maxFullColMinor_def, Finset.fold_max_le]; exact
    ⟨f.map_zero ▸ hmono A.maxFullColMinor_nonneg, fun e _ ↦ by
      rw [hd e, ← habs]; exact hmono (A.abs_det_submatrix_le_maxFullColMinor e)⟩) ?_
  by_cases hne : Nonempty (n ↪ m)
  · obtain ⟨e, he⟩ := A.exists_abs_det_eq_maxFullColMinor hne
    rw [← he, habs, ← hd e]; exact (A.map f).abs_det_submatrix_le_maxFullColMinor e
  · classical simp [maxFullColMinor_def, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)]

@[simp] theorem maxFullColMinor_map_intCast [DecidableEq n] (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).maxFullColMinor = (A.maxFullColMinor : ℝ) :=
  maxFullColMinor_map_ringHom (Int.castRingHom ℝ) Int.cast_le.mpr (fun _ ↦ Int.cast_abs) A

@[simp] theorem maxFullColMinor_map_ratCast [DecidableEq n] (A : Matrix m n ℚ) :
    (A.map (Rat.cast : ℚ → ℝ)).maxFullColMinor = (A.maxFullColMinor : ℝ) :=
  maxFullColMinor_map_ringHom (Rat.castHom ℝ) Rat.cast_le.mpr (fun _ ↦ by simp) A
end ColMinors

/-- Minimum positive `|det (A.submatrix e id)|` among invertible `n × n` submatrices of `A`. -/
noncomputable def minInvColMinor {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ e : n ↪ m, (A.submatrix e id).det.natAbs = d}

lemma minInvColMinor_def {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℤ) :
    A.minInvColMinor = sInf {d : ℕ | 0 < d ∧ ∃ e : n ↪ m, (A.submatrix e id).det.natAbs = d} :=
  by rfl

theorem minInvColMinor_le_natAbs_det {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℤ} {e : n ↪ m} (h : (A.submatrix e id).det ≠ 0) :
    A.minInvColMinor ≤ (A.submatrix e id).det.natAbs := Nat.sInf_le ⟨Int.natAbs_pos.mpr h, e, rfl⟩

theorem minInvColMinor_pos_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) : 0 < A.minInvColMinor ∧
      ∃ e : Fin n ↪ Fin m, (A.submatrix e id).det.natAbs = A.minInvColMinor := by
  obtain ⟨e, he⟩ := exists_col_submatrix_det_ne_zero_of_rank_eq hr
  exact Nat.sInf_mem (⟨(A.submatrix e id).det.natAbs, Int.natAbs_pos.mpr he, e, rfl⟩ :
    {d : ℕ | 0 < d ∧ ∃ e' : Fin n ↪ Fin m, (A.submatrix e' id).det.natAbs = d}.Nonempty)

section PrimitiveAndNormalizedRays
variable [Fintype n]

/-- The nonnegative gcd of the coordinates of an integer vector `x : n → ℤ`. -/
def intVecGcd (x : n → ℤ) : ℕ := Finset.univ.gcd fun i ↦ (x i).natAbs

lemma intVecGcd_def (x : n → ℤ) : intVecGcd x = Finset.univ.gcd fun i ↦ (x i).natAbs := by rfl

theorem intVecGcd_dvd (x : n → ℤ) (i : n) : (intVecGcd x : ℤ) ∣ x i :=
  Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))

theorem dvd_intVecGcd_iff {x : n → ℤ} {d : ℕ} : d ∣ intVecGcd x ↔ ∀ i : n, (d : ℤ) ∣ x i := by
  rw [intVecGcd_def, Finset.dvd_gcd_iff]
  exact ⟨fun h i ↦ Int.ofNat_dvd_left.mpr (h i (Finset.mem_univ i)),
    fun h i _ ↦ Int.ofNat_dvd_left.mp (h i)⟩

@[simp, grind =] theorem intVecGcd_eq_zero_iff {x : n → ℤ} : intVecGcd x = 0 ↔ x = 0 := by
  rw [← zero_dvd_iff, dvd_intVecGcd_iff, funext_iff]; simp

@[simp, grind =] theorem intVecGcd_pos_iff {x : n → ℤ} : 0 < intVecGcd x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, intVecGcd_eq_zero_iff]

theorem intVecGcd_smul (c : ℤ) (x : n → ℤ) : intVecGcd (c • x) = c.natAbs * intVecGcd x := by
  simp only [intVecGcd_def, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  rw [Finset.gcd_mul_left, normalize_eq]

@[simp] theorem intVecGcd_mul (c : ℤ) (x : n → ℤ) :
    intVecGcd (fun j ↦ c * x j) = c.natAbs * intVecGcd x := by
  simpa [Pi.smul_def, smul_eq_mul] using intVecGcd_smul c x

theorem intVecGcd_dvd_mulVec_apply (A : Matrix m n ℤ) (x : n → ℤ) (k : m) :
    (intVecGcd x : ℤ) ∣ (A *ᵥ x) k :=
  Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (intVecGcd_dvd x j) (A k j)

/-- An integer vector `x : n → ℤ` is primitive (`TauCeti.IsPrimitive x`) if and only if the gcd
of its coordinates equals `1`. -/
theorem isPrimitive_iff_intVecGcd_eq_one {x : n → ℤ} :
    TauCeti.IsPrimitive x ↔ intVecGcd x = 1 := by
  refine ⟨fun hx ↦ hx.eq_one_of_eq_nsmul (w := fun i ↦ x i / (intVecGcd x : ℤ))
    (funext fun i ↦ by
      simp only [Pi.smul_apply, nsmul_eq_mul]
      exact (Int.mul_ediv_cancel' (intVecGcd_dvd x i)).symm), fun h1 ↦ ?_⟩
  have hne : x ≠ 0 := intVecGcd_pos_iff.mp (h1 ▸ Nat.zero_lt_one)
  obtain ⟨d, w, _, hw, hdw⟩ := TauCeti.exists_eq_nsmul_isPrimitive hne
  have hd : d = 1 := Nat.dvd_one.mp <| h1 ▸ dvd_intVecGcd_iff.mpr fun i ↦ by
    have hi := congrFun hdw i; simp only [Pi.smul_apply, nsmul_eq_mul] at hi
    exact ⟨w i, hi⟩
  rw [hdw, hd, one_smul]; exact hw

theorem div_intVecGcd_isPrimitive {x : n → ℤ} (hx : x ≠ 0) :
    TauCeti.IsPrimitive (fun i ↦ x i / (intVecGcd x : ℤ)) ∧
      (intVecGcd x : ℤ) • (fun i ↦ x i / (intVecGcd x : ℤ)) = x := by
  have hmul : (intVecGcd x : ℤ) • (fun i ↦ x i / (intVecGcd x : ℤ)) = x :=
    funext fun i ↦ Int.mul_ediv_cancel' (intVecGcd_dvd x i)
  refine ⟨isPrimitive_iff_intVecGcd_eq_one.mpr ?_, hmul⟩
  have hgcd := congrArg intVecGcd hmul; rw [intVecGcd_smul, Int.natAbs_natCast] at hgcd
  exact Nat.eq_of_mul_eq_mul_left (intVecGcd_pos_iff.mpr hx) (hgcd.trans (mul_one _).symm)

omit [Fintype n] in
theorem eq_of_isPrimitive_of_real_smul {u v : n → ℤ} (hu : TauCeti.IsPrimitive u)
    (hv : TauCeti.IsPrimitive v) {c : ℝ} (hc : 0 < c)
    (huv : (fun i ↦ (u i : ℝ)) = c • fun i ↦ (v i : ℝ)) : c = 1 ∧ u = v := by
  obtain ⟨i₀, hvi₀⟩ := Function.ne_iff.mp hv.ne_zero
  have hi₀ : (u i₀ : ℝ) = c * (v i₀ : ℝ) := congrFun huv i₀
  have hrel : v i₀ • u = u i₀ • v := funext fun i ↦ Int.cast_injective (α := ℝ) <| by
    have hi := congrFun huv i; simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul] at hi ⊢
    rw [hi, hi₀]; ring
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp hv
  obtain ⟨g, hg⟩ := TauCeti.isPrimitive_def.mp hu
  have h1 : v i₀ * f u = u i₀ := by
    have := congrArg f hrel; simp only [map_smul, smul_eq_mul, hf, mul_one] at this; exact this
  have h2 : v i₀ = u i₀ * g v := by
    have := congrArg g hrel; simp only [map_smul, smul_eq_mul, hg, mul_one] at this; exact this
  have habs : (v i₀).natAbs = (u i₀).natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr ⟨f u, h1.symm⟩)
      (Int.natAbs_dvd_natAbs.mpr ⟨g v, h2⟩)
  have hvi₀_R : (v i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvi₀
  have heq : u i₀ = v i₀ := (Int.natAbs_eq_natAbs_iff.mp habs.symm).resolve_right fun h ↦
    mul_eq_zero.mp (show (c + 1) * (v i₀ : ℝ) = 0 by rw [h, Int.cast_neg] at hi₀; linarith) |>.elim
      (fun _ ↦ by linarith) hvi₀_R
  obtain rfl : c = 1 := mul_right_cancel₀ hvi₀_R ((heq ▸ hi₀).symm.trans (one_mul _).symm)
  exact ⟨rfl, funext fun i ↦ Int.cast_injective (α := ℝ) (by simpa using congrFun huv i)⟩

/-- Primitive integer vectors generating extremal rays of `(A.map Int.cast).nonnegPointedCone`. -/
def primitiveRayGens (A : Matrix m n ℤ) : Set (n → ℤ) :=
  {r : n → ℤ | TauCeti.IsPrimitive r ∧
    ((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone).IsExtremalRayGen (fun j ↦ (r j : ℝ))}

lemma primitiveRayGens_def (A : Matrix m n ℤ) : A.primitiveRayGens = {r : n → ℤ |
    TauCeti.IsPrimitive r ∧
      ((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone).IsExtremalRayGen (fun j ↦ (r j : ℝ))} :=
  by rfl

@[simp, grind =] lemma mem_primitiveRayGens_iff {A : Matrix m n ℤ} {r : n → ℤ} :
    r ∈ A.primitiveRayGens ↔ TauCeti.IsPrimitive r ∧
      ((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone).IsExtremalRayGen (fun j ↦ (r j : ℝ)) :=
  by rfl

private lemma exists_finset_int_mem_ray_of_isExtremalRayGen [Finite m] (A : Matrix m n ℤ) :
    ∃ G : Finset (n → ℤ), ∀ {v : n → ℝ},
      ((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone).IsExtremalRayGen v →
      ∃ g ∈ G, g ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ t • v = fun j ↦ (g j : ℝ) := by
  classical obtain ⟨G, hG⟩ := exists_finset_int_hull_nonnegPointedCone A
  let C := (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone; refine ⟨G, fun {v} hv ↦ ?_⟩
  obtain ⟨w, hw_supp, hw_nn, hw_sum⟩ :=
    PointedCone.mem_hull_set.mp (SetLike.mem_coe.mp (hG ▸ SetLike.mem_coe.mpr hv.mem))
  obtain ⟨y, hy_supp, hwy_ne⟩ : ∃ y ∈ w.support, w y • y ≠ 0 := by
    by_contra hall; push Not at hall; exact hv.ne_zero (hw_sum ▸ Finset.sum_eq_zero hall)
  have hwy_pos : 0 < w y := lt_of_le_of_ne (hw_nn y) fun h ↦ hwy_ne (by simp [← h])
  have hy_ne : y ≠ 0 := fun h ↦ hwy_ne (by simp [h])
  obtain ⟨g, hgG, rfl⟩ := hw_supp hy_supp
  have hmem (z) (hz : z ∈ (G : Set (n → ℤ))) : (fun j ↦ (z j : ℝ)) ∈ C :=
    SetLike.mem_coe.mp (hG.symm ▸ PointedCone.subset_hull ⟨z, hz, rfl⟩)
  have hrest : (∑ z ∈ w.support.erase (fun j ↦ (g j : ℝ)), w z • z) ∈ C := Submodule.sum_mem C
    fun z hz ↦ C.smul_mem (hw_nn z)
      (let ⟨u, hu, he⟩ := hw_supp (Finset.mem_of_mem_erase hz); he ▸ hmem u hu)
  obtain ⟨t, ht_nn, htv⟩ := PointedCone.mem_hull_singleton.mp (hv.isFaceOf.mem_of_smul_add_mem
    (hmem g hgG) hrest hwy_pos (((Finset.add_sum_erase w.support (fun z ↦ w z • z) hy_supp).trans
      hw_sum).symm ▸ PointedCone.subset_hull (Set.mem_singleton v)))
  exact ⟨g, hgG, fun h ↦ hy_ne (by subst h; ext; simp), t,
    lt_of_le_of_ne ht_nn fun h ↦ hy_ne (by
      ext j; have htj := congrFun htv j; simp [← h] at htj; exact htj.symm), htv⟩

theorem exists_mem_primitiveRayGens_smul_eq [Finite m] {A : Matrix m n ℤ} {v : n → ℝ}
    (hv : ((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone).IsExtremalRayGen v) :
    ∃ r ∈ A.primitiveRayGens, ∃ c : ℝ, 0 < c ∧ c • (fun j ↦ (r j : ℝ)) = v := by
  obtain ⟨G, hG⟩ := exists_finset_int_mem_ray_of_isExtremalRayGen A
  obtain ⟨g, -, hg_ne, t, ht_pos, htv⟩ := hG hv
  obtain ⟨hr_prim, hr_mul⟩ := div_intVecGcd_isPrimitive hg_ne
  let r : n → ℤ := fun j ↦ g j / (intVecGcd g : ℤ)
  have hg_cast : (fun j ↦ (g j : ℝ)) = (intVecGcd g : ℝ) • fun j ↦ (r j : ℝ) := funext fun j ↦ by
    have hj := congrFun hr_mul j; simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    exact_mod_cast hj.symm
  have hc_pos := mul_pos (inv_pos.mpr ht_pos) (Nat.cast_pos.mpr (intVecGcd_pos_iff.mpr hg_ne))
  have hv_eq : (t⁻¹ * (intVecGcd g : ℝ)) • (fun j ↦ (r j : ℝ)) = v := by
    rw [← smul_smul, ← hg_cast, ← htv, inv_smul_smul₀ ht_pos.ne']
  exact ⟨r, ⟨hr_prim, (PointedCone.isExtremalRayGen_smul_iff hc_pos).mp (hv_eq.symm ▸ hv)⟩,
    _, hc_pos, hv_eq⟩

theorem primitiveRayGens_finite [Finite m] (A : Matrix m n ℤ) : A.primitiveRayGens.Finite := by
  classical obtain ⟨G, hG⟩ := exists_finset_int_mem_ray_of_isExtremalRayGen A
  refine ((G.filter (· ≠ 0)).image fun g : n → ℤ ↦
    fun j ↦ g j / (intVecGcd g : ℤ)).finite_toSet.subset fun r hr ↦ ?_
  obtain ⟨g, hgG, hg_ne, t, ht_pos, htv⟩ := hG hr.2
  obtain ⟨hg_prim, hg_mul⟩ := div_intVecGcd_isPrimitive hg_ne
  let gp : n → ℤ := fun j ↦ g j / (intVecGcd g : ℤ)
  have hg_pos : (0 : ℝ) < (intVecGcd g : ℝ) := Nat.cast_pos.mpr (intVecGcd_pos_iff.mpr hg_ne)
  have hrel : (fun j ↦ (gp j : ℝ)) = ((intVecGcd g : ℝ)⁻¹ * t) • fun j ↦ (r j : ℝ) :=
    funext fun j ↦ by
      have hj : (intVecGcd g : ℝ) * (gp j : ℝ) = (g j : ℝ) := by exact_mod_cast congrFun hg_mul j
      have htj : t * (r j : ℝ) = (g j : ℝ) := by simpa using congrFun htv j
      rw [← inv_mul_cancel_left₀ hg_pos.ne' (gp j : ℝ), hj, ← htj]
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (eq_of_isPrimitive_of_real_smul hg_prim hr.1
      (mul_pos (inv_pos.mpr hg_pos) ht_pos) hrel).2 ▸
    Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgG, hg_ne⟩, rfl⟩

section ScaleAndNormalize
variable [Fintype m]

/-- The extreme-ray normalization factor: the maximum `(|n| - 1)`-minor gcd among active row
selections of `A` annihilating `r`. -/
noncomputable def rayScaleFactor (A : Matrix m n ℤ) (r : n → ℤ) : ℕ := by
  classical exact (Finset.univ.filter fun e : Fin (Fintype.card n - 1) ↪ m ↦
    (A.submatrix e id) *ᵥ r = 0).sup fun e ↦ (A.submatrix e id).minorGcd.natAbs

lemma rayScaleFactor_def (A : Matrix m n ℤ) (r : n → ℤ) : A.rayScaleFactor r = by
    classical exact (Finset.univ.filter fun e : Fin (Fintype.card n - 1) ↪ m ↦
      (A.submatrix e id) *ᵥ r = 0).sup fun e ↦ (A.submatrix e id).minorGcd.natAbs := by rfl

theorem exists_active_submatrix_eq_rayScaleFactor {A : Matrix m n ℤ} {r : n → ℤ}
    (hr : r ∈ A.primitiveRayGens) : 0 < A.rayScaleFactor r ∧ ∃ e : Fin (Fintype.card n - 1) ↪ m,
      (A.submatrix e id) *ᵥ r = 0 ∧ (A.submatrix e id).minorGcd.natAbs = A.rayScaleFactor r := by
  classical let A_R := A.map (Int.cast : ℤ → ℝ); let v : n → ℝ := fun j ↦ (r j : ℝ)
  let I := Finset.univ.filter fun i : m ↦ (A *ᵥ r) i = 0
  let A_I : Matrix I n ℤ := A.submatrix Subtype.val id
  have hAr (i : m) : (A_R *ᵥ v) i = ((A *ᵥ r) i : ℝ) := by simp [A_R, v, mulVec, dotProduct]
  have hker : LinearMap.ker (A_I.map (Int.cast : ℤ → ℝ)).mulVecLin = ℝ ∙ v := by
    refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr <| by
      ext ⟨i, hi⟩; simpa [A_I, A_R, v, mulVec, dotProduct] using
        congrArg (Int.cast : ℤ → ℝ) (Finset.mem_filter.mp hi).2)
    let M : ℝ := 1 + ∑ k : m, |(A_R *ᵥ w) k|
    have hM : 0 < M :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let ε : ℝ := M⁻¹; have hε := inv_pos.mpr hM
    have hpm (s : ℝ) (hs : |s| ≤ ε) : v + s • w ∈ A_R.nonnegPointedCone := fun i ↦ by
      change 0 ≤ (A_R *ᵥ (v + s • w)) i; rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply]
      by_cases hi : i ∈ I
      · rw [smul_eq_mul, (by simpa [A_I, A_R, mulVec, dotProduct] using congrFun hw ⟨i, hi⟩ :
          (A_R *ᵥ w) i = 0), mul_zero, add_zero]; exact hr.2.mem i
      · have hne : (A *ᵥ r) i ≠ 0 := fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
        have hnn := Int.cast_nonneg_iff.mp (hAr i ▸ mem_nonnegPointedCone_iff.mp hr.2.mem i)
        have h1v : (1 : ℝ) ≤ (A_R *ᵥ v) i :=
          hAr i ▸ by exact_mod_cast (show 1 ≤ (A *ᵥ r) i by omega)
        have hsw : |s * (A_R *ᵥ w) i| ≤ 1 := (abs_mul s _ ▸ mul_le_mul hs (le_add_of_nonneg_of_le
          zero_le_one (Finset.single_le_sum (f := fun k : m ↦ |(A_R *ᵥ w) k|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))) (abs_nonneg _) hε.le).trans_eq
          (inv_mul_cancel₀ hM.ne')
        rw [smul_eq_mul]; linarith [neg_abs_le (s * (A_R *ᵥ w) i)]
    obtain ⟨t, -, htv⟩ := PointedCone.mem_hull_singleton.mp (hr.2.isFaceOf.mem_of_smul_add_mem
      (hpm ε (abs_of_pos hε).le) (hpm (-ε) (by rw [abs_neg, abs_of_pos hε])) zero_lt_one
      ((show (1 : ℝ) • (v + ε • w) + (v + (-ε) • w) = (2 : ℝ) • v by module) ▸
        PointedCone.mem_hull_singleton.mpr ⟨2, by norm_num, rfl⟩))
    exact Submodule.mem_span_singleton.mpr ⟨(t - 1) / ε, by rw [div_eq_inv_mul, mul_smul,
      show (t - 1) • v = ε • w by rw [sub_smul, one_smul, htv]; abel, inv_smul_smul₀ hε.ne']⟩
  have hrQ : (A_I.map (Int.cast : ℤ → ℚ)).rank = Fintype.card n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (A_I.map (Int.cast : ℤ → ℝ)).mulVecLin
    rw [hker, finrank_span_singleton hr.2.ne_zero, Module.finrank_fintype_fun_eq_card] at hrn
    have hrR : (A_I.map (Int.cast : ℤ → ℝ)).rank = Fintype.card n - 1 := by
      rw [← Matrix.finrank_range_mulVecLin]; omega
    rwa [show A_I.map (Int.cast : ℤ → ℝ) = (A_I.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) by
      ext; simp, rank_map] at hrR
  obtain ⟨e₀, c₀, hdet⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp hrQ.symm.le
  let e₁ : Fin (Fintype.card n - 1) ↪ m := e₀.trans (Function.Embedding.subtype _)
  have hdet₁ : (((A.submatrix e₁ id).map (Int.cast : ℤ → ℚ)).submatrix id c₀).det ≠ 0 := hdet
  have hpos₁ : 0 < (A.submatrix e₁ id).minorGcd.natAbs := by
    have := one_le_minorGcd (linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨c₀, hdet₁⟩)
    exact Int.natAbs_pos.mpr (by omega)
  let F := Finset.univ.filter fun e : Fin (Fintype.card n - 1) ↪ m ↦ (A.submatrix e id) *ᵥ r = 0
  let φ := fun e : Fin (Fintype.card n - 1) ↪ m ↦ (A.submatrix e id).minorGcd.natAbs
  have he₁_mem : e₁ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ e₁, funext fun k ↦ (Finset.mem_filter.mp (e₀ k).property).2⟩
  obtain ⟨e_max, he_mem, he_sup⟩ := Finset.exists_mem_eq_sup F ⟨e₁, he₁_mem⟩ φ
  exact ⟨rayScaleFactor_def A r ▸ lt_of_lt_of_le hpos₁ (Finset.le_sup (f := φ) he₁_mem),
    e_max, (Finset.mem_filter.mp he_mem).2, rayScaleFactor_def A r ▸ he_sup.symm⟩

theorem rayScaleFactor_pos_of_mem_primitiveRayGens {A : Matrix m n ℤ} {r : n → ℤ}
    (hr : r ∈ A.primitiveRayGens) : 0 < A.rayScaleFactor r :=
  (exists_active_submatrix_eq_rayScaleFactor hr).1

private def augRowMat {d : ℕ} {R : Type*} (Y : Matrix (Fin (d - 1)) (Fin d) R) (z : Fin d → R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ if hi : i.val < d - 1 then Y ⟨i.val, hi⟩ j else z j

private def rowCofactorVec {d : ℕ} {R : Type*} [CommRing R] (Y : Matrix (Fin (d - 1)) (Fin d) R) :
    Fin d → R := fun j ↦ (augRowMat Y (Pi.single j 1)).det

private lemma rowCofactorVec_map {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Y : Matrix (Fin (d - 1)) (Fin d) R) :
    rowCofactorVec (Y.map f) = fun j ↦ f (rowCofactorVec Y j) := by
  ext j; simp only [rowCofactorVec]; rw [f.map_det]; congr 1; ext r c
  by_cases hr : r.val < d - 1
  · simp [augRowMat, hr]
  · by_cases hc : c = j <;> simp [augRowMat, hr, Pi.single_apply, hc]

private lemma dotProduct_rowCofactorVec {d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d)
    (Y : Matrix (Fin (d - 1)) (Fin d) R) (z : Fin d → R) :
    z ⬝ᵥ rowCofactorVec Y = (augRowMat Y z).det := by
  let r₀ : Fin d := ⟨d - 1, by omega⟩
  have hupd (u : Fin d → R) : augRowMat Y u = (augRowMat Y 0).updateRow r₀ u := by
    ext i j; by_cases hi : i = r₀
    · subst hi; simp [augRowMat, r₀]
    · simp [augRowMat, Matrix.updateRow_ne hi, show i.val < d - 1 by
        have : i.val ≠ d - 1 := fun h ↦ hi (Fin.ext h); omega]
  have hlin (s : Finset (Fin d)) : (augRowMat Y (∑ j ∈ s, z j • Pi.single j (1 : R))).det =
      ∑ j ∈ s, z j * rowCofactorVec Y j := by
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.det_eq_zero_of_row_eq_zero r₀ fun j ↦ by simp [augRowMat, r₀]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hupd, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ← hupd, ← hupd, ih, rowCofactorVec]
  rw [dotProduct, ← hlin Finset.univ, show ∑ j : Fin d, z j • Pi.single j (1 : R) = z by
    ext k; simp [Finset.sum_apply, Pi.single_apply]]

private lemma mulVec_rowCofactorVec_eq_zero {d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d)
    (Y : Matrix (Fin (d - 1)) (Fin d) R) : Y *ᵥ rowCofactorVec Y = 0 := by
  ext k; change (fun j ↦ Y k j) ⬝ᵥ rowCofactorVec Y = 0; rw [dotProduct_rowCofactorVec hd]
  exact Matrix.det_zero_of_row_eq (i := ⟨k.val, by omega⟩) (j := ⟨d - 1, by omega⟩)
    (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    (funext fun j ↦ by simp [augRowMat, k.isLt])

private lemma intVecGcd_rowCofactorVec_eq_minorGcd {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin (d - 1)) n ℤ) (σ : Fin d ≃ n) :
    intVecGcd (fun i ↦ rowCofactorVec (M.submatrix id σ) (σ.symm i)) = M.minorGcd.natAbs := by
  let Y := M.submatrix id σ; let ef : Fin (d - 1 + 1) ≃ Fin d := finCongr (by omega)
  let cEmb (j' : Fin (d - 1 + 1)) : Fin (d - 1) ↪ n :=
    (Fin.succAboveEmb j').trans (ef.toEmbedding.trans σ.toEmbedding)
  have hlap (j' : Fin (d - 1 + 1)) : rowCofactorVec Y (ef j') =
      (-1 : ℤ) ^ ((d - 1) + j'.val) * (M.submatrix id (cEmb j')).det := by
    let B := (augRowMat Y (Pi.single (ef j') (1 : ℤ))).submatrix ef ef
    dsimp only [rowCofactorVec]
    rw [← det_submatrix_equiv_self ef (augRowMat Y (Pi.single (ef j') (1 : ℤ)))]; change B.det = _
    rw [Matrix.det_succ_row B (Fin.last (d - 1)), Finset.sum_eq_single j']
    · rw [show B (Fin.last (d - 1)) j' = 1 by simp [B, ef, augRowMat], mul_one,
        Fin.succAbove_last, Fin.val_last, show B.submatrix Fin.castSucc j'.succAbove =
          M.submatrix id (cEmb j') by ext k l; simp [B, Y, ef, cEmb, augRowMat]]
    · intro l _ hlj
      have h0 : B (Fin.last (d - 1)) l = 0 := by
        simp only [B, submatrix_apply, augRowMat, of_apply]
        split_ifs with hlt <;> [exfalso; simp [ef.injective.ne hlj]]; simp [ef] at hlt
      rw [h0, mul_zero, zero_mul]
    · exact fun hj' ↦ (hj' (Finset.mem_univ j')).elim
  refine Nat.dvd_antisymm ?_ (dvd_intVecGcd_iff.mpr fun i ↦ ?_)
  · rw [← Int.ofNat_dvd_left, dvd_minorGcd_iff]; intro c
    let f := c.trans (σ.symm.toEmbedding.trans ef.symm.toEmbedding)
    obtain ⟨j', hj'⟩ : ∃ j' : Fin (d - 1 + 1), ∀ l : Fin (d - 1), f l ≠ j' := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (s := Finset.univ) (t := Finset.univ.image f) fun x _ ↦
        let ⟨l, hl⟩ := hall x; Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩
      simp [Finset.card_image_of_injective _ f.injective] at this
    let g := fun l ↦ (Fin.exists_succAbove_eq (hj' l)).choose
    have hg (l) : j'.succAbove (g l) = f l := (Fin.exists_succAbove_eq (hj' l)).choose_spec
    let π := Equiv.ofBijective g ⟨fun l₁ l₂ h ↦ f.injective (by rw [← hg l₁, ← hg l₂, h]),
      Finite.surjective_of_injective fun l₁ l₂ h ↦ f.injective (by rw [← hg l₁, ← hg l₂, h])⟩
    have hdp := det_permute π (M.submatrix id (cEmb j'))ᵀ
    have hπ (l) : π l = g l := rfl
    have hc_eq (l) : c l = cEmb j' (π l) := by
      rw [hπ]; simpa [f, cEmb] using (congrArg (fun x ↦ σ (ef x)) (hg l)).symm
    have hsub : (M.submatrix id c)ᵀ = (M.submatrix id (cEmb j'))ᵀ.submatrix π id := by
      ext l k; simp [hc_eq l]
    rw [← hsub, det_transpose, det_transpose] at hdp
    have hm : (M.submatrix id (cEmb j')).det =
        (-1 : ℤ) ^ ((d - 1) + j'.val) * rowCofactorVec Y (σ.symm (σ (ef j'))) := by
      rw [Equiv.symm_apply_apply, hlap j', ← mul_assoc, ← pow_add, ← two_mul,
        Even.neg_one_pow ⟨_, two_mul _⟩, one_mul]
    rw [hdp, hm, ← mul_assoc]
    exact dvd_mul_of_dvd_right (intVecGcd_dvd (fun i ↦ rowCofactorVec Y (σ.symm i)) _) _
  · let j' := ef.symm (σ.symm i)
    rw [show rowCofactorVec Y (σ.symm i) = (-1 : ℤ) ^ ((d - 1) + j'.val) *
        (M.submatrix id (cEmb j')).det by simpa [j'] using hlap j',
      Int.natAbs_of_nonneg (minorGcd_nonneg M)]
    exact dvd_mul_of_dvd_right (minorGcd_dvd M (cEmb j')) _

private lemma rowCofactorVec_eq_sign_smul (M : Matrix (Fin (Fintype.card n - 1)) n ℤ)
    (σ : Fin (Fintype.card n) ≃ n) {r : n → ℤ} (hr : TauCeti.IsPrimitive r) (hMr : M *ᵥ r = 0)
    (hpos : 0 < M.minorGcd.natAbs) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (fun i ↦ rowCofactorVec (M.submatrix id σ) (σ.symm i)) =
        ε • ((M.minorGcd.natAbs : ℤ) • r) := by
  obtain ⟨i₀, hri₀⟩ := Function.ne_iff.mp hr.ne_zero
  have hrgcd : intVecGcd r = 1 := isPrimitive_iff_intVecGcd_eq_one.mp hr
  have hd : 1 ≤ Fintype.card n := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let Y := M.submatrix id σ; let v : n → ℤ := fun i ↦ rowCofactorVec Y (σ.symm i)
  have hMv : M *ᵥ v = 0 := by
    ext k; rw [show (M *ᵥ v) k = (Y *ᵥ rowCofactorVec Y) k from (Equiv.sum_comp σ fun i ↦
      M k i * rowCofactorVec Y (σ.symm i)).symm.trans (Finset.sum_congr rfl fun _ _ ↦ by
        simp [Y]), mulVec_rowCofactorVec_eq_zero hd Y, Pi.zero_apply]
  have hli : LinearIndependent ℚ (M.map (Int.cast : ℤ → ℚ)).row := by
    rw [linearIndependent_rat_row_iff, ← minorGcd_pos_iff]; have := minorGcd_nonneg M; omega
  have hker_mem (u : n → ℤ) (hu : M *ᵥ u = 0) :
      (fun i ↦ (u i : ℚ)) ∈ LinearMap.ker (M.map (Int.cast : ℤ → ℚ)).mulVecLin := by
    ext k; simpa [mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (congrFun hu k)
  have hsp := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hker_mem r hMr))
    ((finrank_span_singleton (fun h ↦ hri₀ (Int.cast_eq_zero.mp (congrFun h i₀)))).trans (by
      have := finrank_ker_mulVecLin_of_linearIndependent_rows hli; rw [Fintype.card_fin] at this
      omega))
  obtain ⟨q, hqr⟩ := Submodule.mem_span_singleton.mp (hsp.symm ▸ hker_mem v hMv)
  have hrel : r i₀ • v = v i₀ • r := funext fun i ↦ Int.cast_injective (α := ℚ) <| by
    have hi := (congrFun hqr i).symm; have hi₀ := (congrFun hqr i₀).symm
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul] at hi hi₀ ⊢; rw [hi, hi₀]; ring
  have hgr : (r i₀).natAbs * M.minorGcd.natAbs = (v i₀).natAbs := by
    have hg := congrArg intVecGcd hrel
    rwa [intVecGcd_smul, intVecGcd_smul, hrgcd, mul_one,
      intVecGcd_rowCofactorVec_eq_minorGcd hd M σ] at hg
  obtain ⟨c, hc⟩ := Int.natAbs_dvd_natAbs.mp ⟨M.minorGcd.natAbs, hgr.symm⟩
  have hvc : v = c • r := funext fun i ↦ mul_left_cancel₀ hri₀
    (by have hi : r i₀ * v i = v i₀ * r i := congrFun hrel i; rwa [hc, mul_assoc] at hi)
  have hc_abs : c.natAbs = M.minorGcd.natAbs := by
    have hg := congrArg intVecGcd hvc
    rwa [intVecGcd_rowCofactorVec_eq_minorGcd hd M σ, intVecGcd_smul, hrgcd, mul_one, eq_comm] at hg
  rcases Int.natAbs_eq_iff.mp hc_abs with rfl | rfl
  · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact hvc⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_smul, ← neg_smul]; exact hvc⟩

/-- Normalized integer extreme-ray generators `(A.rayScaleFactor r : ℤ) • r`. -/
noncomputable def normalizedRayGens (A : Matrix m n ℤ) : Set (n → ℤ) :=
  (fun r ↦ (A.rayScaleFactor r : ℤ) • r) '' A.primitiveRayGens

lemma normalizedRayGens_def (A : Matrix m n ℤ) : A.normalizedRayGens =
    (fun r ↦ (A.rayScaleFactor r : ℤ) • r) '' A.primitiveRayGens := by rfl

@[simp, grind =] lemma mem_normalizedRayGens_iff {A : Matrix m n ℤ} {u : n → ℤ} :
    u ∈ A.normalizedRayGens ↔ ∃ r ∈ A.primitiveRayGens, (A.rayScaleFactor r : ℤ) • r = u :=
  by rfl

/-- Normalized extreme-ray generators cast into ambient Euclidean space `n → ℝ`. -/
noncomputable def normalizedRayGensReal (A : Matrix m n ℤ) : Set (n → ℝ) :=
  (fun u : n → ℤ ↦ fun j ↦ (u j : ℝ)) '' A.normalizedRayGens

lemma normalizedRayGensReal_def (A : Matrix m n ℤ) : A.normalizedRayGensReal =
    (fun u : n → ℤ ↦ fun j ↦ (u j : ℝ)) '' A.normalizedRayGens := by rfl

@[simp, grind =] lemma mem_normalizedRayGensReal_iff {A : Matrix m n ℤ} {v : n → ℝ} :
    v ∈ A.normalizedRayGensReal ↔ ∃ u ∈ A.normalizedRayGens, (fun j ↦ (u j : ℝ)) = v :=
  by rfl

theorem intVecGcd_rayScaleFactor_smul {A : Matrix m n ℤ} {r : n → ℤ}
    (hr : r ∈ A.primitiveRayGens) :
    intVecGcd ((A.rayScaleFactor r : ℤ) • r) = A.rayScaleFactor r := by
  rw [intVecGcd_smul, isPrimitive_iff_intVecGcd_eq_one.mp hr.1, mul_one, Int.natAbs_natCast]

theorem ne_zero_of_mem_normalizedRayGens {A : Matrix m n ℤ} {u : n → ℤ}
    (hu : u ∈ A.normalizedRayGens) : u ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := hu; rw [← intVecGcd_pos_iff, intVecGcd_rayScaleFactor_smul hr]
  exact rayScaleFactor_pos_of_mem_primitiveRayGens hr

theorem rayScaleFactor_smul_bijOn (A : Matrix m n ℤ) : Set.BijOn
    (fun r ↦ (A.rayScaleFactor r : ℤ) • r) A.primitiveRayGens A.normalizedRayGens := by
  refine ⟨fun r hr ↦ ⟨r, hr, rfl⟩, fun r₁ hr₁ r₂ hr₂ heq ↦ ?_, fun u hu ↦ hu⟩
  have hs₁ := Nat.cast_pos (α := ℝ).mpr (rayScaleFactor_pos_of_mem_primitiveRayGens hr₁)
  have hs₂ := Nat.cast_pos (α := ℝ).mpr (rayScaleFactor_pos_of_mem_primitiveRayGens hr₂)
  have hreal : (fun j ↦ (r₁ j : ℝ)) =
      ((A.rayScaleFactor r₁ : ℝ)⁻¹ * A.rayScaleFactor r₂) • fun j ↦ (r₂ j : ℝ) :=
    funext fun j ↦ by
      have hj : (A.rayScaleFactor r₁ : ℝ) * r₁ j = A.rayScaleFactor r₂ * r₂ j := by
        exact_mod_cast congrFun heq j
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← inv_mul_cancel_left₀ hs₁.ne' (r₁ j : ℝ), hj, mul_assoc]
  exact (eq_of_isPrimitive_of_real_smul hr₁.1 hr₂.1 (mul_pos (inv_pos.mpr hs₁) hs₂) hreal).2

theorem normalizedRayGens_finite (A : Matrix m n ℤ) : A.normalizedRayGens.Finite :=
  A.primitiveRayGens_finite.image _

theorem normalizedRayGensReal_finite (A : Matrix m n ℤ) : A.normalizedRayGensReal.Finite :=
  A.normalizedRayGens_finite.image _

theorem hull_normalizedRayGensReal_eq {A : Matrix m n ℤ}
    (hinj : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin) :
    PointedCone.hull ℝ A.normalizedRayGensReal = (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
  let C := (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone; refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro v ⟨u, ⟨r, hr, rfl⟩, rfl⟩
    dsimp only
    rw [show (fun j ↦ (((A.rayScaleFactor r : ℤ) • r) j : ℝ)) =
      (A.rayScaleFactor r : ℝ) • fun j ↦ (r j : ℝ) by ext; simp]
    exact C.smul_mem (Nat.cast_nonneg _) hr.2.mem
  · obtain ⟨S, hS_ext, hC_eq⟩ := PointedCone.FG.eq_hull_extremalRayGens
      (fg_nonnegPointedCone_intCast A) (salient_nonnegPointedCone_of_injective hinj)
    rw [hC_eq, Submodule.span_le]; intro v hv
    obtain ⟨r, hr, c, hc_pos, rfl⟩ := exists_mem_primitiveRayGens_smul_eq (hS_ext v hv)
    have hs := Nat.cast_pos (α := ℝ).mpr (rayScaleFactor_pos_of_mem_primitiveRayGens hr)
    let u : n → ℤ := (A.rayScaleFactor r : ℤ) • r
    have heq : c • (fun j ↦ (r j : ℝ)) = (c / A.rayScaleFactor r) • fun j ↦ (u j : ℝ) := by
      ext j; simp only [u, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [div_mul_eq_mul_div, mul_comm (A.rayScaleFactor r : ℝ), ← mul_assoc,
        mul_div_cancel_right₀ _ hs.ne']
    exact heq ▸ (PointedCone.hull ℝ A.normalizedRayGensReal).smul_mem
      (div_nonneg hc_pos.le hs.le) (PointedCone.subset_hull ⟨u, ⟨r, hr, rfl⟩, rfl⟩)

private def appendRowEmb {d : ℕ} {α : Type*} (e : Fin (d - 1) ↪ α) {k : α}
    (hk : k ∉ Set.range e) : Fin d ↪ α :=
  ⟨fun i ↦ if hi : i.val < d - 1 then e ⟨i.val, hi⟩ else k, fun i₁ i₂ h ↦ by
    by_cases h₁ : i₁.val < d - 1 <;> by_cases h₂ : i₂.val < d - 1 <;>
      simp only [h₁, h₂, ↓reduceDIte] at h
    · exact Fin.ext (by simpa using congrArg Fin.val (e.injective h))
    · exact (hk ⟨⟨i₁.val, h₁⟩, h⟩).elim
    · exact (hk ⟨⟨i₂.val, h₂⟩, h.symm⟩).elim
    · exact Fin.ext (by omega)⟩

private lemma appendRowEmb_apply {d : ℕ} {α : Type*} (e : Fin (d - 1) ↪ α) {k : α}
    (hk : k ∉ Set.range e) (i : Fin d) :
    appendRowEmb e hk i = if hi : i.val < d - 1 then e ⟨i.val, hi⟩ else k := rfl

private lemma exists_sign_cofactor_mem_normalizedRayGens {A : Matrix m n ℤ} {u : n → ℤ}
    (hu : u ∈ A.normalizedRayGens) (σ : Fin (Fintype.card n) ≃ n) : 1 ≤ Fintype.card n ∧
      ∃ (e : Fin (Fintype.card n - 1) ↪ m) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      (A.submatrix e id) *ᵥ u = 0 ∧ ∀ {R : Type*} [CommRing R] (a : n → R),
        a ⬝ᵥ (fun j ↦ (u j : R)) = (ε : R) * (augRowMat
          (((A.submatrix e id).map (Int.castRingHom R)).submatrix id σ) (a ∘ σ)).det := by
  obtain ⟨r, hr, rfl⟩ := hu
  obtain ⟨hs_pos, e, he_zero, he_eq⟩ := exists_active_submatrix_eq_rayScaleFactor hr
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hr.1.ne_zero
  have hd : 1 ≤ Fintype.card n := Fintype.card_pos_iff.mpr ⟨i₀⟩
  obtain ⟨ε, hε, hvc⟩ :=
    rowCofactorVec_eq_sign_smul (A.submatrix e id) σ hr.1 he_zero (he_eq.symm ▸ hs_pos)
  rw [he_eq] at hvc; have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hvu : (A.rayScaleFactor r : ℤ) • r =
      ε • fun i ↦ rowCofactorVec ((A.submatrix e id).submatrix id σ) (σ.symm i) := by
    rw [hvc, smul_smul, hε2, one_smul]
  refine ⟨hd, e, ε, hε, by rw [mulVec_smul, he_zero, smul_zero], fun {R} _ a ↦ ?_⟩
  let Y := (A.submatrix e id).submatrix id σ
  let f : n → R := fun x ↦ (ε : R) * (a x * ((rowCofactorVec Y (σ.symm x) : ℤ) : R))
  have h1 : a ⬝ᵥ (fun j ↦ (((A.rayScaleFactor r : ℤ) • r) j : R)) =
      ∑ i : Fin (Fintype.card n), (ε : R) * (a (σ i) * ((rowCofactorVec Y i : ℤ) : R)) :=
    (Finset.sum_congr rfl fun x _ ↦ by
      simp only [f, congrFun hvu x, Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring).trans
      ((Equiv.sum_comp σ f).symm.trans (Finset.sum_congr rfl fun i _ ↦ by simp [f]))
  rw [h1, ← Finset.mul_sum, show ((A.submatrix e id).map (Int.castRingHom R)).submatrix id σ =
    Y.map (Int.castRingHom R) from rfl, ← dotProduct_rowCofactorVec hd, rowCofactorVec_map]
  simp [dotProduct]

/-- Cofactor bounds on row evaluations of any normalized extreme-ray generator `u`. -/
theorem mulVec_mem_normalizedRayGens_bounds [DecidableEq n] {A : Matrix m n ℤ} {u : n → ℤ}
    (hu : u ∈ A.normalizedRayGens) (k : m) : 0 ≤ (A *ᵥ u) k ∧ (A *ᵥ u) k ≤ A.maxFullColMinor ∧
      Aᵀ.minorGcd ∣ (A *ᵥ u) k ∧
      ((A *ᵥ u) k = 0 ∨ ∃ e' : n ↪ m, (A *ᵥ u) k = |(A.submatrix e' id).det|) := by
  have hu_nn : 0 ≤ (A *ᵥ u) k := by
    obtain ⟨r, hr, rfl⟩ := hu
    have hr_nn : 0 ≤ (A *ᵥ r) k := Int.cast_nonneg_iff.mp ((show ((A.map (Int.cast : ℤ → ℝ)) *ᵥ
      fun j ↦ (r j : ℝ)) k = ((A *ᵥ r) k : ℝ) by simp [mulVec, dotProduct]) ▸
      mem_nonnegPointedCone_iff.mp hr.2.mem k)
    change 0 ≤ (A *ᵥ ((A.rayScaleFactor r : ℤ) • r)) k
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) hr_nn
  let σ := (Fintype.equivFin n).symm
  obtain ⟨_, e, ε, hε, he_zero, hlap⟩ := exists_sign_cofactor_mem_normalizedRayGens hu σ
  by_cases hk : k ∈ Set.range e
  · obtain ⟨idx, rfl⟩ := hk; have h0 : (A *ᵥ u) (e idx) = 0 := congrFun he_zero idx
    exact ⟨hu_nn, h0 ▸ A.maxFullColMinor_nonneg, h0 ▸ dvd_zero _, Or.inl h0⟩
  · let e' : n ↪ m := σ.symm.toEmbedding.trans (appendRowEmb e hk)
    have hAu : (A *ᵥ u) k = ε * (A.submatrix e' id).det := by
      have hId := hlap (R := ℤ) (A k); simp only [Int.cast_id] at hId
      change A k ⬝ᵥ u = _; rw [hId]; congr 1
      rw [show augRowMat (((A.submatrix e id).map (Int.castRingHom ℤ)).submatrix id σ) (A k ∘ σ) =
        (A.submatrix e' id).submatrix σ σ by
          ext i j; simp only [augRowMat, of_apply, submatrix_apply, map_apply,
            Int.coe_castRingHom, Function.comp_apply, e', Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding, σ.symm_apply_apply, appendRowEmb_apply]
          by_cases hi : i.val < Fintype.card n - 1 <;> simp [hi], det_submatrix_equiv_self σ]
    have habs_eq : (A *ᵥ u) k = |(A.submatrix e' id).det| := by
      rw [← abs_of_nonneg hu_nn, hAu, abs_mul,
        (by rcases hε with rfl | rfl <;> rfl : |ε| = 1), one_mul]
    exact ⟨hu_nn, habs_eq ▸ A.abs_det_submatrix_le_maxFullColMinor e',
      hAu ▸ dvd_mul_of_dvd_right (A.minorGcd_transpose_dvd_det_submatrix e') ε,
      Or.inr ⟨e', habs_eq⟩⟩

/-- Laplace cofactor expansion for any `u ∈ A.normalizedRayGens` of
`A : Matrix (Fin m) (Fin n) ℤ`. -/
theorem exists_sign_det_snoc_eq_dotProduct_mem_normalizedRayGens {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {u : Fin n → ℤ} (hu : u ∈ A.normalizedRayGens) :
    ∃ (e : Fin (n - 1) ↪ Fin m) (e' : Fin n ↪ Fin (m + 1)) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ (A.submatrix e id) *ᵥ u = 0 ∧
      ∀ {R : Type*} [CommRing R] (a : Fin n → R), a ⬝ᵥ (fun j ↦ (u j : R)) =
        (ε : R) * ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → R)) a)).submatrix e' id).det := by
  let σ := finCongr (Fintype.card_fin n)
  let σ1 : Fin (n - 1) ≃ Fin (Fintype.card (Fin n) - 1) := finCongr (by rw [Fintype.card_fin])
  obtain ⟨_, ec, ε, hε, he_zero, hlap⟩ := exists_sign_cofactor_mem_normalizedRayGens hu σ
  let e : Fin (n - 1) ↪ Fin m := σ1.toEmbedding.trans ec
  let e_emb : Fin (n - 1) ↪ Fin (m + 1) := e.trans ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  have hk : Fin.last m ∉ Set.range e_emb := by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last (e i) hi
  let e' : Fin n ↪ Fin (m + 1) := appendRowEmb e_emb hk
  refine ⟨e, e', ε, hε, funext fun k ↦ congrFun he_zero (σ1 k), fun {R} _ a ↦ ?_⟩
  rw [hlap a]; congr 1; rw [← det_submatrix_equiv_self σ.symm]; congr 1; ext i j
  by_cases hi : i.val < n - 1
  · have hi' : (σ.symm i).val < Fintype.card (Fin n) - 1 := by simp [σ, Fintype.card_fin, hi]
    simp only [submatrix_apply, augRowMat, of_apply, id_eq, hi', ↓reduceDIte, map_apply,
      Int.coe_castRingHom, e', appendRowEmb_apply, hi, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, e_emb, σ.apply_symm_apply]
    exact (congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin n → R) a
      (A.map (Int.cast : ℤ → R)) (e ⟨i.val, hi⟩)) j).symm
  · have hi' : ¬(σ.symm i).val < Fintype.card (Fin n) - 1 := by simp [σ, Fintype.card_fin, hi]
    simp only [submatrix_apply, augRowMat, of_apply, id_eq, hi', ↓reduceDIte, Function.comp_apply,
      e', appendRowEmb_apply, hi, σ.apply_symm_apply]
    exact (congrFun (Fin.snoc_last (α := fun _ ↦ Fin n → R) a (A.map (Int.cast : ℤ → R))) j).symm

theorem abs_dotProduct_le_maxFullColMinor_snoc {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {u : Fin n → ℤ} (hu : u ∈ A.normalizedRayGens) (a : Fin n → ℤ) :
    |a ⬝ᵥ u| ≤ (Matrix.of (Fin.snoc A a)).maxFullColMinor := by
  obtain ⟨-, e', ε, hε, -, hlap⟩ := exists_sign_det_snoc_eq_dotProduct_mem_normalizedRayGens hu
  have hId := hlap (R := ℤ) a
  simp only [Int.cast_id, show A.map (Int.cast : ℤ → ℤ) = A from rfl] at hId
  rw [hId, abs_mul, (by rcases hε with rfl | rfl <;> rfl : |ε| = 1), one_mul]
  exact (Matrix.of (Fin.snoc A a)).abs_det_submatrix_le_maxFullColMinor e'
end ScaleAndNormalize
end PrimitiveAndNormalizedRays
end Matrix

namespace Optimization
open scoped Matrix
variable {n : Type*}

/-- The standard integer lattice `ℤ^n ⊆ ℝ^n` as an additive subgroup of `n → ℝ`. -/
def intLatticeReal (n : Type*) : AddSubgroup (n → ℝ) := ((Int.castAddHom ℝ).compLeft n).range

lemma intLatticeReal_def (n : Type*) :
    intLatticeReal n = ((Int.castAddHom ℝ).compLeft n).range := by rfl

@[simp] theorem coe_intLatticeReal (n : Type*) :
    (intLatticeReal n : Set (n → ℝ)) = intPoints n := by
  rw [intLatticeReal_def, intPoints_def]; rfl

@[simp, grind =] lemma mem_intLatticeReal_iff {x : n → ℝ} :
    x ∈ intLatticeReal n ↔ x ∈ intPoints n := by rw [← SetLike.mem_coe, coe_intLatticeReal]

/-- A vector `h : n → ℝ` is a Hilbert basis element of `(C, Λ)` if `h ∈ (C ∩ Λ) \ {0}` admits no
decomposition `h = z₁ + z₂` into two nonzero vectors `z₁, z₂ ∈ C ∩ Λ`. -/
def IsHilbertBasisElem (C : Set (n → ℝ)) (Λ : AddSubgroup (n → ℝ)) (h : n → ℝ) : Prop :=
  h ≠ 0 ∧ h ∈ C ∧ h ∈ Λ ∧ ∀ z₁ z₂ : n → ℝ,
    z₁ ∈ C → z₁ ∈ Λ → z₂ ∈ C → z₂ ∈ Λ → h = z₁ + z₂ → z₁ = 0 ∨ z₂ = 0

lemma isHilbertBasisElem_def (C : Set (n → ℝ)) (Λ : AddSubgroup (n → ℝ)) (h : n → ℝ) :
    IsHilbertBasisElem C Λ h = (h ≠ 0 ∧ h ∈ C ∧ h ∈ Λ ∧ ∀ z₁ z₂ : n → ℝ,
      z₁ ∈ C → z₁ ∈ Λ → z₂ ∈ C → z₂ ∈ Λ → h = z₁ + z₂ → z₁ = 0 ∨ z₂ = 0) := by rfl

@[simp, grind =] lemma isHilbertBasisElem_iff {C : Set (n → ℝ)} {Λ : AddSubgroup (n → ℝ)}
    {h : n → ℝ} : IsHilbertBasisElem C Λ h ↔ h ≠ 0 ∧ h ∈ C ∧ h ∈ Λ ∧ ∀ z₁ z₂ : n → ℝ,
      z₁ ∈ C → z₁ ∈ Λ → z₂ ∈ C → z₂ ∈ Λ → h = z₁ + z₂ → z₁ = 0 ∨ z₂ = 0 := by rfl

/-- The set of Hilbert basis elements of `(C, Λ)`. -/
def coneHilbertBasis (C : Set (n → ℝ)) (Λ : AddSubgroup (n → ℝ)) : Set (n → ℝ) :=
  {h | IsHilbertBasisElem C Λ h}

lemma coneHilbertBasis_def (C : Set (n → ℝ)) (Λ : AddSubgroup (n → ℝ)) :
    coneHilbertBasis C Λ = {h | IsHilbertBasisElem C Λ h} := by rfl

@[simp, grind =] lemma mem_coneHilbertBasis_iff {C : Set (n → ℝ)} {Λ : AddSubgroup (n → ℝ)}
    {h : n → ℝ} : h ∈ coneHilbertBasis C Λ ↔ IsHilbertBasisElem C Λ h := by rfl

theorem coneHilbertBasis_intLatticeReal (C : Set (n → ℝ)) :
    coneHilbertBasis C (intLatticeReal n) =
      (fun z : n → ℤ ↦ fun i ↦ (z i : ℝ)) '' Matrix.hilbertBasis C := by
  ext h; simp only [mem_coneHilbertBasis_iff, isHilbertBasisElem_iff, mem_intLatticeReal_iff,
    intPoints_def, Set.mem_range, Set.mem_image, Matrix.mem_hilbertBasis_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hh0, hhC, ⟨z, rfl⟩, hirr⟩
    refine ⟨z, ⟨fun hz ↦ hh0 (by subst hz; simp), hhC, fun u v hu hv hz ↦ ?_⟩, rfl⟩
    have hsum : ((Int.castAddHom ℝ).compLeft n) z =
        ((Int.castAddHom ℝ).compLeft n) u + ((Int.castAddHom ℝ).compLeft n) v := by rw [hz, map_add]
    rcases hirr _ _ hu ⟨u, rfl⟩ hv ⟨v, rfl⟩ hsum with h1 | h2 <;>
      [exact Or.inl (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h1 i));
       exact Or.inr (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h2 i))]
  · rintro ⟨z, ⟨hz0, hzC, hirr⟩, rfl⟩
    refine ⟨fun h0 ↦ hz0 (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h0 i)), hzC, ⟨z, rfl⟩, ?_⟩
    rintro _ _ huC ⟨u, rfl⟩ hvC ⟨v, rfl⟩ hsum
    rcases hirr u v huC hvC (funext fun i ↦ Int.cast_injective (α := ℝ)
      (by simpa [AddMonoidHom.compLeft_apply] using congrFun hsum i)) with rfl | rfl <;> simp

theorem coneHilbertBasis_map_addEquiv (e : (n → ℝ) ≃+ (n → ℝ)) (C : Set (n → ℝ))
    (Λ : AddSubgroup (n → ℝ)) :
    coneHilbertBasis (e '' C) (Λ.map e.toAddMonoidHom) = e '' coneHilbertBasis C Λ := by
  ext y; refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hxC, rfl⟩ := hy.2.1; obtain ⟨x', hx'Λ, hxx'⟩ := hy.2.2.1
    obtain rfl : x = x' := (e.injective hxx').symm
    refine ⟨x, ⟨by rintro rfl; exact hy.1 (map_zero e), hxC, hx'Λ,
      fun z₁ z₂ hz₁C hz₁Λ hz₂C hz₂Λ hsum ↦ ?_⟩, rfl⟩
    rcases hy.2.2.2 (e z₁) (e z₂) ⟨z₁, hz₁C, rfl⟩ ⟨z₁, hz₁Λ, rfl⟩ ⟨z₂, hz₂C, rfl⟩
      ⟨z₂, hz₂Λ, rfl⟩ (by rw [hsum, map_add]) with h | h <;>
      [exact Or.inl ((map_eq_zero_iff e e.injective).mp h);
       exact Or.inr ((map_eq_zero_iff e e.injective).mp h)]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun h0 ↦ hx.1 ((map_eq_zero_iff e e.injective).mp h0), ⟨x, hx.2.1, rfl⟩,
      ⟨x, hx.2.2.1, rfl⟩, ?_⟩
    rintro _ _ ⟨z₁, hz₁C, rfl⟩ ⟨z₁', hz₁Λ, h1⟩ ⟨z₂, hz₂C, rfl⟩ ⟨z₂', hz₂Λ, h2⟩ hsum
    obtain rfl : z₁ = z₁' := (e.injective h1).symm; obtain rfl : z₂ = z₂' := (e.injective h2).symm
    rcases hx.2.2.2 z₁ z₂ hz₁C hz₁Λ hz₂C hz₂Λ (e.injective (hsum.trans (map_add e z₁ z₂).symm))
      with rfl | rfl <;> simp

/-- Gordan's lemma and Hilbert-basis generation for `(A.map Int.cast).nonnegCone ∩ φ.range`. -/
theorem coneHilbertBasis_finite_and_closure_of_rat_lattice {m n k : Type*} [Finite m] [Fintype n]
    [Finite k] {A : Matrix m n ℤ}
    (hSal : ((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone : ConvexCone ℝ (n → ℝ)).Salient)
    {φ : (k → ℤ) →+ (n → ℝ)} (hφ_inj : Function.Injective φ)
    (hφ_rat : ∀ z : k → ℤ, ∀ i : n, ∃ q : ℚ, φ z i = (q : ℝ)) :
    (coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone φ.range).Finite ∧
      ∀ x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone, x ∈ φ.range → x ∈ AddSubmonoid.closure
        (coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone φ.range) := by
  let _ := Fintype.ofFinite k; classical
  let Q : Matrix n k ℚ := Matrix.of fun i j ↦ (hφ_rat (Pi.single j 1) i).choose
  have hQ (i : n) (j : k) : (Q i j : ℝ) = φ (Pi.single j 1) i :=
    ((hφ_rat (Pi.single j 1) i).choose_spec).symm
  have hφ_eq (z : k → ℤ) : φ z = (Q.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j ↦ (z j : ℝ) := by
    have hz : z = ∑ j : k, z j • Pi.single j (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    ext i; conv_lhs => rw [hz, map_sum]
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, hQ]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul]; simp [zsmul_eq_mul, mul_comm]
  let M : Matrix m k ℚ := A.map (Int.cast : ℤ → ℚ) * Q
  let D : m → ℕ := fun i ↦ ∏ j : k, (M i j).den
  let L : Matrix m k ℤ := Matrix.of fun i j ↦ (M i j).num * ↑(D i / (M i j).den)
  have hL_cast (i : m) (j : k) : (L i j : ℚ) = (D i : ℚ) * M i j := by
    have hden : ((M i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M i j).pos.ne'
    have hD : (D i : ℚ) = (M i j).den * ((D i / (M i j).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).symm
    simp only [L, Matrix.of_apply, Int.cast_mul, Int.cast_natCast]
    calc ((M i j).num : ℚ) * ↑(D i / (M i j).den)
        = (↑(M i j).den * ↑(D i / (M i j).den)) * ((M i j).num / (M i j).den) := by
            field_simp [hden]
      _ = (D i : ℚ) * M i j := by rw [← hD, Rat.num_div_den]
  let ℓ : m → ((k → ℤ) →+ ℤ) := fun i ↦ (LinearMap.proj i ∘ₗ L.mulVecLin).toAddMonoidHom
  have hℓ_iff (z : k → ℤ) :
      z ∈ AddMonoidHom.nonnegSubmonoid ℓ ↔ φ z ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    rw [AddMonoidHom.mem_nonnegSubmonoid_iff, Matrix.mem_nonnegCone_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    have hAQ : (A.map (Int.cast : ℤ → ℝ)) * Q.map (Rat.cast : ℚ → ℝ) =
        M.map (Rat.cast : ℚ → ℝ) := by ext r c; simp [M, Matrix.mul_apply]
    have hcalc : ((ℓ i z : ℤ) : ℝ) = (D i : ℝ) * ((A.map (Int.cast : ℤ → ℝ) *ᵥ φ z) i) := by
      have hMr : (M.map (Rat.cast : ℚ → ℝ) *ᵥ fun j ↦ (z j : ℝ)) i =
          (((M *ᵥ fun j ↦ (z j : ℚ)) i : ℚ) : ℝ) := by simp [Matrix.mulVec, dotProduct]
      rw [hφ_eq z, Matrix.mulVec_mulVec, hAQ, hMr]
      exact_mod_cast (show ((ℓ i z : ℤ) : ℚ) = (D i : ℚ) * ((M *ᵥ fun j ↦ (z j : ℚ)) i) by
        simp [ℓ, Matrix.mulVec, dotProduct, hL_cast, Finset.mul_sum, mul_assoc])
    have hDr : (0 : ℝ) < D i := Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ (M i j).pos)
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (hcalc ▸ Int.cast_nonneg h) hDr,
      fun h ↦ Int.cast_nonneg_iff.mp (hcalc.symm ▸ mul_nonneg hDr.le h)⟩
  let S := AddMonoidHom.nonnegSubmonoid ℓ
  have hinjS : ∀ {a b : S}, φ a.val = φ b.val → a = b := fun h ↦ Subtype.ext (hφ_inj h)
  have hzS : ∀ {z : S}, φ z.val = 0 → z = 0 := fun h ↦ hinjS (h.trans φ.map_zero.symm)
  let _ : Subsingleton (AddUnits S) :=
    (AddCommMonoid.subsingleton_addUnits_iff S).mpr fun x y hxy ↦ hinjS <| by
      have hsum0 : φ x.val + φ y.val = 0 := by
        rw [← map_add, show x.val + y.val = 0 from congrArg Subtype.val hxy, map_zero]
      by_contra hne
      exact hSal (φ x.val) ((hℓ_iff x.val).mp x.property) (fun h0 ↦ hne (h0.trans φ.map_zero.symm))
        ((eq_neg_of_add_eq_zero_right hsum0).symm ▸ (hℓ_iff y.val).mp y.property)
  have hHB_eq : coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone φ.range =
      (fun s : S ↦ φ s.val) '' (AffineAddMonoid.hilbertBasis S : Set S) := by
    ext h; simp only [mem_coneHilbertBasis_iff, isHilbertBasisElem_iff, Set.mem_image,
      Finset.mem_coe, AffineAddMonoid.mem_hilbertBasis_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨hh0, hhC, ⟨z, rfl⟩, hirr⟩
      refine ⟨⟨z, (hℓ_iff z).mpr hhC⟩, ⟨?_, fun a b hab ↦ ?_⟩, rfl⟩
      · rw [AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton]
        exact fun h0 ↦ hh0 (by rw [show z = 0 from congrArg Subtype.val h0, map_zero])
      · simp only [AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton]
        rcases hirr (φ a.val) (φ b.val) ((hℓ_iff a.val).mp a.property) ⟨a.val, rfl⟩
            ((hℓ_iff b.val).mp b.property)
          ⟨b.val, rfl⟩ (by rw [← map_add, show z = a.val + b.val from congrArg Subtype.val hab])
          with h0 | h0 <;> [exact Or.inl (hzS h0); exact Or.inr (hzS h0)]
    · rintro ⟨s, hs, rfl⟩
      have hs0 := (AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton s).not.mp hs.not_isAddUnit
      refine ⟨fun h0 ↦ hs0 (hzS h0), (hℓ_iff s.val).mp s.property, ⟨s.val, rfl⟩, ?_⟩
      rintro _ _ hz₁C ⟨z₁, rfl⟩ hz₂C ⟨z₂, rfl⟩ hsum
      rcases hs.isAddUnit_or_isAddUnit (hinjS (hsum.trans (map_add φ z₁ z₂).symm) :
        s = ⟨z₁, (hℓ_iff z₁).mpr hz₁C⟩ + ⟨z₂, (hℓ_iff z₂).mpr hz₂C⟩) with h1 | h2
      · rw [AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton] at h1
        exact Or.inl (by rw [show z₁ = 0 from congrArg Subtype.val h1, map_zero])
      · rw [AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton] at h2
        exact Or.inr (by rw [show z₂ = 0 from congrArg Subtype.val h2, map_zero])
  refine ⟨hHB_eq ▸ (AffineAddMonoid.hilbertBasis S).finite_toSet.image _, fun _ hxC ⟨z, hz⟩ ↦ by
    subst hz; let sz : S := ⟨z, (hℓ_iff z).mpr hxC⟩; let ψ : S →+ (n → ℝ) := φ.comp S.subtype
    rw [hHB_eq]; change ψ sz ∈ AddSubmonoid.closure (ψ '' (AffineAddMonoid.hilbertBasis S : Set S))
    rw [← AddMonoidHom.map_mclosure]
    exact ⟨sz, by rw [AffineAddMonoid.closure_hilbertBasis S]; trivial, rfl⟩⟩

theorem coneHilbertBasis_intLatticeReal_finite_and_closure {m : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hinj : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin) :
    (coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal n)).Finite ∧
      ∀ x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone, x ∈ intLatticeReal n → x ∈ AddSubmonoid.closure
        (coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal n)) :=
  coneHilbertBasis_finite_and_closure_of_rat_lattice
    (Matrix.salient_nonnegPointedCone_of_injective hinj)
    (fun _ _ huv ↦ funext fun j ↦ Int.cast_injective (α := ℝ) (congrFun huv j))
    fun z i ↦ ⟨z i, rfl⟩

/-- The generator height of `h : n → ℝ` with respect to `R ⊆ (n → ℝ)`. -/
noncomputable def genHeight (R : Set (n → ℝ)) (h : n → ℝ) : ℝ :=
  sInf {s : ℝ | ∃ (k : ℕ) (r : Fin k → n → ℝ) (w : Fin k → ℝ),
    (∀ i, r i ∈ R) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i • r i = h ∧ ∑ i, w i = s}

lemma genHeight_def (R : Set (n → ℝ)) (h : n → ℝ) : genHeight R h = sInf {s : ℝ |
    ∃ (k : ℕ) (r : Fin k → n → ℝ) (w : Fin k → ℝ),
      (∀ i, r i ∈ R) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i • r i = h ∧ ∑ i, w i = s} := by rfl

private lemma genHeight_bddBelow (R : Set (n → ℝ)) (h : n → ℝ) :
    BddBelow {s : ℝ | ∃ (k : ℕ) (r : Fin k → n → ℝ) (w : Fin k → ℝ),
      (∀ i, r i ∈ R) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i • r i = h ∧ ∑ i, w i = s} :=
  ⟨0, by rintro s ⟨_, _, w, -, hw, -, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ hw i⟩

theorem genHeight_nonneg (R : Set (n → ℝ)) (h : n → ℝ) : 0 ≤ genHeight R h := by
  rw [genHeight_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, w, _, hw, _, hsum⟩ ↦
    hsum ▸ Finset.sum_nonneg fun i _ ↦ hw i

@[simp] theorem genHeight_zero (R : Set (n → ℝ)) : genHeight R 0 = 0 :=
  le_antisymm (genHeight_def R 0 ▸ csInf_le (genHeight_bddBelow R 0)
    ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, by simp⟩)
    (genHeight_nonneg R 0)

theorem genHeight_le_of_comb {R : Set (n → ℝ)} {h : n → ℝ} {k : ℕ} {r : Fin k → n → ℝ}
    {w : Fin k → ℝ} (hr : ∀ i, r i ∈ R) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i • r i = h) :
    genHeight R h ≤ ∑ i, w i :=
  genHeight_def R h ▸ csInf_le (genHeight_bddBelow R h) ⟨k, r, w, hr, hw, hsum, rfl⟩

/-- When `R` is finite and `h ∈ PointedCone.hull ℝ R`, `genHeight R h` is attained. -/
theorem exists_nonneg_comb_eq_genHeight {R : Set (n → ℝ)} (hR : R.Finite) {h : n → ℝ}
    (hh : h ∈ PointedCone.hull ℝ R) : ∃ (k : ℕ) (r : Fin k → n → ℝ) (w : Fin k → ℝ),
      (∀ i, r i ∈ R) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i • r i = h ∧ ∑ i, w i = genHeight R h := by
  classical let F := hR.toFinset; let eqv : Fin F.card ≃ F := F.equivFin.symm
  let r : Fin F.card → n → ℝ := fun i ↦ (eqv i).val
  have hr_mem (i) : r i ∈ R := hR.mem_toFinset.mp (eqv i).property
  obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := PointedCone.mem_hull_set.mp hh
  let w₀ : Fin F.card → ℝ := fun i ↦ c (r i); have hw₀_nn (i) : 0 ≤ w₀ i := hc_nn (r i)
  have hw₀_sum : ∑ i, w₀ i • r i = h := by
    rw [← hc_sum, Finsupp.sum, Finset.sum_subset (fun y hy ↦ hR.mem_toFinset.mpr (hc_supp hy))
      fun y _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy], ← Finset.sum_attach F]
    exact Equiv.sum_comp eqv fun x : F ↦ c x.val • x.val
  let s₀ : ℝ := ∑ i, w₀ i
  let K : Set (Fin F.card → ℝ) := {w ∈ Set.Ici 0 | ∑ i, w i ≤ s₀ ∧ ∑ i, w i • r i = h}
  have hcs : Continuous (fun w : Fin F.card → ℝ ↦ ∑ i, w i) := by fun_prop
  have hcv : Continuous (fun w : Fin F.card → ℝ ↦ ∑ i, w i • r i) := by fun_prop
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Ici.inter ((isClosed_le hcs continuous_const).inter
      (isClosed_eq hcv continuous_const)))
    fun w (hw : w ∈ K) ↦ ⟨hw.1, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hw.1 j)
      (Finset.mem_univ i)).trans hw.2.1⟩
  obtain ⟨w_min, hw_minK, hmin⟩ := hK.exists_isMinOn ⟨w₀, hw₀_nn, le_rfl, hw₀_sum⟩ hcs.continuousOn
  refine ⟨F.card, r, w_min, hr_mem, hw_minK.1, hw_minK.2.2,
    le_antisymm ?_ (genHeight_le_of_comb hr_mem hw_minK.1 hw_minK.2.2)⟩
  rw [genHeight_def]; refine le_csInf ⟨s₀, F.card, r, w₀, hr_mem, hw₀_nn, hw₀_sum, rfl⟩ ?_
  rintro s ⟨m, g, u, hgR, hu_nn, hgu_h, rfl⟩
  let idx : Fin m → Fin F.card := fun j ↦ eqv.symm ⟨g j, hR.mem_toFinset.mpr (hgR j)⟩
  let w' : Fin F.card → ℝ := fun i ↦ ∑ j : Fin m with idx j = i, u j
  have hw'_nn : 0 ≤ w' := fun i ↦ Finset.sum_nonneg fun j _ ↦ hu_nn j
  have hw'_eq : ∑ i, w' i = ∑ j : Fin m, u j :=
    Finset.sum_fiberwise_of_maps_to (g := idx) (fun _ _ ↦ Finset.mem_univ _) u
  have hw'_sum : ∑ i, w' i • r i = h := (Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [← (Finset.mem_filter.mp hj).2]; simp [r, idx]).trans
    ((Finset.sum_fiberwise_of_maps_to (g := idx) (fun _ _ ↦ Finset.mem_univ _) _).trans hgu_h)
  by_cases hle : ∑ i, w' i ≤ s₀
  · exact (hmin ⟨hw'_nn, hle, hw'_sum⟩).trans hw'_eq.le
  · push Not at hle; linarith [show ∑ i, w_min i ≤ s₀ from hmin ⟨hw₀_nn, le_rfl, hw₀_sum⟩]

theorem mem_convexHull_insert_zero_iff_genHeight_le_one {R : Set (n → ℝ)} (hR : R.Finite)
    {h : n → ℝ} : h ∈ convexHull ℝ (insert 0 R) ↔ h ∈ PointedCone.hull ℝ R ∧ genHeight R h ≤ 1 := by
  refine ⟨fun hh ↦ ?_, fun ⟨hh_cone, hle1⟩ ↦ ?_⟩
  · rw [convexHull_eq] at hh; obtain ⟨ι, t, w, z, hw_nn, hw_sum1, hz_mem, hcm⟩ := hh; classical
    let tR := t.filter fun i ↦ z i ∈ R
    have hsum_R : ∑ i ∈ tR, w i • z i = h := by
      rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw_sum1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hit hnot ↦ ?_
      rcases hz_mem i hit with hz0 | hR_i
      · rw [hz0, smul_zero]
      · exact (hnot (Finset.mem_filter.mpr ⟨hit, hR_i⟩)).elim
    let eqv : Fin tR.card ≃ tR := tR.equivFin.symm
    have hcomb := genHeight_le_of_comb (r := fun j ↦ z (eqv j).val) (w := fun j ↦ w (eqv j).val)
      (fun j ↦ (Finset.mem_filter.mp (eqv j).property).2)
      (fun j ↦ hw_nn _ (Finset.mem_of_mem_filter _ (eqv j).property))
      ((Equiv.sum_comp eqv fun x : tR ↦ w x.val • z x.val).trans
        ((Finset.sum_attach tR _).trans hsum_R))
    have hsum_le : ∑ j : Fin tR.card, w (eqv j).val ≤ ∑ i ∈ t, w i := by
      rw [(Equiv.sum_comp eqv fun x : tR ↦ w x.val).trans (Finset.sum_attach tR w)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ hw_nn i hi
    exact ⟨hsum_R ▸ Submodule.sum_mem (PointedCone.hull ℝ R) fun i hi ↦
      (PointedCone.hull ℝ R).smul_mem (hw_nn i (Finset.mem_of_mem_filter i hi))
        (PointedCone.subset_hull (Finset.mem_filter.mp hi).2),
      hcomb.trans (hsum_le.trans_eq hw_sum1)⟩
  · obtain ⟨k, r, w, hrR, hw_nn, hsum_r, _⟩ := exists_nonneg_comb_eq_genHeight hR hh_cone
    let w' : Fin (k + 1) → ℝ := Fin.snoc w (1 - ∑ i, w i)
    let z' : Fin (k + 1) → n → ℝ := Fin.snoc r 0
    have hw'_sum1 : ∑ i : Fin (k + 1), w' i = 1 := by rw [Fin.sum_univ_castSucc]; simp [w']
    have hcm : Finset.univ.centerMass w' z' = h := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw'_sum1, Fin.sum_univ_castSucc]; simp [w', z', hsum_r]
    exact hcm ▸ Finset.centerMass_mem_convexHull Finset.univ
      (fun i _ ↦ Fin.lastCases (by simp [w']; linarith) (fun j ↦ by simp [w', hw_nn j]) i)
      (by linarith) fun i _ ↦ Fin.lastCases (by simp [z']) (fun j ↦ by simp [z', hrR j]) i

theorem genHeight_le_one_iff_mem_convexHull_insert_zero {R : Set (n → ℝ)} (hR : R.Finite)
    {h : n → ℝ} (hh : h ∈ PointedCone.hull ℝ R) :
    genHeight R h ≤ 1 ↔ h ∈ convexHull ℝ (insert 0 R) := by
  rw [mem_convexHull_insert_zero_iff_genHeight_le_one hR]; exact ⟨fun hle ↦ ⟨hh, hle⟩, And.right⟩

/-- The Hilbert basis height of `(C, Λ)` with respect to `R`. -/
noncomputable def hilbertBasisHeight (R C : Set (n → ℝ)) (Λ : AddSubgroup (n → ℝ)) : ℝ :=
  sSup (genHeight R '' coneHilbertBasis C Λ)

lemma hilbertBasisHeight_def (R C : Set (n → ℝ)) (Λ : AddSubgroup (n → ℝ)) :
    hilbertBasisHeight R C Λ = sSup (genHeight R '' coneHilbertBasis C Λ) := by rfl

theorem hilbertBasisHeight_nonneg (R C : Set (n → ℝ)) (Λ : AddSubgroup (n → ℝ)) :
    0 ≤ hilbertBasisHeight R C Λ :=
  hilbertBasisHeight_def R C Λ ▸
    Real.sSup_nonneg (by rintro _ ⟨h, -, rfl⟩; exact genHeight_nonneg R h)

theorem genHeight_le_hilbertBasisHeight (R : Set (n → ℝ)) {C : Set (n → ℝ)}
    {Λ : AddSubgroup (n → ℝ)} (hfin : (coneHilbertBasis C Λ).Finite)
    {h : n → ℝ} (hh : h ∈ coneHilbertBasis C Λ) : genHeight R h ≤ hilbertBasisHeight R C Λ :=
  le_csSup (hfin.image (genHeight R)).bddAbove ⟨h, hh, rfl⟩

theorem hilbertBasisHeight_le_iff (R : Set (n → ℝ)) {C : Set (n → ℝ)} {Λ : AddSubgroup (n → ℝ)}
    (hfin : (coneHilbertBasis C Λ).Finite) {B : ℝ} (hB : 0 ≤ B) :
    hilbertBasisHeight R C Λ ≤ B ↔ ∀ h ∈ coneHilbertBasis C Λ, genHeight R h ≤ B := by
  rw [hilbertBasisHeight_def]; rcases (coneHilbertBasis C Λ).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, hB]
  · rw [csSup_le_iff (hfin.image (genHeight R)).bddAbove (hne.image _)]
    exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- Predicate stating that `{x | 0 ≤ A *ᵥ x}` satisfies the Strong Hilbert Basis Conjecture
property (Henk–Kuhlmann–Weismantel, *SIAM J. Discrete Math.* 36(3), 1895–1911, 2022). -/
def ConeSatisfiesSHC {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : Prop :=
  ∀ h ∈ coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal n),
    h ∈ convexHull ℝ (insert 0 A.normalizedRayGensReal)

lemma coneSatisfiesSHC_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    ConeSatisfiesSHC A = (∀ h ∈ coneHilbertBasis
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal n),
        h ∈ convexHull ℝ (insert 0 A.normalizedRayGensReal)) := by rfl

@[simp, grind =] lemma coneSatisfiesSHC_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} : ConeSatisfiesSHC A ↔
      ∀ h ∈ coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal n),
        h ∈ convexHull ℝ (insert 0 A.normalizedRayGensReal) := by rfl

theorem coneSatisfiesSHC_iff_hilbertBasisHeight_le_one {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} (hinj : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin) :
    ConeSatisfiesSHC A ↔ hilbertBasisHeight A.normalizedRayGensReal
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal n) ≤ 1 := by
  have hfin := (coneHilbertBasis_intLatticeReal_finite_and_closure hinj).1
  rw [hilbertBasisHeight_le_iff A.normalizedRayGensReal hfin zero_le_one, coneSatisfiesSHC_iff]
  exact forall₂_congr fun h hh ↦ (genHeight_le_one_iff_mem_convexHull_insert_zero
    A.normalizedRayGensReal_finite ((A.hull_normalizedRayGensReal_eq hinj).symm ▸ hh.2.1)).symm

/-- **Strong Hilbert Basis Conjecture** (Henk–Kuhlmann–Weismantel, *SIAM J. Discrete Math.* 36(3),
1895–1911, 2022). -/
def StrongHilbertBasisConjecture : Prop := ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
  m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n → ConeSatisfiesSHC A

lemma strongHilbertBasisConjecture_def : StrongHilbertBasisConjecture =
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n → ConeSatisfiesSHC A) := by rfl

@[simp] lemma strongHilbertBasisConjecture_iff : StrongHilbertBasisConjecture ↔
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n → ConeSatisfiesSHC A := by rfl

/-- **Full-Dimensional Strong Hilbert Basis Conjecture** (Henk–Kuhlmann–Weismantel, *SIAM J.
Discrete Math.* 36(3), 1895–1911, 2022). -/
def FullDimStrongHilbertBasisConjecture : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n →
    ∀ h ∈ coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal (Fin n)),
      h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone →
        h ∈ convexHull ℝ (insert 0 A.normalizedRayGensReal)

lemma fullDimStrongHilbertBasisConjecture_def : FullDimStrongHilbertBasisConjecture =
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n →
      ∀ h ∈ coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal (Fin n)),
        h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone →
          h ∈ convexHull ℝ (insert 0 A.normalizedRayGensReal)) := by rfl

@[simp] lemma fullDimStrongHilbertBasisConjecture_iff : FullDimStrongHilbertBasisConjecture ↔
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n →
      ∀ h ∈ coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal (Fin n)),
        h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone →
          h ∈ convexHull ℝ (insert 0 A.normalizedRayGensReal) := by rfl

/-- **Weak Hilbert Basis Conjecture** (Henk–Kuhlmann–Weismantel, *SIAM J. Discrete Math.* 36(3),
1895–1911, 2022). -/
def WeakHilbertBasisConjecture : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n →
    ∀ a : Fin n → ℤ,
      (fun j ↦ -(a j : ℝ)) ∈
        PointedCone.dual (dotProductBilin ℝ ℝ) (A.map (Int.cast : ℤ → ℝ)).nonnegCone →
      ∀ h ∈ coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal (Fin n)),
        -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤ ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ)

lemma weakHilbertBasisConjecture_def : WeakHilbertBasisConjecture =
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n →
      ∀ a : Fin n → ℤ,
        (fun j ↦ -(a j : ℝ)) ∈
          PointedCone.dual (dotProductBilin ℝ ℝ) (A.map (Int.cast : ℤ → ℝ)).nonnegCone →
        ∀ h ∈ coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal (Fin n)),
          -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤ ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ)) := by
  rfl

@[simp] lemma weakHilbertBasisConjecture_iff : WeakHilbertBasisConjecture ↔
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n →
      ∀ a : Fin n → ℤ,
        (fun j ↦ -(a j : ℝ)) ∈
          PointedCone.dual (dotProductBilin ℝ ℝ) (A.map (Int.cast : ℤ → ℝ)).nonnegCone →
        ∀ h ∈ coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (intLatticeReal (Fin n)),
          -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤ ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) := by
  rfl

theorem StrongHilbertBasisConjecture.fullDim (hSHC : StrongHilbertBasisConjecture) :
    FullDimStrongHilbertBasisConjecture := fun m n A hmn hr h hh _ ↦ hSHC m n A hmn hr h hh

/-- `StrongHilbertBasisConjecture` implies `WeakHilbertBasisConjecture` via Laplace expansion. -/
theorem StrongHilbertBasisConjecture.weak (hSHC : StrongHilbertBasisConjecture) :
    WeakHilbertBasisConjecture := fun m n A hmn hr a _ h hh ↦ by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ -((fun j ↦ (a j : ℝ)) ⬝ᵥ x)
      map_add' := fun x y ↦ by simp [dotProduct_add, neg_add_rev]; ring
      map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] }
  refine convexHull_min (s := insert 0 A.normalizedRayGensReal)
    (t := {x | φ x ≤ ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ)}) ?_
    ((convex_Iic _).linear_preimage φ) (hSHC m n A hmn hr h hh)
  rintro x (rfl | ⟨u, hu, rfl⟩)
  · simp [φ, Int.cast_nonneg (Matrix.of (Fin.snoc A a)).maxFullColMinor_nonneg]
  · change -((fun j ↦ (a j : ℝ)) ⬝ᵥ fun j ↦ (u j : ℝ)) ≤ _
    rw [show ((fun j ↦ (a j : ℝ)) ⬝ᵥ fun j ↦ (u j : ℝ)) = ((a ⬝ᵥ u : ℤ) : ℝ) by simp [dotProduct]]
    exact (neg_le_abs _).trans ((Int.cast_abs (R := ℝ)).symm ▸
      Int.cast_le.mpr (Matrix.abs_dotProduct_le_maxFullColMinor_snoc hu a))

/-- Benchmark theorem: the identity matrix `1 : Matrix (Fin n) (Fin n) ℤ` unconditionally
satisfies `ConeSatisfiesSHC`. -/
theorem coneSatisfiesSHC_one (n : ℕ) : ConeSatisfiesSHC (1 : Matrix (Fin n) (Fin n) ℤ) := by
  let I : Matrix (Fin n) (Fin n) ℤ := 1
  have hI : I.map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases h : i = j <;> simp [I, Matrix.one_apply, h]
  rintro h ⟨hh0, hhC, hhΛ, hirr⟩; obtain ⟨z, rfl⟩ := (mem_intLatticeReal_iff.mp hhΛ)
  have hz_nn (j) : 0 ≤ z j := by
    rw [Matrix.mem_nonnegCone_iff] at hhC
    have hj := hhC j
    rw [hI, Matrix.one_mulVec] at hj
    exact Int.cast_nonneg_iff.mp hj
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, z i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hh0 (by ext j; simp [hall j])
  let e₀ : Fin n → ℤ := Pi.single i₀ 1; let zr : Fin n → ℤ := z - e₀
  have hC_nn (w : Fin n → ℤ) (hw : ∀ j, 0 ≤ w j) :
      ((Int.castAddHom ℝ).compLeft (Fin n)) w ∈ (I.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec, Pi.le_def]
    exact fun j ↦ Int.cast_nonneg (hw j)
  have he₀_C := hC_nn e₀ fun j ↦ by by_cases hj : j = i₀ <;> simp [e₀, hj]
  have hzr_C := hC_nn zr fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simp [zr, e₀]; have := hz_nn j; omega
    · simp [zr, e₀, hj, hz_nn j]
  have he₀_ne : ((Int.castAddHom ℝ).compLeft (Fin n)) e₀ ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i₀; simp [e₀] at this
  obtain rfl : z = e₀ := sub_eq_zero.mp <| funext fun j ↦ Int.cast_eq_zero.mp <|
    congrFun ((hirr _ _ he₀_C ⟨e₀, rfl⟩ hzr_C ⟨zr, rfl⟩
      (by rw [← map_add, add_sub_cancel])).resolve_left he₀_ne) j
  have he₀_prim : TauCeti.IsPrimitive e₀ :=
    TauCeti.isPrimitive_def.mpr ⟨LinearMap.proj i₀, by simp [e₀]⟩
  have he₀_C' : (fun j ↦ (e₀ j : ℝ)) ∈ (I.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
    rw [Matrix.mem_nonnegPointedCone_iff, hI, Matrix.one_mulVec]
    intro j; by_cases hj : j = i₀ <;> simp [e₀, hj]
  have he₀_ne' : (fun j ↦ (e₀ j : ℝ)) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i₀; simp [e₀] at this
  have he₀_ext :
      (I.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen (fun j ↦ (e₀ j : ℝ)) := by
    rw [PointedCone.isExtremalRayGen_iff]
    refine ⟨he₀_ne', (Submodule.span_singleton_le_iff_mem _ _).mpr he₀_C', ?_⟩
    intro x y a hx hy ha hxy
    obtain ⟨t, -, htv⟩ := PointedCone.mem_hull_singleton.mp hxy
    have hx_nn : 0 ≤ x := by
      rw [Matrix.mem_nonnegPointedCone_iff, hI, Matrix.one_mulVec] at hx; exact hx
    have hy_nn : 0 ≤ y := by
      rw [Matrix.mem_nonnegPointedCone_iff, hI, Matrix.one_mulVec] at hy; exact hy
    refine PointedCone.mem_hull_singleton.mpr ⟨x i₀, hx_nn i₀, funext fun j ↦ ?_⟩
    by_cases hj : j = i₀
    · subst hj; simp [e₀]
    · have hxy_j : a * x j + y j = 0 := by simpa [e₀, hj] using (congrFun htv j).symm
      have hyj : 0 ≤ y j := hy_nn j
      have hax0 : a * x j = 0 := le_antisymm (by linarith) (mul_nonneg ha.le (hx_nn j))
      simp [e₀, hj, (mul_eq_zero.mp hax0).resolve_left ha.ne']
  have he₀_ray : e₀ ∈ I.primitiveRayGens := ⟨he₀_prim, he₀_ext⟩
  have hmax1 : I.maxFullColMinor ≤ 1 := by
    classical
    rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
    refine ⟨zero_le_one, fun e _ ↦ ?_⟩
    let π := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
    rw [show I.submatrix e id = (1 : Matrix (Fin n) (Fin n) ℤ).submatrix π id from rfl,
      Matrix.det_permute π, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hs1 : I.rayScaleFactor e₀ = 1 := by
    have := Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens he₀_ray
    have hs_le : (I.rayScaleFactor e₀ : ℤ) ≤ 1 := by
      have hb := (Matrix.mulVec_mem_normalizedRayGens_bounds ⟨e₀, he₀_ray, rfl⟩ i₀).2.1.trans hmax1
      have hmul : (I *ᵥ ((I.rayScaleFactor e₀ : ℤ) • e₀)) i₀ = (I.rayScaleFactor e₀ : ℤ) := by
        simp [I, e₀, Matrix.one_mulVec]
      rwa [hmul] at hb
    omega
  change (1 : Matrix (Fin n) (Fin n) ℤ).rayScaleFactor e₀ = 1 at hs1
  exact subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
    ⟨e₀, ⟨e₀, he₀_ray, by simp [hs1]⟩, rfl⟩)
end Optimization
