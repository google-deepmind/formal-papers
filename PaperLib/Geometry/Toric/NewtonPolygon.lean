module

public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.Geometry.Toric.PlanarFan
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Planar Toric Newton Polygons, Circumscribing Polygons, and Anticanonical Perimeter Formula

Two-dimensional Laurent polynomial supports, Newton polygons, smooth cyclic fan supporting lines,
circumscribing polygon vertices, extreme support points, lattice segment distance, and the
two-chart inclusion-exclusion anticanonical perimeter identity.

Built directly on Mathlib's `AddMonoidAlgebra R (Fin 2 → ℤ)`, `convexHull ℝ`,
`Polygon.ncard_latticePoints_segment`, and `TauCeti.Toric.planarCyclicFan`.

## Main declarations

- **2D lattice pairing, rotation, and lattice segment distance**:
  `planarDot`, `planarPerp`, `planarDot_planarPerp_self`, `finTwoDet_eq_planarDot_planarPerp`,
  `latticeSegmentDist`, `latticeSegmentDist_eq_zero_iff`, `latticeSegmentDist_symm`,
  `latticeSegmentDist_eq_ncard_sub_one`, `latticeSegmentDist_eq_ite_interior_card`,
  `latticeSegmentDist_zsmul_of_isPrimitive`.
- **Laurent polynomial supports and Newton polygons**:
  `laurentSupport`, `laurentMonomialShift`, `laurentSupport_laurentMonomialShift`,
  `newtonPolygonHull`, `newtonPolygonHull_translate`, `newtonPolygonHull_laurentMonomialShift`.
- **Supporting lines, circumscribing vertices, and extreme points**:
  `toricSupportMin`, `toricSupportMin_le`, `exists_mem_planarDot_eq_toricSupportMin`,
  `supportingLineSet`, `supportingLineSupport`, `supportingLineInter`,
  `circumscribingVertex`, `circumscribingVertex_unique`,
  `circumscribingVertex_sub_eq_latticeSegmentDist_zsmul_planarPerp`,
  `edgeExtremeMinus`, `edgeExtremePlus`.
- **Two-chart inclusion-exclusion and anticanonical perimeter formula**:
  `cyclicCircumscribingVertex`, `cyclicEdgeDist`, `chartShiftedSupport`,
  `chartShiftedSupport_mem_dualCone`, `chartIntersectionDegCurr`, `chartIntersectionDegPrev`,
  `chartIntersectionDegOverlap`, `toricDivisorInterDeg`, `toricDivisorInterDeg_eq_edgeDist`,
  `toricAnticanonicalDeg`, `toricAnticanonicalDeg_eq_sum_edgeDist`,
  `sum_edgeDist_zsmul_rays_eq_zero`, `pos_toricAnticanonicalDeg_of_nontrivial_support`.

## References

* Alessio Cela, Carl Lian, *A Brill-Noether Theorem for (toric) surfaces*, arXiv:2503.18905
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace TauCeti.Toric

/-! ### 1. Planar Lattice Pairing, Quarter-Turn Rotation, and Lattice Segment Distance -/

section PlanarLatticeDist
/-- The standard bilinear pairing $\langle m, n \rangle = m_0 n_0 + m_1 n_1$ between
$M = \mathbb{Z}^2$ and $N = \mathbb{Z}^2$. -/
def planarDot (m n : Fin 2 → ℤ) : ℤ := m 0 * n 0 + m 1 * n 1

theorem planarDot_def (m n : Fin 2 → ℤ) : planarDot m n = m 0 * n 0 + m 1 * n 1 := (rfl)

@[simp, grind =] theorem planarDot_vecCons (a b c d : ℤ) :
    planarDot ![a, b] ![c, d] = a * c + b * d := (rfl)

@[grind =] theorem planarDot_comm (m n : Fin 2 → ℤ) : planarDot m n = planarDot n m := by
  rw [planarDot_def, planarDot_def]; ring

@[simp] theorem planarDot_zero_left (n : Fin 2 → ℤ) : planarDot 0 n = 0 := by simp [planarDot_def]

@[simp] theorem planarDot_zero_right (m : Fin 2 → ℤ) : planarDot m 0 = 0 := by simp [planarDot_def]

@[simp] theorem planarDot_add_left (m₁ m₂ n : Fin 2 → ℤ) :
    planarDot (m₁ + m₂) n = planarDot m₁ n + planarDot m₂ n := by
  simp only [planarDot_def, Pi.add_apply]; ring

@[simp] theorem planarDot_add_right (m n₁ n₂ : Fin 2 → ℤ) :
    planarDot m (n₁ + n₂) = planarDot m n₁ + planarDot m n₂ := by
  simp only [planarDot_def, Pi.add_apply]; ring

@[simp] theorem planarDot_sub_left (m₁ m₂ n : Fin 2 → ℤ) :
    planarDot (m₁ - m₂) n = planarDot m₁ n - planarDot m₂ n := by
  simp only [planarDot_def, Pi.sub_apply]; ring

@[simp] theorem planarDot_sub_right (m n₁ n₂ : Fin 2 → ℤ) :
    planarDot m (n₁ - n₂) = planarDot m n₁ - planarDot m n₂ := by
  simp only [planarDot_def, Pi.sub_apply]; ring

@[simp] theorem planarDot_neg_left (m n : Fin 2 → ℤ) : planarDot (-m) n = -planarDot m n := by
  simp only [planarDot_def, Pi.neg_apply]; ring

@[simp] theorem planarDot_neg_right (m n : Fin 2 → ℤ) : planarDot m (-n) = -planarDot m n := by
  simp only [planarDot_def, Pi.neg_apply]; ring

theorem planarDot_smul_left (c : ℤ) (m n : Fin 2 → ℤ) :
    planarDot (c • m) n = c * planarDot m n := by
  simp only [planarDot_def, Pi.smul_apply, smul_eq_mul]; ring

theorem planarDot_smul_right (c : ℤ) (m n : Fin 2 → ℤ) :
    planarDot m (c • n) = c * planarDot m n := by
  simp only [planarDot_def, Pi.smul_apply, smul_eq_mul]; ring

/-- The quarter-turn rotation $n^\perp = (-n_1, n_0)$ on $\mathbb{Z}^2$, satisfying
$\langle n^\perp, n \rangle = 0$ and $\langle n^\perp, v \rangle = \det(n, v)$. -/
def planarPerp (n : Fin 2 → ℤ) : Fin 2 → ℤ := ![-n 1, n 0]

theorem planarPerp_def (n : Fin 2 → ℤ) : planarPerp n = ![-n 1, n 0] := (rfl)

@[simp, grind =] theorem planarPerp_zero_coord (n : Fin 2 → ℤ) : planarPerp n 0 = -n 1 := (rfl)

@[simp, grind =] theorem planarPerp_one_coord (n : Fin 2 → ℤ) : planarPerp n 1 = n 0 := (rfl)

@[simp] theorem planarPerp_zero : planarPerp 0 = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem planarPerp_add (u v : Fin 2 → ℤ) :
    planarPerp (u + v) = planarPerp u + planarPerp v := by
  ext i; fin_cases i <;> simp [planarPerp_def]; ring

@[simp] theorem planarPerp_sub (u v : Fin 2 → ℤ) :
    planarPerp (u - v) = planarPerp u - planarPerp v := by
  ext i; fin_cases i <;> simp [planarPerp_def]; ring

@[simp] theorem planarPerp_neg (u : Fin 2 → ℤ) : planarPerp (-u) = -planarPerp u := by
  ext i; fin_cases i <;> simp [planarPerp_def]

theorem planarPerp_smul (c : ℤ) (u : Fin 2 → ℤ) : planarPerp (c • u) = c • planarPerp u := by
  ext i; fin_cases i <;> simp [planarPerp_def]

/-- `planarPerp` is injective on `Fin 2 → ℤ`. -/
theorem planarPerp_injective : Function.Injective planarPerp := by
  intro u v h; ext i; fin_cases i
  · exact congrFun h 1
  · have h0 := congrFun h 0; simp only [planarPerp_zero_coord] at h0; change u 1 = v 1; omega

@[simp] theorem planarDot_planarPerp_self (n : Fin 2 → ℤ) : planarDot (planarPerp n) n = 0 := by
  simp only [planarDot_def, planarPerp_zero_coord, planarPerp_one_coord]; ring

/-- Relating `finTwoDet` and `planarDot` via `planarPerp`: `⟨u^\perp, v⟩ = det(u, v)`. -/
theorem planarDot_planarPerp_left (u v : Fin 2 → ℤ) :
    planarDot (planarPerp u) v = finTwoDet u v := by
  simp only [planarDot_def, planarPerp_zero_coord, planarPerp_one_coord, finTwoDet_apply]; ring

/-- Dual form: `det(u, v) = ⟨u^\perp, v⟩`. -/
theorem finTwoDet_eq_planarDot_planarPerp (u v : Fin 2 → ℤ) :
    finTwoDet u v = planarDot (planarPerp u) v := (planarDot_planarPerp_left u v).symm

/-- `planarPerp` preserves primitivity in `ℤ²`. -/
theorem isPrimitive_planarPerp_iff {n : Fin 2 → ℤ} :
    IsPrimitive (planarPerp n) ↔ IsPrimitive n := by
  rw [isPrimitive_def, isPrimitive_def]; constructor
  · rintro ⟨f, hf⟩
    refine ⟨{ toFun := fun x ↦ f (planarPerp x)
              map_add' := fun x y ↦ by rw [planarPerp_add, map_add]
              map_smul' := fun c x ↦ by rw [planarPerp_smul, map_smul]; rfl }, hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨{ toFun := fun x ↦ f ![(x 1), -(x 0)]
              map_add' := fun x y ↦ by
                have heq : (![x 1 + y 1, -(x 0 + y 0)] : Fin 2 → ℤ) =
                    ![x 1, -x 0] + ![y 1, -y 0] := by ext i; fin_cases i <;> simp; ring
                simpa only [Pi.add_apply, heq] using map_add f _ _
              map_smul' := fun c x ↦ by
                have heq : (![c * x 1, -(c * x 0)] : Fin 2 → ℤ) = c • ![x 1, -x 0] := by
                  ext i; fin_cases i <;> simp [mul_neg]
                simpa only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, heq] using
                  map_smul f c _ }, ?_⟩
    have hinv : (![planarPerp n 1, -planarPerp n 0] : Fin 2 → ℤ) = n := by
      ext i; fin_cases i <;> simp
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, hinv] using hf

/-- A vector in `ℤ²` is primitive iff `Int.gcd (v 0) (v 1) = 1`. -/
theorem isPrimitive_iff_gcd_eq_one (v : Fin 2 → ℤ) : IsPrimitive v ↔ Int.gcd (v 0) (v 1) = 1 := by
  rw [isPrimitive_def]; constructor
  · rintro ⟨f, hf⟩; set g : ℕ := Int.gcd (v 0) (v 1)
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    have hfv : f v = v 0 * f (Pi.single 0 1) + v 1 * f (Pi.single 1 1) := by
      conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hdvd : (g : ℤ) ∣ 1 := by
      rw [← hf, hfv]; exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    exact Nat.dvd_one.mp (by exact_mod_cast hdvd)
  · intro hg
    refine ⟨{ toFun := fun x ↦ x 0 * Int.gcdA (v 0) (v 1) + x 1 * Int.gcdB (v 0) (v 1)
              map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
              map_smul' := fun c x ↦ by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, ?_⟩
    have hbez := Int.gcd_eq_gcd_ab (v 0) (v 1); rw [hg, Nat.cast_one] at hbez; exact hbez.symm

/-- The lattice segment distance $\delta(m, m') = \gcd(m'_0 - m_0, m'_1 - m_1)$ between two lattice
points $m, m' \in \mathbb{Z}^2$, equal to $0$ when $m = m'$ and one more than the number of
interior lattice points on the segment $[m, m']$ otherwise. -/
def latticeSegmentDist (m m' : Fin 2 → ℤ) : ℕ := Int.gcd (m' 0 - m 0) (m' 1 - m 1)

theorem latticeSegmentDist_def (m m' : Fin 2 → ℤ) :
    latticeSegmentDist m m' = Int.gcd (m' 0 - m 0) (m' 1 - m 1) := (rfl)

@[simp] theorem latticeSegmentDist_self (m : Fin 2 → ℤ) : latticeSegmentDist m m = 0 := by
  simp [latticeSegmentDist_def]

@[simp, grind =] theorem latticeSegmentDist_eq_zero_iff {m m' : Fin 2 → ℤ} :
    latticeSegmentDist m m' = 0 ↔ m = m' := by
  rw [latticeSegmentDist_def, Int.gcd_eq_zero_iff]; constructor
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> [change m 0 = m' 0; change m 1 = m' 1] <;> omega
  · rintro rfl; simp

/-- `latticeSegmentDist` is symmetric in its two endpoints. -/
theorem latticeSegmentDist_symm (m m' : Fin 2 → ℤ) :
    latticeSegmentDist m m' = latticeSegmentDist m' m := by
  rw [latticeSegmentDist_def, latticeSegmentDist_def, Int.gcd, Int.gcd,
    ← Int.natAbs_neg (m' 0 - m 0), ← Int.natAbs_neg (m' 1 - m 1), neg_sub, neg_sub]

/-- `latticeSegmentDist` is invariant under simultaneous lattice translation. -/
@[simp] theorem latticeSegmentDist_add_right (m m' t : Fin 2 → ℤ) :
    latticeSegmentDist (m + t) (m' + t) = latticeSegmentDist m m' := by
  simp only [latticeSegmentDist_def, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Bridge to Layer 3 Pick's theorem segment count (`Polygon.ncard_latticePoints_segment`):
`latticeSegmentDist m m'` equals one less than the number of lattice points on the closed segment
between `m` and `m'`. -/
theorem latticeSegmentDist_eq_ncard_sub_one (m m' : Fin 2 → ℤ) :
    latticeSegmentDist m m' =
      (Polygon.latticePoints (segment ℝ (AlgebraicGeometry.intToEuclidean 2 m)
        (AlgebraicGeometry.intToEuclidean 2 m'))).ncard - 1 := by
  rw [Polygon.ncard_latticePoints_segment, latticeSegmentDist_def, Nat.add_sub_cancel]

/-- Exact source-definition equivalence: `latticeSegmentDist m m'` equals `0` if `m = m'`, and
equals `1 +` the number of interior lattice points strictly between `m` and `m'` otherwise. -/
theorem latticeSegmentDist_eq_ite_interior_card (m m' : Fin 2 → ℤ) :
    latticeSegmentDist m m' =
      if m = m' then 0
      else (Polygon.latticePoints (openSegment ℝ (AlgebraicGeometry.intToEuclidean 2 m)
        (AlgebraicGeometry.intToEuclidean 2 m'))).ncard + 1 := by
  split_ifs with heq
  · subst heq; simp
  · have hclosed := Polygon.ncard_latticePoints_segment m m'
    have hinj : Function.Injective (AlgebraicGeometry.intToEuclidean 2) := fun a b hab ↦ by
      ext i; have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) hab
      simp only [AlgebraicGeometry.intToEuclidean_apply] at hi; exact_mod_cast hi
    have hsplit : Polygon.latticePoints (segment ℝ (AlgebraicGeometry.intToEuclidean 2 m)
          (AlgebraicGeometry.intToEuclidean 2 m')) =
        Polygon.latticePoints (openSegment ℝ (AlgebraicGeometry.intToEuclidean 2 m)
          (AlgebraicGeometry.intToEuclidean 2 m')) ∪ {m, m'} := by
      ext z; simp only [Polygon.mem_latticePoints, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, ← insert_endpoints_openSegment, hinj.eq_iff]; tauto
    have hdisj : Disjoint (Polygon.latticePoints (openSegment ℝ
          (AlgebraicGeometry.intToEuclidean 2 m) (AlgebraicGeometry.intToEuclidean 2 m')))
        ({m, m'} : Set (Fin 2 → ℤ)) := by
      rw [Set.disjoint_iff]; rintro z ⟨hz, rfl | rfl⟩
      · rw [Polygon.mem_latticePoints, left_mem_openSegment_iff] at hz; exact hinj.ne heq hz
      · rw [Polygon.mem_latticePoints, right_mem_openSegment_iff] at hz; exact hinj.ne heq hz
    have hfin_seg : (Polygon.latticePoints (segment ℝ (AlgebraicGeometry.intToEuclidean 2 m)
        (AlgebraicGeometry.intToEuclidean 2 m'))).Finite := by
      refine Polygon.finite_latticePoints_of_isBounded ?_; rw [← convexHull_pair]
      exact ((Set.toFinite _).isCompact_convexHull ℝ).isBounded
    have hfin_open : (Polygon.latticePoints (openSegment ℝ (AlgebraicGeometry.intToEuclidean 2 m)
        (AlgebraicGeometry.intToEuclidean 2 m'))).Finite :=
      hfin_seg.subset fun z hz ↦ by
        rw [Polygon.mem_latticePoints] at hz ⊢; exact openSegment_subset_segment ℝ _ _ hz
    have hcard := Set.ncard_union_eq hdisj hfin_open (Set.toFinite _)
    rw [← hsplit, hclosed, Set.ncard_pair heq] at hcard; rw [latticeSegmentDist_def]; omega

/-- Along a primitive lattice direction `v`, `latticeSegmentDist a (a + (k : ℤ) • v) = k`. -/
theorem latticeSegmentDist_zsmul_of_isPrimitive {a v : Fin 2 → ℤ} (hv : IsPrimitive v) (k : ℕ) :
    latticeSegmentDist a (a + (k : ℤ) • v) = k := by
  have hgcd : Int.gcd (v 0) (v 1) = 1 := (isPrimitive_iff_gcd_eq_one v).mp hv
  rw [latticeSegmentDist_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_sub_cancel_left]; rw [Int.gcd_mul_left, Int.natAbs_natCast, hgcd, mul_one]

/-- If `m' - m = (k : ℤ) • v` with `v` primitive, then `latticeSegmentDist m m' = k`. -/
theorem latticeSegmentDist_eq_of_sub_eq_zsmul {m m' v : Fin 2 → ℤ} {k : ℕ}
    (hv : IsPrimitive v) (hsub : m' - m = (k : ℤ) • v) : latticeSegmentDist m m' = k := by
  rw [show m' = m + (k : ℤ) • v by rw [← hsub, add_sub_cancel]]
  exact latticeSegmentDist_zsmul_of_isPrimitive hv k
end PlanarLatticeDist

/-! ### 2. Laurent Polynomial Supports and Newton Polygons -/

section LaurentAndNewton
/-- The finite exponent support $\mathcal{P}(F)^+ \subset M = \mathbb{Z}^2$ of a Laurent polynomial
$F \in R[M] = \mathrm{AddMonoidAlgebra}\; R\; (\mathrm{Fin}\; 2 \to \mathbb{Z})$. -/
def laurentSupport {R : Type*} [Semiring R] (F : AddMonoidAlgebra R (Fin 2 → ℤ)) :
    Finset (Fin 2 → ℤ) := F.coeff.support

theorem laurentSupport_def {R : Type*} [Semiring R] (F : AddMonoidAlgebra R (Fin 2 → ℤ)) :
    laurentSupport F = F.coeff.support := (rfl)

@[simp, grind =] theorem mem_laurentSupport_iff {R : Type*} [Semiring R]
    (F : AddMonoidAlgebra R (Fin 2 → ℤ)) (m : Fin 2 → ℤ) : m ∈ laurentSupport F ↔ F.coeff m ≠ 0 :=
  Finsupp.mem_support_iff

/-- Multiplication of a Laurent polynomial $F \in R[M]$ by the character unit $\chi^t$
($t \in \mathbb{Z}^2$). -/
noncomputable def laurentMonomialShift {R : Type*} [Semiring R] (t : Fin 2 → ℤ)
    (F : AddMonoidAlgebra R (Fin 2 → ℤ)) : AddMonoidAlgebra R (Fin 2 → ℤ) :=
  AddMonoidAlgebra.single t (1 : R) * F

theorem laurentMonomialShift_def {R : Type*} [Semiring R] (t : Fin 2 → ℤ)
    (F : AddMonoidAlgebra R (Fin 2 → ℤ)) :
    laurentMonomialShift t F = AddMonoidAlgebra.single t (1 : R) * F := (rfl)

@[simp] theorem laurentMonomialShift_apply {R : Type*} [Semiring R] (t : Fin 2 → ℤ)
    (F : AddMonoidAlgebra R (Fin 2 → ℤ)) (m : Fin 2 → ℤ) :
    (laurentMonomialShift t F).coeff m = F.coeff (m - t) := by
  classical
  rw [laurentMonomialShift_def, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m - t) (fun m' _ ↦
    ⟨fun h ↦ by rw [← h, add_sub_cancel_left], fun h ↦ by subst h; exact add_sub_cancel t m⟩),
    one_mul]

/-- Multiplying a Laurent polynomial $F$ by $\chi^t$ translates its support $\mathcal{P}(F)^+$ by
$t$. -/
theorem laurentSupport_laurentMonomialShift {R : Type*} [Semiring R] (t : Fin 2 → ℤ)
    (F : AddMonoidAlgebra R (Fin 2 → ℤ)) :
    laurentSupport (laurentMonomialShift t F) = (laurentSupport F).image (· + t) := by
  classical ext m; simp only [mem_laurentSupport_iff, laurentMonomialShift_apply, Finset.mem_image]
  exact ⟨fun hm ↦ ⟨m - t, hm, sub_add_cancel m t⟩,
    fun ⟨a, ha, h⟩ ↦ by subst h; simpa only [add_sub_cancel_right] using ha⟩

/-- The Newton polygon $\mathcal{P}(S) = \mathrm{conv}(i_2(S)) \subseteq \mathbb{R}^2$ of a finite
lattice support $S \subset \mathbb{Z}^2$. -/
def newtonPolygonHull (S : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℝ) :=
  convexHull ℝ ((intCastVec (d := 2)) '' (S : Set (Fin 2 → ℤ)))

theorem newtonPolygonHull_def (S : Finset (Fin 2 → ℤ)) :
    newtonPolygonHull S = convexHull ℝ ((intCastVec (d := 2)) '' (S : Set (Fin 2 → ℤ))) := (rfl)

theorem subset_newtonPolygonHull (S : Finset (Fin 2 → ℤ)) :
    (intCastVec (d := 2)) '' (S : Set (Fin 2 → ℤ)) ⊆ newtonPolygonHull S := subset_convexHull ℝ _

theorem convex_newtonPolygonHull (S : Finset (Fin 2 → ℤ)) : Convex ℝ (newtonPolygonHull S) :=
  convex_convexHull ℝ _

/-- Translating a finite support $S \subset \mathbb{Z}^2$ by $t \in \mathbb{Z}^2$ translates its
Newton polygon by `intCastVec t`. -/
theorem newtonPolygonHull_translate (S : Finset (Fin 2 → ℤ)) (t : Fin 2 → ℤ) :
    newtonPolygonHull (S.image (· + t)) = (fun x ↦ intCastVec t + x) '' newtonPolygonHull S := by
  classical rw [newtonPolygonHull_def, newtonPolygonHull_def]
  have himg : (intCastVec (d := 2)) '' ((S.image (· + t) : Finset _) : Set (Fin 2 → ℤ)) =
      (AffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (intCastVec t)).toAffineMap ''
        ((intCastVec (d := 2)) '' (S : Set (Fin 2 → ℤ))) := by
    rw [Finset.coe_image, Set.image_image, Set.image_image]
    exact Set.image_congr fun m _ ↦ by simp [map_add, add_comm]
  rw [himg, ← (AffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (intCastVec t)).toAffineMap.image_convexHull]
  rfl

/-- Well-definedness of the Newton polygon $\mathcal{P}(F)$ up to translation under multiplication
by a unit $\chi^t$. -/
theorem newtonPolygonHull_laurentMonomialShift {R : Type*} [Semiring R] (t : Fin 2 → ℤ)
    (F : AddMonoidAlgebra R (Fin 2 → ℤ)) :
    newtonPolygonHull (laurentSupport (laurentMonomialShift t F)) =
      (fun x ↦ intCastVec t + x) '' newtonPolygonHull (laurentSupport F) := by
  rw [laurentSupport_laurentMonomialShift, newtonPolygonHull_translate]
end LaurentAndNewton

/-! ### 3. Supporting Lines, Circumscribing Vertices, and Extreme Points -/

section SupportingLinesAndVertices
/-- Minimum value $\min_{m \in S} \langle m, n \rangle$ of the evaluation functional
$\mathrm{ev}_n$ over a nonempty finite lattice support $S \subset \mathbb{Z}^2$. -/
def toricSupportMin (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (n : Fin 2 → ℤ) : ℤ :=
  (S.image (fun m ↦ planarDot m n)).min' (hS.image _)

theorem toricSupportMin_def (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (n : Fin 2 → ℤ) :
    toricSupportMin S hS n = (S.image (fun m ↦ planarDot m n)).min' (hS.image _) := (rfl)

/-- Every point $m \in S$ satisfies
$\mathrm{toricSupportMin}(S, hS, n) \le \langle m, n \rangle$. -/
theorem toricSupportMin_le (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (n : Fin 2 → ℤ)
    {m : Fin 2 → ℤ} (hm : m ∈ S) : toricSupportMin S hS n ≤ planarDot m n :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)

/-- The minimum `toricSupportMin S hS n` is attained at some support point $m \in S$. -/
theorem exists_mem_planarDot_eq_toricSupportMin (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n : Fin 2 → ℤ) : ∃ m ∈ S, planarDot m n = toricSupportMin S hS n := by
  rcases Finset.mem_image.mp
    (Finset.min'_mem (S.image (fun m ↦ planarDot m n)) (hS.image _)) with ⟨m, hm, hval⟩
  exact ⟨m, hm, hval⟩

/-- Characterization of `toricSupportMin S hS n = c`: `c` is a lower bound on `S` and attained on
`S`. -/
theorem toricSupportMin_eq_iff (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (n : Fin 2 → ℤ) (c : ℤ) :
    toricSupportMin S hS n = c ↔
      (∀ m ∈ S, c ≤ planarDot m n) ∧ ∃ m ∈ S, planarDot m n = c := by
  refine ⟨fun h ↦ h ▸ ⟨fun m hm ↦ toricSupportMin_le S hS n hm,
    exists_mem_planarDot_eq_toricSupportMin S hS n⟩, fun ⟨hle, m, hm, h⟩ ↦ h ▸ le_antisymm
    (toricSupportMin_le S hS n hm) ?_⟩
  obtain ⟨m', hm', hm'eq⟩ := exists_mem_planarDot_eq_toricSupportMin S hS n; linarith [hle m' hm']

/-- Translation covariance of `toricSupportMin`. -/
theorem toricSupportMin_translate (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (t n : Fin 2 → ℤ) :
    toricSupportMin (S.image (· + t)) (hS.image _) n =
      toricSupportMin S hS n + planarDot t n := by
  apply le_antisymm
  · obtain ⟨m, hm, hval⟩ := exists_mem_planarDot_eq_toricSupportMin S hS n
    simpa only [planarDot_add_left, hval] using
      toricSupportMin_le (S.image (· + t)) (hS.image _) n (Finset.mem_image_of_mem _ hm)
  · obtain ⟨m', hm', hval⟩ := exists_mem_planarDot_eq_toricSupportMin (S.image (· + t))
      (hS.image _) n
    rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
    rw [← hval, planarDot_add_left]; linarith [toricSupportMin_le S hS n hm]

/-- The supporting line $\ell_n = \{ m \in \mathbb{Z}^2 \mid \langle m, n \rangle =
\min_{p \in S} \langle p, n \rangle \}$ associated to a ray $n$ and nonempty support $S$. -/
def supportingLineSet (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (n : Fin 2 → ℤ) :
    Set (Fin 2 → ℤ) := {m : Fin 2 → ℤ | planarDot m n = toricSupportMin S hS n}

@[simp, grind =] theorem mem_supportingLineSet_iff (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n m : Fin 2 → ℤ) :
    m ∈ supportingLineSet S hS n ↔ planarDot m n = toricSupportMin S hS n := Iff.rfl

/-- The finite set $\ell_n \cap S$ of support points lying on the supporting line $\ell_n$. -/
def supportingLineSupport (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (n : Fin 2 → ℤ) :
    Finset (Fin 2 → ℤ) := S.filter (fun m ↦ planarDot m n = toricSupportMin S hS n)

@[simp, grind =] theorem mem_supportingLineSupport_iff (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n m : Fin 2 → ℤ) :
    m ∈ supportingLineSupport S hS n ↔ m ∈ S ∧ planarDot m n = toricSupportMin S hS n :=
  Finset.mem_filter

theorem supportingLineSupport_nonempty (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n : Fin 2 → ℤ) : (supportingLineSupport S hS n).Nonempty := by
  obtain ⟨m, hm, hval⟩ := exists_mem_planarDot_eq_toricSupportMin S hS n
  exact ⟨m, (mem_supportingLineSupport_iff S hS n m).mpr ⟨hm, hval⟩⟩

/-- Cramer intersection formula `c₂ • n₁^\perp - c₁ • n₂^\perp` solving
`⟨μ, n₁⟩ = c₁` and `⟨μ, n₂⟩ = c₂` whenever `finTwoDet n₁ n₂ = 1`. -/
def supportingLineInter (n₁ n₂ : Fin 2 → ℤ) (c₁ c₂ : ℤ) : Fin 2 → ℤ :=
  c₂ • planarPerp n₁ - c₁ • planarPerp n₂

theorem supportingLineInter_def (n₁ n₂ : Fin 2 → ℤ) (c₁ c₂ : ℤ) :
    supportingLineInter n₁ n₂ c₁ c₂ = c₂ • planarPerp n₁ - c₁ • planarPerp n₂ := (rfl)

/-- Cramer identity: `det(n₁, n₂) • m = supportingLineInter n₁ n₂ ⟨m, n₁⟩ ⟨m, n₂⟩`. -/
theorem finTwoDet_smul_eq_supportingLineInter (n₁ n₂ m : Fin 2 → ℤ) :
    finTwoDet n₁ n₂ • m = supportingLineInter n₁ n₂ (planarDot m n₁) (planarDot m n₂) := by
  ext i; fin_cases i
  · change finTwoDet n₁ n₂ * m 0 = planarDot m n₂ * planarPerp n₁ 0 -
      planarDot m n₁ * planarPerp n₂ 0
    simp only [planarPerp_zero_coord, planarDot_def, finTwoDet_apply]; ring
  · change finTwoDet n₁ n₂ * m 1 = planarDot m n₂ * planarPerp n₁ 1 -
      planarDot m n₁ * planarPerp n₂ 1
    simp only [planarPerp_one_coord, planarDot_def, finTwoDet_apply]; ring

theorem planarDot_supportingLineInter_left {n₁ n₂ : Fin 2 → ℤ} (h : finTwoDet n₁ n₂ = 1)
    (c₁ c₂ : ℤ) : planarDot (supportingLineInter n₁ n₂ c₁ c₂) n₁ = c₁ := by
  rw [supportingLineInter_def, planarDot_sub_left, planarDot_smul_left, planarDot_smul_left,
    planarDot_planarPerp_self, planarDot_planarPerp_left, finTwoDet_swap n₁ n₂, h]; ring

theorem planarDot_supportingLineInter_right {n₁ n₂ : Fin 2 → ℤ} (h : finTwoDet n₁ n₂ = 1)
    (c₁ c₂ : ℤ) : planarDot (supportingLineInter n₁ n₂ c₁ c₂) n₂ = c₂ := by
  rw [supportingLineInter_def, planarDot_sub_left, planarDot_smul_left, planarDot_smul_left,
    planarDot_planarPerp_self, planarDot_planarPerp_left, h]; ring

/-- The circumscribing polygon vertex $\mu(n_1, n_2) = \ell_{n_1} \cap \ell_{n_2} \in \mathbb{Z}^2$
for consecutive rays $n_1, n_2$ of a smooth planar fan and nonempty support $S$. -/
def circumscribingVertex (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (n₁ n₂ : Fin 2 → ℤ) :
    Fin 2 → ℤ := supportingLineInter n₁ n₂ (toricSupportMin S hS n₁) (toricSupportMin S hS n₂)

theorem circumscribingVertex_def (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (n₁ n₂ : Fin 2 → ℤ) :
    circumscribingVertex S hS n₁ n₂ =
      supportingLineInter n₁ n₂ (toricSupportMin S hS n₁) (toricSupportMin S hS n₂) := (rfl)

theorem planarDot_circumscribingVertex_left {S : Finset (Fin 2 → ℤ)} {hS : S.Nonempty}
    {n₁ n₂ : Fin 2 → ℤ} (h : finTwoDet n₁ n₂ = 1) :
    planarDot (circumscribingVertex S hS n₁ n₂) n₁ = toricSupportMin S hS n₁ :=
  planarDot_supportingLineInter_left h _ _

theorem planarDot_circumscribingVertex_right {S : Finset (Fin 2 → ℤ)} {hS : S.Nonempty}
    {n₁ n₂ : Fin 2 → ℤ} (h : finTwoDet n₁ n₂ = 1) :
    planarDot (circumscribingVertex S hS n₁ n₂) n₂ = toricSupportMin S hS n₂ :=
  planarDot_supportingLineInter_right h _ _

/-- For a smooth two-ray cone (`finTwoDet n₁ n₂ = 1`), `circumscribingVertex S hS n₁ n₂` is the
unique lattice point in $\ell_{n_1} \cap \ell_{n_2}$. -/
theorem circumscribingVertex_unique {S : Finset (Fin 2 → ℤ)} {hS : S.Nonempty}
    {n₁ n₂ : Fin 2 → ℤ} (h : finTwoDet n₁ n₂ = 1) :
    ∃! μ : Fin 2 → ℤ, μ ∈ supportingLineSet S hS n₁ ∧ μ ∈ supportingLineSet S hS n₂ := by
  refine ⟨circumscribingVertex S hS n₁ n₂,
    ⟨planarDot_circumscribingVertex_left h, planarDot_circumscribingVertex_right h⟩, ?_⟩
  rintro μ ⟨h1, h2⟩; have hid := finTwoDet_smul_eq_supportingLineInter n₁ n₂ μ
  rw [h, one_smul, h1, h2] at hid; exact hid

/-- Decomposition along $\ell_{n_1}$ relative to $\mu(n_1, n_2)$:
$m - \mu(n_1, n_2) = (\langle m, n_2 \rangle - c_2) \cdot n_1^\perp$. -/
theorem sub_circumscribingVertex_right_eq_zsmul_planarPerp {S : Finset (Fin 2 → ℤ)}
    {hS : S.Nonempty} {n₁ n₂ m : Fin 2 → ℤ} (h : finTwoDet n₁ n₂ = 1)
    (hm : m ∈ supportingLineSet S hS n₁) :
    m - circumscribingVertex S hS n₁ n₂ =
      (planarDot m n₂ - toricSupportMin S hS n₂) • planarPerp n₁ := by
  have hid := finTwoDet_smul_eq_supportingLineInter n₁ n₂ m
  rw [h, one_smul, (mem_supportingLineSet_iff S hS n₁ m).mp hm] at hid
  conv_lhs => rw [hid]
  rw [circumscribingVertex_def, supportingLineInter_def, supportingLineInter_def, sub_smul]; abel

/-- Decomposition along $\ell_{n_1}$ relative to $\mu(n_0, n_1)$:
$\mu(n_0, n_1) - m = (\langle m, n_0 \rangle - c_0) \cdot n_1^\perp$. -/
theorem circumscribingVertex_left_sub_eq_zsmul_planarPerp {S : Finset (Fin 2 → ℤ)}
    {hS : S.Nonempty} {n₀ n₁ m : Fin 2 → ℤ} (h : finTwoDet n₀ n₁ = 1)
    (hm : m ∈ supportingLineSet S hS n₁) :
    circumscribingVertex S hS n₀ n₁ - m =
      (planarDot m n₀ - toricSupportMin S hS n₀) • planarPerp n₁ := by
  have hid := finTwoDet_smul_eq_supportingLineInter n₀ n₁ m
  rw [h, one_smul, (mem_supportingLineSet_iff S hS n₁ m).mp hm] at hid
  conv_lhs => rw [hid]
  rw [circumscribingVertex_def, supportingLineInter_def, supportingLineInter_def, sub_smul]; abel

private lemma isPrimitive_of_finTwoDet_eq_one_left {u v : Fin 2 → ℤ} (h : finTwoDet u v = 1) :
    IsPrimitive u :=
  isPrimitive_def.mpr ⟨{ toFun := fun x ↦ finTwoDet x v
                         map_add' := fun x y ↦ finTwoDet_add_left x y v
                         map_smul' := fun c x ↦ by
                           simp only [finTwoDet_apply, Pi.smul_apply, smul_eq_mul,
                             RingHom.id_apply]; ring }, h⟩

private lemma isPrimitive_of_finTwoDet_eq_one_right {u v : Fin 2 → ℤ} (h : finTwoDet u v = 1) :
    IsPrimitive v :=
  isPrimitive_def.mpr ⟨{ toFun := fun x ↦ finTwoDet u x
                         map_add' := fun x y ↦ finTwoDet_add_right u x y
                         map_smul' := fun c x ↦ by
                           simp only [finTwoDet_apply, Pi.smul_apply, smul_eq_mul,
                             RingHom.id_apply]; ring }, h⟩

/-- Along three consecutive rays $n_0, n_1, n_2$ of a smooth planar fan, the directed edge vector
$\mu(n_0, n_1) - \mu(n_1, n_2)$ equals $\delta(\mu(n_0, n_1), \mu(n_1, n_2)) \cdot n_1^\perp$. -/
theorem circumscribingVertex_sub_eq_latticeSegmentDist_zsmul_planarPerp {S : Finset (Fin 2 → ℤ)}
    {hS : S.Nonempty} {n₀ n₁ n₂ : Fin 2 → ℤ}
    (h₀₁ : finTwoDet n₀ n₁ = 1) (h₁₂ : finTwoDet n₁ n₂ = 1) :
    circumscribingVertex S hS n₀ n₁ - circumscribingVertex S hS n₁ n₂ =
      (latticeSegmentDist (circumscribingVertex S hS n₀ n₁)
        (circumscribingVertex S hS n₁ n₂) : ℤ) • planarPerp n₁ := by
  obtain ⟨m, hmS, hml⟩ := exists_mem_planarDot_eq_toricSupportMin S hS n₁
  have h1 := circumscribingVertex_left_sub_eq_zsmul_planarPerp h₀₁ hml
  have h2 := sub_circumscribingVertex_right_eq_zsmul_planarPerp h₁₂ hml
  have hsum : circumscribingVertex S hS n₀ n₁ - circumscribingVertex S hS n₁ n₂ =
      ((planarDot m n₀ - toricSupportMin S hS n₀) +
        (planarDot m n₂ - toricSupportMin S hS n₂)) • planarPerp n₁ := by
    rw [add_smul, ← h1, ← h2, sub_add_sub_cancel]
  have ha := sub_nonneg.mpr (toricSupportMin_le S hS n₀ hmS)
  have hb := sub_nonneg.mpr (toricSupportMin_le S hS n₂ hmS)
  set d : ℕ := ((planarDot m n₀ - toricSupportMin S hS n₀) +
    (planarDot m n₂ - toricSupportMin S hS n₂)).toNat
  have hd : ((planarDot m n₀ - toricSupportMin S hS n₀) +
      (planarDot m n₂ - toricSupportMin S hS n₂)) = (d : ℤ) :=
    (Int.toNat_of_nonneg (add_nonneg ha hb)).symm
  rw [hd] at hsum
  have hprim : IsPrimitive n₁ := isPrimitive_of_finTwoDet_eq_one_left h₁₂
  rw [latticeSegmentDist_symm, latticeSegmentDist_eq_of_sub_eq_zsmul
    (isPrimitive_planarPerp_iff.mpr hprim) hsum, hsum]

/-- The extreme support point $\nu_i^- \in \ell_{n_i} \cap S$ closest to $\mu_{i-1}$
(equivalently, maximizing $\langle m, n_{i+1} \rangle$ among $m \in \ell_{n_i} \cap S$). -/
noncomputable def edgeExtremeMinus (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n₁ n₂ : Fin 2 → ℤ) : Fin 2 → ℤ :=
  (Finset.exists_max_image (supportingLineSupport S hS n₁) (fun m ↦ planarDot m n₂)
    (supportingLineSupport_nonempty S hS n₁)).choose

/-- The extreme support point $\nu_i^+ \in \ell_{n_i} \cap S$ closest to $\mu_i$
(equivalently, minimizing $\langle m, n_{i+1} \rangle$ among $m \in \ell_{n_i} \cap S$). -/
noncomputable def edgeExtremePlus (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n₁ n₂ : Fin 2 → ℤ) : Fin 2 → ℤ :=
  (Finset.exists_min_image (supportingLineSupport S hS n₁) (fun m ↦ planarDot m n₂)
    (supportingLineSupport_nonempty S hS n₁)).choose

theorem edgeExtremeMinus_mem_supportingLineSupport (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n₁ n₂ : Fin 2 → ℤ) : edgeExtremeMinus S hS n₁ n₂ ∈ supportingLineSupport S hS n₁ :=
  (Finset.exists_max_image (supportingLineSupport S hS n₁) (fun m ↦ planarDot m n₂)
    (supportingLineSupport_nonempty S hS n₁)).choose_spec.1

theorem planarDot_le_edgeExtremeMinus (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n₁ n₂ : Fin 2 → ℤ) {m : Fin 2 → ℤ} (hm : m ∈ supportingLineSupport S hS n₁) :
    planarDot m n₂ ≤ planarDot (edgeExtremeMinus S hS n₁ n₂) n₂ :=
  (Finset.exists_max_image (supportingLineSupport S hS n₁) (fun m ↦ planarDot m n₂)
    (supportingLineSupport_nonempty S hS n₁)).choose_spec.2 m hm

theorem edgeExtremePlus_mem_supportingLineSupport (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n₁ n₂ : Fin 2 → ℤ) : edgeExtremePlus S hS n₁ n₂ ∈ supportingLineSupport S hS n₁ :=
  (Finset.exists_min_image (supportingLineSupport S hS n₁) (fun m ↦ planarDot m n₂)
    (supportingLineSupport_nonempty S hS n₁)).choose_spec.1

theorem edgeExtremePlus_le_planarDot (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n₁ n₂ : Fin 2 → ℤ) {m : Fin 2 → ℤ} (hm : m ∈ supportingLineSupport S hS n₁) :
    planarDot (edgeExtremePlus S hS n₁ n₂) n₂ ≤ planarDot m n₂ :=
  (Finset.exists_min_image (supportingLineSupport S hS n₁) (fun m ↦ planarDot m n₂)
    (supportingLineSupport_nonempty S hS n₁)).choose_spec.2 m hm

/-- When $\det(n_1, n_2) = 1$, `edgeExtremeMinus S hS n₁ n₂` is uniquely determined by membership
in `supportingLineSupport S hS n₁` and maximization of $\langle \cdot, n_2 \rangle$. -/
theorem edgeExtremeMinus_eq_of_mem {S : Finset (Fin 2 → ℤ)} {hS : S.Nonempty}
    {n₁ n₂ m : Fin 2 → ℤ} (h₁₂ : finTwoDet n₁ n₂ = 1)
    (hm : m ∈ supportingLineSupport S hS n₁)
    (hmax : ∀ x ∈ supportingLineSupport S hS n₁, planarDot x n₂ ≤ planarDot m n₂) :
    edgeExtremeMinus S hS n₁ n₂ = m := by
  have he := edgeExtremeMinus_mem_supportingLineSupport S hS n₁ n₂
  have hdot₂ := le_antisymm (hmax _ he) (planarDot_le_edgeExtremeMinus S hS n₁ n₂ hm)
  have hdot₁ := (((mem_supportingLineSupport_iff S hS n₁ _).mp he).2).trans
    (((mem_supportingLineSupport_iff S hS n₁ _).mp hm).2).symm
  have hid₁ := finTwoDet_smul_eq_supportingLineInter n₁ n₂ (edgeExtremeMinus S hS n₁ n₂)
  have hid₂ := finTwoDet_smul_eq_supportingLineInter n₁ n₂ m
  rw [h₁₂, one_smul, hdot₁, hdot₂] at hid₁; rw [h₁₂, one_smul] at hid₂
  exact hid₁.trans hid₂.symm

/-- When $\det(n_1, n_2) = 1$, `edgeExtremePlus S hS n₁ n₂` is uniquely determined by membership
in `supportingLineSupport S hS n₁` and minimization of $\langle \cdot, n_2 \rangle$. -/
theorem edgeExtremePlus_eq_of_mem {S : Finset (Fin 2 → ℤ)} {hS : S.Nonempty}
    {n₁ n₂ m : Fin 2 → ℤ} (h₁₂ : finTwoDet n₁ n₂ = 1)
    (hm : m ∈ supportingLineSupport S hS n₁)
    (hmin : ∀ x ∈ supportingLineSupport S hS n₁, planarDot m n₂ ≤ planarDot x n₂) :
    edgeExtremePlus S hS n₁ n₂ = m := by
  have he := edgeExtremePlus_mem_supportingLineSupport S hS n₁ n₂
  have hdot₂ := le_antisymm (edgeExtremePlus_le_planarDot S hS n₁ n₂ hm) (hmin _ he)
  have hdot₁ := (((mem_supportingLineSupport_iff S hS n₁ _).mp he).2).trans
    (((mem_supportingLineSupport_iff S hS n₁ _).mp hm).2).symm
  have hid₁ := finTwoDet_smul_eq_supportingLineInter n₁ n₂ (edgeExtremePlus S hS n₁ n₂)
  have hid₂ := finTwoDet_smul_eq_supportingLineInter n₁ n₂ m
  rw [h₁₂, one_smul, hdot₁, hdot₂] at hid₁; rw [h₁₂, one_smul] at hid₂
  exact hid₁.trans hid₂.symm

/-- In a smooth fan, $\langle m, n_0 \rangle + \langle m, n_2 \rangle$ is constant for all
$m \in \ell_{n_1}$. -/
theorem planarDot_prev_add_next_eq_of_mem_supportingLineSet {S : Finset (Fin 2 → ℤ)}
    {hS : S.Nonempty} {n₀ n₁ n₂ m₁ m₂ : Fin 2 → ℤ}
    (h₀₁ : finTwoDet n₀ n₁ = 1) (h₁₂ : finTwoDet n₁ n₂ = 1)
    (hm₁ : m₁ ∈ supportingLineSet S hS n₁) (hm₂ : m₂ ∈ supportingLineSet S hS n₁) :
    planarDot m₁ n₀ + planarDot m₁ n₂ = planarDot m₂ n₀ + planarDot m₂ n₂ := by
  have ha₁ := circumscribingVertex_left_sub_eq_zsmul_planarPerp h₀₁ hm₁
  have hb₁ := sub_circumscribingVertex_right_eq_zsmul_planarPerp h₁₂ hm₁
  have ha₂ := circumscribingVertex_left_sub_eq_zsmul_planarPerp h₀₁ hm₂
  have hb₂ := sub_circumscribingVertex_right_eq_zsmul_planarPerp h₁₂ hm₂
  have hcomb :
      ((planarDot m₁ n₀ - toricSupportMin S hS n₀) +
        (planarDot m₁ n₂ - toricSupportMin S hS n₂)) • planarPerp n₁ =
      ((planarDot m₂ n₀ - toricSupportMin S hS n₀) +
        (planarDot m₂ n₂ - toricSupportMin S hS n₂)) • planarPerp n₁ := by
    rw [add_smul, add_smul, ← ha₁, ← hb₁, ← ha₂, ← hb₂, sub_add_sub_cancel, sub_add_sub_cancel]
  have hne : planarPerp n₁ ≠ 0 := fun hz ↦ by
    have hn0 : n₁ = 0 := planarPerp_injective (hz.trans planarPerp_zero.symm)
    rw [hn0, finTwoDet_zero_left] at h₁₂; omega
  have := smul_left_injective ℤ hne hcomb; omega

/-- Because $\langle m, n_0 \rangle + \langle m, n_2 \rangle$ is constant on $\ell_{n_1}$,
$\nu_i^+$ simultaneously maximizes $\langle m, n_{i-1} \rangle$ on $\ell_{n_i} \cap S$. -/
theorem planarDot_prev_le_edgeExtremePlus {S : Finset (Fin 2 → ℤ)} {hS : S.Nonempty}
    {n₀ n₁ n₂ m : Fin 2 → ℤ} (h₀₁ : finTwoDet n₀ n₁ = 1) (h₁₂ : finTwoDet n₁ n₂ = 1)
    (hm : m ∈ supportingLineSupport S hS n₁) :
    planarDot m n₀ ≤ planarDot (edgeExtremePlus S hS n₁ n₂) n₀ := by
  have hp := edgeExtremePlus_mem_supportingLineSupport S hS n₁ n₂
  have hsum := planarDot_prev_add_next_eq_of_mem_supportingLineSet h₀₁ h₁₂
    ((mem_supportingLineSupport_iff S hS n₁ m).mp hm).2
    ((mem_supportingLineSupport_iff S hS n₁ _).mp hp).2
  have := edgeExtremePlus_le_planarDot S hS n₁ n₂ hm; omega

/-- The affine-chart restriction degree on $S_i$ equals $\delta(\nu_i^-, \mu_i)$. -/
theorem latticeSegmentDist_edgeExtremeMinus_circumscribingVertex {S : Finset (Fin 2 → ℤ)}
    {hS : S.Nonempty} {n₁ n₂ : Fin 2 → ℤ} (h₁₂ : finTwoDet n₁ n₂ = 1) :
    (latticeSegmentDist (edgeExtremeMinus S hS n₁ n₂) (circumscribingVertex S hS n₁ n₂) : ℤ) =
      planarDot (edgeExtremeMinus S hS n₁ n₂) n₂ - toricSupportMin S hS n₂ := by
  have hm := edgeExtremeMinus_mem_supportingLineSupport S hS n₁ n₂
  have hsub := sub_circumscribingVertex_right_eq_zsmul_planarPerp h₁₂
    ((mem_supportingLineSupport_iff S hS n₁ _).mp hm).2
  have hnn := sub_nonneg.mpr (toricSupportMin_le S hS n₂
    ((mem_supportingLineSupport_iff S hS n₁ _).mp hm).1)
  set k : ℕ := (planarDot (edgeExtremeMinus S hS n₁ n₂) n₂ - toricSupportMin S hS n₂).toNat
  have hk : planarDot (edgeExtremeMinus S hS n₁ n₂) n₂ - toricSupportMin S hS n₂ = (k : ℤ) :=
    (Int.toNat_of_nonneg hnn).symm
  rw [hk] at hsub ⊢; rw [latticeSegmentDist_symm, latticeSegmentDist_eq_of_sub_eq_zsmul
    (isPrimitive_planarPerp_iff.mpr (isPrimitive_of_finTwoDet_eq_one_left h₁₂)) hsub]

/-- The affine-chart restriction degree on $S_{i-1}$ equals $\delta(\mu_{i-1}, \nu_i^+)$. -/
theorem latticeSegmentDist_circumscribingVertex_edgeExtremePlus {S : Finset (Fin 2 → ℤ)}
    {hS : S.Nonempty} {n₀ n₁ n₂ : Fin 2 → ℤ} (h₀₁ : finTwoDet n₀ n₁ = 1) :
    (latticeSegmentDist (circumscribingVertex S hS n₀ n₁) (edgeExtremePlus S hS n₁ n₂) : ℤ) =
      planarDot (edgeExtremePlus S hS n₁ n₂) n₀ - toricSupportMin S hS n₀ := by
  have hm := edgeExtremePlus_mem_supportingLineSupport S hS n₁ n₂
  have hsub := circumscribingVertex_left_sub_eq_zsmul_planarPerp h₀₁
    ((mem_supportingLineSupport_iff S hS n₁ _).mp hm).2
  have hnn := sub_nonneg.mpr (toricSupportMin_le S hS n₀
    ((mem_supportingLineSupport_iff S hS n₁ _).mp hm).1)
  set k : ℕ := (planarDot (edgeExtremePlus S hS n₁ n₂) n₀ - toricSupportMin S hS n₀).toNat
  have hk : planarDot (edgeExtremePlus S hS n₁ n₂) n₀ - toricSupportMin S hS n₀ = (k : ℤ) :=
    (Int.toNat_of_nonneg hnn).symm
  rw [hk] at hsub ⊢; rw [latticeSegmentDist_symm, latticeSegmentDist_eq_of_sub_eq_zsmul
    (isPrimitive_planarPerp_iff.mpr (isPrimitive_of_finTwoDet_eq_one_right h₀₁)) hsub]

/-- The overlap degree on $S_{i-1} \cap S_i$ equals $\delta(\nu_i^-, \nu_i^+)$. -/
theorem latticeSegmentDist_edgeExtremeMinus_edgeExtremePlus {S : Finset (Fin 2 → ℤ)}
    {hS : S.Nonempty} {n₁ n₂ : Fin 2 → ℤ} (h₁₂ : finTwoDet n₁ n₂ = 1) :
    (latticeSegmentDist (edgeExtremeMinus S hS n₁ n₂) (edgeExtremePlus S hS n₁ n₂) : ℤ) =
      planarDot (edgeExtremeMinus S hS n₁ n₂) n₂ - planarDot (edgeExtremePlus S hS n₁ n₂) n₂ := by
  have hminus := edgeExtremeMinus_mem_supportingLineSupport S hS n₁ n₂
  have hplus := edgeExtremePlus_mem_supportingLineSupport S hS n₁ n₂
  have hsub₁ := sub_circumscribingVertex_right_eq_zsmul_planarPerp h₁₂
    ((mem_supportingLineSupport_iff S hS n₁ _).mp hminus).2
  have hsub₂ := sub_circumscribingVertex_right_eq_zsmul_planarPerp h₁₂
    ((mem_supportingLineSupport_iff S hS n₁ _).mp hplus).2
  have hdiff : edgeExtremeMinus S hS n₁ n₂ - edgeExtremePlus S hS n₁ n₂ =
      (planarDot (edgeExtremeMinus S hS n₁ n₂) n₂ -
        planarDot (edgeExtremePlus S hS n₁ n₂) n₂) • planarPerp n₁ := by
    rw [← show (edgeExtremeMinus S hS n₁ n₂ - circumscribingVertex S hS n₁ n₂) -
      (edgeExtremePlus S hS n₁ n₂ - circumscribingVertex S hS n₁ n₂) =
      edgeExtremeMinus S hS n₁ n₂ - edgeExtremePlus S hS n₁ n₂ by abel, hsub₁, hsub₂, ← sub_smul]
    congr 1; ring
  have hnn := sub_nonneg.mpr (edgeExtremePlus_le_planarDot S hS n₁ n₂ hminus)
  set k : ℕ := (planarDot (edgeExtremeMinus S hS n₁ n₂) n₂ -
    planarDot (edgeExtremePlus S hS n₁ n₂) n₂).toNat
  have hk : planarDot (edgeExtremeMinus S hS n₁ n₂) n₂ -
      planarDot (edgeExtremePlus S hS n₁ n₂) n₂ = (k : ℤ) := (Int.toNat_of_nonneg hnn).symm
  rw [hk] at hdiff ⊢; rw [latticeSegmentDist_symm, latticeSegmentDist_eq_of_sub_eq_zsmul
    (isPrimitive_planarPerp_iff.mpr (isPrimitive_of_finTwoDet_eq_one_left h₁₂)) hdiff]
end SupportingLinesAndVertices

/-! ### 4. Two-Chart Inclusion-Exclusion and Anticanonical Perimeter Formula -/

section PerimeterFormula
variable {c : ℕ}
/-- The $i$-th circumscribing vertex $\mu_i = \ell_i \cap \ell_{i+1}$ for a cyclic fan ray system
`r : Fin c → (Fin 2 → ℤ)` and nonempty support $S$. -/
def cyclicCircumscribingVertex (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) : Fin 2 → ℤ :=
  circumscribingVertex S hS (r i) (r (cyclicNext i))

theorem cyclicCircumscribingVertex_def (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) :
    cyclicCircumscribingVertex r S hS i = circumscribingVertex S hS (r i) (r (cyclicNext i)) :=
  (rfl)

/-- The edge lattice length $\delta(\mu_{i-1}, \mu_i)$ of the $i$-th edge of
$\overline{\mathcal{P}}(F)$. -/
def cyclicEdgeDist (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) : ℕ :=
  latticeSegmentDist (cyclicCircumscribingVertex r S hS (cyclicPrev i))
    (cyclicCircumscribingVertex r S hS i)

theorem cyclicEdgeDist_def (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) :
    cyclicEdgeDist r S hS i =
      latticeSegmentDist (cyclicCircumscribingVertex r S hS (cyclicPrev i))
        (cyclicCircumscribingVertex r S hS i) := (rfl)

/-- The shifted support $S - \mu_i = \mathcal{P}(F \cdot \chi^{-\mu_i})^+$ in the affine chart
$S_i = \mathrm{Spec}\,\mathbb{C}[\sigma_i^\vee \cap M]$. -/
def chartShiftedSupport (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) : Finset (Fin 2 → ℤ) :=
  S.image (fun m ↦ m - cyclicCircumscribingVertex r S hS i)

theorem chartShiftedSupport_def (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) :
    chartShiftedSupport r S hS i = S.image (fun m ↦ m - cyclicCircumscribingVertex r S hS i) :=
  (rfl)

/-- Every exponent $m' \in \mathcal{P}(F_i)^+$ in the affine chart $S_i$ lies in the dual cone
$\sigma_i^\vee$: $\langle m', n_i \rangle \ge 0$ and $\langle m', n_{i+1} \rangle \ge 0$, with
each inequality attained with equality by at least one point of $\mathcal{P}(F_i)^+$. -/
theorem chartShiftedSupport_mem_dualCone {r : Fin c → (Fin 2 → ℤ)} {S : Finset (Fin 2 → ℤ)}
    {hS : S.Nonempty} {i : Fin c} (hreg : finTwoDet (r i) (r (cyclicNext i)) = 1) :
    (∀ m' ∈ chartShiftedSupport r S hS i,
        0 ≤ planarDot m' (r i) ∧ 0 ≤ planarDot m' (r (cyclicNext i))) ∧
      (∃ m' ∈ chartShiftedSupport r S hS i, planarDot m' (r i) = 0) ∧
      (∃ m' ∈ chartShiftedSupport r S hS i, planarDot m' (r (cyclicNext i)) = 0) := by
  refine ⟨fun m' hm' ↦ ?_, ?_, ?_⟩
  · rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
    rw [planarDot_sub_left, planarDot_sub_left, cyclicCircumscribingVertex_def,
      planarDot_circumscribingVertex_left hreg, planarDot_circumscribingVertex_right hreg]
    exact ⟨sub_nonneg.mpr (toricSupportMin_le S hS (r i) hm),
      sub_nonneg.mpr (toricSupportMin_le S hS (r (cyclicNext i)) hm)⟩
  · obtain ⟨m, hm, hval⟩ := exists_mem_planarDot_eq_toricSupportMin S hS (r i)
    refine ⟨m - cyclicCircumscribingVertex r S hS i, Finset.mem_image_of_mem _ hm, ?_⟩
    rw [planarDot_sub_left, cyclicCircumscribingVertex_def,
      planarDot_circumscribingVertex_left hreg, hval, sub_self]
  · obtain ⟨m, hm, hval⟩ := exists_mem_planarDot_eq_toricSupportMin S hS (r (cyclicNext i))
    refine ⟨m - cyclicCircumscribingVertex r S hS i, Finset.mem_image_of_mem _ hm, ?_⟩
    rw [planarDot_sub_left, cyclicCircumscribingVertex_def,
      planarDot_circumscribingVertex_right hreg, hval, sub_self]

/-- Degree of $C' \cap D_i$ in the affine chart $S_i$: $\delta(\nu_i^-, \mu_i)$. -/
noncomputable def chartIntersectionDegCurr (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) : ℕ :=
  latticeSegmentDist (edgeExtremeMinus S hS (r i) (r (cyclicNext i)))
    (cyclicCircumscribingVertex r S hS i)

theorem chartIntersectionDegCurr_def (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) :
    chartIntersectionDegCurr r S hS i =
      latticeSegmentDist (edgeExtremeMinus S hS (r i) (r (cyclicNext i)))
        (cyclicCircumscribingVertex r S hS i) := (rfl)

/-- Degree of $C' \cap D_i$ in the affine chart $S_{i-1}$: $\delta(\mu_{i-1}, \nu_i^+)$. -/
noncomputable def chartIntersectionDegPrev (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) : ℕ :=
  latticeSegmentDist (cyclicCircumscribingVertex r S hS (cyclicPrev i))
    (edgeExtremePlus S hS (r i) (r (cyclicNext i)))

theorem chartIntersectionDegPrev_def (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) :
    chartIntersectionDegPrev r S hS i =
      latticeSegmentDist (cyclicCircumscribingVertex r S hS (cyclicPrev i))
        (edgeExtremePlus S hS (r i) (r (cyclicNext i))) := (rfl)

/-- Degree of $C' \cap D_i$ on the torus overlap $S_{i-1} \cap S_i$: $\delta(\nu_i^-, \nu_i^+)$. -/
noncomputable def chartIntersectionDegOverlap (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) : ℕ :=
  latticeSegmentDist (edgeExtremeMinus S hS (r i) (r (cyclicNext i)))
    (edgeExtremePlus S hS (r i) (r (cyclicNext i)))

theorem chartIntersectionDegOverlap_def (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) :
    chartIntersectionDegOverlap r S hS i =
      latticeSegmentDist (edgeExtremeMinus S hS (r i) (r (cyclicNext i)))
        (edgeExtremePlus S hS (r i) (r (cyclicNext i))) := (rfl)

/-- The intersection multiplicity $C' \cdot D_i$ computed by two-chart inclusion-exclusion on
$S_{i-1} \cup S_i$:
$\delta(\nu_i^-, \mu_i) + \delta(\mu_{i-1}, \nu_i^+) - \delta(\nu_i^-, \nu_i^+)$. -/
noncomputable def toricDivisorInterDeg (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) : ℕ :=
  chartIntersectionDegCurr r S hS i + chartIntersectionDegPrev r S hS i -
    chartIntersectionDegOverlap r S hS i

theorem toricDivisorInterDeg_def (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) :
    toricDivisorInterDeg r S hS i =
      chartIntersectionDegCurr r S hS i + chartIntersectionDegPrev r S hS i -
        chartIntersectionDegOverlap r S hS i := (rfl)

/-- **Two-chart inclusion-exclusion divisor intersection identity**: for a smooth complete planar
toric fan, $C' \cdot D_i = \delta(\mu_{i-1}, \mu_i)$. -/
theorem toricDivisorInterDeg_eq_edgeDist {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (i : Fin c) :
    toricDivisorInterDeg r S hS i = cyclicEdgeDist r S hS i := by
  have hdet_all := (isRegular_planarCyclicFan_iff h).mp hreg
  have h₀₁ : finTwoDet (r (cyclicPrev i)) (r i) = 1 := by
    simpa only [cyclicNext_cyclicPrev] using hdet_all (cyclicPrev i)
  have h₁₂ : finTwoDet (r i) (r (cyclicNext i)) = 1 := hdet_all i
  have hcurr : (chartIntersectionDegCurr r S hS i : ℤ) =
      planarDot (edgeExtremeMinus S hS (r i) (r (cyclicNext i))) (r (cyclicNext i)) -
        toricSupportMin S hS (r (cyclicNext i)) :=
    latticeSegmentDist_edgeExtremeMinus_circumscribingVertex (S := S) (hS := hS) h₁₂
  have hprev : (chartIntersectionDegPrev r S hS i : ℤ) =
      planarDot (edgeExtremePlus S hS (r i) (r (cyclicNext i))) (r (cyclicPrev i)) -
        toricSupportMin S hS (r (cyclicPrev i)) := by
    simpa only [chartIntersectionDegPrev_def, cyclicCircumscribingVertex_def, cyclicNext_cyclicPrev]
      using latticeSegmentDist_circumscribingVertex_edgeExtremePlus (S := S) (hS := hS)
        (n₂ := r (cyclicNext i)) h₀₁
  have hover : (chartIntersectionDegOverlap r S hS i : ℤ) =
      planarDot (edgeExtremeMinus S hS (r i) (r (cyclicNext i))) (r (cyclicNext i)) -
        planarDot (edgeExtremePlus S hS (r i) (r (cyclicNext i))) (r (cyclicNext i)) :=
    latticeSegmentDist_edgeExtremeMinus_edgeExtremePlus (S := S) (hS := hS) h₁₂
  have hplus := edgeExtremePlus_mem_supportingLineSupport S hS (r i) (r (cyclicNext i))
  have hcomb : (cyclicEdgeDist r S hS i : ℤ) =
      (planarDot (edgeExtremePlus S hS (r i) (r (cyclicNext i))) (r (cyclicPrev i)) -
        toricSupportMin S hS (r (cyclicPrev i))) +
      (planarDot (edgeExtremePlus S hS (r i) (r (cyclicNext i))) (r (cyclicNext i)) -
        toricSupportMin S hS (r (cyclicNext i))) := by
    have hsub := circumscribingVertex_sub_eq_latticeSegmentDist_zsmul_planarPerp
      (S := S) (hS := hS) h₀₁ h₁₂
    have ha := circumscribingVertex_left_sub_eq_zsmul_planarPerp h₀₁
      ((mem_supportingLineSupport_iff S hS _ _).mp hplus).2
    have hb := sub_circumscribingVertex_right_eq_zsmul_planarPerp h₁₂
      ((mem_supportingLineSupport_iff S hS _ _).mp hplus).2
    have heq : (latticeSegmentDist (circumscribingVertex S hS (r (cyclicPrev i)) (r i))
          (circumscribingVertex S hS (r i) (r (cyclicNext i))) : ℤ) • planarPerp (r i) =
        ((planarDot (edgeExtremePlus S hS (r i) (r (cyclicNext i))) (r (cyclicPrev i)) -
          toricSupportMin S hS (r (cyclicPrev i))) +
          (planarDot (edgeExtremePlus S hS (r i) (r (cyclicNext i))) (r (cyclicNext i)) -
          toricSupportMin S hS (r (cyclicNext i)))) • planarPerp (r i) := by
      rw [← hsub, add_smul, ← ha, ← hb, sub_add_sub_cancel]
    have hne : planarPerp (r i) ≠ 0 := fun hz ↦ by
      have hn0 : r i = 0 := planarPerp_injective (hz.trans planarPerp_zero.symm)
      rw [hn0, finTwoDet_zero_left] at h₁₂; omega
    rw [show cyclicEdgeDist r S hS i = latticeSegmentDist
      (circumscribingVertex S hS (r (cyclicPrev i)) (r i))
      (circumscribingVertex S hS (r i) (r (cyclicNext i))) by
      simp only [cyclicEdgeDist_def, cyclicCircumscribingVertex_def, cyclicNext_cyclicPrev]]
    exact smul_left_injective ℤ hne heq
  have hnn := sub_nonneg.mpr (toricSupportMin_le S hS (r (cyclicNext i))
    ((mem_supportingLineSupport_iff S hS _ _).mp hplus).1)
  rw [toricDivisorInterDeg_def]
  omega

/-- The anticanonical degree $C' \cdot (-K_S) = \sum_i (C' \cdot D_i)$ of an interior curve with
support $S$ on the smooth toric surface determined by `r`. -/
noncomputable def toricAnticanonicalDeg (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) : ℕ := ∑ i : Fin c, toricDivisorInterDeg r S hS i

theorem toricAnticanonicalDeg_def (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) :
    toricAnticanonicalDeg r S hS = ∑ i : Fin c, toricDivisorInterDeg r S hS i := (rfl)

/-- **Anticanonical degree = perimeter of circumscribing polygon**:
$C' \cdot (-K_S) = \sum_{i=1}^c \delta(\mu_{i-1}, \mu_i)$. -/
theorem toricAnticanonicalDeg_eq_sum_edgeDist {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) :
    toricAnticanonicalDeg r S hS = ∑ i : Fin c, cyclicEdgeDist r S hS i :=
  Finset.sum_congr rfl fun i _ ↦ toricDivisorInterDeg_eq_edgeDist h hreg S hS i

/-- **Minkowski balancing relation**: the weighted sum of primitive rays weighted by the
circumscribing polygon edge lengths vanishes: $\sum_i \delta(\mu_{i-1}, \mu_i) \cdot n_i = 0$. -/
theorem sum_edgeDist_zsmul_rays_eq_zero {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) :
    ∑ i : Fin c, (cyclicEdgeDist r S hS i : ℤ) • r i = 0 := by
  have hdet_all := (isRegular_planarCyclicFan_iff h).mp hreg
  have hperp : ∑ i : Fin c, (cyclicEdgeDist r S hS i : ℤ) • planarPerp (r i) = 0 := by
    have hterm : ∀ i : Fin c, (cyclicEdgeDist r S hS i : ℤ) • planarPerp (r i) =
        cyclicCircumscribingVertex r S hS (cyclicPrev i) -
          cyclicCircumscribingVertex r S hS i := fun i ↦ by
      have h₀₁ : finTwoDet (r (cyclicPrev i)) (r i) = 1 := by
        simpa only [cyclicNext_cyclicPrev] using hdet_all (cyclicPrev i)
      simpa only [cyclicEdgeDist_def, cyclicCircumscribingVertex_def, cyclicNext_cyclicPrev]
        using (circumscribingVertex_sub_eq_latticeSegmentDist_zsmul_planarPerp
          (S := S) (hS := hS) h₀₁ (hdet_all i)).symm
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hshift :
        ∑ i : Fin c, cyclicCircumscribingVertex r S hS (cyclicPrev i) =
          ∑ i : Fin c, cyclicCircumscribingVertex r S hS i :=
      Fintype.sum_equiv ⟨cyclicPrev, cyclicNext, cyclicNext_cyclicPrev, cyclicPrev_cyclicNext⟩
        _ _ (fun _ ↦ rfl)
    rw [hshift, sub_self]
  apply planarPerp_injective; rw [planarPerp_zero]
  let L : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := planarPerp, map_add' := planarPerp_add, map_smul' := planarPerp_smul }
  exact (map_sum L _ _).trans ((Finset.sum_congr rfl fun i _ ↦ planarPerp_smul _ _).trans hperp)

/-- Any curve support with at least two distinct lattice points has positive anticanonical degree
(at least one circumscribing polygon edge has positive length). -/
theorem pos_toricAnticanonicalDeg_of_nontrivial_support {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (hcard : 2 ≤ S.card) :
    0 < toricAnticanonicalDeg r S hS := by
  rw [toricAnticanonicalDeg_eq_sum_edgeDist h hreg S hS]; by_contra hnot
  have hzero : ∀ i : Fin c, cyclicEdgeDist r S hS i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff.mp (by omega : ∑ j : Fin c, cyclicEdgeDist r S hS j = 0)) i
      (Finset.mem_univ i)
  have hall_eq : ∀ i : Fin c,
      cyclicCircumscribingVertex r S hS (cyclicPrev i) = cyclicCircumscribingVertex r S hS i :=
    fun i ↦ latticeSegmentDist_eq_zero_iff.mp (hzero i)
  have hcyc := isCyclicPlanarFanRays_iff.mp h
  let i0 : Fin c := ⟨0, by have := hcyc.1; omega⟩
  have hdet0 := (isRegular_planarCyclicFan_iff h).mp hreg i0
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hmu_eq : ∀ i : Fin c, cyclicCircumscribingVertex r S hS i =
      cyclicCircumscribingVertex r S hS i0 := by
    have hby_val : ∀ k : ℕ, (hk : k < c) →
        cyclicCircumscribingVertex r S hS ⟨k, hk⟩ = cyclicCircumscribingVertex r S hS i0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn; have hprev : cyclicPrev (⟨n + 1, hn⟩ : Fin c) = ⟨n, by omega⟩ := by
          ext; simp only [cyclicPrev_val, show n + 1 + c - 1 = n + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : n < c)]
        rw [← hall_eq ⟨n + 1, hn⟩, hprev, ih (by omega)]
    exact fun i ↦ hby_val i.val i.isLt
  have hconst_dot : ∀ m ∈ S, ∀ i : Fin c, planarDot m (r i) = toricSupportMin S hS (r i) := by
    intro m hm i; set μ := cyclicCircumscribingVertex r S hS i0
    have hge_all : ∀ j : Fin c, 0 ≤ planarDot (m - μ) (r j) := fun j ↦ by
      rw [planarDot_sub_left, ← hmu_eq j, cyclicCircumscribingVertex_def,
        planarDot_circumscribingVertex_left ((isRegular_planarCyclicFan_iff h).mp hreg j)]
      exact sub_nonneg.mpr (toricSupportMin_le S hS (r j) hm)
    obtain ⟨j, hj⟩ := hcyc.2.2.2.2.1 (-intCastVec (m - μ))
    obtain ⟨s, t, hs, ht, hcomb⟩ := mem_planarTwoRayCone_iff_exists.mp
      (by rwa [planarCyclicMaxCone_def] at hj)
    have hdot_le : planarDot (m - μ) (m - μ) ≤ 0 := by
      have h0 := congrFun hcomb 0; have h1 := congrFun hcomb 1
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply,
        Pi.sub_apply, Int.cast_sub] at h0 h1
      have hreal : ((planarDot (m - μ) (m - μ) : ℤ) : ℝ) =
          -(s * (planarDot (m - μ) (r j) : ℝ) +
            t * (planarDot (m - μ) (r (cyclicNext j)) : ℝ)) := by
        simp only [planarDot_def, Int.cast_add, Int.cast_mul, Pi.sub_apply, Int.cast_sub]
        linear_combination -(m 0 - μ 0 : ℝ) * h0 - (m 1 - μ 1 : ℝ) * h1
      have hnn := add_nonneg (mul_nonneg hs (Int.cast_nonneg (hge_all j)))
        (mul_nonneg ht (Int.cast_nonneg (hge_all (cyclicNext j))))
      exact_mod_cast (show ((planarDot (m - μ) (m - μ) : ℤ) : ℝ) ≤ 0 by linarith)
    have hzero_vec : m - μ = 0 := by
      rw [planarDot_def] at hdot_le
      have : (m - μ) 0 = 0 := by nlinarith
      have : (m - μ) 1 = 0 := by nlinarith
      ext k; fin_cases k <;> assumption
    rw [sub_eq_zero.mp hzero_vec, ← hmu_eq i, cyclicCircumscribingVertex_def,
      planarDot_circumscribingVertex_left ((isRegular_planarCyclicFan_iff h).mp hreg i)]
  have hm1 := (circumscribingVertex_unique hdet0).unique
    ⟨hconst_dot m₁ hm₁ i0, hconst_dot m₁ hm₁ (cyclicNext i0)⟩
    ⟨planarDot_circumscribingVertex_left hdet0, planarDot_circumscribingVertex_right hdet0⟩
  have hm2 := (circumscribingVertex_unique hdet0).unique
    ⟨hconst_dot m₂ hm₂ i0, hconst_dot m₂ hm₂ (cyclicNext i0)⟩
    ⟨planarDot_circumscribingVertex_left hdet0, planarDot_circumscribingVertex_right hdet0⟩
  exact hne (hm1.trans hm2.symm)

/-- Concrete witness for `latticeSegmentDist`: a diagonal segment from `(0, 0)` to `(2, 2)` has
lattice length `2`, whereas the trivial segment from `(0, 0)` to `(0, 0)` has lattice length `0`. -/
theorem latticeSegmentDist_witness :
    latticeSegmentDist ![0, 0] ![2, 2] = 2 ∧ latticeSegmentDist ![0, 0] ![0, 0] = 0 :=
  ⟨by decide, by simp⟩

/-- Concrete witness for `toricAnticanonicalDeg`: a singleton support `{(0, 0)}` (monomial) on
$\mathbb{P}^2$ has anticanonical degree `0`. -/
theorem toricAnticanonicalDeg_singleton_zero_witness :
    toricAnticanonicalDeg stdProjPlaneRays {![0, 0]} (Finset.singleton_nonempty _) = 0 := by
  have hcyc : IsCyclicPlanarFanRays stdProjPlaneRays :=
    isFakeProjPlaneRays_stdProjPlane.isCyclicPlanarFanRays
  have hreg : (planarCyclicFan hcyc).IsRegular :=
    (isRegular_planarCyclicFan_iff hcyc).2 fun i ↦ by fin_cases i <;> decide
  rw [toricAnticanonicalDeg_eq_sum_edgeDist hcyc hreg, Fin.sum_univ_three]
  have hm : ∀ v : Fin 2 → ℤ,
      toricSupportMin {![0, 0]} (Finset.singleton_nonempty _) v = 0 := fun v ↦
    (toricSupportMin_eq_iff _ _ v 0).2 ⟨by simp [planarDot_def], ![0, 0], by simp,
      by simp [planarDot_def]⟩
  have hmu : ∀ i : Fin 3,
      cyclicCircumscribingVertex stdProjPlaneRays {![0, 0]} (Finset.singleton_nonempty _) i =
        ![0, 0] := fun i ↦ by
    fin_cases i <;>
      simp only [cyclicCircumscribingVertex_def, circumscribingVertex_def, hm] <;> decide
  simp [cyclicEdgeDist_def, hmu]
end PerimeterFormula
end TauCeti.Toric
