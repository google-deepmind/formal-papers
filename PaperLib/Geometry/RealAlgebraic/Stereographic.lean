module

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Geometry.RealAlgebraic.Nash.LocallySemialgebraic
public import TauCeti.LinearAlgebra.Projectivization.Projector

/-!
# Stereographic Nash Compactification and Projective Projector Models

Coordinate stereographic projection between $\mathbb{R}^n$ (`Fin n → ℝ`) and the compact real
algebraic unit sphere $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ (`TauCeti.unitSphereLocus`),
characterizing global semialgebraicity (`TauCeti.IsSemialgebraic`) via local semialgebraicity at
the north pole and linking antipodally invariant subsets of $\mathbb{S}^n$ to the rank-one
projector model of real projective space (`TauCeti.projectorLocus`).

## Main declarations

* `TauCeti.unitSphereLocus`, `TauCeti.northPoleVec`, `TauCeti.stereoNorthInv`,
  `TauCeti.stereoSouthInv`, `TauCeti.stereoNorthFwd`, `TauCeti.stereoSouthFwd`,
  `TauCeti.stereoTransition`: unit sphere locus, north pole, stereographic charts, and chart
  inversion.
* `TauCeti.onePointHomeomorphUnitSphereLocus`: homeomorphism `OnePoint (Fin n → ℝ) ≃ₜ
  unitSphereLocus n` sending `OnePoint.infty` to `northPoleVec n`.
* `TauCeti.isSemialgebraic_tfae_stereoNorthInv`, `TauCeti.sphereOuterProd`: global semialgebraicity
  criterion at $e_0$ and $2$-to-$1$ outer-product map onto `TauCeti.projectorLocus`.

## References

* Lalla Btissam Drissi, El Hassan Saidi, Mosto Bousmina, Omar Fassi-Fehri, *Magnetic Skyrmions:
  Theory and Applications*, arXiv:2207.02892 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix Metric MvPolynomial Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Coordinate stereographic maps, unit sphere locus, and chart inversion -/

/-- The unit sphere locus $\mathbb{S}^n = \{u \in \mathbb{R}^{n+1} \mid \sum_{k=0}^n u_k^2 = 1\}$
in `Fin (n + 1) → ℝ`. -/
def unitSphereLocus (n : ℕ) : Set (Fin (n + 1) → ℝ) := {u | ∑ k, u k ^ 2 = 1}

/-- Explicit set-builder formula for `TauCeti.unitSphereLocus`. -/
theorem unitSphereLocus_def (n : ℕ) : unitSphereLocus n = {u | ∑ k, u k ^ 2 = 1} := by rfl

/-- Membership characterization for `TauCeti.unitSphereLocus`: $u \in \mathbb{S}^n$ iff
$\sum_k u_k^2 = 1$. -/
@[simp, grind =]
theorem mem_unitSphereLocus_iff {n : ℕ} {u : Fin (n + 1) → ℝ} :
    u ∈ unitSphereLocus n ↔ ∑ k, u k ^ 2 = 1 := Iff.rfl

/-- Negation preserves membership in `unitSphereLocus n`. -/
theorem neg_mem_unitSphereLocus_iff {n : ℕ} {u : Fin (n + 1) → ℝ} :
    -u ∈ unitSphereLocus n ↔ u ∈ unitSphereLocus n := by simp [mem_unitSphereLocus_iff]

/-- The north-pole basis vector $e_0 = (1, 0, \dots, 0) \in \mathbb{R}^{n+1}$. -/
def northPoleVec (n : ℕ) : Fin (n + 1) → ℝ := Fin.cons 1 0

/-- Explicit `Fin.cons` formula for `TauCeti.northPoleVec`. -/
theorem northPoleVec_def (n : ℕ) : northPoleVec n = Fin.cons 1 0 := by rfl

/-- The $0$-th coordinate of `TauCeti.northPoleVec n` is $1$. -/
@[simp, grind =]
theorem northPoleVec_zero (n : ℕ) : northPoleVec n 0 = 1 := by rfl

/-- Every successor coordinate of `TauCeti.northPoleVec n` is $0$. -/
@[simp, grind =]
theorem northPoleVec_succ (n : ℕ) (j : Fin n) : northPoleVec n j.succ = 0 := by rfl

/-- The north pole $e_0$ lies on $\mathbb{S}^n$. -/
theorem northPoleVec_mem_unitSphereLocus (n : ℕ) : northPoleVec n ∈ unitSphereLocus n := by
  simp [mem_unitSphereLocus_iff, Fin.sum_univ_succ]

/-- The south pole $-e_0$ lies on $\mathbb{S}^n$. -/
theorem neg_northPoleVec_mem_unitSphereLocus (n : ℕ) : -northPoleVec n ∈ unitSphereLocus n := by
  rw [neg_mem_unitSphereLocus_iff]; exact northPoleVec_mem_unitSphereLocus n

/-- Non-vacuity witness: the origin $0 \in \mathbb{R}^{n+1}$ does not lie on $\mathbb{S}^n$. -/
theorem zero_notMem_unitSphereLocus (n : ℕ) : (0 : Fin (n + 1) → ℝ) ∉ unitSphereLocus n := by
  simp [mem_unitSphereLocus_iff]

/-- North-pole inverse stereographic map $\sigma_+^{-1}$. -/
def stereoNorthInv (n : ℕ) (w : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons ((∑ j, w j ^ 2 - 4) / (∑ j, w j ^ 2 + 4)) (fun j ↦ 4 * w j / (∑ k, w k ^ 2 + 4))

/-- Explicit `Fin.cons` formula for `TauCeti.stereoNorthInv`. -/
theorem stereoNorthInv_def (n : ℕ) (w : Fin n → ℝ) :
    stereoNorthInv n w = Fin.cons ((∑ j, w j ^ 2 - 4) / (∑ j, w j ^ 2 + 4))
      (fun j ↦ 4 * w j / (∑ k, w k ^ 2 + 4)) := by rfl

/-- The $0$-th coordinate of `TauCeti.stereoNorthInv n w`. -/
@[simp, grind =]
theorem stereoNorthInv_zero (n : ℕ) (w : Fin n → ℝ) :
    stereoNorthInv n w 0 = (∑ j, w j ^ 2 - 4) / (∑ j, w j ^ 2 + 4) := by rfl

/-- Successor coordinate evaluation of `TauCeti.stereoNorthInv n w`. -/
@[simp, grind =]
theorem stereoNorthInv_succ (n : ℕ) (w : Fin n → ℝ) (j : Fin n) :
    stereoNorthInv n w j.succ = 4 * w j / (∑ k, w k ^ 2 + 4) := by rfl

/-- South-pole inverse stereographic map $\sigma_-^{-1}$. -/
def stereoSouthInv (n : ℕ) (w : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons ((4 - ∑ j, w j ^ 2) / (∑ j, w j ^ 2 + 4)) (fun j ↦ 4 * w j / (∑ k, w k ^ 2 + 4))

/-- Explicit `Fin.cons` formula for `TauCeti.stereoSouthInv`. -/
theorem stereoSouthInv_def (n : ℕ) (w : Fin n → ℝ) :
    stereoSouthInv n w = Fin.cons ((4 - ∑ j, w j ^ 2) / (∑ j, w j ^ 2 + 4))
      (fun j ↦ 4 * w j / (∑ k, w k ^ 2 + 4)) := by rfl

/-- The $0$-th coordinate of `TauCeti.stereoSouthInv n w`. -/
@[simp, grind =]
theorem stereoSouthInv_zero (n : ℕ) (w : Fin n → ℝ) :
    stereoSouthInv n w 0 = (4 - ∑ j, w j ^ 2) / (∑ j, w j ^ 2 + 4) := by rfl

/-- Successor coordinate evaluation of `TauCeti.stereoSouthInv n w`. -/
@[simp, grind =]
theorem stereoSouthInv_succ (n : ℕ) (w : Fin n → ℝ) (j : Fin n) :
    stereoSouthInv n w j.succ = 4 * w j / (∑ k, w k ^ 2 + 4) := by rfl

/-- North-pole forward stereographic map $\sigma_+$. -/
def stereoNorthFwd (n : ℕ) (u : Fin (n + 1) → ℝ) : Fin n → ℝ := fun j ↦ 2 * u j.succ / (1 - u 0)

/-- Explicit coordinate formula for `TauCeti.stereoNorthFwd`. -/
theorem stereoNorthFwd_def (n : ℕ) (u : Fin (n + 1) → ℝ) :
    stereoNorthFwd n u = fun j ↦ 2 * u j.succ / (1 - u 0) := by rfl

/-- Coordinate evaluation of `TauCeti.stereoNorthFwd n u`. -/
@[simp, grind =]
theorem stereoNorthFwd_apply (n : ℕ) (u : Fin (n + 1) → ℝ) (j : Fin n) :
    stereoNorthFwd n u j = 2 * u j.succ / (1 - u 0) := by rfl

/-- South-pole forward stereographic map $\sigma_-$. -/
def stereoSouthFwd (n : ℕ) (u : Fin (n + 1) → ℝ) : Fin n → ℝ := fun j ↦ 2 * u j.succ / (1 + u 0)

/-- Explicit coordinate formula for `TauCeti.stereoSouthFwd`. -/
theorem stereoSouthFwd_def (n : ℕ) (u : Fin (n + 1) → ℝ) :
    stereoSouthFwd n u = fun j ↦ 2 * u j.succ / (1 + u 0) := by rfl

/-- Coordinate evaluation of `TauCeti.stereoSouthFwd n u`. -/
@[simp, grind =]
theorem stereoSouthFwd_apply (n : ℕ) (u : Fin (n + 1) → ℝ) (j : Fin n) :
    stereoSouthFwd n u j = 2 * u j.succ / (1 + u 0) := by rfl

/-- Stereographic transition inversion $\iota_{\mathrm{st}}(w)_j = 4 w_j / \sum_k w_k^2$. -/
def stereoTransition (n : ℕ) (w : Fin n → ℝ) : Fin n → ℝ := fun j ↦ 4 * w j / (∑ k, w k ^ 2)

/-- Explicit coordinate formula for `TauCeti.stereoTransition`. -/
theorem stereoTransition_def (n : ℕ) (w : Fin n → ℝ) :
    stereoTransition n w = fun j ↦ 4 * w j / (∑ k, w k ^ 2) := by rfl

/-- Coordinate evaluation of `TauCeti.stereoTransition n w`. -/
@[simp, grind =]
theorem stereoTransition_apply (n : ℕ) (w : Fin n → ℝ) (j : Fin n) :
    stereoTransition n w j = 4 * w j / (∑ k, w k ^ 2) := by rfl

/-! ### Algebraic, Euclidean, and topological properties of the unit sphere and charts -/

private lemma sum_sq_add_four_pos {n : ℕ} (w : Fin n → ℝ) : 0 < ∑ j, w j ^ 2 + 4 := by
  have h0 : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j); linarith

private lemma sum_sq_add_four_ne_zero {n : ℕ} (w : Fin n → ℝ) : ∑ j, w j ^ 2 + 4 ≠ 0 :=
  (sum_sq_add_four_pos w).ne'

private lemma sum_sq_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < ∑ k, v k ^ 2 := by
  by_contra hle; push Not at hle
  have h0 : ∑ k, v k ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k))
  refine hv (funext fun k ↦ sq_eq_zero_iff.1 ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (v i)).1 h0 k (Finset.mem_univ k)

private lemma sum_sq_ne_zero_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    ∑ k, v k ^ 2 ≠ 0 := (sum_sq_pos_of_ne_zero hv).ne'

/-- For every $n \in \mathbb{N}$, the unit sphere locus $\mathbb{S}^n$ is nonempty. -/
theorem unitSphereLocus_nonempty (n : ℕ) : (unitSphereLocus n).Nonempty :=
  ⟨northPoleVec n, northPoleVec_mem_unitSphereLocus n⟩

/-- The unit sphere locus $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is cut out by the principal
ideal generated by $\sum_{k=0}^n X_k^2 - 1$. -/
theorem unitSphereLocus_eq_zeroLocus (n : ℕ) :
    unitSphereLocus n =
      MvPolynomial.zeroLocus ℝ
        (Ideal.span ({∑ k : Fin (n + 1), X k ^ 2 - 1} : Set (MvPolynomial (Fin (n + 1)) ℝ))) := by
  ext u
  simp only [mem_unitSphereLocus_iff, MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton]
  refine ⟨?_, fun hu ↦ by simpa [sub_eq_zero] using hu _ dvd_rfl⟩
  rintro hu p ⟨q, rfl⟩; simp [hu]

/-- The unit sphere locus $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is an affine algebraic set. -/
theorem isAlgebraicSet_unitSphereLocus (n : ℕ) :
    MvPolynomial.IsAlgebraicSet ℝ (unitSphereLocus n) :=
  ⟨_, unitSphereLocus_eq_zeroLocus n⟩

/-- The unit sphere locus $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is semialgebraic. -/
theorem isSemialgebraic_unitSphereLocus (n : ℕ) : IsSemialgebraic (unitSphereLocus n) :=
  (isAlgebraicSet_unitSphereLocus n).isSemialgebraic

/-- The unit sphere locus $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is real-analytic. -/
theorem isRealAnalyticSet_unitSphereLocus (n : ℕ) : IsRealAnalyticSet (unitSphereLocus n) :=
  (isAlgebraicSet_unitSphereLocus n).isRealAnalyticSet

/-- The unit sphere locus $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is closed. -/
theorem isClosed_unitSphereLocus (n : ℕ) : IsClosed (unitSphereLocus n) :=
  (isAlgebraicSet_unitSphereLocus n).isClosed

/-- The unit sphere locus $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is bounded. -/
theorem isBounded_unitSphereLocus (n : ℕ) : Bornology.IsBounded (unitSphereLocus n) := by
  rw [isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun u hu ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]; intro k
  have hk2 : u k ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ k)).trans_eq
      (mem_unitSphereLocus_iff.1 hu)
  simpa [Real.norm_eq_abs] using abs_le_one_iff_mul_self_le_one.2 (by simpa [sq] using hk2)

/-- The unit sphere locus $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is compact. -/
theorem isCompact_unitSphereLocus (n : ℕ) : IsCompact (unitSphereLocus n) :=
  isCompact_of_isClosed_isBounded (isClosed_unitSphereLocus n) (isBounded_unitSphereLocus n)

/-- The subtype `unitSphereLocus n` is a compact topological space. -/
instance instCompactSpaceUnitSphereLocus (n : ℕ) : CompactSpace (unitSphereLocus n) :=
  isCompact_iff_compactSpace.1 (isCompact_unitSphereLocus n)

/-- Under `WithLp.toLp 2`, $u$ lies in `Metric.sphere 0 1` iff $u \in \mathbb{S}^n$. -/
theorem mem_sphere_toLp_iff_mem_unitSphereLocus {n : ℕ} {u : Fin (n + 1) → ℝ} :
    WithLp.toLp 2 u ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔
      u ∈ unitSphereLocus n := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, mem_unitSphereLocus_iff]
  simp [Real.norm_eq_abs, sq_abs]

/-- The preimage of the Euclidean $L^2$ unit sphere under `WithLp.toLp 2` is `unitSphereLocus n`. -/
theorem preimage_toLp_sphere_eq_unitSphereLocus (n : ℕ) :
    (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹'
      sphere 0 1 = unitSphereLocus n := by ext u; exact mem_sphere_toLp_iff_mem_unitSphereLocus

/-- Under the Euclidean $L^2$ norm, `northPoleVec n` has unit norm. -/
@[simp]
theorem norm_toLp_northPoleVec (n : ℕ) : ‖WithLp.toLp 2 (northPoleVec n)‖ = 1 := by
  rw [← mem_sphere_zero_iff_norm, mem_sphere_toLp_iff_mem_unitSphereLocus]
  exact northPoleVec_mem_unitSphereLocus n

/-- Under the Euclidean $L^2$ inner product, `(northPoleVec n)ᗮ` is cut out by $x_0 = 0$. -/
theorem mem_orthogonal_toLp_northPoleVec_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ (ℝ ∙ WithLp.toLp 2 (northPoleVec n))ᗮ ↔ x.ofLp 0 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp [northPoleVec_def, dotProduct, Fin.sum_univ_succ]

/-- Bridge to Mathlib's `stereoInvFunAux`: under `WithLp.toLp 2` and `Fin.cons 0`, `stereoNorthInv`
agrees with `stereoInvFunAux` centered at `northPoleVec n`. -/
theorem stereoNorthInv_toLp_eq_stereoInvFunAux (n : ℕ) (w : Fin n → ℝ) :
    WithLp.toLp 2 (stereoNorthInv n w) =
      stereoInvFunAux (WithLp.toLp 2 (northPoleVec n)) (WithLp.toLp 2 (Fin.cons 0 w)) := by
  have hnorm : ‖WithLp.toLp 2 (Fin.cons 0 w : Fin (n + 1) → ℝ)‖ ^ 2 = ∑ j, w j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  ext i; cases i using Fin.cases <;> simp [stereoInvFunAux, hnorm] <;> ring

/-- Bridge to Mathlib's `stereoToFun`: under `WithLp.toLp 2`, `stereoToFun` centered at
`northPoleVec n` sends `u` to `Fin.cons 0 (stereoNorthFwd n u)`. -/
theorem stereoToFun_northPoleVec_ofLp (n : ℕ) (u : Fin (n + 1) → ℝ) :
    ((stereoToFun (WithLp.toLp 2 (northPoleVec n)) (WithLp.toLp 2 u) :
      EuclideanSpace ℝ (Fin (n + 1))).ofLp) = Fin.cons 0 (stereoNorthFwd n u) := by
  have hv : ‖WithLp.toLp 2 (northPoleVec n)‖ = 1 := norm_toLp_northPoleVec n
  have hinner : ⟪WithLp.toLp 2 (northPoleVec n), WithLp.toLp 2 u⟫ = u 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [northPoleVec_def, dotProduct, Fin.sum_univ_succ]
  have hdecomp := (ℝ ∙ WithLp.toLp 2 (northPoleVec n)).starProjection_add_starProjection_orthogonal
    (WithLp.toLp 2 u)
  rw [Submodule.starProjection_unit_singleton ℝ hv, hinner] at hdecomp
  have hproj : ((ℝ ∙ WithLp.toLp 2 (northPoleVec n))ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 u) :
      EuclideanSpace ℝ (Fin (n + 1))) = WithLp.toLp 2 (Fin.cons 0 (Fin.tail u)) := by
    have heq : ((ℝ ∙ WithLp.toLp 2 (northPoleVec n))ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 u) :
        EuclideanSpace ℝ (Fin (n + 1))) =
        WithLp.toLp 2 u - u 0 • WithLp.toLp 2 (northPoleVec n) :=
      eq_sub_of_add_eq' hdecomp
    rw [heq]; ext i; cases i using Fin.cases <;> simp [Fin.tail]
  have hval : ((stereoToFun (WithLp.toLp 2 (northPoleVec n)) (WithLp.toLp 2 u) :
      EuclideanSpace ℝ (Fin (n + 1)))) =
      (2 / (1 - u 0)) • WithLp.toLp 2 (Fin.cons 0 (Fin.tail u)) := by
    rw [stereoToFun_apply, Submodule.coe_smul_of_tower, innerSL_apply_apply, hinner, hproj]
  rw [hval]; ext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.tail]; ring

/-! ### Chart inversion identities and one-point compactification -/

/-- Every point in the image of `stereoNorthInv n` lies on `unitSphereLocus n`. -/
theorem stereoNorthInv_mem_unitSphereLocus (n : ℕ) (w : Fin n → ℝ) :
    stereoNorthInv n w ∈ unitSphereLocus n := by
  have hden := sum_sq_add_four_ne_zero w
  simp only [mem_unitSphereLocus_iff, Fin.sum_univ_succ, stereoNorthInv_zero, stereoNorthInv_succ,
    div_pow, ← Finset.sum_div]
  rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hden)]
  have hmul : ∑ x, (4 * w x) ^ 2 = 16 * ∑ x, w x ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hmul]; ring

/-- The $0$-th coordinate of `stereoNorthInv n w` is strictly less than $1$. -/
theorem stereoNorthInv_zero_lt_one (n : ℕ) (w : Fin n → ℝ) : stereoNorthInv n w 0 < 1 := by
  rw [stereoNorthInv_zero, div_lt_one (sum_sq_add_four_pos w)]; linarith

/-- `stereoNorthInv n w` never hits the north pole `northPoleVec n`. -/
theorem stereoNorthInv_ne_northPoleVec (n : ℕ) (w : Fin n → ℝ) :
    stereoNorthInv n w ≠ northPoleVec n := by
  intro h; have h0 := congrFun h 0; have hlt := stereoNorthInv_zero_lt_one n w
  simp only [northPoleVec_zero] at h0; linarith

/-- Forward north-pole stereographic projection is a left inverse to `stereoNorthInv n`. -/
@[simp]
theorem stereoNorthFwd_stereoNorthInv (n : ℕ) (w : Fin n → ℝ) :
    stereoNorthFwd n (stereoNorthInv n w) = w := by
  have hden := sum_sq_add_four_ne_zero w; funext j
  simp only [stereoNorthFwd_apply, stereoNorthInv_zero, stereoNorthInv_succ]; field_simp; ring

/-- `stereoNorthInv n` is injective on `Fin n → ℝ`. -/
theorem stereoNorthInv_injective (n : ℕ) : Function.Injective (stereoNorthInv n) :=
  Function.LeftInverse.injective (stereoNorthFwd_stereoNorthInv n)

/-- On $\mathbb{S}^n$, $u = e_0$ if and only if $u_0 = 1$. -/
theorem eq_northPoleVec_iff_of_mem_unitSphereLocus {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) : u = northPoleVec n ↔ u 0 = 1 := by
  refine ⟨fun h ↦ by simp [h], fun hu0 ↦ ?_⟩
  have hsum : ∑ j : Fin n, u j.succ ^ 2 = 0 := by
    have h1 : u 0 ^ 2 + ∑ j : Fin n, u j.succ ^ 2 = 1 := by
      simpa [mem_unitSphereLocus_iff, Fin.sum_univ_succ] using hu
    rw [hu0] at h1; linarith
  have hj : ∀ j : Fin n, u j.succ = 0 := fun j ↦ sq_eq_zero_iff.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (u i.succ)).1 hsum j (Finset.mem_univ j)
  ext i; cases i using Fin.cases with | zero => simp [hu0] | succ j => simp [hj j]

/-- On $\mathbb{S}^n$ where $u_0 \ne 1$, `stereoNorthInv n` is a right inverse to
`stereoNorthFwd n`. -/
theorem stereoNorthInv_stereoNorthFwd_of_ne_one {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) (h0 : u 0 ≠ 1) : stereoNorthInv n (stereoNorthFwd n u) = u := by
  have h1 : 1 - u 0 ≠ 0 := sub_ne_zero.2 h0.symm
  have htail : ∑ j : Fin n, u j.succ ^ 2 = 1 - u 0 ^ 2 := by
    have hs : u 0 ^ 2 + ∑ j : Fin n, u j.succ ^ 2 = 1 := by
      simpa [mem_unitSphereLocus_iff, Fin.sum_univ_succ] using hu
    linarith
  have hw2 : ∑ j : Fin n, stereoNorthFwd n u j ^ 2 = 4 * (1 + u 0) / (1 - u 0) := by
    have hsum : ∑ j : Fin n, stereoNorthFwd n u j ^ 2 =
        (4 * ∑ j : Fin n, u j.succ ^ 2) / (1 - u 0) ^ 2 := by
      simp only [stereoNorthFwd_apply, div_pow, ← Finset.sum_div, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, htail]; field_simp; ring
  ext i; cases i using Fin.cases with
  | zero => rw [stereoNorthInv_zero, hw2]; field_simp; ring
  | succ j => rw [stereoNorthInv_succ, hw2, stereoNorthFwd_apply]; field_simp; ring

/-- On $\mathbb{S}^n \setminus \{e_0\}$, `stereoNorthInv n` is a right inverse to
`stereoNorthFwd n`. -/
theorem stereoNorthInv_stereoNorthFwd {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) (hne : u ≠ northPoleVec n) :
    stereoNorthInv n (stereoNorthFwd n u) = u :=
  stereoNorthInv_stereoNorthFwd_of_ne_one hu
    (mt (eq_northPoleVec_iff_of_mem_unitSphereLocus hu).2 hne)

/-- Antipodal relation $-\sigma_+^{-1}(w) = \sigma_-^{-1}(-w)$ for all $w \in \mathbb{R}^n$. -/
theorem neg_stereoNorthInv (n : ℕ) (w : Fin n → ℝ) :
    -stereoNorthInv n w = stereoSouthInv n (-w) := by
  ext i; cases i using Fin.cases <;>
    simp only [Pi.neg_apply, stereoNorthInv_zero, stereoSouthInv_zero, stereoNorthInv_succ,
      stereoSouthInv_succ, even_two.neg_pow] <;> ring

/-- Every point in the image of `stereoSouthInv n` lies on `unitSphereLocus n`. -/
theorem stereoSouthInv_mem_unitSphereLocus (n : ℕ) (w : Fin n → ℝ) :
    stereoSouthInv n w ∈ unitSphereLocus n := by
  have h := neg_mem_unitSphereLocus_iff.2 (stereoNorthInv_mem_unitSphereLocus n (-w))
  rwa [neg_stereoNorthInv, neg_neg] at h

/-- The $0$-th coordinate of `stereoSouthInv n w` is strictly greater than $-1$. -/
theorem neg_one_lt_stereoSouthInv_zero (n : ℕ) (w : Fin n → ℝ) : -1 < stereoSouthInv n w 0 := by
  have h := stereoNorthInv_zero_lt_one n (-w)
  have hneg := congrFun (neg_stereoNorthInv n (-w)) 0
  simp only [Pi.neg_apply, neg_neg] at hneg; linarith

/-- `stereoSouthInv n w` never hits the south pole `-northPoleVec n`. -/
theorem stereoSouthInv_ne_neg_northPoleVec (n : ℕ) (w : Fin n → ℝ) :
    stereoSouthInv n w ≠ -northPoleVec n := by
  intro h; have h0 := congrFun h 0; have hgt := neg_one_lt_stereoSouthInv_zero n w
  simp only [Pi.neg_apply, northPoleVec_zero] at h0; linarith

/-- Forward south-pole stereographic projection is a left inverse to `stereoSouthInv n`. -/
@[simp]
theorem stereoSouthFwd_stereoSouthInv (n : ℕ) (w : Fin n → ℝ) :
    stereoSouthFwd n (stereoSouthInv n w) = w := by
  have hden := sum_sq_add_four_ne_zero w; funext j
  simp only [stereoSouthFwd_apply, stereoSouthInv_zero, stereoSouthInv_succ]; field_simp; ring

/-- `stereoSouthInv n` is injective on `Fin n → ℝ`. -/
theorem stereoSouthInv_injective (n : ℕ) : Function.Injective (stereoSouthInv n) :=
  Function.LeftInverse.injective (stereoSouthFwd_stereoSouthInv n)

/-- On $\mathbb{S}^n$, $u = -e_0$ if and only if $u_0 = -1$. -/
theorem eq_neg_northPoleVec_iff_of_mem_unitSphereLocus {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) : u = -northPoleVec n ↔ u 0 = -1 := by
  have h := eq_northPoleVec_iff_of_mem_unitSphereLocus (neg_mem_unitSphereLocus_iff.2 hu)
  rwa [neg_eq_iff_eq_neg, Pi.neg_apply, neg_eq_iff_eq_neg] at h

/-- On $\mathbb{S}^n$ where $u_0 \ne -1$, `stereoSouthInv n` is a right inverse to
`stereoSouthFwd n`. -/
theorem stereoSouthInv_stereoSouthFwd_of_ne_neg_one {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) (h0 : u 0 ≠ -1) : stereoSouthInv n (stereoSouthFwd n u) = u := by
  have hu' : (-u) 0 ≠ 1 := fun h ↦ h0 (by simp only [Pi.neg_apply] at h; linarith)
  have h := stereoNorthInv_stereoNorthFwd_of_ne_one (neg_mem_unitSphereLocus_iff.2 hu) hu'
  have hfwd : stereoNorthFwd n (-u) = -stereoSouthFwd n u := by
    funext j; simp only [stereoNorthFwd_apply, stereoSouthFwd_apply, Pi.neg_apply, sub_neg_eq_add]
    ring
  rw [hfwd] at h; have hneg := neg_stereoNorthInv n (-stereoSouthFwd n u)
  rw [neg_neg, h, neg_neg] at hneg; exact hneg.symm

/-- On $\mathbb{S}^n \setminus \{-e_0\}$, `stereoSouthInv n` is a right inverse to
`stereoSouthFwd n`. -/
theorem stereoSouthInv_stereoSouthFwd {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) (hne : u ≠ -northPoleVec n) :
    stereoSouthInv n (stereoSouthFwd n u) = u :=
  stereoSouthInv_stereoSouthFwd_of_ne_neg_one hu
    (mt (eq_neg_northPoleVec_iff_of_mem_unitSphereLocus hu).2 hne)

/-! ### Semialgebraic, Nash, and chart-transition properties -/

/-- `stereoNorthInv n` is a global semialgebraic map $\mathbb{R}^n \to \mathbb{R}^{n+1}$. -/
theorem isSemialgebraicMap_stereoNorthInv (n : ℕ) : IsSemialgebraicMap (stereoNorthInv n) := by
  rw [← isSemialgebraicOn_univ]
  let S : MvPolynomial (Fin n ⊕ Fin (n + 1)) ℝ := ∑ j : Fin n, X (.inl j) ^ 2
  refine isSemialgebraicOn_of_forall_eq_iff isSemialgebraic_univ
    (Fin.cons ((S + 4) * X (.inr 0) - (S - 4))
      fun j ↦ (S + 4) * X (.inr j.succ) - 4 * X (.inl j)) fun w _ u ↦ ?_
  have hden := sum_sq_add_four_ne_zero w
  have hS : eval (Sum.elim w u) S = ∑ j, w j ^ 2 := by simp [S]
  rw [funext_iff]; refine forall_congr' fun k ↦ ?_
  cases k using Fin.cases <;>
    simp only [stereoNorthInv_zero, stereoNorthInv_succ, Fin.cons_zero, Fin.cons_succ, map_sub,
      map_mul, map_add, hS, eval_X, Sum.elim_inr, Sum.elim_inl, map_ofNat, div_eq_iff hden,
      sub_eq_zero] <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `stereoSouthInv n` is a global semialgebraic map $\mathbb{R}^n \to \mathbb{R}^{n+1}$. -/
theorem isSemialgebraicMap_stereoSouthInv (n : ℕ) : IsSemialgebraicMap (stereoSouthInv n) := by
  have heq : stereoSouthInv n =
      -(stereoNorthInv n ∘ fun w : Fin n → ℝ ↦ fun j ↦ eval w (-X j)) := by
    funext w; simp only [Pi.neg_apply, Function.comp_apply, map_neg, eval_X]
    have h := neg_stereoNorthInv n (-w); rw [neg_neg] at h; exact h.symm
  rw [heq]; exact ((isSemialgebraicMap_stereoNorthInv n).comp_eval _).neg

/-- Every coordinate of `stereoNorthInv n` is a Nash germ at every point $w \in \mathbb{R}^n$. -/
theorem isNashAt_stereoNorthInv (n : ℕ) (w : Fin n → ℝ) (i : Fin (n + 1)) :
    IsNashAt (fun y ↦ stereoNorthInv n y i) w := by
  have hsum : IsNashAt (fun y : Fin n → ℝ ↦ ∑ j, y j ^ 2) w :=
    Finset.fun_isNashAt_sum _ fun j _ ↦ (isNashAt_apply j).fun_pow 2
  have hden := sum_sq_add_four_ne_zero w
  cases i using Fin.cases with
  | zero =>
    simp only [stereoNorthInv_zero]
    exact (hsum.fun_sub (isNashAt_const 4)).fun_div (hsum.fun_add (isNashAt_const 4)) hden
  | succ j =>
    simp only [stereoNorthInv_succ]
    exact ((isNashAt_const 4).fun_mul (isNashAt_apply j)).fun_div
      (hsum.fun_add (isNashAt_const 4)) hden

/-- Every coordinate of `stereoSouthInv n` is a Nash germ at every point $w \in \mathbb{R}^n$. -/
theorem isNashAt_stereoSouthInv (n : ℕ) (w : Fin n → ℝ) (i : Fin (n + 1)) :
    IsNashAt (fun y ↦ stereoSouthInv n y i) w := by
  have h : (fun y ↦ stereoSouthInv n y i) = fun y ↦ -stereoNorthInv n (-y) i :=
    funext fun y ↦ by simpa using (congrFun (neg_stereoNorthInv n (-y)) i).symm
  rw [h]; exact ((isNashAt_stereoNorthInv n (-w) i).comp fun j ↦ (isNashAt_apply j).fun_neg).fun_neg

private lemma isSemialgebraicOn_stereoFwdAux (n : ℕ) (c : ℝ) :
    IsSemialgebraicOn (fun u : Fin (n + 1) → ℝ ↦ fun j : Fin n ↦ 2 * u j.succ / (1 + c * u 0))
      {u : Fin (n + 1) → ℝ | 1 + c * u 0 ≠ 0} := by
  have hdom : IsSemialgebraic {u : Fin (n + 1) → ℝ | 1 + c * u 0 ≠ 0} := by
    convert isSemialgebraic_eval_ne_zero (1 + C c * X 0 : MvPolynomial (Fin (n + 1)) ℝ) using 1
    ext u; simp
  refine isSemialgebraicOn_of_forall_eq_iff hdom
    (fun j ↦ (1 + C c * X (.inl 0)) * X (.inr j) - 2 * X (.inl j.succ)) fun u hu w ↦ ?_
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  simp only [map_sub, map_mul, map_add, map_one, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr,
    map_ofNat, div_eq_iff hu, sub_eq_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `stereoNorthFwd n` is semialgebraic on $\{u \in \mathbb{R}^{n+1} \mid u_0 \ne 1\}$. -/
theorem isSemialgebraicOn_stereoNorthFwd (n : ℕ) :
    IsSemialgebraicOn (stereoNorthFwd n) {u : Fin (n + 1) → ℝ | u 0 ≠ 1} := by
  have hdom : {u : Fin (n + 1) → ℝ | 1 + (-1 : ℝ) * u 0 ≠ 0} = {u | u 0 ≠ 1} := by
    ext u; exact ⟨fun h h0 ↦ h (by linarith), fun h h0 ↦ h (by linarith)⟩
  refine (hdom ▸ isSemialgebraicOn_stereoFwdAux n (-1)).congr fun u _ ↦ ?_
  funext j; simp [stereoNorthFwd_apply, sub_eq_add_neg]

/-- Every coordinate of `stereoNorthFwd n` is a Nash germ at every $u$ with $u_0 \ne 1$. -/
theorem isNashAt_stereoNorthFwd (n : ℕ) {u : Fin (n + 1) → ℝ} (hu : u 0 ≠ 1) (j : Fin n) :
    IsNashAt (fun v ↦ stereoNorthFwd n v j) u := by
  simp only [stereoNorthFwd_apply]
  exact ((isNashAt_const 2).fun_mul (isNashAt_apply j.succ)).fun_div
    ((isNashAt_const 1).fun_sub (isNashAt_apply 0)) (sub_ne_zero.2 hu.symm)

/-- `stereoSouthFwd n` is semialgebraic on $\{u \in \mathbb{R}^{n+1} \mid u_0 \ne -1\}$. -/
theorem isSemialgebraicOn_stereoSouthFwd (n : ℕ) :
    IsSemialgebraicOn (stereoSouthFwd n) {u : Fin (n + 1) → ℝ | u 0 ≠ -1} := by
  have hdom : {u : Fin (n + 1) → ℝ | 1 + (1 : ℝ) * u 0 ≠ 0} = {u | u 0 ≠ -1} := by
    ext u; exact ⟨fun h h0 ↦ h (by linarith), fun h h0 ↦ h (by linarith)⟩
  refine (hdom ▸ isSemialgebraicOn_stereoFwdAux n 1).congr fun u _ ↦ ?_
  funext j; simp [stereoSouthFwd_apply]

/-- Every coordinate of `stereoSouthFwd n` is a Nash germ at every $u$ with $u_0 \ne -1$. -/
theorem isNashAt_stereoSouthFwd (n : ℕ) {u : Fin (n + 1) → ℝ} (hu : u 0 ≠ -1) (j : Fin n) :
    IsNashAt (fun v ↦ stereoSouthFwd n v j) u := by
  have hden : 1 + u 0 ≠ 0 := fun h0 ↦ hu (by linarith)
  simp only [stereoSouthFwd_apply]
  exact ((isNashAt_const 2).fun_mul (isNashAt_apply j.succ)).fun_div
    ((isNashAt_const 1).fun_add (isNashAt_apply 0)) hden

/-- `stereoTransition n` is semialgebraic on $\mathbb{R}^n \setminus \{0\}$. -/
theorem isSemialgebraicOn_stereoTransition (n : ℕ) :
    IsSemialgebraicOn (stereoTransition n) {w : Fin n → ℝ | w ≠ 0} := by
  have hdom : IsSemialgebraic {w : Fin n → ℝ | w ≠ 0} := by
    convert (isSemialgebraic_singleton (0 : Fin n → ℝ)).compl using 1; ext w; simp
  let S : MvPolynomial (Fin n ⊕ Fin n) ℝ := ∑ k : Fin n, X (.inl k) ^ 2
  refine isSemialgebraicOn_of_forall_eq_iff hdom
    (fun j ↦ S * X (.inr j) - 4 * X (.inl j)) fun w hw z ↦ ?_
  have hden := sum_sq_ne_zero_of_ne_zero hw
  have hS : eval (Sum.elim w z) S = ∑ k, w k ^ 2 := by simp [S]
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  simp only [stereoTransition_apply, map_sub, map_mul, hS, eval_X, Sum.elim_inr,
    Sum.elim_inl, map_ofNat, div_eq_iff hden, sub_eq_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every coordinate of `stereoTransition n` is a Nash germ at every $w \ne 0$. -/
theorem isNashAt_stereoTransition (n : ℕ) {w : Fin n → ℝ} (hw : w ≠ 0) (j : Fin n) :
    IsNashAt (fun y ↦ stereoTransition n y j) w := by
  have hsum : IsNashAt (fun y : Fin n → ℝ ↦ ∑ k, y k ^ 2) w :=
    Finset.fun_isNashAt_sum _ fun k _ ↦ (isNashAt_apply k).fun_pow 2
  simp only [stereoTransition_apply]
  exact ((isNashAt_const 4).fun_mul (isNashAt_apply j)).fun_div hsum
    (sum_sq_ne_zero_of_ne_zero hw)

/-- `stereoTransition n` is odd: $\iota_{\mathrm{st}}(-w) = -\iota_{\mathrm{st}}(w)$. -/
@[simp]
theorem stereoTransition_neg (n : ℕ) (w : Fin n → ℝ) :
    stereoTransition n (-w) = -stereoTransition n w := by
  funext j; simp only [stereoTransition_apply, Pi.neg_apply, even_two.neg_pow]; ring

/-- For $w \ne 0$, `stereoTransition n w` is nonzero. -/
theorem stereoTransition_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    stereoTransition n w ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw; rw [Pi.zero_apply] at hj; intro h0
  have hj0 := congrFun h0 j
  simp only [stereoTransition_apply, Pi.zero_apply, div_eq_zero_iff,
    sum_sq_ne_zero_of_ne_zero hw, or_false] at hj0
  exact hj (by linarith)

/-- Involution law: $\iota_{\mathrm{st}}(\iota_{\mathrm{st}}(w)) = w$ for every $w \ne 0$. -/
theorem stereoTransition_involutive {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    stereoTransition n (stereoTransition n w) = w := by
  have hden := sum_sq_ne_zero_of_ne_zero hw
  have hnorm : ∑ k, stereoTransition n w k ^ 2 = 16 / ∑ k, w k ^ 2 := by
    have hsum : ∑ k, stereoTransition n w k ^ 2 =
        (16 * ∑ k, w k ^ 2) / (∑ k, w k ^ 2) ^ 2 := by
      simp only [stereoTransition_apply, div_pow, ← Finset.sum_div, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; field_simp
  funext j; rw [stereoTransition_apply, hnorm, stereoTransition_apply]; field_simp; ring

/-- North-to-south chart transition $\sigma_-(\sigma_+^{-1}(w)) = \iota_{\mathrm{st}}(w)$. -/
theorem stereoSouthFwd_stereoNorthInv {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    stereoSouthFwd n (stereoNorthInv n w) = stereoTransition n w := by
  have hden := sum_sq_add_four_ne_zero w; have hw2 := sum_sq_ne_zero_of_ne_zero hw
  have h1 : 1 + stereoNorthInv n w 0 = 2 * (∑ k, w k ^ 2) / (∑ k, w k ^ 2 + 4) := by
    rw [stereoNorthInv_zero]; field_simp; ring
  funext j; rw [stereoSouthFwd_apply, h1, stereoNorthInv_succ, stereoTransition_apply]; field_simp

/-- South-to-north chart transition $\sigma_+(\sigma_-^{-1}(w)) = \iota_{\mathrm{st}}(w)$. -/
theorem stereoNorthFwd_stereoSouthInv {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    stereoNorthFwd n (stereoSouthInv n w) = stereoTransition n w := by
  have hden := sum_sq_add_four_ne_zero w; have hw2 := sum_sq_ne_zero_of_ne_zero hw
  have h1 : 1 - stereoSouthInv n w 0 = 2 * (∑ k, w k ^ 2) / (∑ k, w k ^ 2 + 4) := by
    rw [stereoSouthInv_zero]; field_simp; ring
  funext j; rw [stereoNorthFwd_apply, h1, stereoSouthInv_succ, stereoTransition_apply]; field_simp

/-- At the origin, $\sigma_-(\sigma_+^{-1}(0)) = 0$. -/
theorem stereoSouthFwd_stereoNorthInv_zero (n : ℕ) : stereoSouthFwd n (stereoNorthInv n 0) = 0 := by
  funext j; simp [stereoSouthFwd_apply, stereoNorthInv_succ]

/-- At the origin, $\sigma_-^{-1}(0) = e_0$. -/
@[simp]
theorem stereoSouthInv_zero_vec (n : ℕ) : stereoSouthInv n 0 = northPoleVec n := by
  ext i; cases i using Fin.cases <;> simp

/-- At the origin, $\sigma_+^{-1}(0) = -e_0$. -/
@[simp]
theorem stereoNorthInv_zero_vec (n : ℕ) : stereoNorthInv n 0 = -northPoleVec n := by
  ext i; cases i using Fin.cases <;> simp

private def mkSphereChart {n : ℕ} (pole : Fin (n + 1) → ℝ) (hpole : pole ∈ unitSphereLocus n)
    (fwd : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) (inv : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (hmem : ∀ w, inv w ∈ unitSphereLocus n) (hne : ∀ w, inv w ≠ pole)
    (hleft : ∀ {u}, u ∈ unitSphereLocus n → u ≠ pole → inv (fwd u) = u)
    (hright : ∀ w, fwd (inv w) = w)
    (hfwd : ContinuousOn fwd {u | u ≠ pole ∧ u ∈ unitSphereLocus n}) (hinv : Continuous inv) :
    OpenPartialHomeomorph (unitSphereLocus n) (Fin n → ℝ) where
  toFun x := fwd x.val
  invFun w := ⟨inv w, hmem w⟩
  source := {⟨pole, hpole⟩}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by simp only [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff]; exact hne w
  left_inv' x hx := by
    simp only [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff] at hx
    exact Subtype.ext (hleft x.property hx)
  right_inv' w _ := hright w
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun :=
    hfwd.comp continuous_subtypeVal.continuousOn fun x hx ↦
      ⟨by simpa [Subtype.ext_iff] using hx, x.property⟩
  continuousOn_invFun := hinv.subtype_mk _ |>.continuousOn

private lemma isOpenEmbedding_and_range_of_sphereChart {n : ℕ} {pole : Fin (n + 1) → ℝ}
    (hpole : pole ∈ unitSphereLocus n) {fwd : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {inv : (Fin n → ℝ) → (Fin (n + 1) → ℝ)} (hmem : ∀ w, inv w ∈ unitSphereLocus n)
    (hne : ∀ w, inv w ≠ pole)
    (hleft : ∀ {u}, u ∈ unitSphereLocus n → u ≠ pole → inv (fwd u) = u)
    (hright : ∀ w, fwd (inv w) = w)
    (hfwd : ∀ {u}, u ∈ unitSphereLocus n → u ≠ pole → ∀ j, IsNashAt (fun v ↦ fwd v j) u)
    (hinv : ∀ w i, IsNashAt (fun y ↦ inv y i) w) :
    IsOpenEmbedding (fun w : Fin n → ℝ ↦ (⟨inv w, hmem w⟩ : unitSphereLocus n)) ∧
      range (fun w : Fin n → ℝ ↦ (⟨inv w, hmem w⟩ : unitSphereLocus n)) =
        {x : unitSphereLocus n | x.val ≠ pole} := by
  let e := mkSphereChart pole hpole fwd inv hmem hne hleft hright
    (continuousOn_pi.2 fun j _ hu ↦ (hfwd hu.2 hu.1 j).analyticAt.continuousAt.continuousWithinAt)
    (continuous_pi fun i ↦ continuous_iff_continuousAt.2 fun w ↦ (hinv w i).analyticAt.continuousAt)
  refine ⟨e.symm.isOpenEmbedding (by simp [e, mkSphereChart]), ?_⟩
  have hr : range e.symm = {⟨pole, hpole⟩}ᶜ :=
    Subset.antisymm (by rintro _ ⟨w, rfl⟩; exact e.map_target trivial) e.symm.target_subset_range
  ext x; simpa [e, mkSphereChart, Subtype.ext_iff] using Set.ext_iff.1 hr x

private lemma stereoNorthChart_openEmbedding_and_range (n : ℕ) :
    IsOpenEmbedding (fun w : Fin n → ℝ ↦
      (⟨stereoNorthInv n w, stereoNorthInv_mem_unitSphereLocus n w⟩ : unitSphereLocus n)) ∧
      range (fun w : Fin n → ℝ ↦
        (⟨stereoNorthInv n w, stereoNorthInv_mem_unitSphereLocus n w⟩ : unitSphereLocus n)) =
        {x : unitSphereLocus n | x.val ≠ northPoleVec n} :=
  isOpenEmbedding_and_range_of_sphereChart (northPoleVec_mem_unitSphereLocus n)
    (stereoNorthInv_mem_unitSphereLocus n) (stereoNorthInv_ne_northPoleVec n)
    stereoNorthInv_stereoNorthFwd (stereoNorthFwd_stereoNorthInv n)
    (fun hu hne ↦
      isNashAt_stereoNorthFwd n (mt (eq_northPoleVec_iff_of_mem_unitSphereLocus hu).2 hne))
    (isNashAt_stereoNorthInv n)

private lemma stereoSouthChart_openEmbedding_and_range (n : ℕ) :
    IsOpenEmbedding (fun w : Fin n → ℝ ↦
      (⟨stereoSouthInv n w, stereoSouthInv_mem_unitSphereLocus n w⟩ : unitSphereLocus n)) ∧
      range (fun w : Fin n → ℝ ↦
        (⟨stereoSouthInv n w, stereoSouthInv_mem_unitSphereLocus n w⟩ : unitSphereLocus n)) =
        {x : unitSphereLocus n | x.val ≠ -northPoleVec n} :=
  isOpenEmbedding_and_range_of_sphereChart (neg_northPoleVec_mem_unitSphereLocus n)
    (stereoSouthInv_mem_unitSphereLocus n) (stereoSouthInv_ne_neg_northPoleVec n)
    stereoSouthInv_stereoSouthFwd (stereoSouthFwd_stereoSouthInv n)
    (fun hu hne ↦
      isNashAt_stereoSouthFwd n (mt (eq_neg_northPoleVec_iff_of_mem_unitSphereLocus hu).2 hne))
    (isNashAt_stereoSouthInv n)

/-- `stereoNorthInv n` is an open topological embedding $\mathbb{R}^n \to \mathbb{S}^n$. -/
theorem isOpenEmbedding_stereoNorthInv_unitSphereLocus (n : ℕ) :
    IsOpenEmbedding (fun w : Fin n → ℝ ↦
      (⟨stereoNorthInv n w, stereoNorthInv_mem_unitSphereLocus n w⟩ : unitSphereLocus n)) :=
  (stereoNorthChart_openEmbedding_and_range n).1

/-- The range of `stereoNorthInv n` in `unitSphereLocus n` is $\mathbb{S}^n \setminus \{e_0\}$. -/
theorem range_stereoNorthInv_unitSphereLocus (n : ℕ) :
    range (fun w : Fin n → ℝ ↦
      (⟨stereoNorthInv n w, stereoNorthInv_mem_unitSphereLocus n w⟩ : unitSphereLocus n)) =
      {x : unitSphereLocus n | x.val ≠ northPoleVec n} :=
  (stereoNorthChart_openEmbedding_and_range n).2

/-- `stereoSouthInv n` is an open topological embedding $\mathbb{R}^n \to \mathbb{S}^n$. -/
theorem isOpenEmbedding_stereoSouthInv_unitSphereLocus (n : ℕ) :
    IsOpenEmbedding (fun w : Fin n → ℝ ↦
      (⟨stereoSouthInv n w, stereoSouthInv_mem_unitSphereLocus n w⟩ : unitSphereLocus n)) :=
  (stereoSouthChart_openEmbedding_and_range n).1

/-- The range of `stereoSouthInv n` in `unitSphereLocus n` is $\mathbb{S}^n \setminus \{-e_0\}$. -/
theorem range_stereoSouthInv_unitSphereLocus (n : ℕ) :
    range (fun w : Fin n → ℝ ↦
      (⟨stereoSouthInv n w, stereoSouthInv_mem_unitSphereLocus n w⟩ : unitSphereLocus n)) =
      {x : unitSphereLocus n | x.val ≠ -northPoleVec n} :=
  (stereoSouthChart_openEmbedding_and_range n).2

/-- Homeomorphism `OnePoint (Fin n → ℝ) ≃ₜ unitSphereLocus n` sending `∞ ↦ northPoleVec n`. -/
def onePointHomeomorphUnitSphereLocus (n : ℕ) : OnePoint (Fin n → ℝ) ≃ₜ unitSphereLocus n :=
  OnePoint.equivOfIsEmbeddingOfRangeEq
    ⟨northPoleVec n, northPoleVec_mem_unitSphereLocus n⟩
    (fun w ↦ ⟨stereoNorthInv n w, stereoNorthInv_mem_unitSphereLocus n w⟩)
    (isOpenEmbedding_stereoNorthInv_unitSphereLocus n).isEmbedding
    (by rw [range_stereoNorthInv_unitSphereLocus]; ext x; simp [Subtype.ext_iff])

/-- On finite points $w \in \mathbb{R}^n$, `onePointHomeomorphUnitSphereLocus n` agrees with
`stereoNorthInv n w`. -/
@[simp]
theorem onePointHomeomorphUnitSphereLocus_coe (n : ℕ) (w : Fin n → ℝ) :
    (onePointHomeomorphUnitSphereLocus n w : Fin (n + 1) → ℝ) = stereoNorthInv n w := by rfl

/-- `onePointHomeomorphUnitSphereLocus n` maps `OnePoint.infty` to `northPoleVec n`. -/
@[simp]
theorem onePointHomeomorphUnitSphereLocus_infty (n : ℕ) :
    (onePointHomeomorphUnitSphereLocus n OnePoint.infty : Fin (n + 1) → ℝ) = northPoleVec n := by
  rfl

/-! ### Global semialgebraicity criterion via stereographic compactification -/

/-- **Stereographic global semialgebraicity criterion.** Equivalence of global semialgebraicity of
$A \subseteq \mathbb{R}^n$, global/local semialgebraicity of $\sigma_+^{-1}(A)$, and local
semialgebraicity of $A$ together with semialgebraicity of $\sigma_+^{-1}(A)$ at $e_0$. -/
theorem isSemialgebraic_tfae_stereoNorthInv {n : ℕ} (A : Set (Fin n → ℝ)) :
    List.TFAE
      [IsSemialgebraic A,
       IsSemialgebraic (stereoNorthInv n '' A),
       IsLocallySemialgebraic (stereoNorthInv n '' A),
       IsLocallySemialgebraic A ∧ SemialgebraicAt (stereoNorthInv n '' A) (northPoleVec n)] := by
  have hpre : stereoNorthInv n ⁻¹' (stereoNorthInv n '' A) = A :=
    preimage_image_eq A (stereoNorthInv_injective n)
  tfae_have 1 → 2 := fun hA ↦ (isSemialgebraicMap_stereoNorthInv n).isSemialgebraic_image hA
  tfae_have 2 → 3 := fun hB ↦ hB.isLocallySemialgebraic
  tfae_have 3 → 4 := fun hB ↦
    ⟨hpre ▸ hB.preimage (isNashAt_stereoNorthInv n), hB.semialgebraicAt (northPoleVec n)⟩
  tfae_have 4 → 3 := by
    rintro ⟨hAloc, hnorth⟩
    refine isLocallySemialgebraic_iff.2 fun u ↦ ?_
    by_cases hu_eq : u = northPoleVec n
    · exact hu_eq ▸ hnorth
    · by_cases hu_mem : u ∈ unitSphereLocus n
      · have hu0 : u 0 ≠ 1 := mt (eq_northPoleVec_iff_of_mem_unitSphereLocus hu_mem).2 hu_eq
        have hopen : IsOpen {v : Fin (n + 1) → ℝ | v 0 ≠ 1} :=
          isOpen_ne.preimage (continuous_apply 0)
        have hpull : SemialgebraicAt (stereoNorthFwd n ⁻¹' A) u :=
          (hAloc.semialgebraicAt (stereoNorthFwd n u)).preimage (isNashAt_stereoNorthFwd n hu0)
        refine ((isSemialgebraic_unitSphereLocus n).semialgebraicAt u |>.inter hpull).congr ?_
        filter_upwards [hopen.mem_nhds hu0] with v hv0
        simp only [mem_inter_iff, mem_preimage, mem_image]
        refine ⟨fun ⟨hvs, hfv⟩ ↦
          ⟨stereoNorthFwd n v, hfv, stereoNorthInv_stereoNorthFwd_of_ne_one hvs hv0⟩, ?_⟩
        rintro ⟨w, hwA, rfl⟩
        exact ⟨stereoNorthInv_mem_unitSphereLocus n w, by rwa [stereoNorthFwd_stereoNorthInv]⟩
      · refine semialgebraicAt_empty.congr ?_
        filter_upwards [(isClosed_unitSphereLocus n).isOpen_compl.mem_nhds hu_mem] with v hv
        simp only [mem_empty_iff_false, false_iff, mem_image, not_exists, not_and]
        rintro w _ rfl; exact hv (stereoNorthInv_mem_unitSphereLocus n w)
  tfae_have 3 → 2 := fun hB ↦
    hB.isSemialgebraic_of_isBounded
      ((isBounded_unitSphereLocus n).subset
        (image_subset_iff.2 fun w _ ↦ stereoNorthInv_mem_unitSphereLocus n w))
  tfae_have 2 → 1 := fun hB ↦
    hpre ▸ (isSemialgebraicMap_stereoNorthInv n).isSemialgebraic_preimage hB
  tfae_finish

/-- $\sigma_+^{-1}(A)$ is semialgebraic iff $A$ is semialgebraic. -/
@[simp]
theorem isSemialgebraic_image_stereoNorthInv_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    IsSemialgebraic (stereoNorthInv n '' A) ↔ IsSemialgebraic A :=
  (isSemialgebraic_tfae_stereoNorthInv A).out 2 1

/-- $\sigma_+^{-1}(A)$ is locally semialgebraic iff $A$ is globally semialgebraic. -/
theorem isLocallySemialgebraic_image_stereoNorthInv_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    IsLocallySemialgebraic (stereoNorthInv n '' A) ↔ IsSemialgebraic A :=
  (isSemialgebraic_tfae_stereoNorthInv A).out 3 1

/-- $A \subseteq \mathbb{R}^n$ is locally semialgebraic and $\sigma_+^{-1}(A)$ is semialgebraic at
$e_0$ iff $A$ is globally semialgebraic in $\mathbb{R}^n$. -/
theorem isLocallySemialgebraic_and_semialgebraicAt_northPoleVec_iff {n : ℕ}
    {A : Set (Fin n → ℝ)} :
    (IsLocallySemialgebraic A ∧ SemialgebraicAt (stereoNorthInv n '' A) (northPoleVec n)) ↔
      IsSemialgebraic A :=
  (isSemialgebraic_tfae_stereoNorthInv A).out 4 1

/-- For a locally semialgebraic subset $A \subseteq \mathbb{R}^n$, global semialgebraicity of $A$
is equivalent to semialgebraicity of $\sigma_+^{-1}(A)$ at $e_0$. -/
theorem IsLocallySemialgebraic.isSemialgebraic_iff_semialgebraicAt_northPoleVec {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : IsLocallySemialgebraic A) :
    IsSemialgebraic A ↔ SemialgebraicAt (stereoNorthInv n '' A) (northPoleVec n) := by
  rw [← isLocallySemialgebraic_and_semialgebraicAt_northPoleVec_iff, and_iff_right hA]

/-- The integer lattice $\{x \in \mathbb{R}^1 \mid \exists k : \mathbb{Z}, x_0 = k\}$ is locally
semialgebraic. -/
theorem isLocallySemialgebraic_finOne_intCast :
    IsLocallySemialgebraic {x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k} := by
  have heq : {x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k} = ⋃ k : ℤ, {fun _ : Fin 1 ↦ (k : ℝ)} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  rw [heq]
  refine LocallyFinite.isLocallySemialgebraic_iUnion (fun x ↦ ?_)
    (fun k ↦ (isSemialgebraic_singleton _).isLocallySemialgebraic)
  refine ⟨ball x 1, ball_mem_nhds x one_pos, (finite_Icc ⌊x 0 - 1⌋ ⌈x 0 + 1⌉).subset ?_⟩
  rintro k ⟨y, hy1, hy2⟩; rw [mem_singleton_iff] at hy1; subst hy1
  have hk0 := (dist_pi_lt_iff one_pos).1 (mem_ball.1 hy2) 0
  rw [Real.dist_eq, abs_lt] at hk0
  have hlo : x 0 - 1 ≤ (k : ℝ) := by linarith
  have hhi : (k : ℝ) ≤ x 0 + 1 := by linarith
  exact ⟨Int.cast_le.1 ((Int.floor_le (x 0 - 1)).trans hlo),
    Int.cast_le.1 (hhi.trans (Int.le_ceil (x 0 + 1)))⟩

/-- Separating witness: $\sigma_+^{-1}(\mathbb{Z}) \subseteq \mathbb{S}^1$ is not semialgebraic at
`northPoleVec 1`. -/
theorem not_semialgebraicAt_image_stereoNorthInv_finOne_intCast :
    ¬ SemialgebraicAt (stereoNorthInv 1 '' {x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k})
      (northPoleVec 1) := by
  rw [← isLocallySemialgebraic_finOne_intCast.isSemialgebraic_iff_semialgebraicAt_northPoleVec]
  exact not_isSemialgebraic_setOf_exists_int_fin_one

/-! ### Antipodal conjugation and the projective rank-one projector bridge -/

/-- For $w \ne 0$, $\sigma_-^{-1}(w) = \sigma_+^{-1}(\iota_{\mathrm{st}}(w))$. -/
theorem stereoSouthInv_eq_stereoNorthInv_stereoTransition {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    stereoSouthInv n w = stereoNorthInv n (stereoTransition n w) := by
  have hne : stereoSouthInv n w ≠ northPoleVec n := by
    intro h; have h0 := congrFun h 0
    simp only [stereoSouthInv_zero, northPoleVec_zero,
      div_eq_one_iff_eq (sum_sq_add_four_ne_zero w)] at h0
    have hpos := sum_sq_pos_of_ne_zero hw; linarith
  rw [← stereoNorthFwd_stereoSouthInv hw,
    stereoNorthInv_stereoNorthFwd (stereoSouthInv_mem_unitSphereLocus n w) hne]

/-- For $w \ne 0$, $-\sigma_+^{-1}(w) = \sigma_+^{-1}(-\iota_{\mathrm{st}}(w))$. -/
theorem neg_stereoNorthInv_eq_stereoNorthInv_neg_stereoTransition {n : ℕ} {w : Fin n → ℝ}
    (hw : w ≠ 0) : -stereoNorthInv n w = stereoNorthInv n (-stereoTransition n w) := by
  rw [neg_stereoNorthInv, stereoSouthInv_eq_stereoNorthInv_stereoTransition (neg_ne_zero.2 hw),
    stereoTransition_neg]

/-- For $w \ne 0$, $\sigma_+(-\sigma_+^{-1}(w)) = -\iota_{\mathrm{st}}(w)$. -/
theorem stereoNorthFwd_neg_stereoNorthInv {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    stereoNorthFwd n (-stereoNorthInv n w) = -stereoTransition n w := by
  rw [neg_stereoNorthInv_eq_stereoNorthInv_neg_stereoTransition hw, stereoNorthFwd_stereoNorthInv]

/-- Outer-product map $\Pi(u)_{(a, b)} = u_a u_b$ on $\mathbb{R}^{n+1}$. -/
def sphereOuterProd (n : ℕ) (u : Fin (n + 1) → ℝ) : Fin (n + 1) × Fin (n + 1) → ℝ :=
  fun p ↦ u p.1 * u p.2

/-- Explicit formula for `TauCeti.sphereOuterProd`. -/
theorem sphereOuterProd_def (n : ℕ) (u : Fin (n + 1) → ℝ) :
    sphereOuterProd n u = fun p ↦ u p.1 * u p.2 := by rfl

/-- Entrywise evaluation of `TauCeti.sphereOuterProd n u`. -/
@[simp, grind =]
theorem sphereOuterProd_apply (n : ℕ) (u : Fin (n + 1) → ℝ) (p : Fin (n + 1) × Fin (n + 1)) :
    sphereOuterProd n u p = u p.1 * u p.2 := by rfl

/-- `TauCeti.sphereOuterProd n` is even: $\Pi(-u) = \Pi(u)$. -/
@[simp]
theorem sphereOuterProd_neg (n : ℕ) (u : Fin (n + 1) → ℝ) :
    sphereOuterProd n (-u) = sphereOuterProd n u := by funext p; simp [sphereOuterProd_apply]

/-- Every point on the unit sphere $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is nonzero. -/
theorem ne_zero_of_mem_unitSphereLocus {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) : u ≠ 0 := by rintro rfl; exact zero_notMem_unitSphereLocus n hu

/-- `sphereOuterProd n` is a global polynomial (hence semialgebraic) map. -/
theorem isSemialgebraicMap_sphereOuterProd (n : ℕ) :
    IsSemialgebraicMap (sphereOuterProd n) := by
  rw [← isSemialgebraicOn_univ]
  refine (isSemialgebraicOn_eval
    (fun p : Fin (n + 1) × Fin (n + 1) ↦ (X p.1 * X p.2 : MvPolynomial (Fin (n + 1)) ℝ))
    isSemialgebraic_univ).congr fun u _ ↦ ?_
  funext p; simp [sphereOuterProd_apply]

/-- Every entry of `sphereOuterProd n` is a Nash germ at every point $u \in \mathbb{R}^{n+1}$. -/
theorem isNashAt_sphereOuterProd (n : ℕ) (u : Fin (n + 1) → ℝ)
    (p : Fin (n + 1) × Fin (n + 1)) : IsNashAt (fun v ↦ sphereOuterProd n v p) u :=
  (isNashAt_apply p.1).fun_mul (isNashAt_apply p.2)

/-- On $\mathbb{S}^n$, the matrix of `sphereOuterProd n u` equals `rankOneProjector u`. -/
theorem matrix_of_curry_sphereOuterProd_eq_rankOneProjector {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) :
    Matrix.of (Function.curry (sphereOuterProd n u)) = rankOneProjector u := by
  have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using mem_unitSphereLocus_iff.1 hu
  ext i j; simp [rankOneProjector_apply, hdot]

/-- For $u \in \mathbb{S}^n$, the matrix of `sphereOuterProd n u` lies in `projectorLocus`. -/
theorem matrix_of_curry_sphereOuterProd_mem_projectorLocus {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) :
    Matrix.of (Function.curry (sphereOuterProd n u)) ∈ projectorLocus (Fin (n + 1)) ℝ := by
  have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using mem_unitSphereLocus_iff.1 hu
  rw [matrix_of_curry_sphereOuterProd_eq_rankOneProjector hu]
  exact rankOneProjector_mem_projectorLocus (by simp [hdot])

/-- `sphereOuterProd n` maps $\mathbb{S}^n$ surjectively onto `projectorLocus`. -/
theorem image_sphereOuterProd_unitSphereLocus (n : ℕ) :
    sphereOuterProd n '' unitSphereLocus n =
      {a : Fin (n + 1) × Fin (n + 1) → ℝ |
        Matrix.of (Function.curry a) ∈ projectorLocus (Fin (n + 1)) ℝ} := by
  ext a; refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩; exact matrix_of_curry_sphereOuterProd_mem_projectorLocus hu
  · obtain ⟨v, hv0, hvA⟩ := exists_rankOneProjector_eq_of_mem_projectorLocus ha
    have hvpos := sum_sq_pos_of_ne_zero hv0
    let r := Real.sqrt (∑ k, v k ^ 2)
    refine ⟨fun k ↦ v k / r, ?_, ?_⟩
    · simp only [mem_unitSphereLocus_iff, div_pow, ← Finset.sum_div, r, Real.sq_sqrt hvpos.le]
      exact div_self hvpos.ne'
    · funext p
      have hp := Matrix.ext_iff.2 hvA p.1 p.2
      simp only [rankOneProjector_apply, Matrix.of_apply, Function.curry_apply] at hp
      have hdot : v ⬝ᵥ v = r ^ 2 := by simp [dotProduct, ← sq, r, Real.sq_sqrt hvpos.le]
      rw [← hp, hdot]; simp only [sphereOuterProd_apply]; ring

/-- On $\mathbb{S}^n$, $\Pi(u) = \Pi(v) \iff v = u \lor v = -u$. -/
theorem sphereOuterProd_eq_iff_of_mem_unitSphereLocus {n : ℕ} {u v : Fin (n + 1) → ℝ}
    (hu : u ∈ unitSphereLocus n) (hv : v ∈ unitSphereLocus n) :
    sphereOuterProd n u = sphereOuterProd n v ↔ v = u ∨ v = -u := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 (ne_zero_of_mem_unitSphereLocus hu)
    rw [Pi.zero_apply] at hb
    have hbb : u b ^ 2 = v b ^ 2 := by simpa [sq, sphereOuterProd_apply] using congrFun h (b, b)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbb.symm with hvb | hvb
    · left; ext a; have hab : u a * u b = v a * v b := congrFun h (a, b)
      rw [hvb] at hab; exact mul_right_cancel₀ hb hab.symm
    · right; ext a; have hab : u a * u b = v a * v b := congrFun h (a, b)
      rw [hvb, mul_neg] at hab
      have hva : -v a = u a := mul_right_cancel₀ hb (by linarith)
      simp only [Pi.neg_apply]; linarith
  · rintro (rfl | rfl); exacts [rfl, (sphereOuterProd_neg n u).symm]

/-- For antipodally invariant $E \subseteq \mathbb{S}^n$, $E$ is semialgebraic iff $\Pi(E)$ is. -/
theorem isSemialgebraic_iff_image_sphereOuterProd {n : ℕ} {E : Set (Fin (n + 1) → ℝ)}
    (hE_sub : E ⊆ unitSphereLocus n) (hE_neg : ∀ u ∈ E, -u ∈ E) :
    IsSemialgebraic E ↔ IsSemialgebraic (sphereOuterProd n '' E) := by
  refine ⟨fun hE ↦ (isSemialgebraicMap_sphereOuterProd n).isSemialgebraic_image hE, fun himg ↦ ?_⟩
  have hpre : unitSphereLocus n ∩ sphereOuterProd n ⁻¹' (sphereOuterProd n '' E) = E := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, fun hvE ↦ ⟨hE_sub hvE, v, hvE, rfl⟩⟩
    rintro ⟨hvs, u, huE, huv⟩
    rcases (sphereOuterProd_eq_iff_of_mem_unitSphereLocus (hE_sub huE) hvs).1 huv with rfl | rfl
    · exact huE
    · exact hE_neg u huE
  rw [← hpre]
  exact (isSemialgebraic_unitSphereLocus n).inter
    ((isSemialgebraicMap_sphereOuterProd n).isSemialgebraic_preimage himg)

end TauCeti

end
