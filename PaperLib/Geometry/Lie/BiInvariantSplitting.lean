module

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.Lie.LeftInvariantForm
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.Geometry.Riemannian.BonnetMyers
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Lie.Adjoint.Compact
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Prod
public import TauCeti.Geometry.Lie.Subgroup.Center
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.UniversalCover
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdjointInvariant
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Splitting, Compactness, Lattice Descent, and Schur Rigidity for Bi-Invariant Lie Metrics

Infrastructure supporting Milnor's classification of connected smooth real Lie groups admitting a
bi-invariant Riemannian metric and the Schur uniqueness characterization of bi-invariant metrics.

## Main declarations

* `LieAlgebra.IsAdEquivariant`, `LieAlgebra.forall_exists_pos_smul_eq_iff_isScalar`: algebraic
  Schur uniqueness characterization of positive-definite symmetric `ad`-invariant bilinear forms
  on finite-dimensional real Lie algebras, with positive witness on `LieAlgebra.Milnor3 1 1 1`.
* `TauCeti.Lie.compactSpace_of_center_eq_bot_of_exists_posDef_lieInvariant`: compactness of a
  connected finite-dimensional smooth real Lie group whose Lie algebra has trivial center and
  admits a symmetric positive-definite `ad`-invariant bilinear form (via Bonnet--Myers).
* `TauCeti.Lie.simplyConnected_biInvariant_splitting`: global Lie-group splitting
  `G ≃ₜ* K × Multiplicative Z` of a simply connected smooth Lie group admitting a positive-definite
  `ad`-invariant inner product into a compact connected Lie group `K` with finite center and a
  central vector group `Z`.
* `TauCeti.Lie.compact_prod_vector_quotient_of_discrete_central`: lattice descent showing that
  the quotient of `H × Multiplicative Z` by a discrete central subgroup `Γ` (for compact `H` with
  finite center) splits as a product of a compact Lie group and a vector group.
-/

@[expose] public section

open Bundle Manifold Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

noncomputable section

/-! ### 1. Algebraic Schur Uniqueness of `ad`-Invariant Inner Products -/

namespace LieAlgebra

section Schur

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A linear endomorphism `T : L →ₗ[ℝ] L` is *$\mathrm{ad}$-equivariant* if it commutes with
every adjoint operator: `T ⁅x, y⁆ = ⁅x, T y⁆` for all `x, y : L`. -/
def IsAdEquivariant (T : L →ₗ[ℝ] L) : Prop := ∀ x y : L, T ⁅x, y⁆ = ⁅x, T y⁆

/-- Definitional unfolding of `LieAlgebra.IsAdEquivariant`. -/
theorem isAdEquivariant_def (T : L →ₗ[ℝ] L) :
    IsAdEquivariant T = ∀ x y : L, T ⁅x, y⁆ = ⁅x, T y⁆ := rfl

/-- Characterization of `LieAlgebra.IsAdEquivariant`. -/
@[simp, grind =]
theorem isAdEquivariant_iff {T : L →ₗ[ℝ] L} :
    IsAdEquivariant T ↔ ∀ x y : L, T ⁅x, y⁆ = ⁅x, T y⁆ := Iff.rfl

/-- Scalar multiples of the identity are $\mathrm{ad}$-equivariant. -/
theorem isAdEquivariant_smul_id (c : ℝ) :
    IsAdEquivariant (c • (LinearMap.id : L →ₗ[ℝ] L)) := fun x y ↦ by simp [lie_smul]

/-- The sum of two $\mathrm{ad}$-equivariant endomorphisms is $\mathrm{ad}$-equivariant. -/
theorem IsAdEquivariant.add {S T : L →ₗ[ℝ] L} (hS : IsAdEquivariant S)
    (hT : IsAdEquivariant T) : IsAdEquivariant (S + T) := fun x y ↦ by
  simp [hS x y, hT x y, lie_add]

private theorem exists_linearMap_rep_of_posDef [FiniteDimensional ℝ L]
    (B₀ B : LinearMap.BilinForm ℝ L) (hpos₀ : B₀.toQuadraticMap.PosDef) :
    ∃ T : L →ₗ[ℝ] L, ∀ x y : L, B x y = B₀ (T x) y := by
  have hnd : B₀.Nondegenerate := B₀.nondegenerate_of_anisotropic hpos₀.anisotropic
  exact ⟨(B₀.toDual hnd).symm.toLinearMap.comp B,
    fun x y ↦ (B₀.apply_toDual_symm_apply (hB := hnd) (B x) y).symm⟩

private theorem exists_abs_bilin_le_of_posDef [FiniteDimensional ℝ L]
    (B₀ : LinearMap.BilinForm ℝ L) (hpos₀ : B₀.toQuadraticMap.PosDef) (T : L →ₗ[ℝ] L) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : L, |B₀ (T x) x| ≤ M * B₀ x x := by
  by_cases hnt : Nontrivial L
  · let n := Module.finrank ℝ L
    let bL := Module.finBasis ℝ L
    let eL : L ≃ₗ[ℝ] (Fin n → ℝ) := bL.equivFun
    let B₀fn : (Fin n → ℝ) → ℝ := fun v ↦ B₀ (eL.symm v) (eL.symm v)
    have hcont : Continuous B₀fn := by
      have heq (v : Fin n → ℝ) :
          B₀fn v = ∑ i : Fin n, ∑ j : Fin n, v i * v j * B₀ (bL j) (bL i) := by
        dsimp only [B₀fn]; rw [bL.equivFun_symm_apply]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [funext heq]
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (((continuous_apply i).mul (continuous_apply j)).mul continuous_const)
    have hSne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : L)
      have hv : eL x₀ ≠ 0 := fun h0 ↦ hx₀ (eL.injective (h0.trans (map_zero eL).symm))
      refine ⟨‖eL x₀‖⁻¹ • eL x₀, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    obtain ⟨u₀, hu₀S, hu₀min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hSne hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀S; exact zero_ne_one hu₀S
    set m₀ : ℝ := B₀fn u₀
    have hm₀_pos : 0 < m₀ := hpos₀ (eL.symm u₀) fun h0 ↦
      hu₀_ne (eL.symm.injective (h0.trans (map_zero eL.symm).symm))
    let A : ℝ := ∑ i : Fin n, ∑ j : Fin n, |B₀ (T (bL j)) (bL i)|
    let C : ℝ := A / m₀ + 1
    refine ⟨C, by positivity, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · set v : Fin n → ℝ := eL x
      have hv_ne : v ≠ 0 := fun h0 ↦ hx (eL.injective (h0.trans (map_zero eL).symm))
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hvS : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
      have hmin : m₀ ≤ ‖v‖⁻¹ ^ 2 * B₀fn v := by
        have hsc : B₀fn (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * B₀fn v := by
          simp only [B₀fn, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
        exact hsc ▸ hu₀min hvS
      have hlow : m₀ * ‖v‖ ^ 2 ≤ B₀fn v := by
        have h1 := mul_le_mul_of_nonneg_left hmin (pow_nonneg hnv.le 2)
        have h2 : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * B₀fn v) = B₀fn v := by field_simp [hnv.ne']
        linarith
      have htop : |B₀ (T x) x| ≤ A * ‖v‖ ^ 2 := by
        have hx_sum : x = ∑ i : Fin n, v i • bL i := (bL.sum_equivFun x).symm
        have hEq : B₀ (T x) x = ∑ i : Fin n, ∑ j : Fin n, v i * v j * B₀ (T (bL j)) (bL i) := by
          conv_lhs => rw [hx_sum]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hEq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
        calc ∑ i : Fin n, ∑ j : Fin n, |v i * v j * B₀ (T (bL j)) (bL i)|
            ≤ ∑ i : Fin n, ∑ j : Fin n, ‖v‖ ^ 2 * |B₀ (T (bL j)) (bL i)| := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              have hij : |v i| * |v j| ≤ ‖v‖ ^ 2 := by
                rw [sq]
                exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm v j)
                  (abs_nonneg _) hnv.le
              exact mul_le_mul_of_nonneg_right hij (abs_nonneg _)
          _ = A * ‖v‖ ^ 2 := by
              simp only [A, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hBxx : B₀ x x = B₀fn v := by simp [B₀fn, v]
      rw [hBxx]
      have hC1 : A ≤ C * m₀ := by
        dsimp only [C]; rw [add_mul, div_mul_cancel₀ _ hm₀_pos.ne']; linarith [hm₀_pos]
      have hC : A * ‖v‖ ^ 2 ≤ C * (m₀ * ‖v‖ ^ 2) := by nlinarith [pow_nonneg hnv.le 2]
      exact htop.trans (hC.trans (mul_le_mul_of_nonneg_left hlow (by positivity)))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨1, zero_lt_one, fun x ↦ by simp [Subsingleton.elim x 0]⟩

/-- **Algebraic Schur uniqueness characterization.** Let `B₀` be a symmetric positive-definite
`ad`-invariant bilinear form on a finite-dimensional real Lie algebra `L`. Every symmetric
positive-definite `ad`-invariant bilinear form `B` on `L` is a positive scalar multiple of `B₀`
if and only if every `B₀`-self-adjoint `ad`-equivariant linear endomorphism of `L` is a scalar
multiple of the identity. -/
theorem forall_exists_pos_smul_eq_iff_isScalar [FiniteDimensional ℝ L]
    (B₀ : LinearMap.BilinForm ℝ L) (hsymm₀ : B₀.IsSymm) (hpos₀ : B₀.toQuadraticMap.PosDef)
    (hinv₀ : B₀.lieInvariant L) :
    (∀ B : LinearMap.BilinForm ℝ L, B.IsSymm → B.toQuadraticMap.PosDef → B.lieInvariant L →
        ∃ c : ℝ, 0 < c ∧ B = c • B₀) ↔
      ∀ T : L →ₗ[ℝ] L, (∀ x y : L, B₀ (T x) y = B₀ x (T y)) → IsAdEquivariant T →
        ∃ c : ℝ, T = c • LinearMap.id := by
  have hnd₀ : B₀.Nondegenerate := B₀.nondegenerate_of_anisotropic hpos₀.anisotropic
  constructor
  · intro huniq T hself hT
    obtain ⟨M, _, hM_bound⟩ := exists_abs_bilin_le_of_posDef B₀ hpos₀ T
    let B : LinearMap.BilinForm ℝ L := B₀.compl₁₂ (T + (M + 1) • LinearMap.id) LinearMap.id
    have hB_apply (x y : L) : B x y = B₀ (T x) y + (M + 1) * B₀ x y := by
      simp [B, map_add, map_smul]
    have hB_symm : B.IsSymm := ⟨fun x y ↦ by
      rw [hB_apply, hB_apply, hself x y, hsymm₀.eq x (T y), hsymm₀.eq x y]⟩
    have hB_pos : B.toQuadraticMap.PosDef :=
      (LinearMap.BilinForm.posDef_toQuadraticMap_iff B).mpr fun x hx ↦ by
        have h1 : -(M * B₀ x x) ≤ B₀ (T x) x :=
          (neg_le_neg (hM_bound x)).trans (neg_abs_le (B₀ (T x) x))
        have h2 : 0 < B₀ x x := hpos₀ x hx
        rw [hB_apply]; linarith
    have hB_inv : B.lieInvariant L := fun z x y ↦ by
      rw [hB_apply, hB_apply, hT z x, hinv₀ z (T x) y, hinv₀ z x y]; ring
    obtain ⟨c, _, hc⟩ := huniq B hB_symm hB_pos hB_inv
    refine ⟨c - (M + 1), LinearMap.ext fun x ↦ ?_⟩
    rw [← sub_eq_zero]; apply hnd₀.1; intro y
    have hxy := DFunLike.congr_fun (DFunLike.congr_fun hc x) y
    rw [hB_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at hxy
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]; linarith
  · intro hscalar B hsymm hpos hinv
    obtain ⟨T, hTrep⟩ := exists_linearMap_rep_of_posDef B₀ B hpos₀
    have hTself : ∀ x y : L, B₀ (T x) y = B₀ x (T y) := fun x y ↦ by
      rw [← hTrep x y, hsymm.eq x y, hTrep y x, hsymm₀.eq (T y) x]
    have hTad : IsAdEquivariant T := fun z x ↦ by
      rw [← sub_eq_zero]; apply hnd₀.1; intro y
      rw [map_sub, LinearMap.sub_apply, ← hTrep ⁅z, x⁆ y, hinv z x y, hTrep x ⁅z, y⁆,
        ← hinv₀ z (T x) y]; ring
    obtain ⟨c, rfl⟩ := hscalar T hTself hTad
    have hBeq : B = c • B₀ := by ext x y; rw [hTrep x y]; simp
    by_cases hsub : Subsingleton L
    · exact ⟨1, zero_lt_one, by ext x y; simp [Subsingleton.elim x 0]⟩
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨x, hx⟩ := exists_ne (0 : L)
      have hx0 : 0 < B₀ x x := hpos₀ x hx
      have hxB : 0 < B x x := hpos x hx
      rw [hBeq, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at hxB
      exact ⟨c, by nlinarith, hBeq⟩

end Schur

/-! ### 2. Positive Schur Witness on $\mathfrak{so}(3) \cong \mathrm{Milnor3}\;1\;1\;1$ -/

namespace Milnor3

private def so3InnerBilin : LinearMap.BilinForm ℝ (Milnor3 1 1 1) := innerₗ (Milnor3 1 1 1)

private theorem so3_inner_eq_sum (x y : Milnor3 1 1 1) :
    ⟪x, y⟫ = x.toEuclidean 0 * y.toEuclidean 0 + x.toEuclidean 1 * y.toEuclidean 1 +
      x.toEuclidean 2 * y.toEuclidean 2 := by
  change ⟪x.toEuclidean, y.toEuclidean⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]; ring

private theorem so3_inner_lieInvariant :
    LinearMap.BilinForm.lieInvariant (Milnor3 1 1 1) so3InnerBilin := fun x y z ↦ by
  change ⟪⁅x, y⁆, z⟫ = -⟪y, ⁅x, z⁆⟫
  simp only [so3_inner_eq_sum, toEuclidean_lie_zero, toEuclidean_lie_one, toEuclidean_lie_two]; ring

/-- On the simple three-dimensional real Lie algebra $\mathfrak{so}(3) = \mathrm{Milnor3}\;1\;1\;1$,
every $\mathrm{ad}$-equivariant linear endomorphism is a scalar multiple of the identity. -/
theorem isScalar_of_isAdEquivariant_so3 (T : Milnor3 1 1 1 →ₗ[ℝ] Milnor3 1 1 1)
    (hT : IsAdEquivariant T) : ∃ c : ℝ, T = c • LinearMap.id := by
  let e : Fin 3 → Milnor3 1 1 1 := fun i ↦ Milnor3.orthonormalBasis 1 1 1 i
  have hbr01 : ⁅e 0, e 1⁆ = e 2 := by ext i; fin_cases i <;> simp [e]
  have hbr20 : ⁅e 2, e 0⁆ = e 1 := by ext i; fin_cases i <;> simp [e]
  have he_self (i : Fin 3) : ⁅e i, T (e i)⁆ = 0 := by rw [← hT (e i) (e i), lie_self, map_zero]
  have h01 : (T (e 0)).toEuclidean 1 = 0 ∧ (T (e 0)).toEuclidean 2 = 0 := by
    have h1 := congrArg (fun u : Milnor3 1 1 1 ↦ u.toEuclidean 1) (he_self 0)
    have h2 := congrArg (fun u : Milnor3 1 1 1 ↦ u.toEuclidean 2) (he_self 0)
    simp only [toEuclidean_lie_one, toEuclidean_lie_two, e, toEuclidean_orthonormalBasis] at h1 h2
    change 1 * (0 * (T (e 0)).toEuclidean 0 - 1 * (T (e 0)).toEuclidean 2) = 0 at h1
    change 1 * (1 * (T (e 0)).toEuclidean 1 - 0 * (T (e 0)).toEuclidean 0) = 0 at h2
    exact ⟨by linarith, by linarith⟩
  set c : ℝ := (T (e 0)).toEuclidean 0
  have hT0 : T (e 0) = c • e 0 := by ext i; fin_cases i <;> simp [c, e, h01.1, h01.2]
  have hT1 : T (e 1) = c • e 1 := by
    have h := hT (e 2) (e 0); rwa [hbr20, hT0, lie_smul, hbr20] at h
  have hT2 : T (e 2) = c • e 2 := by
    have h := hT (e 0) (e 1); rwa [hbr01, hT1, lie_smul, hbr01] at h
  refine ⟨c, (orthonormalBasis 1 1 1).toBasis.ext fun i ↦ ?_⟩
  fin_cases i
  · exact hT0
  · exact hT1
  · exact hT2

/-- **Positive Schur witness on $\mathfrak{so}(3)$.** Every symmetric positive-definite
$\mathrm{ad}$-invariant bilinear form on `LieAlgebra.Milnor3 1 1 1` is a positive scalar multiple
of its standard Euclidean inner product. -/
theorem forall_exists_pos_smul_eq_so3 (B : LinearMap.BilinForm ℝ (Milnor3 1 1 1))
    (hsymm : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hinv : B.lieInvariant (Milnor3 1 1 1)) :
    ∃ c : ℝ, 0 < c ∧ B = c • (innerₗ (Milnor3 1 1 1) : LinearMap.BilinForm ℝ (Milnor3 1 1 1)) := by
  have hpos₀ : so3InnerBilin.toQuadraticMap.PosDef :=
    (LinearMap.BilinForm.posDef_toQuadraticMap_iff so3InnerBilin).mpr fun x hx ↦
      real_inner_self_pos.mpr hx
  have hsymm₀ : so3InnerBilin.IsSymm := ⟨fun x y ↦ real_inner_comm y x⟩
  exact (forall_exists_pos_smul_eq_iff_isScalar so3InnerBilin hsymm₀ hpos₀
    so3_inner_lieInvariant).mpr (fun T _ hT ↦ isScalar_of_isAdEquivariant_so3 T hT)
    B hsymm hpos hinv

/-- Non-tautology `[Nontrivial]` negative witness for `LieAlgebra.IsAdEquivariant`: on
$\mathfrak{so}(3) = \mathrm{Milnor3}\;1\;1\;1$, the rank-one projection onto the first
orthonormal basis vector is not $\mathrm{ad}$-equivariant. -/
theorem exists_not_isAdEquivariant_so3 :
    ∃ T : Milnor3 1 1 1 →ₗ[ℝ] Milnor3 1 1 1, ¬ IsAdEquivariant T := by
  let b := (Milnor3.orthonormalBasis 1 1 1).toBasis
  let T : Milnor3 1 1 1 →ₗ[ℝ] Milnor3 1 1 1 := (b.coord 0).smulRight (b 0)
  refine ⟨T, fun hT ↦ ?_⟩
  obtain ⟨c, hc⟩ := isScalar_of_isAdEquivariant_so3 T hT
  have h0 := congrArg (fun u ↦ b.repr u 0) (LinearMap.congr_fun hc (b 0))
  have h1 := congrArg (fun u ↦ b.repr u 1) (LinearMap.congr_fun hc (b 1))
  simp [T] at h0 h1
  linarith

end Milnor3

end LieAlgebra

/-! ### 3. Compactness of Connected Centerless Groups with `ad`-Invariant Inner Products -/

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section CompactSemisimple

private theorem two_le_finrank_of_center_eq_bot {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L] (hcenter : LieAlgebra.center F L = ⊥)
    (hne : Module.finrank F L ≠ 0) : 2 ≤ Module.finrank F L := by
  by_contra hlt
  let b := Module.finBasisOfFinrankEq F L (by omega : Module.finrank F L = 1)
  have hab (x y : L) : ⁅x, y⁆ = 0 := by
    have hx : x = b.repr x 0 • b 0 := by simpa [Fin.sum_univ_one] using (b.sum_repr x).symm
    have hy : y = b.repr y 0 • b 0 := by simpa [Fin.sum_univ_one] using (b.sum_repr y).symm
    rw [hx, hy, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hb0 : b 0 ∈ LieAlgebra.center F L := by
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]; exact hab (b 0)
  rw [hcenter, LieSubmodule.mem_bot] at hb0
  exact b.ne_zero 0 hb0

/-- **Bonnet--Myers compactness for centerless Lie groups with an $\mathrm{ad}$-invariant inner
product.** Let `G` be a connected finite-dimensional smooth real Lie group whose tangent Lie
algebra `𝔤` has trivial center and admits a symmetric positive-definite `ad`-invariant bilinear
form. Then `G` is compact (and hence has finite center). -/
theorem compactSpace_of_center_eq_bot_of_exists_posDef_lieInvariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [PreconnectedSpace G]
    (hcenter : LieAlgebra.center ℝ (GroupLieAlgebra I G) = ⊥)
    (hB : ∃ B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G),
      B.IsSymm ∧ B.toQuadraticMap.PosDef ∧ B.lieInvariant (GroupLieAlgebra I G)) :
    CompactSpace G := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  by_cases hdim0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    have : Subsingleton H := ⟨fun x y ↦ I.injective (Subsingleton.elim (I x) (I y))⟩
    have : DiscreteTopology G := ChartedSpace.discreteTopology H G
    have : Subsingleton G := ⟨fun x y ↦ by
      have huniv : ({x} : Set G) = Set.univ :=
        IsClopen.eq_univ ⟨isClosed_singleton, isOpen_discrete _⟩ (Set.singleton_nonempty x)
      exact (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)).symm⟩
    infer_instance
  · have hfin_eq : Module.finrank ℝ (GroupLieAlgebra I G) = Module.finrank ℝ E := rfl
    have hn2 : 2 ≤ Module.finrank ℝ E :=
      hfin_eq ▸ two_le_finrank_of_center_eq_bot hcenter (hfin_eq.symm ▸ hdim0)
    obtain ⟨B, hsymm, hpos, hinv⟩ := hB
    let b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
      B.toContinuousBilinearMap
    have hbsymm : ∀ v w, b v w = b w v := fun v w ↦ by
      simpa only [b, LinearMap.toContinuousBilinearMap_apply] using hsymm.eq v w
    have hbpos : ∀ v, v ≠ 0 → 0 < b v v := fun v hv ↦
      (LinearMap.BilinForm.posDef_toQuadraticMap_iff B).mp hpos v hv
    let m := leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) b hbsymm hbpos
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨m.toRiemannianMetric⟩
    have : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle m
    have : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    have hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
        inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c :=
      inner_mulInvariantVectorField_leftInvariantMetric (by simp) b hbsymm hbpos
    have had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
        (innerₗ (TangentSpace I (1 : G))) := fun x y z ↦ by
      have hm1 (u v : TangentSpace I (1 : G)) : innerₗ (TangentSpace I (1 : G)) u v = B u v := by
        change (m.inner 1 u) v = B u v
        rw [leftInvariantMetric_inner_one (I := I) (G := G) (m := ∞) (n := ∞) (by simp)
          b hbsymm hbpos]; rfl
      rw [hm1, hm1]; exact hinv x y z
    have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I
    let S : Set (TangentSpace I (1 : G)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := by
      have : Nontrivial (TangentSpace I (1 : G)) := by
        rw [← Module.finrank_pos_iff (R := ℝ)]; change 0 < Module.finrank ℝ E; omega
      obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I (1 : G))
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    let ricFn : TangentSpace I (1 : G) → ℝ :=
      fun a ↦ (CovariantDerivative.leviCivitaConnection I G).ricciTensor 1 a a
    have hricFn_cont : Continuous ricFn := by
      let bG := Module.finBasis ℝ (TangentSpace I (1 : G))
      let K := killingForm ℝ (TangentSpace I (1 : G))
      have heq : ricFn = fun a ↦ -(4 : ℝ)⁻¹ *
          ∑ i, ∑ j, bG.repr a i * bG.repr a j * K (bG j) (bG i) := funext fun a ↦ by
        simp only [ricFn, hcov.ricciTensor_one hL had a a, K]; congr 1
        have ha_sum : a = ∑ i, bG.repr a i • bG i := (bG.sum_repr a).symm
        conv_lhs => rw [ha_sum]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        continuous_finsetSum _ fun j _ ↦ ?_)
      exact (((bG.coord i).continuous_of_finiteDimensional.mul
        (bG.coord j).continuous_of_finiteDimensional).mul continuous_const)
    obtain ⟨u₀, hu₀S, hu₀min⟩ :=
      (isCompact_sphere (0 : TangentSpace I (1 : G)) 1).exists_isMinOn hS_ne
        hricFn_cont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀S; exact zero_ne_one hu₀S
    have hc_pos : 0 < ricFn u₀ := by
      refine lt_of_le_of_ne (hcov.ricciTensor_self_nonneg hL had 1 u₀) (Ne.symm fun h0 ↦ ?_)
      have hmem := (hcov.ricciTensor_one_self_eq_zero_iff hL had u₀).mp h0
      rw [hcenter, LieSubmodule.mem_bot] at hmem; exact hu₀_ne hmem
    have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith
    set k : ℝ := ricFn u₀ / ((Module.finrank ℝ E : ℝ) - 1)
    have hk_pos : 0 < k := div_pos hc_pos hn1_pos
    have hRic_bound : ∀ (x : G) (v : TangentSpace I x),
        ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
          (CovariantDerivative.leviCivitaConnection I G).ricciTensor x v v := by
      intro x v
      obtain ⟨(a : TangentSpace I (1 : G)), rfl⟩ := exists_mulInvariantVectorField_eq v
      have hsq : ‖mulInvariantVectorField a x‖ ^ 2 = ‖a‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hL x a a]
      rw [hsq, hcov.ricciTensor_mulInvariantVectorField hL had a a x,
        ← hcov.ricciTensor_one hL had a a, mul_div_cancel₀ _ hn1_pos.ne']
      by_cases ha : a = 0
      · subst ha; simp [ricFn]
      · have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have huS : ‖a‖⁻¹ • a ∈ S := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hna), inv_mul_cancel₀ hna.ne']
        have hmin : ricFn u₀ ≤ ricFn (‖a‖⁻¹ • a) := hu₀min huS
        have hscale : ricFn (‖a‖⁻¹ • a) = ‖a‖⁻¹ ^ 2 * ricFn a := by
          simp only [ricFn, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
        rw [hscale] at hmin
        have hmul := mul_le_mul_of_nonneg_left hmin (pow_nonneg hna.le 2)
        have hsimp : ‖a‖ ^ 2 * (‖a‖⁻¹ ^ 2 * ricFn a) = ricFn a := by field_simp [hna.ne']
        change ricFn u₀ * ‖a‖ ^ 2 ≤ ricFn a; linarith
    let _ : MetricSpace G := TauCeti.MetricSpace.ofRiemannianMetric I G
    have : CompleteSpace G := completeSpace_ofRiemannianMetric_of_inner_mulInvariantVectorField hL
    exact TauCeti.Manifold.compactSpace_of_completeSpace_of_ricciTensor_ge
      (I := I) hn2 hk_pos hRic_bound

end CompactSemisimple

/-! ### 4. Global Splitting of Simply Connected Lie Groups with `ad`-Invariant Inner Products -/

section SimplyConnectedSplitting

universe uE uH uG

private theorem exists_smooth_addHom_of_vanish_derived
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type uG} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [SimplyConnectedSpace G] (α : Module.Dual ℝ (GroupLieAlgebra I G))
    (hα : ∀ X Y : GroupLieAlgebra I G, α ⁅X, Y⁆ = 0) :
    ∃ f : G → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f 1 = 0 ∧ (∀ g h : G, f (g * h) = f g + f h) ∧
      (∀ (g : G) (X : GroupLieAlgebra I G),
        mfderiv I 𝓘(ℝ) f g (mulInvariantVectorField X g) = α X) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let ν : SmoothForm I G ℝ 1 := leftInvariantOneForm (I := I) α
  have hνL : ν.IsLeftInvariant := isLeftInvariant_leftInvariantOneForm (I := I) α
  have hclosed : mextDeriv ν.val = 0 := by
    funext g; ext v
    obtain ⟨X, hX⟩ := exists_mulInvariantVectorField_eq (v 0)
    obtain ⟨Y, hY⟩ := exists_mulInvariantVectorField_eq (v 1)
    have hv : v = ![mulInvariantVectorField X g, mulInvariantVectorField Y g] := by
      ext i; fin_cases i <;> simp [hX, hY]
    rw [hv, hνL.mextDeriv_one_mulInvariantVectorField g X Y]
    simp only [ν, leftInvariantOneForm_one, hα X Y, neg_zero, Pi.zero_apply,
      FunLike.coe_zero]
  obtain ⟨ψ, hψs, hdψ⟩ := exists_mextDeriv_eq_of_simplyConnectedSpace (I := I) (r := ⊤)
    (by simp) ν.isSmoothForm hclosed
  let f₀ : G → ℝ := fun g ↦ ψ g 0
  have hψeq : ψ = RoughForm.ofFunction I f₀ := RoughForm.eq_ofFunction ψ
  have hf₀ : ContMDiff I 𝓘(ℝ) ∞ f₀ := isSmoothForm_ofFunction_iff.mp (hψeq ▸ hψs)
  let f : G → ℝ := fun g ↦ f₀ g - f₀ 1
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f := hf₀.sub contMDiff_const
  have hf1 : f 1 = 0 := sub_self _
  have hmf (g : G) (v : TangentSpace I g) :
      mfderiv I 𝓘(ℝ) f g v = α (mfderiv I I (g⁻¹ * ·) g v) := by
    have hd : mextDeriv (RoughForm.ofFunction I f₀) g ![v] = ν.val g ![v] := by rw [← hψeq, hdψ]
    rw [mextDeriv_ofFunction_apply, leftInvariantOneForm_apply] at hd
    have h := HasMFDerivAt.sub (hf₀.mdifferentiable (by simp) g).hasMFDerivAt
      (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) (c := f₀ 1) (x := g))
    have h' := congrArg (fun L : TangentSpace I g →L[ℝ] ℝ ↦ L v) h.mfderiv
    change mfderiv I 𝓘(ℝ) f g v = (mfderiv I 𝓘(ℝ) f₀ g - 0) v at h'
    have hsub : mfderiv I 𝓘(ℝ) f g v = mfderiv I 𝓘(ℝ) f₀ g v := by
      simpa only [sub_apply, zero_apply, sub_zero] using h'
    exact hsub.trans hd
  have hmf_inv (g : G) (X : GroupLieAlgebra I G) :
      mfderiv I 𝓘(ℝ) f g (mulInvariantVectorField X g) = α X := by
    rw [hmf, mfderiv_inv_mul_mulInvariantVectorField]
  have hmul (g h : G) : f (g * h) = f g + f h := by
    let φ : G → ℝ := (fun y ↦ f (g * y)) - f
    have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ := (hf_sm.comp contMDiff_mul_left).sub hf_sm
    have hφ_zero (x : G) : mfderiv I 𝓘(ℝ) φ x = 0 := by
      ext v; obtain ⟨X, rfl⟩ := exists_mulInvariantVectorField_eq v
      let L1 : TangentSpace I x →L[ℝ] ℝ :=
        (mfderiv I 𝓘(ℝ) f (g * x)).comp (mfderiv I I (g * ·) x)
      let L2 : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f x
      have hL1 : L1 (mulInvariantVectorField X x) = α X := by
        change mfderiv I 𝓘(ℝ) f (g * x) (mfderiv I I (g * ·) x (mulInvariantVectorField X x)) = α X
        rw [mfderiv_mul_left_mulInvariantVectorField, hmf_inv]
      have hd1 : HasMFDerivAt I 𝓘(ℝ) (fun y ↦ f (g * y)) x L1 :=
        (hf_sm.mdifferentiable (by simp) (g * x)).hasMFDerivAt.comp x
          ((contMDiff_mul_left (I := I) (n := ∞) (a := g)).mdifferentiable (by simp) x).hasMFDerivAt
      have hdsub := HasMFDerivAt.sub (I := I) (E' := ℝ) hd1
        ((hf_sm.mdifferentiable (by simp) x).hasMFDerivAt : HasMFDerivAt I 𝓘(ℝ) f x L2)
      have hsub := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (mulInvariantVectorField X x))
        hdsub.mfderiv
      change mfderiv I 𝓘(ℝ) φ x (mulInvariantVectorField X x) =
        L1 (mulInvariantVectorField X x) - L2 (mulInvariantVectorField X x) at hsub
      have hL2 : L2 (mulInvariantVectorField X x) = α X := hmf_inv x X
      rw [hsub, hL1, hL2, sub_self]; rfl
    have hconst := (hφ_sm.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hφ_zero h 1
    simp only [φ, Pi.sub_apply, mul_one, hf1, sub_zero] at hconst; linarith
  exact ⟨f, hf_sm, hf1, hmul, hmf_inv⟩

private theorem lieExp_symm_eq_mulInvariantExp
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type uG} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] (a : GroupLieAlgebra I G) :
    lieExp (I := I)
        ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).symm a) =
      mulInvariantExp (I := I) (G := G) a := by
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  rw [lieExp_eq_mulInvariantExp,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply BoundarylessManifold.isInteriorPoint,
    eLie.apply_symm_apply]

private theorem mulInvariantExp_center_mem_center
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type uG} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [PreconnectedSpace G]
    (z : GroupLieAlgebra I G) (hz : z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G)) :
    mulInvariantExp (I := I) (G := G) z ∈ Subgroup.center G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hmem_cent : eLie.symm z ∈ LieAlgebra.center ℝ (LeftInvariantDerivation I G) := by
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]; intro Y; apply eLie.injective
    change eLie ⁅eLie.symm z, Y⁆ = eLie 0
    rw [LieEquiv.map_lie, eLie.apply_symm_apply, map_zero]
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker] at hz
    exact hz (eLie Y)
  have hmem_sub : eLie.symm z ∈ lieSubalgebraOfSubgroup (I := I) (Subgroup.center G) := by
    rw [lieSubalgebraOfSubgroup_center]; exact hmem_cent
  have hmem_exp := lieExp_mem_of_mem_lieSubalgebraOfSubgroup Subgroup.isClosed_center hmem_sub
  rwa [lieExp_symm_eq_mulInvariantExp] at hmem_exp

private theorem mulInvariantExp_center_add
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type uG} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [PreconnectedSpace G]
    (u v : GroupLieAlgebra I G)
    (hu : u ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G)) :
    mulInvariantExp (I := I) (G := G) (u + v) =
      mulInvariantExp (I := I) (G := G) u * mulInvariantExp (I := I) (G := G) v := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hcomm (t : ℝ) : Commute (lieExp (I := I) (t • eLie.symm u))
      (lieExp (I := I) (t • eLie.symm v)) := by
    have hEq : lieExp (I := I) (t • eLie.symm u) =
        mulInvariantExp (I := I) (G := G) (t • u) := by
      rw [← map_smul, lieExp_symm_eq_mulInvariantExp]
    rw [hEq]
    exact (Subgroup.mem_center_iff.mp
      (mulInvariantExp_center_mem_center (t • u) (Submodule.smul_mem _ t hu)) _).symm
  have hadd := lieExp_add_of_commute (I := I) (G := G) hcomm
  rw [← lieExp_symm_eq_mulInvariantExp (u + v), map_add, hadd,
    lieExp_symm_eq_mulInvariantExp u, lieExp_symm_eq_mulInvariantExp v]

private theorem exists_center_splitting_map_and_section
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type uG} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [SimplyConnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hsymm : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) (hinv : B.lieInvariant (GroupLieAlgebra I G)) :
    let Zsub := (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule
    let Dsub := (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule
    let dZ := Module.finrank ℝ Zsub
    let ZE := Fin dZ → ℝ
    ∃ (hcompl : IsCompl Zsub Dsub)
      (bZ : Module.Basis (Fin dZ) ℝ Zsub)
      (f : Fin dZ → G → ℝ) (ΦE : G → ZE) (σE : ZE → G),
      (ΦE = fun g i ↦ f i g) ∧
      ContMDiff I 𝓘(ℝ, ZE) ∞ ΦE ∧ ΦE 1 = 0 ∧ (∀ g h : G, ΦE (g * h) = ΦE g + ΦE h) ∧
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) ∧
      (∀ i (g : G) (X : GroupLieAlgebra I G),
        mfderiv I 𝓘(ℝ) (f i) g (mulInvariantVectorField X g) =
          (bZ.coord i) (Submodule.projectionOnto Zsub Dsub hcompl X)) ∧
      ContMDiff 𝓘(ℝ, ZE) I ∞ σE ∧ σE 0 = 1 ∧
      (∀ u v : ZE, σE (u + v) = σE u * σE v) ∧
      (∀ u : ZE, σE u ∈ Subgroup.center G) ∧
      (∀ v : ZE, ΦE (σE v) = v) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let Zsub := (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule
  let Dsub := (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule
  have hcompl : IsCompl Zsub Dsub := LieSubmodule.isCompl_toSubmodule.mpr
    (B.isCompl_center_derivedSeries_one_of_anisotropic hsymm.isRefl hpos.anisotropic hinv)
  let projZ := Submodule.projectionOnto Zsub Dsub hcompl
  let dZ := Module.finrank ℝ Zsub
  let bZ := Module.finBasis ℝ Zsub
  let ZE := Fin dZ → ℝ
  let eZ : Zsub ≃ₗ[ℝ] ZE := bZ.equivFun
  have hprojZ_lie (X Y : GroupLieAlgebra I G) : projZ ⁅X, Y⁆ = 0 :=
    Submodule.projectionOnto_apply_right hcompl ⟨⁅X, Y⁆,
      LieSubmodule.lie_mem_lie (by trivial : X ∈ (⊤ : LieIdeal ℝ (GroupLieAlgebra I G)))
        (by trivial : Y ∈ (⊤ : LieIdeal ℝ (GroupLieAlgebra I G)))⟩
  have hcoord (i : Fin dZ) :
      ∃ f : G → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f 1 = 0 ∧ (∀ g h : G, f (g * h) = f g + f h) ∧
        (∀ (g : G) (X : GroupLieAlgebra I G),
          mfderiv I 𝓘(ℝ) f g (mulInvariantVectorField X g) = (bZ.coord i) (projZ X)) :=
    exists_smooth_addHom_of_vanish_derived ((bZ.coord i).comp projZ) fun X Y ↦ by
      simp [hprojZ_lie X Y]
  choose f hf_sm hf_one hf_mul hf_mf using hcoord
  let ΦE : G → ZE := fun g i ↦ f i g
  let ιZ : ZE →L[ℝ] E := (Zsub.subtype.comp eZ.symm.toLinearMap).toContinuousLinearMap
  let σE : ZE → G := fun v ↦ mulInvariantExp (I := I) (G := G) (ιZ v)
  have hΦEσE (v : ZE) : ΦE (σE v) = v := by
    ext i; let vG : GroupLieAlgebra I G := (eZ.symm v : Zsub)
    have hγ_deriv (t : ℝ) : HasDerivAt
        (fun s : ℝ ↦ f i (mulInvariantExp (I := I) (G := G) (s • vG)) - s * v i) 0 t := by
      have h2 := ((hf_sm i).mdifferentiable (by simp) _).hasMFDerivAt.comp t
        (hasMFDerivAt_mulInvariantExp_smul (I := I) (G := G) vG t)
      let Lexp : ℝ →L[ℝ] ℝ :=
        (mfderiv I 𝓘(ℝ) (f i) (mulInvariantExp (I := I) (G := G) (t • vG))).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField vG
            (mulInvariantExp (I := I) (G := G) (t • vG))))
      have hval : Lexp 1 = v i := by
        change (mfderiv I 𝓘(ℝ) (f i) (mulInvariantExp (I := I) (G := G) (t • vG)))
            (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField vG
              (mulInvariantExp (I := I) (G := G) (t • vG)))) 1) = v i
        rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, hf_mf i,
          Submodule.projectionOnto_apply_left hcompl]
        exact congrFun (eZ.apply_symm_apply v) i
      let Llin : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v i)
      have hF : HasFDerivAt
          (fun s : ℝ ↦ f i (mulInvariantExp (I := I) (G := G) (s • vG)) - Llin s)
          (Lexp - Llin) t :=
        (h2.sub (Llin.hasMFDerivAt (x := t))).hasFDerivAt
      have hdsub := hF.hasDerivAt
      have hval_sub : (Lexp - Llin) 1 = 0 := by simp [Llin, hval]
      simpa only [Llin, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
        hval_sub] using hdsub
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hγ_deriv t).differentiableAt)
      (fun t ↦ (hγ_deriv t).deriv) 1 0
    have h0 : f i (mulInvariantExp (I := I) (G := G) ((0 : ℝ) • vG)) = 0 := by
      rw [zero_smul, mulInvariantExp_zero]; exact hf_one i
    simp only [one_smul, one_mul, zero_mul, sub_zero, h0] at hconst
    exact sub_eq_zero.mp hconst
  refine ⟨hcompl, bZ, f, ΦE, σE, rfl, contMDiff_pi_module_iff.mpr hf_sm,
    funext fun i ↦ hf_one i, fun g h ↦ funext fun i ↦ hf_mul i g h, hf_sm, hf_mf,
    (contMDiff_mulInvariantExp (I := I) (G := G)).comp ιZ.contDiff.contMDiff,
    by simp only [σE, map_zero]; exact mulInvariantExp_zero (I := I) (G := G),
    fun u v ↦ ?_, fun u ↦ mulInvariantExp_center_mem_center _ (eZ.symm u).property, hΦEσE⟩
  have hι_eq (w : ZE) : ιZ w = (eZ.symm w : GroupLieAlgebra I G) := rfl
  rw [show σE (u + v) = mulInvariantExp (I := I) (G := G)
    ((eZ.symm u : GroupLieAlgebra I G) + (eZ.symm v : GroupLieAlgebra I G)) by
    simp only [σE, map_add]; rfl]
  simpa only [σE, hι_eq] using mulInvariantExp_center_add (I := I) (G := G)
    (eZ.symm u : GroupLieAlgebra I G) (eZ.symm v : GroupLieAlgebra I G)
    (eZ.symm u).property

private theorem kernel_center_bot_of_splitting
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type uG} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hsymm : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) (hinv : B.lieInvariant (GroupLieAlgebra I G))
    {dZ : ℕ}
    (hcompl : IsCompl (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule
      (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule)
    (bZ : Module.Basis (Fin dZ) ℝ (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule)
    (f : Fin dZ → G → ℝ) (hf_sm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i))
    (hf_mf : ∀ i (g : G) (X : GroupLieAlgebra I G),
      mfderiv I 𝓘(ℝ) (f i) g (mulInvariantVectorField X g) =
        (bZ.coord i) (Submodule.projectionOnto
          (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule
          (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule hcompl X))
    (K : Subgroup G) (hK_mem : ∀ g, g ∈ K ↔ ∀ i, f i g = 0)
    (hK_closed : IsClosed (K : Set G)) [PreconnectedSpace K]
    (splitEquiv : G ≃ₜ* K × Multiplicative (Fin dZ → ℝ)) :
    let dK := EmbeddedLieSubgroupData.ofIsClosed (I := I) hK_closed
    let EK := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
    let _ : ChartedSpace EK K := dK.chartedSpace
    have : LieGroup 𝓘(ℝ, EK) ∞ K := dK.lieGroup
    CompactSpace K ∧ Finite (Subgroup.center K) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let Zsub := (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule
  let Dsub := (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule
  let dK := EmbeddedLieSubgroupData.ofIsClosed (I := I) hK_closed
  let EK := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  let _ : ChartedSpace EK K := dK.chartedSpace
  have : LieGroup 𝓘(ℝ, EK) ∞ K := dK.lieGroup
  have : FiniteDimensional ℝ EK := inferInstance
  have : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Fin dZ → ℝ)
      (Multiplicative (Fin dZ → ℝ))) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let eK := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, EK)) (G := K)
    BoundarylessManifold.isInteriorPoint
  let ιK : GroupLieAlgebra 𝓘(ℝ, EK) K →ₗ⁅ℝ⁆ GroupLieAlgebra I G :=
    eLie.toLieHom.comp (dK.lieMapSubtypeVal.comp eK.symm.toLieHom)
  have hιK_inj : Function.Injective ιK :=
    eLie.injective.comp (dK.injective_lieMapSubtypeVal.comp eK.symm.injective)
  have hιK_mem_D (X : GroupLieAlgebra 𝓘(ℝ, EK) K) : ιK X ∈ Dsub := by
    have hY := dK.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup (eK.symm X)
    have hexpK (t : ℝ) : mulInvariantExp (I := I) (G := G) (t • ιK X) ∈ K := by
      have h1 := (mem_lieSubalgebraOfSubgroup hK_closed).mp hY t
      have hsymm : eLie.symm (t • ιK X) = t • dK.lieMapSubtypeVal (eK.symm X) := by
        simp [ιK, map_smul]
      rwa [← lieExp_symm_eq_mulInvariantExp (t • ιK X), hsymm]
    have hproj0 : Submodule.projectionOnto Zsub Dsub hcompl (ιK X) = 0 := by
      apply bZ.repr.injective; ext i
      have hf_exp (t : ℝ) : f i (mulInvariantExp (I := I) (G := G) (t • ιK X)) = 0 :=
        (hK_mem _).mp (hexpK t) i
      have hderiv := ((hf_sm i).mdifferentiable (by simp) 1).hasMFDerivAt
        |>.hasDerivAt_comp_mulInvariantExp_smul_zero (ιK X)
      have hzero : HasDerivAt
          (fun t : ℝ ↦ f i (mulInvariantExp (I := I) (G := G) (t • ιK X))) 0 0 := by
        simpa only [hf_exp] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have hval : mfderiv I 𝓘(ℝ) (f i) 1 (mulInvariantVectorField (ιK X) 1) =
          (bZ.coord i) (Submodule.projectionOnto Zsub Dsub hcompl (ιK X)) := hf_mf i 1 (ιK X)
      rw [mulInvariantVectorField_one] at hval
      have h0 : (bZ.coord i) (Submodule.projectionOnto Zsub Dsub hcompl (ιK X)) = 0 :=
        hval.symm.trans (hderiv.unique hzero)
      simpa only [Module.Basis.coord_apply, map_zero, FunLike.coe_zero, Pi.zero_apply] using h0
    exact (Submodule.ker_projectionOnto hcompl).le hproj0
  have hdim_sum : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) K) +
      Module.finrank ℝ (Fin dZ → ℝ) = Module.finrank ℝ (LeftInvariantDerivation I G) := by
    let φ : ContMDiffMonoidMorphism I (𝓘(ℝ, EK).prod 𝓘(ℝ, Fin dZ → ℝ)) ∞
        G (K × Multiplicative (Fin dZ → ℝ)) :=
      { toMonoidHom := splitEquiv.toMulEquiv.toMonoidHom
        contMDiff_toFun := contMDiff_of_continuous_monoidHom splitEquiv splitEquiv.continuous }
    let ψ : ContMDiffMonoidMorphism (𝓘(ℝ, EK).prod 𝓘(ℝ, Fin dZ → ℝ)) I ∞
        (K × Multiplicative (Fin dZ → ℝ)) G :=
      { toMonoidHom := splitEquiv.symm.toMulEquiv.toMonoidHom
        contMDiff_toFun := contMDiff_of_continuous_monoidHom splitEquiv.symm
          splitEquiv.symm.continuous }
    have hψφ : ψ.comp φ = ContMDiffMonoidMorphism.id :=
      DFunLike.ext _ _ fun g ↦ by
        simp only [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
          ContMDiffMonoidMorphism.coe_id, id_eq]
        exact splitEquiv.symm_apply_apply g
    have hφψ : φ.comp ψ = ContMDiffMonoidMorphism.id :=
      DFunLike.ext _ _ fun p ↦ by
        simp only [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
          ContMDiffMonoidMorphism.coe_id, id_eq]
        exact splitEquiv.apply_symm_apply p
    have hlie_bij : Function.Bijective (lieMap φ) :=
      ⟨Function.HasLeftInverse.injective ⟨lieMap ψ, fun X ↦ by
        rw [← LieHom.comp_apply, ← lieMap_comp, hψφ, lieMap_id]; rfl⟩,
       Function.HasRightInverse.surjective ⟨lieMap ψ, fun Y ↦ by
        rw [← LieHom.comp_apply, ← lieMap_comp, hφψ, lieMap_id]; rfl⟩⟩
    let eq1 := (LieEquiv.ofBijective (lieMap φ) hlie_bij).toLinearEquiv.trans
      (prodLieEquiv (I := 𝓘(ℝ, EK)) (I' := 𝓘(ℝ, Fin dZ → ℝ))).toLinearEquiv
    have hdimZ : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, Fin dZ → ℝ)
        (Multiplicative (Fin dZ → ℝ))) = Module.finrank ℝ (Fin dZ → ℝ) :=
      finrank_leftInvariantDerivation_eq_modelVectorSpace BoundarylessManifold.isInteriorPoint
    have hdim_eq := eq1.finrank_eq
    rw [Module.finrank_prod, hdimZ] at hdim_eq; exact hdim_eq.symm
  have hdimK_eq_D : Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, EK) K) = Module.finrank ℝ Dsub := by
    have h1 := eK.toLinearEquiv.finrank_eq; have h2 := eLie.toLinearEquiv.finrank_eq
    have h3 : Module.finrank ℝ Zsub = Module.finrank ℝ (Fin dZ → ℝ) :=
      bZ.equivFun.finrank_eq
    have h4 : Module.finrank ℝ Zsub + Module.finrank ℝ Dsub =
        Module.finrank ℝ (GroupLieAlgebra I G) :=
      Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  have hιKD_surj : Function.Surjective (ιK.toLinearMap.codRestrict Dsub hιK_mem_D) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimK_eq_D).mp fun x y hxy ↦
      hιK_inj (congrArg Subtype.val hxy)
  have hK_center_bot : LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, EK) K) = ⊥ := by
    rw [eq_bot_iff]; intro a ha; rw [LieSubmodule.mem_bot]
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker] at ha
    have hD_cent : (⟨ιK a, hιK_mem_D a⟩ : LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1) ∈
        LieAlgebra.center ℝ (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1) := by
      rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]; intro y
      obtain ⟨b, hb⟩ := hιKD_surj y; apply Subtype.ext
      have hb' : (y : GroupLieAlgebra I G) = ιK b := (congrArg Subtype.val hb).symm
      change ⁅ιK a, (y : GroupLieAlgebra I G)⁆ = 0
      rw [hb', ← LieHom.map_lie, ha b, map_zero]
    have : LieAlgebra.IsSemisimple ℝ (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1) :=
      B.isSemisimple_derivedSeries_one_of_anisotropic hsymm.isRefl hpos.anisotropic hinv
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hD_cent
    exact hιK_inj ((congrArg Subtype.val hD_cent).trans (map_zero ιK).symm)
  have hK_center_deriv_bot : LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) K) = ⊥ := by
    rw [eq_bot_iff]; intro X hX; rw [LieSubmodule.mem_bot]
    have h1 : eK X ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, EK) K) := by
      rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker] at hX ⊢
      intro y; rw [← eK.apply_symm_apply y, ← LieEquiv.map_lie, hX (eK.symm y), map_zero]
    rw [hK_center_bot, LieSubmodule.mem_bot] at h1
    exact eK.injective (h1.trans (map_zero eK).symm)
  have hK_compact : CompactSpace K :=
    compactSpace_of_center_eq_bot_of_exists_posDef_lieInvariant hK_center_bot
      ⟨B.compl₁₂ ιK.toLinearMap ιK.toLinearMap, hsymm.compl₁₂ ιK.toLinearMap,
        B.posDef_toQuadraticMap_compl₁₂ hpos ιK.toLinearMap hιK_inj, hinv.compl₁₂ ιK⟩
  have : T2Space K := (𝓘(ℝ, EK)).t2Space_of_lieGroup ∞
  exact ⟨hK_compact, finite_center_of_center_eq_bot hK_center_deriv_bot⟩

/-- **Global splitting of a simply connected Lie group with an $\mathrm{ad}$-invariant inner
product.** Let `G` be a simply connected finite-dimensional smooth real Lie group whose tangent Lie
algebra admits a symmetric positive-definite `ad`-invariant bilinear form. Then `G` splits as a
product `K × Multiplicative Z`, where `K` is a compact connected smooth real Lie group with finite
center and `Z` is a finite-dimensional real normed vector space. -/
theorem simplyConnected_biInvariant_splitting
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type uG} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [SimplyConnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hsymm : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) (hinv : B.lieInvariant (GroupLieAlgebra I G)) :
    ∃ (K : Type uG) (_ : TopologicalSpace K) (_ : Group K)
      (EK : Type uG) (_ : NormedAddCommGroup EK) (_ : NormedSpace ℝ EK)
      (_ : FiniteDimensional ℝ EK)
      (_ : ChartedSpace EK K) (_ : LieGroup 𝓘(ℝ, EK) ∞ K)
      (_ : CompactSpace K) (_ : ConnectedSpace K) (_ : Finite (Subgroup.center K))
      (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : FiniteDimensional ℝ Z),
      Nonempty (G ≃ₜ* K × Multiplicative Z) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨hcompl, bZ, f, ΦE, σE, hΦE_def, hΦE_sm, hΦE_one, hΦE_mul, hf_sm, hf_mf,
      hσE_sm, hσE_zero, hσE_add, hσE_cent, hΦEσE⟩ :=
    exists_center_splitting_map_and_section B hsymm hpos hinv
  let ZE := Fin (Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule) → ℝ
  let Φhom : G →* Multiplicative ZE :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ΦE g)
      map_one' := by simp [hΦE_one]
      map_mul' := fun g h ↦ by simp [hΦE_mul, ofAdd_add] }
  let K : Subgroup G := Φhom.ker
  have hK_mem (g : G) : g ∈ K ↔ ΦE g = 0 := by simp [K, Φhom, MonoidHom.mem_ker]
  have hK_mem' (g : G) : g ∈ K ↔ ∀ i, f i g = 0 := by
    rw [hK_mem, hΦE_def]; exact funext_iff
  have hK_closed : IsClosed (K : Set G) := by
    have hset : (K : Set G) = ΦE ⁻¹' {0} := Set.ext fun g ↦ by simp [hK_mem]
    rw [hset]; exact isClosed_singleton.preimage hΦE_sm.continuous
  have hr_mem (g : G) : g * (σE (ΦE g))⁻¹ ∈ K := by
    rw [hK_mem, hΦE_mul]
    have h0 : ΦE (σE (ΦE g) * (σE (ΦE g))⁻¹) = 0 := by rw [mul_inv_cancel, hΦE_one]
    rw [hΦE_mul, hΦEσE] at h0
    rw [eq_neg_of_add_eq_zero_right h0, add_neg_cancel]
  let r : G → K := fun g ↦ ⟨g * (σE (ΦE g))⁻¹, hr_mem g⟩
  have hr_cont : Continuous r :=
    (continuous_id.mul (hσE_sm.continuous.comp hΦE_sm.continuous).inv).subtype_mk hr_mem
  have hr_surj : Function.Surjective r := fun ⟨k, hk⟩ ↦
    ⟨k, Subtype.ext (by simp [r, (hK_mem k).mp hk, hσE_zero])⟩
  have : ConnectedSpace K :=
    { toPreconnectedSpace := preconnectedSpace_iff_univ.mpr <| by
        rw [← Set.range_eq_univ.mpr hr_surj, ← Set.image_univ]
        exact isPreconnected_univ.image r hr_cont.continuousOn
      toNonempty := ⟨1⟩ }
  let splitEquiv : G ≃ₜ* K × Multiplicative ZE :=
    { toFun := fun g ↦ (r g, Multiplicative.ofAdd (ΦE g))
      invFun := fun p ↦ (p.1 : G) * σE (Multiplicative.toAdd p.2)
      left_inv := fun g ↦ by simp [r, inv_mul_cancel_right]
      right_inv := fun ⟨⟨k, hk⟩, z⟩ ↦ by
        have hΦval : ΦE (k * σE (Multiplicative.toAdd z)) = Multiplicative.toAdd z := by
          rw [hΦE_mul, (hK_mem k).mp hk, zero_add, hΦEσE]
        exact Prod.ext (Subtype.ext (by simp [r, hΦval, mul_inv_cancel_right])) (by simp [hΦval])
      map_mul' := fun g h ↦ by
        refine Prod.ext (Subtype.ext ?_) (by simp [hΦE_mul, ofAdd_add])
        change (g * h) * (σE (ΦE (g * h)))⁻¹ = (g * (σE (ΦE g))⁻¹) * (h * (σE (ΦE h))⁻¹)
        rw [hΦE_mul, hσE_add, mul_inv_rev]
        have hcent_inv : (σE (ΦE g))⁻¹ ∈ Subgroup.center G :=
          (Subgroup.center G).inv_mem (hσE_cent (ΦE g))
        have hcomm : (σE (ΦE g))⁻¹ * h = h * (σE (ΦE g))⁻¹ :=
          (Subgroup.mem_center_iff.mp hcent_inv h).symm
        have hc2 : (σE (ΦE h))⁻¹ * (σE (ΦE g))⁻¹ = (σE (ΦE g))⁻¹ * (σE (ΦE h))⁻¹ :=
          Subgroup.mem_center_iff.mp hcent_inv (σE (ΦE h))⁻¹
        calc (g * h) * ((σE (ΦE h))⁻¹ * (σE (ΦE g))⁻¹)
            = (g * h) * ((σE (ΦE g))⁻¹ * (σE (ΦE h))⁻¹) := by rw [hc2]
          _ = g * (h * (σE (ΦE g))⁻¹) * (σE (ΦE h))⁻¹ := by group
          _ = (g * (σE (ΦE g))⁻¹) * (h * (σE (ΦE h))⁻¹) := by rw [← hcomm]; group
      continuous_toFun := hr_cont.prodMk (continuous_ofAdd.comp hΦE_sm.continuous)
      continuous_invFun := (continuous_subtypeVal.comp continuous_fst).mul
        (hσE_sm.continuous.comp (continuous_toAdd.comp continuous_snd)) }
  let dK := EmbeddedLieSubgroupData.ofIsClosed (I := I) hK_closed
  let EK := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  let _ : ChartedSpace EK K := dK.chartedSpace
  have : LieGroup 𝓘(ℝ, EK) ∞ K := dK.lieGroup
  have : FiniteDimensional ℝ EK := inferInstance
  obtain ⟨_, _⟩ := kernel_center_bot_of_splitting B hsymm hpos hinv hcompl bZ f hf_sm hf_mf
    K hK_mem' hK_closed splitEquiv
  exact ⟨K, inferInstance, inferInstance, EK, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ZE, inferInstance, inferInstance, inferInstance, ⟨splitEquiv⟩⟩

end SimplyConnectedSplitting

/-! ### 5. Lattice Descent from `H × Multiplicative Z` to Quotients by Discrete Central Subgroups -/

section LatticeDescent

universe uEH uHH uH uZ

private theorem discreteTopology_snd_projection_of_compact
    {H : Type uH} [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [IsTopologicalGroup H]
    {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Γ : Subgroup (H × Multiplicative Z)) [DiscreteTopology Γ] :
    let Λ : AddSubgroup Z :=
      (Γ.map (MonoidHom.snd H (Multiplicative Z))).toAddSubgroup
    DiscreteTopology Λ := by
  intro Λ
  have hΓ_closed : IsClosed (Γ : Set (H × Multiplicative Z)) :=
    Subgroup.isClosed_of_discreteTopology
  let Kbox : Set (H × Multiplicative Z) :=
    (Set.univ : Set H) ×ˢ (Multiplicative.ofAdd '' Metric.closedBall (0 : Z) 1)
  have hball_compact : IsCompact Kbox :=
    isCompact_univ.prod ((isCompact_closedBall (0 : Z) 1).image continuous_ofAdd)
  have hfin : ((Γ : Set (H × Multiplicative Z)) ∩ Kbox).Finite :=
    (hball_compact.inter_left hΓ_closed).finite
      ((isDiscrete_iff_discreteTopology.mpr inferInstance).mono Set.inter_subset_left)
  let S : Set Z := (fun p : H × Multiplicative Z ↦ Multiplicative.toAdd p.2) ''
    ((Γ : Set (H × Multiplicative Z)) ∩ Kbox)
  have hS_sdiff_closed : IsClosed (S \ {0}) := (hfin.image _ |>.sdiff).isClosed
  have h0_mem : (0 : Z) ∈ Metric.ball (0 : Z) 1 \ (S \ {0}) :=
    ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ h.2 rfl⟩
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have hpre : ({0} : Set Λ) = Subtype.val ⁻¹' (Metric.ball (0 : Z) 1 \ (S \ {0})) := by
    ext ⟨z, hz⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_sdiff, Subtype.ext_iff,
      ZeroMemClass.coe_zero]
    refine ⟨fun h ↦ h ▸ h0_mem, fun ⟨hball, hnot⟩ ↦ ?_⟩
    by_contra hz0; apply hnot
    obtain ⟨⟨h, z'⟩, hγ, hz'⟩ := hz
    have hzz : Multiplicative.toAdd z' = z := congrArg Multiplicative.toAdd hz'
    exact ⟨⟨(h, z'), ⟨hγ, ⟨Set.mem_univ h, z, Metric.ball_subset_closedBall hball,
      by rw [← hzz, ofAdd_toAdd]⟩⟩, hzz⟩, hz0⟩
  rw [hpre]
  exact (Metric.isOpen_ball.sdiff hS_sdiff_closed).preimage continuous_subtypeVal

private theorem lattice_descent_isZLattice
    {H : Type uH} [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [IsTopologicalGroup H] [Finite (Subgroup.center H)]
    {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Γ : Subgroup (H × Multiplicative Z)) [DiscreteTopology Γ]
    (hΓ_cent : Γ ≤ Subgroup.center (H × Multiplicative Z))
    (Λ : AddSubgroup Z)
    (hΛ : Λ = (Γ.map (MonoidHom.snd H (Multiplicative Z))).toAddSubgroup)
    (W : Submodule ℝ Z) (hW : W = Submodule.span ℝ (Λ : Set Z))
    (ΓW : Submodule ℤ W)
    (hΓW : ∀ w : W, w ∈ ΓW ↔ (1, Multiplicative.ofAdd (w : Z)) ∈ Γ) :
    ∃ (_ : DiscreteTopology ΓW), IsZLattice ℝ ΓW := by
  subst hΛ; subst hW
  let Λ₀ : AddSubgroup Z := (Γ.map (MonoidHom.snd H (Multiplicative Z))).toAddSubgroup
  have : DiscreteTopology Λ₀ := discreteTopology_snd_projection_of_compact Γ
  let m : ℕ := Nat.card (Subgroup.center H)
  have hm_pos : 0 < m := Nat.card_pos
  have hpow_center (h : H) (hh : h ∈ Subgroup.center H) : h ^ m = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨h, hh⟩ : Subgroup.center H)))
  have hΓ_fst_center {h : H} {z : Multiplicative Z} (hγ : (h, z) ∈ Γ) :
      h ∈ Subgroup.center H :=
    Subgroup.mem_center_iff.mpr fun g ↦
      congrArg Prod.fst (Subgroup.mem_center_iff.mp (hΓ_cent hγ) (g, 1))
  let W₀ : Submodule ℝ Z := Submodule.span ℝ (Λ₀ : Set Z)
  let ΛW : Submodule ℤ W₀ := ZLattice.comap ℝ Λ₀.toIntSubmodule W₀.subtype
  have : DiscreteTopology ΛW := inferInstance
  have hΛW_span : Submodule.span ℝ (ΛW : Set W₀) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hmap : (Submodule.span ℝ (ΛW : Set W₀)).map W₀.subtype = W₀ := by
      rw [Submodule.map_span]
      have hset : W₀.subtype '' (ΛW : Set W₀) = (Λ₀ : Set Z) := by
        ext z; simp only [Set.mem_image, SetLike.mem_coe]
        exact ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ hu, fun hz ↦ ⟨⟨z, Submodule.subset_span hz⟩, hz, rfl⟩⟩
      rw [hset]
    have hw_mem : (w : Z) ∈ (Submodule.span ℝ (ΛW : Set W₀)).map W₀.subtype := by
      rw [hmap]; exact w.property
    obtain ⟨u, hu, huw⟩ := hw_mem; exact (Subtype.ext huw) ▸ hu
  have hΓW_le : ΓW ≤ ΛW := fun w hw ↦
    (⟨(1, Multiplicative.ofAdd (w : Z)), (hΓW w).mp hw, rfl⟩ : (w : Z) ∈ Λ₀)
  let _ : DiscreteTopology ΓW := (Topology.IsEmbedding.inclusion hΓW_le).discreteTopology
  let ιW : Multiplicative W₀ →* H × Multiplicative Z :=
    { toFun := fun w ↦ (1, Multiplicative.ofAdd ((Multiplicative.toAdd w : W₀) : Z))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [toAdd_mul, ofAdd_add] }
  have hm_smul_mem (w : W₀) (hw : w ∈ ΛW) : (m : ℤ) • w ∈ ΓW := by
    obtain ⟨⟨h, z⟩, hγ, hz⟩ := hw
    have hz' : z = Multiplicative.ofAdd (w : Z) := by
      have h1 : Multiplicative.toAdd z = (w : Z) := hz; rw [← h1, ofAdd_toAdd]
    rw [hz'] at hγ
    have hpow := Γ.pow_mem hγ m
    have h1 : ((h, Multiplicative.ofAdd (w : Z)) ^ m : H × Multiplicative Z) =
        ιW (Multiplicative.ofAdd ((m : ℤ) • w)) := by
      rw [ofAdd_zsmul, map_zpow]
      refine Prod.ext ?_ ?_
      · exact ((MonoidHom.fst H (Multiplicative Z)).map_pow (h, Multiplicative.ofAdd (w : Z))
          m).trans ((hpow_center h (hΓ_fst_center hγ)).trans (one_zpow (m : ℤ)).symm)
      · have hs1 := (MonoidHom.snd H (Multiplicative Z)).map_pow (h, Multiplicative.ofAdd (w : Z)) m
        have hs2 := (MonoidHom.snd H (Multiplicative Z)).map_zpow
          (ιW (Multiplicative.ofAdd w)) (m : ℤ)
        exact hs1.trans ((zpow_natCast (Multiplicative.ofAdd (w : Z)) m).symm.trans hs2.symm)
    rw [h1] at hpow
    exact (hΓW _).mpr hpow
  refine ⟨inferInstance, ⟨eq_top_iff.mpr fun w _ ↦ ?_⟩⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hspan_le : Submodule.span ℝ (ΛW : Set W₀) ≤ Submodule.span ℝ (ΓW : Set W₀) := by
    rw [Submodule.span_le]; intro u hu
    have h2 : ((m : ℤ) • u : W₀) = (m : ℝ) • u := by
      rw [← Int.cast_smul_eq_zsmul ℝ (m : ℤ) u, Int.cast_natCast]
    have hinv := Submodule.smul_mem _ (m : ℝ)⁻¹ (h2 ▸ Submodule.subset_span (hm_smul_mem u hu))
    rwa [smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at hinv
  exact hspan_le (hΛW_span ▸ Submodule.mem_top)

private theorem lattice_descent_quotient_compact
    {H : Type uH} [Group H] [TopologicalSpace H] [CompactSpace H]
    {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Γ : Subgroup (H × Multiplicative Z))
    (W : Submodule ℝ Z) (ΓW : Submodule ℤ W) [DiscreteTopology ΓW] [IsZLattice ℝ ΓW]
    (hΓW_mem : ∀ w : W, w ∈ ΓW ↔ (1, Multiplicative.ofAdd (w : Z)) ∈ Γ)
    (Γ' : Subgroup (H × Multiplicative W))
    (hΓ'_mem : ∀ p : H × Multiplicative W,
      p ∈ Γ' ↔ (p.1, Multiplicative.ofAdd ((Multiplicative.toAdd p.2 : W) : Z)) ∈ Γ) :
    CompactSpace ((H × Multiplicative W) ⧸ Γ') := by
  let qK : H × (W ⧸ ΓW.toAddSubgroup) → (H × Multiplicative W) ⧸ Γ' := fun p ↦
    Quotient.liftOn' p.2 (fun w ↦ QuotientGroup.mk (s := Γ') (p.1, Multiplicative.ofAdd w))
      (fun w₁ w₂ hrel ↦ QuotientGroup.eq.mpr (by
        have hdiff : -w₁ + w₂ ∈ ΓW.toAddSubgroup := by
          simpa only [QuotientAddGroup.leftRel_apply] using hrel
        rw [hΓ'_mem]
        change (p.1⁻¹ * p.1, Multiplicative.ofAdd (((-w₁ + w₂ : W) : Z))) ∈ Γ
        rw [inv_mul_cancel]; exact (hΓW_mem _).mp hdiff))
  have hqK_cont : Continuous qK := by
    have hpi : IsQuotientMap
        (Prod.map (id : H → H) (QuotientAddGroup.mk (s := ΓW.toAddSubgroup))) :=
      (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).isQuotientMap
        (continuous_id.prodMap QuotientAddGroup.continuous_mk)
        (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective)
    rw [hpi.continuous_iff]
    exact QuotientGroup.continuous_mk.comp (continuous_fst.prodMk
      (continuous_ofAdd.comp continuous_snd))
  have hqK_surj : Function.Surjective qK := fun x ↦ by
    obtain ⟨⟨h, w⟩, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨(h, QuotientAddGroup.mk (Multiplicative.toAdd w)), by simp [qK]⟩
  have : CompactSpace (W ⧸ ΓW.toAddSubgroup) := Submodule.instCompactSpaceQuotientToAddSubgroup ΓW
  exact hqK_surj.compactSpace hqK_cont

/-- **Lattice descent for quotients of `H × Multiplicative Z` by discrete central subgroups.**
Let `H` be a compact finite-dimensional smooth real Lie group with finite center, `Z` a
finite-dimensional real normed vector space, and `Γ` a discrete central subgroup of
`H × Multiplicative Z`. Then `(H × Multiplicative Z) ⧸ Γ` is topologically (and hence smoothly)
isomorphic to `K × Multiplicative V` for a compact finite-dimensional smooth real Lie group `K`
and a finite-dimensional real normed vector space `V`. -/
theorem compact_prod_vector_quotient_of_discrete_central
    {EH : Type uEH} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    {HH : Type uHH} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
    {H : Type uH} [TopologicalSpace H] [ChartedSpace HH H] [Group H] [LieGroup IH ∞ H]
    [CompactSpace H] [Finite (Subgroup.center H)]
    {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Γ : Subgroup (H × Multiplicative Z)) [DiscreteTopology Γ]
    (hΓ_cent : Γ ≤ Subgroup.center (H × Multiplicative Z)) :
    let _ : IsTopologicalGroup H := topologicalGroup_of_lieGroup IH ∞
    let _ : Γ.Normal := Subgroup.normal_of_le_center hΓ_cent
    ∃ (K : Type (max uH uZ)) (_ : TopologicalSpace K) (_ : Group K)
      (EK : Type (max uEH uZ)) (_ : NormedAddCommGroup EK) (_ : NormedSpace ℝ EK)
      (_ : FiniteDimensional ℝ EK)
      (HK : Type (max uHH uZ)) (_ : TopologicalSpace HK) (IK : ModelWithCorners ℝ EK HK)
      (_ : ChartedSpace HK K) (_ : LieGroup IK ∞ K) (_ : CompactSpace K)
      (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V),
      Nonempty (((H × Multiplicative Z) ⧸ Γ) ≃ₜ* K × Multiplicative V) := by
  have : T2Space H := IH.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup H := topologicalGroup_of_lieGroup IH ∞
  have : Γ.Normal := Subgroup.normal_of_le_center hΓ_cent
  let Λ : AddSubgroup Z := (Γ.map (MonoidHom.snd H (Multiplicative Z))).toAddSubgroup
  let W : Submodule ℝ Z := Submodule.span ℝ (Λ : Set Z)
  obtain ⟨V₀, hWV⟩ := Submodule.exists_isCompl W
  have hΓ_snd_mem_W {h : H} {z : Multiplicative Z} (hγ : (h, z) ∈ Γ) :
      Multiplicative.toAdd z ∈ W :=
    Submodule.subset_span (⟨(h, z), hγ, rfl⟩ : Multiplicative.toAdd z ∈ Λ)
  let ιW : Multiplicative W →* H × Multiplicative Z :=
    { toFun := fun w ↦ (1, Multiplicative.ofAdd ((Multiplicative.toAdd w : W) : Z))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [toAdd_mul, ofAdd_add] }
  let ΓW : Submodule ℤ W :=
    { carrier := {w : W | ιW (Multiplicative.ofAdd w) ∈ Γ}
      zero_mem' := by change ιW 1 ∈ Γ; rw [map_one]; exact Γ.one_mem
      add_mem' := fun {a b} ha hb ↦ by
        change ιW (Multiplicative.ofAdd (a + b)) ∈ Γ
        rw [ofAdd_add, map_mul]; exact Γ.mul_mem ha hb
      smul_mem' := fun n {a} ha ↦ by
        change ιW (Multiplicative.ofAdd (n • a)) ∈ Γ
        rw [ofAdd_zsmul, map_zpow]; exact Γ.zpow_mem ha n }
  obtain ⟨_, _⟩ := lattice_descent_isZLattice Γ hΓ_cent Λ rfl W rfl ΓW (fun _ ↦ Iff.rfl)
  let eWV : (W × V₀) ≃L[ℝ] Z := (Submodule.prodEquivOfIsCompl W V₀ hWV).toContinuousLinearEquiv
  let eProd : (H × Multiplicative W) × Multiplicative V₀ ≃ₜ* H × Multiplicative Z :=
    { toFun := fun p ↦ (p.1.1, Multiplicative.ofAdd (eWV (Multiplicative.toAdd p.1.2,
        Multiplicative.toAdd p.2)))
      invFun := fun q ↦ ((q.1, Multiplicative.ofAdd (eWV.symm (Multiplicative.toAdd q.2)).1),
        Multiplicative.ofAdd (eWV.symm (Multiplicative.toAdd q.2)).2)
      left_inv := fun ⟨⟨h, w⟩, v⟩ ↦ by simp
      right_inv := fun ⟨h, z⟩ ↦ by simp
      map_mul' := fun ⟨⟨h₁, w₁⟩, v₁⟩ ⟨⟨h₂, w₂⟩, v₂⟩ ↦ by
        simp only [Prod.mk_mul_mk, toAdd_mul, ← Prod.mk_add_mk, map_add, ofAdd_add]
      continuous_toFun := (continuous_fst.comp continuous_fst).prodMk
        (continuous_ofAdd.comp (eWV.continuous.comp
          ((continuous_toAdd.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_toAdd.comp continuous_snd))))
      continuous_invFun := ((continuous_fst.prodMk
        (continuous_ofAdd.comp (continuous_fst.comp (eWV.symm.continuous.comp
          (continuous_toAdd.comp continuous_snd))))).prodMk
        (continuous_ofAdd.comp (continuous_snd.comp (eWV.symm.continuous.comp
          (continuous_toAdd.comp continuous_snd))))) }
  let ιHW : H × Multiplicative W →* H × Multiplicative Z :=
    { toFun := fun p ↦ (p.1, Multiplicative.ofAdd ((Multiplicative.toAdd p.2 : W) : Z))
      map_one' := by simp
      map_mul' := fun p q ↦ by simp [toAdd_mul, ofAdd_add] }
  let Γ' : Subgroup (H × Multiplicative W) := Γ.comap ιHW
  have hΓ'_cent : Γ' ≤ Subgroup.center (H × Multiplicative W) := fun ⟨h, w⟩ hw ↦ by
    rw [Subgroup.mem_center_iff]; intro ⟨g, u⟩
    have hc := Subgroup.mem_center_iff.mp (hΓ_cent hw)
      (g, Multiplicative.ofAdd ((Multiplicative.toAdd u : W) : Z))
    exact Prod.ext (by simpa [ιHW] using congrArg Prod.fst hc) (mul_comm u w)
  have : Γ'.Normal := Subgroup.normal_of_le_center hΓ'_cent
  have : DiscreteTopology Γ' := by
    have hιHW_cont : Continuous ιHW := continuous_fst.prodMk
      (continuous_ofAdd.comp (continuous_subtypeVal.comp (continuous_toAdd.comp continuous_snd)))
    have hιHW_inj : Function.Injective ιHW := fun ⟨h₁, w₁⟩ ⟨h₂, w₂⟩ hEq ↦ by
      have h1 : h₁ = h₂ := by simpa [ιHW] using congrArg Prod.fst hEq
      have h2 : ((Multiplicative.toAdd w₁ : W) : Z) = (Multiplicative.toAdd w₂ : W) := by
        simpa [ιHW] using congrArg (fun p : H × Multiplicative Z ↦ Multiplicative.toAdd p.2) hEq
      exact Prod.ext h1 (Multiplicative.toAdd.injective (Subtype.ext h2))
    exact DiscreteTopology.of_continuous_injective
      (f := fun x : Γ' ↦ (⟨ιHW x.val, x.property⟩ : Γ))
      ((hιHW_cont.comp continuous_subtypeVal).subtype_mk _)
      (fun _ _ hxy ↦ Subtype.ext (hιHW_inj (congrArg Subtype.val hxy)))
  let K := (H × Multiplicative W) ⧸ Γ'
  have : CompactSpace K :=
    lattice_descent_quotient_compact Γ W ΓW (fun _ ↦ Iff.rfl) Γ' (fun _ ↦ Iff.rfl)
  let Ψ : (H × Multiplicative Z) →* K × Multiplicative V₀ :=
    { toFun := fun q ↦ (QuotientGroup.mk (s := Γ') (eProd.symm q).1, (eProd.symm q).2)
      map_one' := by simp
      map_mul' := fun q₁ q₂ ↦ by
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul, QuotientGroup.mk_mul, Prod.mk_mul_mk] }
  have hΨ_cont : Continuous Ψ :=
    (QuotientGroup.continuous_mk.comp (continuous_fst.comp eProd.symm.continuous)).prodMk
      (continuous_snd.comp eProd.symm.continuous)
  have hΨ_open : IsOpenMap Ψ :=
    (QuotientGroup.isOpenMap_coe.prodMap IsOpenMap.id).comp eProd.symm.toHomeomorph.isOpenMap
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨k, v⟩; obtain ⟨hw, rfl⟩ := QuotientGroup.mk_surjective k
    exact ⟨eProd (hw, v), by simp [Ψ]⟩
  have hΨ_ker : Ψ.ker = Γ := by
    ext ⟨h, z⟩
    simp only [MonoidHom.mem_ker, Ψ, MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk_eq_one]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hγ ↦ ?_⟩
    · rw [QuotientGroup.eq_one_iff] at h1
      have h2' : Multiplicative.ofAdd (eWV.symm (Multiplicative.toAdd z)).2 = 1 := h2
      have hv0 : (eWV.symm (Multiplicative.toAdd z)).2 = 0 := congrArg Multiplicative.toAdd h2'
      have hzeq : Multiplicative.toAdd z = ((eWV.symm (Multiplicative.toAdd z)).1 : Z) := by
        have h := eWV.apply_symm_apply (Multiplicative.toAdd z)
        have hpair : eWV.symm (Multiplicative.toAdd z) =
            ((eWV.symm (Multiplicative.toAdd z)).1, 0) := Prod.ext rfl hv0
        rw [hpair] at h
        have h' : ((eWV.symm (Multiplicative.toAdd z)).1 : Z) + (0 : Z) = Multiplicative.toAdd z :=
          h
        simpa using h'.symm
      have h1' : (h, Multiplicative.ofAdd ((eWV.symm (Multiplicative.toAdd z)).1 : Z)) ∈ Γ := h1
      rwa [← hzeq, ofAdd_toAdd] at h1'
    · have hsymm : eWV.symm (Multiplicative.toAdd z) =
          (⟨Multiplicative.toAdd z, hΓ_snd_mem_W hγ⟩, 0) := by
        apply eWV.injective; rw [eWV.apply_symm_apply]
        have happ : eWV (⟨Multiplicative.toAdd z, hΓ_snd_mem_W hγ⟩, 0) =
            ((⟨Multiplicative.toAdd z, hΓ_snd_mem_W hγ⟩ : W) : Z) + ((0 : V₀) : Z) := rfl
        rw [happ, ZeroMemClass.coe_zero, add_zero]
      exact ⟨by rw [QuotientGroup.eq_one_iff]
                change (h, Multiplicative.ofAdd ((eWV.symm (Multiplicative.toAdd z)).1 : Z)) ∈ Γ
                rw [hsymm]; simpa using hγ,
             by change Multiplicative.ofAdd (eWV.symm (Multiplicative.toAdd z)).2 = 1
                rw [hsymm]; rfl⟩
  let equivCongr : ((H × Multiplicative Z) ⧸ Γ) ≃ₜ* ((H × Multiplicative Z) ⧸ Ψ.ker) :=
    (ContinuousMulEquiv.refl _).quotientCongr Γ Ψ.ker (by rw [hΨ_ker]; exact Subgroup.map_id _)
  let equivQuot : ((H × Multiplicative Z) ⧸ Ψ.ker) ≃ₜ* K × Multiplicative V₀ :=
    ContinuousMulEquiv.quotientKerEquivOfSurjective Ψ (hΨ_open.isStrictMap hΨ_cont) hΨ_surj
  let V : Type := Fin (Module.finrank ℝ V₀) → ℝ
  let eV : V₀ ≃L[ℝ] V := (Module.finBasis ℝ V₀).equivFun.toContinuousLinearEquiv
  let eMultV : K × Multiplicative V₀ ≃ₜ* K × Multiplicative V :=
    { toFun := fun p ↦ (p.1, Multiplicative.ofAdd (eV (Multiplicative.toAdd p.2)))
      invFun := fun p ↦ (p.1, Multiplicative.ofAdd (eV.symm (Multiplicative.toAdd p.2)))
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      map_mul' := fun p q ↦ by simp [toAdd_mul, ofAdd_add]
      continuous_toFun := continuous_fst.prodMk
        (continuous_ofAdd.comp (eV.continuous.comp (continuous_toAdd.comp continuous_snd)))
      continuous_invFun := continuous_fst.prodMk
        (continuous_ofAdd.comp (eV.symm.continuous.comp (continuous_toAdd.comp continuous_snd))) }
  exact ⟨K, inferInstance, inferInstance, EH × W, inferInstance, inferInstance, inferInstance,
    ModelProd HH W, inferInstance, IH.prod 𝓘(ℝ, W), inferInstance, inferInstance, inferInstance,
    V, inferInstance, inferInstance, inferInstance,
    ⟨(equivCongr.trans equivQuot).trans eMultV⟩⟩

end LatticeDescent

end TauCeti.Lie
