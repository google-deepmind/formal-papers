module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.MeasureTheory.Measure.Lebesgue.CubeSlice
import TauCeti.NumberTheory.GeometryOfNumbers.CubeSlice
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Pseudocompound Parallelepipeds and the German–Evdokimov Transference Theorem

This module develops coordinate parallelepipeds, pseudocompound weights and parallelepipeds in
Euclidean space, an exact hyperplane lattice covolume identity and upper bound, and the
German–Evdokimov transference theorem relating dual vectors in pseudocompound boxes to short
nonzero primal lattice points in the original coordinate box:

- **Coordinate boxes and pseudocompounds (`EuclideanSpace.coordBox`,
  `EuclideanSpace.pseudocompoundWeights`, `EuclideanSpace.pseudocompound`)**: symmetric coordinate
  parallelepipeds $\{z \in \mathbb{R}^\iota \mid \forall i,\, |z_i| \le \eta_i\}$, pseudocompound
  weights $w_i(\eta) = \eta_i^{-1} \prod_j \eta_j$, and the associated pseudocompound box
  $\Pi(\eta) = \{y \in \mathbb{R}^\iota \mid \forall i,\, |y_i| \le w_i(\eta)\}$.
- **Hyperplane lattice covolume bound
  (`ZLattice.exists_covolume_comap_orthogonal_span_singleton_mul_eq`,
  `ZLattice.covolume_comap_orthogonal_span_singleton_le`)**: for any full discrete lattice
  $L \subseteq E$ and nonzero dual vector $v \in L^\vee \setminus \{0\}$, the hyperplane sublattice
  $L_W = L \cap (\mathbb{R} v)^\perp$ is a discrete full lattice in $W = (\mathbb{R} v)^\perp$
  satisfying $\mathrm{covol}(L_W) \cdot (k / \|v\|) = \mathrm{covol}(L)$ for some positive
  integer $k \ge 1$, hence $\mathrm{covol}(L_W) \le \|v\| \, \mathrm{covol}(L)$.
- **German–Evdokimov pseudocompound transference
  (`ZLattice.exists_ne_zero_mem_smul_coordBox_of_dual_mem_pseudocompound`,
  `ZLattice.mahler_pseudocompound_transference`)**: in dimension $d = |\iota| \ge 2$, if
  $L^\vee \setminus \{0\}$ meets $\Pi(\eta)$ for $\eta_i > 0$, then $L \setminus \{0\}$ meets
  $(\sqrt{d}\, \mathrm{covol}(L))^{1/(d-1)} B(\eta)$, specializing to
  $(\sqrt{d})^{1/(d-1)} B(\eta)$ when $\mathrm{covol}(L) = 1$.
- **Concrete witnesses**: hyperplane covolume equality ($v = (1, 0)$) and strict inequality
  ($v = (2, 0)$) on $\mathbb{Z}^2 \subseteq \mathbb{R}^2$, and the standard-lattice unit-cube
  witness for `ZLattice.mahler_pseudocompound_transference` in every dimension $d \ge 2$.

## Main declarations

- `EuclideanSpace.coordBox`, `EuclideanSpace.coordBox_def`, `EuclideanSpace.mem_coordBox`,
  `EuclideanSpace.zero_mem_coordBox`, `EuclideanSpace.neg_mem_coordBox`,
  `EuclideanSpace.convex_coordBox`, `EuclideanSpace.isCompact_coordBox`,
  `EuclideanSpace.smul_coordBox`.
- `EuclideanSpace.pseudocompoundWeights`, `EuclideanSpace.pseudocompoundWeights_def`,
  `EuclideanSpace.pseudocompoundWeights_apply`,
  `EuclideanSpace.pseudocompoundWeights_eq_prod_erase`,
  `EuclideanSpace.pseudocompoundWeights_pos`, `EuclideanSpace.pseudocompound`,
  `EuclideanSpace.pseudocompound_def`, `EuclideanSpace.mem_pseudocompound`,
  `EuclideanSpace.zero_mem_pseudocompound`, `EuclideanSpace.neg_mem_pseudocompound`,
  `EuclideanSpace.convex_pseudocompound`, `EuclideanSpace.isCompact_pseudocompound`.
- `ZLattice.isZLattice_comap_orthogonal_span_singleton`,
  `ZLattice.exists_covolume_comap_orthogonal_span_singleton_mul_eq`,
  `ZLattice.covolume_comap_orthogonal_span_singleton_le`.
- `ZLattice.exists_ne_zero_mem_smul_coordBox_of_dual_mem_pseudocompound`,
  `ZLattice.mahler_pseudocompound_transference`.
- `ZLattice.covolume_span_orthonormalBasis_eq_one`,
  `ZLattice.covolume_comap_stdPlanar_unitBasis_eq`,
  `ZLattice.covolume_comap_stdPlanar_twoBasis_lt`,
  `ZLattice.mahler_pseudocompound_transference_stdLattice_witness`.

## References

* Oleg N. German, *An analogue of Mahler's transference theorem for multiplicative Diophantine
  approximation*, arXiv:2301.01646 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Module Set Submodule
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Coordinate Parallelepipeds and Pseudocompounds -/

namespace EuclideanSpace

/-- The coordinate parallelepiped $\{z \in \mathbb{R}^\iota \mid \forall i,\, |z_i| \le \eta_i\}$
in `EuclideanSpace ℝ ι` determined by coordinate half-lengths $\eta : \iota \to \mathbb{R}$. -/
def coordBox {ι : Type*} (η : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | ∀ i, |z i| ≤ η i}

/-- Definitional unfolding of `EuclideanSpace.coordBox`. -/
theorem coordBox_def {ι : Type*} (η : ι → ℝ) :
    coordBox η = {z : EuclideanSpace ℝ ι | ∀ i, |z i| ≤ η i} := by
  rfl

/-- Membership in `EuclideanSpace.coordBox η`: a vector belongs to the coordinate box if and only
if every coordinate satisfies $|z_i| \le \eta_i$. -/
@[simp, grind =]
theorem mem_coordBox {ι : Type*} {η : ι → ℝ} {z : EuclideanSpace ℝ ι} :
    z ∈ coordBox η ↔ ∀ i, |z i| ≤ η i := by
  rfl

/-- The origin lies in `EuclideanSpace.coordBox η` whenever all weights $\eta_i$ are
nonnegative. -/
theorem zero_mem_coordBox {ι : Type*} {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i) :
    (0 : EuclideanSpace ℝ ι) ∈ coordBox η := by
  intro i
  simpa using hη i

/-- The coordinate box `EuclideanSpace.coordBox η` is symmetric about the origin. -/
theorem neg_mem_coordBox {ι : Type*} {η : ι → ℝ} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordBox η) : -z ∈ coordBox η := by
  intro i
  simpa using hz i

/-- The coordinate box `EuclideanSpace.coordBox η` is convex over `ℝ`. -/
theorem convex_coordBox {ι : Type*} (η : ι → ℝ) : Convex ℝ (coordBox η) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i|
      ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * η i + b * η i := by
        gcongr
        · exact hx i
        · exact hy i
    _ = η i := by rw [← add_mul, hab, one_mul]

/-- The coordinate box `EuclideanSpace.coordBox η` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_coordBox {ι : Type*} (η : ι → ℝ) : IsCompact (coordBox η) := by
  have heq : coordBox η =
      (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)) ⁻¹' Set.univ.pi fun i ↦ Set.Icc (-η i) (η i) := by
    ext z
    simp only [mem_coordBox, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const, abs_le]
    rfl
  rw [heq]
  exact (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun i ↦ isCompact_Icc)

/-- Positive scalar dilation of a coordinate box scales its half-lengths: for $c > 0$,
$c \cdot B(\eta) = B(c \eta)$. -/
theorem smul_coordBox {ι : Type*} (η : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    c • coordBox η = coordBox (fun i ↦ c * η i) := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [mem_coordBox, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc]
  refine forall_congr' fun i ↦ ?_
  rw [inv_mul_le_iff₀ hc]

/-- The pseudocompound coordinate weights $w_i(\eta) = \eta_i^{-1} \prod_j \eta_j$ associated to
$\eta : \iota \to \mathbb{R}$ on a finite index type $\iota$. -/
def pseudocompoundWeights {ι : Type*} [Fintype ι] (η : ι → ℝ) : ι → ℝ :=
  fun i ↦ (η i)⁻¹ * ∏ j, η j

/-- Definitional unfolding of `EuclideanSpace.pseudocompoundWeights`. -/
theorem pseudocompoundWeights_def {ι : Type*} [Fintype ι] (η : ι → ℝ) :
    pseudocompoundWeights η = fun i ↦ (η i)⁻¹ * ∏ j, η j := by
  rfl

/-- Evaluation of `EuclideanSpace.pseudocompoundWeights` at coordinate `i`. -/
@[simp, grind =]
theorem pseudocompoundWeights_apply {ι : Type*} [Fintype ι] (η : ι → ℝ) (i : ι) :
    pseudocompoundWeights η i = (η i)⁻¹ * ∏ j, η j := by
  rfl

/-- When all weights $\eta_i$ are nonzero, the $i$-th pseudocompound weight equals the product
$\prod_{j \neq i} \eta_j$ over the complementary coordinates. -/
theorem pseudocompoundWeights_eq_prod_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : ι → ℝ} (hη : ∀ i, η i ≠ 0) (i : ι) :
    pseudocompoundWeights η i = ∏ j ∈ Finset.univ.erase i, η j := by
  rw [pseudocompoundWeights_apply, ← Finset.mul_prod_erase Finset.univ η (Finset.mem_univ i),
    inv_mul_cancel_left₀ (hη i)]

/-- Positivity of `EuclideanSpace.pseudocompoundWeights` when all weights $\eta_i$ are strictly
positive. -/
theorem pseudocompoundWeights_pos {ι : Type*} [Fintype ι] {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (i : ι) : 0 < pseudocompoundWeights η i := by
  rw [pseudocompoundWeights_apply]
  exact mul_pos (inv_pos.mpr (hη i)) (Finset.prod_pos fun j _ ↦ hη j)

/-- The pseudocompound parallelepiped $\Pi(\eta) = B(w(\eta))$ in `EuclideanSpace ℝ ι`, whose
$i$-th coordinate half-length is $w_i(\eta) = \eta_i^{-1} \prod_j \eta_j$. -/
def pseudocompound {ι : Type*} [Fintype ι] (η : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  coordBox (pseudocompoundWeights η)

/-- Definitional unfolding of `EuclideanSpace.pseudocompound`. -/
theorem pseudocompound_def {ι : Type*} [Fintype ι] (η : ι → ℝ) :
    pseudocompound η = coordBox (pseudocompoundWeights η) := by
  rfl

/-- Membership in `EuclideanSpace.pseudocompound η`: $y \in \Pi(\eta)$ if and only if
$|y_i| \le w_i(\eta)$ for every coordinate `i`. -/
@[simp, grind =]
theorem mem_pseudocompound {ι : Type*} [Fintype ι] {η : ι → ℝ} {y : EuclideanSpace ℝ ι} :
    y ∈ pseudocompound η ↔ ∀ i, |y i| ≤ pseudocompoundWeights η i := by
  rfl

/-- The origin lies in `EuclideanSpace.pseudocompound η` whenever all weights $\eta_i$ are
nonnegative. -/
theorem zero_mem_pseudocompound {ι : Type*} [Fintype ι] {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i) :
    (0 : EuclideanSpace ℝ ι) ∈ pseudocompound η :=
  zero_mem_coordBox fun i ↦
    mul_nonneg (inv_nonneg.mpr (hη i)) (Finset.prod_nonneg fun j _ ↦ hη j)

/-- The pseudocompound parallelepiped `EuclideanSpace.pseudocompound η` is symmetric about `0`. -/
theorem neg_mem_pseudocompound {ι : Type*} [Fintype ι] {η : ι → ℝ}
    {y : EuclideanSpace ℝ ι} (hy : y ∈ pseudocompound η) : -y ∈ pseudocompound η :=
  neg_mem_coordBox hy

/-- The pseudocompound parallelepiped `EuclideanSpace.pseudocompound η` is convex over `ℝ`. -/
theorem convex_pseudocompound {ι : Type*} [Fintype ι] (η : ι → ℝ) :
    Convex ℝ (pseudocompound η) :=
  convex_coordBox (pseudocompoundWeights η)

/-- The pseudocompound parallelepiped `EuclideanSpace.pseudocompound η` is compact. -/
theorem isCompact_pseudocompound {ι : Type*} [Fintype ι] (η : ι → ℝ) :
    IsCompact (pseudocompound η) :=
  isCompact_coordBox (pseudocompoundWeights η)

end EuclideanSpace

/-! ### 2. Hyperplane Lattice Splitting and Covolume Bound -/

namespace ZLattice

section HyperplaneAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integer inner-product pairing `x ↦ ⟪v, x⟫` on `L` for `v ∈ ZLattice.dual L`. -/
private def dualPairingHom (L : Submodule ℤ E) {v : E} (hv : v ∈ dual L) : L →ₗ[ℤ] ℤ where
  toFun x := (mem_dual.mp hv (x : E) x.property).choose
  map_add' x y := by
    apply Int.cast_injective (α := ℝ)
    calc (((mem_dual.mp hv ((x + y : L) : E) (x + y).property).choose : ℤ) : ℝ)
        = ⟪v, ((x + y : L) : E)⟫ :=
          (mem_dual.mp hv ((x + y : L) : E) (x + y).property).choose_spec.symm
      _ = ⟪v, (x : E)⟫ + ⟪v, (y : E)⟫ := by rw [Submodule.coe_add, inner_add_right]
      _ = ((mem_dual.mp hv (x : E) x.property).choose : ℝ) +
            ((mem_dual.mp hv (y : E) y.property).choose : ℝ) :=
          congrArg₂ (· + ·) (mem_dual.mp hv (x : E) x.property).choose_spec
            (mem_dual.mp hv (y : E) y.property).choose_spec
      _ = (((mem_dual.mp hv (x : E) x.property).choose +
            (mem_dual.mp hv (y : E) y.property).choose : ℤ) : ℝ) := by
          push_cast; rfl
  map_smul' c x := by
    apply Int.cast_injective (α := ℝ)
    calc (((mem_dual.mp hv ((c • x : L) : E) (c • x).property).choose : ℤ) : ℝ)
        = ⟪v, ((c • x : L) : E)⟫ :=
          (mem_dual.mp hv ((c • x : L) : E) (c • x).property).choose_spec.symm
      _ = (c : ℝ) * ⟪v, (x : E)⟫ := by
          rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
      _ = (c : ℝ) * ((mem_dual.mp hv (x : E) x.property).choose : ℝ) :=
          congrArg ((c : ℝ) * ·) (mem_dual.mp hv (x : E) x.property).choose_spec
      _ = (((RingHom.id ℤ c • (mem_dual.mp hv (x : E) x.property).choose) : ℤ) : ℝ) := by
          simp

private lemma coe_dualPairingHom_apply (L : Submodule ℤ E) {v : E} (hv : v ∈ dual L) (x : L) :
    (dualPairingHom L hv x : ℝ) = ⟪v, (x : E)⟫ :=
  (mem_dual.mp hv (x : E) x.property).choose_spec.symm

private lemma mem_orthogonal_span_singleton_iff {v x : E} :
    x ∈ (Submodule.span ℝ {v})ᗮ ↔ ⟪v, x⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ h v (Submodule.mem_span_singleton_self v), fun h u hu ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
  rw [real_inner_smul_left, h, mul_zero]

private lemma exists_dualPairingHom_pos (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {v : E} (hv : v ∈ dual L) (hv0 : v ≠ 0) :
    ∃ x : L, 0 < dualPairingHom L hv x := by
  have hne : ∃ x : L, dualPairingHom L hv x ≠ 0 := by
    by_contra! hzero
    have hle : Submodule.span ℝ (L : Set E) ≤ LinearMap.ker (innerₛₗ ℝ v) := by
      refine Submodule.span_le.2 fun y hy ↦ ?_
      rw [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
      have h0 := hzero ⟨y, hy⟩
      have hc := coe_dualPairingHom_apply L hv ⟨y, hy⟩
      rw [h0, Int.cast_zero] at hc
      exact hc.symm
    rw [IsZLattice.span_top] at hle
    have hvker : v ∈ LinearMap.ker (innerₛₗ ℝ v) := hle Submodule.mem_top
    rw [LinearMap.mem_ker, innerₛₗ_apply_apply] at hvker
    exact inner_self_ne_zero.2 hv0 hvker
  obtain ⟨x, hx⟩ := hne
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · exact ⟨-x, by simp [map_neg, hneg]⟩
  · exact ⟨x, hpos⟩

private lemma exists_min_pos_dualPairingHom (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {v : E} (hv : v ∈ dual L) (hv0 : v ≠ 0) :
    ∃ (k : ℕ) (x₀ : L), 0 < k ∧ dualPairingHom L hv x₀ = k ∧
      ∀ x : L, (k : ℤ) ∣ dualPairingHom L hv x := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x : L, dualPairingHom L hv x = n := by
    obtain ⟨x, hx⟩ := exists_dualPairingHom_pos L hv hv0
    refine ⟨(dualPairingHom L hv x).toNat, ?_, x, ?_⟩
    · exact Int.pos_iff_toNat_pos.mp hx
    · exact (Int.toNat_of_nonneg hx.le).symm
  let k := Nat.find hex
  obtain ⟨hk0, x₀, hx₀⟩ := Nat.find_spec hex
  refine ⟨k, x₀, hk0, hx₀, fun x ↦ ?_⟩
  have hk_pos : (0 : ℤ) < k := Int.natCast_pos.mpr hk0
  set q := dualPairingHom L hv x / (k : ℤ)
  set r := dualPairingHom L hv x % (k : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hk_pos.ne'
  have hr_lt : r < k := Int.emod_lt_of_pos _ hk_pos
  have hrem : dualPairingHom L hv (x - q • x₀) = r := by
    rw [map_sub, map_smul, smul_eq_mul, hx₀]
    have hdiv := Int.ediv_mul_add_emod (dualPairingHom L hv x) (k : ℤ)
    linarith
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
    have hmem : 0 < r.toNat ∧ ∃ y : L, dualPairingHom L hv y = r.toNat :=
      ⟨Int.pos_iff_toNat_pos.mp hr_pos, x - q • x₀, by rw [hrem, Int.toNat_of_nonneg hr_nonneg]⟩
    have hlt : r.toNat < k := by exact_mod_cast (Int.toNat_of_nonneg hr_nonneg).symm ▸ hr_lt
    exact (Nat.find_min hex hlt) hmem
  exact Int.dvd_of_emod_eq_zero hr_zero

private noncomputable def splitQuotHom (L : Submodule ℤ E) {v : E} (hv : v ∈ dual L)
    (k : ℕ) (hk0 : 0 < k) (hdvd : ∀ x : L, (k : ℤ) ∣ dualPairingHom L hv x) :
    L →ₗ[ℤ] ℤ where
  toFun x := dualPairingHom L hv x / (k : ℤ)
  map_add' x y := by
    have hk_ne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk0.ne'
    apply mul_right_cancel₀ hk_ne
    rw [Int.ediv_mul_cancel (hdvd (x + y)), add_mul, Int.ediv_mul_cancel (hdvd x),
      Int.ediv_mul_cancel (hdvd y), map_add]
  map_smul' c x := by
    have hk_ne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk0.ne'
    apply mul_right_cancel₀ hk_ne
    rw [RingHom.id_apply, smul_eq_mul, Int.ediv_mul_cancel (hdvd (c • x)), mul_assoc,
      Int.ediv_mul_cancel (hdvd x), map_smul, smul_eq_mul]

private lemma splitQuotHom_mul (L : Submodule ℤ E) {v : E} (hv : v ∈ dual L)
    (k : ℕ) (hk0 : 0 < k) (hdvd : ∀ x : L, (k : ℤ) ∣ dualPairingHom L hv x) (x : L) :
    splitQuotHom L hv k hk0 hdvd x * (k : ℤ) = dualPairingHom L hv x :=
  Int.ediv_mul_cancel (hdvd x)

private lemma splitQuotHom_eq_one (L : Submodule ℤ E) {v : E} (hv : v ∈ dual L)
    (k : ℕ) (hk0 : 0 < k) (hdvd : ∀ x : L, (k : ℤ) ∣ dualPairingHom L hv x)
    {x₀ : L} (hx₀ : dualPairingHom L hv x₀ = k) :
    splitQuotHom L hv k hk0 hdvd x₀ = 1 := by
  have hk_ne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk0.ne'
  apply mul_right_cancel₀ hk_ne
  rw [splitQuotHom_mul, hx₀, one_mul]

private lemma sub_splitQuotHom_smul_mem_orthogonal (L : Submodule ℤ E) {v : E} (hv : v ∈ dual L)
    (k : ℕ) (hk0 : 0 < k) (hdvd : ∀ x : L, (k : ℤ) ∣ dualPairingHom L hv x)
    {x₀ : L} (hx₀ : dualPairingHom L hv x₀ = k) (x : L) :
    ((x - splitQuotHom L hv k hk0 hdvd x • x₀ : L) : E) ∈ (Submodule.span ℝ {v})ᗮ := by
  rw [mem_orthogonal_span_singleton_iff, ← coe_dualPairingHom_apply L hv, map_sub, map_smul,
    smul_eq_mul, hx₀, splitQuotHom_mul, sub_self, Int.cast_zero]

private noncomputable def latticeHyperplaneEquiv (L : Submodule ℤ E) {v : E} (hv : v ∈ dual L)
    (k : ℕ) (hk0 : 0 < k) (hdvd : ∀ x : L, (k : ℤ) ∣ dualPairingHom L hv x)
    {x₀ : L} (hx₀ : dualPairingHom L hv x₀ = k) :
    L ≃ₗ[ℤ] ZLattice.comap ℝ L (Submodule.span ℝ {v})ᗮ.subtype × ℤ :=
  let W := (Submodule.span ℝ {v})ᗮ
  let ψ := splitQuotHom L hv k hk0 hdvd
  let proj : L →ₗ[ℤ] ZLattice.comap ℝ L W.subtype :=
    { toFun := fun x ↦
        ⟨⟨(x - ψ x • x₀ : L), sub_splitQuotHom_smul_mem_orthogonal L hv k hk0 hdvd hx₀ x⟩,
          (x - ψ x • x₀ : L).property⟩
      map_add' := fun x y ↦ by
        ext : 2
        simp [map_add, add_smul]
        abel
      map_smul' := fun c x ↦ by
        ext : 2
        simp [map_smul, mul_smul, smul_sub] }
  { toFun := fun x ↦ (proj x, ψ x)
    invFun := fun wm ↦ ⟨(wm.1 : W), wm.1.property⟩ + wm.2 • x₀
    map_add' := fun x y ↦ Prod.ext (proj.map_add x y) (ψ.map_add x y)
    map_smul' := fun c x ↦ Prod.ext (proj.map_smul c x) (ψ.map_smul c x)
    left_inv := fun x ↦ by
      apply Subtype.ext
      change ((x - ψ x • x₀ : L) : E) + ((ψ x • x₀ : L) : E) = (x : E)
      simp
    right_inv := fun ⟨w, m⟩ ↦ by
      have hw0 : dualPairingHom L hv ⟨(w : W), w.property⟩ = 0 := by
        apply Int.cast_injective (α := ℝ)
        rw [coe_dualPairingHom_apply, Int.cast_zero]
        exact mem_orthogonal_span_singleton_iff.mp (w : W).property
      have hψwm : ψ (⟨(w : W), w.property⟩ + m • x₀) = m := by
        rw [map_add, map_smul, smul_eq_mul]
        have hψw : ψ ⟨(w : W), w.property⟩ = 0 := by
          apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hk0.ne')
          rw [splitQuotHom_mul, hw0, zero_mul]
        rw [hψw, splitQuotHom_eq_one L hv k hk0 hdvd hx₀, zero_add, mul_one]
      refine Prod.ext ?_ hψwm
      ext : 2
      change ((⟨(w : W), w.property⟩ + m • x₀ -
        ψ (⟨(w : W), w.property⟩ + m • x₀) • x₀ : L) : E) = ((w : W) : E)
      rw [hψwm]
      simp }

/-- For a full discrete lattice `L` in `E` and any nonzero dual vector `v ∈ ZLattice.dual L`, the
hyperplane sublattice `L ∩ (span ℝ {v})ᗮ` is a full `ℤ`-lattice in `(span ℝ {v})ᗮ`. -/
theorem isZLattice_comap_orthogonal_span_singleton (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {v : E} (hv : v ∈ dual L) (hv0 : v ≠ 0) :
    IsZLattice ℝ (ZLattice.comap ℝ L (Submodule.span ℝ {v})ᗮ.subtype) := by
  let W := (Submodule.span ℝ {v})ᗮ
  let L_W := ZLattice.comap ℝ L W.subtype
  obtain ⟨k, x₀, hk0, hx₀, hdvd⟩ := exists_min_pos_dualPairingHom L hv hv0
  let ψ := splitQuotHom L hv k hk0 hdvd
  refine ⟨eq_top_iff.2 fun w _ ↦ ?_⟩
  let S : Submodule ℝ E :=
    (Submodule.span ℝ (L_W : Set W)).map W.subtype ⊔ Submodule.span ℝ {(x₀ : E)}
  have hL_le : (L : Set E) ⊆ S := by
    intro y hy
    let yL : L := ⟨y, hy⟩
    let wL : L_W :=
      ⟨⟨(yL - ψ yL • x₀ : L), sub_splitQuotHom_smul_mem_orthogonal L hv k hk0 hdvd hx₀ yL⟩,
        (yL - ψ yL • x₀ : L).property⟩
    have hy_eq : y = ((wL : W) : E) + (ψ yL : ℝ) • (x₀ : E) := by
      change y = (y - (ψ yL • (x₀ : E))) + (ψ yL : ℝ) • (x₀ : E)
      rw [← Int.cast_smul_eq_zsmul ℝ, sub_add_cancel]
    rw [hy_eq]
    refine Submodule.add_mem S (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact Submodule.mem_map.2 ⟨(wL : W), Submodule.subset_span wL.property, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hwS : (w : E) ∈ S := by
    have htop : (⊤ : Submodule ℝ E) ≤ S := by
      rw [← IsZLattice.span_top (K := ℝ) (L := L)]
      exact Submodule.span_le.2 hL_le
    exact htop Submodule.mem_top
  obtain ⟨u, hu, z, hz, hwuz⟩ := Submodule.mem_sup.1 hwS
  obtain ⟨uW, huW, rfl⟩ := Submodule.mem_map.1 hu
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz
  change (uW : E) + s • (x₀ : E) = (w : E) at hwuz
  have hinner : ⟪v, (w : E)⟫ = ⟪v, (uW : E)⟫ + s * ⟪v, (x₀ : E)⟫ := by
    rw [← hwuz, inner_add_right, real_inner_smul_right]
  have hvw : ⟪v, (w : E)⟫ = 0 := mem_orthogonal_span_singleton_iff.mp w.property
  have hvu : ⟪v, (uW : E)⟫ = 0 := mem_orthogonal_span_singleton_iff.mp uW.property
  have hvx₀ : ⟪v, (x₀ : E)⟫ = (k : ℝ) := by
    rw [← coe_dualPairingHom_apply L hv x₀, hx₀, Int.cast_natCast]
  have hs0 : s = 0 := by
    have hmul : s * (k : ℝ) = 0 := by
      rw [hvw, hvu, hvx₀, zero_add] at hinner
      exact hinner.symm
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
    exact (mul_eq_zero.mp hmul).resolve_right hk_ne
  have hweq : w = uW := Subtype.ext (by rw [← hwuz, hs0, zero_smul, add_zero])
  exact hweq ▸ huW

end HyperplaneAlgebra

section HyperplaneMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact hyperplane lattice covolume identity**: for a full discrete lattice `L ⊆ E` and a
nonzero dual vector `v ∈ ZLattice.dual L`, the hyperplane sublattice
`L_W = ZLattice.comap ℝ L W.subtype` in `W = (Submodule.span ℝ {v})ᗮ` satisfies
`ZLattice.covolume L_W * (k / ‖v‖) = ZLattice.covolume L` for some positive integer `k : ℕ`,
where `k` is the positive generator of `⟪v, L⟫ ⊆ ℤ`. -/
theorem exists_covolume_comap_orthogonal_span_singleton_mul_eq
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : E} (hv : v ∈ dual L) (hv0 : v ≠ 0) :
    ∃ k : ℕ, 0 < k ∧
      covolume (ZLattice.comap ℝ L (Submodule.span ℝ {v})ᗮ.subtype) *
        ((k : ℝ) / ‖v‖) = covolume L := by
  classical
  let W := (Submodule.span ℝ {v})ᗮ
  let L_W := ZLattice.comap ℝ L W.subtype
  have hLW_lat : IsZLattice ℝ L_W := isZLattice_comap_orthogonal_span_singleton L hv hv0
  obtain ⟨k, x₀, hk0, hx₀, hdvd⟩ := exists_min_pos_dualPairingHom L hv hv0
  let e := latticeHyperplaneEquiv L hv k hk0 hdvd hx₀
  let n := finrank ℝ W
  have hspan_v : finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
  have hdim_E : n + 1 = finrank ℝ E := by
    dsimp [n, W]
    omega
  have : Module.Finite ℤ L_W := ZLattice.module_finite ℝ L_W
  have : Module.Free ℤ L_W := ZLattice.module_free ℝ L_W
  have hcard_LW : Fintype.card (Free.ChooseBasisIndex ℤ L_W) = n := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L_W]
  let bW : Basis (Fin n) ℤ L_W :=
    (Free.chooseBasis ℤ L_W).reindex (Fintype.equivFinOfCardEq hcard_LW)
  let bL : Basis (Fin n ⊕ Unit) ℤ L :=
    (bW.prod (Basis.singleton Unit ℤ)).map e.symm
  let oW : OrthonormalBasis (Fin n) ℝ W := stdOrthonormalBasis ℝ W
  let o₀ : Fin n ⊕ Unit → E := Sum.elim (fun i ↦ (oW i : E)) (fun _ ↦ ‖v‖⁻¹ • v)
  have ho_orth : Orthonormal ℝ o₀ := by
    rw [orthonormal_iff_ite]
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · simpa [o₀] using oW.inner_eq_ite i j
    · simp only [o₀, Sum.elim_inl, Sum.elim_inr, real_inner_smul_right, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm, mem_orthogonal_span_singleton_iff.mp (oW i).property, mul_zero]
    · simp only [o₀, Sum.elim_inr, Sum.elim_inl, real_inner_smul_left, reduceCtorEq, ↓reduceIte]
      rw [mem_orthogonal_span_singleton_iff.mp (oW j).property, mul_zero]
    · simp only [o₀, Sum.elim_inr, ↓reduceIte]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hv0]
  have ho_card : Fintype.card (Fin n ⊕ Unit) = finrank ℝ E := by
    simpa [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique] using hdim_E
  have ho_span : ⊤ ≤ Submodule.span ℝ (Set.range o₀) := by
    simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using
      (basisOfLinearIndependentOfCardEqFinrank ho_orth.linearIndependent ho_card).span_eq.ge
  let oE : OrthonormalBasis (Fin n ⊕ Unit) ℝ E := OrthonormalBasis.mk ho_orth ho_span
  have hbL_inl : ∀ i : Fin n, ((bL (Sum.inl i) : L) : E) = ((bW i : L_W) : W) := by
    intro i
    simp [bL, e, latticeHyperplaneEquiv]
  have hbL_inr : ((bL (Sum.inr ()) : L) : E) = (x₀ : E) := by
    simp [bL, e, latticeHyperplaneEquiv]
  let A : Matrix (Fin n) (Fin n) ℝ := oW.toBasis.toMatrix ((↑) ∘ bW)
  let B : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ ↦ oE.repr (x₀ : E) (Sum.inl i)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ (k : ℝ) / ‖v‖
  have hM : oE.toBasis.toMatrix ((↑) ∘ bL) = Matrix.fromBlocks A B 0 D := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [Matrix.fromBlocks_apply₁₁, Basis.toMatrix_apply, Function.comp_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, A, oE,
        OrthonormalBasis.coe_mk, o₀, Sum.elim_inl, hbL_inl]
      rfl
    · simp only [Matrix.fromBlocks_apply₁₂, Basis.toMatrix_apply, Function.comp_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, B, Matrix.of_apply, hbL_inr]
    · simp only [Matrix.fromBlocks_apply₂₁, Basis.toMatrix_apply, Function.comp_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        Matrix.zero_apply, oE, OrthonormalBasis.coe_mk, o₀, Sum.elim_inr, hbL_inl,
        real_inner_smul_left]
      rw [mem_orthogonal_span_singleton_iff.mp (bW j : W).property, mul_zero]
    · simp only [Matrix.fromBlocks_apply₂₂, Basis.toMatrix_apply, Function.comp_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, D,
        Matrix.of_apply, oE, OrthonormalBasis.coe_mk, o₀, Sum.elim_inr, hbL_inr,
        real_inner_smul_left]
      have hx₀_inner : ⟪v, (x₀ : E)⟫ = (k : ℝ) := by
        rw [← coe_dualPairingHom_apply L hv x₀, hx₀, Int.cast_natCast]
      rw [hx₀_inner, div_eq_inv_mul]
  have hdet_eq : oE.toBasis.det ((↑) ∘ bL) = oW.toBasis.det ((↑) ∘ bW) * ((k : ℝ) / ‖v‖) := by
    rw [Basis.det_apply, Basis.det_apply, hM, Matrix.det_fromBlocks_zero₂₁]
    congr 1
    simp [D, Matrix.det_unique]
  have hcov_L : covolume L = |oE.toBasis.det ((↑) ∘ bL)| := by
    rw [covolume_eq_det_mul_measureReal L volume bL oE.toBasis, oE.volume_real_fundamentalDomain,
      mul_one]
  have hcov_LW : covolume L_W = |oW.toBasis.det ((↑) ∘ bW)| := by
    rw [covolume_eq_det_mul_measureReal L_W volume bW oW.toBasis, oW.volume_real_fundamentalDomain,
      mul_one]
  have hk_div_pos : 0 < (k : ℝ) / ‖v‖ :=
    div_pos (Nat.cast_pos.mpr hk0) (norm_pos_iff.mpr hv0)
  refine ⟨k, hk0, ?_⟩
  rw [hcov_L, hcov_LW, hdet_eq, abs_mul, abs_of_pos hk_div_pos]

/-- **Hyperplane lattice covolume bound**: for a full discrete lattice `L ⊆ E` and a nonzero dual
vector `v ∈ ZLattice.dual L`, the hyperplane sublattice
`L_W = ZLattice.comap ℝ L W.subtype` in `W = (Submodule.span ℝ {v})ᗮ` has
covolume at most `‖v‖ * ZLattice.covolume L`. -/
theorem covolume_comap_orthogonal_span_singleton_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : E} (hv : v ∈ dual L) (hv0 : v ≠ 0) :
    covolume (ZLattice.comap ℝ L (Submodule.span ℝ {v})ᗮ.subtype) ≤
      ‖v‖ * covolume L := by
  let L_W := ZLattice.comap ℝ L (Submodule.span ℝ {v})ᗮ.subtype
  have hLW_lat : IsZLattice ℝ L_W := isZLattice_comap_orthogonal_span_singleton L hv hv0
  obtain ⟨k, hk0, hcov_eq⟩ :=
    exists_covolume_comap_orthogonal_span_singleton_mul_eq L hv hv0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hcov_nonneg : 0 ≤ covolume L_W := (covolume_pos L_W volume).le
  have hdiv : covolume L_W / ‖v‖ ≤ covolume L := by
    calc covolume L_W / ‖v‖
        = covolume L_W * (1 / ‖v‖) := by ring
      _ ≤ covolume L_W * ((k : ℝ) / ‖v‖) := by gcongr
      _ = covolume L := hcov_eq
  rw [mul_comm ‖v‖ (covolume L volume)]
  exact (div_le_iff₀ hv_pos).mp hdiv

end HyperplaneMeasure

/-! ### 3. German–Evdokimov Pseudocompound Transference Theorem -/

section PseudocompoundTransference

/-- Diagonal scaling equivalence `x ↦ (fun i ↦ (η i)⁻¹ * x i)` on `EuclideanSpace ℝ ι`. -/
private def diagInvScaleEquiv {ι : Type*} [Fintype ι] {η : ι → ℝ} (hη : ∀ i, 0 < η i) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  let eLin : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ (η i)⁻¹ * x i
      invFun := fun x ↦ WithLp.toLp 2 fun i ↦ η i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp; ring
      left_inv := fun x ↦ by
        ext i
        exact mul_inv_cancel_left₀ (hη i).ne' (x i)
      right_inv := fun x ↦ by
        ext i
        exact inv_mul_cancel_left₀ (hη i).ne' (x i) }
  eLin.toContinuousLinearEquiv

private lemma diagInvScaleEquiv_symm_apply {ι : Type*} [Fintype ι] {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) (x : EuclideanSpace ℝ ι) (i : ι) :
    (diagInvScaleEquiv hη).symm x i = η i * x i :=
  rfl

private lemma det_diagInvScaleEquiv_symm {ι : Type*} [Fintype ι] {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) :
    LinearMap.det ((diagInvScaleEquiv hη).symm : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      ∏ i, η i := by
  classical
  let e := (EuclideanSpace.basisFun ι ℝ).toBasis
  have hmat : LinearMap.toMatrix e e
      ((diagInvScaleEquiv hη).symm : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      Matrix.diagonal η := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (e.repr ((diagInvScaleEquiv hη).symm (e j))) i = Matrix.diagonal η i j
    simp only [e, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, diagInvScaleEquiv_symm_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [← LinearMap.det_toMatrix e, hmat, Matrix.det_diagonal]

private lemma norm_diagInvScaleEquiv_symm_le {ι : Type*} [Fintype ι] {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) {y : EuclideanSpace ℝ ι} (hy : y ∈ EuclideanSpace.pseudocompound η) :
    ‖(diagInvScaleEquiv hη).symm y‖ ≤ Real.sqrt (Fintype.card ι) * ∏ j, η j := by
  have hprod_nonneg : 0 ≤ ∏ j, η j := Finset.prod_nonneg fun j _ ↦ (hη j).le
  have hcoord : ∀ i, |((diagInvScaleEquiv hη).symm y) i| ≤ ∏ j, η j := by
    intro i
    rw [diagInvScaleEquiv_symm_apply, abs_mul, abs_of_pos (hη i)]
    calc η i * |y i|
        ≤ η i * EuclideanSpace.pseudocompoundWeights η i :=
          mul_le_mul_of_nonneg_left (EuclideanSpace.mem_pseudocompound.mp hy i) (hη i).le
      _ = ∏ j, η j := by
          rw [EuclideanSpace.pseudocompoundWeights_apply, mul_inv_cancel_left₀ (hη i).ne']
  have hsq : ‖(diagInvScaleEquiv hη).symm y‖ ^ 2 ≤
      (Real.sqrt (Fintype.card ι) * ∏ j, η j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, ‖((diagInvScaleEquiv hη).symm y) i‖ ^ 2
        = ∑ i : ι, |((diagInvScaleEquiv hη).symm y) i| ^ 2 := by
            simp only [Real.norm_eq_abs]
      _ ≤ ∑ _i : ι, (∏ j, η j) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (Fintype.card ι : ℝ) * (∏ j, η j) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hprod_nonneg)

private lemma mem_dual_comap_diagInvScaleEquiv {ι : Type*} [Fintype ι] {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) (L : Submodule ℤ (EuclideanSpace ℝ ι)) {y : EuclideanSpace ℝ ι}
    (hy : y ∈ dual L) :
    (diagInvScaleEquiv hη).symm y ∈
      dual (ZLattice.comap ℝ L (diagInvScaleEquiv hη).symm.toLinearMap) := by
  rw [mem_dual]
  intro z hz
  rw [mem_comap] at hz
  change (diagInvScaleEquiv hη).symm z ∈ L at hz
  obtain ⟨m, hm⟩ := mem_dual.mp hy ((diagInvScaleEquiv hη).symm z) hz
  refine ⟨m, ?_⟩
  rw [← hm, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial, diagInvScaleEquiv_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **German–Evdokimov Pseudocompound Transference Theorem**: in dimension $d = |\iota| \ge 2$,
if the dual lattice $L^\vee$ of a full discrete lattice $L \subseteq \mathbb{R}^\iota$ contains a
nonzero point in the pseudocompound parallelepiped $\Pi(\eta)$ ($\eta_i > 0$), then $L$ contains
a nonzero point in the dilated coordinate box
$(\sqrt{d}\, \mathrm{covol}(L))^{1 / (d - 1)} \cdot B(\eta)$. -/
theorem exists_ne_zero_mem_smul_coordBox_of_dual_mem_pseudocompound
    {ι : Type*} [Fintype ι] (hd : 2 ≤ Fintype.card ι)
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] [IsZLattice ℝ L]
    {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (hy : ∃ y ∈ dual L, y ≠ 0 ∧ y ∈ EuclideanSpace.pseudocompound η) :
    ∃ x ∈ L, x ≠ 0 ∧
      x ∈ ((Real.sqrt (Fintype.card ι) * covolume L) ^
        ((1 : ℝ) / ((Fintype.card ι : ℝ) - 1))) • EuclideanSpace.coordBox η := by
  obtain ⟨y, hy_dual, hy0, hy_pseudo⟩ := hy
  let D := diagInvScaleEquiv hη
  let L' := ZLattice.comap ℝ L D.symm.toLinearMap
  let v := D.symm y
  have hv_dual : v ∈ dual L' := mem_dual_comap_diagInvScaleEquiv hη L hy_dual
  have hv0 : v ≠ 0 := by simpa [v] using hy0
  have hv_norm : ‖v‖ ≤ Real.sqrt (Fintype.card ι) * ∏ j, η j :=
    norm_diagInvScaleEquiv_symm_le hη hy_pseudo
  have hcov_L' : covolume L' = (∏ j, η j)⁻¹ * covolume L := by
    have hprod_pos : 0 < ∏ j, η j := Finset.prod_pos fun j _ ↦ hη j
    have hcomap : covolume (ZLattice.comap ℝ L D.symm.toLinearMap) =
        |(D.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).toLinearMap.det|⁻¹ * covolume L :=
      covolume_comap_continuousLinearEquiv L D.symm
    change covolume (ZLattice.comap ℝ L D.symm.toLinearMap) = _
    rw [hcomap,
      show (D.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).toLinearMap =
        (D.symm : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) by rfl,
      det_diagInvScaleEquiv_symm hη, abs_of_pos hprod_pos]
  let W := (Submodule.span ℝ {v})ᗮ
  let L_W := ZLattice.comap ℝ L' W.subtype
  have hLW_lat : IsZLattice ℝ L_W := isZLattice_comap_orthogonal_span_singleton L' hv_dual hv0
  have hcov_LW_le : covolume L_W ≤ Real.sqrt (Fintype.card ι) * covolume L := by
    have h1 := covolume_comap_orthogonal_span_singleton_le L' hv_dual hv0
    have hprod_pos : 0 < ∏ j, η j := Finset.prod_pos fun j _ ↦ hη j
    calc covolume L_W
        ≤ ‖v‖ * covolume L' := h1
      _ ≤ (Real.sqrt (Fintype.card ι) * ∏ j, η j) * ((∏ j, η j)⁻¹ * covolume L) := by
          rw [hcov_L']
          exact mul_le_mul_of_nonneg_right hv_norm (mul_nonneg (inv_nonneg.mpr hprod_pos.le)
            (covolume_pos L volume).le)
      _ = Real.sqrt (Fintype.card ι) * covolume L := by
          field_simp [hprod_pos.ne']
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
  rw [finrank_span_singleton hv0, finrank_euclideanSpace] at hdim_sum
  have hdim_W : finrank ℝ W = Fintype.card ι - 1 := by
    dsimp [W]
    omega
  have hk_pos : 0 < finrank ℝ W := by omega
  have hvaaler : (2 : ENNReal) ^ finrank ℝ W ≤ volume (W.cubeSlice : Set W) := by
    rw [Submodule.coe_cubeSlice]
    exact Submodule.two_pow_finrank_le_volume_setOf_forall_abs_le_one W
  have hmink : ∏ i : Fin (finrank ℝ W), successiveMin L_W W.cubeSlice i ≤ covolume L_W :=
    prod_successiveMin_le_covolume_of_two_pow_finrank_le L_W volume
      (fun _ hx ↦ Submodule.neg_mem_cubeSlice.2 hx) hvaaler
  let i0 : Fin (finrank ℝ W) := ⟨0, hk_pos⟩
  let lam₀ := successiveMin L_W W.cubeSlice i0
  have hlam₀_pos : 0 < lam₀ :=
    successiveMin_pos L_W (Submodule.zero_mem_interior_cubeSlice W) i0
  have hpow_le : lam₀ ^ finrank ℝ W ≤ Real.sqrt (Fintype.card ι) * covolume L := by
    have hmono : ∀ i : Fin (finrank ℝ W), lam₀ ≤ successiveMin L_W W.cubeSlice i := fun i ↦
      monotone_successiveMin L_W (Submodule.zero_mem_interior_cubeSlice W)
        (Fin.mk_le_mk.2 i.val.zero_le)
    have hprod : lam₀ ^ finrank ℝ W ≤ ∏ i : Fin (finrank ℝ W), successiveMin L_W W.cubeSlice i := by
      rw [← Fin.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hlam₀_pos.le) fun i _ ↦ hmono i
    exact hprod.trans (hmink.trans hcov_LW_le)
  let c : ℝ :=
    (Real.sqrt (Fintype.card ι) * covolume L) ^ ((1 : ℝ) / ((Fintype.card ι : ℝ) - 1))
  have hc_pos : 0 < c := by
    refine Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr ?_) (covolume_pos L volume)) _
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hd)
  have hdim_real : (finrank ℝ W : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [hdim_W, Nat.cast_sub (by omega), Nat.cast_one]
  have hdim_real_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    rw [← hdim_real]
    exact Nat.cast_pos.mpr hk_pos
  have hlam₀_le_c : lam₀ ≤ c := by
    rw [← Real.rpow_natCast lam₀ (finrank ℝ W), hdim_real] at hpow_le
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hlam₀_pos.le _) hpow_le
      (one_div_nonneg.mpr hdim_real_pos.le)
    rwa [← Real.rpow_mul hlam₀_pos.le, mul_one_div_cancel hdim_real_pos.ne', Real.rpow_one] at hr
  obtain ⟨w, hwL, hw0, hwc⟩ :=
    (successiveMin_zero_le_iff L_W (Submodule.zero_mem_interior_cubeSlice W) hk_pos hc_pos.le).1
      hlam₀_le_c
  have hw_coords : ∀ i, |((w : W) : EuclideanSpace ℝ ι) i| ≤ c :=
    (Submodule.mem_smul_cubeSlice_iff hc_pos).1 hwc
  refine ⟨D.symm (w : EuclideanSpace ℝ ι), hwL, ?_, ?_⟩
  · intro h0
    apply hw0
    apply Subtype.ext
    exact D.symm.injective (by simpa using h0)
  · rw [EuclideanSpace.smul_coordBox η hc_pos, EuclideanSpace.mem_coordBox]
    intro i
    rw [diagInvScaleEquiv_symm_apply, abs_mul, abs_of_pos (hη i)]
    calc η i * |((w : W) : EuclideanSpace ℝ ι) i|
        ≤ η i * c := mul_le_mul_of_nonneg_left (hw_coords i) (hη i).le
      _ = c * η i := mul_comm _ _

/-- **Mahler's Pseudocompound Transference Theorem (unit-covolume specialization)**: if a full
discrete lattice $L \subseteq \mathbb{R}^\iota$ in dimension $d = |\iota| \ge 2$ has covolume $1$
and $L^\vee \setminus \{0\}$ meets the pseudocompound $\Pi(\eta)$ ($\eta_i > 0$), then
$L \setminus \{0\}$ meets $(\sqrt{d})^{1 / (d - 1)} \cdot B(\eta)$. -/
theorem mahler_pseudocompound_transference
    {ι : Type*} [Fintype ι] (hd : 2 ≤ Fintype.card ι)
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : covolume L = 1) {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (hy : ∃ y ∈ dual L, y ≠ 0 ∧ y ∈ EuclideanSpace.pseudocompound η) :
    ∃ x ∈ L, x ≠ 0 ∧
      x ∈ (Real.sqrt (Fintype.card ι) ^ ((1 : ℝ) / ((Fintype.card ι : ℝ) - 1))) •
        EuclideanSpace.coordBox η := by
  simpa [hcov] using
    exists_ne_zero_mem_smul_coordBox_of_dual_mem_pseudocompound hd L hη hy

end PseudocompoundTransference

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- The $\mathbb{Z}$-span of any orthonormal basis of a finite-dimensional real inner product space
has covolume `1`. -/
theorem covolume_span_orthonormalBasis_eq_one
    {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (o : OrthonormalBasis ι ℝ E) :
    covolume (Submodule.span ℤ (Set.range o)) = 1 := by
  let L₀ : Submodule ℤ E := Submodule.span ℤ (Set.range o)
  rw [covolume_eq_measure_fundamentalDomain L₀ volume
    (isAddFundamentalDomain (basisSpanOrthonormalBasis o) volume)]
  have hbasis : (basisSpanOrthonormalBasis o).ofZLatticeBasis ℝ L₀ = o.toBasis := by
    ext i
    rw [Basis.ofZLatticeBasis_apply, coe_basisSpanOrthonormalBasis_apply,
      OrthonormalBasis.coe_toBasis]
  rw [hbasis, o.volume_real_fundamentalDomain]

private lemma mem_span_basisFun_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) ↔
      ∀ i : Fin d, ∃ m : ℤ, x i = m := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← o.coe_toBasis, o.toBasis.mem_span_iff_repr_mem ℤ]
  refine forall_congr' fun i ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, Set.mem_range, eq_intCast]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

private lemma stdPlanar_horizontal_mem_dual {k : ℝ} (hk : ∃ m : ℤ, k = m) :
    WithLp.toLp 2 (![k, 0] : Fin 2 → ℝ) ∈
      dual (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) := by
  rw [dual_span_orthonormalBasis]
  obtain ⟨m, rfl⟩ := hk
  refine mem_span_basisFun_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact ⟨m, by simp⟩
  · exact ⟨0, by simp⟩

private lemma stdPlanar_horizontal_ne_zero {k : ℝ} (hk : k ≠ 0) :
    WithLp.toLp 2 (![k, 0] : Fin 2 → ℝ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0
  exact hk h0

private lemma covolume_comap_stdPlanar_horizontal {k : ℝ} (hk_ne : k ≠ 0)
    (hk_mem : ∃ m : ℤ, k = m) :
    let L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![k, 0]
    covolume (ZLattice.comap ℝ L₂ (Submodule.span ℝ {v})ᗮ.subtype) = 1 := by
  let L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![k, 0]
  let W := (Submodule.span ℝ {v})ᗮ
  let L_W := ZLattice.comap ℝ L₂ W.subtype
  have hv_dual : v ∈ dual L₂ := stdPlanar_horizontal_mem_dual hk_mem
  have hv0 : v ≠ 0 := stdPlanar_horizontal_ne_zero hk_ne
  have hLW_lat : IsZLattice ℝ L_W := isZLattice_comap_orthogonal_span_singleton L₂ hv_dual hv0
  have hW_iff : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ W ↔ z 0 = 0 := by
    intro z
    rw [mem_orthogonal_span_singleton_iff, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, conj_trivial,
      v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, mul_eq_zero, hk_ne]
    simp
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu₀W : u₀ ∈ W := (hW_iff u₀).2 (by simp [u₀])
  have hu₀L : u₀ ∈ L₂ := by
    refine mem_span_basisFun_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact ⟨0, by simp [u₀]⟩
    · exact ⟨1, by simp [u₀]⟩
  let uW : W := ⟨u₀, hu₀W⟩
  let uL : L_W := ⟨uW, hu₀L⟩
  have hu_norm : ‖uW‖ = 1 := by
    have hsq : ‖uW‖ ^ 2 = 1 := by
      change ‖u₀‖ ^ 2 = 1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [u₀, Fin.sum_univ_two, Real.norm_eq_abs]
    nlinarith [norm_nonneg uW]
  have ho_orth : Orthonormal ℝ (fun _ : Fin 1 ↦ uW) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [hu_norm]
  have hW_span : ⊤ ≤ Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ uW) := by
    intro w _
    have hw0 : (w : EuclideanSpace ℝ (Fin 2)) 0 = 0 :=
      (hW_iff (w : EuclideanSpace ℝ (Fin 2))).1 w.property
    have hweq : w = ((w : EuclideanSpace ℝ (Fin 2)) 1) • uW := by
      ext i
      fin_cases i
      · simp [hw0, uW, u₀]
      · simp [uW, u₀]
    rw [hweq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  let oW : OrthonormalBasis (Fin 1) ℝ W := OrthonormalBasis.mk ho_orth hW_span
  have hli : LinearIndependent ℤ (fun _ : Fin 1 ↦ uL) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hg1 := congrArg (fun x : L_W ↦ ((x : W) : EuclideanSpace ℝ (Fin 2)) 1) hg
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, SetLike.val_smul,
      ZeroMemClass.coe_zero, PiLp.zero_apply] at hg1
    simpa [uL, uW, u₀] using hg1
  have hspan_LW : ⊤ ≤ Submodule.span ℤ (Set.range fun _ : Fin 1 ↦ uL) := by
    intro x _
    have hx0 : ((x : W) : EuclideanSpace ℝ (Fin 2)) 0 = 0 :=
      (hW_iff ((x : W) : EuclideanSpace ℝ (Fin 2))).1 (x : W).property
    obtain ⟨m, hm⟩ := (mem_span_basisFun_iff.1 x.property) 1
    have hxeq : x = m • uL := by
      ext i
      fin_cases i
      · simp [hx0, uL, uW, u₀]
      · simpa [uL, uW, u₀] using hm
    rw [hxeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  let bW : Basis (Fin 1) ℤ L_W := Basis.mk hli hspan_LW
  have hdet_eq : ((↑) ∘ bW : Fin 1 → W) = ⇑oW.toBasis := by
    ext i j
    simp [bW, oW, OrthonormalBasis.coe_mk, uL]
  change covolume L_W = 1
  rw [covolume_eq_det_mul_measureReal L_W volume bW oW.toBasis, hdet_eq, Basis.det_self,
    abs_one, oW.volume_real_fundamentalDomain, mul_one]

/-- **Hyperplane covolume equality witness (`v = (1, 0)`)**: for the standard planar integer
lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$ and the primitive dual vector $v = (1, 0)$, the
hyperplane sublattice $L_W$ has covolume $1 = \|v\| \, \mathrm{covol}(\mathbb{Z}^2)$, attaining
equality in `ZLattice.covolume_comap_orthogonal_span_singleton_le`. -/
theorem covolume_comap_stdPlanar_unitBasis_eq :
    let L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    v ∈ dual L₂ ∧ v ≠ 0 ∧
      covolume (ZLattice.comap ℝ L₂ (Submodule.span ℝ {v})ᗮ.subtype) = 1 ∧
      covolume (ZLattice.comap ℝ L₂ (Submodule.span ℝ {v})ᗮ.subtype) =
        ‖v‖ * covolume L₂ := by
  let L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv_dual : v ∈ dual L₂ := stdPlanar_horizontal_mem_dual ⟨1, by norm_num⟩
  have hv0 : v ≠ 0 := stdPlanar_horizontal_ne_zero one_ne_zero
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [v, Fin.sum_univ_two, Real.norm_eq_abs]
    nlinarith [norm_nonneg v]
  have hcov_L₂ : covolume L₂ = 1 :=
    covolume_span_orthonormalBasis_eq_one (EuclideanSpace.basisFun (Fin 2) ℝ)
  have hcov_LW : covolume (ZLattice.comap ℝ L₂ (Submodule.span ℝ {v})ᗮ.subtype) = 1 :=
    covolume_comap_stdPlanar_horizontal one_ne_zero ⟨1, by norm_num⟩
  refine ⟨hv_dual, hv0, hcov_LW, ?_⟩
  rw [hcov_LW, hv_norm, hcov_L₂, mul_one]

/-- **Hyperplane covolume strict inequality witness (`v = (2, 0)`)**: for the standard planar
integer lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$ and the non-primitive dual vector
$v = (2, 0)$, the hyperplane sublattice $L_W$ has covolume
$1 < 2 = \|v\| \, \mathrm{covol}(\mathbb{Z}^2)$, showing strict inequality in
`ZLattice.covolume_comap_orthogonal_span_singleton_le`. -/
theorem covolume_comap_stdPlanar_twoBasis_lt :
    let L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    v ∈ dual L₂ ∧ v ≠ 0 ∧
      covolume (ZLattice.comap ℝ L₂ (Submodule.span ℝ {v})ᗮ.subtype) = 1 ∧
      covolume (ZLattice.comap ℝ L₂ (Submodule.span ℝ {v})ᗮ.subtype) <
        ‖v‖ * covolume L₂ := by
  let L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hv_dual : v ∈ dual L₂ := stdPlanar_horizontal_mem_dual ⟨2, by norm_num⟩
  have hv0 : v ≠ 0 := stdPlanar_horizontal_ne_zero two_ne_zero
  have hv_norm : ‖v‖ = 2 := by
    have hsq : ‖v‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      norm_num [v, Fin.sum_univ_two, Real.norm_eq_abs]
    nlinarith [norm_nonneg v]
  have hcov_L₂ : covolume L₂ = 1 :=
    covolume_span_orthonormalBasis_eq_one (EuclideanSpace.basisFun (Fin 2) ℝ)
  have hcov_LW : covolume (ZLattice.comap ℝ L₂ (Submodule.span ℝ {v})ᗮ.subtype) = 1 :=
    covolume_comap_stdPlanar_horizontal two_ne_zero ⟨2, by norm_num⟩
  refine ⟨hv_dual, hv0, hcov_LW, ?_⟩
  rw [hcov_LW, hv_norm, hcov_L₂, mul_one]
  norm_num

/-- **Standard-lattice unit-cube witness for `ZLattice.mahler_pseudocompound_transference`**: for
every dimension $d \ge 2$, the standard lattice $L = \mathbb{Z}^d \subseteq \mathbb{R}^d$ and unit
box weights $\eta \equiv 1$ satisfy $\mathrm{covol}(L) = 1$, admit the dual pseudocompound witness
$e_0 \in L^\vee \setminus \{0\} \cap \Pi(1)$, satisfy $1 < (\sqrt{d})^{1/(d-1)}$, yield a nonzero
lattice point in $(\sqrt{d})^{1/(d-1)} \cdot B(1)$ via
`ZLattice.mahler_pseudocompound_transference`, and exhibit no nonzero lattice point inside
$r \cdot B(1)$ for any $0 < r < 1$. -/
theorem mahler_pseudocompound_transference_stdLattice_witness {d : ℕ} (hd : 2 ≤ d) :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))
    let η : Fin d → ℝ := fun _ ↦ 1
    covolume L = 1 ∧
      (∃ y ∈ dual L, y ≠ 0 ∧ y ∈ EuclideanSpace.pseudocompound η) ∧
      1 < Real.sqrt d ^ ((1 : ℝ) / ((d : ℝ) - 1)) ∧
      (∃ x ∈ L, x ≠ 0 ∧
        x ∈ (Real.sqrt d ^ ((1 : ℝ) / ((d : ℝ) - 1))) • EuclideanSpace.coordBox η) ∧
      (∀ r : ℝ, 0 < r → r < 1 →
        ∀ x ∈ L, x ≠ 0 → x ∉ r • EuclideanSpace.coordBox η) := by
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))
  let η : Fin d → ℝ := fun _ ↦ 1
  have hcov : covolume L = 1 :=
    covolume_span_orthonormalBasis_eq_one (EuclideanSpace.basisFun (Fin d) ℝ)
  let i0 : Fin d := ⟨0, lt_of_lt_of_le (by decide) hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he₀_mem : e₀ ∈ L := by
    refine mem_span_basisFun_iff.mpr fun i ↦ ?_
    by_cases hi : i = i0
    · exact ⟨1, by simp [e₀, hi]⟩
    · exact ⟨0, by simp [e₀, hi]⟩
  have he₀_dual : e₀ ∈ dual L := by
    rw [dual_span_orthonormalBasis]
    exact he₀_mem
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i0) h
    simp [e₀] at h0
  have he₀_pseudo : e₀ ∈ EuclideanSpace.pseudocompound η := by
    rw [EuclideanSpace.mem_pseudocompound]
    intro i
    rw [EuclideanSpace.pseudocompoundWeights_apply]
    simp only [η, inv_one, Finset.prod_const_one, mul_one, e₀, PiLp.single_apply]
    split_ifs <;> norm_num
  have hhy : ∃ y ∈ dual L, y ≠ 0 ∧ y ∈ EuclideanSpace.pseudocompound η :=
    ⟨e₀, he₀_dual, he₀_ne, he₀_pseudo⟩
  have hd_gt_one : (1 : ℝ) < d := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hd
  have hsqrt_gt_one : 1 < Real.sqrt d := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hd_gt_one
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((d : ℝ) - 1) :=
    one_div_pos.mpr (sub_pos.mpr hd_gt_one)
  have hrpow_gt_one : 1 < Real.sqrt d ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
    Real.one_lt_rpow hsqrt_gt_one hexp_pos
  have htrans := mahler_pseudocompound_transference (by simpa using hd) L hcov
    (fun _ ↦ one_pos) hhy
  simp only [Fintype.card_fin] at htrans
  refine ⟨hcov, hhy, hrpow_gt_one, htrans, fun r hr0 hr1 x hxL hx0 hxr ↦ ?_⟩
  rw [EuclideanSpace.smul_coordBox η hr0, EuclideanSpace.mem_coordBox] at hxr
  have hmem := mem_span_basisFun_iff.1 hxL
  obtain ⟨j, hj⟩ : ∃ j : Fin d, x j ≠ 0 := by
    by_contra! hall
    exact hx0 (by ext i; exact hall i)
  obtain ⟨m, hm⟩ := hmem j
  have hm0 : m ≠ 0 := fun h ↦ hj (by simp [hm, h])
  have hm_abs : (1 : ℝ) ≤ |x j| := by
    rw [hm]
    exact_mod_cast Int.one_le_abs hm0
  have hxj_lt : |x j| < 1 := by
    have := hxr j
    simp only [η, mul_one] at this
    linarith
  linarith

end Witnesses

end ZLattice

end
