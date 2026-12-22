module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone

/-!
# Huang–Zhang Cone Metric Spaces and Phu Rough Convergence in Seminormed Groups

This module develops cones in real normed spaces, cone partial and interior orderings, normal and
symmetrically normal cones, Huang–Zhang cone metric spaces, and Phu rough convergence and rough
Cauchy sequences in seminormed additive commutative groups:

1. **Cones, orderings, interior algebra, and normality (`PaperLib.ConeMetric`)**: nontrivial
   pointed closed convex cones `PaperLib.ConeMetric.IsCone`, bridge to `IsProperConvexCone`,
   orderings `PaperLib.ConeMetric.coneLe`, `PaperLib.ConeMetric.coneLt`,
   `PaperLib.ConeMetric.IsCone.toPartialOrder`, interior relation `PaperLib.ConeMetric.coneLl`,
   interior scaling and addition, `0 ∉ interior P`, small-norm perturbation, and normal /
   symmetrically normal cones (`PaperLib.ConeMetric.IsNormalConeWith`,
   `PaperLib.ConeMetric.IsNormalCone`, `PaperLib.ConeMetric.IsSymmetricNormalWith`).
2. **Cone metric spaces and sequence theory (`PaperLib.ConeMetric`)**:
   `PaperLib.ConeMetric.IsConeMetric`, four-point difference bound,
   `PaperLib.ConeMetric.ConvergesTo`, `PaperLib.ConeMetric.IsCauchySeq`,
   `PaperLib.ConeMetric.IsBoundedSeq`, `PaperLib.ConeMetric.IsComplete`, limit uniqueness over
   solid normal cones, Cauchyness of convergent sequences, and metric-space equivalence over
   `(ℝ, Set.Ici 0)`.
3. **Rough convergence and rough Cauchy sequences (`PaperLib.NormedRough`)**:
   `PaperLib.NormedRough.RoughConvergesTo`, `PaperLib.NormedRough.IsRoughConvergent`,
   `PaperLib.NormedRough.IsRoughCauchySeq`, `r = 0` specializations, `(r / 2)`-convergent implies
   `r`-Cauchy, bounded sequences are rough Cauchy, and sharp alternating benchmarks for
   `n ↦ (-1 : ℝ) ^ n`.

## Main definitions

- `PaperLib.ConeMetric.IsCone`, `PaperLib.ConeMetric.coneLe`, `PaperLib.ConeMetric.coneLt`,
  `PaperLib.ConeMetric.IsCone.toPartialOrder`, `PaperLib.ConeMetric.coneLl`.
- `PaperLib.ConeMetric.IsNormalConeWith`, `PaperLib.ConeMetric.IsNormalCone`,
  `PaperLib.ConeMetric.IsSymmetricNormalWith`.
- `PaperLib.ConeMetric.IsConeMetric`, `PaperLib.ConeMetric.ConvergesTo`,
  `PaperLib.ConeMetric.IsCauchySeq`, `PaperLib.ConeMetric.IsBoundedSeq`,
  `PaperLib.ConeMetric.IsComplete`.
- `PaperLib.NormedRough.RoughConvergesTo`, `PaperLib.NormedRough.IsRoughConvergent`,
  `PaperLib.NormedRough.IsRoughCauchySeq`.

## Main results

- `PaperLib.ConeMetric.isCone_iff_isProperConvexCone`,
  `PaperLib.ConeMetric.smul_mem_interior_of_pos`,
  `PaperLib.ConeMetric.add_mem_interior_of_mem_left`,
  `PaperLib.ConeMetric.IsCone.zero_notMem_interior`,
  `PaperLib.ConeMetric.exists_norm_lt_imp_sub_mem_interior`,
  `PaperLib.ConeMetric.exists_mem_interior_mul_norm_lt`,
  `PaperLib.ConeMetric.IsCone.isNormalCone_iff_ordered`.
- `PaperLib.ConeMetric.tendsto_dist_zero_of_convergesTo`,
  `PaperLib.ConeMetric.convergesTo_unique`,
  `PaperLib.ConeMetric.isCauchySeq_of_convergesTo`.
- `PaperLib.NormedRough.isRoughCauchySeq_of_half_isRoughConvergent`,
  `PaperLib.NormedRough.exists_isRoughCauchySeq_of_norm_le`,
  `PaperLib.NormedRough.roughConvergesTo_neg_one_pow`,
  `PaperLib.NormedRough.isRoughCauchySeq_two_neg_one_pow`,
  `PaperLib.NormedRough.not_isRoughCauchySeq_zero_neg_one_pow`.

## References

- L.-G. Huang and X. Zhang, *Cone metric spaces and fixed point theorems of contractive mappings*,
  J. Math. Anal. Appl. **332** (2007), 1468–1476, doi:10.1016/j.jmaa.2005.03.087.
- Sh. Rezapour and R. Hamlbarani, *Some notes on the paper "Cone metric spaces and fixed point
  theorems of contractive mappings"*, J. Math. Anal. Appl. **345** (2008), 719–724,
  doi:10.1016/j.jmaa.2008.04.049.
- H. X. Phu, *Rough convergence in normed linear spaces*, Numer. Funct. Anal. Optim. **22** (2001),
  199–222, doi:10.1081/nfa-100103794.
* Rahul Mondal, *Rough Cauchy Sequences in a Cone Metric Space*, arXiv:2107.11343 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace PaperLib.ConeMetric

/-! ### Cones in Real Normed Spaces -/

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset $P \subseteq E$ of a real normed space $E$ is a *cone* (in the Huang–Zhang sense) if
$P$ is closed, nonempty, distinct from $\{0\}$, closed under nonnegative real linear combinations,
and pointed ($x \in P$ and $-x \in P$ imply $x = 0$). -/
@[expose]
def IsCone (P : Set E) : Prop :=
  IsClosed P ∧ P.Nonempty ∧ P ≠ {(0 : E)} ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x ∈ P, ∀ y ∈ P, a • x + b • y ∈ P) ∧
    (∀ x ∈ P, -x ∈ P → x = 0)

lemma isCone_def (P : Set E) :
    IsCone P = (IsClosed P ∧ P.Nonempty ∧ P ≠ {(0 : E)} ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x ∈ P, ∀ y ∈ P, a • x + b • y ∈ P) ∧
      (∀ x ∈ P, -x ∈ P → x = 0)) := rfl

@[grind =]
lemma isCone_iff {P : Set E} :
    IsCone P ↔ IsClosed P ∧ P.Nonempty ∧ P ≠ {(0 : E)} ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x ∈ P, ∀ y ∈ P, a • x + b • y ∈ P) ∧
      (∀ x ∈ P, -x ∈ P → x = 0) := Iff.rfl

/-- Every cone in a real normed space is closed. -/
lemma IsCone.isClosed {P : Set E} (hP : IsCone P) : IsClosed P := hP.1

/-- Every cone in a real normed space is nonempty. -/
lemma IsCone.nonempty {P : Set E} (hP : IsCone P) : P.Nonempty := hP.2.1

/-- Every cone in a real normed space is distinct from `{0}`. -/
lemma IsCone.ne_singleton_zero {P : Set E} (hP : IsCone P) : P ≠ {(0 : E)} := hP.2.2.1

/-- Every cone in a real normed space contains the origin. -/
lemma IsCone.zero_mem {P : Set E} (hP : IsCone P) : (0 : E) ∈ P := by
  obtain ⟨x, hx⟩ := hP.nonempty
  simpa using hP.2.2.2.1 0 0 le_rfl le_rfl x hx x hx

/-- Every cone in a real normed space is closed under vector addition. -/
lemma IsCone.add_mem {P : Set E} (hP : IsCone P) {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    x + y ∈ P := by simpa using hP.2.2.2.1 1 1 zero_le_one zero_le_one x hx y hy

/-- Every cone in a real normed space is closed under nonnegative scalar multiplication. -/
lemma IsCone.smul_mem {P : Set E} (hP : IsCone P) {a : ℝ} (ha : 0 ≤ a) {x : E} (hx : x ∈ P) :
    a • x ∈ P := by simpa using hP.2.2.2.1 a 0 ha le_rfl x hx 0 hP.zero_mem

/-- Every cone in a real normed space is convex over $\mathbb{R}$. -/
lemma IsCone.convex {P : Set E} (hP : IsCone P) : Convex ℝ P :=
  fun x hx y hy a b ha hb _ ↦ hP.2.2.2.1 a b ha hb x hx y hy

/-- Pointedness of a cone: $x \in P$ and $-x \in P$ imply $x = 0$. -/
lemma IsCone.eq_zero_of_neg_mem {P : Set E} (hP : IsCone P) {x : E} (hx : x ∈ P)
    (hnx : -x ∈ P) : x = 0 := hP.2.2.2.2 x hx hnx

/-- Every cone in a real normed space contains at least one nonzero vector. -/
lemma IsCone.exists_ne_zero {P : Set E} (hP : IsCone P) : ∃ v ∈ P, v ≠ 0 := by
  by_contra! h
  refine hP.ne_singleton_zero (Set.ext fun x ↦ ?_)
  simp only [mem_singleton_iff]
  exact ⟨h x, fun hx ↦ hx ▸ hP.zero_mem⟩

/-- Any real normed space admitting a cone is nontrivial. -/
lemma IsCone.nontrivial_space {P : Set E} (hP : IsCone P) : Nontrivial E :=
  let ⟨v, _, hv⟩ := hP.exists_ne_zero; ⟨⟨v, 0, hv⟩⟩

/-- Every `PaperLib.ConeMetric.IsCone` is a proper closed convex cone (`IsProperConvexCone`). -/
lemma IsCone.isProperConvexCone {P : Set E} (hP : IsCone P) : IsProperConvexCone P :=
  isProperConvexCone_iff.mpr ⟨hP.isClosed, hP.convex, hP.zero_mem,
    fun _ hc _ hx ↦ hP.smul_mem hc hx, fun _ hx hnx ↦ hP.eq_zero_of_neg_mem hx hnx⟩

/-- `PaperLib.ConeMetric.IsCone P` holds if and only if `P` is a proper closed convex cone distinct
from `{0}`. -/
theorem isCone_iff_isProperConvexCone {P : Set E} :
    IsCone P ↔ IsProperConvexCone P ∧ P ≠ {(0 : E)} :=
  ⟨fun hP ↦ ⟨hP.isProperConvexCone, hP.ne_singleton_zero⟩, fun ⟨hK, hne⟩ ↦
    ⟨hK.isClosed, ⟨0, hK.zero_mem⟩, hne,
      fun _ _ ha hb _ hx _ hy ↦ hK.add_mem (hK.smul_mem ha hx) (hK.smul_mem hb hy),
      fun _ hx hnx ↦ hK.eq_zero_of_neg_mem hx hnx⟩⟩

end Cone

/-- The standard nonnegative half-line $[0, \infty) \subseteq \mathbb{R}$ is a cone. -/
theorem isCone_Ici : IsCone (Set.Ici (0 : ℝ)) :=
  isCone_iff_isProperConvexCone.mpr ⟨isProperConvexCone_Ici, fun h ↦
    one_ne_zero (Set.mem_singleton_iff.mp (h ▸ Set.mem_Ici.mpr zero_le_one))⟩

/-- The singleton $\{0\} \subseteq \mathbb{R}$ is not a cone because a cone must be nontrivial. -/
theorem not_isCone_singleton_zero : ¬ IsCone ({(0 : ℝ)} : Set ℝ) :=
  fun h ↦ h.ne_singleton_zero rfl

/-! ### Cone Orderings and Interior Algebra -/

section SubOrder

variable {E : Type*} [Sub E]

/-- Cone partial-order relation $x \le_P y$, defined by $y - x \in P$. -/
@[expose]
def coneLe (P : Set E) (x y : E) : Prop := y - x ∈ P

lemma coneLe_def (P : Set E) (x y : E) : coneLe P x y = (y - x ∈ P) := rfl

@[simp, grind =]
lemma coneLe_iff {P : Set E} {x y : E} : coneLe P x y ↔ y - x ∈ P := Iff.rfl

/-- Strict cone order relation $x <_P y$, defined by $x \le_P y$ and $x \ne y$. -/
@[expose]
def coneLt (P : Set E) (x y : E) : Prop := coneLe P x y ∧ x ≠ y

lemma coneLt_def (P : Set E) (x y : E) : coneLt P x y = (coneLe P x y ∧ x ≠ y) := rfl

@[simp, grind =]
lemma coneLt_iff {P : Set E} {x y : E} : coneLt P x y ↔ coneLe P x y ∧ x ≠ y := Iff.rfl

end SubOrder

/-- In an additive commutative group, $0 \le_P x$ holds if and only if $x \in P$. -/
lemma coneLe_zero_left {E : Type*} [AddCommGroup E] {P : Set E} {x : E} :
    coneLe P 0 x ↔ x ∈ P := by simp

section ConeOrderProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- Reflexivity of the cone partial order `coneLe P`. -/
lemma IsCone.coneLe_refl (hP : IsCone P) (x : E) : coneLe P x x := by simp [hP.zero_mem]

/-- Transitivity of the cone partial order `coneLe P`. -/
lemma IsCone.coneLe_trans (hP : IsCone P) {x y z : E} (hxy : coneLe P x y)
    (hyz : coneLe P y z) : coneLe P x z := by
  rw [coneLe_iff] at hxy hyz ⊢; rw [← sub_add_sub_cancel z y x]; exact hP.add_mem hyz hxy

/-- Antisymmetry of the cone partial order `coneLe P`. -/
lemma IsCone.coneLe_antisymm (hP : IsCone P) {x y : E} (hxy : coneLe P x y)
    (hyx : coneLe P y x) : x = y := by
  rw [coneLe_iff] at hxy hyx
  exact (sub_eq_zero.mp (hP.eq_zero_of_neg_mem hxy (by rwa [neg_sub]))).symm

/-- Addition compatibility of the cone partial order `coneLe P`. -/
lemma IsCone.coneLe_add_add (hP : IsCone P) {x₁ y₁ x₂ y₂ : E} (h₁ : coneLe P x₁ y₁)
    (h₂ : coneLe P x₂ y₂) : coneLe P (x₁ + x₂) (y₁ + y₂) := by
  rw [coneLe_iff] at h₁ h₂ ⊢; rw [add_sub_add_comm]; exact hP.add_mem h₁ h₂

/-- Nonnegative scalar multiplication preserves `coneLe P`. -/
lemma IsCone.coneLe_smul (hP : IsCone P) {a : ℝ} (ha : 0 ≤ a) {x y : E}
    (hxy : coneLe P x y) : coneLe P (a • x) (a • y) := by
  rw [coneLe_iff] at hxy ⊢; rw [← smul_sub]; exact hP.smul_mem ha hxy

/-- Characterization of `coneLt P x y` as `coneLe P x y ∧ ¬ coneLe P y x` for any cone `P`. -/
lemma IsCone.coneLt_iff_le_not_ge (hP : IsCone P) {x y : E} :
    coneLt P x y ↔ coneLe P x y ∧ ¬ coneLe P y x :=
  ⟨fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (hP.coneLe_antisymm hxy hyx)⟩,
    fun ⟨hxy, hnyx⟩ ↦ ⟨hxy, fun h ↦ hnyx (h ▸ hP.coneLe_refl x)⟩⟩

/-- The `PartialOrder E` canonically induced by a cone `P` via `coneLe P` and `coneLt P`. -/
@[expose, instance_reducible]
def IsCone.toPartialOrder (hP : IsCone P) : PartialOrder E where
  le := coneLe P
  lt := coneLt P
  le_refl := hP.coneLe_refl
  le_trans _ _ _ := hP.coneLe_trans
  le_antisymm _ _ := hP.coneLe_antisymm
  lt_iff_le_not_ge _ _ := hP.coneLt_iff_le_not_ge

end ConeOrderProps

section InteriorRelation

variable {E : Type*} [TopologicalSpace E] [Sub E]

/-- Interior cone relation $x \ll_P y$, defined by $y - x \in \mathrm{int}(P)$. -/
@[expose]
def coneLl (P : Set E) (x y : E) : Prop := y - x ∈ interior P

lemma coneLl_def (P : Set E) (x y : E) : coneLl P x y = (y - x ∈ interior P) := rfl

@[simp, grind =]
lemma coneLl_iff {P : Set E} {x y : E} : coneLl P x y ↔ y - x ∈ interior P := Iff.rfl

/-- Every interior cone inequality $x \ll_P y$ implies the non-strict inequality $x \le_P y$. -/
lemma coneLl_imp_coneLe {P : Set E} {x y : E} (h : coneLl P x y) : coneLe P x y :=
  interior_subset h

end InteriorRelation

/-- In a topological space with additive group structure, $0 \ll_P x$ holds if and only if
$x \in \mathrm{int}(P)$. -/
lemma coneLl_zero_left {E : Type*} [TopologicalSpace E] [AddCommGroup E] {P : Set E} {x : E} :
    coneLl P 0 x ↔ x ∈ interior P := by simp

section InteriorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- Positive real scaling preserves the interior of a cone: if $x_0 \in \mathrm{int}(P)$ and
$c > 0$, then $c \cdot x_0 \in \mathrm{int}(P)$. -/
theorem smul_mem_interior_of_pos (hP : IsCone P) {x₀ : E} (hx₀ : x₀ ∈ interior P) {c : ℝ}
    (hc : 0 < c) : c • x₀ ∈ interior P := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  refine mem_interior.mpr
    ⟨ball (c • x₀) (c * r), fun y hy ↦ ?_, isOpen_ball, mem_ball_self (mul_pos hc hr)⟩
  have hy_ball : c⁻¹ • y ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have hsub : c⁻¹ • y - x₀ = c⁻¹ • (y - c • x₀) := by rw [smul_sub, inv_smul_smul₀ hc.ne']
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact (inv_mul_lt_iff₀ hc).mpr hy
  simpa only [smul_inv_smul₀ hc.ne'] using hP.smul_mem hc.le (interior_subset (hball hy_ball))

/-- Positive scalar multiplication preserves the strict interior cone relation `coneLl P`. -/
theorem IsCone.coneLl_smul_of_pos (hP : IsCone P) {c : ℝ} (hc : 0 < c) {x y : E}
    (hxy : coneLl P x y) : coneLl P (c • x) (c • y) := by
  rw [coneLl_iff, ← smul_sub]; exact smul_mem_interior_of_pos hP hxy hc

/-- Adding a cone element on the left to an interior point stays in the interior of the cone. -/
theorem add_mem_interior_of_mem_left (hP : IsCone P) {x₀ y₀ : E} (hx₀ : x₀ ∈ P)
    (hy₀ : y₀ ∈ interior P) : x₀ + y₀ ∈ interior P := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  refine mem_interior.mpr ⟨ball (x₀ + y₀) r, fun z hz ↦ ?_, isOpen_ball, mem_ball_self hr⟩
  have hz_ball : z - x₀ ∈ ball y₀ r := by
    rw [mem_ball, dist_eq_norm] at hz ⊢; rwa [sub_sub z x₀ y₀]
  simpa only [add_sub_cancel] using hP.add_mem hx₀ (interior_subset (hball hz_ball))

/-- Adding a cone element on the right to an interior point stays in the interior of the cone. -/
theorem add_mem_interior_of_mem_right (hP : IsCone P) {x₀ y₀ : E} (hx₀ : x₀ ∈ interior P)
    (hy₀ : y₀ ∈ P) : x₀ + y₀ ∈ interior P :=
  add_comm y₀ x₀ ▸ add_mem_interior_of_mem_left hP hy₀ hx₀

/-- The interior of a cone is closed under vector addition. -/
theorem add_mem_interior (hP : IsCone P) {x₀ y₀ : E} (hx₀ : x₀ ∈ interior P)
    (hy₀ : y₀ ∈ interior P) : x₀ + y₀ ∈ interior P :=
  add_mem_interior_of_mem_left hP (interior_subset hx₀) hy₀

/-- Mixed transitivity of `coneLe` followed by `coneLl`. -/
theorem IsCone.coneLl_of_coneLe_of_coneLl (hP : IsCone P) {x y z : E} (hxy : coneLe P x y)
    (hyz : coneLl P y z) : coneLl P x z := by
  rw [coneLl_iff, show z - x = (y - x) + (z - y) by abel]
  exact add_mem_interior_of_mem_left hP hxy hyz

/-- Mixed transitivity of `coneLl` followed by `coneLe`. -/
theorem IsCone.coneLl_of_coneLl_of_coneLe (hP : IsCone P) {x y z : E} (hxy : coneLl P x y)
    (hyz : coneLe P y z) : coneLl P x z := by
  rw [coneLl_iff, show z - x = (y - x) + (z - y) by abel]
  exact add_mem_interior_of_mem_right hP hxy hyz

/-- Transitivity of the interior cone relation `coneLl P`. -/
theorem IsCone.coneLl_trans (hP : IsCone P) {x y z : E} (hxy : coneLl P x y)
    (hyz : coneLl P y z) : coneLl P x z :=
  hP.coneLl_of_coneLe_of_coneLl (coneLl_imp_coneLe hxy) hyz

/-- Addition compatibility of the interior cone relation `coneLl P`. -/
theorem IsCone.coneLl_add_add (hP : IsCone P) {x₁ y₁ x₂ y₂ : E} (h₁ : coneLl P x₁ y₁)
    (h₂ : coneLl P x₂ y₂) : coneLl P (x₁ + x₂) (y₁ + y₂) := by
  rw [coneLl_iff, add_sub_add_comm]; exact add_mem_interior hP h₁ h₂

/-- The origin never lies in the interior of a cone in a real normed space. -/
theorem IsCone.zero_notMem_interior (hP : IsCone P) : (0 : E) ∉ interior P := by
  intro h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  obtain ⟨v, _, hv⟩ := hP.exists_ne_zero
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (r / 2) / ‖v‖
  have ht_pos : 0 < t := div_pos (half_pos hr) hv_pos
  let w : E := t • v
  have hw_norm : ‖w‖ = r / 2 := by
    dsimp only [w, t]
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hv_pos.ne']
  have hw_mem : w ∈ P :=
    interior_subset (hball (by rw [mem_ball_zero_iff, hw_norm]; exact half_lt_self hr))
  have hnw_mem : -w ∈ P :=
    interior_subset (hball (by rw [mem_ball_zero_iff, norm_neg, hw_norm]; exact half_lt_self hr))
  rw [hP.eq_zero_of_neg_mem hw_mem hnw_mem, norm_zero] at hw_norm
  linarith

/-- Irreflexivity of the interior cone relation `coneLl P` for any cone `P`. -/
theorem IsCone.not_coneLl_self (hP : IsCone P) (x : E) : ¬ coneLl P x x := by
  rw [coneLl_iff, sub_self]; exact hP.zero_notMem_interior

/-- In a real normed space with a solid cone (`(interior P).Nonempty`), for any $k \in \mathbb{R}$
and $\varepsilon > 0$ there exists $c \in \mathrm{int}(P)$ satisfying $k \|c\| < \varepsilon$. -/
theorem exists_mem_interior_mul_norm_lt (hP : IsCone P) (hsolid : (interior P).Nonempty)
    {k ε : ℝ} (hε : 0 < ε) : ∃ c ∈ interior P, k * ‖c‖ < ε := by
  obtain ⟨c₀, hc₀⟩ := hsolid
  let M : ℝ := max k 1 * (‖c₀‖ + 1)
  have hM1 : 0 < max k 1 := lt_max_of_lt_right zero_lt_one
  have hM : 0 < M := mul_pos hM1 (by positivity)
  let t : ℝ := ε / (2 * M)
  have ht : 0 < t := div_pos hε (mul_pos zero_lt_two hM)
  refine ⟨t • c₀, smul_mem_interior_of_pos hP hc₀ ht, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  have hle1 : k * (t * ‖c₀‖) ≤ max k 1 * (t * ‖c₀‖) :=
    mul_le_mul_of_nonneg_right (le_max_left k 1) (mul_nonneg ht.le (norm_nonneg c₀))
  have hle2 : max k 1 * (t * ‖c₀‖) ≤ t * M := by
    dsimp only [M]
    calc max k 1 * (t * ‖c₀‖) = t * (max k 1 * ‖c₀‖) := by ring
      _ ≤ t * (max k 1 * (‖c₀‖ + 1)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hM1.le) ht.le
  have htM : t * M = ε / 2 := by dsimp only [t]; field_simp [hM.ne']
  linarith [half_lt_self hε]

end InteriorAlgebra

/-- Every real seminormed vector space is a connected topological space. -/
theorem connectedSpace_normedSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConnectedSpace E := inferInstance

section Perturbation

variable {E : Type*} [SeminormedAddCommGroup E] {P : Set E}

/-- If $0 \ll_P c$, there exists $\delta > 0$ such that $\|x\| < \delta$ implies
$c - x \in \mathrm{int}(P)$. -/
theorem exists_norm_lt_imp_sub_mem_interior {c : E} (hc : coneLl P 0 c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ < δ → c - x ∈ interior P := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c (coneLl_zero_left.mp hc)
  refine ⟨δ, hδ, fun x hx ↦ hball ?_⟩
  rwa [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]

/-- If $w_n \to 0$ in norm and $0 \ll_P c$, then eventually $w_n \ll_P c$. -/
theorem eventually_coneLl_of_tendsto_zero {w : ℕ → E} {c : E}
    (hw : Tendsto w atTop (𝓝 (0 : E))) (hc : coneLl P 0 c) :
    ∃ N : ℕ, ∀ n ≥ N, coneLl P (w n) c := by
  obtain ⟨δ, hδ, hsub⟩ := exists_norm_lt_imp_sub_mem_interior hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw δ hδ
  exact ⟨N, fun n hn ↦ coneLl_iff.mpr (hsub (w n) (by simpa only [dist_zero_right] using hN n hn))⟩

end Perturbation

/-! ### Normal Cones and Symmetric Normality -/

section NormalCones

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A subset $P \subseteq E$ is *normal with constant $K$* if $K > 0$ and $0 \le_P x \le_P y$
implies $\|x\| \le K \|y\|$ for all $x, y \in E$. -/
@[expose]
def IsNormalConeWith (P : Set E) (K : ℝ) : Prop :=
  0 < K ∧ ∀ x y : E, coneLe P 0 x → coneLe P x y → ‖x‖ ≤ K * ‖y‖

lemma isNormalConeWith_def (P : Set E) (K : ℝ) :
    IsNormalConeWith P K = (0 < K ∧ ∀ x y : E, coneLe P 0 x → coneLe P x y → ‖x‖ ≤ K * ‖y‖) := rfl

@[grind =]
lemma isNormalConeWith_iff {P : Set E} {K : ℝ} :
    IsNormalConeWith P K ↔ 0 < K ∧ ∀ x y : E, coneLe P 0 x → coneLe P x y → ‖x‖ ≤ K * ‖y‖ := Iff.rfl

/-- Positivity of the normality constant $K$ in `IsNormalConeWith P K`. -/
lemma IsNormalConeWith.pos {P : Set E} {K : ℝ} (h : IsNormalConeWith P K) : 0 < K := h.1

/-- Norm bound $\|x\| \le K \|y\|$ from $0 \le_P x \le_P y$ under `IsNormalConeWith P K`. -/
lemma IsNormalConeWith.norm_le {P : Set E} {K : ℝ} (h : IsNormalConeWith P K) {x y : E}
    (hx : coneLe P 0 x) (hxy : coneLe P x y) : ‖x‖ ≤ K * ‖y‖ := h.2 x y hx hxy

/-- A subset $P \subseteq E$ is a *normal cone* if it satisfies `IsNormalConeWith P K` for some
constant $K > 0$. -/
@[expose]
def IsNormalCone (P : Set E) : Prop := ∃ K : ℝ, IsNormalConeWith P K

lemma isNormalCone_def (P : Set E) : IsNormalCone P = (∃ K : ℝ, IsNormalConeWith P K) := rfl

@[grind =]
lemma isNormalCone_iff {P : Set E} : IsNormalCone P ↔ ∃ K : ℝ, IsNormalConeWith P K := Iff.rfl

/-- Symmetric order-interval normality condition: whenever $p \le_P c$, $-p \le_P c$, and
$c \in P$, one has $\|p\| \le k \|c\|$. -/
@[expose]
def IsSymmetricNormalWith (P : Set E) (k : ℝ) : Prop :=
  ∀ p c : E, coneLe P p c → coneLe P (-p) c → c ∈ P → ‖p‖ ≤ k * ‖c‖

lemma isSymmetricNormalWith_def (P : Set E) (k : ℝ) :
    IsSymmetricNormalWith P k =
      (∀ p c : E, coneLe P p c → coneLe P (-p) c → c ∈ P → ‖p‖ ≤ k * ‖c‖) := rfl

@[grind =]
lemma isSymmetricNormalWith_iff {P : Set E} {k : ℝ} :
    IsSymmetricNormalWith P k ↔
      ∀ p c : E, coneLe P p c → coneLe P (-p) c → c ∈ P → ‖p‖ ≤ k * ‖c‖ := Iff.rfl

/-- Norm bound $\|p\| \le k \|c\|$ under `IsSymmetricNormalWith P k`. -/
lemma IsSymmetricNormalWith.norm_le {P : Set E} {k : ℝ} (h : IsSymmetricNormalWith P k)
    {p c : E} (hpc : coneLe P p c) (hnpc : coneLe P (-p) c) (hc : c ∈ P) : ‖p‖ ≤ k * ‖c‖ :=
  h p c hpc hnpc hc

end NormalCones

/-- For a cone $P$ in a real normed space $E$, `PaperLib.ConeMetric.IsNormalCone P` agrees with
`_root_.IsNormalCone` with respect to `hP.toPartialOrder`. -/
theorem IsCone.isNormalCone_iff_ordered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) :
    IsNormalCone P ↔ @_root_.IsNormalCone E _ hP.toPartialOrder.toPreorder := by
  rw [isNormalCone_iff, @_root_.isNormalCone_iff E _ hP.toPartialOrder.toPreorder]
  exact exists_congr fun _ ↦ isNormalConeWith_iff

/-- The standard cone $[0, \infty) \subseteq \mathbb{R}$ is normal with constant $1$. -/
theorem isNormalConeWith_Ici : IsNormalConeWith (Set.Ici (0 : ℝ)) 1 := by
  refine ⟨zero_lt_one, fun x y hx hxy ↦ ?_⟩
  rw [coneLe_iff, sub_zero, Set.mem_Ici] at hx
  rw [coneLe_iff, Set.mem_Ici, sub_nonneg] at hxy
  rwa [one_mul, Real.norm_of_nonneg hx, Real.norm_of_nonneg (hx.trans hxy)]

/-- The standard cone $[0, \infty) \subseteq \mathbb{R}$ is a normal cone. -/
theorem isNormalCone_Ici : IsNormalCone (Set.Ici (0 : ℝ)) := ⟨1, isNormalConeWith_Ici⟩

/-- The standard cone $[0, \infty) \subseteq \mathbb{R}$ satisfies `IsSymmetricNormalWith` with
constant $1$. -/
theorem isSymmetricNormalWith_Ici : IsSymmetricNormalWith (Set.Ici (0 : ℝ)) 1 := by
  intro p c hpc hnpc hc
  rw [coneLe_iff, Set.mem_Ici, sub_nonneg] at hpc hnpc
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg hc]
  exact abs_le.mpr ⟨by linarith, hpc⟩

/-! ### Cone Metric Spaces, Convergence, Cauchy Sequences, and Completeness -/

section ConeMetricAxioms

variable {X E : Type*} [AddCommGroup E]

/-- A mapping $d : X \times X \to E$ is a *cone metric* with respect to $P \subseteq E$ if
$0 \le_P d(x, y)$, $d(x, y) = 0 \iff x = y$, $d(x, y) = d(y, x)$, and
$d(x, y) \le_P d(x, z) + d(z, y)$ for all $x, y, z \in X$. -/
@[expose]
def IsConeMetric (P : Set E) (d : X → X → E) : Prop :=
  (∀ x y, coneLe P 0 (d x y)) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, coneLe P (d x y) (d x z + d z y)

lemma isConeMetric_def (P : Set E) (d : X → X → E) :
    IsConeMetric P d = ((∀ x y, coneLe P 0 (d x y)) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧ ∀ x y z, coneLe P (d x y) (d x z + d z y)) := rfl

@[grind =]
lemma isConeMetric_iff {P : Set E} {d : X → X → E} :
    IsConeMetric P d ↔ (∀ x y, coneLe P 0 (d x y)) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧ ∀ x y z, coneLe P (d x y) (d x z + d z y) := Iff.rfl

/-- Cone nonnegativity $0 \le_P d(x, y)$ of a cone metric. -/
lemma IsConeMetric.coneLe_zero {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) (x y : X) :
    coneLe P 0 (d x y) := hd.1 x y

/-- Every distance value $d(x, y)$ of a cone metric belongs to $P$. -/
lemma IsConeMetric.mem_cone {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) (x y : X) :
    d x y ∈ P := coneLe_zero_left.mp (hd.coneLe_zero x y)

/-- A cone metric vanishes if and only if its arguments are equal. -/
lemma IsConeMetric.eq_zero_iff {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2.1 x y

/-- Self-distance vanishes in any cone metric space. -/
lemma IsConeMetric.self {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) (x : X) :
    d x x = 0 := hd.eq_zero_iff.mpr rfl

/-- Symmetry of a cone metric. -/
lemma IsConeMetric.symm {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) (x y : X) :
    d x y = d y x := hd.2.2.1 x y

/-- Triangle inequality $d(x, y) \le_P d(x, z) + d(z, y)$ of a cone metric. -/
lemma IsConeMetric.triangle {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) (x y z : X) :
    coneLe P (d x y) (d x z + d z y) := hd.2.2.2 x y z

/-- Distinct points in a cone metric space satisfy $0 <_P d(x, y)$. -/
lemma IsConeMetric.coneLt_of_ne {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) {x y : X}
    (hxy : x ≠ y) : coneLt P 0 (d x y) :=
  ⟨hd.coneLe_zero x y, Ne.symm (mt hd.eq_zero_iff.mp hxy)⟩

end ConeMetricAxioms

/-- Four-point difference inequality in a cone metric space:
$d(x_1, y_1) - d(x_2, y_2) \le_P d(x_1, x_2) + d(y_1, y_2)$. -/
theorem IsConeMetric.sub_coneLe_add {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {d : X → X → E} (hP : IsCone P) (hd : IsConeMetric P d) (x₁ y₁ x₂ y₂ : X) :
    coneLe P (d x₁ y₁ - d x₂ y₂) (d x₁ x₂ + d y₁ y₂) := by
  have h1 : (d x₁ x₂ + d x₂ y₁) - d x₁ y₁ ∈ P := hd.triangle x₁ y₁ x₂
  have h2 : (d x₂ y₂ + d y₁ y₂) - d x₂ y₁ ∈ P := by
    have htri := hd.triangle x₂ y₁ y₂; rwa [coneLe_iff, hd.symm y₂ y₁] at htri
  rw [coneLe_iff, show (d x₁ x₂ + d y₁ y₂) - (d x₁ y₁ - d x₂ y₂) =
      ((d x₁ x₂ + d x₂ y₁) - d x₁ y₁) + ((d x₂ y₂ + d y₁ y₂) - d x₂ y₁) by abel]
  exact hP.add_mem h1 h2

section ConeSequences

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E]

/-- A sequence $u : \mathbb{N} \to X$ in $(X, d)$ *converges* to $x \in X$ with respect to $P$ if
for every $c \in E$ with $0 \ll_P c$ there exists $k \in \mathbb{N}$ such that
$d(u_n, x) \ll_P c$ for all $n > k$. -/
@[expose]
def ConvergesTo (P : Set E) (d : X → X → E) (u : ℕ → X) (x : X) : Prop :=
  ∀ c : E, coneLl P 0 c → ∃ k : ℕ, ∀ n > k, coneLl P (d (u n) x) c

lemma convergesTo_def (P : Set E) (d : X → X → E) (u : ℕ → X) (x : X) :
    ConvergesTo P d u x = (∀ c : E, coneLl P 0 c → ∃ k : ℕ, ∀ n > k, coneLl P (d (u n) x) c) := rfl

@[grind =]
lemma convergesTo_iff {P : Set E} {d : X → X → E} {u : ℕ → X} {x : X} :
    ConvergesTo P d u x ↔ ∀ c : E, coneLl P 0 c → ∃ k : ℕ, ∀ n > k, coneLl P (d (u n) x) c :=
  Iff.rfl

/-- Non-strict index threshold characterization (`∀ n ≥ k`) of `PaperLib.ConeMetric.ConvergesTo`. -/
theorem convergesTo_iff_ge {P : Set E} {d : X → X → E} {u : ℕ → X} {x : X} :
    ConvergesTo P d u x ↔ ∀ c : E, coneLl P 0 c → ∃ k : ℕ, ∀ n ≥ k, coneLl P (d (u n) x) c :=
  ⟨fun h c hc ↦ (h c hc).imp' (fun k ↦ k + 1) fun _ hk n hn ↦ hk n (Nat.lt_of_succ_le hn),
    fun h c hc ↦ (h c hc).imp fun _ hk n hn ↦ hk n hn.le⟩

/-- Every constant sequence converges to its constant value in a cone metric space. -/
theorem convergesTo_const {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) (x : X) :
    ConvergesTo P d (fun _ ↦ x) x :=
  fun _ hc ↦ ⟨0, fun _ _ ↦ by simpa only [hd.self x] using hc⟩

/-- A sequence $u : \mathbb{N} \to X$ in $(X, d)$ is *Cauchy* with respect to $P$ if for every
$\varepsilon \in E$ with $0 \ll_P \varepsilon$ there exists $m \in \mathbb{N}$ such that
$d(u_i, u_j) \ll_P \varepsilon$ for all $i \ge m$ and $j \ge m$. -/
@[expose]
def IsCauchySeq (P : Set E) (d : X → X → E) (u : ℕ → X) : Prop :=
  ∀ ε : E, coneLl P 0 ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, coneLl P (d (u i) (u j)) ε

lemma isCauchySeq_def (P : Set E) (d : X → X → E) (u : ℕ → X) :
    IsCauchySeq P d u =
      (∀ ε : E, coneLl P 0 ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, coneLl P (d (u i) (u j)) ε) := rfl

@[grind =]
lemma isCauchySeq_iff {P : Set E} {d : X → X → E} {u : ℕ → X} :
    IsCauchySeq P d u ↔
      ∀ ε : E, coneLl P 0 ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, coneLl P (d (u i) (u j)) ε := Iff.rfl

/-- Every constant sequence in a cone metric space is Cauchy. -/
theorem isCauchySeq_const {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) (x : X) :
    IsCauchySeq P d (fun _ ↦ x) :=
  fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa only [hd.self x] using hε⟩

/-- A sequence $u : \mathbb{N} \to X$ in $(X, d)$ is *bounded* with respect to $P$ if there exists
$g \in \mathrm{int}(P)$ such that $d(u_m, u_n) \ll_P g$ for all $m, n \in \mathbb{N}$. -/
@[expose]
def IsBoundedSeq (P : Set E) (d : X → X → E) (u : ℕ → X) : Prop :=
  ∃ g ∈ interior P, ∀ m n : ℕ, coneLl P (d (u m) (u n)) g

lemma isBoundedSeq_def (P : Set E) (d : X → X → E) (u : ℕ → X) :
    IsBoundedSeq P d u = (∃ g ∈ interior P, ∀ m n : ℕ, coneLl P (d (u m) (u n)) g) := rfl

@[grind =]
lemma isBoundedSeq_iff {P : Set E} {d : X → X → E} {u : ℕ → X} :
    IsBoundedSeq P d u ↔ ∃ g ∈ interior P, ∀ m n : ℕ, coneLl P (d (u m) (u n)) g := Iff.rfl

/-- Over a cone with nonempty interior, every constant sequence in a cone metric space is
bounded. -/
theorem isBoundedSeq_const {P : Set E} {d : X → X → E} (hsolid : (interior P).Nonempty)
    (hd : IsConeMetric P d) (x : X) : IsBoundedSeq P d (fun _ ↦ x) :=
  let ⟨g, hg⟩ := hsolid
  ⟨g, hg, fun _ _ ↦ by simpa only [hd.self x] using coneLl_zero_left.mpr hg⟩

/-- A cone metric space $(X, d)$ is *complete* with respect to $P$ if every Cauchy sequence
converges to some point in $X$. -/
@[expose]
def IsComplete (P : Set E) (d : X → X → E) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq P d u → ∃ x : X, ConvergesTo P d u x

lemma isComplete_def (P : Set E) (d : X → X → E) :
    IsComplete P d = (∀ u : ℕ → X, IsCauchySeq P d u → ∃ x : X, ConvergesTo P d u x) := rfl

@[grind =]
lemma isComplete_iff {P : Set E} {d : X → X → E} :
    IsComplete P d ↔ ∀ u : ℕ → X, IsCauchySeq P d u → ∃ x : X, ConvergesTo P d u x := Iff.rfl

end ConeSequences

section NormedConeMetricTheory

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : X → X → E}

/-- Over a solid normal cone, if $u_n$ converges to $x$ in $(X, d)$, then $d(u_n, x) \to 0$ in the
norm topology of $E$. -/
theorem tendsto_dist_zero_of_convergesTo (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : IsConeMetric P d) {k : ℝ} (hnorm : IsNormalConeWith P k) {u : ℕ → X} {x : X}
    (hu : ConvergesTo P d u x) : Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c, hc, hkc⟩ := exists_mem_interior_mul_norm_lt hP hsolid (k := k) hε
  obtain ⟨N, hN⟩ := convergesTo_iff_ge.mp hu c (coneLl_zero_left.mpr hc)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  exact (hnorm.norm_le (hd.coneLe_zero (u n) x) (coneLl_imp_coneLe (hN n hn))).trans_lt hkc

/-- Over a solid normal cone, limits of convergent sequences in a cone metric space are unique. -/
theorem convergesTo_unique (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hnorm : IsNormalCone P) (hd : IsConeMetric P d) {u : ℕ → X} {x y : X}
    (hx : ConvergesTo P d u x) (hy : ConvergesTo P d u y) : x = y := by
  obtain ⟨K, hK⟩ := hnorm
  have htx := tendsto_dist_zero_of_convergesTo hP hsolid hd hK hx
  have hty := tendsto_dist_zero_of_convergesTo hP hsolid hd hK hy
  have hsum : Tendsto (fun n ↦ K * ‖d (u n) x + d (u n) y‖) atTop (𝓝 0) := by
    simpa using ((htx.add hty).norm.const_mul K)
  have hbound : ∀ n : ℕ, ‖d x y‖ ≤ K * ‖d (u n) x + d (u n) y‖ := fun n ↦ by
    have htri := hd.triangle x y (u n); rw [hd.symm x (u n)] at htri
    exact hK.norm_le (hd.coneLe_zero x y) htri
  exact hd.eq_zero_iff.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall hbound)))

/-- Every convergent sequence in a cone metric space over a cone in a real normed space is
Cauchy. -/
theorem isCauchySeq_of_convergesTo (hP : IsCone P) (hd : IsConeMetric P d) {u : ℕ → X} {x : X}
    (hu : ConvergesTo P d u x) : IsCauchySeq P d u := by
  intro ε hε
  have hhalf : coneLl P 0 ((1 / 2 : ℝ) • ε) :=
    coneLl_zero_left.mpr (smul_mem_interior_of_pos hP (coneLl_zero_left.mp hε) (by positivity))
  obtain ⟨m, hm⟩ := convergesTo_iff_ge.mp hu ((1 / 2 : ℝ) • ε) hhalf
  refine ⟨m, fun i hi j hj ↦ ?_⟩
  have htri := hd.triangle (u i) (u j) x; rw [hd.symm x (u j)] at htri
  have hadd := hP.coneLl_add_add (hm i hi) (hm j hj)
  rw [show (1 / 2 : ℝ) • ε + (1 / 2 : ℝ) • ε = ε by rw [← add_smul]; norm_num] at hadd
  exact hP.coneLl_of_coneLe_of_coneLl htri hadd

end NormedConeMetricTheory

/-! ### Metric-Space Specialization over $(\mathbb{R}, [0, \infty))$ -/

/-- The interior of the standard cone $[0, \infty) \subseteq \mathbb{R}$ is $(0, \infty)$. -/
theorem interior_Ici_zero : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici

/-- Over $[0, \infty) \subseteq \mathbb{R}$, the interior relation $a \ll b$ coincides with the
strict inequality $a < b$. -/
theorem coneLl_Ici_iff {a b : ℝ} : coneLl (Set.Ici (0 : ℝ)) a b ↔ a < b := by
  rw [coneLl_iff, interior_Ici_zero, Set.mem_Ioi, sub_pos]

section MetricSpecialization

variable {X : Type*} [MetricSpace X]

/-- Every classical metric space $(X, \mathrm{dist})$ is a cone metric space over
$(\mathbb{R}, [0, \infty))$. -/
theorem isConeMetric_dist : IsConeMetric (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) := by
  refine ⟨fun x y ↦ ?_, fun _ _ ↦ dist_eq_zero, dist_comm, fun x y z ↦ ?_⟩
  · simp [dist_nonneg]
  · simp [sub_nonneg, dist_triangle x z y]

/-- Over $(\mathbb{R}, [0, \infty))$, cone convergence for $\mathrm{dist}$ coincides with standard
topological convergence. -/
theorem convergesTo_dist_iff {u : ℕ → X} {x : X} :
    ConvergesTo (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [convergesTo_iff_ge, Metric.tendsto_atTop]
  exact ⟨fun h ε hε ↦ (h ε (coneLl_Ici_iff.mpr hε)).imp fun _ hN n hn ↦ coneLl_Ici_iff.mp (hN n hn),
    fun h c hc ↦ (h c (coneLl_Ici_iff.mp hc)).imp fun _ hN n hn ↦ coneLl_Ici_iff.mpr (hN n hn)⟩

/-- Over $(\mathbb{R}, [0, \infty))$, cone Cauchyness for $\mathrm{dist}$ coincides with
`CauchySeq`. -/
theorem isCauchySeq_dist_iff {u : ℕ → X} :
    IsCauchySeq (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) u ↔ CauchySeq u := by
  rw [isCauchySeq_iff, Metric.cauchySeq_iff]
  exact ⟨fun h ε hε ↦
      (h ε (coneLl_Ici_iff.mpr hε)).imp fun _ hN i hi j hj ↦ coneLl_Ici_iff.mp (hN i hi j hj),
    fun h ε hε ↦
      (h ε (coneLl_Ici_iff.mp hε)).imp fun _ hN i hi j hj ↦ coneLl_Ici_iff.mpr (hN i hi j hj)⟩

/-- Over $(\mathbb{R}, [0, \infty))$, cone completeness for $\mathrm{dist}$ coincides with
`CompleteSpace X`. -/
theorem isComplete_dist_iff :
    IsComplete (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) ↔ CompleteSpace X := by
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨x, hx⟩ := h u (isCauchySeq_dist_iff.mpr hu)
    exact ⟨x, convergesTo_dist_iff.mp hx⟩
  · intro h u hu
    have : CompleteSpace X := h
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (isCauchySeq_dist_iff.mp hu)
    exact ⟨x, convergesTo_dist_iff.mpr hx⟩

end MetricSpecialization

end PaperLib.ConeMetric

namespace PaperLib.NormedRough

/-! ### Phu Rough Convergence and Rough Cauchy Sequences in Seminormed Groups -/

section RoughSequences

variable {X : Type*} [SeminormedAddCommGroup X]

/-- A sequence $u : \mathbb{N} \to X$ in a seminormed additive commutative group is
*$r$-convergent* to $x \in X$ (Phu rough convergence) if for every $\varepsilon > 0$ there exists
$k \in \mathbb{N}$ such that $\|u_n - x\| < r + \varepsilon$ for all $n \ge k$. -/
@[expose]
def RoughConvergesTo (r : ℝ) (u : ℕ → X) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k, ‖u n - x‖ < r + ε

lemma roughConvergesTo_def (r : ℝ) (u : ℕ → X) (x : X) :
    RoughConvergesTo r u x = (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k, ‖u n - x‖ < r + ε) := rfl

@[grind =]
lemma roughConvergesTo_iff {r : ℝ} {u : ℕ → X} {x : X} :
    RoughConvergesTo r u x ↔ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k, ‖u n - x‖ < r + ε := Iff.rfl

/-- At roughness radius $r = 0$, `RoughConvergesTo 0 u x` coincides with norm convergence
`Tendsto u atTop (𝓝 x)`. -/
theorem roughConvergesTo_zero_iff {u : ℕ → X} {x : X} :
    RoughConvergesTo 0 u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [roughConvergesTo_iff, Metric.tendsto_atTop]; simp only [zero_add, dist_eq_norm]

/-- Every constant sequence is $r$-convergent to its constant value for any $r \ge 0$. -/
theorem roughConvergesTo_const {r : ℝ} (hr : 0 ≤ r) (x : X) :
    RoughConvergesTo r (fun _ ↦ x) x :=
  fun _ hε ↦ ⟨0, fun _ _ ↦ by rw [sub_self, norm_zero]; exact add_pos_of_nonneg_of_pos hr hε⟩

/-- Monotonicity of rough convergence in the roughness radius: if $u$ is $r_1$-convergent to $x$
and $r_1 \le r_2$, then $u$ is $r_2$-convergent to $x$. -/
theorem RoughConvergesTo.mono {r₁ r₂ : ℝ} {u : ℕ → X} {x : X} (h : RoughConvergesTo r₁ u x)
    (hr : r₁ ≤ r₂) : RoughConvergesTo r₂ u x :=
  fun ε hε ↦ (h ε hε).imp fun _ hk n hn ↦ (hk n hn).trans_le (add_le_add hr le_rfl)

/-- A sequence $u : \mathbb{N} \to X$ is *$r$-convergent* if there exists some $r$-limit $x \in X$
satisfying `RoughConvergesTo r u x`. -/
@[expose]
def IsRoughConvergent (r : ℝ) (u : ℕ → X) : Prop := ∃ x : X, RoughConvergesTo r u x

lemma isRoughConvergent_def (r : ℝ) (u : ℕ → X) :
    IsRoughConvergent r u = (∃ x : X, RoughConvergesTo r u x) := rfl

@[grind =]
lemma isRoughConvergent_iff {r : ℝ} {u : ℕ → X} :
    IsRoughConvergent r u ↔ ∃ x : X, RoughConvergesTo r u x := Iff.rfl

/-- Monotonicity of `IsRoughConvergent` in the roughness radius. -/
theorem IsRoughConvergent.mono {r₁ r₂ : ℝ} {u : ℕ → X} (h : IsRoughConvergent r₁ u)
    (hr : r₁ ≤ r₂) : IsRoughConvergent r₂ u :=
  h.imp fun _ hx ↦ hx.mono hr

/-- A sequence $u : \mathbb{N} \to X$ in a seminormed additive commutative group is *$r$-Cauchy*
if for every $\varepsilon > 0$ there exists $m \in \mathbb{N}$ such that
$\|u_i - u_j\| < r + \varepsilon$ for all $i \ge m$ and $j \ge m$. -/
@[expose]
def IsRoughCauchySeq (r : ℝ) (u : ℕ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, ‖u i - u j‖ < r + ε

lemma isRoughCauchySeq_def (r : ℝ) (u : ℕ → X) :
    IsRoughCauchySeq r u = (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, ‖u i - u j‖ < r + ε) := rfl

@[grind =]
lemma isRoughCauchySeq_iff {r : ℝ} {u : ℕ → X} :
    IsRoughCauchySeq r u ↔ ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, ‖u i - u j‖ < r + ε :=
  Iff.rfl

/-- At roughness radius $r = 0$, `IsRoughCauchySeq 0 u` coincides with `CauchySeq u`. -/
theorem isRoughCauchySeq_zero_iff {u : ℕ → X} :
    IsRoughCauchySeq 0 u ↔ CauchySeq u := by
  rw [isRoughCauchySeq_iff, Metric.cauchySeq_iff]; simp only [zero_add, dist_eq_norm]

/-- Every constant sequence is $r$-Cauchy for any $r \ge 0$. -/
theorem isRoughCauchySeq_const {r : ℝ} (hr : 0 ≤ r) (x : X) :
    IsRoughCauchySeq r (fun _ ↦ x) :=
  fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by rw [sub_self, norm_zero]; exact add_pos_of_nonneg_of_pos hr hε⟩

/-- Monotonicity of `IsRoughCauchySeq` in the roughness radius. -/
theorem IsRoughCauchySeq.mono {r₁ r₂ : ℝ} {u : ℕ → X} (h : IsRoughCauchySeq r₁ u)
    (hr : r₁ ≤ r₂) : IsRoughCauchySeq r₂ u :=
  fun ε hε ↦ (h ε hε).imp fun _ hm i hi j hj ↦ (hm i hi j hj).trans_le (add_le_add hr le_rfl)

/-- Every $(r / 2)$-convergent sequence in a seminormed additive commutative group is $r$-Cauchy. -/
theorem isRoughCauchySeq_of_half_isRoughConvergent {r : ℝ} {u : ℕ → X}
    (h : IsRoughConvergent (r / 2) u) : IsRoughCauchySeq r u := by
  obtain ⟨x, hx⟩ := h
  intro ε hε
  obtain ⟨m, hm⟩ := hx (ε / 2) (half_pos hε)
  refine ⟨m, fun i hi j hj ↦ ?_⟩
  calc ‖u i - u j‖ = ‖(u i - x) - (u j - x)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖u i - x‖ + ‖u j - x‖ := norm_sub_le _ _
    _ < (r / 2 + ε / 2) + (r / 2 + ε / 2) := add_lt_add (hm i hi) (hm j hj)
    _ = r + ε := by ring

/-- Any sequence uniformly bounded in norm by $M$ is $(2 M)$-Cauchy. -/
theorem isRoughCauchySeq_two_mul_of_norm_le {u : ℕ → X} {M : ℝ}
    (hu : ∀ n : ℕ, ‖u n‖ ≤ M) : IsRoughCauchySeq (2 * M) u := fun ε hε ↦
  ⟨0, fun i _ j _ ↦ ((norm_sub_le _ _).trans (add_le_add (hu i) (hu j))).trans_lt
    (by rw [two_mul]; exact lt_add_of_pos_right _ hε)⟩

/-- Every norm-bounded sequence in a seminormed additive commutative group is $r$-Cauchy for some
nonnegative roughness radius $r \ge 0$. -/
theorem exists_isRoughCauchySeq_of_norm_le {u : ℕ → X} {M : ℝ}
    (hu : ∀ n : ℕ, ‖u n‖ ≤ M) : ∃ r : ℝ, 0 ≤ r ∧ IsRoughCauchySeq r u :=
  ⟨2 * M, mul_nonneg zero_le_two ((norm_nonneg (u 0)).trans (hu 0)),
    isRoughCauchySeq_two_mul_of_norm_le hu⟩

end RoughSequences

/-! ### Sharp Alternating Benchmarks on $\mathbb{R}$ -/

/-- The alternating sequence $n \mapsto (-1)^n$ in $\mathbb{R}$ is $1$-convergent to $0$. -/
theorem roughConvergesTo_neg_one_pow : RoughConvergesTo 1 (fun n : ℕ ↦ (-1 : ℝ) ^ n) 0 :=
  fun _ hε ↦ ⟨0, fun n _ ↦ by
    rw [sub_zero, norm_pow, norm_neg, norm_one, one_pow]; exact lt_add_of_pos_right 1 hε⟩

/-- The alternating sequence $n \mapsto (-1)^n$ in $\mathbb{R}$ is $2$-Cauchy. -/
theorem isRoughCauchySeq_two_neg_one_pow : IsRoughCauchySeq 2 (fun n : ℕ ↦ (-1 : ℝ) ^ n) :=
  isRoughCauchySeq_of_half_isRoughConvergent
    ⟨0, by norm_num only; exact roughConvergesTo_neg_one_pow⟩

/-- Sharpness threshold: the alternating sequence $n \mapsto (-1)^n$ in $\mathbb{R}$ is not
$r$-Cauchy for any $r < 2$. -/
theorem not_isRoughCauchySeq_of_lt_two_neg_one_pow {r : ℝ} (hr : r < 2) :
    ¬ IsRoughCauchySeq r (fun n : ℕ ↦ (-1 : ℝ) ^ n) := by
  intro h
  obtain ⟨m, hm⟩ := h ((2 - r) / 2) (by linarith)
  have hlt := hm (2 * m) (by omega) (2 * m + 1) (by omega)
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven, mul_neg_one]
  dsimp only at hlt
  rw [heven, hodd] at hlt
  norm_num [Real.norm_eq_abs] at hlt
  linarith

/-- Negative benchmark: the alternating sequence $n \mapsto (-1)^n$ in $\mathbb{R}$ is not
$0$-Cauchy (i.e., not a classical Cauchy sequence). -/
theorem not_isRoughCauchySeq_zero_neg_one_pow :
    ¬ IsRoughCauchySeq 0 (fun n : ℕ ↦ (-1 : ℝ) ^ n) :=
  not_isRoughCauchySeq_of_lt_two_neg_one_pow zero_lt_two

end PaperLib.NormedRough
