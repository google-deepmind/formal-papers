module

public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Convex.Topology

/-!
# Centered Zonotopes, Constrained Zonotopes, and Generalized Intersections

This module develops the representation and set-theoretic calculus of centered zonotopes
$\langle c, G \rangle$ and constrained zonotopes $\langle c, G, A, b \rangle$ in finite-dimensional
Euclidean spaces `EuclideanSpace ℝ ι` under standard Lean axioms (Scott, Raimondo, Marseglia, and
Braatz, *Automatica* 65 (2016), 126–136):

- **Unit boxes, $\ell_\infty$ hypercubes, and generalized intersections** (`Convex.unitBox`,
  `Convex.hypercubeSet`, `Convex.genInter`): the $[-1, 1]^\xi$ parameter cube, $\ell_\infty$
  hypercubes $\mathcal{H}(c, \Delta) = \{ x \in \mathbb{R}^\iota \mid \forall i,\, |x_i - c_i| \le
  \Delta \}$, Euclidean norm bounds $\|x - c\|_2 \le \sqrt{|\iota|}\,\Delta$, and generalized
  intersections $S \cap_M T = \{ x \in S \mid M x \in T \}$.
- **Centered zonotopes** (`Convex.CenteredZonotope`, `Convex.CenteredZonotope.toSet`):
  affine images $\{ c + G \beta \mid \beta \in [-1, 1]^\xi \}$, compactness, convexity, central
  symmetry around $c$, affine bridge `Convex.CenteredZonotope.toSet_eq_translate_zonotope` to
  `Convex.zonotope`, hypercube representation $\langle c, \Delta I_\iota \rangle = \mathcal{H}(c,
  \Delta)$, linear maps, translations, negation, Minkowski sums, and Cartesian products.
- **Constrained zonotopes** (`Convex.ConstrainedZonotope`, `Convex.ConstrainedZonotope.toSet`):
  linearly constrained affine images $\{ c + G \beta \mid \beta \in [-1, 1]^\xi,\, A \beta = b \}$,
  canonical embedding of centered zonotopes, compactness, convexity, linear maps, Minkowski sums,
  and the exact block-matrix formula `Convex.ConstrainedZonotope.toSet_genInter` for generalized
  intersections $Z \cap_M Y$.
- **$\ell_\infty$ radius and Euclidean separation** (`Convex.setRadius`,
  `Convex.CenteredZonotope.radius`, `Convex.ConstrainedZonotope.radius`,
  `Convex.disjoint_of_center_dist_gt_sqrt_mul_radius_add`): supremum-norm radius around a reference
  center, exact row-$\ell_1$ formula $\mathrm{rad}\langle c, G \rangle = \sup_i \sum_j |G_{i,j}|$,
  minimal enclosing hypercube characterization, $\|c - p\|_2 \le \sqrt{|\iota|}\,\mathrm{rad}(Z)$,
  and sufficient Euclidean center-separation criterion for disjointness.

## Main declarations

- `Convex.unitBox`, `Convex.hypercubeSet`, `Convex.genInter`, `Convex.setRadius`
- `Convex.CenteredZonotope`, `Convex.CenteredZonotope.toSet`,
  `Convex.CenteredZonotope.toSet_eq_translate_zonotope`,
  `Convex.CenteredZonotope.hypercubeZonotope`, `Convex.CenteredZonotope.toSet_hypercubeZonotope`,
  `Convex.CenteredZonotope.map`, `Convex.CenteredZonotope.translate`,
  `Convex.CenteredZonotope.neg`, `Convex.CenteredZonotope.minkowskiSum`,
  `Convex.CenteredZonotope.prod`
- `Convex.ConstrainedZonotope`, `Convex.ConstrainedZonotope.toSet`,
  `Convex.CenteredZonotope.toConstrainedZonotope`,
  `Convex.CenteredZonotope.toSet_toConstrainedZonotope`,
  `Convex.ConstrainedZonotope.map`, `Convex.ConstrainedZonotope.minkowskiSum`,
  `Convex.ConstrainedZonotope.genInter`, `Convex.ConstrainedZonotope.toSet_genInter`
- `Convex.CenteredZonotope.radius`, `Convex.ConstrainedZonotope.radius`,
  `Convex.CenteredZonotope.radius_eq_rowL1Sup`,
  `Convex.CenteredZonotope.subset_hypercubeSet_iff`,
  `Convex.CenteredZonotope.subset_hypercubeSet_radius`,
  `Convex.CenteredZonotope.norm_sub_center_le_sqrt_mul_radius`,
  `Convex.ConstrainedZonotope.subset_hypercubeSet_radius`,
  `Convex.ConstrainedZonotope.norm_sub_center_le_sqrt_mul_radius`,
  `Convex.disjoint_of_center_dist_gt_sqrt_mul_radius_add`

## References

* M. Umar B. Niazi, Michelle S. Chong, Amr Alanwar, Karl H. Johansson, *Secure Set-based State
  Estimation for Safety-Critical Applications under Adversarial Attacks on Sensors*,
  arXiv:2309.05075 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Matrix Set Finset
open scoped Pointwise

namespace Convex

/-! ### Unit Boxes, $\ell_\infty$ Hypercubes, and Generalized Intersections -/

section BoxesAndIntersections

/-- The unit parameter box $[-1, 1]^\xi = \{ \beta : \xi \to \mathbb{R} \mid \forall j,\, |\beta_j|
\le 1 \}$. -/
def unitBox (ξ : Type*) : Set (ξ → ℝ) :=
  {β : ξ → ℝ | ∀ j : ξ, |β j| ≤ 1}

theorem unitBox_def (ξ : Type*) :
    unitBox ξ = {β : ξ → ℝ | ∀ j : ξ, |β j| ≤ 1} := by rfl

@[grind =]
theorem mem_unitBox_iff {ξ : Type*} {β : ξ → ℝ} :
    β ∈ unitBox ξ ↔ ∀ j : ξ, |β j| ≤ 1 := Iff.rfl

/-- Zero belongs to every unit box `unitBox ξ`. -/
theorem zero_mem_unitBox (ξ : Type*) : (0 : ξ → ℝ) ∈ unitBox ξ :=
  fun _ ↦ by simp

/-- Negation preserves membership in `unitBox ξ`. -/
theorem neg_mem_unitBox {ξ : Type*} {β : ξ → ℝ} (hβ : β ∈ unitBox ξ) :
    -β ∈ unitBox ξ :=
  fun j ↦ by simpa using hβ j

/-- `Sum.elim β₁ β₂` belongs to `unitBox (ξ₁ ⊕ ξ₂)` iff `β₁ ∈ unitBox ξ₁` and `β₂ ∈ unitBox ξ₂`. -/
theorem sumElim_mem_unitBox_iff {ξ₁ ξ₂ : Type*} {β₁ : ξ₁ → ℝ} {β₂ : ξ₂ → ℝ} :
    Sum.elim β₁ β₂ ∈ unitBox (ξ₁ ⊕ ξ₂) ↔ β₁ ∈ unitBox ξ₁ ∧ β₂ ∈ unitBox ξ₂ := by
  simp only [mem_unitBox_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- Every `unitBox ξ` equals `Set.pi Set.univ (fun _ ↦ Set.Icc (-1) 1)`. -/
theorem unitBox_eq_univ_pi_Icc (ξ : Type*) :
    unitBox ξ = Set.pi Set.univ (fun _ : ξ ↦ Set.Icc (-1 : ℝ) 1) := by
  ext β
  constructor
  · intro h j _
    exact abs_le.mp (h j)
  · intro h j
    exact abs_le.mpr (h j trivial)

/-- Every `unitBox ξ` is convex. -/
theorem convex_unitBox (ξ : Type*) : Convex ℝ (unitBox ξ) := by
  rw [unitBox_eq_univ_pi_Icc]
  exact convex_pi fun _ _ ↦ convex_Icc (-1) 1

/-- Every `unitBox ξ` is compact in the product topology (Tychonoff's theorem). -/
theorem isCompact_unitBox (ξ : Type*) : IsCompact (unitBox ξ) := by
  rw [unitBox_eq_univ_pi_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The $\ell_\infty$ hypercube $\mathcal{H}(c, \Delta) = \{ x \in \mathbb{R}^\iota \mid \forall i,
\, |x_i - c_i| \le \Delta \}$ in `EuclideanSpace ℝ ι`. -/
def hypercubeSet {ι : Type*} (c : EuclideanSpace ℝ ι) (Δ : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x : EuclideanSpace ℝ ι | ∀ i : ι, |x i - c i| ≤ Δ}

theorem hypercubeSet_def {ι : Type*} (c : EuclideanSpace ℝ ι) (Δ : ℝ) :
    hypercubeSet c Δ = {x : EuclideanSpace ℝ ι | ∀ i : ι, |x i - c i| ≤ Δ} := by rfl

@[grind =]
theorem mem_hypercubeSet_iff {ι : Type*} {c x : EuclideanSpace ℝ ι} {Δ : ℝ} :
    x ∈ hypercubeSet c Δ ↔ ∀ i : ι, |x i - c i| ≤ Δ := Iff.rfl

/-- The center `c` belongs to `hypercubeSet c Δ` whenever `0 ≤ Δ`. -/
theorem center_mem_hypercubeSet {ι : Type*} (c : EuclideanSpace ℝ ι) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    c ∈ hypercubeSet c Δ :=
  fun i ↦ by simp [hΔ]

/-- Monotonicity of `hypercubeSet c Δ` in the half-width `Δ`. -/
theorem hypercubeSet_mono {ι : Type*} (c : EuclideanSpace ℝ ι) {Δ₁ Δ₂ : ℝ} (h : Δ₁ ≤ Δ₂) :
    hypercubeSet c Δ₁ ⊆ hypercubeSet c Δ₂ :=
  fun _ hx i ↦ (hx i).trans h

/-- At half-width `0`, `hypercubeSet c 0` is the singleton `{c}`. -/
@[simp]
theorem hypercubeSet_zero {ι : Type*} (c : EuclideanSpace ℝ ι) :
    hypercubeSet c 0 = {c} := by
  ext x
  simp only [mem_hypercubeSet_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ by simp [h]⟩
  ext i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h i))

/-- Membership in `hypercubeSet c Δ` (with `0 ≤ Δ`) is equivalent to `‖(x - c).ofLp‖ ≤ Δ`. -/
theorem mem_hypercubeSet_iff_pi_norm_le {ι : Type*} [Fintype ι] {c x : EuclideanSpace ℝ ι}
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    x ∈ hypercubeSet c Δ ↔ ‖(x - c).ofLp‖ ≤ Δ := by
  rw [mem_hypercubeSet_iff, pi_norm_le_iff_of_nonneg hΔ]
  rfl

/-- Euclidean norm bound on `hypercubeSet c Δ`: every `x ∈ hypercubeSet c Δ` with `0 ≤ Δ` satisfies
`‖x - c‖ ≤ √|ι| * Δ`. -/
theorem norm_sub_le_sqrt_card_mul_of_mem_hypercubeSet {ι : Type*} [Fintype ι]
    {c x : EuclideanSpace ℝ ι} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hx : x ∈ hypercubeSet c Δ) :
    ‖x - c‖ ≤ Real.sqrt (Fintype.card ι) * Δ := by
  have hsq : ‖x - c‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * Δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, ‖(x - c) i‖ ^ 2
        ≤ ∑ _i : ι, Δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, PiLp.sub_apply]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hΔ] using hx i)
      _ = (Fintype.card ι : ℝ) * Δ ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hΔ)

/-- Symmetric Euclidean norm bound `‖c - x‖ ≤ √|ι| * Δ` for `x ∈ hypercubeSet c Δ`. -/
theorem norm_center_sub_le_sqrt_card_mul_of_mem_hypercubeSet {ι : Type*} [Fintype ι]
    {c x : EuclideanSpace ℝ ι} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hx : x ∈ hypercubeSet c Δ) :
    ‖c - x‖ ≤ Real.sqrt (Fintype.card ι) * Δ := by
  rw [norm_sub_rev]
  exact norm_sub_le_sqrt_card_mul_of_mem_hypercubeSet hΔ hx

/-- Every `hypercubeSet c Δ` in `EuclideanSpace ℝ ι` is convex. -/
theorem convex_hypercubeSet {ι : Type*} (c : EuclideanSpace ℝ ι) (Δ : ℝ) :
    Convex ℝ (hypercubeSet c Δ) := by
  intro x hx y hy a b ha hb hab i
  have hlin : (a • x + b • y) i - c i = a * (x i - c i) + b * (y i - c i) := by
    calc (a • x + b • y) i - c i
        = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]; rfl
      _ = a * (x i - c i) + b * (y i - c i) := by ring
  rw [hlin]
  calc |a * (x i - c i) + b * (y i - c i)|
      ≤ |a * (x i - c i)| + |b * (y i - c i)| := abs_add_le _ _
    _ = a * |x i - c i| + b * |y i - c i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * Δ + b * Δ :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * Δ := by ring
    _ = Δ := by rw [hab, one_mul]

/-- Generalized intersection $S \cap_M T = \{ x \in S \mid M x \in T \}$ of `S ⊆ EuclideanSpace ℝ ι`
and `T ⊆ EuclideanSpace ℝ κ` along `M : Matrix κ ι ℝ`. -/
def genInter {ι κ : Type*} [Fintype ι] (S : Set (EuclideanSpace ℝ ι))
    (M : Matrix κ ι ℝ) (T : Set (EuclideanSpace ℝ κ)) : Set (EuclideanSpace ℝ ι) :=
  {x ∈ S | WithLp.toLp 2 (M *ᵥ x.ofLp) ∈ T}

theorem genInter_def {ι κ : Type*} [Fintype ι] (S : Set (EuclideanSpace ℝ ι))
    (M : Matrix κ ι ℝ) (T : Set (EuclideanSpace ℝ κ)) :
    genInter S M T = {x ∈ S | WithLp.toLp 2 (M *ᵥ x.ofLp) ∈ T} := by rfl

@[simp, grind =]
theorem mem_genInter_iff {ι κ : Type*} [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    {M : Matrix κ ι ℝ} {T : Set (EuclideanSpace ℝ κ)} {x : EuclideanSpace ℝ ι} :
    x ∈ genInter S M T ↔ x ∈ S ∧ WithLp.toLp 2 (M *ᵥ x.ofLp) ∈ T := Iff.rfl

/-- Along the identity matrix `1`, `genInter S 1 T` is the standard intersection `S ∩ T`. -/
@[simp]
theorem genInter_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Set (EuclideanSpace ℝ ι)) :
    genInter S (1 : Matrix ι ι ℝ) T = S ∩ T := by
  ext x
  simp

/-- Monotonicity of `genInter` in both set arguments. -/
theorem genInter_mono {ι κ : Type*} [Fintype ι] {S₁ S₂ : Set (EuclideanSpace ℝ ι)}
    {M : Matrix κ ι ℝ} {T₁ T₂ : Set (EuclideanSpace ℝ κ)} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    genInter S₁ M T₁ ⊆ genInter S₂ M T₂ :=
  fun _ hx ↦ ⟨hS hx.1, hT hx.2⟩

private lemma continuous_mulVec_of_fintype {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    Continuous (fun v : β → ℝ ↦ M *ᵥ v) := by
  classical
  refine continuous_pi fun i ↦ ?_
  dsimp only [Matrix.mulVec, dotProduct]
  have hs : ∀ s : Finset β, Continuous (fun v : β → ℝ ↦ ∑ j ∈ s, M i j * v j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert b t hb ih =>
        have hstep : (fun v : β → ℝ ↦ ∑ j ∈ insert b t, M i j * v j) =
            (fun v : β → ℝ ↦ M i b * v b + ∑ j ∈ t, M i j * v j) := by
          ext v; simp [Finset.sum_insert hb]
        rw [hstep]
        exact (continuous_const.mul (continuous_apply b)).add ih
  exact hs Finset.univ

private lemma continuous_center_add_toLp_mulVec {α β : Type*} [Finite α] [Fintype β]
    (c : EuclideanSpace ℝ α) (M : Matrix α β ℝ) :
    Continuous (fun v : β → ℝ ↦ c + WithLp.toLp 2 (M *ᵥ v)) := by
  cases nonempty_fintype α
  exact continuous_const.add
    ((EuclideanSpace.equiv α ℝ).symm.continuous.comp (continuous_mulVec_of_fintype M))

end BoxesAndIntersections

/-! ### Centered Zonotopes $\langle c, G \rangle$ -/

/-- A **centered zonotope** $\langle c, G \rangle$ in `EuclideanSpace ℝ ι` with generator index type
`ξ`, specified by its center `center : EuclideanSpace ℝ ι` and generator matrix
`gen : Matrix ι ξ ℝ`. -/
@[ext]
structure CenteredZonotope (ι ξ : Type*) where
  /-- Center vector $c \in \mathbb{R}^\iota$. -/
  center : EuclideanSpace ℝ ι
  /-- Generator matrix $G \in \mathbb{R}^{\iota \times \xi}$. -/
  gen : Matrix ι ξ ℝ

namespace CenteredZonotope

section Basic

variable {ι κ ξ ξ₁ ξ₂ : Type*}

/-- Point set $\mathrm{set}\langle c, G \rangle = \{ c + G \beta \mid \beta \in [-1, 1]^\xi \}$ of
a centered zonotope in `EuclideanSpace ℝ ι`. -/
def toSet [Fintype ξ] (Z : CenteredZonotope ι ξ) : Set (EuclideanSpace ℝ ι) :=
  {x : EuclideanSpace ℝ ι |
    ∃ β ∈ unitBox ξ, Z.center + WithLp.toLp 2 (Z.gen *ᵥ β) = x}

theorem toSet_def [Fintype ξ] (Z : CenteredZonotope ι ξ) :
    Z.toSet =
      {x : EuclideanSpace ℝ ι |
        ∃ β ∈ unitBox ξ, Z.center + WithLp.toLp 2 (Z.gen *ᵥ β) = x} := by rfl

@[grind =]
theorem mem_toSet_iff [Fintype ξ] {Z : CenteredZonotope ι ξ} {x : EuclideanSpace ℝ ι} :
    x ∈ Z.toSet ↔ ∃ β ∈ unitBox ξ, Z.center + WithLp.toLp 2 (Z.gen *ᵥ β) = x := Iff.rfl

/-- The center `Z.center` belongs to `Z.toSet`. -/
theorem center_mem [Fintype ξ] (Z : CenteredZonotope ι ξ) : Z.center ∈ Z.toSet :=
  ⟨0, zero_mem_unitBox ξ, by simp⟩

/-- Every centered zonotope is nonempty. -/
theorem toSet_nonempty [Fintype ξ] (Z : CenteredZonotope ι ξ) : Z.toSet.Nonempty :=
  ⟨Z.center, Z.center_mem⟩

/-- Central symmetry of `Z.toSet` around `Z.center`:
`Z.center - d ∈ Z.toSet ↔ Z.center + d ∈ Z.toSet`. -/
theorem sub_mem_iff [Fintype ξ] (Z : CenteredZonotope ι ξ) (d : EuclideanSpace ℝ ι) :
    Z.center - d ∈ Z.toSet ↔ Z.center + d ∈ Z.toSet := by
  constructor
  · rintro ⟨β, hβ, h⟩
    refine ⟨-β, neg_mem_unitBox hβ, ?_⟩
    have hd : d = -WithLp.toLp 2 (Z.gen *ᵥ β) := by
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) h
      dsimp at hi ⊢
      linarith
    rw [hd, Matrix.mulVec_neg]
    ext i
    simp
  · rintro ⟨β, hβ, h⟩
    refine ⟨-β, neg_mem_unitBox hβ, ?_⟩
    have hd : d = WithLp.toLp 2 (Z.gen *ᵥ β) := by
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) h
      dsimp at hi ⊢
      linarith
    rw [hd, Matrix.mulVec_neg]
    ext i
    simp [sub_eq_add_neg]

/-- Every centered zonotope `Z.toSet` is convex. -/
theorem convex_toSet [Fintype ξ] (Z : CenteredZonotope ι ξ) : Convex ℝ Z.toSet := by
  rintro _ ⟨β₁, hβ₁, rfl⟩ _ ⟨β₂, hβ₂, rfl⟩ a b ha hb hab
  refine ⟨a • β₁ + b • β₂, convex_unitBox ξ hβ₁ hβ₂ ha hb hab, ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply]
  calc Z.center i + (a * (Z.gen *ᵥ β₁) i + b * (Z.gen *ᵥ β₂) i)
      = (a + b) * Z.center i + (a * (Z.gen *ᵥ β₁) i + b * (Z.gen *ᵥ β₂) i) := by
        rw [hab, one_mul]
    _ = a * (Z.center i + (Z.gen *ᵥ β₁) i) + b * (Z.center i + (Z.gen *ᵥ β₂) i) := by ring

/-- When `ι` and `ξ` are finite, `Z.toSet` is compact. -/
theorem isCompact_toSet [Finite ι] [Fintype ξ] (Z : CenteredZonotope ι ξ) :
    IsCompact Z.toSet := by
  have heq : Z.toSet =
      (fun β : ξ → ℝ ↦ Z.center + WithLp.toLp 2 (Z.gen *ᵥ β)) '' unitBox ξ := by
    ext x; simp [mem_toSet_iff]
  rw [heq]
  exact (isCompact_unitBox ξ).image (continuous_center_add_toLp_mulVec Z.center Z.gen)

private lemma euclideanSpace_sum_apply {α β : Type*} (s : Finset β)
    (f : β → EuclideanSpace ℝ α) (i : α) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih => simp [Finset.sum_insert hb, ih]

/-- Bridge between centered zonotopes $\langle c, G \rangle$ over $[-1, 1]^\xi$ and
`[0, 1]`-weighted zonotopes `Convex.zonotope`:
$\mathrm{set}\langle c, G \rangle = (c - \sum_j G_{\cdot, j}) +
Z(\xi, j \mapsto 2 G_{\cdot, j})$. -/
theorem toSet_eq_translate_zonotope [Fintype ξ] (Z : CenteredZonotope ι ξ) :
    Z.toSet =
      ({Z.center - ∑ j : ξ, WithLp.toLp 2 (fun i ↦ Z.gen i j)} : Set (EuclideanSpace ℝ ι)) +
        zonotope Finset.univ (fun j : ξ ↦ (2 : ℝ) • WithLp.toLp 2 (fun i ↦ Z.gen i j)) := by
  ext x
  rw [Set.singleton_add, Set.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨∑ j : ξ, ((β j + 1) / 2) • ((2 : ℝ) • WithLp.toLp 2 (fun i ↦ Z.gen i j)), ?_, ?_⟩
    · refine mem_zonotope_iff.mpr ⟨fun j ↦ (β j + 1) / 2, fun j _ ↦ ?_, rfl⟩
      have hj := abs_le.mp (hβ j)
      exact ⟨by linarith, by linarith⟩
    · ext i
      have hsum :
          (∑ j : ξ, ((β j + 1) / 2) • ((2 : ℝ) • WithLp.toLp 2 (fun k ↦ Z.gen k j))) i =
            ∑ j : ξ, (β j + 1) * Z.gen i j := by
        rw [euclideanSpace_sum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hcol : (∑ j : ξ, WithLp.toLp 2 (fun k ↦ Z.gen k j)) i = ∑ j : ξ, Z.gen i j :=
        euclideanSpace_sum_apply _ _ _
      simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct]
      rw [hsum, hcol]
      have hsplit : ∑ j : ξ, (β j + 1) * Z.gen i j =
          (∑ j : ξ, Z.gen i j) + ∑ j : ξ, Z.gen i j * β j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      linarith
  · rintro ⟨_, ⟨wt, hwt, rfl⟩, rfl⟩
    refine ⟨fun j ↦ 2 * wt j - 1, fun j ↦ ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := hwt j (Finset.mem_univ j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · ext i
      have hsum :
          (∑ j : ξ, wt j • ((2 : ℝ) • WithLp.toLp 2 (fun k ↦ Z.gen k j))) i =
            ∑ j : ξ, 2 * wt j * Z.gen i j := by
        rw [euclideanSpace_sum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hcol : (∑ j : ξ, WithLp.toLp 2 (fun k ↦ Z.gen k j)) i = ∑ j : ξ, Z.gen i j :=
        euclideanSpace_sum_apply _ _ _
      simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct]
      rw [hsum, hcol]
      have hsplit : ∑ j : ξ, Z.gen i j * (2 * wt j - 1) =
          (∑ j : ξ, 2 * wt j * Z.gen i j) - ∑ j : ξ, Z.gen i j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      linarith

/-- The $\ell_\infty$ hypercube zonotope $\mathcal{H}(c, \Delta) = \langle c, \Delta I_\iota
\rangle$ as a `CenteredZonotope ι ι`. -/
def hypercubeZonotope [DecidableEq ι] (c : EuclideanSpace ℝ ι) (Δ : ℝ) : CenteredZonotope ι ι :=
  ⟨c, Δ • (1 : Matrix ι ι ℝ)⟩

@[simp]
theorem center_hypercubeZonotope [DecidableEq ι] (c : EuclideanSpace ℝ ι) (Δ : ℝ) :
    (hypercubeZonotope c Δ).center = c := by rfl

@[simp]
theorem gen_hypercubeZonotope [DecidableEq ι] (c : EuclideanSpace ℝ ι) (Δ : ℝ) :
    (hypercubeZonotope c Δ).gen = Δ • (1 : Matrix ι ι ℝ) := by rfl

/-- For `0 ≤ Δ`, `(hypercubeZonotope c Δ).toSet = hypercubeSet c Δ`. -/
@[simp]
theorem toSet_hypercubeZonotope [Fintype ι] [DecidableEq ι] (c : EuclideanSpace ℝ ι)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (hypercubeZonotope c Δ).toSet = hypercubeSet c Δ := by
  ext x
  simp only [mem_toSet_iff, center_hypercubeZonotope, gen_hypercubeZonotope,
    Matrix.smul_mulVec, Matrix.one_mulVec, mem_hypercubeSet_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩ i
    simp only [PiLp.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
      abs_mul, abs_of_nonneg hΔ]
    exact mul_le_of_le_one_right hΔ (hβ i)
  · intro hx
    rcases eq_or_lt_of_le hΔ with rfl | hΔpos
    · refine ⟨0, zero_mem_unitBox ι, ?_⟩
      ext i
      have hi : x i = c i := sub_eq_zero.mp (abs_nonpos_iff.mp (hx i))
      simp [hi]
    · refine ⟨fun i ↦ (x i - c i) / Δ, fun i ↦ ?_, ?_⟩
      · rw [abs_div, abs_of_pos hΔpos]
        exact (div_le_one hΔpos).mpr (hx i)
      · ext i
        simp only [PiLp.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hΔpos.ne']
        ring

/-- Linear transformation $L \langle c, G \rangle = \langle L c, L G \rangle$ of a centered zonotope
by `L : Matrix κ ι ℝ`. -/
def map [Fintype ι] (L : Matrix κ ι ℝ) (Z : CenteredZonotope ι ξ) : CenteredZonotope κ ξ :=
  ⟨WithLp.toLp 2 (L *ᵥ Z.center.ofLp), L * Z.gen⟩

@[simp]
theorem center_map [Fintype ι] (L : Matrix κ ι ℝ) (Z : CenteredZonotope ι ξ) :
    (Z.map L).center = WithLp.toLp 2 (L *ᵥ Z.center.ofLp) := by rfl

@[simp]
theorem gen_map [Fintype ι] (L : Matrix κ ι ℝ) (Z : CenteredZonotope ι ξ) :
    (Z.map L).gen = L * Z.gen := by rfl

/-- Exact linear-image identity `(Z.map L).toSet = (fun x ↦ toLp 2 (L *ᵥ x.ofLp)) '' Z.toSet`. -/
theorem toSet_map [Fintype ι] [Fintype ξ] (L : Matrix κ ι ℝ) (Z : CenteredZonotope ι ξ) :
    (Z.map L).toSet = (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (L *ᵥ x.ofLp)) '' Z.toSet := by
  ext y
  simp only [mem_toSet_iff, center_map, gen_map, Set.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨Z.center + WithLp.toLp 2 (Z.gen *ᵥ β), ⟨β, hβ, rfl⟩, ?_⟩
    ext k
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    refine ⟨β, hβ, ?_⟩
    ext k
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Translation $\langle c + d, G \rangle$ of a centered zonotope by `d : EuclideanSpace ℝ ι`. -/
def translate (Z : CenteredZonotope ι ξ) (d : EuclideanSpace ℝ ι) : CenteredZonotope ι ξ :=
  ⟨Z.center + d, Z.gen⟩

@[simp]
theorem center_translate (Z : CenteredZonotope ι ξ) (d : EuclideanSpace ℝ ι) :
    (Z.translate d).center = Z.center + d := by rfl

@[simp]
theorem gen_translate (Z : CenteredZonotope ι ξ) (d : EuclideanSpace ℝ ι) :
    (Z.translate d).gen = Z.gen := by rfl

/-- Exact translation identity `(Z.translate d).toSet = Z.toSet + {d}`. -/
theorem toSet_translate [Fintype ξ] (Z : CenteredZonotope ι ξ) (d : EuclideanSpace ℝ ι) :
    (Z.translate d).toSet = Z.toSet + ({d} : Set (EuclideanSpace ℝ ι)) := by
  ext x
  rw [Set.add_singleton, Set.mem_image]
  simp only [mem_toSet_iff, center_translate, gen_translate]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨Z.center + WithLp.toLp 2 (Z.gen *ᵥ β), ⟨β, hβ, rfl⟩, ?_⟩
    abel
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    refine ⟨β, hβ, ?_⟩
    abel

/-- Negation $-\langle c, G \rangle = \langle -c, G \rangle$ of a centered zonotope. -/
def neg (Z : CenteredZonotope ι ξ) : CenteredZonotope ι ξ :=
  ⟨-Z.center, Z.gen⟩

@[simp]
theorem center_neg (Z : CenteredZonotope ι ξ) : Z.neg.center = -Z.center := by rfl

@[simp]
theorem gen_neg (Z : CenteredZonotope ι ξ) : Z.neg.gen = Z.gen := by rfl

/-- Exact negation identity `Z.neg.toSet = -Z.toSet`. -/
theorem toSet_neg [Fintype ξ] (Z : CenteredZonotope ι ξ) :
    Z.neg.toSet = -Z.toSet := by
  ext x
  simp only [mem_toSet_iff, center_neg, gen_neg, Set.mem_neg]
  constructor
  · rintro ⟨β, hβ, hx⟩
    refine ⟨-β, neg_mem_unitBox hβ, ?_⟩
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) hx
    simp only [PiLp.add_apply, PiLp.neg_apply, Matrix.mulVec_neg, Pi.neg_apply] at hi ⊢
    linarith
  · rintro ⟨β, hβ, hx⟩
    refine ⟨-β, neg_mem_unitBox hβ, ?_⟩
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) hx
    simp only [PiLp.add_apply, PiLp.neg_apply, Matrix.mulVec_neg, Pi.neg_apply] at hi ⊢
    linarith

/-- Subtraction $d - Z = \langle d - c, G \rangle$ of a centered zonotope from a vector
`d : EuclideanSpace ℝ ι`. -/
theorem singleton_sub_toSet [Fintype ξ] (d : EuclideanSpace ℝ ι) (Z : CenteredZonotope ι ξ) :
    ({d} : Set (EuclideanSpace ℝ ι)) - Z.toSet =
      (CenteredZonotope.mk (d - Z.center) Z.gen).toSet := by
  have hsub : ({d} : Set (EuclideanSpace ℝ ι)) - Z.toSet = -Z.toSet + ({d} : Set _) := by
    rw [sub_eq_add_neg, add_comm]
  rw [hsub, ← Z.toSet_neg, ← Z.neg.toSet_translate d]
  congr 1
  ext <;> simp [sub_eq_neg_add]

/-- Minkowski sum $\langle c_1, G_1 \rangle \oplus \langle c_2, G_2 \rangle =
\langle c_1 + c_2, [G_1 \;\; G_2] \rangle$ of two centered zonotopes. -/
def minkowskiSum (Z₁ : CenteredZonotope ι ξ₁) (Z₂ : CenteredZonotope ι ξ₂) :
    CenteredZonotope ι (ξ₁ ⊕ ξ₂) :=
  ⟨Z₁.center + Z₂.center, Matrix.fromCols Z₁.gen Z₂.gen⟩

@[simp]
theorem center_minkowskiSum (Z₁ : CenteredZonotope ι ξ₁) (Z₂ : CenteredZonotope ι ξ₂) :
    (Z₁.minkowskiSum Z₂).center = Z₁.center + Z₂.center := by rfl

@[simp]
theorem gen_minkowskiSum (Z₁ : CenteredZonotope ι ξ₁) (Z₂ : CenteredZonotope ι ξ₂) :
    (Z₁.minkowskiSum Z₂).gen = Matrix.fromCols Z₁.gen Z₂.gen := by rfl

/-- Exact Minkowski-sum identity `(Z₁.minkowskiSum Z₂).toSet = Z₁.toSet + Z₂.toSet`. -/
theorem toSet_minkowskiSum [Fintype ξ₁] [Fintype ξ₂]
    (Z₁ : CenteredZonotope ι ξ₁) (Z₂ : CenteredZonotope ι ξ₂) :
    (Z₁.minkowskiSum Z₂).toSet = Z₁.toSet + Z₂.toSet := by
  ext x
  simp only [mem_toSet_iff, center_minkowskiSum, gen_minkowskiSum, Set.mem_add]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨Z₁.center + WithLp.toLp 2 (Z₁.gen *ᵥ (β ∘ Sum.inl)),
      ⟨β ∘ Sum.inl, fun j ↦ hβ (Sum.inl j), rfl⟩,
      Z₂.center + WithLp.toLp 2 (Z₂.gen *ᵥ (β ∘ Sum.inr)),
      ⟨β ∘ Sum.inr, fun j ↦ hβ (Sum.inr j), rfl⟩, ?_⟩
    ext i
    simp only [Matrix.fromCols_mulVec, PiLp.add_apply, Pi.add_apply]
    ring
  · rintro ⟨_, ⟨β₁, hβ₁, rfl⟩, _, ⟨β₂, hβ₂, rfl⟩, rfl⟩
    refine ⟨Sum.elim β₁ β₂, sumElim_mem_unitBox_iff.mpr ⟨hβ₁, hβ₂⟩, ?_⟩
    ext i
    have h1 : Sum.elim β₁ β₂ ∘ Sum.inl = β₁ := rfl
    have h2 : Sum.elim β₁ β₂ ∘ Sum.inr = β₂ := rfl
    simp only [Matrix.fromCols_mulVec, h1, h2, PiLp.add_apply, Pi.add_apply]
    ring

/-- Cartesian product $\langle (c_1, c_2), \mathrm{diag}(G_1, G_2) \rangle$ of two centered
zonotopes as a centered zonotope in `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def prod (Z₁ : CenteredZonotope ι ξ₁) (Z₂ : CenteredZonotope κ ξ₂) :
    CenteredZonotope (ι ⊕ κ) (ξ₁ ⊕ ξ₂) :=
  ⟨WithLp.toLp 2 (Sum.elim Z₁.center.ofLp Z₂.center.ofLp),
    Matrix.fromBlocks Z₁.gen 0 0 Z₂.gen⟩

@[simp]
theorem center_prod (Z₁ : CenteredZonotope ι ξ₁) (Z₂ : CenteredZonotope κ ξ₂) :
    (Z₁.prod Z₂).center = WithLp.toLp 2 (Sum.elim Z₁.center.ofLp Z₂.center.ofLp) := by rfl

@[simp]
theorem gen_prod (Z₁ : CenteredZonotope ι ξ₁) (Z₂ : CenteredZonotope κ ξ₂) :
    (Z₁.prod Z₂).gen = Matrix.fromBlocks Z₁.gen 0 0 Z₂.gen := by rfl

/-- Exact Cartesian-product membership characterization: `z ∈ (Z₁.prod Z₂).toSet` iff the `ι` and
`κ` block projections belong to `Z₁.toSet` and `Z₂.toSet` respectively. -/
theorem toSet_prod [Fintype ξ₁] [Fintype ξ₂]
    (Z₁ : CenteredZonotope ι ξ₁) (Z₂ : CenteredZonotope κ ξ₂) :
    (Z₁.prod Z₂).toSet =
      {z : EuclideanSpace ℝ (ι ⊕ κ) |
        WithLp.toLp 2 (z.ofLp ∘ Sum.inl) ∈ Z₁.toSet ∧
          WithLp.toLp 2 (z.ofLp ∘ Sum.inr) ∈ Z₂.toSet} := by
  ext z
  simp only [mem_toSet_iff, center_prod, gen_prod, Set.mem_ofPred]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨⟨β ∘ Sum.inl, fun j ↦ hβ (Sum.inl j), ?_⟩,
      ⟨β ∘ Sum.inr, fun j ↦ hβ (Sum.inr j), ?_⟩⟩
    · ext i
      simp [Matrix.fromBlocks_mulVec]
    · ext k
      simp [Matrix.fromBlocks_mulVec]
  · rintro ⟨⟨β₁, hβ₁, h₁⟩, ⟨β₂, hβ₂, h₂⟩⟩
    refine ⟨Sum.elim β₁ β₂, sumElim_mem_unitBox_iff.mpr ⟨hβ₁, hβ₂⟩, ?_⟩
    ext ik
    rcases ik with i | k
    · have hi := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) h₁
      simpa [Matrix.fromBlocks_mulVec] using hi
    · have hk := congr_arg (fun v : EuclideanSpace ℝ κ ↦ v k) h₂
      simpa [Matrix.fromBlocks_mulVec] using hk

end Basic

end CenteredZonotope

/-! ### Constrained Zonotopes $\langle c, G, A, b \rangle$ and Generalized Intersections -/

/-- A **constrained zonotope** $\langle c, G, A, b \rangle$ in `EuclideanSpace ℝ ι` with generator
index type `ξ` and equality-constraint index type `μ`. -/
@[ext]
structure ConstrainedZonotope (ι ξ μ : Type*) where
  /-- Center vector $c \in \mathbb{R}^\iota$. -/
  center : EuclideanSpace ℝ ι
  /-- Generator matrix $G \in \mathbb{R}^{\iota \times \xi}$. -/
  gen : Matrix ι ξ ℝ
  /-- Equality-constraint matrix $A \in \mathbb{R}^{\mu \times \xi}$. -/
  constrMat : Matrix μ ξ ℝ
  /-- Equality-constraint right-hand side $b \in \mathbb{R}^\mu$. -/
  constrRhs : μ → ℝ

/-- Canonical embedding of a `CenteredZonotope ι ξ` as an unconstrained
`ConstrainedZonotope ι ξ Empty`. -/
def CenteredZonotope.toConstrainedZonotope {ι ξ : Type*} (Z : CenteredZonotope ι ξ) :
    ConstrainedZonotope ι ξ Empty :=
  ⟨Z.center, Z.gen, 0, 0⟩

namespace ConstrainedZonotope

section Calculus

variable {ι κ ξ ξ₁ ξ₂ μ μ₁ μ₂ : Type*}

/-- Point set $\mathrm{set}\langle c, G, A, b \rangle = \{ c + G \beta \mid \beta \in [-1, 1]^\xi,
\, A \beta = b \}$ of a constrained zonotope in `EuclideanSpace ℝ ι`. -/
def toSet [Fintype ξ] (Z : ConstrainedZonotope ι ξ μ) : Set (EuclideanSpace ℝ ι) :=
  {x : EuclideanSpace ℝ ι |
    ∃ β ∈ unitBox ξ, Z.constrMat *ᵥ β = Z.constrRhs ∧
      Z.center + WithLp.toLp 2 (Z.gen *ᵥ β) = x}

theorem toSet_def [Fintype ξ] (Z : ConstrainedZonotope ι ξ μ) :
    Z.toSet =
      {x : EuclideanSpace ℝ ι |
        ∃ β ∈ unitBox ξ, Z.constrMat *ᵥ β = Z.constrRhs ∧
          Z.center + WithLp.toLp 2 (Z.gen *ᵥ β) = x} := by rfl

@[grind =]
theorem mem_toSet_iff [Fintype ξ] {Z : ConstrainedZonotope ι ξ μ} {x : EuclideanSpace ℝ ι} :
    x ∈ Z.toSet ↔
      ∃ β ∈ unitBox ξ, Z.constrMat *ᵥ β = Z.constrRhs ∧
        Z.center + WithLp.toLp 2 (Z.gen *ᵥ β) = x := Iff.rfl

/-- Every constrained zonotope is contained in its underlying unconstrained centered zonotope
`⟨Z.center, Z.gen⟩`. -/
theorem toSet_subset_centeredZonotope [Fintype ξ] (Z : ConstrainedZonotope ι ξ μ) :
    Z.toSet ⊆ (CenteredZonotope.mk Z.center Z.gen).toSet :=
  fun _ ⟨β, hβ, _, hx⟩ ↦ ⟨β, hβ, hx⟩

end Calculus

end ConstrainedZonotope

/-- Embedding a `CenteredZonotope` as a `ConstrainedZonotope` preserves its point set. -/
@[simp]
theorem CenteredZonotope.toSet_toConstrainedZonotope {ι ξ : Type*} [Fintype ξ]
    (Z : CenteredZonotope ι ξ) :
    Z.toConstrainedZonotope.toSet = Z.toSet := by
  ext x
  simp only [ConstrainedZonotope.mem_toSet_iff, CenteredZonotope.mem_toSet_iff,
    CenteredZonotope.toConstrainedZonotope]
  refine exists_congr fun β ↦ and_congr_right fun _ ↦ ?_
  have hemp : (0 : Matrix Empty ξ ℝ) *ᵥ β = 0 := Subsingleton.elim _ _
  simp [hemp]

namespace ConstrainedZonotope

section Operations

variable {ι κ ξ ξ₁ ξ₂ μ μ₁ μ₂ : Type*}

/-- Every constrained zonotope `Z.toSet` is convex. -/
theorem convex_toSet [Fintype ξ] (Z : ConstrainedZonotope ι ξ μ) : Convex ℝ Z.toSet := by
  rintro _ ⟨β₁, hβ₁, hc₁, rfl⟩ _ ⟨β₂, hβ₂, hc₂, rfl⟩ a b ha hb hab
  refine ⟨a • β₁ + b • β₂, convex_unitBox ξ hβ₁ hβ₂ ha hb hab, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hc₁, hc₂, ← add_smul, hab,
      one_smul]
  · ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply]
    calc Z.center i + (a * (Z.gen *ᵥ β₁) i + b * (Z.gen *ᵥ β₂) i)
        = (a + b) * Z.center i + (a * (Z.gen *ᵥ β₁) i + b * (Z.gen *ᵥ β₂) i) := by
          rw [hab, one_mul]
      _ = a * (Z.center i + (Z.gen *ᵥ β₁) i) + b * (Z.center i + (Z.gen *ᵥ β₂) i) := by ring

/-- When `ι` and `ξ` are finite, every constrained zonotope `Z.toSet` is compact. -/
theorem isCompact_toSet [Finite ι] [Fintype ξ] (Z : ConstrainedZonotope ι ξ μ) :
    IsCompact Z.toSet := by
  have heq : Z.toSet =
      (fun β : ξ → ℝ ↦ Z.center + WithLp.toLp 2 (Z.gen *ᵥ β)) ''
        (unitBox ξ ∩ {β : ξ → ℝ | Z.constrMat *ᵥ β = Z.constrRhs}) := by
    ext x
    simp [mem_toSet_iff, and_assoc]
  rw [heq]
  have hclosed : IsClosed {β : ξ → ℝ | Z.constrMat *ᵥ β = Z.constrRhs} := by
    have hfun : Continuous (fun β : ξ → ℝ ↦ Z.constrMat *ᵥ β) :=
      continuous_mulVec_of_fintype Z.constrMat
    have hset : {β : ξ → ℝ | Z.constrMat *ᵥ β = Z.constrRhs} =
        ⋂ m : μ, {β : ξ → ℝ | (Z.constrMat *ᵥ β) m = Z.constrRhs m} := by
      ext β; simp [funext_iff]
    rw [hset]
    exact isClosed_iInter fun m ↦ isClosed_eq ((continuous_apply m).comp hfun) continuous_const
  exact ((isCompact_unitBox ξ).inter_right hclosed).image
    (continuous_center_add_toLp_mulVec Z.center Z.gen)

/-- Linear map $M \langle c, G, A, b \rangle = \langle M c, M G, A, b \rangle$ on a constrained
zonotope. -/
def map [Fintype ι] (M : Matrix κ ι ℝ) (Z : ConstrainedZonotope ι ξ μ) :
    ConstrainedZonotope κ ξ μ :=
  ⟨WithLp.toLp 2 (M *ᵥ Z.center.ofLp), M * Z.gen, Z.constrMat, Z.constrRhs⟩

/-- Exact linear-image identity `(Z.map M).toSet = (fun x ↦ toLp 2 (M *ᵥ x.ofLp)) '' Z.toSet`. -/
theorem toSet_map [Fintype ι] [Fintype ξ] (M : Matrix κ ι ℝ) (Z : ConstrainedZonotope ι ξ μ) :
    (Z.map M).toSet = (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)) '' Z.toSet := by
  ext y
  simp only [mem_toSet_iff, map, Set.mem_image]
  constructor
  · rintro ⟨β, hβ, hc, rfl⟩
    refine ⟨Z.center + WithLp.toLp 2 (Z.gen *ᵥ β), ⟨β, hβ, hc, rfl⟩, ?_⟩
    ext k
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  · rintro ⟨_, ⟨β, hβ, hc, rfl⟩, rfl⟩
    refine ⟨β, hβ, hc, ?_⟩
    ext k
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Minkowski sum $\langle c_1 + c_2, [G_1 \;\; G_2], \mathrm{diag}(A_1, A_2), (b_1, b_2) \rangle$
of two constrained zonotopes. -/
def minkowskiSum (Z₁ : ConstrainedZonotope ι ξ₁ μ₁) (Z₂ : ConstrainedZonotope ι ξ₂ μ₂) :
    ConstrainedZonotope ι (ξ₁ ⊕ ξ₂) (μ₁ ⊕ μ₂) :=
  ⟨Z₁.center + Z₂.center, Matrix.fromCols Z₁.gen Z₂.gen,
    Matrix.fromBlocks Z₁.constrMat 0 0 Z₂.constrMat,
    Sum.elim Z₁.constrRhs Z₂.constrRhs⟩

/-- Exact Minkowski-sum identity `(Z₁.minkowskiSum Z₂).toSet = Z₁.toSet + Z₂.toSet`. -/
theorem toSet_minkowskiSum [Fintype ξ₁] [Fintype ξ₂]
    (Z₁ : ConstrainedZonotope ι ξ₁ μ₁) (Z₂ : ConstrainedZonotope ι ξ₂ μ₂) :
    (Z₁.minkowskiSum Z₂).toSet = Z₁.toSet + Z₂.toSet := by
  ext x
  simp only [mem_toSet_iff, minkowskiSum, Set.mem_add]
  constructor
  · rintro ⟨β, hβ, hc, rfl⟩
    have hc1 : Z₁.constrMat *ᵥ (β ∘ Sum.inl) = Z₁.constrRhs := by
      ext m₁
      have hm := congr_arg (fun v : μ₁ ⊕ μ₂ → ℝ ↦ v (Sum.inl m₁)) hc
      simpa [Matrix.fromBlocks_mulVec] using hm
    have hc2 : Z₂.constrMat *ᵥ (β ∘ Sum.inr) = Z₂.constrRhs := by
      ext m₂
      have hm := congr_arg (fun v : μ₁ ⊕ μ₂ → ℝ ↦ v (Sum.inr m₂)) hc
      simpa [Matrix.fromBlocks_mulVec] using hm
    refine ⟨Z₁.center + WithLp.toLp 2 (Z₁.gen *ᵥ (β ∘ Sum.inl)),
      ⟨β ∘ Sum.inl, fun j ↦ hβ (Sum.inl j), hc1, rfl⟩,
      Z₂.center + WithLp.toLp 2 (Z₂.gen *ᵥ (β ∘ Sum.inr)),
      ⟨β ∘ Sum.inr, fun j ↦ hβ (Sum.inr j), hc2, rfl⟩, ?_⟩
    ext i
    simp only [Matrix.fromCols_mulVec, PiLp.add_apply, Pi.add_apply]
    ring
  · rintro ⟨_, ⟨β₁, hβ₁, hc₁, rfl⟩, _, ⟨β₂, hβ₂, hc₂, rfl⟩, rfl⟩
    refine ⟨Sum.elim β₁ β₂, sumElim_mem_unitBox_iff.mpr ⟨hβ₁, hβ₂⟩, ?_, ?_⟩
    · ext m
      rcases m with m₁ | m₂
      · simpa [Matrix.fromBlocks_mulVec] using congr_arg (fun v ↦ v m₁) hc₁
      · simpa [Matrix.fromBlocks_mulVec] using congr_arg (fun v ↦ v m₂) hc₂
    · ext i
      have h1 : Sum.elim β₁ β₂ ∘ Sum.inl = β₁ := rfl
      have h2 : Sum.elim β₁ β₂ ∘ Sum.inr = β₂ := rfl
      simp only [Matrix.fromCols_mulVec, h1, h2, PiLp.add_apply, Pi.add_apply]
      ring

/-- Generalized intersection $Z \cap_M Y$ of constrained zonotopes (Scott et al., 2016, Prop. 1):
\[
  Z \cap_M Y = \left\langle c_z,\; [G_z \;\; 0],\;
    \begin{bmatrix} A_z & 0 \\ 0 & A_y \\ M G_z & -G_y \end{bmatrix},\;
    \begin{bmatrix} b_z \\ b_y \\ c_y - M c_z \end{bmatrix} \right\rangle.
\] -/
def genInter [Fintype ι] (Z : ConstrainedZonotope ι ξ₁ μ₁) (M : Matrix κ ι ℝ)
    (Y : ConstrainedZonotope κ ξ₂ μ₂) :
    ConstrainedZonotope ι (ξ₁ ⊕ ξ₂) ((μ₁ ⊕ μ₂) ⊕ κ) :=
  ⟨Z.center,
    Matrix.fromCols Z.gen 0,
    Matrix.fromRows (Matrix.fromBlocks Z.constrMat 0 0 Y.constrMat)
      (Matrix.fromCols (M * Z.gen) (-Y.gen)),
    Sum.elim (Sum.elim Z.constrRhs Y.constrRhs) (Y.center.ofLp - M *ᵥ Z.center.ofLp)⟩

/-- **Scott et al. (2016), Proposition 1**: the constrained zonotope `Z.genInter M Y` represents
the exact generalized intersection `Convex.genInter Z.toSet M Y.toSet`. -/
@[simp]
theorem toSet_genInter [Fintype ι] [Fintype ξ₁] [Fintype ξ₂]
    (Z : ConstrainedZonotope ι ξ₁ μ₁) (M : Matrix κ ι ℝ) (Y : ConstrainedZonotope κ ξ₂ μ₂) :
    (Z.genInter M Y).toSet = Convex.genInter Z.toSet M Y.toSet := by
  ext x
  simp only [mem_toSet_iff, genInter, Convex.mem_genInter_iff]
  constructor
  · rintro ⟨β, hβ, hc, rfl⟩
    have hc1 : Z.constrMat *ᵥ (β ∘ Sum.inl) = Z.constrRhs := by
      ext m₁
      have hm := congr_arg (fun v : (μ₁ ⊕ μ₂) ⊕ κ → ℝ ↦ v (Sum.inl (Sum.inl m₁))) hc
      simpa [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec] using hm
    have hc2 : Y.constrMat *ᵥ (β ∘ Sum.inr) = Y.constrRhs := by
      ext m₂
      have hm := congr_arg (fun v : (μ₁ ⊕ μ₂) ⊕ κ → ℝ ↦ v (Sum.inl (Sum.inr m₂))) hc
      simpa [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec] using hm
    have hc3 : ∀ k : κ, ((M * Z.gen) *ᵥ (β ∘ Sum.inl)) k - (Y.gen *ᵥ (β ∘ Sum.inr)) k =
        Y.center k - (M *ᵥ Z.center.ofLp) k := by
      intro k
      have hk := congr_arg (fun v : (μ₁ ⊕ μ₂) ⊕ κ → ℝ ↦ v (Sum.inr k)) hc
      simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.fromCols_mulVec,
        Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hk
      linarith
    have hgen : WithLp.toLp 2 (Matrix.fromCols Z.gen (0 : Matrix ι ξ₂ ℝ) *ᵥ β) =
        WithLp.toLp 2 (Z.gen *ᵥ (β ∘ Sum.inl)) := by
      ext i; simp [Matrix.fromCols_mulVec]
    rw [hgen]
    refine ⟨⟨β ∘ Sum.inl, fun j ↦ hβ (Sum.inl j), hc1, rfl⟩,
      ⟨β ∘ Sum.inr, fun j ↦ hβ (Sum.inr j), hc2, ?_⟩⟩
    ext k
    have hk := hc3 k
    have hadd : (Z.center + WithLp.toLp 2 (Z.gen *ᵥ (β ∘ Sum.inl))).ofLp =
        Z.center.ofLp + Z.gen *ᵥ (β ∘ Sum.inl) := rfl
    have hmul : (M *ᵥ (Z.center + WithLp.toLp 2 (Z.gen *ᵥ (β ∘ Sum.inl))).ofLp) k =
        (M *ᵥ Z.center.ofLp) k + ((M * Z.gen) *ᵥ (β ∘ Sum.inl)) k := by
      rw [hadd, Matrix.mulVec_add, Pi.add_apply, ← Matrix.mulVec_mulVec]
    change Y.center k + (Y.gen *ᵥ (β ∘ Sum.inr)) k =
      (M *ᵥ (Z.center + WithLp.toLp 2 (Z.gen *ᵥ (β ∘ Sum.inl))).ofLp) k
    linarith
  · rintro ⟨⟨β₁, hβ₁, hc₁, rfl⟩, ⟨β₂, hβ₂, hc₂, hy⟩⟩
    refine ⟨Sum.elim β₁ β₂, sumElim_mem_unitBox_iff.mpr ⟨hβ₁, hβ₂⟩, ?_, ?_⟩
    · ext row
      have h1 : Sum.elim β₁ β₂ ∘ Sum.inl = β₁ := rfl
      have h2 : Sum.elim β₁ β₂ ∘ Sum.inr = β₂ := rfl
      rcases row with (m₁ | m₂) | k
      · simpa [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, h1, h2] using
          congr_arg (fun v ↦ v m₁) hc₁
      · simpa [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, h1, h2] using
          congr_arg (fun v ↦ v m₂) hc₂
      · have hk := congr_arg (fun v : EuclideanSpace ℝ κ ↦ v k) hy
        have hadd : (Z.center + WithLp.toLp 2 (Z.gen *ᵥ β₁)).ofLp =
            Z.center.ofLp + Z.gen *ᵥ β₁ := rfl
        have hmul : (M *ᵥ (Z.center + WithLp.toLp 2 (Z.gen *ᵥ β₁)).ofLp) k =
            (M *ᵥ Z.center.ofLp) k + ((M * Z.gen) *ᵥ β₁) k := by
          rw [hadd, Matrix.mulVec_add, Pi.add_apply, ← Matrix.mulVec_mulVec]
        change Y.center k + (Y.gen *ᵥ β₂) k =
          (M *ᵥ (Z.center + WithLp.toLp 2 (Z.gen *ᵥ β₁)).ofLp) k at hk
        simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.fromCols_mulVec,
          Matrix.neg_mulVec, h1, h2, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
        linarith
    · ext i
      have h1 : Sum.elim β₁ β₂ ∘ Sum.inl = β₁ := rfl
      simp [Matrix.fromCols_mulVec, h1]

end Operations

end ConstrainedZonotope

/-! ### $\ell_\infty$ Radius, Minimal Enclosing Hypercubes, and Euclidean Disjointness -/

section RadiusBasic

variable {ι ξ μ : Type*}

/-- The $\ell_\infty$ radius $\mathrm{rad}(S, c) = \sup_{x \in S} \|x - c\|_\infty$ of a set
`S ⊆ EuclideanSpace ℝ ι` around a reference point `c` (equal to `0` when `S = ∅`). -/
noncomputable def setRadius [Fintype ι] (S : Set (EuclideanSpace ℝ ι))
    (c : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if S.Nonempty then sSup ((fun x : EuclideanSpace ℝ ι ↦ ‖(x - c).ofLp‖) '' S) else 0

theorem setRadius_eq_sSup_of_nonempty [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    (hS : S.Nonempty) (c : EuclideanSpace ℝ ι) :
    setRadius S c = sSup ((fun x : EuclideanSpace ℝ ι ↦ ‖(x - c).ofLp‖) '' S) := by
  classical
  change (if S.Nonempty then sSup ((fun x : EuclideanSpace ℝ ι ↦ ‖(x - c).ofLp‖) '' S) else 0) = _
  exact ite_eq_left_iff.mpr fun h ↦ (h hS).elim

theorem setRadius_eq_zero_of_not_nonempty [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    (hS : ¬ S.Nonempty) (c : EuclideanSpace ℝ ι) :
    setRadius S c = 0 := by
  classical
  change (if S.Nonempty then sSup ((fun x : EuclideanSpace ℝ ι ↦ ‖(x - c).ofLp‖) '' S) else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ (hS h).elim

@[simp]
theorem setRadius_empty [Fintype ι] (c : EuclideanSpace ℝ ι) :
    setRadius (∅ : Set (EuclideanSpace ℝ ι)) c = 0 :=
  setRadius_eq_zero_of_not_nonempty Set.not_nonempty_empty c

/-- `setRadius S c` is always nonnegative. -/
theorem setRadius_nonneg [Fintype ι] (S : Set (EuclideanSpace ℝ ι)) (c : EuclideanSpace ℝ ι) :
    0 ≤ setRadius S c := by
  by_cases hne : S.Nonempty
  · rw [setRadius_eq_sSup_of_nonempty hne]
    exact Real.sSup_nonneg fun r ⟨x, _, hr⟩ ↦ hr ▸ norm_nonneg _
  · rw [setRadius_eq_zero_of_not_nonempty hne]

/-- For a bounded set `S`, every `x ∈ S` satisfies `‖(x - c).ofLp‖ ≤ setRadius S c`. -/
theorem pi_norm_sub_le_setRadius [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    (hS : Bornology.IsBounded S) (c : EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ S) :
    ‖(x - c).ofLp‖ ≤ setRadius S c := by
  rw [setRadius_eq_sSup_of_nonempty ⟨x, hx⟩]
  obtain ⟨R, hR⟩ := hS.subset_closedBall c
  refine le_csSup ⟨R, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyd : ‖y - c‖ ≤ R := by simpa [dist_eq_norm] using hR hy
  refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) hyd)).mpr fun i ↦ ?_
  calc ‖(y - c).ofLp i‖
      ≤ ‖y - c‖ := PiLp.norm_apply_le (y - c) i
    _ ≤ R := hyd

/-- Coordinatewise bound `|x i - c i| ≤ setRadius S c` for `x ∈ S` when `S` is bounded. -/
theorem abs_sub_le_setRadius [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    (hS : Bornology.IsBounded S) (c : EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ S)
    (i : ι) :
    |x i - c i| ≤ setRadius S c :=
  (norm_le_pi_norm (x - c).ofLp i).trans (pi_norm_sub_le_setRadius hS c hx)

/-- Every bounded set `S` is contained in `hypercubeSet c (setRadius S c)`. -/
theorem subset_hypercubeSet_setRadius [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    (hS : Bornology.IsBounded S) (c : EuclideanSpace ℝ ι) :
    S ⊆ hypercubeSet c (setRadius S c) :=
  fun _ hx i ↦ abs_sub_le_setRadius hS c hx i

/-- Minimality of `setRadius S c`: for any `0 ≤ Δ`, `S ⊆ hypercubeSet c Δ` implies
`setRadius S c ≤ Δ`. -/
theorem setRadius_le_of_subset_hypercubeSet [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    {c : EuclideanSpace ℝ ι} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hsub : S ⊆ hypercubeSet c Δ) :
    setRadius S c ≤ Δ := by
  by_cases hne : S.Nonempty
  · rw [setRadius_eq_sSup_of_nonempty hne]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_hypercubeSet_iff_pi_norm_le hΔ).mp (hsub hx)
  · rw [setRadius_eq_zero_of_not_nonempty hne]
    exact hΔ

/-- Euclidean error bound `‖c - x‖ ≤ √|ι| * setRadius S c` for `x ∈ S` on a bounded set `S`. -/
theorem norm_center_sub_le_sqrt_mul_setRadius [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    (hS : Bornology.IsBounded S) (c : EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ S) :
    ‖c - x‖ ≤ Real.sqrt (Fintype.card ι) * setRadius S c :=
  norm_center_sub_le_sqrt_card_mul_of_mem_hypercubeSet (setRadius_nonneg S c)
    (subset_hypercubeSet_setRadius hS c hx)

/-- Monotonicity of `setRadius` under set inclusion into a bounded set. -/
theorem setRadius_mono [Fintype ι] {S₁ S₂ : Set (EuclideanSpace ℝ ι)}
    (hS₂ : Bornology.IsBounded S₂) (hsub : S₁ ⊆ S₂) (c : EuclideanSpace ℝ ι) :
    setRadius S₁ c ≤ setRadius S₂ c :=
  setRadius_le_of_subset_hypercubeSet (setRadius_nonneg S₂ c)
    (hsub.trans (subset_hypercubeSet_setRadius hS₂ c))

/-- The $\ell_\infty$ radius $\mathrm{rad}(Z) = \sup_{p \in Z} \|c_z - p\|_\infty$ of a centered
zonotope `Z`. -/
noncomputable def CenteredZonotope.radius [Fintype ι] [Fintype ξ] (Z : CenteredZonotope ι ξ) : ℝ :=
  setRadius Z.toSet Z.center

/-- The $\ell_\infty$ radius $\mathrm{rad}(Z) = \sup_{p \in Z} \|c_z - p\|_\infty$ of a constrained
zonotope `Z`. -/
noncomputable def ConstrainedZonotope.radius [Fintype ι] [Fintype ξ]
    (Z : ConstrainedZonotope ι ξ μ) : ℝ :=
  setRadius Z.toSet Z.center

theorem CenteredZonotope.radius_def [Fintype ι] [Fintype ξ] (Z : CenteredZonotope ι ξ) :
    Z.radius = setRadius Z.toSet Z.center := by rfl

theorem ConstrainedZonotope.radius_def [Fintype ι] [Fintype ξ] (Z : ConstrainedZonotope ι ξ μ) :
    Z.radius = setRadius Z.toSet Z.center := by rfl

/-- `Z.radius` is nonnegative for every centered zonotope `Z`. -/
theorem CenteredZonotope.radius_nonneg [Fintype ι] [Fintype ξ] (Z : CenteredZonotope ι ξ) :
    0 ≤ Z.radius :=
  setRadius_nonneg _ _

/-- `Z.radius` is nonnegative for every constrained zonotope `Z`. -/
theorem ConstrainedZonotope.radius_nonneg [Fintype ι] [Fintype ξ] (Z : ConstrainedZonotope ι ξ μ) :
    0 ≤ Z.radius :=
  setRadius_nonneg _ _

/-- Two centered zonotopes sharing the same generator matrix have identical radii. -/
theorem CenteredZonotope.radius_eq_of_gen_eq [Fintype ι] [Fintype ξ]
    (Z₁ Z₂ : CenteredZonotope ι ξ) (hG : Z₁.gen = Z₂.gen) :
    Z₁.radius = Z₂.radius := by
  rw [CenteredZonotope.radius_def, CenteredZonotope.radius_def,
    setRadius_eq_sSup_of_nonempty Z₁.toSet_nonempty,
    setRadius_eq_sSup_of_nonempty Z₂.toSet_nonempty]
  congr 1
  ext r
  simp only [Set.mem_image, CenteredZonotope.mem_toSet_iff]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    refine ⟨Z₂.center + WithLp.toLp 2 (Z₂.gen *ᵥ β), ⟨β, hβ, rfl⟩, ?_⟩
    simp [hG]
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    refine ⟨Z₁.center + WithLp.toLp 2 (Z₁.gen *ᵥ β), ⟨β, hβ, rfl⟩, ?_⟩
    simp [hG]

/-- Exact row-$\ell_1$ formula for the radius of a centered zonotope:
$\mathrm{rad}\langle c, G \rangle = \sup_{i \in \iota} \sum_{j \in \xi} |G_{i,j}|$ (0 if $\iota$ is
empty). -/
theorem CenteredZonotope.radius_eq_rowL1Sup [Fintype ι] [Fintype ξ] (Z : CenteredZonotope ι ξ) :
    Z.radius =
      if hι : (Finset.univ : Finset ι).Nonempty then
        Finset.univ.sup' hι (fun i : ι ↦ ∑ j : ξ, |Z.gen i j|)
      else 0 := by
  split_ifs with hι
  · apply le_antisymm
    · rw [CenteredZonotope.radius_def]
      refine setRadius_le_of_subset_hypercubeSet ?_ ?_
      · obtain ⟨i₀, hi₀⟩ := hι
        exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.le_sup' (fun i : ι ↦ ∑ j : ξ, |Z.gen i j|) hi₀)
      · rintro _ ⟨β, hβ, rfl⟩ i
        simp only [PiLp.add_apply, add_sub_cancel_left]
        calc |(Z.gen *ᵥ β) i|
            = |∑ j : ξ, Z.gen i j * β j| := rfl
          _ ≤ ∑ j : ξ, |Z.gen i j * β j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : ξ, |Z.gen i j| * |β j| := by simp_rw [abs_mul]
          _ ≤ ∑ j : ξ, |Z.gen i j| * 1 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hβ j) (abs_nonneg _)
          _ = ∑ j : ξ, |Z.gen i j| := by simp
          _ ≤ Finset.univ.sup' hι (fun k : ι ↦ ∑ j : ξ, |Z.gen k j|) :=
              Finset.le_sup' (fun k : ι ↦ ∑ j : ξ, |Z.gen k j|) (Finset.mem_univ i)
    · refine Finset.sup'_le hι _ fun i₀ _ ↦ ?_
      let β : ξ → ℝ := fun j ↦ if 0 ≤ Z.gen i₀ j then 1 else -1
      have hβ : β ∈ unitBox ξ := fun j ↦ by
        dsimp [β]; split_ifs <;> norm_num
      have hx : Z.center + WithLp.toLp 2 (Z.gen *ᵥ β) ∈ Z.toSet := ⟨β, hβ, rfl⟩
      have hval : |(Z.center + WithLp.toLp 2 (Z.gen *ᵥ β)) i₀ - Z.center i₀| =
          ∑ j : ξ, |Z.gen i₀ j| := by
        simp only [PiLp.add_apply, add_sub_cancel_left, Matrix.mulVec, dotProduct]
        have hsum : ∑ j : ξ, Z.gen i₀ j * β j = ∑ j : ξ, |Z.gen i₀ j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [β]
          split_ifs with hpos
          · rw [mul_one, abs_of_nonneg hpos]
          · rw [mul_neg_one, abs_of_neg (not_le.mp hpos)]
        rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      rw [← hval, CenteredZonotope.radius_def]
      exact abs_sub_le_setRadius Z.isCompact_toSet.isBounded Z.center hx i₀
  · have hemp : IsEmpty ι := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hι
      exact hι
    refine le_antisymm ?_ Z.radius_nonneg
    rw [CenteredZonotope.radius_def]
    exact setRadius_le_of_subset_hypercubeSet le_rfl fun x _ i ↦ (IsEmpty.false i).elim

/-- Minimal enclosing hypercube characterization for a centered zonotope (`0 ≤ Δ`):
`Z.toSet ⊆ hypercubeSet Z.center Δ ↔ Z.radius ≤ Δ`. -/
theorem CenteredZonotope.subset_hypercubeSet_iff [Fintype ι] [Fintype ξ]
    (Z : CenteredZonotope ι ξ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Z.toSet ⊆ hypercubeSet Z.center Δ ↔ Z.radius ≤ Δ := by
  rw [CenteredZonotope.radius_def]
  exact ⟨setRadius_le_of_subset_hypercubeSet hΔ,
    fun h ↦ (subset_hypercubeSet_setRadius Z.isCompact_toSet.isBounded Z.center).trans
      (hypercubeSet_mono Z.center h)⟩

/-- Every centered zonotope `Z` is contained in `hypercubeSet Z.center Z.radius`. -/
theorem CenteredZonotope.subset_hypercubeSet_radius [Fintype ι] [Fintype ξ]
    (Z : CenteredZonotope ι ξ) :
    Z.toSet ⊆ hypercubeSet Z.center Z.radius :=
  subset_hypercubeSet_setRadius Z.isCompact_toSet.isBounded Z.center

/-- Every constrained zonotope `Z` is contained in `hypercubeSet Z.center Z.radius`. -/
theorem ConstrainedZonotope.subset_hypercubeSet_radius [Fintype ι] [Fintype ξ]
    (Z : ConstrainedZonotope ι ξ μ) :
    Z.toSet ⊆ hypercubeSet Z.center Z.radius :=
  subset_hypercubeSet_setRadius Z.isCompact_toSet.isBounded Z.center

/-- When the generator matrix `Z.gen` has at most one nonzero row per column (for instance when
`Z.gen` is diagonal or has disjoint column supports across rows), `Z.toSet` contains
`hypercubeSet Z.center r` whenever every row $\ell_1$ norm is at least `r`. -/
theorem CenteredZonotope.hypercubeSet_subset_of_row_disjoint [Fintype ξ]
    (Z : CenteredZonotope ι ξ)
    (hdisj : ∀ j : ξ, ∀ i₁ i₂ : ι, i₁ ≠ i₂ → Z.gen i₁ j ≠ 0 → Z.gen i₂ j = 0)
    {r : ℝ} (hr : ∀ i : ι, r ≤ ∑ j : ξ, |Z.gen i j|) :
    hypercubeSet Z.center r ⊆ Z.toSet := by
  classical
  intro x hx
  by_cases hne : Nonempty ι
  · obtain ⟨i_witness⟩ := hne
    rcases le_or_gt 0 r with _ | hrneg
    · let β' : ξ → ℝ := fun j ↦
        if hj : ∃ i : ι, Z.gen i j ≠ 0 then
          let i := Classical.choose hj
          let s := ∑ k : ξ, |Z.gen i k|
          ((x i - Z.center i) / s) * (if 0 ≤ Z.gen i j then 1 else -1)
        else 0
      refine ⟨β', fun j ↦ ?_, ?_⟩
      · dsimp only [β']
        split_ifs with hj hpos
        · set i := Classical.choose hj
          have hgi : Z.gen i j ≠ 0 := Classical.choose_spec hj
          have hspos : 0 < ∑ k : ξ, |Z.gen i k| :=
            Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j, Finset.mem_univ j, abs_pos.mpr hgi⟩
          rw [mul_one, abs_div, abs_of_pos hspos, div_le_one hspos]
          exact (hx i).trans (hr i)
        · set i := Classical.choose hj
          have hgi : Z.gen i j ≠ 0 := Classical.choose_spec hj
          have hspos : 0 < ∑ k : ξ, |Z.gen i k| :=
            Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j, Finset.mem_univ j, abs_pos.mpr hgi⟩
          rw [mul_neg_one, abs_neg, abs_div, abs_of_pos hspos, div_le_one hspos]
          exact (hx i).trans (hr i)
        · simp
      · ext i₀
        simp only [PiLp.add_apply, Matrix.mulVec, dotProduct]
        have hterm : ∀ j : ξ, Z.gen i₀ j * β' j =
            if ∑ k : ξ, |Z.gen i₀ k| = 0 then 0
            else ((x i₀ - Z.center i₀) / ∑ k : ξ, |Z.gen i₀ k|) * |Z.gen i₀ j| := by
          intro j
          by_cases hgi₀ : Z.gen i₀ j = 0
          · simp [hgi₀]
          · have hj : ∃ i : ι, Z.gen i j ≠ 0 := ⟨i₀, hgi₀⟩
            have hi_eq : Classical.choose hj = i₀ := by
              by_contra hne'
              exact hgi₀ (hdisj j (Classical.choose hj) i₀ hne' (Classical.choose_spec hj))
            have hs_ne : ∑ k : ξ, |Z.gen i₀ k| ≠ 0 :=
              (Finset.sum_pos' (fun _ _ ↦ abs_nonneg _)
                ⟨j, Finset.mem_univ j, abs_pos.mpr hgi₀⟩).ne'
            have hβj : β' j =
                ((x i₀ - Z.center i₀) / ∑ k : ξ, |Z.gen i₀ k|) *
                  (if 0 ≤ Z.gen i₀ j then 1 else -1) := by
              simp only [β', dite_eq_left_iff.mpr fun h ↦ (h hj).elim, hi_eq]
            rw [hβj, ite_eq_right_iff.mpr fun h ↦ (hs_ne h).elim]
            split_ifs with hpos
            · rw [mul_one, abs_of_nonneg hpos]; ring
            · rw [mul_neg_one, abs_of_neg (not_le.mp hpos)]; ring
        simp_rw [hterm]
        by_cases hs0 : ∑ k : ξ, |Z.gen i₀ k| = 0
        · simp only [hs0, ↓reduceIte, Finset.sum_const_zero, add_zero]
          have hx0 : |x i₀ - Z.center i₀| ≤ 0 := (hx i₀).trans ((hr i₀).trans_eq hs0)
          exact (sub_eq_zero.mp (abs_nonpos_iff.mp hx0)).symm
        · simp only [hs0, ↓reduceIte, ← Finset.mul_sum]
          have hcancel : (x i₀ - Z.center i₀) / (∑ k : ξ, |Z.gen i₀ k|) *
              (∑ k : ξ, |Z.gen i₀ k|) = x i₀ - Z.center i₀ := div_mul_cancel₀ _ hs0
          linarith
    · exfalso
      have hbad := (abs_nonneg (x i_witness - Z.center i_witness)).trans (hx i_witness)
      linarith
  · rw [not_nonempty_iff] at hne
    refine ⟨0, zero_mem_unitBox ξ, ?_⟩
    ext i
    exact (IsEmpty.false i).elim

/-- Euclidean norm bound `‖Z.center - p‖ ≤ √|ι| * Z.radius` for any point `p ∈ Z.toSet` of a
centered zonotope. -/
theorem CenteredZonotope.norm_sub_center_le_sqrt_mul_radius [Fintype ι] [Fintype ξ]
    (Z : CenteredZonotope ι ξ) {p : EuclideanSpace ℝ ι} (hp : p ∈ Z.toSet) :
    ‖Z.center - p‖ ≤ Real.sqrt (Fintype.card ι) * Z.radius :=
  norm_center_sub_le_sqrt_mul_setRadius Z.isCompact_toSet.isBounded Z.center hp

/-- Euclidean norm bound `‖Z.center - p‖ ≤ √|ι| * Z.radius` for any point `p ∈ Z.toSet` of a
constrained zonotope. -/
theorem ConstrainedZonotope.norm_sub_center_le_sqrt_mul_radius [Fintype ι] [Fintype ξ]
    (Z : ConstrainedZonotope ι ξ μ) {p : EuclideanSpace ℝ ι} (hp : p ∈ Z.toSet) :
    ‖Z.center - p‖ ≤ Real.sqrt (Fintype.card ι) * Z.radius :=
  norm_center_sub_le_sqrt_mul_setRadius Z.isCompact_toSet.isBounded Z.center hp

/-- Sufficient Euclidean center-separation criterion for disjointness: if `S₁ ⊆ hypercubeSet c₁ r₁`
and `S₂ ⊆ hypercubeSet c₂ r₂` with `0 ≤ r₁`, `0 ≤ r₂`, and `√|ι| * (r₁ + r₂) < ‖c₁ - c₂‖`, then
`S₁ ∩ S₂ = ∅`. -/
theorem disjoint_of_center_dist_gt_sqrt_mul_radius_add [Fintype ι]
    {S₁ S₂ : Set (EuclideanSpace ℝ ι)} {c₁ c₂ : EuclideanSpace ℝ ι} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hS₁ : S₁ ⊆ hypercubeSet c₁ r₁) (hS₂ : S₂ ⊆ hypercubeSet c₂ r₂)
    (hdist : Real.sqrt (Fintype.card ι) * (r₁ + r₂) < ‖c₁ - c₂‖) :
    S₁ ∩ S₂ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨hp₁, hp₂⟩
  have h1 : ‖c₁ - p‖ ≤ Real.sqrt (Fintype.card ι) * r₁ :=
    norm_center_sub_le_sqrt_card_mul_of_mem_hypercubeSet hr₁ (hS₁ hp₁)
  have h2 : ‖p - c₂‖ ≤ Real.sqrt (Fintype.card ι) * r₂ :=
    norm_sub_le_sqrt_card_mul_of_mem_hypercubeSet hr₂ (hS₂ hp₂)
  have htri : ‖c₁ - c₂‖ ≤ ‖c₁ - p‖ + ‖p - c₂‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (c₁ - p) (p - c₂)
  linarith

end RadiusBasic

end Convex
