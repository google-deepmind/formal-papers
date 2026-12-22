module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.Tomography.Basic

/-!
# Centered Symmetry, Concentric Symmetry, and Inverse Homothety of Sets

Point-reflection symmetry about an explicit center, concentric central symmetry of pairs of sets,
inverse homothety with explicit center and positive ratio, and the parallel supporting hyperplane
section conjecture for convex bodies in Euclidean space under standard Lean axioms.

## Main declarations

- `Convex.IsSymmetricAbout`, `Convex.exists_isSymmetricAbout_iff`,
  `Convex.eq_of_isSymmetricAbout_of_isBounded`, `Convex.vadd_eq_neg_iff_isSymmetricAbout`,
  `Convex.isTranslateSet_neg_iff_isCentrallySymmetric`,
  `Convex.isTranslateSet_neg_left_iff_isCentrallySymmetric`.
- `Convex.AreConcentricSymmetric`, `Convex.AreConcentricSymmetric.isCentrallySymmetric_left`,
  `Convex.AreConcentricSymmetric.isCentrallySymmetric_right`, `Convex.AreConcentricSymmetric.symm`,
  `Convex.areConcentricSymmetric_vadd_iff`.
- `Convex.IsInverseHomotheticWith`, `Convex.IsInverseHomotheticSet`,
  `Convex.isInverseHomotheticSet_iff_isHomotheticSet_neg`,
  `Convex.diam_eq_mul_of_isInverseHomotheticWith`, `Convex.eq_and_eq_of_isInverseHomotheticWith`.
- `Convex.ParallelSupportSectionHomothetyConjecture`,
  `Convex.exists_isInverseHomotheticWith_one_of_isSymmetricAbout`,
  `Convex.exists_isInverseHomotheticWith_one_of_areConcentricSymmetric`,
  `Convex.exists_isInverseHomotheticWith_of_areConcentricSymmetric`,
  `Convex.exists_parallel_supportingHyperplanes_of_isConvexBody`,
  `Convex.exists_isInverseHomotheticWith_and_parallel_supportingHyperplanes_of_isConvexBody`.

## Source correspondence

- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2014 (central symmetry, homotheties, and supporting hyperplanes).
- E. Morales-Amaya, J. Jerónimo-Castro, and D. J. Verdusco-Hernández, *A characterization of
  centrally symmetric convex bodies in terms of visual cones*, Adv. Geom. 23 (2023), 93–98
  (Conjecture 1).

## References

* E. Morales-Amaya, J. Jerónimo-Castro, D. J. Verdusco-Hernández, *A characterization of
  centrally symmetric convex bodies in terms of visual cones*, arXiv:2108.01732 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open InnerProductSpace Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Point reflection symmetry and concentric central symmetry -/

section AddCommGroup

variable {E : Type*} [AddCommGroup E]

/-- Subset $M \subseteq E$ is symmetric about $c \in E$ if $(x \mapsto 2c - x)(M) = M$. -/
def IsSymmetricAbout (c : E) (M : Set E) : Prop := (fun x : E ↦ 2 • c - x) '' M = M

theorem isSymmetricAbout_def (c : E) (M : Set E) :
    IsSymmetricAbout c M = ((fun x : E ↦ 2 • c - x) '' M = M) := by rw [IsSymmetricAbout]

@[simp, grind =]
theorem isSymmetricAbout_iff {c : E} {M : Set E} :
    IsSymmetricAbout c M ↔ (fun x : E ↦ 2 • c - x) '' M = M := by rw [IsSymmetricAbout]

/-- Pointwise characterization of symmetry about $c$ via the involution $x \mapsto 2c - x$. -/
theorem isSymmetricAbout_iff_forall {c : E} {M : Set E} :
    IsSymmetricAbout c M ↔ ∀ x ∈ M, 2 • c - x ∈ M := by
  rw [isSymmetricAbout_iff]
  exact ⟨fun h x hx ↦ h ▸ ⟨x, hx, rfl⟩, fun h ↦ by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx,
      fun hy ↦ ⟨2 • c - y, h y hy, sub_sub_cancel _ _⟩⟩⟩

/-- Existence of a symmetry center $c$ is equivalent to `PaperLib.Convex.IsCentrallySymmetric`. -/
theorem exists_isSymmetricAbout_iff {M : Set E} :
    (∃ c : E, IsSymmetricAbout c M) ↔ PaperLib.Convex.IsCentrallySymmetric M := by
  simp only [isSymmetricAbout_iff, PaperLib.Convex.isCentrallySymmetric_iff]

/-- Every set symmetric about $c$ is centrally symmetric. -/
theorem IsSymmetricAbout.isCentrallySymmetric {c : E} {M : Set E} (h : IsSymmetricAbout c M) :
    PaperLib.Convex.IsCentrallySymmetric M := exists_isSymmetricAbout_iff.mp ⟨c, h⟩

/-- Symmetry about the origin $0$ is equivalent to $-M = M$. -/
theorem isSymmetricAbout_zero_iff {M : Set E} : IsSymmetricAbout (0 : E) M ↔ -M = M := by
  rw [isSymmetricAbout_iff, show (fun x : E ↦ 2 • (0 : E) - x) = Neg.neg by ext x; simp,
    image_neg_eq_neg]

/-- Translating $M$ by $v$ shifts its symmetry center $c$ to $v + c$. -/
theorem IsSymmetricAbout.vadd {c : E} {M : Set E} (h : IsSymmetricAbout c M) (v : E) :
    IsSymmetricAbout (v +ᵥ c) (v +ᵥ M) := by
  rw [isSymmetricAbout_iff_forall] at h ⊢
  rintro _ ⟨x, hx, rfl⟩; exact ⟨2 • c - x, h x hx, by simp only [vadd_eq_add, two_smul]; abel⟩

/-- Translation invariance of `Convex.IsSymmetricAbout`. -/
theorem isSymmetricAbout_vadd_iff (v c : E) (M : Set E) :
    IsSymmetricAbout (v +ᵥ c) (v +ᵥ M) ↔ IsSymmetricAbout c M :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

/-- Subsets $K, L \subseteq E$ are concentric and centrally symmetric if they share a center $c$. -/
def AreConcentricSymmetric (K L : Set E) : Prop :=
  ∃ c : E, IsSymmetricAbout c K ∧ IsSymmetricAbout c L

theorem areConcentricSymmetric_def (K L : Set E) :
    AreConcentricSymmetric K L = ∃ c : E, IsSymmetricAbout c K ∧ IsSymmetricAbout c L := by
  rw [AreConcentricSymmetric]

theorem areConcentricSymmetric_iff {K L : Set E} :
    AreConcentricSymmetric K L ↔ ∃ c : E, IsSymmetricAbout c K ∧ IsSymmetricAbout c L := by
  rw [AreConcentricSymmetric]

/-- If $(K, L)$ are concentric and centrally symmetric, then $K$ is centrally symmetric. -/
theorem AreConcentricSymmetric.isCentrallySymmetric_left {K L : Set E}
    (h : AreConcentricSymmetric K L) : PaperLib.Convex.IsCentrallySymmetric K :=
  let ⟨_, hK, _⟩ := areConcentricSymmetric_iff.mp h; hK.isCentrallySymmetric

/-- If $(K, L)$ are concentric and centrally symmetric, then $L$ is centrally symmetric. -/
theorem AreConcentricSymmetric.isCentrallySymmetric_right {K L : Set E}
    (h : AreConcentricSymmetric K L) : PaperLib.Convex.IsCentrallySymmetric L :=
  let ⟨_, _, hL⟩ := areConcentricSymmetric_iff.mp h; hL.isCentrallySymmetric

/-- Symmetry of `Convex.AreConcentricSymmetric`. -/
@[symm]
theorem AreConcentricSymmetric.symm {K L : Set E} (h : AreConcentricSymmetric K L) :
    AreConcentricSymmetric L K :=
  let ⟨c, hK, hL⟩ := areConcentricSymmetric_iff.mp h; areConcentricSymmetric_iff.mpr ⟨c, hL, hK⟩

/-- Simultaneous translation preserves `Convex.AreConcentricSymmetric`. -/
theorem areConcentricSymmetric_vadd_iff (v : E) (K L : Set E) :
    AreConcentricSymmetric (v +ᵥ K) (v +ᵥ L) ↔ AreConcentricSymmetric K L := by
  simp only [areConcentricSymmetric_iff]
  refine ⟨fun ⟨c, hK, hL⟩ ↦ ⟨-v +ᵥ c, ?_, ?_⟩, fun ⟨c, hK, hL⟩ ↦ ⟨v +ᵥ c, hK.vadd v, hL.vadd v⟩⟩
  · simpa [vadd_vadd] using hK.vadd (-v)
  · simpa [vadd_vadd] using hL.vadd (-v)

end AddCommGroup

private lemma eq_zero_of_forall_add_mem_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Set E} (hM_ne : M.Nonempty) (hM_bdd : Bornology.IsBounded M) {w : E}
    (hstep : ∀ x ∈ M, x + w ∈ M) : w = 0 := by
  obtain ⟨x₀, hx₀⟩ := hM_ne
  have hk_mem : ∀ k : ℕ, x₀ + k • w ∈ M := fun k ↦ by
    induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact hstep _ ih
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hM_bdd; by_contra hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ‖w‖)
  have hdist := hC (hk_mem k) hx₀
  rw [dist_eq_norm, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg k)] at hdist
  linarith [(div_lt_iff₀ hw_pos).mp hk]

/-- A nonempty bounded subset of a real normed space has at most one center of symmetry. -/
theorem eq_of_isSymmetricAbout_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ : E} {M : Set E} (hM_ne : M.Nonempty) (hM_bdd : Bornology.IsBounded M)
    (h₁ : IsSymmetricAbout c₁ M) (h₂ : IsSymmetricAbout c₂ M) : c₁ = c₂ := by
  have h₁' := isSymmetricAbout_iff_forall.mp h₁
  have h₂' := isSymmetricAbout_iff_forall.mp h₂
  have hzero : (2 : ℝ) • (c₂ - c₁) = 0 :=
    eq_zero_of_forall_add_mem_of_isBounded hM_ne hM_bdd fun x hx ↦ by
      have hmem := h₂' (2 • c₁ - x) (h₁' x hx)
      rwa [← show 2 • c₂ - (2 • c₁ - x) = x + (2 : ℝ) • (c₂ - c₁) by
        rw [two_smul ℝ, two_smul ℕ, two_smul ℕ]; abel]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left two_ne_zero)).symm

/-- Translation $v + \Lambda = -\Lambda$ holds iff $\Lambda$ is symmetric about $-\frac{1}{2}v$. -/
theorem vadd_eq_neg_iff_isSymmetricAbout {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E)
    (Λ : Set E) : v +ᵥ Λ = -Λ ↔ IsSymmetricAbout ((2⁻¹ : ℝ) • (-v)) Λ := by
  have htwo : 2 • ((2⁻¹ : ℝ) • (-v)) = -v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul]; norm_num
  rw [isSymmetricAbout_iff_forall]
  refine ⟨fun hv x hx ↦ ?_, fun hsym ↦ ?_⟩
  · have hmem : v + x ∈ -Λ := hv ▸ vadd_mem_vadd_set hx
    rw [mem_neg, neg_add_rev, add_comm] at hmem; rwa [htwo, sub_eq_add_neg]
  · ext y; simp only [mem_vadd_set, vadd_eq_add, mem_neg]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hny ↦ ⟨2 • ((2⁻¹ : ℝ) • (-v)) - (-y), hsym (-y) hny, ?_⟩⟩
    · have hmem := hsym x hx; rwa [htwo, ← show -(v + x) = -v - x by abel, hxy] at hmem
    · rw [htwo]; abel

/-- In a real vector space, $-\Lambda$ is a translate of $\Lambda$ iff $\Lambda$ is centrally
symmetric. -/
theorem isTranslateSet_neg_iff_isCentrallySymmetric {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Λ : Set E) : IsTranslateSet Λ (-Λ) ↔ PaperLib.Convex.IsCentrallySymmetric Λ := by
  rw [isTranslateSet_iff, ← exists_isSymmetricAbout_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨(2⁻¹ : ℝ) • (-v), (vadd_eq_neg_iff_isSymmetricAbout v Λ).mp hv.symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨-(2 • c), ?_⟩⟩
  symm; rw [vadd_eq_neg_iff_isSymmetricAbout]
  have hc_eq : (2⁻¹ : ℝ) • (- -(2 • c)) = c := by
    rw [neg_neg, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul]; norm_num
  rwa [hc_eq]

/-- In a real vector space, $\Lambda$ is a translate of $-\Lambda$ iff $\Lambda$ is centrally
symmetric. -/
theorem isTranslateSet_neg_left_iff_isCentrallySymmetric {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Λ : Set E) : IsTranslateSet (-Λ) Λ ↔ PaperLib.Convex.IsCentrallySymmetric Λ :=
  isTranslateSet_comm.trans (isTranslateSet_neg_iff_isCentrallySymmetric Λ)

/-! ### 2. Inverse homothety with center and ratio -/

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Subset $B$ is inversely homothetic to $A$ with center $c \in E$ and ratio $r > 0$ if
$B = \{c - r (z - c) \mid z \in A\}$. -/
def IsInverseHomotheticWith (c : E) (r : ℝ) (A B : Set E) : Prop :=
  0 < r ∧ B = (fun z : E ↦ c - r • (z - c)) '' A

theorem isInverseHomotheticWith_def (c : E) (r : ℝ) (A B : Set E) :
    IsInverseHomotheticWith c r A B = (0 < r ∧ B = (fun z : E ↦ c - r • (z - c)) '' A) := by
  rw [IsInverseHomotheticWith]

@[simp, grind =]
theorem isInverseHomotheticWith_iff {c : E} {r : ℝ} {A B : Set E} :
    IsInverseHomotheticWith c r A B ↔ 0 < r ∧ B = (fun z : E ↦ c - r • (z - c)) '' A := by
  rw [IsInverseHomotheticWith]

/-- Subsets $A, B \subseteq E$ are inversely homothetic if `IsInverseHomotheticWith c r A B` holds
for some center $c \in E$ and ratio $r > 0$. -/
def IsInverseHomotheticSet (A B : Set E) : Prop := ∃ c : E, ∃ r : ℝ, IsInverseHomotheticWith c r A B

theorem isInverseHomotheticSet_def (A B : Set E) :
    IsInverseHomotheticSet A B = ∃ c : E, ∃ r : ℝ, IsInverseHomotheticWith c r A B := by
  rw [IsInverseHomotheticSet]

theorem isInverseHomotheticSet_iff {A B : Set E} :
    IsInverseHomotheticSet A B ↔ ∃ c : E, ∃ r : ℝ, IsInverseHomotheticWith c r A B := by
  rw [IsInverseHomotheticSet]

private lemma smul_neg_set_eq (r : ℝ) (A : Set E) : r • (-A) = (-r) • A := by
  ext y; simp only [mem_smul_set, mem_neg]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨-z, by simpa using hz, by rw [← hzy]; module⟩,
    fun ⟨z, hz, hzy⟩ ↦ ⟨-z, by simpa using hz, by rw [← hzy]; module⟩⟩

private lemma image_inverseHomothety_eq_vadd_smul_neg (c : E) (r : ℝ) (A : Set E) :
    (fun z : E ↦ c - r • (z - c)) '' A = ((1 + r) • c) +ᵥ (r • (-A)) := by
  ext y; simp only [Set.mem_image, mem_vadd_set, mem_smul_set, mem_neg, vadd_eq_add]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨r • (-z), ⟨-z, by simpa using hz, rfl⟩, by rw [← hzy]; module⟩,
    fun ⟨_, ⟨w, hw, rfl⟩, hwy⟩ ↦ ⟨-w, hw, by rw [← hwy]; module⟩⟩

/-- Subset $B$ is inversely homothetic to $A$ iff $B$ is positively homothetic to $-A$. -/
theorem isInverseHomotheticSet_iff_isHomotheticSet_neg {A B : Set E} :
    IsInverseHomotheticSet A B ↔ IsHomotheticSet (-A) B := by
  simp only [isInverseHomotheticSet_iff, isInverseHomotheticWith_iff, isHomotheticSet_iff]
  refine ⟨fun ⟨c, r, hr, hB⟩ ↦ ⟨(1 + r) • c, r, hr, ?_⟩, fun ⟨v, r, hr, hB⟩ ↦ ?_⟩
  · rwa [image_inverseHomothety_eq_vadd_smul_neg] at hB
  · have h1r : 1 + r ≠ 0 := by linarith
    exact ⟨(1 + r)⁻¹ • v, r, hr, by
      rwa [image_inverseHomothety_eq_vadd_smul_neg, smul_smul, mul_inv_cancel₀ h1r, one_smul]⟩

/-- Symmetry of `Convex.IsInverseHomotheticWith` with inverted ratio $r^{-1}$ and center $c$. -/
theorem IsInverseHomotheticWith.symm {c : E} {r : ℝ} {A B : Set E}
    (h : IsInverseHomotheticWith c r A B) : IsInverseHomotheticWith c r⁻¹ B A := by
  obtain ⟨hr, rfl⟩ := isInverseHomotheticWith_iff.mp h
  refine isInverseHomotheticWith_iff.mpr ⟨inv_pos.mpr hr, ?_⟩
  ext z; simp only [Set.mem_image]
  refine ⟨fun hz ↦ ⟨c - r • (z - c), ⟨z, hz, rfl⟩, ?_⟩, fun ⟨_, ⟨w, hw, rfl⟩, hwz⟩ ↦ ?_⟩
  · rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel
  · rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hwz
    exact (show w = z by calc w = c - -(w - c) := by abel
      _ = z := hwz) ▸ hw

/-- Symmetry of `Convex.IsInverseHomotheticSet`. -/
@[symm]
theorem IsInverseHomotheticSet.symm {A B : Set E} (h : IsInverseHomotheticSet A B) :
    IsInverseHomotheticSet B A :=
  let ⟨c, r, hcr⟩ := isInverseHomotheticSet_iff.mp h
  isInverseHomotheticSet_iff.mpr ⟨c, r⁻¹, hcr.symm⟩

/-- Inverse homothety with ratio $1$ is reflection across the center $c$. -/
theorem isInverseHomotheticWith_one_iff {c : E} {A B : Set E} :
    IsInverseHomotheticWith c 1 A B ↔ B = (fun z : E ↦ 2 • c - z) '' A := by
  rw [isInverseHomotheticWith_iff, and_iff_right one_pos,
    show (fun z : E ↦ c - (1 : ℝ) • (z - c)) = fun z : E ↦ 2 • c - z by
      ext z; rw [one_smul, two_smul]; abel]

/-- Self-inverse homothety with ratio $1$ about $c$ is equivalent to `Convex.IsSymmetricAbout c`. -/
theorem isInverseHomotheticWith_one_self_iff {c : E} {A : Set E} :
    IsInverseHomotheticWith c 1 A A ↔ IsSymmetricAbout c A := by
  rw [isInverseHomotheticWith_one_iff, isSymmetricAbout_iff, eq_comm]

end Module

/-- An inverse homothety with ratio $r > 0$ scales metric diameters by $r$. -/
theorem diam_eq_mul_of_isInverseHomotheticWith {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c : E} {r : ℝ} {A B : Set E} (h : IsInverseHomotheticWith c r A B) :
    Metric.diam B = r * Metric.diam A := by
  obtain ⟨hr, rfl⟩ := isInverseHomotheticWith_iff.mp h
  rw [image_inverseHomothety_eq_vadd_smul_neg, smul_neg_set_eq]
  have hvadd : ((1 + r) • c) +ᵥ ((-r) • A) = (fun x : E ↦ (1 + r) • c + x) '' ((-r) • A) :=
    Set.image_vadd.symm
  rw [hvadd, (isometry_add_left ((1 + r) • c)).diam_image, diam_smul₀, norm_neg,
    Real.norm_of_nonneg hr.le]

/-- For a bounded nontrivial subset $A$ of a real normed space, the center $c$ and ratio $r$ of an
inverse homothety from $A$ onto $B$ are uniquely determined. -/
theorem eq_and_eq_of_isInverseHomotheticWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ : E} {r₁ r₂ : ℝ} {A B : Set E} (hA_bdd : Bornology.IsBounded A) (hA_nt : A.Nontrivial)
    (h₁ : IsInverseHomotheticWith c₁ r₁ A B) (h₂ : IsInverseHomotheticWith c₂ r₂ A B) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ := hA_nt
  have hdiam_pos : 0 < Metric.diam A :=
    lt_of_lt_of_le (dist_pos.mpr ha_ne) (Metric.dist_le_diam_of_mem hA_bdd ha₁ ha₂)
  obtain rfl : r₁ = r₂ := mul_right_cancel₀ hdiam_pos.ne'
    ((diam_eq_mul_of_isInverseHomotheticWith h₁).symm.trans
      (diam_eq_mul_of_isInverseHomotheticWith h₂))
  refine ⟨?_, rfl⟩
  obtain ⟨hr, hB₁⟩ := isInverseHomotheticWith_iff.mp h₁
  obtain ⟨_, hB₂⟩ := isInverseHomotheticWith_iff.mp h₂
  rw [image_inverseHomothety_eq_vadd_smul_neg, smul_neg_set_eq] at hB₁ hB₂
  set S : Set E := (-r₁) • A
  have heqS : ((1 + r₁) • c₁) +ᵥ S = ((1 + r₁) • c₂) +ᵥ S := hB₁.symm.trans hB₂
  have hzero : (1 + r₁) • (c₁ - c₂) = 0 :=
    eq_zero_of_forall_add_mem_of_isBounded ⟨(-r₁) • a₁, smul_mem_smul_set ha₁⟩
      (hA_bdd.smul₀ (-r₁)) fun s hs ↦ by
        obtain ⟨t, ht, hts⟩ : (1 + r₁) • c₁ + s ∈ ((1 + r₁) • c₂) +ᵥ S :=
          heqS ▸ vadd_mem_vadd_set hs
        change (1 + r₁) • c₂ + t = (1 + r₁) • c₁ + s at hts
        exact (show s + (1 + r₁) • (c₁ - c₂) = t by
          calc s + (1 + r₁) • (c₁ - c₂) = ((1 + r₁) • c₁ + s) - (1 + r₁) • c₂ := by module
            _ = ((1 + r₁) • c₂ + t) - (1 + r₁) • c₂ := by rw [hts]
            _ = t := by abel) ▸ ht
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by linarith))

/-! ### 3. Parallel supporting hyperplane section conjecture and necessity -/

/-- Open conjecture on parallel supporting hyperplane sections (Morales-Amaya, Jerónimo-Castro,
and Verdusco-Hernández, Adv. Geom. 23 (2023), 93–98): for any convex bodies
$K, L \subseteq \mathbb{R}^n$ ($n \ge 3$) with $K \subseteq \mathrm{int}\,L$, if every pair of
distinct parallel supporting hyperplanes $H_1, H_2$ of $K$ cuts inversely homothetic sections
$H_1 \cap L$ and $H_2 \cap L$ with center on a segment joining contact points in $K \cap H_1$ and
$K \cap H_2$, then $K$ and $L$ are centrally symmetric and concentric. -/
def ParallelSupportSectionHomothetyConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (K L : Set (EuclideanSpace ℝ (Fin n))),
    IsConvexBody K → IsConvexBody L → K ⊆ interior L →
    (∀ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
      TauCeti.PDE.IsSupportingHyperplane K H₁ → TauCeti.PDE.IsSupportingHyperplane K H₂ →
      H₁ ≠ H₂ → (∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁) →
      ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, ∃ c ∈ segment ℝ k₁ k₂, ∃ r : ℝ,
        IsInverseHomotheticWith c r (H₁ ∩ L) (H₂ ∩ L)) → AreConcentricSymmetric K L

theorem parallelSupportSectionHomothetyConjecture_def :
    ParallelSupportSectionHomothetyConjecture = ∀ (n : ℕ), 3 ≤ n →
      ∀ (K L : Set (EuclideanSpace ℝ (Fin n))),
        IsConvexBody K → IsConvexBody L → K ⊆ interior L →
        (∀ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
          TauCeti.PDE.IsSupportingHyperplane K H₁ → TauCeti.PDE.IsSupportingHyperplane K H₂ →
          H₁ ≠ H₂ → (∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁) →
          ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, ∃ c ∈ segment ℝ k₁ k₂, ∃ r : ℝ,
            IsInverseHomotheticWith c r (H₁ ∩ L) (H₂ ∩ L)) → AreConcentricSymmetric K L :=
  by rw [ParallelSupportSectionHomothetyConjecture]

theorem parallelSupportSectionHomothetyConjecture_iff :
    ParallelSupportSectionHomothetyConjecture ↔ ∀ (n : ℕ), 3 ≤ n →
      ∀ (K L : Set (EuclideanSpace ℝ (Fin n))),
        IsConvexBody K → IsConvexBody L → K ⊆ interior L →
        (∀ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
          TauCeti.PDE.IsSupportingHyperplane K H₁ → TauCeti.PDE.IsSupportingHyperplane K H₂ →
          H₁ ≠ H₂ → (∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁) →
          ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, ∃ c ∈ segment ℝ k₁ k₂, ∃ r : ℝ,
            IsInverseHomotheticWith c r (H₁ ∩ L) (H₂ ∩ L)) → AreConcentricSymmetric K L :=
  by rw [ParallelSupportSectionHomothetyConjecture]

private lemma vadd_hyperplane_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q v : E) (α : ℝ) : v +ᵥ {z : E | ⟪q, z⟫ = α} = {z : E | ⟪q, z⟫ = α + ⟪q, v⟫} := by
  ext z; simp only [mem_vadd_set, vadd_eq_add, mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz, inner_add_right, hw, add_comm],
    fun hz ↦ ⟨z - v, by rw [inner_sub_right, hz]; ring, add_sub_cancel v z⟩⟩

/-- If $K$ and $L$ are symmetric about a common center $c$ in a real inner product space, then for
any distinct parallel supporting hyperplanes $H_1, H_2$ of $K$, there exist contact points
$k_1 \in K \cap H_1$ and $k_2 \in K \cap H_2$ with $c \in [k_1, k_2]$ such that $H_2 \cap L$ is
inversely homothetic to $H_1 \cap L$ with center $c$ and ratio $1$. -/
theorem exists_isInverseHomotheticWith_one_of_isSymmetricAbout
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : E} {K L H₁ H₂ : Set E}
    (hcK : IsSymmetricAbout c K) (hcL : IsSymmetricAbout c L)
    (hH₁ : TauCeti.PDE.IsSupportingHyperplane K H₁)
    (hH₂ : TauCeti.PDE.IsSupportingHyperplane K H₂) (hH_ne : H₁ ≠ H₂)
    (hH_par : ∃ v : E, H₂ = v +ᵥ H₁) :
    ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, c ∈ segment ℝ k₁ k₂ ∧
      IsInverseHomotheticWith c 1 (H₁ ∩ L) (H₂ ∩ L) := by
  have hcK' := isSymmetricAbout_iff_forall.mp hcK
  obtain ⟨q₁, α₁, hq₁_ne, rfl, hle₁, ⟨k₁, hk₁K, hk₁H₁⟩⟩ :=
    (TauCeti.PDE.isSupportingHyperplane_iff K H₁).mp hH₁
  obtain ⟨q₂, α₂, hq₂_ne, hH₂_eq, hle₂, ⟨k₂₀, hk₂₀K, hk₂₀H₂⟩⟩ :=
    (TauCeti.PDE.isSupportingHyperplane_iff K H₂).mp hH₂
  obtain ⟨v, hv⟩ := hH_par
  let β₁ : ℝ := α₁ + ⟪q₁, v⟫
  have hH₂_q₁ : H₂ = {z : E | ⟪q₁, z⟫ = β₁} := hv.trans (vadd_hyperplane_eq q₁ v α₁)
  have hαβ_ne : α₁ ≠ β₁ := fun hEq ↦ hH_ne (by rw [hH₂_q₁, hEq])
  have hk₂₀_q₁ : ⟪q₁, k₂₀⟫ = β₁ := by rwa [hH₂_q₁] at hk₂₀H₂
  have hk₂₀_q₂ : ⟪q₂, k₂₀⟫ = α₂ := by rwa [hH₂_eq] at hk₂₀H₂
  have horth_iff : ∀ w : E, ⟪q₁, w⟫ = 0 ↔ ⟪q₂, w⟫ = 0 := fun w ↦ by
    have hmem : k₂₀ + w ∈ H₂ ↔ k₂₀ + w ∈ H₂ := Iff.rfl
    conv_lhs at hmem => rw [hH₂_q₁]
    conv_rhs at hmem => rw [hH₂_eq]
    simp only [mem_ofPred_eq, inner_add_right, hk₂₀_q₁, hk₂₀_q₂] at hmem
    exact ⟨fun hw ↦ by linarith [hmem.mp (by linarith)],
      fun hw ↦ by linarith [hmem.mpr (by linarith)]⟩
  let lam : ℝ := ⟪q₂, q₁⟫ / ⟪q₁, q₁⟫
  have hq₁_sq : ⟪q₁, q₁⟫ ≠ 0 := inner_self_ne_zero.mpr hq₁_ne
  have hq₂_eq : q₂ = lam • q₁ := by
    let w : E := q₂ - lam • q₁
    have hw1 : ⟪q₁, w⟫ = 0 := by
      simp only [w, lam, inner_sub_right, real_inner_smul_right, real_inner_comm q₂ q₁]
      field_simp [hq₁_sq]; ring
    have hw2 : ⟪q₂, w⟫ = 0 := (horth_iff w).mp hw1
    have hww : ⟪w, w⟫ = 0 := by
      calc ⟪w, w⟫ = ⟪q₂ - lam • q₁, w⟫ := rfl
        _ = ⟪q₂, w⟫ - lam * ⟪q₁, w⟫ := by rw [inner_sub_left, real_inner_smul_left]
        _ = 0 := by rw [hw1, hw2]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hq₂_ne (by rw [hq₂_eq, h0, zero_smul])
  have hα₂_eq : α₂ = lam * β₁ := by rw [← hk₂₀_q₂, hq₂_eq, real_inner_smul_left, hk₂₀_q₁]
  have hlam_neg : lam < 0 := by
    rcases lt_or_gt_of_ne hlam_ne with hlt | hgt
    · exact hlt
    · exfalso
      have hk₁_le := hle₂ k₁ hk₁K
      rw [hq₂_eq, real_inner_smul_left, show ⟪q₁, k₁⟫ = α₁ from hk₁H₁, hα₂_eq] at hk₁_le
      exact hαβ_ne (le_antisymm (le_of_mul_le_mul_left hk₁_le hgt) (hk₂₀_q₁ ▸ hle₁ k₂₀ hk₂₀K))
  have hge_β₁ : ∀ z ∈ K, β₁ ≤ ⟪q₁, z⟫ := fun z hz ↦ by
    have hle := hle₂ z hz; rw [hq₂_eq, real_inner_smul_left, hα₂_eq] at hle; nlinarith
  have h2c : 2 * ⟪q₁, c⟫ = α₁ + β₁ := by
    have h1 := hge_β₁ _ (hcK' k₁ hk₁K)
    have h2 := hle₁ _ (hcK' k₂₀ hk₂₀K)
    rw [inner_sub_right, two_smul, inner_add_right, show ⟪q₁, k₁⟫ = α₁ from hk₁H₁] at h1
    rw [inner_sub_right, two_smul, inner_add_right, hk₂₀_q₁] at h2; linarith
  let k₂ : E := 2 • c - k₁
  have hk₂H₂ : k₂ ∈ H₂ := by
    rw [hH₂_q₁, mem_ofPred_eq, show ⟪q₁, k₂⟫ = 2 * ⟪q₁, c⟫ - ⟪q₁, k₁⟫ by
      dsimp [k₂]; rw [inner_sub_right, two_smul, inner_add_right]; ring]
    linarith [show ⟪q₁, k₁⟫ = α₁ from hk₁H₁]
  have hc_seg : c ∈ segment ℝ k₁ k₂ := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by dsimp [k₂]; rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]; module⟩
  refine ⟨k₁, ⟨hk₁K, hk₁H₁⟩, k₂, ⟨hcK' k₁ hk₁K, hk₂H₂⟩, hc_seg, ?_⟩
  rw [isInverseHomotheticWith_one_iff]
  have hcL' := isSymmetricAbout_iff_forall.mp hcL
  ext y; simp only [Set.mem_inter_iff, Set.mem_image]
  refine ⟨fun ⟨hyH₂, hyL⟩ ↦ ⟨2 • c - y, ⟨?_, hcL' y hyL⟩, sub_sub_cancel _ _⟩,
    fun ⟨z, ⟨hzH₁, hzL⟩, hzy⟩ ↦ hzy ▸ ⟨?_, hcL' z hzL⟩⟩
  · rw [hH₂_q₁, mem_ofPred_eq] at hyH₂
    rw [mem_ofPred_eq, inner_sub_right, two_smul, inner_add_right]; linarith
  · rw [hH₂_q₁, mem_ofPred_eq, inner_sub_right, two_smul, inner_add_right,
      show ⟪q₁, z⟫ = α₁ from hzH₁]; linarith

/-- Every concentric centrally symmetric pair $(K, L)$ in a real inner product space satisfies the
parallel-supporting-hyperplane section inverse-homothety condition with ratio $1$ about their
common center of symmetry. -/
theorem exists_isInverseHomotheticWith_one_of_areConcentricSymmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K L H₁ H₂ : Set E}
    (hKL : AreConcentricSymmetric K L) (hH₁ : TauCeti.PDE.IsSupportingHyperplane K H₁)
    (hH₂ : TauCeti.PDE.IsSupportingHyperplane K H₂) (hH_ne : H₁ ≠ H₂)
    (hH_par : ∃ v : E, H₂ = v +ᵥ H₁) :
    ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, ∃ c ∈ segment ℝ k₁ k₂,
      IsInverseHomotheticWith c 1 (H₁ ∩ L) (H₂ ∩ L) := by
  obtain ⟨c, hcK, hcL⟩ := areConcentricSymmetric_iff.mp hKL
  obtain ⟨k₁, hk₁, k₂, hk₂, hc_seg, hhom⟩ :=
    exists_isInverseHomotheticWith_one_of_isSymmetricAbout hcK hcL hH₁ hH₂ hH_ne hH_par
  exact ⟨k₁, hk₁, k₂, hk₂, c, hc_seg, hhom⟩

/-- Every concentric centrally symmetric pair $(K, L)$ in a real inner product space satisfies the
parallel-supporting-hyperplane section inverse-homothety condition (realized with ratio $1$ at
the common center of symmetry). -/
theorem exists_isInverseHomotheticWith_of_areConcentricSymmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K L H₁ H₂ : Set E}
    (hKL : AreConcentricSymmetric K L) (hH₁ : TauCeti.PDE.IsSupportingHyperplane K H₁)
    (hH₂ : TauCeti.PDE.IsSupportingHyperplane K H₂) (hH_ne : H₁ ≠ H₂)
    (hH_par : ∃ v : E, H₂ = v +ᵥ H₁) :
    ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, ∃ c ∈ segment ℝ k₁ k₂, ∃ r : ℝ,
      IsInverseHomotheticWith c r (H₁ ∩ L) (H₂ ∩ L) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, c, hc_seg, hhom⟩ :=
    exists_isInverseHomotheticWith_one_of_areConcentricSymmetric hKL hH₁ hH₂ hH_ne hH_par
  exact ⟨k₁, hk₁, k₂, hk₂, c, hc_seg, 1, hhom⟩

/-- Every convex body $K \subseteq \mathbb{R}^n$ ($n \ge 1$) admits a pair of distinct parallel
supporting hyperplanes. -/
theorem exists_parallel_supportingHyperplanes_of_isConvexBody {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    ∃ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
      TauCeti.PDE.IsSupportingHyperplane K H₁ ∧ TauCeti.PDE.IsSupportingHyperplane K H₂ ∧
      H₁ ≠ H₂ ∧ ∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁ := by
  let q : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hq_norm : ‖q‖ = 1 := by simp [q, PiLp.norm_single]
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_norm
  obtain ⟨k₁, hk₁K, hk₁_max⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty (innerSL ℝ q).continuous.continuousOn
  obtain ⟨k₂, hk₂K, hk₂_max⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty (innerSL ℝ (-q)).continuous.continuousOn
  let α₁ : ℝ := ⟪q, k₁⟫
  let α₂ : ℝ := ⟪-q, k₂⟫
  let H₁ : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪q, z⟫ = α₁}
  let H₂ : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪-q, z⟫ = α₂}
  have hH₁ : TauCeti.PDE.IsSupportingHyperplane K H₁ :=
    (TauCeti.PDE.isSupportingHyperplane_iff K H₁).mpr
      ⟨q, α₁, hq_ne, rfl, fun z hz ↦ hk₁_max hz, ⟨k₁, hk₁K, rfl⟩⟩
  have hH₂ : TauCeti.PDE.IsSupportingHyperplane K H₂ :=
    (TauCeti.PDE.isSupportingHyperplane_iff K H₂).mpr
      ⟨-q, α₂, neg_ne_zero.mpr hq_ne, rfl, fun z hz ↦ hk₂_max hz, ⟨k₂, hk₂K, rfl⟩⟩
  have hlt : -α₂ < α₁ := by
    obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
    have hle₁ : ⟪q, p₀ + (ε / 2) • q⟫ ≤ α₁ := hk₁_max (interior_subset (hball (by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity), hq_norm,
        mul_one]; linarith)))
    have hle₂ : ⟪-q, p₀ - (ε / 2) • q⟫ ≤ α₂ := hk₂_max (interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hq_norm, mul_one]; linarith)))
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq_norm, one_pow,
      mul_one] at hle₁
    rw [inner_neg_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hq_norm, one_pow, mul_one] at hle₂; linarith
  have hH₂_eq : H₂ = {z | ⟪q, z⟫ = -α₂} := by
    ext z; simp only [H₂, mem_ofPred_eq, inner_neg_left]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hne : H₁ ≠ H₂ := fun hEq ↦ by
    have hmem : k₁ ∈ H₂ := hEq ▸ (rfl : ⟪q, k₁⟫ = α₁)
    rw [hH₂_eq, mem_ofPred_eq] at hmem; linarith [show ⟪q, k₁⟫ = α₁ from rfl]
  refine ⟨H₁, H₂, hH₁, hH₂, hne, (-α₂ - α₁) • q, ?_⟩
  rw [hH₂_eq, show H₁ = {z | ⟪q, z⟫ = α₁} from rfl, vadd_hyperplane_eq, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hq_norm, one_pow, mul_one, add_sub_cancel]

/-- Any concentric centrally symmetric pair $(K, L)$ in $\mathbb{R}^n$ ($n \ge 1$) with $K$ a
convex body non-vacuously admits distinct parallel supporting hyperplanes of $K$ and satisfies the
parallel-supporting-hyperplane inverse-homothety hypothesis on every such pair. -/
theorem exists_isInverseHomotheticWith_and_parallel_supportingHyperplanes_of_isConvexBody
    {n : ℕ} (hn : 1 ≤ n) {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    (hKL : AreConcentricSymmetric K L) :
    (∃ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
      TauCeti.PDE.IsSupportingHyperplane K H₁ ∧ TauCeti.PDE.IsSupportingHyperplane K H₂ ∧
      H₁ ≠ H₂ ∧ ∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁) ∧
    (∀ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
      TauCeti.PDE.IsSupportingHyperplane K H₁ → TauCeti.PDE.IsSupportingHyperplane K H₂ →
      H₁ ≠ H₂ → (∃ v : EuclideanSpace ℝ (Fin n), H₂ = v +ᵥ H₁) →
      ∃ k₁ ∈ K ∩ H₁, ∃ k₂ ∈ K ∩ H₂, ∃ c ∈ segment ℝ k₁ k₂, ∃ r : ℝ,
        IsInverseHomotheticWith c r (H₁ ∩ L) (H₂ ∩ L)) :=
  ⟨exists_parallel_supportingHyperplanes_of_isConvexBody hn hK,
    fun _ _ hH₁ hH₂ hne hpar ↦
      exists_isInverseHomotheticWith_of_areConcentricSymmetric hKL hH₁ hH₂ hne hpar⟩

end Convex
