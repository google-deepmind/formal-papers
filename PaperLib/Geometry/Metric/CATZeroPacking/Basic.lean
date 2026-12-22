module

public import PaperLib.Geometry.Metric.GeodesicConvexHull
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Separation, Packing Numbers, and $\mathrm{CAT}(0)$ Packing Propagation

This module develops real-valued strict separation (`Metric.IsDistSeparated`), local and global
metric ball packing numbers (`Metric.ballPackingCard`, `Metric.globalPackingCard`), the
$(P_0, r_0)$-packing condition (`Metric.IsPacked`), small-scale packing propagation along geodesic
rays in $\mathrm{CAT}(0)$ spaces, explicit multiscale ball-covering and packing bounds
(`Metric.packingBound`), properness of complete geodesically complete packed $\mathrm{CAT}(0)$
spaces, and the Euclidean flat rank bound $2k \le P_0$.

## References

* Nicola Cavallucci, Andrea Sambusetti, *Convergence and collapsing of CAT$(0)$-lattices*,
  arXiv:2405.01595 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Strict Distance Separation -/

section Separation

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset $S \subseteq X$ of a pseudometric space is strictly $r$-separated (for
$r \in \mathbb{R}$) if every pair of distinct points $x \ne y$ in $S$ satisfies $r < d(x, y)$. -/
def IsDistSeparated (r : ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < dist x y

/-- Definitional unfolding of `Metric.IsDistSeparated`. -/
theorem isDistSeparated_def (r : ℝ) (S : Set X) :
    IsDistSeparated r S = (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < dist x y) := rfl

/-- Pairwise strict-distance characterization of `Metric.IsDistSeparated`. -/
@[simp, grind =]
theorem isDistSeparated_iff {r : ℝ} {S : Set X} :
    IsDistSeparated r S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < dist x y := Iff.rfl

/-- Equivalence between `Metric.IsDistSeparated` and `Set.Pairwise (r < dist · ·)`. -/
theorem isDistSeparated_iff_pairwise {r : ℝ} {S : Set X} :
    IsDistSeparated r S ↔ S.Pairwise (r < dist · ·) := Iff.rfl

/-- Bridge to `Metric.IsSeparated` on `ℝ≥0∞` for nonnegative thresholds $0 \le r$. -/
theorem isDistSeparated_iff_isSeparated_of_nonneg {r : ℝ} (hr : 0 ≤ r) {S : Set X} :
    IsDistSeparated r S ↔ IsSeparated (ENNReal.ofReal r) S := by
  simp only [isDistSeparated_iff, IsSeparated, Set.Pairwise, edist_dist]
  exact forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).symm

/-- The empty set is strictly $r$-separated for every $r \in \mathbb{R}$. -/
@[grind .]
theorem isDistSeparated_empty (r : ℝ) : IsDistSeparated r (∅ : Set X) :=
  fun _ hx ↦ hx.elim

/-- Every singleton $\{x\}$ is strictly $r$-separated for every $r \in \mathbb{R}$. -/
@[grind .]
theorem isDistSeparated_singleton (r : ℝ) (x : X) : IsDistSeparated r ({x} : Set X) := by
  intro a ha b hb hab
  rw [mem_singleton_iff] at ha hb
  exact (hab (ha.trans hb.symm)).elim

/-- Every subsingleton subset is strictly $r$-separated. -/
theorem IsDistSeparated.of_subsingleton {r : ℝ} {S : Set X} (hS : S.Subsingleton) :
    IsDistSeparated r S :=
  fun _ hx _ hy hne ↦ (hne (hS hx hy)).elim

/-- Subset monotonicity of `Metric.IsDistSeparated`. -/
theorem IsDistSeparated.subset {r : ℝ} {S T : Set X} (hsub : S ⊆ T) (hT : IsDistSeparated r T) :
    IsDistSeparated r S :=
  fun x hx y hy hne ↦ hT x (hsub hx) y (hsub hy) hne

/-- Antitonicity of `Metric.IsDistSeparated` in the separation threshold $r_1 \le r_2$. -/
theorem IsDistSeparated.anti {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {S : Set X}
    (hS : IsDistSeparated r₂ S) : IsDistSeparated r₁ S :=
  fun x hx y hy hne ↦ hr.trans_lt (hS x hx y hy hne)

/-- Every subset of a metric space is strictly $r$-separated whenever $r < 0$. -/
theorem isDistSeparated_of_neg {M : Type*} [MetricSpace M] {r : ℝ} (hr : r < 0) (S : Set M) :
    IsDistSeparated r S :=
  fun _ _ _ _ _ ↦ hr.trans_le dist_nonneg

/-- Strict $2r$-separation implies pairwise disjointness of closed balls of radius $r$. -/
theorem IsDistSeparated.pairwiseDisjoint_closedBall {r : ℝ} {S : Set X}
    (hS : IsDistSeparated (2 * r) S) : S.PairwiseDisjoint fun x ↦ closedBall x r := by
  intro x hx y hy hxy
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  have h1 : dist z x ≤ r := mem_closedBall.mp hzx
  have h2 : dist z y ≤ r := mem_closedBall.mp hzy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri
  linarith [hS x hx y hy hxy]

/-- Any map that expands pairwise distances on $S$ by at least $c > 0$ sends an $r$-separated set
to a $(c \cdot r)$-separated set. -/
theorem IsDistSeparated.image_of_le_dist {r c : ℝ} (hc : 0 < c) {S : Set X}
    (hS : IsDistSeparated r S) {f : X → Y}
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c * dist x y ≤ dist (f x) (f y)) :
    IsDistSeparated (c * r) (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg f h)
  exact (mul_lt_mul_of_pos_left (hS x hx y hy hxy) hc).trans_le (hdist x hx y hy hxy)

/-- Isometric image invariance of `Metric.IsDistSeparated` in metric spaces. -/
theorem _root_.Isometry.isDistSeparated_image {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]
    {f : M → N} (hf : Isometry f) {r : ℝ} {S : Set M} :
    IsDistSeparated r (f '' S) ↔ IsDistSeparated r S := by
  refine ⟨fun h x hx y hy hxy ↦ ?_, fun h ↦ ?_⟩
  · rw [← hf.dist_eq]
    exact h (f x) (mem_image_of_mem f hx) (f y) (mem_image_of_mem f hy) (hf.injective.ne hxy)
  · simpa only [one_mul] using
      h.image_of_le_dist zero_lt_one fun x _ y _ _ ↦ by simp [hf.dist_eq]

end Separation

/-! ### Local and Global Ball Packing Numbers and the $(P_0, r_0)$-Packing Condition -/

section PackingDefs

/-- The **ball packing number** $\mathrm{Pack}(\overline{B}(x, R), r) \in \mathbb{N}_\infty$: the
supremum of `#S` over all finite $(2r)$-separated subsets $S \subseteq \overline{B}(x, R)$. -/
noncomputable def ballPackingCard {X : Type*} [PseudoMetricSpace X] (x : X) (R r : ℝ) : ℕ∞ :=
  ⨆ (S : Finset X) (_ : (S : Set X) ⊆ closedBall x R)
    (_ : IsDistSeparated (2 * r) (S : Set X)), (S.card : ℕ∞)

/-- Definitional unfolding of `Metric.ballPackingCard`. -/
theorem ballPackingCard_def {X : Type*} [PseudoMetricSpace X] (x : X) (R r : ℝ) :
    ballPackingCard x R r =
      ⨆ (S : Finset X) (_ : (S : Set X) ⊆ closedBall x R)
        (_ : IsDistSeparated (2 * r) (S : Set X)), (S.card : ℕ∞) := rfl

/-- The **global packing number** $\mathrm{Pack}(R, r) \in \mathbb{N}_\infty$ of a pseudometric
space $X$: the supremum of `Metric.ballPackingCard x R r` over all centers $x \in X$. -/
noncomputable def globalPackingCard (X : Type*) [PseudoMetricSpace X] (R r : ℝ) : ℕ∞ :=
  ⨆ x : X, ballPackingCard x R r

/-- Definitional unfolding of `Metric.globalPackingCard`. -/
theorem globalPackingCard_def (X : Type*) [PseudoMetricSpace X] (R r : ℝ) :
    globalPackingCard X R r = ⨆ x : X, ballPackingCard x R r := rfl

/-- A pseudometric space $X$ is **$(P_0, r_0)$-packed** (`Metric.IsPacked P₀ r₀ X`) if $P_0 > 0$,
$r_0 > 0$, and every finite $(2 r_0)$-separated subset of any closed ball $\overline{B}(x, 3 r_0)$
has cardinality at most $P_0$. -/
def IsPacked (P₀ r₀ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 < P₀ ∧ 0 < r₀ ∧ ∀ x : X, ∀ S : Finset X,
    (S : Set X) ⊆ closedBall x (3 * r₀) → IsDistSeparated (2 * r₀) (S : Set X) →
      (S.card : ℝ) ≤ P₀

/-- Definitional unfolding of `Metric.IsPacked`. -/
theorem isPacked_def (P₀ r₀ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsPacked P₀ r₀ X = (0 < P₀ ∧ 0 < r₀ ∧ ∀ x : X, ∀ S : Finset X,
      (S : Set X) ⊆ closedBall x (3 * r₀) → IsDistSeparated (2 * r₀) (S : Set X) →
        (S.card : ℝ) ≤ P₀) := rfl

section PackingAPI

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Unfolding characterization of `Metric.IsPacked`. -/
@[simp, grind =]
theorem isPacked_iff {P₀ r₀ : ℝ} :
    IsPacked P₀ r₀ X ↔ 0 < P₀ ∧ 0 < r₀ ∧ ∀ x : X, ∀ S : Finset X,
      (S : Set X) ⊆ closedBall x (3 * r₀) → IsDistSeparated (2 * r₀) (S : Set X) →
        (S.card : ℝ) ≤ P₀ := Iff.rfl

/-- Every finite $(2r)$-separated subset $S \subseteq \overline{B}(x, R)$ satisfies
`S.card ≤ ballPackingCard x R r`. -/
theorem card_le_ballPackingCard {x : X} {R r : ℝ} {S : Finset X}
    (hsub : (S : Set X) ⊆ closedBall x R) (hsep : IsDistSeparated (2 * r) (S : Set X)) :
    (S.card : ℕ∞) ≤ ballPackingCard x R r :=
  le_iSup₂_of_le S hsub (le_iSup_of_le hsep le_rfl)

/-- Every local packing number is bounded above by `Metric.globalPackingCard`. -/
theorem ballPackingCard_le_globalPackingCard (x : X) (R r : ℝ) :
    ballPackingCard x R r ≤ globalPackingCard X R r :=
  le_iSup (fun y ↦ ballPackingCard y R r) x

/-- Upper-bound characterization of `Metric.ballPackingCard` in `ℕ∞`. -/
theorem ballPackingCard_le_enat_iff {x : X} {R r : ℝ} {N : ℕ∞} :
    ballPackingCard x R r ≤ N ↔
      ∀ S : Finset X, (S : Set X) ⊆ closedBall x R →
        IsDistSeparated (2 * r) (S : Set X) → (S.card : ℕ∞) ≤ N := by
  simp only [ballPackingCard_def, iSup_le_iff]

/-- Real upper-bound characterization of `Metric.ballPackingCard`: for any $P \ge 0$,
`(ballPackingCard x R r : ℝ≥0∞) ≤ ENNReal.ofReal P` holds if and only if every finite
$(2r)$-separated subset $S \subseteq \overline{B}(x, R)$ satisfies `(S.card : ℝ) ≤ P`. -/
theorem ballPackingCard_le_iff {x : X} {R r P : ℝ} (hP : 0 ≤ P) :
    (ballPackingCard x R r : ℝ≥0∞) ≤ ENNReal.ofReal P ↔
      ∀ S : Finset X, (S : Set X) ⊆ closedBall x R →
        IsDistSeparated (2 * r) (S : Set X) → (S.card : ℝ) ≤ P := by
  rw [ballPackingCard_def]
  simp only [ENat.toENNReal_iSup, ENat.toENNReal_coe, iSup_le_iff]
  refine forall₂_congr fun S _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hP]

/-- Natural-number upper-bound characterization of `Metric.ballPackingCard`. -/
theorem ballPackingCard_le_natCast_iff {x : X} {R r : ℝ} {N : ℕ} :
    ballPackingCard x R r ≤ (N : ℕ∞) ↔
      ∀ S : Finset X, (S : Set X) ⊆ closedBall x R →
        IsDistSeparated (2 * r) (S : Set X) → S.card ≤ N := by
  simp only [ballPackingCard_le_enat_iff, Nat.cast_le]

/-- Real floor characterization of `Metric.ballPackingCard`: for $P \ge 0$,
`ballPackingCard x R r ≤ ⌊P⌋₊` iff every finite $(2r)$-separated subset
$S \subseteq \overline{B}(x, R)$ satisfies `(S.card : ℝ) ≤ P`. -/
theorem ballPackingCard_le_floor_iff {x : X} {R r P : ℝ} (hP : 0 ≤ P) :
    ballPackingCard x R r ≤ (⌊P⌋₊ : ℕ∞) ↔
      ∀ S : Finset X, (S : Set X) ⊆ closedBall x R →
        IsDistSeparated (2 * r) (S : Set X) → (S.card : ℝ) ≤ P := by
  rw [ballPackingCard_le_natCast_iff]
  exact forall₂_congr fun S _ ↦ imp_congr_right fun _ ↦ Nat.le_floor_iff hP

/-- When $R \ge 0$, `{x}` is a $(2r)$-separated subset of $\overline{B}(x, R)$, so
`1 ≤ ballPackingCard x R r`. -/
theorem one_le_ballPackingCard_of_nonneg (x : X) {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    1 ≤ ballPackingCard x R r := by
  simpa using card_le_ballPackingCard (S := {x})
    (by simp [mem_closedBall_self hR]) (by simp)

/-- When $R < r$ and $0 \le R$, no two distinct points in $\overline{B}(x, R)$ can be
$(2r)$-separated, so `ballPackingCard x R r = 1`. -/
theorem ballPackingCard_eq_one_of_lt (x : X) {R r : ℝ} (hR : 0 ≤ R) (hRr : R < r) :
    ballPackingCard x R r = 1 := by
  refine le_antisymm ?_ (one_le_ballPackingCard_of_nonneg x hR r)
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ballPackingCard_le_natCast_iff]
  intro S hsub hsep
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  have hgt := hsep a (Finset.mem_coe.mpr ha) b (Finset.mem_coe.mpr hb) hab
  have ha' := mem_closedBall.mp (hsub (Finset.mem_coe.mpr ha))
  have hb' := mem_closedBall.mp (hsub (Finset.mem_coe.mpr hb))
  have htri := dist_triangle_right a b x
  linarith

/-- Monotonicity of `Metric.ballPackingCard` in the outer radius $R_1 \le R_2$ and antitonicity in
the inner scale $r_2 \le r_1$. -/
theorem ballPackingCard_mono (x : X) {R₁ R₂ r₁ r₂ : ℝ} (hR : R₁ ≤ R₂) (hr : r₂ ≤ r₁) :
    ballPackingCard x R₁ r₁ ≤ ballPackingCard x R₂ r₂ := by
  rw [ballPackingCard_le_enat_iff]
  intro S hsub hsep
  exact card_le_ballPackingCard (hsub.trans (closedBall_subset_closedBall hR))
    (hsep.anti (by linarith))

/-- Monotonicity of `Metric.globalPackingCard` in $R_1 \le R_2$ and antitonicity in
$r_2 \le r_1$. -/
theorem globalPackingCard_mono {R₁ R₂ r₁ r₂ : ℝ} (hR : R₁ ≤ R₂) (hr : r₂ ≤ r₁) :
    globalPackingCard X R₁ r₁ ≤ globalPackingCard X R₂ r₂ :=
  iSup_mono fun x ↦ ballPackingCard_mono x hR hr

/-- Equivalent formulation of `Metric.IsPacked` via `Metric.globalPackingCard`. -/
theorem isPacked_iff_globalPackingCard_le {P₀ r₀ : ℝ} :
    IsPacked P₀ r₀ X ↔
      0 < P₀ ∧ 0 < r₀ ∧ (globalPackingCard X (3 * r₀) r₀ : ℝ≥0∞) ≤ ENNReal.ofReal P₀ := by
  refine ⟨fun ⟨hP₀, hr₀, h⟩ ↦ ⟨hP₀, hr₀, ?_⟩, fun ⟨hP₀, hr₀, h⟩ ↦ ⟨hP₀, hr₀, fun x ↦ ?_⟩⟩
  · rw [globalPackingCard_def, ENat.toENNReal_iSup, iSup_le_iff]
    exact fun x ↦ (ballPackingCard_le_iff hP₀.le).mpr (h x)
  · exact (ballPackingCard_le_iff hP₀.le).mp
      ((ENat.toENNReal_le.mpr (ballPackingCard_le_globalPackingCard x (3 * r₀) r₀)).trans h)

/-- Monotonicity of `Metric.IsPacked` in the packing constant $P_0 \le P_0'$. -/
theorem IsPacked.mono {P₀ P₀' r₀ : ℝ} (hP : P₀ ≤ P₀') (h : IsPacked P₀ r₀ X) :
    IsPacked P₀' r₀ X :=
  ⟨h.1.trans_le hP, h.2.1, fun x S hsub hsep ↦ (h.2.2 x S hsub hsep).trans hP⟩

/-- On a nonempty pseudometric space, `Metric.IsPacked P₀ r₀ X` forces $1 \le P_0$. -/
theorem IsPacked.one_le [Nonempty X] {P₀ r₀ : ℝ} (h : IsPacked P₀ r₀ X) : 1 ≤ P₀ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simpa using h.2.2 x₀ {x₀}
    (by simp [mem_closedBall_self (by linarith [h.2.1] : 0 ≤ 3 * r₀)]) (by simp)

/-- Pullback of `Metric.IsPacked` along an isometric embedding $f : M \to Y$. -/
theorem IsPacked.of_isometry {M : Type*} [MetricSpace M] {P₀ r₀ : ℝ} {f : M → Y}
    (hf : Isometry f) (hY : IsPacked P₀ r₀ Y) : IsPacked P₀ r₀ M := by
  classical
  refine ⟨hY.1, hY.2.1, fun x S hsub hsep ↦ ?_⟩
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injective S hf.injective
  rw [← hcard]
  refine hY.2.2 (f x) (S.image f) ?_ ?_
  · rw [Finset.coe_image]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall, hf.dist_eq]
    exact mem_closedBall.mp (hsub hz)
  · rw [Finset.coe_image]
    exact hf.isDistSeparated_image.mpr hsep

/-- Isometric invariance of `Metric.IsPacked` across a surjective isometry $e : M \simeq_i N$. -/
theorem isPacked_congr {M N : Type*} [MetricSpace M] [MetricSpace N] (e : M ≃ᵢ N)
    {P₀ r₀ : ℝ} : IsPacked P₀ r₀ M ↔ IsPacked P₀ r₀ N :=
  ⟨fun h ↦ h.of_isometry e.symm.isometry, fun h ↦ h.of_isometry e.isometry⟩

/-- Monotonicity of `Metric.ballPackingCard` along an isometric embedding $f : M \to Y$. -/
theorem _root_.Isometry.ballPackingCard_le {M : Type*} [MetricSpace M] {f : M → Y}
    (hf : Isometry f) (x : M) (R r : ℝ) :
    ballPackingCard x R r ≤ ballPackingCard (f x) R r := by
  classical
  rw [ballPackingCard_le_enat_iff]
  intro S hsub hsep
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injective S hf.injective
  rw [← hcard]
  refine card_le_ballPackingCard ?_ ?_
  · rw [Finset.coe_image]
    rintro _ ⟨z, hz, rfl⟩
    simpa only [mem_closedBall, hf.dist_eq] using mem_closedBall.mp (hsub hz)
  · rw [Finset.coe_image]
    exact hf.isDistSeparated_image.mpr hsep

/-- Isometric invariance of `Metric.ballPackingCard` across $e : M \simeq_i N$. -/
theorem _root_.IsometryEquiv.ballPackingCard_eq {M N : Type*} [MetricSpace M] [MetricSpace N]
    (e : M ≃ᵢ N) (x : M) (R r : ℝ) :
    ballPackingCard (e x) R r = ballPackingCard x R r :=
  le_antisymm (by simpa using e.symm.isometry.ballPackingCard_le (e x) R r)
    (e.isometry.ballPackingCard_le x R r)

/-- Isometric invariance of `Metric.globalPackingCard` across $e : M \simeq_i N$. -/
theorem _root_.IsometryEquiv.globalPackingCard_eq {M N : Type*} [MetricSpace M] [MetricSpace N]
    (e : M ≃ᵢ N) (R r : ℝ) :
    globalPackingCard M R r = globalPackingCard N R r :=
  le_antisymm
    (iSup_le fun x ↦ (e.ballPackingCard_eq x R r).symm.trans_le
      (ballPackingCard_le_globalPackingCard (e x) R r))
    (iSup_le fun y ↦ by
      simpa [e.apply_symm_apply] using
        (e.ballPackingCard_eq (e.symm y) R r).le.trans
          (ballPackingCard_le_globalPackingCard (e.symm y) R r))

/-- Any infinite $(2r)$-separated subset of $\overline{B}(x, R)$ contradicts a finite upper bound on
`Metric.ballPackingCard x R r`. -/
theorem finite_of_isDistSeparated_of_ballPackingCard_ne_top {x : X} {R r : ℝ}
    (hfin : ballPackingCard x R r ≠ ⊤) {S : Set X} (hsub : S ⊆ closedBall x R)
    (hsep : IsDistSeparated (2 * r) S) : S.Finite ∧ S.encard ≤ ballPackingCard x R r := by
  rcases S.finite_or_infinite with hSf | hSi
  · refine ⟨hSf, ?_⟩
    rw [hSf.encard_eq_coe_toFinset_card]
    exact card_le_ballPackingCard (by simpa using hsub) (by simpa using hsep)
  · exfalso
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hfin
    obtain ⟨F, hFS, hFcard⟩ := hSi.exists_subset_card_eq (N + 1)
    have hle := card_le_ballPackingCard (hFS.trans hsub) (hsep.subset hFS)
    rw [← hN, hFcard, Nat.cast_le] at hle
    omega

/-- **Maximal $(2r)$-separated net covering**: whenever `ballPackingCard x R r ≠ ⊤` and $r > 0$,
there exists a finite $(2r)$-separated subset $F \subseteq \overline{B}(x, R)$ of cardinality at
most `ballPackingCard x R r` whose closed $(2r)$-balls cover $\overline{B}(x, R)$. -/
theorem exists_finset_closedBall_cover_of_ballPackingCard_ne_top (x : X) {R r : ℝ} (hr : 0 < r)
    (hfin : ballPackingCard x R r ≠ ⊤) :
    ∃ F : Finset X, (F : Set X) ⊆ closedBall x R ∧
      IsDistSeparated (2 * r) (F : Set X) ∧
      (F.card : ℕ∞) ≤ ballPackingCard x R r ∧
      closedBall x R ⊆ ⋃ y ∈ F, closedBall y (2 * r) := by
  classical
  let 𝒮 : Set (Set X) := {Y : Set X | Y ⊆ closedBall x R ∧ IsDistSeparated (2 * r) Y}
  obtain ⟨M, hM⟩ := zorn_subset 𝒮 fun c hc hchain ↦
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hc hs).1,
      fun y₁ ⟨s₁, hs₁, hy₁⟩ y₂ ⟨s₂, hs₂, hy₂⟩ hne ↦
        (hchain.total hs₁ hs₂).elim (fun h₁₂ ↦ (hc hs₂).2 y₁ (h₁₂ hy₁) y₂ hy₂ hne)
          (fun h₂₁ ↦ (hc hs₁).2 y₁ hy₁ y₂ (h₂₁ hy₂) hne)⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  obtain ⟨hMfin, hMcard⟩ :=
    finite_of_isDistSeparated_of_ballPackingCard_ne_top hfin hM.prop.1 hM.prop.2
  refine ⟨hMfin.toFinset, by simpa using hM.prop.1, by simpa using hM.prop.2,
    by simpa [hMfin.encard_eq_coe_toFinset_card] using hMcard, fun z hz ↦ ?_⟩
  simp only [hMfin.mem_toFinset]
  by_contra hz_not
  simp only [Set.mem_iUnion, mem_closedBall, not_exists, not_le] at hz_not
  have hzM : z ∉ M := fun hm ↦ by
    have h0 := hz_not z hm
    rw [dist_self] at h0
    linarith
  have hins : insert z M ∈ 𝒮 := ⟨Set.insert_subset hz hM.prop.1, by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact (hab rfl).elim
    · exact hz_not b hb
    · rw [dist_comm]; exact hz_not a ha
    · exact hM.prop.2 a ha b hb hab⟩
  exact hzM (hM.2 hins (Set.subset_insert z M) (Set.mem_insert z M))

end PackingAPI
end PackingDefs

/-! ### $\mathrm{CAT}(0)$ Small-Scale Packing Propagation along Geodesic Rays -/

section CATZeroPropagation

private lemma isGeodesicSegment_ray_mul {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {x : X}
    (hγ_dist : ∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) (hγ0 : γ 0 = x)
    {L : ℝ} (hL : 0 ≤ L) :
    TauCeti.IsGeodesicSegment (fun u ↦ γ (u * L)) x (γ L) := by
  refine ⟨by simp [hγ0], by simp, fun u hu v hv ↦ ?_⟩
  have hdL : dist x (γ L) = L := by
    rw [← hγ0, hγ_dist 0 L le_rfl hL, zero_sub, abs_neg, abs_of_nonneg hL]
  rw [hγ_dist (u * L) (v * L) (mul_nonneg hu.1 hL) (mul_nonneg hv.1 hL), ← sub_mul,
    abs_mul, abs_of_nonneg hL, hdL]

/-- **Radial geodesic ray expansion in $\mathrm{CAT}(0)$ spaces**: in a $\mathrm{CAT}(0)$ metric
space $X$ satisfying `Metric.HasGeodesicRayExtension`, for every basepoint $x \in X$ and scaling
factor $\lambda \ge 1$ there exists a radial dilation map $\Phi : X \to X$ fixing $x$, scaling
distances from $x$ by $\lambda$ ($d(x, \Phi(y)) = \lambda\, d(x, y)$), and expanding all pairwise
distances by at least $\lambda$ ($\lambda\, d(y, z) \le d(\Phi(y), \Phi(z))$). -/
theorem exists_radial_expansion_of_hasGeodesicRayExtension {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) (x : X) {lam : ℝ}
    (hlam : 1 ≤ lam) :
    ∃ Φ : X → X, Φ x = x ∧
      (∀ y : X, dist x (Φ y) = lam * dist x y) ∧
      (∀ y z : X, lam * dist y z ≤ dist (Φ y) (Φ z)) := by
  classical
  have hray' := hasGeodesicRayExtension_iff.mp hray
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  let ray : X → ℝ → X := fun y ↦ if hxy : x ≠ y then (hray' hxy).choose else fun _ ↦ x
  let Φ : X → X := fun y ↦ ray y (lam * dist x y)
  have hΦx : Φ x = x := by simp [Φ, ray]
  have hray_spec : ∀ {y : X}, x ≠ y →
      (∀ s t, 0 ≤ s → 0 ≤ t → dist (ray y s) (ray y t) = |s - t|) ∧
        ray y 0 = x ∧ ray y (dist x y) = y := fun {y} hxy ↦ by
    have heq : ray y = (hray' hxy).choose := dite_eq_left hxy
    simpa only [heq] using (hray' hxy).choose_spec
  have hΦ_rad : ∀ y : X, dist x (Φ y) = lam * dist x y := fun y ↦ by
    by_cases hxy : x ≠ y
    · obtain ⟨hγ_dist, hγ0, -⟩ := hray_spec hxy
      have hL : 0 ≤ lam * dist x y := mul_nonneg hlam_pos.le dist_nonneg
      calc dist x (Φ y) = dist (ray y 0) (ray y (lam * dist x y)) := by rw [hγ0]
        _ = |0 - lam * dist x y| := hγ_dist 0 _ le_rfl hL
        _ = lam * dist x y := by rw [zero_sub, abs_neg, abs_of_nonneg hL]
    · push Not at hxy
      subst hxy
      simp [hΦx]
  refine ⟨Φ, hΦx, hΦ_rad, fun y z ↦ ?_⟩
  by_cases hy : x = y
  · subst hy
    rw [hΦx, hΦ_rad]
  · by_cases hz : x = z
    · subst hz
      rw [hΦx, dist_comm y x, dist_comm (Φ y) x, hΦ_rad]
    · obtain ⟨hγy_dist, hγy0, hγy_end⟩ := hray_spec hy
      obtain ⟨hγz_dist, hγz0, hγz_end⟩ := hray_spec hz
      have hLy : 0 ≤ lam * dist x y := mul_nonneg hlam_pos.le dist_nonneg
      have hLz : 0 ≤ lam * dist x z := mul_nonneg hlam_pos.le dist_nonneg
      have hsegy := isGeodesicSegment_ray_mul hγy_dist hγy0 hLy
      have hsegz := isGeodesicSegment_ray_mul hγz_dist hγz0 hLz
      set t : ℝ := lam⁻¹
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hlam_pos.le, inv_le_one_of_one_le₀ hlam⟩
      have hcmp := hsegy.dist_le_mul_of_source_eq hsegz ht
      have hty : ray y (t * (lam * dist x y)) = y := by
        rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul, hγy_end]
      have htz : ray z (t * (lam * dist x z)) = z := by
        rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul, hγz_end]
      rw [hty, htz] at hcmp
      have hmul := mul_le_mul_of_nonneg_left hcmp hlam_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at hmul

/-- **Packing monotonicity along radial scales in $\mathrm{CAT}(0)$ spaces**: in a $\mathrm{CAT}(0)$
metric space $X$ with `Metric.HasGeodesicRayExtension`, for every $x \in X$, $R \ge 0$, and scales
$0 < r_1 \le r_2$ with $\lambda = r_2 / r_1$,
`ballPackingCard x R r₁ ≤ ballPackingCard x (λ * R) r₂`. -/
theorem ballPackingCard_le_mul_of_hasGeodesicRayExtension {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) (x : X) (R : ℝ)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    ballPackingCard x R r₁ ≤ ballPackingCard x ((r₂ / r₁) * R) r₂ := by
  classical
  set lam : ℝ := r₂ / r₁
  have hlam1 : 1 ≤ lam := (one_le_div hr₁).mpr hr
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  obtain ⟨Φ, _, hΦ_rad, hΦ_exp⟩ := exists_radial_expansion_of_hasGeodesicRayExtension hray x hlam1
  have hΦ_inj : Function.Injective Φ := fun a b hab ↦ by
    by_contra hne
    have hpos : 0 < lam * dist a b := mul_pos hlam_pos (dist_pos.mpr hne)
    have hle := hΦ_exp a b
    rw [hab, dist_self] at hle
    linarith
  rw [ballPackingCard_le_enat_iff]
  intro S hsub hsep
  have hcard : (S.image Φ).card = S.card := Finset.card_image_of_injective S hΦ_inj
  rw [← hcard]
  refine card_le_ballPackingCard ?_ ?_
  · rw [Finset.coe_image]
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall, dist_comm, hΦ_rad, dist_comm]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hsub hy)) hlam_pos.le
  · rw [Finset.coe_image]
    have hsep' := hsep.image_of_le_dist hlam_pos fun a _ b _ _ ↦ hΦ_exp a b
    have hmul : lam * (2 * r₁) = 2 * r₂ := by
      dsimp only [lam]
      field_simp [hr₁.ne']
    rwa [hmul] at hsep'

/-- **Small-scale packing propagation (`[CavS20, Lemma 4.2]`)**: if a $\mathrm{CAT}(0)$ metric space
$X$ satisfies `Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`, then $X$ satisfies
`Metric.IsPacked P₀ r X` at every smaller scale $0 < r \le r_0$ with the *same* packing constant
$P_0$. -/
theorem IsPacked.of_le {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (hray : HasGeodesicRayExtension X) {P₀ r₀ r : ℝ} (hpack : IsPacked P₀ r₀ X)
    (hr_pos : 0 < r) (hr_le : r ≤ r₀) : IsPacked P₀ r X := by
  refine ⟨hpack.1, hr_pos, fun x S hsub hsep ↦ ?_⟩
  have hle := ballPackingCard_le_mul_of_hasGeodesicRayExtension hray x (3 * r) hr_pos hr_le
  have hrad : (r₀ / r) * (3 * r) = 3 * r₀ := by field_simp [hr_pos.ne']
  rw [hrad] at hle
  have hbound : (ballPackingCard x (3 * r₀) r₀ : ℝ≥0∞) ≤ ENNReal.ofReal P₀ :=
    (ballPackingCard_le_iff hpack.1.le).mpr (hpack.2.2 x)
  exact (ballPackingCard_le_iff hpack.1.le).mp ((ENat.toENNReal_le.mpr hle).trans hbound) S
    hsub hsep

end CATZeroPropagation

/-! ### Multiscale Ball-Covering Propagation and Properness (`Prop 2.5`) -/

section BallCoveringPropagation

/-- Explicit multiscale packing and covering bound $N(P_0, r_0, R, r) \in \mathbb{N}$ for a
geodesic $(P_0, r_0)$-packed space with small-scale propagation: starting from a single ball of
radius $R$, one steps down by radius $r_0$ at most $\lceil R / r_0 \rceil_+$ times (multiplying by
$\lfloor P_0 \rfloor_+$ at each step) to reach radius $2 r_0$, and when $r < r_0$ performs
$m = \lceil \log_2(r_0 / r) \rceil_+ + 1$ dyadic $(2/3)$-contraction steps (since
$(2/3) < 2^{-1/2}$, $2m$ steps satisfy $(2/3)^{2m} \le 2^{-m} \le r / r_0$, reaching radius
$\le 2r$). -/
noncomputable def packingBound (P₀ r₀ R r : ℝ) : ℕ :=
  (⌊P₀⌋₊ + 1) ^ (⌈R / r₀⌉₊ + 2 * (⌈Real.logb 2 (r₀ / r)⌉₊ + 1))

/-- Definitional unfolding of `Metric.packingBound`. -/
theorem packingBound_def (P₀ r₀ R r : ℝ) :
    packingBound P₀ r₀ R r =
      (⌊P₀⌋₊ + 1) ^ (⌈R / r₀⌉₊ + 2 * (⌈Real.logb 2 (r₀ / r)⌉₊ + 1)) := rfl

/-- `Metric.packingBound` is always strictly positive (`1 ≤ packingBound P₀ r₀ R r`). -/
theorem one_le_packingBound (P₀ r₀ R r : ℝ) : 1 ≤ packingBound P₀ r₀ R r := by
  rw [packingBound_def]
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

section CoverAndPackingBounds

/-- Single-scale covering step in a pseudometric space: if $X$ is $(P_0, s)$-packed, then every
closed ball $\overline{B}(y, 3s)$ is covered by at most $\lfloor P_0 \rfloor_+$ closed balls of
radius $2s$ centered in $\overline{B}(y, 3s)$. -/
theorem IsPacked.exists_closedBall_cover_three {X : Type*} [PseudoMetricSpace X] {P₀ s : ℝ}
    (h : IsPacked P₀ s X) (y : X) :
    ∃ F : Finset X, (F : Set X) ⊆ closedBall y (3 * s) ∧
      F.card ≤ ⌊P₀⌋₊ ∧ closedBall y (3 * s) ⊆ ⋃ z ∈ F, closedBall z (2 * s) := by
  have hle : ballPackingCard y (3 * s) s ≤ (⌊P₀⌋₊ : ℕ∞) :=
    (ballPackingCard_le_floor_iff h.1.le).mpr (h.2.2 y)
  have hfin : ballPackingCard y (3 * s) s ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  obtain ⟨F, hFsub, -, hFcard, hFcov⟩ :=
    exists_finset_closedBall_cover_of_ballPackingCard_ne_top y h.2.1 hfin
  exact ⟨F, hFsub, Nat.cast_le.mp (hFcard.trans hle), hFcov⟩

/-- Geodesic radial stepping lemma: in a geodesic pseudometric space $X$, if $d(z, x) \le A + B$
with $0 \le A$ and $0 \le B$, there exists $w \in \overline{B}(x, A)$ with $d(z, w) \le B$. -/
private lemma exists_mem_closedBall_dist_le_of_add {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {x z : X} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : dist z x ≤ A + B) :
    ∃ w ∈ closedBall x A, dist z w ≤ B := by
  by_cases hzx : dist z x ≤ A
  · exact ⟨z, mem_closedBall.mpr hzx, by simpa using hB⟩
  · push Not at hzx
    have hd_pos : 0 < dist x z := by rw [dist_comm]; exact hA.trans_lt hzx
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x z
    set t : ℝ := A / dist x z
    have ht0 : 0 ≤ t := div_nonneg hA hd_pos.le
    have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr (by rw [dist_comm]; exact hzx.le)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    refine ⟨γ t, ?_, ?_⟩
    · rw [mem_closedBall, dist_comm, hγ.dist_source_apply ht, div_mul_cancel₀ _ hd_pos.ne']
    · rw [dist_comm, hγ.dist_apply_target ht]
      calc (1 - A / dist x z) * dist x z
          = dist x z - A := by field_simp [hd_pos.ne']
        _ ≤ B := by rw [dist_comm]; linarith

/-- Inductive additive radius reduction in a geodesic $(P_0, r_0)$-packed space: for every
$k \in \mathbb{N}$ and $x \in X$, $\overline{B}(x, (k + 2) r_0)$ is covered by at most
$(\lfloor P_0 \rfloor_+ + 1)^k$ closed balls of radius $2 r_0$. -/
private lemma exists_cover_add_two_mul {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {P₀ r₀ : ℝ} (hpack : IsPacked P₀ r₀ X) (x : X) :
    ∀ k : ℕ, ∃ F : Finset X, F.card ≤ (⌊P₀⌋₊ + 1) ^ k ∧
      closedBall x (((k : ℝ) + 2) * r₀) ⊆ ⋃ y ∈ F, closedBall y (2 * r₀)
  | 0 => ⟨{x}, by simp, fun z hz ↦ by simpa using hz⟩
  | k + 1 => by
    classical
    obtain ⟨F, hFcard, hFcov⟩ := exists_cover_add_two_mul hpack x k
    choose G _ hGcard hGcov using fun y : X ↦ hpack.exists_closedBall_cover_three y
    refine ⟨F.biUnion G, ?_, fun z hz ↦ ?_⟩
    · calc (F.biUnion G).card
          ≤ ∑ y ∈ F, (G y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ F, ⌊P₀⌋₊ := Finset.sum_le_sum fun y _ ↦ hGcard y
        _ = F.card * ⌊P₀⌋₊ := by simp
        _ ≤ F.card * (⌊P₀⌋₊ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ ≤ (⌊P₀⌋₊ + 1) ^ k * (⌊P₀⌋₊ + 1) := Nat.mul_le_mul_right _ hFcard
        _ = (⌊P₀⌋₊ + 1) ^ (k + 1) := (pow_succ _ _).symm
    · have hz' : dist z x ≤ ((k : ℝ) + 2) * r₀ + r₀ := by
        have h1 := mem_closedBall.mp hz
        push_cast at h1 ⊢
        linarith
      obtain ⟨w, hw, hzw⟩ := exists_mem_closedBall_dist_le_of_add
        (mul_nonneg (by positivity) hpack.2.1.le) hpack.2.1.le hz'
      obtain ⟨y, hyF, hwy⟩ := mem_iUnion₂.mp (hFcov hw)
      have hzy : z ∈ closedBall y (3 * r₀) := mem_closedBall.mpr (by
        linarith [dist_triangle z w y, mem_closedBall.mp hwy])
      obtain ⟨u, huG, hzu⟩ := mem_iUnion₂.mp (hGcov y hzy)
      exact mem_iUnion₂.mpr ⟨u, Finset.mem_biUnion.mpr ⟨y, hyF, huG⟩, hzu⟩

/-- **Large-scale covering at scale $r_0$**: in a geodesic $(P_0, r_0)$-packed pseudometric space,
every closed ball $\overline{B}(x, R)$ is covered by at most
$(\lfloor P_0 \rfloor_+ + 1)^{\lceil R / r_0 \rceil_+}$ closed balls of radius $2 r_0$. -/
theorem IsPacked.exists_closedBall_cover_two_mul {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {P₀ r₀ : ℝ} (hpack : IsPacked P₀ r₀ X) (x : X) (R : ℝ) :
    ∃ F : Finset X, F.card ≤ (⌊P₀⌋₊ + 1) ^ ⌈R / r₀⌉₊ ∧
      closedBall x R ⊆ ⋃ y ∈ F, closedBall y (2 * r₀) := by
  set k := ⌈R / r₀⌉₊
  obtain ⟨F, hFcard, hFcov⟩ := exists_cover_add_two_mul hpack x k
  refine ⟨F, hFcard, (closedBall_subset_closedBall ?_).trans hFcov⟩
  have hle : R ≤ (k : ℝ) * r₀ := by
    have hdiv : R / r₀ ≤ k := Nat.le_ceil _
    exact (div_le_iff₀ hpack.2.1).mp hdiv
  linarith [hpack.2.1]

/-- **Large-scale packing bound at scale $r_0$**: in a geodesic $(P_0, r_0)$-packed pseudometric
space, for every $x \in X$ and $R \in \mathbb{R}$,
`ballPackingCard x R r₀ ≤ ((⌊P₀⌋₊ + 1) ^ ⌈R / r₀⌉₊ : ℕ)` and hence
`(ballPackingCard x R r₀ : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + P₀) ^ ⌈R / r₀⌉₊)`. -/
theorem IsPacked.ballPackingCard_le_pow_ceil {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {P₀ r₀ : ℝ} (hpack : IsPacked P₀ r₀ X) (x : X) (R : ℝ) :
    ballPackingCard x R r₀ ≤ (((⌊P₀⌋₊ + 1) ^ ⌈R / r₀⌉₊ : ℕ) : ℕ∞) := by
  classical
  set k := ⌈R / r₀⌉₊
  rw [ballPackingCard_le_natCast_iff]
  intro S hsub hsep
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0, pow_zero]
    have hR0 : R ≤ 0 := by
      have hceil : R / r₀ ≤ (k : ℝ) := Nat.le_ceil (R / r₀)
      rw [hk0, Nat.cast_zero] at hceil
      have hmul := (div_le_iff₀ hpack.2.1).mp hceil
      linarith
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    have hgt := hsep a (Finset.mem_coe.mpr ha) b (Finset.mem_coe.mpr hb) hab
    have ha' : dist a x ≤ 0 := (mem_closedBall.mp (hsub (Finset.mem_coe.mpr ha))).trans hR0
    have hb' : dist b x ≤ 0 := (mem_closedBall.mp (hsub (Finset.mem_coe.mpr hb))).trans hR0
    linarith [dist_triangle_right a b x, hpack.2.1]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    obtain ⟨F, hFcard, hFcov⟩ := exists_cover_add_two_mul hpack x m
    have hR_le : R ≤ ((m : ℝ) + 2) * r₀ := by
      have hdiv : R / r₀ ≤ (k : ℝ) := Nat.le_ceil _
      have hmul : R ≤ (k : ℝ) * r₀ := (div_le_iff₀ hpack.2.1).mp hdiv
      have hkm : (k : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm
      rw [hkm] at hmul
      linarith [hpack.2.1]
    have hScov : (S : Set X) ⊆ ⋃ y ∈ F, closedBall y (2 * r₀) :=
      (hsub.trans (closedBall_subset_closedBall hR_le)).trans hFcov
    have hS_union : S ⊆ F.biUnion fun y ↦ S.filter (· ∈ closedBall y (2 * r₀)) := fun z hz ↦ by
      obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hScov (Finset.mem_coe.mpr hz))
      exact Finset.mem_biUnion.mpr ⟨y, hyF, Finset.mem_filter.mpr ⟨hz, hzy⟩⟩
    calc S.card
        ≤ (F.biUnion fun y ↦ S.filter (· ∈ closedBall y (2 * r₀))).card :=
          Finset.card_le_card hS_union
      _ ≤ ∑ y ∈ F, (S.filter (· ∈ closedBall y (2 * r₀))).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ F, ⌊P₀⌋₊ := Finset.sum_le_sum fun y _ ↦ Nat.le_floor <| by
          refine hpack.2.2 y (S.filter (· ∈ closedBall y (2 * r₀))) ?_ ?_
          · intro z hz
            have hz' := (Finset.mem_filter.mp hz).2
            exact closedBall_subset_closedBall (by linarith [hpack.2.1]) hz'
          · refine hsep.subset fun z hz ↦ ?_
            exact Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1
      _ = F.card * ⌊P₀⌋₊ := by simp
      _ ≤ F.card * (⌊P₀⌋₊ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ (⌊P₀⌋₊ + 1) ^ m * (⌊P₀⌋₊ + 1) := Nat.mul_le_mul_right _ hFcard
      _ = (⌊P₀⌋₊ + 1) ^ k := by rw [hm, pow_succ]

/-- Real-valued global packing bound at scale $r_0$: in a geodesic $(P_0, r_0)$-packed pseudometric
space, `(globalPackingCard X R r₀ : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + P₀) ^ ⌈R / r₀⌉₊)`. -/
theorem IsPacked.globalPackingCard_le_pow_ceil {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {P₀ r₀ : ℝ} (hpack : IsPacked P₀ r₀ X) (R : ℝ) :
    (globalPackingCard X R r₀ : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + P₀) ^ ⌈R / r₀⌉₊) := by
  rw [globalPackingCard_def, ENat.toENNReal_iSup, iSup_le_iff]
  intro x
  have h1 : (ballPackingCard x R r₀ : ℝ≥0∞) ≤ (((⌊P₀⌋₊ + 1) ^ ⌈R / r₀⌉₊ : ℕ) : ℝ≥0∞) := by
    simpa only [ENat.toENNReal_coe] using
      ENat.toENNReal_le.mpr (hpack.ballPackingCard_le_pow_ceil x R)
  refine h1.trans ?_
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith [Nat.floor_le hpack.1.le]

/-- Iterative $(2/3)$-scale contraction covering: if $X$ satisfies `IsPacked P₀ s X` for all
$0 < s \le r_0$, then starting from a cover of $A$ by $\le M$ closed balls of radius $2 s_0$
($0 < s_0 \le r_0$), for every $n \in \mathbb{N}$ there is a cover of $A$ by at most
$M \cdot (\lfloor P_0 \rfloor_+ + 1)^n$ closed balls of radius $2 \cdot (2 / 3)^n s_0$. -/
private lemma exists_cover_mul_two_thirds_pow {X : Type*} [PseudoMetricSpace X] {P₀ r₀ s₀ : ℝ}
    (hprop : ∀ {s : ℝ}, 0 < s → s ≤ r₀ → IsPacked P₀ s X) (hs₀ : 0 < s₀) (hs₀_le : s₀ ≤ r₀)
    {A : Set X} {M : ℕ} (hA : ∃ F₀ : Finset X, F₀.card ≤ M ∧ A ⊆ ⋃ y ∈ F₀, closedBall y (2 * s₀)) :
    ∀ n : ℕ, ∃ F : Finset X, F.card ≤ M * (⌊P₀⌋₊ + 1) ^ n ∧
      A ⊆ ⋃ y ∈ F, closedBall y (2 * ((2 / 3 : ℝ) ^ n * s₀))
  | 0 => by
    obtain ⟨F₀, hF₀card, hF₀cov⟩ := hA
    exact ⟨F₀, by simpa using hF₀card, by simpa using hF₀cov⟩
  | n + 1 => by
    classical
    obtain ⟨F, hFcard, hFcov⟩ := exists_cover_mul_two_thirds_pow hprop hs₀ hs₀_le hA n
    set s_next : ℝ := (2 / 3 : ℝ) ^ (n + 1) * s₀
    have hs_pos : 0 < s_next := by positivity
    have hs_le : s_next ≤ r₀ :=
      (mul_le_of_le_one_left hs₀.le (pow_le_one₀ (by positivity) (by norm_num))).trans hs₀_le
    have hpack_next : IsPacked P₀ s_next X := hprop hs_pos hs_le
    choose G _ hGcard hGcov using fun y : X ↦ hpack_next.exists_closedBall_cover_three y
    refine ⟨F.biUnion G, ?_, fun z hz ↦ ?_⟩
    · calc (F.biUnion G).card
          ≤ ∑ y ∈ F, (G y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ F, ⌊P₀⌋₊ := Finset.sum_le_sum fun y _ ↦ hGcard y
        _ = F.card * ⌊P₀⌋₊ := by simp
        _ ≤ F.card * (⌊P₀⌋₊ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ ≤ (M * (⌊P₀⌋₊ + 1) ^ n) * (⌊P₀⌋₊ + 1) := Nat.mul_le_mul_right _ hFcard
        _ = M * (⌊P₀⌋₊ + 1) ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
    · obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hFcov hz)
      have hrad : 2 * ((2 / 3 : ℝ) ^ n * s₀) = 3 * s_next := by
        dsimp only [s_next]
        rw [pow_succ]
        ring
      rw [hrad] at hzy
      obtain ⟨u, huG, hzu⟩ := mem_iUnion₂.mp (hGcov y hzy)
      exact mem_iUnion₂.mpr ⟨u, Finset.mem_biUnion.mpr ⟨y, hyF, huG⟩, hzu⟩

private lemma two_thirds_pow_two_mul_le {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    (2 / 3 : ℝ) ^ (2 * ⌈Real.logb 2 (r₀ / r)⌉₊) * r₀ ≤ r := by
  by_cases hrr₀ : r₀ ≤ r
  · calc (2 / 3 : ℝ) ^ (2 * ⌈Real.logb 2 (r₀ / r)⌉₊) * r₀
        ≤ 1 * r₀ := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (by positivity) (by norm_num)) hr₀.le
      _ = r₀ := one_mul r₀
      _ ≤ r := hrr₀
  · push Not at hrr₀
    set m := ⌈Real.logb 2 (r₀ / r)⌉₊
    have hm_ge : Real.logb 2 (r₀ / r) ≤ (m : ℝ) := Nat.le_ceil _
    have hpow2 : r₀ / r ≤ (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      calc r₀ / r = (2 : ℝ) ^ Real.logb 2 (r₀ / r) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hr₀ hr)).symm
        _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
    have h49 : ((2 / 3 : ℝ) ^ 2) ^ m ≤ ((1 / 2 : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) (by norm_num) m
    have h1 : (2 / 3 : ℝ) ^ (2 * m) = ((2 / 3 : ℝ) ^ 2) ^ m := pow_mul (2 / 3) 2 m
    have h2 : ((1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    have hr₀_le : r₀ ≤ r * (2 : ℝ) ^ m := by
      linarith [(div_le_iff₀ hr).mp hpow2]
    calc (2 / 3 : ℝ) ^ (2 * m) * r₀
        ≤ ((1 / 2 : ℝ) ^ m) * (r * (2 : ℝ) ^ m) := by
          rw [h1]
          exact mul_le_mul h49 hr₀_le hr₀.le (by positivity)
      _ = r * (((1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m) := by ring
      _ = r := by rw [h2, mul_one]

/-- **Multiscale ball-covering propagation**: in a geodesic $(P_0, r_0)$-packed pseudometric space
satisfying small-scale packing propagation (`∀ 0 < s ≤ r₀, IsPacked P₀ s X`), for every $x \in X$,
every $R \in \mathbb{R}$, and every $r > 0$, $\overline{B}(x, R)$ is covered by at most
`packingBound P₀ r₀ R r` closed balls of radius $r$ (and hence also of radius $2r$). -/
theorem exists_closedBall_cover_packingBound_of_forall_isPacked {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {P₀ r₀ : ℝ}
    (hprop : ∀ {s : ℝ}, 0 < s → s ≤ r₀ → IsPacked P₀ s X) (hr₀ : 0 < r₀)
    (x : X) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset X, F.card ≤ packingBound P₀ r₀ R r ∧
      closedBall x R ⊆ ⋃ y ∈ F, closedBall y r := by
  have hpack₀ : IsPacked P₀ r₀ X := hprop hr₀ le_rfl
  obtain ⟨F₀, hF₀card, hF₀cov⟩ := hpack₀.exists_closedBall_cover_two_mul x R
  set n : ℕ := 2 * (⌈Real.logb 2 (r₀ / r)⌉₊ + 1)
  obtain ⟨F, hFcard, hFcov⟩ := exists_cover_mul_two_thirds_pow hprop hr₀ le_rfl
    ⟨F₀, hF₀card, hF₀cov⟩ n
  refine ⟨F, ?_, hFcov.trans (iUnion₂_mono fun y _ ↦ closedBall_subset_closedBall ?_)⟩
  · rw [packingBound_def, pow_add]
    exact hFcard
  · have hm := two_thirds_pow_two_mul_le hr₀ hr
    have hn_eq : (2 / 3 : ℝ) ^ n * r₀ =
        (4 / 9 : ℝ) * ((2 / 3 : ℝ) ^ (2 * ⌈Real.logb 2 (r₀ / r)⌉₊) * r₀) := by
      dsimp only [n]
      rw [mul_add, pow_add]
      ring
    rw [hn_eq]
    linarith

/-- **Multiscale ball-covering propagation for $\mathrm{CAT}(0)$ spaces**: in a $\mathrm{CAT}(0)$
metric space $X$ with `Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`, for every
$x \in X$, $R \in \mathbb{R}$, and $r > 0$, $\overline{B}(x, R)$ is covered by at most
`packingBound P₀ r₀ R r` closed balls of radius $r$ (and of radius $2r$). -/
theorem IsPacked.exists_closedBall_cover_packingBound {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) (x : X) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset X, F.card ≤ packingBound P₀ r₀ R r ∧
      closedBall x R ⊆ ⋃ y ∈ F, closedBall y r :=
  exists_closedBall_cover_packingBound_of_forall_isPacked
    (fun hs hs_le ↦ hpack.of_le hray hs hs_le) hpack.2.1 x R hr

/-- **Multiscale ball-packing bound (`[CavS20, Theorem 4.2]`)**: in a $\mathrm{CAT}(0)$ metric
space $X$ with `Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`, for every $x \in X$,
$R \in \mathbb{R}$, and $r > 0$, `ballPackingCard x R r ≤ packingBound P₀ r₀ R r`. -/
theorem IsPacked.ballPackingCard_le_packingBound {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) (x : X) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ballPackingCard x R r ≤ (packingBound P₀ r₀ R r : ℕ∞) := by
  classical
  obtain ⟨F, hFcard, hFcov⟩ := hpack.exists_closedBall_cover_packingBound hray x R hr
  rw [ballPackingCard_le_natCast_iff]
  intro S hsub hsep
  have hScov : (S : Set X) ⊆ ⋃ y ∈ F, closedBall y r := hsub.trans hFcov
  have hchoose : ∀ z : S, ∃ y : F, z.val ∈ closedBall y.val r := fun z ↦ by
    obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hScov z.property)
    exact ⟨⟨y, hyF⟩, hzy⟩
  choose f hfz using hchoose
  have hinj : Function.Injective f := fun z₁ z₂ heq ↦ by
    have hfy : (f z₁).val = (f z₂).val := congrArg Subtype.val heq
    by_contra hne
    have hz_ne : z₁.val ≠ z₂.val := fun h ↦ hne (Subtype.ext h)
    have hgt : 2 * r < dist z₁.val z₂.val := hsep z₁.val z₁.property z₂.val z₂.property hz_ne
    have hd1 : dist z₁.val (f z₁).val ≤ r := mem_closedBall.mp (hfz z₁)
    have hd2 : dist z₂.val (f z₁).val ≤ r := hfy ▸ mem_closedBall.mp (hfz z₂)
    linarith [dist_triangle_right z₁.val z₂.val (f z₁).val]
  have hle : S.card ≤ F.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  exact hle.trans hFcard

/-- **Global multiscale packing bound**: in a $\mathrm{CAT}(0)$ metric space $X$ with
`Metric.HasGeodesicRayExtension` and `Metric.IsPacked P₀ r₀ X`, for every $R \in \mathbb{R}$ and
$r > 0$, `globalPackingCard X R r ≤ packingBound P₀ r₀ R r` (in particular,
`globalPackingCard X R r ≠ ⊤`). -/
theorem IsPacked.globalPackingCard_le_packingBound {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    globalPackingCard X R r ≤ (packingBound P₀ r₀ R r : ℕ∞) :=
  iSup_le fun x ↦ hpack.ballPackingCard_le_packingBound hray x R hr

/-- Finiteness of `Metric.globalPackingCard` at all radii $R \in \mathbb{R}$ and positive scales
$r > 0$ in a $\mathrm{CAT}(0)$ metric space with `Metric.HasGeodesicRayExtension` and
`Metric.IsPacked P₀ r₀ X`. -/
theorem IsPacked.globalPackingCard_ne_top {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    globalPackingCard X R r ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hpack.globalPackingCard_le_packingBound hray R hr)

/-- **Properness of complete geodesically complete packed $\mathrm{CAT}(0)$ spaces (`Prop 2.5`)**:
every complete $\mathrm{CAT}(0)$ metric space satisfying `Metric.HasGeodesicRayExtension` and
`Metric.IsPacked P₀ r₀ X` is a `ProperSpace`. -/
theorem IsPacked.properSpace {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] (hray : HasGeodesicRayExtension X) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) : ProperSpace X := by
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun x R _ ↦ ?_
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_, isClosed_closedBall.isComplete⟩
  obtain ⟨F, -, hFcov⟩ := hpack.exists_closedBall_cover_packingBound hray x R (half_pos hε)
  refine ⟨(F : Set X), F.finite_toSet, hFcov.trans (iUnion₂_mono fun y _ ↦ ?_)⟩
  exact closedBall_subset_ball (half_lt_self hε)

end CoverAndPackingBounds
end BallCoveringPropagation

/-! ### Euclidean Flat Rank Bound (`Prop 2.5(iii)`) -/

section FlatRankBound

/-- **Euclidean flat rank bound (`2 * k ≤ P₀`)**: if `EuclideanSpace ℝ (Fin k)` embeds
isometrically into a pseudometric space $X$ satisfying `Metric.IsPacked P₀ r₀ X`, then
$2k \le P_0$. -/
theorem two_mul_le_of_isometry_euclideanSpace_of_isPacked {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → X} (hf : Isometry f) {P₀ r₀ : ℝ}
    (hpack : IsPacked P₀ r₀ X) : (2 * (k : ℝ)) ≤ P₀ := by
  classical
  have hE : IsPacked P₀ r₀ (EuclideanSpace ℝ (Fin k)) := hpack.of_isometry hf
  have hr₀ : 0 < r₀ := hE.2.1
  let pt : Fin k ⊕ Fin k → EuclideanSpace ℝ (Fin k)
    | Sum.inl i => EuclideanSpace.single i (2 * r₀)
    | Sum.inr i => EuclideanSpace.single i (-(2 * r₀))
  have hnorm_pt : ∀ s, ‖pt s‖ = 2 * r₀ := fun s ↦ by
    cases s with
    | inl i =>
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    | inr i =>
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hinner_single : ∀ (i j : Fin k) (a b : ℝ),
      inner ℝ (EuclideanSpace.single i a) (EuclideanSpace.single j b) =
        if i = j then a * b else 0 := fun i j a b ↦ by
    rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, PiLp.single_apply]
    split_ifs with hij
    · subst hij; rfl
    · simp
  have hinj : Function.Injective pt := by
    intro s₁ s₂ heq
    cases s₁ with
    | inl i =>
      cases s₂ with
      | inl j =>
        congr 1
        by_contra hij
        have hval : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (pt (Sum.inl i)) =
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (pt (Sum.inl j)) := by rw [heq]
        simp only [pt, hinner_single, ↓reduceIte, hij, one_mul] at hval
        linarith
      | inr j =>
        exfalso
        have hval : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (pt (Sum.inl i)) =
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (pt (Sum.inr j)) := by rw [heq]
        simp only [pt, hinner_single, ↓reduceIte, one_mul] at hval
        split_ifs at hval <;> linarith
    | inr i =>
      cases s₂ with
      | inl j =>
        exfalso
        have hval : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (pt (Sum.inr i)) =
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (pt (Sum.inl j)) := by rw [heq]
        simp only [pt, hinner_single, ↓reduceIte, one_mul] at hval
        split_ifs at hval <;> linarith
      | inr j =>
        congr 1
        by_contra hij
        have hval : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (pt (Sum.inr i)) =
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (pt (Sum.inr j)) := by rw [heq]
        simp only [pt, hinner_single, ↓reduceIte, hij, one_mul] at hval
        linarith
  let S : Finset (EuclideanSpace ℝ (Fin k)) := Finset.univ.image pt
  have hScard : S.card = 2 * k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, two_mul]
  have hSsub : (S : Set (EuclideanSpace ℝ (Fin k))) ⊆ closedBall 0 (3 * r₀) := by
    rw [Finset.coe_image]
    rintro _ ⟨s, -, rfl⟩
    rw [mem_closedBall, dist_zero_right, hnorm_pt]
    linarith
  have hSsep : IsDistSeparated (2 * r₀) (S : Set (EuclideanSpace ℝ (Fin k))) := by
    rw [Finset.coe_image]
    rintro _ ⟨s₁, -, rfl⟩ _ ⟨s₂, -, rfl⟩ hne
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg pt h)
    have hinner : inner ℝ (pt s₁) (pt s₂) ≤ 0 := by
      cases s₁ with
      | inl i =>
        cases s₂ with
        | inl j =>
          have hij : i ≠ j := fun h ↦ hs_ne (congrArg Sum.inl h)
          simp [pt, hinner_single, hij]
        | inr j =>
          simp only [pt, hinner_single]
          split_ifs <;> nlinarith
      | inr i =>
        cases s₂ with
        | inl j =>
          simp only [pt, hinner_single]
          split_ifs <;> nlinarith
        | inr j =>
          have hij : i ≠ j := fun h ↦ hs_ne (congrArg Sum.inr h)
          simp [pt, hinner_single, hij]
    have hdist_sq : 8 * r₀ ^ 2 ≤ dist (pt s₁) (pt s₂) ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hnorm_pt, hnorm_pt]
      nlinarith
    have hlt_sq : (2 * r₀) ^ 2 < dist (pt s₁) (pt s₂) ^ 2 := by nlinarith
    nlinarith [dist_nonneg (x := pt s₁) (y := pt s₂)]
  have hcard_le := hE.2.2 0 S hSsub hSsep
  rw [hScard] at hcard_le
  exact_mod_cast hcard_le

end FlatRankBound

end Metric

