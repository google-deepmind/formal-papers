module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Intrinsic Čech Nerve Simplices and First $\mathbb{F}_2$ Homology

This module constructs the intrinsic Čech nerve complex $\check{C}_r(X)$ of a pseudometric space
$X$ at scale $r \in \mathbb{R}$, its simplicial boundary operators over $\mathbb{F}_2$ (`ZMod 2`),
its first simplicial homology module $H_1(\check{C}_r(X); \mathbb{F}_2)$, and its functoriality
under scale inclusions and isometric equivalences:

1. **Intrinsic Čech simplices and witnesses** (`Metric.IsIntrinsicCechSimplex`,
   `Metric.IntrinsicCechSimplex`): nonempty finite subsets $\sigma \subseteq X$ whose closed
   intrinsic $r$-balls have nonempty common intersection, face/scale closure, diameter bound $2 r$,
   $1$-Lipschitz pushforward, $1$- and $2$-simplex constructors, and witnesses on $\mathbb{R}$.
2. **Simplicial $\mathbb{F}_2$ boundary operators**: `Metric.intrinsicCechBoundary1`,
   `Metric.intrinsicCechBoundary2`, explicit face expansions, and $\partial_1 \circ \partial_2 = 0$.
3. **First intrinsic Čech homology and functoriality**: `Metric.intrinsicCechCycles1`,
   `Metric.intrinsicCechBoundaries1`, `Metric.IntrinsicCechH1 X r`, functorial scale transition
   maps `Metric.intrinsicCechH1Map`, and natural linear isomorphisms
   `Metric.intrinsicCechH1IsoOfIsometryEquiv` induced by `X ≃ᵢ Y`.

## Main declarations

- `Metric.IsIntrinsicCechSimplex`, `Metric.IntrinsicCechSimplex`, `Metric.mkIntrinsicCech1Simplex`,
  `Metric.mkIntrinsicCech2Simplex`, `Metric.eraseIntrinsicCechFace2`,
  `Metric.exists_isIntrinsicCechSimplex_real`, `Metric.exists_not_isIntrinsicCechSimplex_real`,
  `Metric.intrinsicCechBoundary1`, `Metric.intrinsicCechBoundary2`,
  `Metric.intrinsicCechBoundary1_comp_intrinsicCechBoundary2`.
- `Metric.intrinsicCechCycles1`, `Metric.intrinsicCechBoundaries1`,
  `Metric.intrinsicCechBoundaries1_le_intrinsicCechCycles1`, `Metric.IntrinsicCechH1`,
  `Metric.intrinsicCechH1Mk`, `Metric.intrinsicCechChain1Map`, `Metric.intrinsicCechChain2Map`,
  `Metric.intrinsicCechCycles1Map`, `Metric.intrinsicCechH1Map`,
  `Metric.intrinsicCechChain1IsoOfIsometryEquiv`, `Metric.intrinsicCechChain2IsoOfIsometryEquiv`,
  `Metric.intrinsicCechCycles1IsoOfIsometryEquiv`, `Metric.intrinsicCechH1IsoOfIsometryEquiv`.
-/

@[expose] public section

namespace Metric

/-! ### 1. Intrinsic Čech Nerve Simplices and $\mathbb{F}_2$ Boundary Operators -/

/-- A finite subset $\sigma \subseteq X$ of a pseudometric space $X$ is an *intrinsic Čech simplex*
at scale $r \in \mathbb{R}$ if $\sigma$ is nonempty and the closed intrinsic balls
$\{\overline{B}(x, r)\}_{x \in \sigma}$ have nonempty common intersection. -/
def IsIntrinsicCechSimplex (X : Type*) [PseudoMetricSpace X] (r : ℝ) (σ : Finset X) : Prop :=
  σ.Nonempty ∧ (⋂ x ∈ σ, Metric.closedBall x r).Nonempty

/-- Definitional unfolding of `Metric.IsIntrinsicCechSimplex`. -/
theorem isIntrinsicCechSimplex_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) (σ : Finset X) :
    IsIntrinsicCechSimplex X r σ = (σ.Nonempty ∧ (⋂ x ∈ σ, Metric.closedBall x r).Nonempty) := rfl

section CechSimplices

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Characterization of `Metric.IsIntrinsicCechSimplex X r σ` as nonemptiness of $\sigma$ and of
the common intersection of closed $r$-balls centered at points of $\sigma$. -/
@[simp, grind =] theorem isIntrinsicCechSimplex_iff {r : ℝ} {σ : Finset X} :
    IsIntrinsicCechSimplex X r σ ↔ σ.Nonempty ∧ (⋂ x ∈ σ, Metric.closedBall x r).Nonempty :=
  Iff.rfl

/-- Explicit witness characterization of `Metric.IsIntrinsicCechSimplex`: $\sigma$ is nonempty and
some $w \in X$ satisfies $\mathrm{dist}(x, w) \le r$ for every $x \in \sigma$. -/
theorem isIntrinsicCechSimplex_iff_exists {r : ℝ} {σ : Finset X} :
    IsIntrinsicCechSimplex X r σ ↔ σ.Nonempty ∧ ∃ w : X, ∀ x ∈ σ, dist x w ≤ r := by
  rw [isIntrinsicCechSimplex_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, hw⟩ ↦ ⟨w, fun x hx ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
  · have hwx := Set.mem_iInter₂.mp hw x hx
    rwa [Metric.mem_closedBall, dist_comm] at hwx
  · exact Set.mem_iInter₂.mpr fun x hx ↦ by rw [Metric.mem_closedBall, dist_comm]; exact hw x hx

/-- Every intrinsic Čech simplex is nonempty as a finite set. -/
theorem IsIntrinsicCechSimplex.nonempty {r : ℝ} {σ : Finset X}
    (hσ : IsIntrinsicCechSimplex X r σ) : σ.Nonempty := hσ.1

/-- Extraction of a common $r$-ball center witness $w \in X$ for an intrinsic Čech simplex. -/
theorem IsIntrinsicCechSimplex.exists_witness {r : ℝ} {σ : Finset X}
    (hσ : IsIntrinsicCechSimplex X r σ) : ∃ w : X, ∀ x ∈ σ, dist x w ≤ r :=
  (isIntrinsicCechSimplex_iff_exists.mp hσ).2

/-- Downward closure of `Metric.IsIntrinsicCechSimplex` under nonempty subsets $\tau \subseteq
\sigma$. -/
theorem IsIntrinsicCechSimplex.mono_subset {r : ℝ} {τ σ : Finset X}
    (hσ : IsIntrinsicCechSimplex X r σ) (hτσ : τ ⊆ σ) (hτ : τ.Nonempty) :
    IsIntrinsicCechSimplex X r τ := by
  obtain ⟨_, w, hw⟩ := isIntrinsicCechSimplex_iff_exists.mp hσ
  exact isIntrinsicCechSimplex_iff_exists.mpr ⟨hτ, w, fun x hx ↦ hw x (hτσ hx)⟩

/-- Scale monotonicity of `Metric.IsIntrinsicCechSimplex` for $r_1 \le r_2$. -/
theorem IsIntrinsicCechSimplex.mono_radius {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {σ : Finset X}
    (hσ : IsIntrinsicCechSimplex X r₁ σ) : IsIntrinsicCechSimplex X r₂ σ := by
  obtain ⟨hne, w, hw⟩ := isIntrinsicCechSimplex_iff_exists.mp hσ
  exact isIntrinsicCechSimplex_iff_exists.mpr ⟨hne, w, fun x hx ↦ (hw x hx).trans hr⟩

/-- At negative scale $r < 0$, no finite subset is an intrinsic Čech simplex. -/
theorem not_isIntrinsicCechSimplex_of_neg {r : ℝ} (hr : r < 0) (σ : Finset X) :
    ¬ IsIntrinsicCechSimplex X r σ := by
  intro h
  obtain ⟨⟨x, hx⟩, w, hw⟩ := isIntrinsicCechSimplex_iff_exists.mp h
  linarith [hw x hx, dist_nonneg (x := x) (y := w)]

/-- Every singleton $\{x\}$ is an intrinsic Čech $0$-simplex for $0 \le r$. -/
theorem isIntrinsicCechSimplex_singleton {r : ℝ} (hr : 0 ≤ r) (x : X) :
    IsIntrinsicCechSimplex X r ({x} : Finset X) :=
  isIntrinsicCechSimplex_iff_exists.mpr ⟨Finset.singleton_nonempty x, x, fun y hy ↦ by
    rw [Finset.mem_singleton.mp hy, dist_self]; exact hr⟩

/-- Two points $x, y \in X$ within distance $r$ of a common witness $w \in X$ form an intrinsic
Čech simplex $\{x, y\}$. -/
theorem isIntrinsicCechSimplex_pair_of_witness [DecidableEq X] {r : ℝ} {x y w : X}
    (hxw : dist x w ≤ r) (hyw : dist y w ≤ r) :
    IsIntrinsicCechSimplex X r ({x, y} : Finset X) := by
  refine isIntrinsicCechSimplex_iff_exists.mpr ⟨⟨x, by simp⟩, w, fun u hu ↦ ?_⟩
  rcases Finset.mem_insert.mp hu with rfl | hy
  · exact hxw
  · exact Finset.mem_singleton.mp hy ▸ hyw

/-- Three points $a, b, c \in X$ within distance $r$ of a common witness $w \in X$ form an
intrinsic Čech simplex $\{a, b, c\}$. -/
theorem isIntrinsicCechSimplex_triple_of_witness [DecidableEq X] {r : ℝ} {a b c w : X}
    (haw : dist a w ≤ r) (hbw : dist b w ≤ r) (hcw : dist c w ≤ r) :
    IsIntrinsicCechSimplex X r ({a, b, c} : Finset X) := by
  refine isIntrinsicCechSimplex_iff_exists.mpr ⟨⟨a, by simp⟩, w, fun u hu ↦ ?_⟩
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact haw
  · rcases Finset.mem_insert.mp hu' with rfl | hu''
    · exact hbw
    · exact Finset.mem_singleton.mp hu'' ▸ hcw

/-- Pairwise vertex distances in an intrinsic Čech $r$-simplex are bounded by $2 r$. -/
theorem dist_le_two_mul_of_isIntrinsicCechSimplex {r : ℝ} {σ : Finset X}
    (hσ : IsIntrinsicCechSimplex X r σ) {x y : X} (hx : x ∈ σ) (hy : y ∈ σ) :
    dist x y ≤ 2 * r := by
  obtain ⟨_, w, hw⟩ := isIntrinsicCechSimplex_iff_exists.mp hσ
  linarith [dist_triangle x w y, hw x hx, hw y hy, dist_comm w y]

/-- Non-expansive maps push forward intrinsic Čech $r$-simplices. -/
theorem IsIntrinsicCechSimplex.image_of_dist_le [DecidableEq Y] {r : ℝ} {f : X → Y}
    (hf : ∀ x y : X, dist (f x) (f y) ≤ dist x y) {σ : Finset X}
    (hσ : IsIntrinsicCechSimplex X r σ) :
    IsIntrinsicCechSimplex Y r (σ.image f) := by
  obtain ⟨hne, w, hw⟩ := isIntrinsicCechSimplex_iff_exists.mp hσ
  refine isIntrinsicCechSimplex_iff_exists.mpr ⟨hne.image f, f w, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact (hf x w).trans (hw x hx)

end CechSimplices

/-- Positive witness for `Metric.IsIntrinsicCechSimplex` on the nontrivial space $\mathbb{R}$:
$\{0, 2\}$ is an intrinsic Čech $1$-simplex at radius $r = 1$ (with midpoint witness $1$). -/
theorem exists_isIntrinsicCechSimplex_real :
    ∃ σ : Finset ℝ, σ.card = 2 ∧ IsIntrinsicCechSimplex ℝ 1 σ := by
  refine ⟨{0, 2}, by norm_num,
    isIntrinsicCechSimplex_iff_exists.mpr ⟨⟨0, by simp⟩, 1, fun x hx ↦ ?_⟩⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · simp [Real.dist_eq]
  · rw [Finset.mem_singleton.mp hx']; norm_num [Real.dist_eq]

/-- Negative witness for `Metric.IsIntrinsicCechSimplex` on $\mathbb{R}$: $\{0, 3\}$ is not an
intrinsic Čech simplex at radius $r = 1$. -/
theorem exists_not_isIntrinsicCechSimplex_real :
    ∃ σ : Finset ℝ, σ.card = 2 ∧ ¬ IsIntrinsicCechSimplex ℝ 1 σ := by
  refine ⟨{0, 3}, by norm_num, fun h ↦ ?_⟩
  have hd := dist_le_two_mul_of_isIntrinsicCechSimplex h (x := (0 : ℝ)) (y := 3)
    (by simp) (by simp)
  norm_num [Real.dist_eq] at hd

/-- Type of $k$-simplices of the intrinsic Čech nerve $\check{C}_r(X)$ on a pseudometric space $X$
at scale $r \in \mathbb{R}$, consisting of finite subsets $\sigma \subseteq X$ of cardinality
$k + 1$ satisfying `Metric.IsIntrinsicCechSimplex X r σ`. -/
abbrev IntrinsicCechSimplex (X : Type*) [PseudoMetricSpace X] (r : ℝ) (k : ℕ) : Type _ :=
  {σ : Finset X // σ.card = k + 1 ∧ IsIntrinsicCechSimplex X r σ}

section BoundaryOperators

variable {X : Type*} [PseudoMetricSpace X]

/-- Construct an intrinsic Čech $1$-simplex $\{a, b\}$ from $a \ne b$ and a common $r$-ball
witness. -/
noncomputable def mkIntrinsicCech1Simplex {r : ℝ} {a b : X} (hab : a ≠ b)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) : IntrinsicCechSimplex X r 1 := by
  classical
  exact ⟨{a, b}, Finset.card_pair hab,
    let ⟨w, haw, hbw⟩ := hw; isIntrinsicCechSimplex_pair_of_witness haw hbw⟩

/-- Definitional unfolding of `Metric.mkIntrinsicCech1Simplex`. -/
theorem mkIntrinsicCech1Simplex_def {r : ℝ} {a b : X} (hab : a ≠ b)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    mkIntrinsicCech1Simplex hab hw =
      by classical exact ⟨{a, b}, Finset.card_pair hab,
        let ⟨w, haw, hbw⟩ := hw; isIntrinsicCechSimplex_pair_of_witness haw hbw⟩ := rfl

/-- The underlying finite vertex set of `Metric.mkIntrinsicCech1Simplex` is $\{a, b\}$. -/
@[simp, grind =] theorem coe_mkIntrinsicCech1Simplex [DecidableEq X] {r : ℝ} {a b : X} (hab : a ≠ b)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    (mkIntrinsicCech1Simplex hab hw).val = ({a, b} : Finset X) := by
  rw [mkIntrinsicCech1Simplex_def]; convert rfl

/-- Membership characterization for the vertex set of `Metric.mkIntrinsicCech1Simplex`. -/
@[simp, grind =] theorem mem_mkIntrinsicCech1Simplex {r : ℝ} {a b x : X} (hab : a ≠ b)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    x ∈ (mkIntrinsicCech1Simplex hab hw).val ↔ x = a ∨ x = b := by
  classical
  rw [coe_mkIntrinsicCech1Simplex, Finset.mem_insert, Finset.mem_singleton]

/-- Symmetry of `Metric.mkIntrinsicCech1Simplex` in its two vertices. -/
theorem mkIntrinsicCech1Simplex_comm {r : ℝ} {a b : X} (hab : a ≠ b)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    mkIntrinsicCech1Simplex hab hw =
      mkIntrinsicCech1Simplex hab.symm (let ⟨w, haw, hbw⟩ := hw; ⟨w, hbw, haw⟩) := by
  classical
  apply Subtype.ext; rw [coe_mkIntrinsicCech1Simplex, coe_mkIntrinsicCech1Simplex, Finset.pair_comm]

/-- Construct an intrinsic Čech $2$-simplex $\{a, b, c\}$ from pairwise distinct vertices
$a, b, c$ and a common $r$-ball witness. -/
noncomputable def mkIntrinsicCech2Simplex {r : ℝ} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r ∧ dist c w ≤ r) :
    IntrinsicCechSimplex X r 2 := by
  classical
  refine ⟨{a, b, c}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  · obtain ⟨w, haw, hbw, hcw⟩ := hw
    exact isIntrinsicCechSimplex_triple_of_witness haw hbw hcw

/-- Definitional unfolding of `Metric.mkIntrinsicCech2Simplex`. -/
theorem mkIntrinsicCech2Simplex_def {r : ℝ} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r ∧ dist c w ≤ r) :
    mkIntrinsicCech2Simplex hab hac hbc hw =
      by classical exact ⟨{a, b, c},
        by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc],
        let ⟨w, haw, hbw, hcw⟩ := hw
        isIntrinsicCechSimplex_triple_of_witness haw hbw hcw⟩ := rfl

/-- The underlying finite vertex set of `Metric.mkIntrinsicCech2Simplex` is $\{a, b, c\}$. -/
@[simp, grind =] theorem coe_mkIntrinsicCech2Simplex [DecidableEq X] {r : ℝ} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r ∧ dist c w ≤ r) :
    (mkIntrinsicCech2Simplex hab hac hbc hw).val = ({a, b, c} : Finset X) := by
  rw [mkIntrinsicCech2Simplex_def]; convert rfl

/-- Membership characterization for the vertex set of `Metric.mkIntrinsicCech2Simplex`. -/
@[simp, grind =] theorem mem_mkIntrinsicCech2Simplex {r : ℝ} {a b c x : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r ∧ dist c w ≤ r) :
    x ∈ (mkIntrinsicCech2Simplex hab hac hbc hw).val ↔ x = a ∨ x = b ∨ x = c := by
  classical
  rw [coe_mkIntrinsicCech2Simplex, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

/-- Erase a vertex $a \in \tau$ from an intrinsic Čech $2$-simplex $\tau$ to obtain the opposite
$1$-simplex face. -/
noncomputable def eraseIntrinsicCechFace2 {r : ℝ} (τ : IntrinsicCechSimplex X r 2)
    (a : {x : X // x ∈ τ.val}) : IntrinsicCechSimplex X r 1 := by
  classical
  have hcard : (τ.val.erase a.val).card = 2 := by
    rw [Finset.card_erase_of_mem a.property, τ.property.1]
  exact ⟨τ.val.erase a.val, hcard,
    τ.property.2.mono_subset (Finset.erase_subset a.val τ.val) (Finset.card_pos.mp (by omega))⟩

/-- Definitional unfolding of `Metric.eraseIntrinsicCechFace2`. -/
theorem eraseIntrinsicCechFace2_def {r : ℝ} (τ : IntrinsicCechSimplex X r 2)
    (a : {x : X // x ∈ τ.val}) :
    eraseIntrinsicCechFace2 τ a =
      by classical exact ⟨τ.val.erase a.val,
        by rw [Finset.card_erase_of_mem a.property, τ.property.1],
        τ.property.2.mono_subset (Finset.erase_subset a.val τ.val)
          (Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem a.property, τ.property.1]; omega))⟩ :=
  rfl

/-- The underlying finite vertex set of `Metric.eraseIntrinsicCechFace2 τ a` is
$\tau \setminus \{a\}$. -/
@[simp, grind =]
theorem coe_eraseIntrinsicCechFace2 [DecidableEq X] {r : ℝ} (τ : IntrinsicCechSimplex X r 2)
    (a : {x : X // x ∈ τ.val}) :
    (eraseIntrinsicCechFace2 τ a).val = τ.val.erase a.val := by
  rw [eraseIntrinsicCechFace2_def]; convert rfl

variable (X) in
/-- Degree-$1$ simplicial boundary operator $\partial_1 : C_1(\check{C}_r(X); \mathbb{F}_2)
\to_{\mathbb{F}_2} (X \to_0 \mathbb{F}_2)$ over `ZMod 2`, sending each $1$-simplex $\sigma$ to
$\sum_{x \in \sigma} e_x$. -/
noncomputable def intrinsicCechBoundary1 (r : ℝ) :
    (IntrinsicCechSimplex X r 1 →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun σ ↦
    σ.val.sum fun x ↦ Finsupp.single x (1 : ZMod 2)

variable (X) in
/-- Definitional unfolding of `Metric.intrinsicCechBoundary1`. -/
theorem intrinsicCechBoundary1_def (r : ℝ) :
    intrinsicCechBoundary1 X r =
      Finsupp.linearCombination (ZMod 2) fun σ : IntrinsicCechSimplex X r 1 ↦
        σ.val.sum fun x ↦ Finsupp.single x (1 : ZMod 2) := rfl

/-- Action of `Metric.intrinsicCechBoundary1` on a single $1$-simplex generator $c \cdot \sigma$. -/
@[simp, grind =]
theorem intrinsicCechBoundary1_single (r : ℝ) (σ : IntrinsicCechSimplex X r 1) (c : ZMod 2) :
    intrinsicCechBoundary1 X r (Finsupp.single σ c) =
      c • (σ.val.sum fun x ↦ Finsupp.single x (1 : ZMod 2)) :=
  Finsupp.linearCombination_single _ _ _

/-- Pointwise evaluation of `Metric.intrinsicCechBoundary1` on a basis $1$-simplex. -/
theorem intrinsicCechBoundary1_single_one_apply [DecidableEq X] (r : ℝ)
    (σ : IntrinsicCechSimplex X r 1) (x : X) :
    intrinsicCechBoundary1 X r (Finsupp.single σ 1) x = if x ∈ σ.val then 1 else 0 := by
  rw [intrinsicCechBoundary1_single, one_smul, sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq]

/-- Boundary $\partial_1(\{a, b\}) = e_a + e_b$ of `Metric.mkIntrinsicCech1Simplex`. -/
theorem intrinsicCechBoundary1_mkIntrinsicCech1Simplex {r : ℝ} {a b : X} (hab : a ≠ b)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    intrinsicCechBoundary1 X r (Finsupp.single (mkIntrinsicCech1Simplex hab hw) 1) =
      Finsupp.single a 1 + Finsupp.single b 1 := by
  classical
  rw [intrinsicCechBoundary1_single, one_smul, coe_mkIntrinsicCech1Simplex, Finset.sum_pair hab]

variable (X) in
/-- Degree-$2$ simplicial boundary operator $\partial_2 : C_2(\check{C}_r(X); \mathbb{F}_2)
\to_{\mathbb{F}_2} C_1(\check{C}_r(X); \mathbb{F}_2)$ over `ZMod 2`, sending each $2$-simplex
$\tau = \{a, b, c\}$ to the sum of its three $2$-element faces. -/
noncomputable def intrinsicCechBoundary2 (r : ℝ) :
    (IntrinsicCechSimplex X r 2 →₀ ZMod 2) →ₗ[ZMod 2]
      (IntrinsicCechSimplex X r 1 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun τ ↦
    τ.val.attach.sum fun a ↦ Finsupp.single (eraseIntrinsicCechFace2 τ a) 1

variable (X) in
/-- Definitional unfolding of `Metric.intrinsicCechBoundary2`. -/
theorem intrinsicCechBoundary2_def (r : ℝ) :
    intrinsicCechBoundary2 X r =
      Finsupp.linearCombination (ZMod 2) fun τ : IntrinsicCechSimplex X r 2 ↦
        τ.val.attach.sum fun a ↦ Finsupp.single (eraseIntrinsicCechFace2 τ a) 1 := rfl

/-- Action of `Metric.intrinsicCechBoundary2` on a single $2$-simplex generator $c \cdot \tau$. -/
@[simp, grind =]
theorem intrinsicCechBoundary2_single (r : ℝ) (τ : IntrinsicCechSimplex X r 2) (c : ZMod 2) :
    intrinsicCechBoundary2 X r (Finsupp.single τ c) =
      c • (τ.val.attach.sum fun a ↦ Finsupp.single (eraseIntrinsicCechFace2 τ a) 1) :=
  Finsupp.linearCombination_single _ _ _

private lemma eraseIntrinsicCechFace2_eq_mk {r : ℝ} (τ : IntrinsicCechSimplex X r 2)
    {u v y : X} (hu : u ∈ τ.val) (hvy : v ≠ y)
    (hvw : ∃ w : X, dist v w ≤ r ∧ dist y w ≤ r)
    (hmem : ∀ x : X, x ≠ u ∧ x ∈ τ.val ↔ x = v ∨ x = y) :
    eraseIntrinsicCechFace2 τ ⟨u, hu⟩ = mkIntrinsicCech1Simplex hvy hvw := by
  classical
  apply Subtype.ext; ext x
  rw [coe_eraseIntrinsicCechFace2, coe_mkIntrinsicCech1Simplex, Finset.mem_erase,
    Finset.mem_insert, Finset.mem_singleton]
  exact hmem x

/-- Explicit three-face expansion $\partial_2(\{a, b, c\}) = \{b, c\} + \{a, c\} + \{a, b\}$. -/
theorem intrinsicCechBoundary2_mkIntrinsicCech2Simplex {r : ℝ} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r ∧ dist c w ≤ r) :
    intrinsicCechBoundary2 X r (Finsupp.single (mkIntrinsicCech2Simplex hab hac hbc hw) 1) =
      Finsupp.single (mkIntrinsicCech1Simplex hbc (let ⟨w, _, hbw, hcw⟩ := hw; ⟨w, hbw, hcw⟩))
          (1 : ZMod 2) +
        Finsupp.single (mkIntrinsicCech1Simplex hac (let ⟨w, haw, _, hcw⟩ := hw; ⟨w, haw, hcw⟩))
          (1 : ZMod 2) +
        Finsupp.single (mkIntrinsicCech1Simplex hab
          (let ⟨w, haw, hbw, _⟩ := hw; ⟨w, haw, hbw⟩)) (1 : ZMod 2) := by
  classical
  set τ := mkIntrinsicCech2Simplex hab hac hbc hw
  have hτ_eq : τ.val = {a, b, c} := coe_mkIntrinsicCech2Simplex hab hac hbc hw
  rw [intrinsicCechBoundary2_single, one_smul]
  let f : X → (IntrinsicCechSimplex X r 1 →₀ ZMod 2) := fun u ↦
    if hu : u ∈ τ.val then Finsupp.single (eraseIntrinsicCechFace2 τ ⟨u, hu⟩) 1 else 0
  have hsum : (τ.val.attach.sum fun u ↦ Finsupp.single (eraseIntrinsicCechFace2 τ u) (1 : ZMod 2)) =
      τ.val.sum f := by
    rw [← Finset.sum_attach τ.val f]; exact Finset.sum_congr rfl fun u _ ↦ by simp [f, u.property]
  rw [hsum, hτ_eq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  have ha_mem : a ∈ τ.val := hτ_eq ▸ by simp
  have hb_mem : b ∈ τ.val := hτ_eq ▸ by simp
  have hc_mem : c ∈ τ.val := hτ_eq ▸ by simp
  have hmem_τ : ∀ x : X, x ∈ τ.val ↔ x = a ∨ x = b ∨ x = c := fun x ↦ by simp [hτ_eq]
  have hea := eraseIntrinsicCechFace2_eq_mk τ ha_mem hbc
    (let ⟨w, _, hbw, hcw⟩ := hw; ⟨w, hbw, hcw⟩) fun x ↦ by rw [hmem_τ x]; grind
  have heb := eraseIntrinsicCechFace2_eq_mk τ hb_mem hac
    (let ⟨w, haw, _, hcw⟩ := hw; ⟨w, haw, hcw⟩) fun x ↦ by rw [hmem_τ x]; grind
  have hec := eraseIntrinsicCechFace2_eq_mk τ hc_mem hab
    (let ⟨w, haw, hbw, _⟩ := hw; ⟨w, haw, hbw⟩) fun x ↦ by rw [hmem_τ x]; grind
  simp only [ha_mem, hb_mem, hc_mem, ↓reduceDIte, hea, heb, hec]; abel

variable (X) in
/-- Chain-complex nilpotency $\partial_1 \circ \partial_2 = 0$ on $\check{C}_r(X)$ over `ZMod 2`. -/
@[simp] theorem intrinsicCechBoundary1_comp_intrinsicCechBoundary2 (r : ℝ) :
    (intrinsicCechBoundary1 X r).comp (intrinsicCechBoundary2 X r) = 0 := by
  classical
  ext τ x
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, intrinsicCechBoundary2_single,
    one_smul, map_sum, sum_apply, LinearMap.zero_apply, zero_apply]
  have hterm : ∀ a : {u : X // u ∈ τ.val},
      intrinsicCechBoundary1 X r (Finsupp.single (eraseIntrinsicCechFace2 τ a) 1) x =
        if x ∈ τ.val.erase a.val then 1 else 0 := fun a ↦ by
    rw [intrinsicCechBoundary1_single_one_apply, coe_eraseIntrinsicCechFace2]
  simp_rw [hterm]
  rw [Finset.sum_attach τ.val (fun a ↦ if x ∈ τ.val.erase a then (1 : ZMod 2) else 0)]
  obtain ⟨a, b, c, hab, hac, hbc, hτ⟩ := Finset.card_eq_three.mp τ.property.1
  rw [hτ, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  by_cases hxa : x = a
  · subst hxa; simp [hab, hac, CharTwo.add_self_eq_zero]
  · by_cases hxb : x = b
    · subst hxb; simp [hbc, Ne.symm hab, CharTwo.add_self_eq_zero]
    · by_cases hxc : x = c
      · subst hxc; simp [Ne.symm hac, Ne.symm hbc, CharTwo.add_self_eq_zero]
      · simp [hxa, hxb, hxc]

/-- Pointwise nilpotency $\partial_1(\partial_2(d)) = 0$ for every $2$-chain $d$. -/
@[simp, grind =] theorem intrinsicCechBoundary1_intrinsicCechBoundary2_apply (r : ℝ)
    (d : IntrinsicCechSimplex X r 2 →₀ ZMod 2) :
    intrinsicCechBoundary1 X r (intrinsicCechBoundary2 X r d) = 0 :=
  LinearMap.congr_fun (intrinsicCechBoundary1_comp_intrinsicCechBoundary2 X r) d

end BoundaryOperators

/-! ### 2. First Intrinsic Čech Homology and Functoriality -/

/-- Submodule $Z_1(\check{C}_r(X); \mathbb{F}_2) = \ker(\partial_1)$ of simplicial $1$-cycles of
the intrinsic Čech nerve $\check{C}_r(X)$. -/
noncomputable def intrinsicCechCycles1 (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    Submodule (ZMod 2) (IntrinsicCechSimplex X r 1 →₀ ZMod 2) :=
  LinearMap.ker (intrinsicCechBoundary1 X r)

/-- Definitional unfolding of `Metric.intrinsicCechCycles1` as $\ker(\partial_1)$. -/
theorem intrinsicCechCycles1_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    intrinsicCechCycles1 X r = LinearMap.ker (intrinsicCechBoundary1 X r) := rfl

/-- A $1$-chain belongs to `Metric.intrinsicCechCycles1 X r` iff its $\partial_1$-boundary
vanishes. -/
@[simp, grind =] theorem mem_intrinsicCechCycles1_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {c : IntrinsicCechSimplex X r 1 →₀ ZMod 2} :
    c ∈ intrinsicCechCycles1 X r ↔ intrinsicCechBoundary1 X r c = 0 := Iff.rfl

/-- Direct `AddCommGroup` instance on `↥(intrinsicCechCycles1 X r)` aligning `Finsupp` additive
structures for submodule quotients. -/
noncomputable scoped instance instAddCommGroupIntrinsicCechCycles1 (X : Type*)
    [PseudoMetricSpace X] (r : ℝ) : AddCommGroup ↥(intrinsicCechCycles1 X r) :=
  Submodule.addCommGroup (intrinsicCechCycles1 X r)

/-- Direct `Module (ZMod 2)` instance on `↥(intrinsicCechCycles1 X r)`. -/
noncomputable scoped instance instModuleIntrinsicCechCycles1 (X : Type*) [PseudoMetricSpace X]
    (r : ℝ) : Module (ZMod 2) ↥(intrinsicCechCycles1 X r) :=
  Submodule.module (intrinsicCechCycles1 X r)

/-- Submodule $B_1(\check{C}_r(X); \mathbb{F}_2) = \mathrm{im}(\partial_2)$ of simplicial
$1$-boundaries of the intrinsic Čech nerve $\check{C}_r(X)$. -/
noncomputable def intrinsicCechBoundaries1 (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    Submodule (ZMod 2) (IntrinsicCechSimplex X r 1 →₀ ZMod 2) :=
  LinearMap.range (intrinsicCechBoundary2 X r)

/-- Definitional unfolding of `Metric.intrinsicCechBoundaries1` as $\mathrm{im}(\partial_2)$. -/
theorem intrinsicCechBoundaries1_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    intrinsicCechBoundaries1 X r = LinearMap.range (intrinsicCechBoundary2 X r) := rfl

/-- A $1$-chain belongs to `Metric.intrinsicCechBoundaries1 X r` iff it is $\partial_2(d)$ for some
$2$-chain $d$. -/
@[grind =] theorem mem_intrinsicCechBoundaries1_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {c : IntrinsicCechSimplex X r 1 →₀ ZMod 2} :
    c ∈ intrinsicCechBoundaries1 X r ↔
      ∃ d : IntrinsicCechSimplex X r 2 →₀ ZMod 2, intrinsicCechBoundary2 X r d = c := Iff.rfl

/-- Every simplicial $1$-boundary in $\check{C}_r(X)$ is a $1$-cycle
($B_1(\check{C}_r(X); \mathbb{F}_2) \le Z_1(\check{C}_r(X); \mathbb{F}_2)$). -/
theorem intrinsicCechBoundaries1_le_intrinsicCechCycles1 (X : Type*) [PseudoMetricSpace X]
    (r : ℝ) : intrinsicCechBoundaries1 X r ≤ intrinsicCechCycles1 X r :=
  fun _ ⟨d, h⟩ ↦ h ▸ intrinsicCechBoundary1_intrinsicCechBoundary2_apply r d

/-- First intrinsic Čech homology module $H_1(\check{C}_r(X); \mathbb{F}_2) =
Z_1(\check{C}_r(X); \mathbb{F}_2) / B_1(\check{C}_r(X); \mathbb{F}_2)$ over `ZMod 2`. -/
noncomputable def IntrinsicCechH1 (X : Type*) [PseudoMetricSpace X] (r : ℝ) : Type _ :=
  ↥(intrinsicCechCycles1 X r) ⧸
    (intrinsicCechBoundaries1 X r).comap (intrinsicCechCycles1 X r).subtype

/-- Definitional unfolding of `Metric.IntrinsicCechH1 X r` as the quotient of $1$-cycles by
$1$-boundaries. -/
theorem intrinsicCechH1_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    IntrinsicCechH1 X r =
      (↥(intrinsicCechCycles1 X r) ⧸
        (intrinsicCechBoundaries1 X r).comap (intrinsicCechCycles1 X r).subtype) := rfl

/-- Abelian group structure on `Metric.IntrinsicCechH1 X r`. -/
noncomputable instance instAddCommGroupIntrinsicCechH1 (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    AddCommGroup (IntrinsicCechH1 X r) :=
  inferInstanceAs (AddCommGroup (↥(intrinsicCechCycles1 X r) ⧸
    (intrinsicCechBoundaries1 X r).comap (intrinsicCechCycles1 X r).subtype))

/-- $\mathbb{F}_2$-module (`Module (ZMod 2)`) structure on `Metric.IntrinsicCechH1 X r`. -/
noncomputable instance instModuleIntrinsicCechH1 (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    Module (ZMod 2) (IntrinsicCechH1 X r) :=
  inferInstanceAs (Module (ZMod 2) (↥(intrinsicCechCycles1 X r) ⧸
    (intrinsicCechBoundaries1 X r).comap (intrinsicCechCycles1 X r).subtype))

/-- Quotient projection $Z_1(\check{C}_r(X); \mathbb{F}_2) \to_{\mathbb{F}_2}
H_1(\check{C}_r(X); \mathbb{F}_2)$ sending a $1$-cycle to its homology class. -/
noncomputable def intrinsicCechH1Mk (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    intrinsicCechCycles1 X r →ₗ[ZMod 2] IntrinsicCechH1 X r :=
  ((intrinsicCechBoundaries1 X r).comap (intrinsicCechCycles1 X r).subtype).mkQ

/-- Definitional unfolding of `Metric.intrinsicCechH1Mk X r` as the submodule quotient map. -/
theorem intrinsicCechH1Mk_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    intrinsicCechH1Mk X r =
      ((intrinsicCechBoundaries1 X r).comap (intrinsicCechCycles1 X r).subtype).mkQ := rfl

/-- Every class in `Metric.IntrinsicCechH1 X r` is represented by a $1$-cycle. -/
theorem intrinsicCechH1Mk_surjective (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    Function.Surjective (intrinsicCechH1Mk X r) :=
  Submodule.mkQ_surjective _

/-- A $1$-cycle represents zero in `Metric.IntrinsicCechH1 X r` iff it lies in the image of
$\partial_2$. -/
@[grind =] theorem intrinsicCechH1Mk_eq_zero_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    (z : intrinsicCechCycles1 X r) :
    intrinsicCechH1Mk X r z = 0 ↔
      ∃ d : IntrinsicCechSimplex X r 2 →₀ ZMod 2, intrinsicCechBoundary2 X r d = z.val :=
  Submodule.Quotient.mk_eq_zero _

section Functoriality

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

variable (X) in
/-- Inclusion of $k$-simplices of $\check{C}_{r_1}(X)$ into $\check{C}_{r_2}(X)$ when
$r_1 \le r_2$. -/
def intrinsicCechSimplexInclusion {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {k : ℕ} (σ : IntrinsicCechSimplex X r₁ k) : IntrinsicCechSimplex X r₂ k :=
  ⟨σ.val, σ.property.1, σ.property.2.mono_radius hr⟩

variable (X) in
/-- Definitional unfolding of `Metric.intrinsicCechSimplexInclusion`. -/
theorem intrinsicCechSimplexInclusion_def {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) {k : ℕ} (σ : IntrinsicCechSimplex X r₁ k) :
    intrinsicCechSimplexInclusion X hr σ = ⟨σ.val, σ.property.1, σ.property.2.mono_radius hr⟩ := rfl

/-- Simplex scale inclusion `Metric.intrinsicCechSimplexInclusion` preserves the underlying vertex
set. -/
@[simp, grind =] theorem coe_intrinsicCechSimplexInclusion {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {k : ℕ}
    (σ : IntrinsicCechSimplex X r₁ k) :
    (intrinsicCechSimplexInclusion X hr σ).val = σ.val := rfl

variable (X) in
/-- Pushforward of simplicial $1$-chains along a scale inclusion $r_1 \le r_2$. -/
noncomputable def intrinsicCechChain1Map {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) :
    (IntrinsicCechSimplex X r₁ 1 →₀ ZMod 2) →ₗ[ZMod 2]
      (IntrinsicCechSimplex X r₂ 1 →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (intrinsicCechSimplexInclusion X hr)

variable (X) in
/-- Definitional unfolding of `Metric.intrinsicCechChain1Map`. -/
theorem intrinsicCechChain1Map_def {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    intrinsicCechChain1Map X hr =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (intrinsicCechSimplexInclusion X hr) := rfl

/-- Action of `Metric.intrinsicCechChain1Map` on a single $1$-simplex generator. -/
@[simp, grind =] theorem intrinsicCechChain1Map_single {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (σ : IntrinsicCechSimplex X r₁ 1) (c : ZMod 2) :
    intrinsicCechChain1Map X hr (Finsupp.single σ c) =
      Finsupp.single (intrinsicCechSimplexInclusion X hr σ) c :=
  Finsupp.mapDomain_single

variable (X) in
/-- Pushforward of simplicial $2$-chains along a scale inclusion $r_1 \le r_2$. -/
noncomputable def intrinsicCechChain2Map {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) :
    (IntrinsicCechSimplex X r₁ 2 →₀ ZMod 2) →ₗ[ZMod 2]
      (IntrinsicCechSimplex X r₂ 2 →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (intrinsicCechSimplexInclusion X hr)

variable (X) in
/-- Definitional unfolding of `Metric.intrinsicCechChain2Map`. -/
theorem intrinsicCechChain2Map_def {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    intrinsicCechChain2Map X hr =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (intrinsicCechSimplexInclusion X hr) := rfl

/-- Action of `Metric.intrinsicCechChain2Map` on a single $2$-simplex generator. -/
@[simp, grind =] theorem intrinsicCechChain2Map_single {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (τ : IntrinsicCechSimplex X r₁ 2) (c : ZMod 2) :
    intrinsicCechChain2Map X hr (Finsupp.single τ c) =
      Finsupp.single (intrinsicCechSimplexInclusion X hr τ) c :=
  Finsupp.mapDomain_single

/-- Compatibility of $\partial_1$ with scale-inclusion $1$-chain pushforward. -/
@[simp] theorem intrinsicCechBoundary1_comp_intrinsicCechChain1Map {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (intrinsicCechBoundary1 X r₂).comp (intrinsicCechChain1Map X hr) =
      intrinsicCechBoundary1 X r₁ := by
  ext σ x; simp [intrinsicCechChain1Map_single]

/-- Pointwise compatibility of $\partial_2$ with scale-inclusion $2$-chain pushforward. -/
@[simp, grind =]
theorem intrinsicCechBoundary2_intrinsicCechChain2Map_apply {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (d : IntrinsicCechSimplex X r₁ 2 →₀ ZMod 2) :
    intrinsicCechBoundary2 X r₂ (intrinsicCechChain2Map X hr d) =
      intrinsicCechChain1Map X hr (intrinsicCechBoundary2 X r₁ d) := by
  classical
  refine Finsupp.induction_linear d (by simp)
    (fun x₁ x₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) fun τ c ↦ ?_
  simp only [intrinsicCechChain2Map_single, intrinsicCechBoundary2_single, map_smul, map_sum,
    intrinsicCechChain1Map_single]
  rfl

/-- Linear-map compatibility of $\partial_2$ with scale-inclusion chain pushforwards. -/
@[simp] theorem intrinsicCechBoundary2_comp_intrinsicCechChain2Map {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (intrinsicCechBoundary2 X r₂).comp (intrinsicCechChain2Map X hr) =
      (intrinsicCechChain1Map X hr).comp (intrinsicCechBoundary2 X r₁) :=
  LinearMap.ext (intrinsicCechBoundary2_intrinsicCechChain2Map_apply hr)

variable (X) in
/-- Induced $\mathbb{F}_2$-linear transition map on $1$-cycles for $r_1 \le r_2$. -/
noncomputable def intrinsicCechCycles1Map {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : intrinsicCechCycles1 X r₁ →ₗ[ZMod 2] intrinsicCechCycles1 X r₂ :=
  (intrinsicCechChain1Map X hr).restrict (q := intrinsicCechCycles1 X r₂) fun z hz ↦ by
    rw [mem_intrinsicCechCycles1_iff] at hz ⊢
    rw [← LinearMap.comp_apply, intrinsicCechBoundary1_comp_intrinsicCechChain1Map, hz]

/-- The underlying $1$-chain of `Metric.intrinsicCechCycles1Map` is given by
`Metric.intrinsicCechChain1Map`. -/
@[simp, grind =] theorem coe_intrinsicCechCycles1Map {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (z : intrinsicCechCycles1 X r₁) :
    (intrinsicCechCycles1Map X hr z).val = intrinsicCechChain1Map X hr z.val := rfl

variable (X) in
/-- Induced functorial $\mathbb{F}_2$-linear transition map
$i_*^{r_1, r_2} : H_1(\check{C}_{r_1}(X); \mathbb{F}_2) \to_{\mathbb{F}_2}
H_1(\check{C}_{r_2}(X); \mathbb{F}_2)$ for $r_1 \le r_2$. -/
noncomputable def intrinsicCechH1Map {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : IntrinsicCechH1 X r₁ →ₗ[ZMod 2] IntrinsicCechH1 X r₂ :=
  Submodule.mapQ ((intrinsicCechBoundaries1 X r₁).comap (intrinsicCechCycles1 X r₁).subtype)
    ((intrinsicCechBoundaries1 X r₂).comap (intrinsicCechCycles1 X r₂).subtype)
    (intrinsicCechCycles1Map X hr) fun _ ⟨d, hd⟩ ↦
      ⟨intrinsicCechChain2Map X hr d,
        (intrinsicCechBoundary2_intrinsicCechChain2Map_apply hr d).trans
          (congrArg (intrinsicCechChain1Map X hr) hd)⟩

/-- Action of `Metric.intrinsicCechH1Map` on the homology class of a $1$-cycle. -/
@[simp, grind =]
theorem intrinsicCechH1Map_mk {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (z : intrinsicCechCycles1 X r₁) :
    intrinsicCechH1Map X hr (intrinsicCechH1Mk X r₁ z) =
      intrinsicCechH1Mk X r₂ (intrinsicCechCycles1Map X hr z) := rfl

variable (X) in
/-- Reflexive scale functoriality $i_*^{r, r} = \mathrm{id}$. -/
@[simp, grind =] theorem intrinsicCechH1Map_refl (r : ℝ) :
    intrinsicCechH1Map X (le_refl r) = LinearMap.id := by
  ext u; obtain ⟨z, rfl⟩ := intrinsicCechH1Mk_surjective X r u
  rw [intrinsicCechH1Map_mk, LinearMap.id_apply]; congr 1; apply Subtype.ext
  rw [coe_intrinsicCechCycles1Map, intrinsicCechChain1Map_def]
  have hid : intrinsicCechSimplexInclusion X (le_refl r) (k := 1) = id := by ext; rfl
  simp [hid]

variable (X) in
/-- Transitive scale functoriality $i_*^{r_2, r_3} \circ i_*^{r_1, r_2} = i_*^{r_1, r_3}$ for
$r_1 \le r_2 \le r_3$. -/
@[simp, grind =] theorem intrinsicCechH1Map_comp {r₁ r₂ r₃ : ℝ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) :
    (intrinsicCechH1Map X hr₂₃).comp (intrinsicCechH1Map X hr₁₂) =
      intrinsicCechH1Map X (hr₁₂.trans hr₂₃) := by
  ext u; obtain ⟨z, rfl⟩ := intrinsicCechH1Mk_surjective X r₁ u
  simp only [LinearMap.comp_apply, intrinsicCechH1Map_mk]; congr 1; apply Subtype.ext
  simp only [coe_intrinsicCechCycles1Map]
  refine Finsupp.induction_linear z.val (by simp)
    (fun c₁ c₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) fun σ a ↦ ?_
  simp only [intrinsicCechChain1Map_single]; rfl

/-- Pointwise transitive scale functoriality
$i_*^{r_2, r_3}(i_*^{r_1, r_2}(u)) = i_*^{r_1, r_3}(u)$ for $r_1 \le r_2 \le r_3$. -/
@[simp, grind =]
theorem intrinsicCechH1Map_comp_apply {r₁ r₂ r₃ : ℝ} (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (u : IntrinsicCechH1 X r₁) :
    intrinsicCechH1Map X hr₂₃ (intrinsicCechH1Map X hr₁₂ u) =
      intrinsicCechH1Map X (hr₁₂.trans hr₂₃) u :=
  LinearMap.congr_fun (intrinsicCechH1Map_comp X hr₁₂ hr₂₃) u

/-- Bijection of intrinsic Čech $k$-simplices induced by an isometric equivalence $e : X \simeq_i
Y$. -/
noncomputable def intrinsicCechSimplexEquivOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ) (k : ℕ) :
    IntrinsicCechSimplex X r k ≃ IntrinsicCechSimplex Y r k where
  toFun σ := by
    classical
    exact ⟨σ.val.image e, by rw [Finset.card_image_of_injective _ e.injective, σ.property.1],
      σ.property.2.image_of_dist_le fun x y ↦ (e.dist_eq x y).le⟩
  invFun τ := by
    classical
    exact ⟨τ.val.image e.symm, by rw [Finset.card_image_of_injective _ e.symm.injective,
      τ.property.1],
      τ.property.2.image_of_dist_le fun x y ↦ (e.symm.dist_eq x y).le⟩
  left_inv σ := by classical apply Subtype.ext; ext x; simp [e.symm_apply_apply]
  right_inv τ := by classical apply Subtype.ext; ext y; simp [e.apply_symm_apply]

/-- Definitional unfolding of `Metric.intrinsicCechSimplexEquivOfIsometryEquiv`. -/
theorem intrinsicCechSimplexEquivOfIsometryEquiv_def (e : X ≃ᵢ Y) (r : ℝ) (k : ℕ)
    (σ : IntrinsicCechSimplex X r k) :
    intrinsicCechSimplexEquivOfIsometryEquiv e r k σ =
      by classical exact ⟨σ.val.image e,
        by rw [Finset.card_image_of_injective _ e.injective, σ.property.1],
        σ.property.2.image_of_dist_le fun x y ↦ (e.dist_eq x y).le⟩ := rfl

/-- The inverse of `Metric.intrinsicCechSimplexEquivOfIsometryEquiv e r k` is induced by
`e.symm`. -/
@[simp, grind =]
theorem intrinsicCechSimplexEquivOfIsometryEquiv_symm (e : X ≃ᵢ Y) (r : ℝ) (k : ℕ) :
    (intrinsicCechSimplexEquivOfIsometryEquiv e r k).symm =
      intrinsicCechSimplexEquivOfIsometryEquiv e.symm r k := rfl

/-- Membership characterization for the image simplex under
`Metric.intrinsicCechSimplexEquivOfIsometryEquiv`. -/
@[grind =] theorem mem_intrinsicCechSimplexEquivOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ) (k : ℕ)
    (σ : IntrinsicCechSimplex X r k) (y : Y) :
    y ∈ (intrinsicCechSimplexEquivOfIsometryEquiv e r k σ).val ↔ ∃ x ∈ σ.val, e x = y :=
  @Finset.mem_image X Y (Classical.decEq Y) e σ.val y

/-- The underlying vertex set of `Metric.intrinsicCechSimplexEquivOfIsometryEquiv e r k σ` is
`σ.1.image e`. -/
@[simp, grind =]
theorem coe_intrinsicCechSimplexEquivOfIsometryEquiv [DecidableEq Y] (e : X ≃ᵢ Y) (r : ℝ) (k : ℕ)
    (σ : IntrinsicCechSimplex X r k) :
    (intrinsicCechSimplexEquivOfIsometryEquiv e r k σ).val = σ.val.image e := by
  ext y; rw [mem_intrinsicCechSimplexEquivOfIsometryEquiv, Finset.mem_image]

variable (X) in
/-- The identity isometry induces the identity bijection on intrinsic Čech $k$-simplices. -/
@[simp, grind =] theorem intrinsicCechSimplexEquivOfIsometryEquiv_refl (r : ℝ)
    (k : ℕ) :
    intrinsicCechSimplexEquivOfIsometryEquiv (IsometryEquiv.refl X) r k =
      Equiv.refl (IntrinsicCechSimplex X r k) := by
  ext σ x
  simp only [mem_intrinsicCechSimplexEquivOfIsometryEquiv, Equiv.refl_apply]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Composition of isometric equivalences induces composition of simplex bijections. -/
@[simp, grind =]
theorem intrinsicCechSimplexEquivOfIsometryEquiv_trans (e₁ : X ≃ᵢ Y) (e₂ : Y ≃ᵢ Z) (r : ℝ)
    (k : ℕ) :
    intrinsicCechSimplexEquivOfIsometryEquiv (e₁.trans e₂) r k =
      (intrinsicCechSimplexEquivOfIsometryEquiv e₁ r k).trans
        (intrinsicCechSimplexEquivOfIsometryEquiv e₂ r k) := by
  ext σ z
  simp [mem_intrinsicCechSimplexEquivOfIsometryEquiv]

/-- Linear isomorphism of simplicial $1$-chain spaces induced by an isometric equivalence
$e : X \simeq_i Y$. -/
noncomputable def intrinsicCechChain1IsoOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ) :
    (IntrinsicCechSimplex X r 1 →₀ ZMod 2) ≃ₗ[ZMod 2]
      (IntrinsicCechSimplex Y r 1 →₀ ZMod 2) :=
  Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) (intrinsicCechSimplexEquivOfIsometryEquiv e r 1)

/-- Definitional unfolding of `Metric.intrinsicCechChain1IsoOfIsometryEquiv`. -/
theorem intrinsicCechChain1IsoOfIsometryEquiv_def (e : X ≃ᵢ Y) (r : ℝ) :
    intrinsicCechChain1IsoOfIsometryEquiv e r =
      Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
        (intrinsicCechSimplexEquivOfIsometryEquiv e r 1) := rfl

/-- Action of `Metric.intrinsicCechChain1IsoOfIsometryEquiv` on a single $1$-simplex generator. -/
@[simp, grind =] theorem intrinsicCechChain1IsoOfIsometryEquiv_single (e : X ≃ᵢ Y) (r : ℝ)
    (σ : IntrinsicCechSimplex X r 1) (a : ZMod 2) :
    intrinsicCechChain1IsoOfIsometryEquiv e r (Finsupp.single σ a) =
      Finsupp.single (intrinsicCechSimplexEquivOfIsometryEquiv e r 1 σ) a :=
  Finsupp.domLCongr_single _ σ a

/-- The inverse of `Metric.intrinsicCechChain1IsoOfIsometryEquiv e r` is induced by `e.symm`. -/
@[simp, grind =] theorem intrinsicCechChain1IsoOfIsometryEquiv_symm (e : X ≃ᵢ Y) (r : ℝ) :
    (intrinsicCechChain1IsoOfIsometryEquiv e r).symm =
      intrinsicCechChain1IsoOfIsometryEquiv e.symm r :=
  Finsupp.domLCongr_symm _

variable (X) in
/-- The identity isometry induces the identity linear equivalence on $1$-chains. -/
@[simp, grind =] theorem intrinsicCechChain1IsoOfIsometryEquiv_refl (r : ℝ) :
    intrinsicCechChain1IsoOfIsometryEquiv (IsometryEquiv.refl X) r =
      LinearEquiv.refl (ZMod 2) _ := by
  rw [intrinsicCechChain1IsoOfIsometryEquiv_def, intrinsicCechSimplexEquivOfIsometryEquiv_refl]
  exact Finsupp.domLCongr_refl

/-- Composition of isometric equivalences induces composition of $1$-chain linear isomorphisms. -/
@[simp, grind =]
theorem intrinsicCechChain1IsoOfIsometryEquiv_trans (e₁ : X ≃ᵢ Y) (e₂ : Y ≃ᵢ Z) (r : ℝ) :
    intrinsicCechChain1IsoOfIsometryEquiv (e₁.trans e₂) r =
      (intrinsicCechChain1IsoOfIsometryEquiv e₁ r).trans
        (intrinsicCechChain1IsoOfIsometryEquiv e₂ r) := by
  rw [intrinsicCechChain1IsoOfIsometryEquiv_def, intrinsicCechChain1IsoOfIsometryEquiv_def,
    intrinsicCechChain1IsoOfIsometryEquiv_def, intrinsicCechSimplexEquivOfIsometryEquiv_trans]
  exact (Finsupp.domLCongr_trans (R := ZMod 2) (M := ZMod 2) _ _).symm

/-- Linear isomorphism of simplicial $2$-chain spaces induced by an isometric equivalence
$e : X \simeq_i Y$. -/
noncomputable def intrinsicCechChain2IsoOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ) :
    (IntrinsicCechSimplex X r 2 →₀ ZMod 2) ≃ₗ[ZMod 2]
      (IntrinsicCechSimplex Y r 2 →₀ ZMod 2) :=
  Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) (intrinsicCechSimplexEquivOfIsometryEquiv e r 2)

/-- Definitional unfolding of `Metric.intrinsicCechChain2IsoOfIsometryEquiv`. -/
theorem intrinsicCechChain2IsoOfIsometryEquiv_def (e : X ≃ᵢ Y) (r : ℝ) :
    intrinsicCechChain2IsoOfIsometryEquiv e r =
      Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
        (intrinsicCechSimplexEquivOfIsometryEquiv e r 2) := rfl

/-- Action of `Metric.intrinsicCechChain2IsoOfIsometryEquiv` on a single $2$-simplex generator. -/
@[simp, grind =] theorem intrinsicCechChain2IsoOfIsometryEquiv_single (e : X ≃ᵢ Y) (r : ℝ)
    (τ : IntrinsicCechSimplex X r 2) (a : ZMod 2) :
    intrinsicCechChain2IsoOfIsometryEquiv e r (Finsupp.single τ a) =
      Finsupp.single (intrinsicCechSimplexEquivOfIsometryEquiv e r 2 τ) a :=
  Finsupp.domLCongr_single _ τ a

/-- Intertwining of `Metric.intrinsicCechBoundary1` with $1$-chain isometric pushforward. -/
theorem intrinsicCechBoundary1_intrinsicCechChain1IsoOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ)
    (c : IntrinsicCechSimplex X r 1 →₀ ZMod 2) :
    intrinsicCechBoundary1 Y r (intrinsicCechChain1IsoOfIsometryEquiv e r c) =
      Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) e.toEquiv (intrinsicCechBoundary1 X r c) := by
  classical
  refine Finsupp.induction_linear c (by simp)
    (fun x₁ x₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) fun σ a ↦ ?_
  simp only [intrinsicCechChain1IsoOfIsometryEquiv_single, intrinsicCechBoundary1_single,
    coe_intrinsicCechSimplexEquivOfIsometryEquiv, map_smul, map_sum]
  rw [Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
  simp only [Finsupp.domLCongr_single]; rfl

/-- Intertwining of `Metric.intrinsicCechBoundary2` with $2$-chain and $1$-chain isometric
pushforwards. -/
@[simp, grind =]
theorem intrinsicCechBoundary2_intrinsicCechChain2IsoOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ)
    (d : IntrinsicCechSimplex X r 2 →₀ ZMod 2) :
    intrinsicCechBoundary2 Y r (intrinsicCechChain2IsoOfIsometryEquiv e r d) =
      intrinsicCechChain1IsoOfIsometryEquiv e r (intrinsicCechBoundary2 X r d) := by
  classical
  refine Finsupp.induction_linear d (by simp)
    (fun x₁ x₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) fun τ c ↦ ?_
  simp only [intrinsicCechChain2IsoOfIsometryEquiv_single, intrinsicCechBoundary2_single,
    map_smul, map_sum, intrinsicCechChain1IsoOfIsometryEquiv_single]
  congr 1
  let τY := intrinsicCechSimplexEquivOfIsometryEquiv e r 2 τ
  refine Finset.sum_bij
    (fun (b : {y : Y // y ∈ τY.val}) _ ↦
      (⟨e.symm b.val, by
        obtain ⟨x, hx, hex⟩ :=
          (mem_intrinsicCechSimplexEquivOfIsometryEquiv e r 2 τ b.val).mp b.property
        rwa [← hex, e.symm_apply_apply]⟩ : {x : X // x ∈ τ.val}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun b₁ _ b₂ _ h ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val h)))
    (fun a _ ↦ ⟨⟨e a.val,
        (mem_intrinsicCechSimplexEquivOfIsometryEquiv e r 2 τ (e a.val)).mpr ⟨a.val, a.property,
          rfl⟩⟩,
      Finset.mem_univ _, Subtype.ext (e.symm_apply_apply a.val)⟩)
    fun b _ ↦ ?_
  congr 1; apply Subtype.ext; ext y
  rw [coe_eraseIntrinsicCechFace2, Finset.mem_erase,
    mem_intrinsicCechSimplexEquivOfIsometryEquiv, mem_intrinsicCechSimplexEquivOfIsometryEquiv]
  simp only [coe_eraseIntrinsicCechFace2, Finset.mem_erase]
  exact ⟨fun ⟨hyb, x, hx, hy⟩ ↦
      ⟨x, ⟨fun hxe ↦ hyb (by rw [← hy, hxe, e.apply_symm_apply]), hx⟩, hy⟩,
    fun ⟨x, ⟨hxe, hx⟩, hy⟩ ↦
      ⟨fun hyb ↦ hxe (by rw [← hyb, ← hy, e.symm_apply_apply]), x, hx, hy⟩⟩

/-- Linear isomorphism of simplicial $1$-cycle submodules induced by an isometric equivalence
$e : X \simeq_i Y$. -/
noncomputable def intrinsicCechCycles1IsoOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ) :
    intrinsicCechCycles1 X r ≃ₗ[ZMod 2] intrinsicCechCycles1 Y r :=
  LinearEquiv.ofLinearMap
    ((intrinsicCechChain1IsoOfIsometryEquiv e r).toLinearMap.restrict
      (q := intrinsicCechCycles1 Y r) fun z hz ↦ by
        rw [mem_intrinsicCechCycles1_iff] at hz ⊢
        rw [LinearEquiv.coe_toLinearMap,
          intrinsicCechBoundary1_intrinsicCechChain1IsoOfIsometryEquiv,
          hz, map_zero])
    ((intrinsicCechChain1IsoOfIsometryEquiv e.symm r).toLinearMap.restrict
      (q := intrinsicCechCycles1 X r) fun w hw ↦ by
        rw [mem_intrinsicCechCycles1_iff] at hw ⊢
        rw [LinearEquiv.coe_toLinearMap,
          intrinsicCechBoundary1_intrinsicCechChain1IsoOfIsometryEquiv,
          hw, map_zero])
    (LinearMap.ext fun w ↦ Subtype.ext (by
      simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.id_apply]
      rw [← intrinsicCechChain1IsoOfIsometryEquiv_symm e r, LinearEquiv.apply_symm_apply]))
    (LinearMap.ext fun z ↦ Subtype.ext (by
      simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.id_apply]
      rw [← intrinsicCechChain1IsoOfIsometryEquiv_symm e r, LinearEquiv.symm_apply_apply]))

/-- The underlying $1$-chain of `Metric.intrinsicCechCycles1IsoOfIsometryEquiv` is given by
`Metric.intrinsicCechChain1IsoOfIsometryEquiv`. -/
@[simp, grind =] theorem coe_intrinsicCechCycles1IsoOfIsometryEquiv_apply (e : X ≃ᵢ Y) (r : ℝ)
    (z : intrinsicCechCycles1 X r) :
    (intrinsicCechCycles1IsoOfIsometryEquiv e r z).val =
      intrinsicCechChain1IsoOfIsometryEquiv e r z.val := rfl

/-- The inverse of `Metric.intrinsicCechCycles1IsoOfIsometryEquiv e r` is induced by `e.symm`. -/
@[simp, grind =] theorem intrinsicCechCycles1IsoOfIsometryEquiv_symm (e : X ≃ᵢ Y) (r : ℝ) :
    (intrinsicCechCycles1IsoOfIsometryEquiv e r).symm =
      intrinsicCechCycles1IsoOfIsometryEquiv e.symm r :=
  LinearEquiv.ext fun _ ↦ rfl

variable (X) in
/-- The identity isometry induces the identity linear equivalence on $1$-cycles. -/
@[simp, grind =] theorem intrinsicCechCycles1IsoOfIsometryEquiv_refl (r : ℝ) :
    intrinsicCechCycles1IsoOfIsometryEquiv (IsometryEquiv.refl X) r =
      LinearEquiv.refl (ZMod 2) _ := by
  apply LinearEquiv.ext; intro z; apply Subtype.ext; simp

/-- Composition of isometric equivalences induces composition of $1$-cycle linear isomorphisms. -/
@[simp, grind =]
theorem intrinsicCechCycles1IsoOfIsometryEquiv_trans (e₁ : X ≃ᵢ Y) (e₂ : Y ≃ᵢ Z) (r : ℝ) :
    intrinsicCechCycles1IsoOfIsometryEquiv (e₁.trans e₂) r =
      (intrinsicCechCycles1IsoOfIsometryEquiv e₁ r).trans
        (intrinsicCechCycles1IsoOfIsometryEquiv e₂ r) := by
  apply LinearEquiv.ext; intro z; apply Subtype.ext; simp

/-- $\mathbb{F}_2$-linear homomorphism on `Metric.IntrinsicCechH1` induced by an isometric
equivalence $e : X \simeq_i Y$. -/
noncomputable def intrinsicCechH1MapOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ) :
    IntrinsicCechH1 X r →ₗ[ZMod 2] IntrinsicCechH1 Y r :=
  Submodule.mapQ ((intrinsicCechBoundaries1 X r).comap (intrinsicCechCycles1 X r).subtype)
    ((intrinsicCechBoundaries1 Y r).comap (intrinsicCechCycles1 Y r).subtype)
    (intrinsicCechCycles1IsoOfIsometryEquiv e r).toLinearMap fun _ ⟨d, hd⟩ ↦
      ⟨intrinsicCechChain2IsoOfIsometryEquiv e r d,
        (intrinsicCechBoundary2_intrinsicCechChain2IsoOfIsometryEquiv e r d).trans
          (congrArg (intrinsicCechChain1IsoOfIsometryEquiv e r) hd)⟩

/-- Action of `Metric.intrinsicCechH1MapOfIsometryEquiv` on the homology class of a $1$-cycle. -/
@[simp, grind =] theorem intrinsicCechH1MapOfIsometryEquiv_mk (e : X ≃ᵢ Y) (r : ℝ)
    (z : intrinsicCechCycles1 X r) :
    intrinsicCechH1MapOfIsometryEquiv e r (intrinsicCechH1Mk X r z) =
      intrinsicCechH1Mk Y r (intrinsicCechCycles1IsoOfIsometryEquiv e r z) := rfl

/-- Canonical $\mathbb{F}_2$-linear isomorphism
$H_1(\check{C}_r(X); \mathbb{F}_2) \simeq_{\mathbb{F}_2} H_1(\check{C}_r(Y); \mathbb{F}_2)$
induced by an isometric equivalence $e : X \simeq_i Y$. -/
noncomputable def intrinsicCechH1IsoOfIsometryEquiv (e : X ≃ᵢ Y) (r : ℝ) :
    IntrinsicCechH1 X r ≃ₗ[ZMod 2] IntrinsicCechH1 Y r :=
  LinearEquiv.ofLinearMap
    (intrinsicCechH1MapOfIsometryEquiv e r)
    (intrinsicCechH1MapOfIsometryEquiv e.symm r)
    (LinearMap.ext fun y ↦ by
      obtain ⟨w, rfl⟩ := intrinsicCechH1Mk_surjective Y r y
      simp only [LinearMap.comp_apply, LinearMap.id_apply, intrinsicCechH1MapOfIsometryEquiv_mk]
      rw [← intrinsicCechCycles1IsoOfIsometryEquiv_symm e r, LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := intrinsicCechH1Mk_surjective X r x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, intrinsicCechH1MapOfIsometryEquiv_mk]
      rw [← intrinsicCechCycles1IsoOfIsometryEquiv_symm e r, LinearEquiv.symm_apply_apply])

/-- The underlying linear map of `Metric.intrinsicCechH1IsoOfIsometryEquiv` is
`Metric.intrinsicCechH1MapOfIsometryEquiv`. -/
theorem intrinsicCechH1IsoOfIsometryEquiv_def (e : X ≃ᵢ Y) (r : ℝ) :
    (intrinsicCechH1IsoOfIsometryEquiv e r).toLinearMap =
      intrinsicCechH1MapOfIsometryEquiv e r := rfl

/-- Action of `Metric.intrinsicCechH1IsoOfIsometryEquiv` on the homology class of a $1$-cycle. -/
@[simp, grind =] theorem intrinsicCechH1IsoOfIsometryEquiv_mk (e : X ≃ᵢ Y) (r : ℝ)
    (z : intrinsicCechCycles1 X r) :
    intrinsicCechH1IsoOfIsometryEquiv e r (intrinsicCechH1Mk X r z) =
      intrinsicCechH1Mk Y r (intrinsicCechCycles1IsoOfIsometryEquiv e r z) := rfl

/-- The inverse of `Metric.intrinsicCechH1IsoOfIsometryEquiv e r` is induced by `e.symm`. -/
@[simp, grind =] theorem intrinsicCechH1IsoOfIsometryEquiv_symm (e : X ≃ᵢ Y) (r : ℝ) :
    (intrinsicCechH1IsoOfIsometryEquiv e r).symm =
      intrinsicCechH1IsoOfIsometryEquiv e.symm r :=
  LinearEquiv.ext fun _ ↦ rfl

variable (X) in
/-- The identity isometry induces the identity linear equivalence on `Metric.IntrinsicCechH1`. -/
@[simp, grind =] theorem intrinsicCechH1IsoOfIsometryEquiv_refl (r : ℝ) :
    intrinsicCechH1IsoOfIsometryEquiv (IsometryEquiv.refl X) r =
      LinearEquiv.refl (ZMod 2) (IntrinsicCechH1 X r) := by
  ext u; obtain ⟨z, rfl⟩ := intrinsicCechH1Mk_surjective X r u; simp

/-- Composition of isometric equivalences induces composition of `Metric.IntrinsicCechH1` linear
isomorphisms. -/
@[simp, grind =]
theorem intrinsicCechH1IsoOfIsometryEquiv_trans (e₁ : X ≃ᵢ Y) (e₂ : Y ≃ᵢ Z) (r : ℝ) :
    intrinsicCechH1IsoOfIsometryEquiv (e₁.trans e₂) r =
      (intrinsicCechH1IsoOfIsometryEquiv e₁ r).trans
        (intrinsicCechH1IsoOfIsometryEquiv e₂ r) := by
  ext u; obtain ⟨z, rfl⟩ := intrinsicCechH1Mk_surjective X r u; simp

/-- Isometric equivalences commute with the scale transition maps `Metric.intrinsicCechH1Map`. -/
@[simp, grind =]
theorem intrinsicCechH1IsoOfIsometryEquiv_intrinsicCechH1Map (e : X ≃ᵢ Y) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (u : IntrinsicCechH1 X r₁) :
    intrinsicCechH1IsoOfIsometryEquiv e r₂ (intrinsicCechH1Map X hr u) =
      intrinsicCechH1Map Y hr (intrinsicCechH1IsoOfIsometryEquiv e r₁ u) := by
  obtain ⟨z, rfl⟩ := intrinsicCechH1Mk_surjective X r₁ u
  simp only [intrinsicCechH1Map_mk, intrinsicCechH1IsoOfIsometryEquiv_mk]
  congr 1; apply Subtype.ext
  simp only [coe_intrinsicCechCycles1IsoOfIsometryEquiv_apply, coe_intrinsicCechCycles1Map]
  refine Finsupp.induction_linear z.val (by simp)
    (fun c₁ c₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) fun σ a ↦ ?_
  simp only [intrinsicCechChain1Map_single, intrinsicCechChain1IsoOfIsometryEquiv_single]
  apply congrArg (Finsupp.single · a)
  apply Subtype.ext; ext y
  simp [mem_intrinsicCechSimplexEquivOfIsometryEquiv]

end Functoriality

end Metric
