module

public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Metric Correspondences, Pointed GH Convergence, and Kalton–Ostrovskii

This module develops metric correspondences, correspondence distortion, pointed Gromov–Hausdorff
approximations and convergence, and the Kalton–Ostrovskii correspondence distortion identity:

- Metric correspondences (`GromovHausdorff.IsMetricCorrespondence`), extended and real
  correspondence distortion (`GromovHausdorff.correspondenceEDistortion`,
  `GromovHausdorff.correspondenceDistortion`), monotonicity, swap invariance, and finiteness on
  bounded and compact pseudometric spaces.
- Pointed $(R, \varepsilon)$-Gromov–Hausdorff approximations
  (`GromovHausdorff.IsPointedGHApprox`), pointed Gromov–Hausdorff convergence
  (`GromovHausdorff.TendstoPointedGH`), lifting and distance-convergence lemmas
  (`GromovHausdorff.IsPointedGHApprox.exists_lift_of_dist_le`,
  `GromovHausdorff.tendsto_dist_of_isPointedGHApprox`), and functoriality under subsequences and
  pointed isometries.
- The Kalton–Ostrovskii correspondence distortion identity for the Gromov–Hausdorff distance
  between nonempty compact metric spaces in both extended and real infimum forms
  (`GromovHausdorff.ofReal_ghDist_eq_iInf_correspondenceEDistortion`,
  `GromovHausdorff.ghDist_eq_half_sInf_correspondenceDistortion`).

## Main declarations

- `GromovHausdorff.IsMetricCorrespondence`, `GromovHausdorff.correspondenceEDistortion`,
  `GromovHausdorff.correspondenceDistortion`: metric correspondences and their extended and real
  distortions.
- `GromovHausdorff.IsPointedGHApprox`, `GromovHausdorff.TendstoPointedGH`,
  `GromovHausdorff.IsPointedGHApprox.exists_lift_of_dist_le`,
  `GromovHausdorff.tendsto_dist_of_isPointedGHApprox`: pointed Gromov–Hausdorff approximations,
  convergence, and lifted-point distance convergence.
- `GromovHausdorff.ghDist_le_of_isMetricCorrespondence`,
  `GromovHausdorff.ofReal_ghDist_eq_iInf_correspondenceEDistortion`,
  `GromovHausdorff.ghDist_eq_half_sInf_correspondenceDistortion`: Kalton–Ostrovskii correspondence
  distortion representation of `GromovHausdorff.ghDist`.

## References

* Sushovan Majhi, Jeffrey Vitter, Carola Wenk, *Approximating Gromov-Hausdorff Distance in
  Euclidean Space*, arXiv:1912.13008 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace GromovHausdorff

/-! ### Metric Correspondences and Distortion -/

section Correspondence

variable {X : Type*} {Y : Type*}

/-- A relation $R \subseteq X \times Y$ is a metric correspondence between $X$ and $Y$ if its left
and right projections cover $X$ and $Y$, respectively. -/
def IsMetricCorrespondence (R : Set (X × Y)) : Prop :=
  (∀ x : X, ∃ y : Y, (x, y) ∈ R) ∧ (∀ y : Y, ∃ x : X, (x, y) ∈ R)

/-- Definitional equality for `GromovHausdorff.IsMetricCorrespondence`. -/
lemma isMetricCorrespondence_def (R : Set (X × Y)) :
    IsMetricCorrespondence R =
      ((∀ x : X, ∃ y : Y, (x, y) ∈ R) ∧ (∀ y : Y, ∃ x : X, (x, y) ∈ R)) := by
  rfl

/-- Unfolding equivalence for `GromovHausdorff.IsMetricCorrespondence`. -/
@[grind =]
lemma isMetricCorrespondence_iff {R : Set (X × Y)} :
    IsMetricCorrespondence R ↔
      (∀ x : X, ∃ y : Y, (x, y) ∈ R) ∧ (∀ y : Y, ∃ x : X, (x, y) ∈ R) := by
  rfl

/-- Between nonempty types $X$ and $Y$, the full product relation `Set.univ` is a metric
correspondence. -/
@[simp, grind ←]
lemma isMetricCorrespondence_univ [Nonempty X] [Nonempty Y] :
    IsMetricCorrespondence (univ : Set (X × Y)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨fun _ ↦ ⟨y₀, trivial⟩, fun _ ↦ ⟨x₀, trivial⟩⟩

/-- Any metric correspondence from a nonempty type $X$ is nonempty. -/
lemma IsMetricCorrespondence.nonempty [Nonempty X] {R : Set (X × Y)}
    (hR : IsMetricCorrespondence R) : R.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, hxy₀⟩ := hR.1 x₀
  exact ⟨(x₀, y₀), hxy₀⟩

/-- Swapping coordinates sends a metric correspondence between $X$ and $Y$ to a metric
correspondence between $Y$ and $X$. -/
lemma IsMetricCorrespondence.swap {R : Set (X × Y)} (hR : IsMetricCorrespondence R) :
    IsMetricCorrespondence (Prod.swap ⁻¹' R) :=
  ⟨hR.2, hR.1⟩

/-- The graph of a surjective map $f : X \to Y$ is a metric correspondence. -/
lemma isMetricCorrespondence_graph_of_surjective {f : X → Y} (hf : Function.Surjective f) :
    IsMetricCorrespondence {p : X × Y | f p.1 = p.2} :=
  ⟨fun x ↦ ⟨f x, rfl⟩, fun y ↦ hf y⟩

/-- The extended distortion $\mathrm{dis}(R) \in [0, \infty]$ of a relation $R \subseteq X \times Y$
between pseudometric spaces, defined as $\sup_{(x,y),(x',y') \in R} |d_X(x,x') - d_Y(y,y')|$. -/
noncomputable def correspondenceEDistortion [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ p ∈ R, ⨆ q ∈ R, edist (dist p.1 q.1) (dist p.2 q.2)

/-- Definitional formula for `GromovHausdorff.correspondenceEDistortion`. -/
lemma correspondenceEDistortion_def [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    correspondenceEDistortion R = ⨆ p ∈ R, ⨆ q ∈ R, edist (dist p.1 q.1) (dist p.2 q.2) := by
  rfl

/-- The real-valued distortion of a relation $R \subseteq X \times Y$, defined as the `toReal`
projection of `GromovHausdorff.correspondenceEDistortion`. -/
noncomputable def correspondenceDistortion [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : ℝ :=
  (correspondenceEDistortion R).toReal

/-- Definitional formula for `GromovHausdorff.correspondenceDistortion`. -/
lemma correspondenceDistortion_def [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    correspondenceDistortion R = (correspondenceEDistortion R).toReal := by
  rfl

/-- The extended distortion of the empty relation is $0$. -/
@[simp, grind =]
lemma correspondenceEDistortion_empty [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    correspondenceEDistortion (∅ : Set (X × Y)) = 0 := by
  simp [correspondenceEDistortion_def]

/-- The real distortion of the empty relation is $0$. -/
@[simp, grind =]
lemma correspondenceDistortion_empty [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    correspondenceDistortion (∅ : Set (X × Y)) = 0 := by
  simp [correspondenceDistortion_def]

/-- The real distortion of any relation is nonnegative. -/
lemma correspondenceDistortion_nonneg [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : 0 ≤ correspondenceDistortion R :=
  ENNReal.toReal_nonneg

/-- Monotonicity of `GromovHausdorff.correspondenceEDistortion` with respect to set inclusion. -/
lemma correspondenceEDistortion_mono [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R S : Set (X × Y)} (hRS : R ⊆ S) :
    correspondenceEDistortion R ≤ correspondenceEDistortion S :=
  iSup₂_mono' fun p hp ↦ ⟨p, hRS hp, iSup₂_mono' fun q hq ↦ ⟨q, hRS hq, le_rfl⟩⟩

private lemma correspondenceEDistortion_swap_le {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] (R : Set (A × B)) :
    correspondenceEDistortion (Prod.swap ⁻¹' R) ≤ correspondenceEDistortion R := by
  refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
  rw [edist_comm]
  exact le_iSup₂_of_le p.swap hp
    (le_iSup₂ (f := fun q' (_ : q' ∈ R) ↦ edist (dist p.swap.1 q'.1) (dist p.swap.2 q'.2))
      q.swap hq)

/-- Swapping coordinates preserves `GromovHausdorff.correspondenceEDistortion`. -/
@[simp, grind =]
lemma correspondenceEDistortion_swap [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    correspondenceEDistortion (Prod.swap ⁻¹' R) = correspondenceEDistortion R :=
  le_antisymm (correspondenceEDistortion_swap_le R)
    (by simpa only [preimage_preimage, Prod.swap_swap, preimage_id'] using
      correspondenceEDistortion_swap_le (Prod.swap ⁻¹' R))

/-- Swapping coordinates preserves `GromovHausdorff.correspondenceDistortion`. -/
@[simp, grind =]
lemma correspondenceDistortion_swap [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    correspondenceDistortion (Prod.swap ⁻¹' R) = correspondenceDistortion R := by
  rw [correspondenceDistortion_def, correspondenceDistortion_def, correspondenceEDistortion_swap]

/-- On bounded pseudometric spaces, `GromovHausdorff.correspondenceEDistortion` is bounded by the
sum of the diameters. -/
lemma correspondenceEDistortion_le_of_isBounded [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) (hX : Bornology.IsBounded (univ : Set X))
    (hY : Bornology.IsBounded (univ : Set Y)) :
    correspondenceEDistortion R ≤
      ENNReal.ofReal (diam (univ : Set X) + diam (univ : Set Y)) := by
  refine iSup₂_le fun p _ ↦ iSup₂_le fun q _ ↦ ?_
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have hx := dist_le_diam_of_mem hX (mem_univ p.1) (mem_univ q.1)
  have hy := dist_le_diam_of_mem hY (mem_univ p.2) (mem_univ q.2)
  exact abs_le.2
    ⟨by linarith [dist_nonneg (x := p.1) (y := q.1), diam_nonneg (s := (univ : Set X))],
      by linarith [dist_nonneg (x := p.2) (y := q.2), diam_nonneg (s := (univ : Set Y))]⟩

/-- On bounded pseudometric spaces, `GromovHausdorff.correspondenceEDistortion` is finite. -/
lemma correspondenceEDistortion_ne_top_of_isBounded [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) (hX : Bornology.IsBounded (univ : Set X))
    (hY : Bornology.IsBounded (univ : Set Y)) :
    correspondenceEDistortion R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (correspondenceEDistortion_le_of_isBounded R hX hY)

/-- On compact pseudometric spaces, `GromovHausdorff.correspondenceEDistortion` is always finite. -/
lemma correspondenceEDistortion_ne_top [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (R : Set (X × Y)) :
    correspondenceEDistortion R ≠ ⊤ :=
  correspondenceEDistortion_ne_top_of_isBounded R isCompact_univ.isBounded isCompact_univ.isBounded

/-- Pointwise distortion bound when `GromovHausdorff.correspondenceEDistortion R` is finite. -/
lemma abs_dist_sub_le_correspondenceDistortion [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : Set (X × Y)} (hfin : correspondenceEDistortion R ≠ ⊤) {p q : X × Y}
    (hp : p ∈ R) (hq : q ∈ R) :
    |dist p.1 q.1 - dist p.2 q.2| ≤ correspondenceDistortion R := by
  have hle : edist (dist p.1 q.1) (dist p.2 q.2) ≤ correspondenceEDistortion R :=
    le_iSup₂_of_le p hp
      (le_iSup₂ (f := fun q' (_ : q' ∈ R) ↦ edist (dist p.1 q'.1) (dist p.2 q'.2)) q hq)
  rw [edist_dist, Real.dist_eq] at hle
  have hreal := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ← correspondenceDistortion_def] at hreal

end Correspondence

/-! ### Pointed Gromov–Hausdorff Approximations and Convergence -/

section PointedGH

/-- A map $f : X \to Y$ is an $(R, \varepsilon)$-pointed Gromov–Hausdorff approximation from
$(X, p)$ to $(Y, q)$ if $f(p) = q$, $f$ distorts pairwise distances on $\overline{B}_X(p, R)$ by
strictly less than $\varepsilon$, and $f(\overline{B}_X(p, R))$ is $\varepsilon$-dense in
$\overline{B}_Y(q, R - \varepsilon)$. -/
def IsPointedGHApprox {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R ε : ℝ) (p : X) (q : Y) (f : X → Y) : Prop :=
  f p = q ∧
    (∀ x ∈ closedBall p R, ∀ x' ∈ closedBall p R, |dist (f x) (f x') - dist x x'| < ε) ∧
    (∀ y ∈ closedBall q (R - ε), ∃ x ∈ closedBall p R, dist (f x) y < ε)

/-- Definitional equality for `GromovHausdorff.IsPointedGHApprox`. -/
lemma isPointedGHApprox_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R ε : ℝ) (p : X) (q : Y) (f : X → Y) :
    IsPointedGHApprox R ε p q f =
      (f p = q ∧
        (∀ x ∈ closedBall p R, ∀ x' ∈ closedBall p R, |dist (f x) (f x') - dist x x'| < ε) ∧
        (∀ y ∈ closedBall q (R - ε), ∃ x ∈ closedBall p R, dist (f x) y < ε)) := by
  rfl

/-- Unfolding equivalence for `GromovHausdorff.IsPointedGHApprox`. -/
@[simp, grind =]
lemma isPointedGHApprox_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R ε : ℝ} {p : X} {q : Y} {f : X → Y} :
    IsPointedGHApprox R ε p q f ↔
      f p = q ∧
        (∀ x ∈ closedBall p R, ∀ x' ∈ closedBall p R, |dist (f x) (f x') - dist x x'| < ε) ∧
        (∀ y ∈ closedBall q (R - ε), ∃ x ∈ closedBall p R, dist (f x) y < ε) := by
  rfl

/-- For every $\varepsilon > 0$, the identity map is an $(R, \varepsilon)$-pointed
Gromov–Hausdorff approximation. -/
lemma isPointedGHApprox_id {X : Type*} [PseudoMetricSpace X] (R : ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : X) : IsPointedGHApprox R ε p p id :=
  ⟨rfl, fun _ _ _ _ ↦ by simpa using hε,
    fun y hy ↦ ⟨y, closedBall_subset_closedBall (by linarith) hy, by simpa using hε⟩⟩

/-- Every pointed isometric equivalence is an $(R, \varepsilon)$-pointed Gromov–Hausdorff
approximation for all $R \in \mathbb{R}$ and $\varepsilon > 0$. -/
lemma _root_.IsometryEquiv.isPointedGHApprox {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (R : ℝ) {ε : ℝ} (hε : 0 < ε) (p : X) :
    IsPointedGHApprox R ε p (e p) e := by
  refine ⟨rfl, fun x _ x' _ ↦ by simpa [e.dist_eq] using hε, fun y hy ↦ ?_⟩
  refine ⟨e.symm y, ?_, by simpa [e.apply_symm_apply] using hε⟩
  rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply]
  exact (mem_closedBall.1 hy).trans (by linarith)

/-- Enlarging the error tolerance $\varepsilon$ preserves `GromovHausdorff.IsPointedGHApprox`. -/
lemma IsPointedGHApprox.mono_eps {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R ε ε' : ℝ} {p : X} {q : Y} {f : X → Y}
    (hf : IsPointedGHApprox R ε p q f) (hε : ε ≤ ε') :
    IsPointedGHApprox R ε' p q f := by
  refine ⟨hf.1, fun x hx x' hx' ↦ (hf.2.1 x hx x' hx').trans_le hε, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hf.2.2 y (closedBall_subset_closedBall (by linarith) hy)
  exact ⟨x, hx, hxy.trans_le hε⟩

/-- Lifting a point $w \in Y$ with $d(q, w) \le B$ through an $(R, \delta)$-pointed
Gromov–Hausdorff approximation satisfying $\delta \le 1$ and $B + 1 \le R$ produces a point
$x \in \overline{B}_X(p, R)$ with $d(f(x), w) < \delta$ and $d(x, p) < B + 2$. -/
lemma IsPointedGHApprox.exists_lift_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {p : X} {q w : Y} {R δ B : ℝ} {f : X → Y}
    (hf : IsPointedGHApprox R δ p q f) (hδ : δ ≤ 1) (hw : dist q w ≤ B) (hRB : B + 1 ≤ R) :
    ∃ x ∈ closedBall p R, dist (f x) w < δ ∧ dist x p < B + 2 := by
  obtain ⟨x, hx_mem, hxw⟩ := hf.2.2 w (by rw [mem_closedBall, dist_comm]; linarith)
  have hR0 : 0 ≤ R := by linarith [dist_nonneg (x := q) (y := w)]
  have hd := abs_lt.1 (hf.2.1 x hx_mem p (mem_closedBall_self hR0))
  rw [hf.1] at hd
  have htri : dist (f x) q ≤ dist (f x) w + dist w q := dist_triangle _ _ _
  rw [dist_comm w q] at htri
  exact ⟨x, hx_mem, hxw, by linarith⟩

/-- Along a sequence of $(R_k, \delta_k)$-pointed Gromov–Hausdorff approximations with
$\delta_k \to 0$, the distances between lifted approximating sequences for $u, v \in Y$ converge to
$d(u, v)$. -/
lemma tendsto_dist_of_isPointedGHApprox.{u} {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]
    {p : ∀ n, X n} {Y : Type*} [PseudoMetricSpace Y] {q : Y}
    {nk : ℕ → ℕ} {R δ : ℕ → ℝ} {fk : ∀ k, X (nk k) → Y}
    (hf : ∀ k, IsPointedGHApprox (R k) (δ k) (p (nk k)) q (fk k))
    (hδ_zero : Tendsto δ atTop (𝓝 0)) {u v : Y} {uk vk : ∀ k, X (nk k)}
    (huk : ∀ᶠ k in atTop, uk k ∈ closedBall (p (nk k)) (R k) ∧ dist (fk k (uk k)) u < δ k)
    (hvk : ∀ᶠ k in atTop, vk k ∈ closedBall (p (nk k)) (R k) ∧ dist (fk k (vk k)) v < δ k) :
    Tendsto (fun k ↦ dist (uk k) (vk k)) atTop (𝓝 (dist u v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h3_zero : Tendsto (fun k ↦ 3 * δ k) atTop (𝓝 0) := by simpa using hδ_zero.const_mul 3
  filter_upwards [huk, hvk, h3_zero.eventually (gt_mem_nhds hε)] with k hu hv hkε
  change 3 * δ k < ε at hkε
  have hd := abs_lt.1 ((hf k).2.1 (uk k) hu.1 (vk k) hv.1)
  have htri1 := dist_triangle4 (fk k (uk k)) u v (fk k (vk k))
  have htri2 := dist_triangle4 u (fk k (uk k)) (fk k (vk k)) v
  rw [dist_comm v (fk k (vk k))] at htri1
  rw [dist_comm u (fk k (uk k))] at htri2
  exact Real.dist_eq _ _ ▸ abs_lt.2 ⟨by linarith [hu.2, hv.2], by linarith [hu.2, hv.2]⟩

/-- Pointed Gromov–Hausdorff convergence of a sequence of pointed pseudometric spaces
$(X_n, p_n)_{n \in \mathbb{N}}$ to a pointed pseudometric space $(Y, q)$: for every $R > 0$ and
$\varepsilon > 0$, $(X_n, p_n)$ eventually admits an $(R, \varepsilon)$-pointed Gromov–Hausdorff
approximation to $(Y, q)$. -/
def TendstoPointedGH (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (p : ∀ n, X n)
    {Y : Type*} [PseudoMetricSpace Y] (q : Y) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∃ f : X n → Y, IsPointedGHApprox R ε (p n) q f

/-- Definitional equality for `GromovHausdorff.TendstoPointedGH`. -/
lemma tendstoPointedGH_def.{u, v} (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)] (p : ∀ n, X n)
    {Y : Type v} [PseudoMetricSpace Y] (q : Y) :
    TendstoPointedGH X p q =
      (∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∃ f : X n → Y, IsPointedGHApprox R ε (p n) q f) := by
  rfl

/-- Unfolding equivalence for `GromovHausdorff.TendstoPointedGH`. -/
@[simp, grind =]
lemma tendstoPointedGH_iff.{u, v} {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n}
    {Y : Type v} [PseudoMetricSpace Y] {q : Y} :
    TendstoPointedGH X p q ↔
      ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∃ f : X n → Y, IsPointedGHApprox R ε (p n) q f := by
  rfl

/-- Any constant sequence of pointed pseudometric spaces converges to itself in the pointed
Gromov–Hausdorff sense. -/
lemma tendstoPointedGH_const {Y : Type*} [PseudoMetricSpace Y] (q : Y) :
    TendstoPointedGH (fun _ ↦ Y) (fun _ ↦ q) q :=
  fun R _ _ hε ↦ Eventually.of_forall fun _ ↦ ⟨id, isPointedGHApprox_id R hε q⟩

/-- Pointed Gromov–Hausdorff convergence is preserved along any index map tending to infinity. -/
lemma TendstoPointedGH.comp_tendsto.{u, v} {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]
    {p : ∀ n, X n} {Y : Type v} [PseudoMetricSpace Y] {q : Y}
    (h : TendstoPointedGH X p q) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoPointedGH (fun k ↦ X (φ k)) (fun k ↦ p (φ k)) q :=
  fun R hR ε hε ↦ hφ.eventually (h R hR ε hε)

/-- Pointed Gromov–Hausdorff convergence transfers across a pointed isometric equivalence of the
limit space. -/
lemma TendstoPointedGH.congr_right.{u, v, w} {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]
    {p : ∀ n, X n} {Y : Type v} [PseudoMetricSpace Y] {q : Y}
    {Z : Type w} [PseudoMetricSpace Z] (e : Y ≃ᵢ Z) (h : TendstoPointedGH X p q) :
    TendstoPointedGH X p (e q) := by
  intro R hR ε hε
  filter_upwards [h R hR ε hε] with n ⟨f, hf⟩
  refine ⟨e ∘ f, by simp only [Function.comp_apply, hf.1],
    fun x hx x' hx' ↦ by simpa only [Function.comp_apply, e.dist_eq] using hf.2.1 x hx x' hx',
    fun z hz ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := hf.2.2 (e.symm z) (by
    rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply]; exact mem_closedBall.1 hz)
  refine ⟨x, hx, ?_⟩
  simpa only [Function.comp_apply, ← e.dist_eq (f x), e.apply_symm_apply] using hxz

end PointedGH

/-! ### Kalton–Ostrovskii Correspondence Distortion Identity -/

section KaltonOstrovskii

/-- Upper bound on the Gromov–Hausdorff distance from a metric correspondence with pairwise
distortion at most $2r$, proved by gluing $X \sqcup Y$ along $R$ at cross distance $r + \delta$. -/
theorem ghDist_le_of_isMetricCorrespondence {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {R : Set (X × Y)} (hR : IsMetricCorrespondence R) {r : ℝ}
    (hdis : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) :
    ghDist X Y ≤ r := by
  have hRne : R.Nonempty := hR.nonempty
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hRne
  have hr_nonneg : 0 ≤ r := by
    linarith [(abs_nonneg (dist x₀ x₀ - dist y₀ y₀)).trans (hdis (x₀, y₀) hxy₀ (x₀, y₀) hxy₀)]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set r' := r + δ
  have hr'_pos : 0 < r' := by linarith
  let _ : Nonempty R := ⟨⟨(x₀, y₀), hxy₀⟩⟩
  let _ : MetricSpace (X ⊕ Y) :=
    glueMetricApprox (fun p : R ↦ p.val.1) (fun p : R ↦ p.val.2) r' hr'_pos
      fun p q ↦ (hdis p.val p.property q.val q.property).trans (by linarith)
  have hIl : Isometry (@Sum.inl X Y) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hIr : Isometry (@Sum.inr X Y) := Isometry.of_dist_eq fun _ _ ↦ rfl
  refine (ghDist_le_hausdorffDist hIl hIr).trans
    (hausdorffDist_le_of_mem_dist hr'_pos.le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hxy⟩ := hR.1 x
    exact ⟨Sum.inr y, mem_range_self y,
      (glueDist_glued_points (fun p : R ↦ p.val.1) (fun p : R ↦ p.val.2) r' ⟨(x, y), hxy⟩).le⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hxy⟩ := hR.2 y
    refine ⟨Sum.inl x, mem_range_self x, ?_⟩
    rw [dist_comm]
    exact (glueDist_glued_points (fun p : R ↦ p.val.1) (fun p : R ↦ p.val.2) r' ⟨(x, y), hxy⟩).le

private lemma exists_isMetricCorrespondence_of_ghDist_lt {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {r : ℝ} (hr : ghDist X Y < r) :
    ∃ R : Set (X × Y), IsMetricCorrespondence R ∧
      correspondenceEDistortion R ≤ ENNReal.ofReal (2 * r) := by
  let ιX : X → OptimalGHCoupling X Y := optimalGHInjl X Y
  let ιY : Y → OptimalGHCoupling X Y := optimalGHInjr X Y
  have hIl : Isometry ιX := isometry_optimalGHInjl X Y
  have hIr : Isometry ιY := isometry_optimalGHInjr X Y
  have hopt : hausdorffDist (range ιX) (range ιY) < r := by
    dsimp only [ιX, ιY]; rwa [hausdorffDist_optimal]
  have hfin : hausdorffEDist (range ιX) (range ιY) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range hIl.continuous).isBounded (isCompact_range hIr.continuous).isBounded
  refine ⟨{p | dist (ιX p.1) (ιY p.2) < r}, ⟨fun x ↦ ?_, fun y ↦ ?_⟩, ?_⟩
  · obtain ⟨_, ⟨y, rfl⟩, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self x) hopt hfin
    exact ⟨y, hxy⟩
  · obtain ⟨_, ⟨x, rfl⟩, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self y) hopt hfin
    exact ⟨x, hxy⟩
  · refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
    rw [edist_dist, Real.dist_eq, ← hIl.dist_eq, ← hIr.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have hp' : dist (ιX p.1) (ιY p.2) < r := hp
    have hq' : dist (ιX q.1) (ιY q.2) < r := hq
    have h1 := dist_triangle4 (ιX p.1) (ιY p.2) (ιY q.2) (ιX q.1)
    have h2 := dist_triangle4 (ιY p.2) (ιX p.1) (ιX q.1) (ιY q.2)
    rw [dist_comm (ιY q.2) (ιX q.1)] at h1
    rw [dist_comm (ιY p.2) (ιX p.1)] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Extended Kalton–Ostrovskii correspondence distortion identity: for nonempty compact metric
spaces $X$ and $Y$, the extended Gromov–Hausdorff distance equals half the infimum of the extended
distortion over all metric correspondences between $X$ and $Y$. -/
theorem ofReal_ghDist_eq_iInf_correspondenceEDistortion {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ENNReal.ofReal (ghDist X Y) =
      (⨅ (R : Set (X × Y)) (_ : IsMetricCorrespondence R), correspondenceEDistortion R) / 2 := by
  have hgh_nn : 0 ≤ ghDist X Y := hausdorffDist_optimal (X := X) (Y := Y) ▸ hausdorffDist_nonneg
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    refine le_iInf₂ fun R hR ↦ ?_
    have hfin := correspondenceEDistortion_ne_top R
    have hgh : ghDist X Y ≤ correspondenceDistortion R / 2 :=
      ghDist_le_of_isMetricCorrespondence hR fun p hp q hq ↦ by
        linarith [abs_dist_sub_le_correspondenceDistortion hfin hp hq]
    rw [mul_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_toReal hfin, ← correspondenceDistortion_def]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    by_cases hδ_top : δ = ⊤
    · simp [hδ_top]
    obtain ⟨R, hR, hdis⟩ := exists_isMetricCorrespondence_of_ghDist_lt
      (lt_add_of_pos_right (ghDist X Y) (ENNReal.toReal_pos hδ.ne' hδ_top))
    calc
      (⨅ (S : Set (X × Y)) (_ : IsMetricCorrespondence S), correspondenceEDistortion S) / 2
        ≤ correspondenceEDistortion R / 2 := ENNReal.div_le_div_right (iInf₂_le R hR) 2
      _ ≤ ENNReal.ofReal (2 * (ghDist X Y + δ.toReal)) / 2 := ENNReal.div_le_div_right hdis 2
      _ = ENNReal.ofReal (ghDist X Y + δ.toReal) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
            ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
      _ = ENNReal.ofReal (ghDist X Y) + δ := by
          rw [ENNReal.ofReal_add hgh_nn ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hδ_top]

/-- Kalton–Ostrovskii correspondence distortion identity: for nonempty compact metric spaces $X$
and $Y$, the Gromov–Hausdorff distance equals half the infimum of the real distortion over the
nonempty set of all metric correspondences between $X$ and $Y$. -/
theorem ghDist_eq_half_sInf_correspondenceDistortion {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y = (1 / 2) *
      sInf (correspondenceDistortion '' {R : Set (X × Y) | IsMetricCorrespondence R}) := by
  set S := correspondenceDistortion '' {R : Set (X × Y) | IsMetricCorrespondence R}
  have hS_ne : S.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨R, _, rfl⟩; exact correspondenceDistortion_nonneg R⟩
  refine le_antisymm ?_ ?_
  · have h2 : 2 * ghDist X Y ≤ sInf S := le_csInf hS_ne fun _ ⟨R, hR, hd⟩ ↦ by
      rw [← hd]
      have hfin := correspondenceEDistortion_ne_top R
      have hgh := ghDist_le_of_isMetricCorrespondence hR (r := correspondenceDistortion R / 2)
        fun p hp q hq ↦ by linarith [abs_dist_sub_le_correspondenceDistortion hfin hp hq]
      linarith
    linarith
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨R, hR, hdis⟩ :=
      exists_isMetricCorrespondence_of_ghDist_lt (lt_add_of_pos_right (ghDist X Y) hδ)
    have hgh_nn : 0 ≤ ghDist X Y := hausdorffDist_optimal (X := X) (Y := Y) ▸ hausdorffDist_nonneg
    have hreal : correspondenceDistortion R ≤ 2 * (ghDist X Y + δ) := by
      rw [correspondenceDistortion_def]
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (ghDist X Y + δ))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hdis
    linarith [csInf_le hS_bdd ⟨R, hR, rfl⟩]

end KaltonOstrovskii

end GromovHausdorff

end
