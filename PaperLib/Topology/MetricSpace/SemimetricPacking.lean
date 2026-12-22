module

public import PaperLib.Topology.MetricSpace.RegularSemimetric

/-!
# Semimetric Ball Packings and Near-Optimality Dimension

This module develops open semimetric balls (`Metric.semimetricBall`), extended-real semimetric
diameters (`Metric.semimetricEDiam`), interior semimetric ball packings
(`Metric.IsSemimetricBallPacking`), packing numbers (`Metric.semimetricPackingNumber`),
$\varepsilon$-near-optimal level sets (`Metric.nearOptSet`), near-optimality dimension power-law
bounds (`Metric.HasNearOptDimensionBound`), and the near-optimality dimension (`Metric.nearOptDim`)
for arbitrary real-valued payoffs and bivariate dissimilarities on a type $X$.

Formulating near-optimality dimension as an infimum in $[0, \infty]$ over power-law exponents
$d \ge 0$ controlling $\mathcal{N}_\varepsilon(\mathcal{X}_{c\varepsilon}, \ell) \le C
\varepsilon^{-d}$ on $(0, \varepsilon_0]$ avoids logarithmic division singularities and separates
attained dimension zero from unattained dimension zero. On $[0, 1]$, a tent payoff attains $d = 0$
with prefactor $c + 1$, whereas `Metric.nonOptLogPayoff` is $1$-Lipschitz with `nearOptDim = 0`
while failing every $d = 0$ bound.

## Main declarations

- `Metric.semimetricBall`, `Metric.semimetricBall_def`, `Metric.mem_semimetricBall`,
  `Metric.semimetricBall_mono`, `Metric.IsSemimetric.self_mem_semimetricBall`,
  `Metric.semimetricBall_dist`: open semimetric balls, monotonicity, diagonal membership, and
  coincidence with `Metric.ball`.
- `Metric.semimetricEDiam`, `Metric.semimetricEDiam_def`, `Metric.semimetricEDiam_empty`,
  `Metric.semimetricEDiam_mono`, `Metric.le_semimetricEDiam`,
  `Metric.semimetricEDiam_le_of_forall`, `Metric.semimetricEDiam_le_ofReal_iff`: extended-real
  semimetric diameter and characterization of finite real upper bounds.
- `Metric.IsSemimetricBallPacking`, `Metric.isSemimetricBallPacking_def`,
  `Metric.isSemimetricBallPacking_iff`, `Metric.isSemimetricBallPacking_empty`,
  `Metric.IsSemimetricBallPacking.subset`, `Metric.IsSemimetricBallPacking.mono_set`,
  `Metric.IsSemimetricBallPacking.anti_radius`: interior disjoint semimetric ball packings.
- `Metric.semimetricPackingNumber`, `Metric.semimetricPackingNumber_def`,
  `Metric.semimetricPackingNumber_empty`,
  `Metric.IsSemimetricBallPacking.card_le_semimetricPackingNumber`,
  `Metric.semimetricPackingNumber_mono_set`, `Metric.semimetricPackingNumber_anti_radius`,
  `Metric.semimetricPackingNumber_le_of_forall_card_le`,
  `Metric.semimetricPackingNumber_ne_top_of_forall_card_le`: packing number in $\mathbb{N}_\infty$.
- `Metric.nearOptSet`, `Metric.nearOptSet_def`, `Metric.mem_nearOptSet`, `Metric.nearOptSet_mono`,
  `Metric.self_mem_nearOptSet`, `Metric.HasNearOptDimensionBound`,
  `Metric.hasNearOptDimensionBound_def`, `Metric.hasNearOptDimensionBound_iff`,
  `Metric.HasNearOptDimensionBound.ne_top`, `Metric.HasNearOptDimensionBound.toNat_le`,
  `Metric.HasNearOptDimensionBound.mono_const`, `Metric.HasNearOptDimensionBound.mono_dim`,
  `Metric.nearOptDim`, `Metric.nearOptDim_def`,
  `Metric.nearOptDim_le_of_hasNearOptDimensionBound`,
  `Metric.exists_hasNearOptDimensionBound_of_nearOptDim_lt`: near-optimal sets, power-law packing
  bounds, and near-optimality dimension.
- `Metric.exists_nearOptDim_zero_attained_Icc`, `Metric.nonOptLogPayoff`,
  `Metric.nonOptLogPayoff_def`, `Metric.nonOptLogPayoff_mem_Icc`,
  `Metric.abs_nonOptLogPayoff_sub_le`, `Metric.nearOptDim_nonOptLogPayoff_eq_zero`,
  `Metric.not_exists_hasNearOptDimensionBound_zero_nonOptLogPayoff`: attained and non-attained
  dimension-zero $1$-Lipschitz payoff witnesses on $[0, 1]$.

## References

* Ricardo Quinteiro, Francisco S. Melo, Pedro A. Santos, *Limited depth bandit-based strategy
  for Monte Carlo planning in continuous action spaces*, arXiv:2106.15594 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal

namespace Metric

/-! ### Semimetric Balls and Extended-Real Diameter -/

section BallsAndDiam

variable {X : Type*}

/-- The open semimetric ball $B_\ell(x, r) = \{y \in X \mid \ell(x, y) < r\}$. -/
def semimetricBall (ℓ : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y | ℓ x y < r}

/-- Definitional unfolding of `Metric.semimetricBall`. -/
theorem semimetricBall_def (ℓ : X → X → ℝ) (x : X) (r : ℝ) :
    semimetricBall ℓ x r = {y | ℓ x y < r} :=
  rfl

/-- Membership characterization for `Metric.semimetricBall`. -/
@[simp, grind =]
theorem mem_semimetricBall {ℓ : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ semimetricBall ℓ x r ↔ ℓ x y < r :=
  Iff.rfl

/-- Radius monotonicity of `Metric.semimetricBall`. -/
@[gcongr]
theorem semimetricBall_mono {ℓ : X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    semimetricBall ℓ x r₁ ⊆ semimetricBall ℓ x r₂ :=
  fun _ hy ↦ hy.trans_le h

/-- Every point lies in its own positive-radius `Metric.semimetricBall` for a semimetric. -/
theorem IsSemimetric.self_mem_semimetricBall {ℓ : X → X → ℝ} (hℓ : IsSemimetric ℓ)
    {x : X} {r : ℝ} (hr : 0 < r) :
    x ∈ semimetricBall ℓ x r := by
  simpa only [mem_semimetricBall, hℓ.self x] using hr

/-- On a pseudometric space, `Metric.semimetricBall dist x r` coincides with `Metric.ball x r`. -/
theorem semimetricBall_dist [PseudoMetricSpace X] (x : X) (r : ℝ) :
    semimetricBall (dist : X → X → ℝ) x r = Metric.ball x r := by
  ext y
  simp only [mem_semimetricBall, Metric.mem_ball, dist_comm]

/-- The extended-real semimetric diameter
$\mathrm{diam}_\ell(U) = \sup_{x, y \in U} \mathrm{ofReal}(\ell(x, y))$ in $[0, \infty]$. -/
noncomputable def semimetricEDiam (ℓ : X → X → ℝ) (U : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ U, ⨆ y ∈ U, ENNReal.ofReal (ℓ x y)

/-- Definitional unfolding of `Metric.semimetricEDiam`. -/
theorem semimetricEDiam_def (ℓ : X → X → ℝ) (U : Set X) :
    semimetricEDiam ℓ U = ⨆ x ∈ U, ⨆ y ∈ U, ENNReal.ofReal (ℓ x y) :=
  rfl

/-- The empty set has extended-real semimetric diameter $0$. -/
@[simp]
theorem semimetricEDiam_empty (ℓ : X → X → ℝ) : semimetricEDiam ℓ ∅ = 0 := by
  simp [semimetricEDiam]

/-- Subset monotonicity of `Metric.semimetricEDiam`. -/
@[gcongr]
theorem semimetricEDiam_mono {ℓ : X → X → ℝ} {U V : Set X} (hUV : U ⊆ V) :
    semimetricEDiam ℓ U ≤ semimetricEDiam ℓ V :=
  iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
    le_iSup₂_of_le x (hUV hx) (le_iSup₂_of_le y (hUV hy) le_rfl)

/-- Lower bound on `Metric.semimetricEDiam` from any pair of members. -/
theorem le_semimetricEDiam {ℓ : X → X → ℝ} {U : Set X} {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ENNReal.ofReal (ℓ x y) ≤ semimetricEDiam ℓ U :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Upper bound on `Metric.semimetricEDiam` from a uniform bound on all pairs in $U$. -/
theorem semimetricEDiam_le_of_forall {ℓ : X → X → ℝ} {U : Set X} {c : ℝ≥0∞}
    (h : ∀ x ∈ U, ∀ y ∈ U, ENNReal.ofReal (ℓ x y) ≤ c) :
    semimetricEDiam ℓ U ≤ c :=
  iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ h x hx y hy

/-- Characterization of `Metric.semimetricEDiam ℓ U ≤ ENNReal.ofReal r` for $r \ge 0$. -/
theorem semimetricEDiam_le_ofReal_iff {ℓ : X → X → ℝ} {U : Set X} {r : ℝ} (hr : 0 ≤ r) :
    semimetricEDiam ℓ U ≤ ENNReal.ofReal r ↔ ∀ x ∈ U, ∀ y ∈ U, ℓ x y ≤ r := by
  simp only [semimetricEDiam, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hr]

end BallsAndDiam

/-! ### Semimetric Ball Packings and Packing Numbers -/

section Packings

variable {X : Type*}

/-- A finite set $s \subseteq X$ is an interior $\varepsilon$-ball packing of $U$ with respect to
$\ell$ if every $x \in s$ satisfies $x \in U$ and $B_\ell(x, \varepsilon) \subseteq U$, and the
balls $\{B_\ell(x, \varepsilon)\}_{x \in s}$ are pairwise disjoint. -/
def IsSemimetricBallPacking (ℓ : X → X → ℝ) (U : Set X) (ε : ℝ) (s : Finset X) : Prop :=
  (∀ x ∈ s, x ∈ U ∧ semimetricBall ℓ x ε ⊆ U) ∧
    (s : Set X).PairwiseDisjoint (fun x ↦ semimetricBall ℓ x ε)

/-- Definitional unfolding of `Metric.IsSemimetricBallPacking`. -/
theorem isSemimetricBallPacking_def (ℓ : X → X → ℝ) (U : Set X) (ε : ℝ) (s : Finset X) :
    IsSemimetricBallPacking ℓ U ε s =
      ((∀ x ∈ s, x ∈ U ∧ semimetricBall ℓ x ε ⊆ U) ∧
        (s : Set X).PairwiseDisjoint (fun x ↦ semimetricBall ℓ x ε)) :=
  rfl

/-- Logical characterization of `Metric.IsSemimetricBallPacking`. -/
@[simp, grind =]
theorem isSemimetricBallPacking_iff {ℓ : X → X → ℝ} {U : Set X} {ε : ℝ} {s : Finset X} :
    IsSemimetricBallPacking ℓ U ε s ↔
      (∀ x ∈ s, x ∈ U ∧ semimetricBall ℓ x ε ⊆ U) ∧
        (s : Set X).PairwiseDisjoint (fun x ↦ semimetricBall ℓ x ε) :=
  Iff.rfl

/-- The empty finset is always a semimetric ball packing. -/
theorem isSemimetricBallPacking_empty (ℓ : X → X → ℝ) (U : Set X) (ε : ℝ) :
    IsSemimetricBallPacking ℓ U ε ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩

/-- Any subfinset of a semimetric ball packing remains a semimetric ball packing. -/
theorem IsSemimetricBallPacking.subset {ℓ : X → X → ℝ} {U : Set X} {ε : ℝ} {s s' : Finset X}
    (hs : IsSemimetricBallPacking ℓ U ε s) (hss' : s' ⊆ s) :
    IsSemimetricBallPacking ℓ U ε s' :=
  ⟨fun x hx ↦ hs.1 x (hss' hx), hs.2.subset (Finset.coe_subset.mpr hss')⟩

/-- Set monotonicity of `Metric.IsSemimetricBallPacking`. -/
theorem IsSemimetricBallPacking.mono_set {ℓ : X → X → ℝ} {U V : Set X} {ε : ℝ} {s : Finset X}
    (hs : IsSemimetricBallPacking ℓ U ε s) (hUV : U ⊆ V) :
    IsSemimetricBallPacking ℓ V ε s :=
  ⟨fun x hx ↦ ⟨hUV (hs.1 x hx).1, (hs.1 x hx).2.trans hUV⟩, hs.2⟩

/-- Antitonicity in the radius of `Metric.IsSemimetricBallPacking`. -/
theorem IsSemimetricBallPacking.anti_radius {ℓ : X → X → ℝ} {U : Set X} {ε₁ ε₂ : ℝ}
    {s : Finset X} (hε : ε₁ ≤ ε₂) (hs : IsSemimetricBallPacking ℓ U ε₂ s) :
    IsSemimetricBallPacking ℓ U ε₁ s :=
  ⟨fun x hx ↦ ⟨(hs.1 x hx).1, (semimetricBall_mono hε).trans (hs.1 x hx).2⟩,
    fun _ hx _ hy hne ↦
      (hs.2 hx hy hne).mono (semimetricBall_mono hε) (semimetricBall_mono hε)⟩

/-- The $\varepsilon$-ball packing number of $U \subseteq X$ with respect to $\ell$ in
$\mathbb{N}_\infty$, defined as the supremum of cardinalities of interior $\varepsilon$-ball
packings. -/
noncomputable def semimetricPackingNumber (ℓ : X → X → ℝ) (U : Set X) (ε : ℝ) : ℕ∞ :=
  ⨆ (s : Finset X) (_ : IsSemimetricBallPacking ℓ U ε s), (s.card : ℕ∞)

/-- Definitional unfolding of `Metric.semimetricPackingNumber`. -/
theorem semimetricPackingNumber_def (ℓ : X → X → ℝ) (U : Set X) (ε : ℝ) :
    semimetricPackingNumber ℓ U ε =
      ⨆ (s : Finset X) (_ : IsSemimetricBallPacking ℓ U ε s), (s.card : ℕ∞) :=
  rfl

/-- The packing number of the empty set is $0$. -/
@[simp]
theorem semimetricPackingNumber_empty (ℓ : X → X → ℝ) (ε : ℝ) :
    semimetricPackingNumber ℓ ∅ ε = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun s hs ↦ ?_)
  have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ (hs.1 x hx).1
  simp [hs0]

/-- Every interior $\varepsilon$-ball packing has cardinality at most
`Metric.semimetricPackingNumber ℓ U ε`. -/
theorem IsSemimetricBallPacking.card_le_semimetricPackingNumber {ℓ : X → X → ℝ} {U : Set X}
    {ε : ℝ} {s : Finset X} (hs : IsSemimetricBallPacking ℓ U ε s) :
    (s.card : ℕ∞) ≤ semimetricPackingNumber ℓ U ε :=
  le_iSup₂ (f := fun (s : Finset X) (_ : IsSemimetricBallPacking ℓ U ε s) ↦ (s.card : ℕ∞)) s hs

/-- Set monotonicity of `Metric.semimetricPackingNumber`. -/
@[gcongr]
theorem semimetricPackingNumber_mono_set {ℓ : X → X → ℝ} {U V : Set X} {ε : ℝ} (hUV : U ⊆ V) :
    semimetricPackingNumber ℓ U ε ≤ semimetricPackingNumber ℓ V ε :=
  iSup₂_le fun _ hs ↦ (hs.mono_set hUV).card_le_semimetricPackingNumber

/-- Antitonicity in the radius of `Metric.semimetricPackingNumber`. -/
@[gcongr]
theorem semimetricPackingNumber_anti_radius {ℓ : X → X → ℝ} {U : Set X} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) :
    semimetricPackingNumber ℓ U ε₂ ≤ semimetricPackingNumber ℓ U ε₁ :=
  iSup₂_le fun _ hs ↦ (hs.anti_radius hε).card_le_semimetricPackingNumber

/-- Upper bound on `Metric.semimetricPackingNumber` from a uniform finite cardinality bound. -/
theorem semimetricPackingNumber_le_of_forall_card_le {ℓ : X → X → ℝ} {U : Set X} {ε : ℝ}
    {N : ℕ} (h : ∀ s : Finset X, IsSemimetricBallPacking ℓ U ε s → s.card ≤ N) :
    semimetricPackingNumber ℓ U ε ≤ N :=
  iSup₂_le fun s hs ↦ Nat.cast_le.mpr (h s hs)

/-- Finiteness of `Metric.semimetricPackingNumber` from a uniform finite cardinality bound. -/
theorem semimetricPackingNumber_ne_top_of_forall_card_le {ℓ : X → X → ℝ} {U : Set X} {ε : ℝ}
    {N : ℕ} (h : ∀ s : Finset X, IsSemimetricBallPacking ℓ U ε s → s.card ≤ N) :
    semimetricPackingNumber ℓ U ε ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top N) (semimetricPackingNumber_le_of_forall_card_le h)

end Packings

/-! ### Near-Optimal Sets and Near-Optimality Dimension -/

section NearOptDimension

variable {X : Type*}

/-- The $\varepsilon$-near-optimal set $\{x \in X \mid f(x^\star) - \varepsilon \le f(x)\}$ of
a function $f : X \to \mathbb{R}$ relative to $x^\star \in X$. -/
def nearOptSet (f : X → ℝ) (xStar : X) (ε : ℝ) : Set X :=
  {x | f xStar - ε ≤ f x}

/-- Definitional unfolding of `Metric.nearOptSet`. -/
theorem nearOptSet_def (f : X → ℝ) (xStar : X) (ε : ℝ) :
    nearOptSet f xStar ε = {x | f xStar - ε ≤ f x} :=
  rfl

/-- Membership characterization for `Metric.nearOptSet`. -/
@[simp, grind =]
theorem mem_nearOptSet {f : X → ℝ} {xStar x : X} {ε : ℝ} :
    x ∈ nearOptSet f xStar ε ↔ f xStar - ε ≤ f x :=
  Iff.rfl

/-- Tolerance monotonicity of `Metric.nearOptSet`. -/
@[gcongr]
theorem nearOptSet_mono {f : X → ℝ} {xStar : X} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    nearOptSet f xStar ε₁ ⊆ nearOptSet f xStar ε₂ :=
  fun _ hx ↦ (sub_le_sub_left h (f xStar)).trans hx

/-- The reference point $x^\star$ belongs to `Metric.nearOptSet f xStar ε` for $\varepsilon \ge 0$.
-/
theorem self_mem_nearOptSet {f : X → ℝ} {xStar : X} {ε : ℝ} (hε : 0 ≤ ε) :
    xStar ∈ nearOptSet f xStar ε := by
  simp only [mem_nearOptSet, sub_le_self_iff, hε]

/-- Power-law near-optimality dimension bound: $d \ge 0$, $C, c, \varepsilon_0 > 0$, and for every
$0 < \varepsilon \le \varepsilon_0$, the $\varepsilon$-packing number of the
$(c\varepsilon)$-near-optimal set is bounded by $C \varepsilon^{-d}$. -/
def HasNearOptDimensionBound (f : X → ℝ) (ℓ : X → X → ℝ) (xStar : X)
    (c ε₀ C d : ℝ) : Prop :=
  0 ≤ d ∧ 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
      (semimetricPackingNumber ℓ (nearOptSet f xStar (c * ε)) ε : ℝ≥0∞) ≤
        ENNReal.ofReal (C * ε ^ (-d))

/-- Definitional unfolding of `Metric.HasNearOptDimensionBound`. -/
theorem hasNearOptDimensionBound_def (f : X → ℝ) (ℓ : X → X → ℝ) (xStar : X)
    (c ε₀ C d : ℝ) :
    HasNearOptDimensionBound f ℓ xStar c ε₀ C d =
      (0 ≤ d ∧ 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
          (semimetricPackingNumber ℓ (nearOptSet f xStar (c * ε)) ε : ℝ≥0∞) ≤
            ENNReal.ofReal (C * ε ^ (-d))) :=
  rfl

/-- Logical characterization of `Metric.HasNearOptDimensionBound`. -/
@[simp, grind =]
theorem hasNearOptDimensionBound_iff {f : X → ℝ} {ℓ : X → X → ℝ} {xStar : X}
    {c ε₀ C d : ℝ} :
    HasNearOptDimensionBound f ℓ xStar c ε₀ C d ↔
      0 ≤ d ∧ 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
          (semimetricPackingNumber ℓ (nearOptSet f xStar (c * ε)) ε : ℝ≥0∞) ≤
            ENNReal.ofReal (C * ε ^ (-d)) :=
  Iff.rfl

/-- Under `Metric.HasNearOptDimensionBound`, the packing number at any scale
$0 < \varepsilon \le \varepsilon_0$ is finite. -/
theorem HasNearOptDimensionBound.ne_top {f : X → ℝ} {ℓ : X → X → ℝ} {xStar : X}
    {c ε₀ C d ε : ℝ} (h : HasNearOptDimensionBound f ℓ xStar c ε₀ C d)
    (hε0 : 0 < ε) (hε : ε ≤ ε₀) :
    semimetricPackingNumber ℓ (nearOptSet f xStar (c * ε)) ε ≠ ⊤ := by
  have hlt : (semimetricPackingNumber ℓ (nearOptSet f xStar (c * ε)) ε : ℝ≥0∞) < ⊤ :=
    (h.2.2.2.2 hε0 hε).trans_lt ENNReal.ofReal_lt_top
  intro htop
  rw [htop] at hlt
  simp at hlt

/-- Under `Metric.HasNearOptDimensionBound`, the natural packing number at scale
$0 < \varepsilon \le \varepsilon_0$ is at most $C \varepsilon^{-d}$. -/
theorem HasNearOptDimensionBound.toNat_le {f : X → ℝ} {ℓ : X → X → ℝ} {xStar : X}
    {c ε₀ C d ε : ℝ} (h : HasNearOptDimensionBound f ℓ xStar c ε₀ C d)
    (hε0 : 0 < ε) (hε : ε ≤ ε₀) :
    ((semimetricPackingNumber ℓ (nearOptSet f xStar (c * ε)) ε).toNat : ℝ) ≤ C * ε ^ (-d) := by
  have hne := h.ne_top hε0 hε
  have hbound := h.2.2.2.2 hε0 hε
  rw [← ENat.natCast_toNat hne, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.2.1.le (Real.rpow_nonneg hε0.le _))).mp hbound

/-- Increasing the prefactor $C$ preserves `Metric.HasNearOptDimensionBound`. -/
theorem HasNearOptDimensionBound.mono_const {f : X → ℝ} {ℓ : X → X → ℝ} {xStar : X}
    {c ε₀ C C' d : ℝ} (h : HasNearOptDimensionBound f ℓ xStar c ε₀ C d) (hC : C ≤ C') :
    HasNearOptDimensionBound f ℓ xStar c ε₀ C' d := by
  refine ⟨h.1, h.2.1.trans_le hC, h.2.2.1, h.2.2.2.1, fun ε hε0 hε ↦ (h.2.2.2.2 hε0 hε).trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hε0.le _))

/-- Increasing the exponent $d$ preserves `Metric.HasNearOptDimensionBound` up to rescaling the
prefactor $C$ to $C \varepsilon_0^{d' - d}$. -/
theorem HasNearOptDimensionBound.mono_dim {f : X → ℝ} {ℓ : X → X → ℝ} {xStar : X}
    {c ε₀ C d d' : ℝ} (h : HasNearOptDimensionBound f ℓ xStar c ε₀ C d) (hd : d ≤ d') :
    ∃ C' > (0 : ℝ), HasNearOptDimensionBound f ℓ xStar c ε₀ C' d' := by
  refine ⟨C * ε₀ ^ (d' - d), mul_pos h.2.1 (Real.rpow_pos_of_pos h.2.2.2.1 _),
    h.1.trans hd, mul_pos h.2.1 (Real.rpow_pos_of_pos h.2.2.2.1 _), h.2.2.1, h.2.2.2.1, ?_⟩
  intro ε hε0 hε
  have hrpow_le : ε ^ (d' - d) ≤ ε₀ ^ (d' - d) :=
    Real.rpow_le_rpow hε0.le hε (sub_nonneg.mpr hd)
  have hmul : C * ε ^ (-d) ≤ C * ε₀ ^ (d' - d) * ε ^ (-d') := by
    have hsplit : ε ^ (-d) = ε ^ (d' - d) * ε ^ (-d') := by
      rw [← Real.rpow_add hε0]
      congr 1
      ring
    rw [hsplit]
    calc
      C * (ε ^ (d' - d) * ε ^ (-d')) = C * ε ^ (d' - d) * ε ^ (-d') := by ring
      _ ≤ C * ε₀ ^ (d' - d) * ε ^ (-d') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le h.2.1.le)
            (Real.rpow_nonneg hε0.le _)
  exact (h.2.2.2.2 hε0 hε).trans (ENNReal.ofReal_le_ofReal hmul)

/-- The near-optimality dimension $\dim_{\mathrm{near}}(f, \ell, x^\star; c, \varepsilon_0)$ in
$[0, \infty]$, defined as the infimum of exponents $d \in \mathbb{R}_{\ge 0}$ admitting a positive
prefactor $C > 0$ with `Metric.HasNearOptDimensionBound f ℓ xStar c ε₀ C d`. -/
noncomputable def nearOptDim (f : X → ℝ) (ℓ : X → X → ℝ) (xStar : X) (c ε₀ : ℝ) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : ∃ C > (0 : ℝ), HasNearOptDimensionBound f ℓ xStar c ε₀ C d), (d : ℝ≥0∞)

/-- Definitional unfolding of `Metric.nearOptDim`. -/
theorem nearOptDim_def (f : X → ℝ) (ℓ : X → X → ℝ) (xStar : X) (c ε₀ : ℝ) :
    nearOptDim f ℓ xStar c ε₀ =
      ⨅ (d : ℝ≥0) (_ : ∃ C > (0 : ℝ), HasNearOptDimensionBound f ℓ xStar c ε₀ C d),
        (d : ℝ≥0∞) :=
  rfl

/-- Any `Metric.HasNearOptDimensionBound` with exponent $d$ bounds `Metric.nearOptDim` above by
`ENNReal.ofReal d`. -/
theorem nearOptDim_le_of_hasNearOptDimensionBound {f : X → ℝ} {ℓ : X → X → ℝ} {xStar : X}
    {c ε₀ C d : ℝ} (h : HasNearOptDimensionBound f ℓ xStar c ε₀ C d) :
    nearOptDim f ℓ xStar c ε₀ ≤ ENNReal.ofReal d := by
  let d₀ : ℝ≥0 := ⟨d, h.1⟩
  have hle : nearOptDim f ℓ xStar c ε₀ ≤ (d₀ : ℝ≥0∞) := iInf₂_le d₀ ⟨C, h.2.1, h⟩
  exact hle.trans_eq (ENNReal.ofReal_eq_coe_nnreal h.1).symm

/-- If `Metric.nearOptDim f ℓ xStar c ε₀ < t`, there exist $d \in \mathbb{R}_{\ge 0}$ with
$(d : \mathbb{R}_{\ge 0\infty}) < t$ and $C > 0$ witnessing `Metric.HasNearOptDimensionBound`. -/
theorem exists_hasNearOptDimensionBound_of_nearOptDim_lt {f : X → ℝ} {ℓ : X → X → ℝ}
    {xStar : X} {c ε₀ : ℝ} {t : ℝ≥0∞} (ht : nearOptDim f ℓ xStar c ε₀ < t) :
    ∃ d : ℝ≥0, (d : ℝ≥0∞) < t ∧ ∃ C > (0 : ℝ), HasNearOptDimensionBound f ℓ xStar c ε₀ C d := by
  simp only [nearOptDim, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨d, hCd, hdt⟩
  exact ⟨d, hdt, hCd⟩

end NearOptDimension

/-! ### Attained and Non-Attained Dimension-Zero Witnesses on `[0, 1]` -/

section Witnesses

private lemma hasNearOptDimensionBound_of_forall_card_le {X : Type*} {f : X → ℝ}
    {ℓ : X → X → ℝ} {xStar : X} {c ε₀ C d : ℝ} (hd : 0 ≤ d) (hC : 0 < C) (hc : 0 < c)
    (hε₀ : 0 < ε₀)
    (hcard : ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
      ∀ s : Finset X, IsSemimetricBallPacking ℓ (nearOptSet f xStar (c * ε)) ε s →
        (s.card : ℝ) ≤ C * ε ^ (-d)) :
    HasNearOptDimensionBound f ℓ xStar c ε₀ C d := by
  refine ⟨hd, hC, hc, hε₀, fun ε hε0 hε ↦ ?_⟩
  have hR : 0 ≤ C * ε ^ (-d) := mul_nonneg hC.le (Real.rpow_nonneg hε0.le _)
  have hfloor : ∀ s : Finset X,
      IsSemimetricBallPacking ℓ (nearOptSet f xStar (c * ε)) ε s →
        s.card ≤ Nat.floor (C * ε ^ (-d)) :=
    fun s hs ↦ (Nat.le_floor_iff hR).mpr (hcard hε0 hε s hs)
  have hpack := ENat.toENNReal_mono (semimetricPackingNumber_le_of_forall_card_le hfloor)
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at hpack
  exact hpack.trans (ENNReal.ofReal_le_ofReal (Nat.floor_le hR))

private lemma card_le_of_isSemimetricBallPacking_Icc {s : Finset (Icc (0 : ℝ) 1)}
    {U : Set (Icc (0 : ℝ) 1)} {ε a b : ℝ} (hε : 0 < ε) (hab : a ≤ b)
    (hs : IsSemimetricBallPacking dist U ε s) (hU : ∀ x ∈ U, x.val ∈ Icc a b) :
    (s.card : ℝ) ≤ (b - a) / (2 * ε) + 1 := by
  by_cases hne : s.Nonempty
  · let t : Finset ℝ := s.image Subtype.val
    have ht_card : t.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    let e : Fin s.card ↪o ℝ := t.orderEmbOfFin ht_card
    have hstep : ∀ i j : Fin s.card, i < j → 2 * ε ≤ e j - e i := by
      intro i j hij
      have hlt : e i < e j := e.strictMono hij
      obtain ⟨x, hxs, hxi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem t ht_card i)
      obtain ⟨y, hys, hyj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem t ht_card j)
      have hxy_lt : x.val < y.val := by simpa only [hxi, hyj] using hlt
      have hdisj := hs.2 hxs hys (fun h ↦ hxy_lt.ne (congrArg Subtype.val h))
      by_contra hlt_sep
      push Not at hlt_sep
      let mid : ℝ := (x.val + y.val) / 2
      have hmid_mem : mid ∈ Icc (0 : ℝ) 1 := by
        dsimp only [mid]
        exact ⟨by linarith [x.property.1, y.property.1], by linarith [x.property.2, y.property.2]⟩
      let m : Icc (0 : ℝ) 1 := ⟨mid, hmid_mem⟩
      have hdx : dist x m < ε := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hsub : x.val - mid = -(y.val - x.val) / 2 := by dsimp [mid]; ring
        rw [hsub, abs_div, abs_neg, abs_of_pos (sub_pos.mpr hxy_lt), abs_of_pos zero_lt_two]
        linarith [hxi, hyj]
      have hdy : dist y m < ε := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hsub : y.val - mid = (y.val - x.val) / 2 := by dsimp [mid]; ring
        rw [hsub, abs_div, abs_of_pos (sub_pos.mpr hxy_lt), abs_of_pos zero_lt_two]
        linarith [hxi, hyj]
      exact Set.disjoint_left.mp hdisj (mem_semimetricBall.mpr hdx) (mem_semimetricBall.mpr hdy)
    have hind : ∀ i : ℕ, (hi : i < s.card) →
        e ⟨0, hne.card_pos⟩ + (i : ℝ) * (2 * ε) ≤ e ⟨i, hi⟩ := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have hi_lt : i < s.card := Nat.lt_of_succ_lt hi
        have hle := ih hi_lt
        have hgap := hstep ⟨i, hi_lt⟩ ⟨i + 1, hi⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
        push_cast
        linarith
    have hk_pos : 0 < s.card := hne.card_pos
    have hlast := hind (s.card - 1) (Nat.sub_lt hk_pos Nat.one_pos)
    obtain ⟨x₀, hx₀s, hx₀eq⟩ :=
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem t ht_card ⟨0, hk_pos⟩)
    obtain ⟨x₁, hx₁s, hx₁eq⟩ :=
      Finset.mem_image.mp
        (Finset.orderEmbOfFin_mem t ht_card ⟨s.card - 1, Nat.sub_lt hk_pos Nat.one_pos⟩)
    have ha_le : a ≤ e ⟨0, hk_pos⟩ := hx₀eq ▸ (hU x₀ (hs.1 x₀ hx₀s).1).1
    have hle_b : e ⟨s.card - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ ≤ b :=
      hx₁eq ▸ (hU x₁ (hs.1 x₁ hx₁s).1).2
    have hcast : ((s.card - 1 : ℕ) : ℝ) = (s.card : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hk_pos), Nat.cast_one]
    rw [hcast] at hlast
    have hdiv_le : (s.card : ℝ) - 1 ≤ (b - a) / (2 * ε) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith [div_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ 2 * ε)]

/-- Positive witness of attained dimension zero on $[0, 1]$: the $1$-Lipschitz $[0, 1]$-valued tent
payoff $f(x) = 1 - |x - 1 / 2|$ maximized at $x^\star = 1 / 2$ satisfies
`Metric.HasNearOptDimensionBound f dist xStar c ε₀ (c + 1) 0` and
`Metric.nearOptDim f dist xStar c ε₀ = 0` for all $c, \varepsilon_0 > 0$. -/
theorem exists_nearOptDim_zero_attained_Icc :
    ∃ (f : Icc (0 : ℝ) 1 → ℝ) (xStar : Icc (0 : ℝ) 1),
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x y, |f x - f y| ≤ dist x y) ∧
      (∀ x, f x ≤ f xStar) ∧
      ∀ ⦃c ε₀ : ℝ⦄, 0 < c → 0 < ε₀ →
        HasNearOptDimensionBound f dist xStar c ε₀ (c + 1) 0 ∧
          nearOptDim f dist xStar c ε₀ = 0 := by
  let f : Icc (0 : ℝ) 1 → ℝ := fun x ↦ 1 - |x.val - 1 / 2|
  let xStar : Icc (0 : ℝ) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨f, xStar, ?_, ?_, ?_, ?_⟩
  · intro x
    have habs : |x.val - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith [abs_nonneg (x.val - 1 / 2)]⟩
  · intro x y
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [f]
    have hsub : (1 - |x.val - 1 / 2|) - (1 - |y.val - 1 / 2|) = |y.val - 1 / 2| - |x.val -
        1 / 2| := by ring
    rw [hsub, abs_sub_comm]
    calc
      abs (|x.val - 1 / 2| - |y.val - 1 / 2|) ≤ |(x.val - 1 / 2) - (y.val - 1 / 2)| :=
        abs_abs_sub_abs_le_abs_sub _ _
      _ = |x.val - y.val| := by ring_nf
  · intro x
    have hxStar : f xStar = 1 := by simp [f, xStar]
    rw [hxStar]
    dsimp [f]
    linarith [abs_nonneg (x.val - 1 / 2)]
  · intro c ε₀ hc hε₀
    have hbound : HasNearOptDimensionBound f dist xStar c ε₀ (c + 1) 0 := by
      refine hasNearOptDimensionBound_of_forall_card_le le_rfl (by linarith) hc hε₀ ?_
      intro ε hε0 _ s hs
      have hU : ∀ x ∈ nearOptSet f xStar (c * ε),
          x.val ∈ Icc (1 / 2 - c * ε) (1 / 2 + c * ε) := by
        intro x hx
        have hxStar : f xStar = 1 := by simp [f, xStar]
        rw [mem_nearOptSet, hxStar] at hx
        dsimp [f] at hx
        have habs : |x.val - 1 / 2| ≤ c * ε := by linarith
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith⟩
      have hcard := card_le_of_isSemimetricBallPacking_Icc hε0
        (by linarith [mul_pos hc hε0]) hs hU
      have hrhs : (1 / 2 + c * ε - (1 / 2 - c * ε)) / (2 * ε) + 1 = c + 1 := by
        field_simp [hε0.ne']
        ring
      rw [hrhs] at hcard
      simpa only [neg_zero, Real.rpow_zero, mul_one] using hcard
    refine ⟨hbound, le_antisymm ?_ zero_le⟩
    simpa only [ENNReal.ofReal_zero] using nearOptDim_le_of_hasNearOptDimensionBound hbound

/-- Explicit $1$-Lipschitz payoff on $[0, 1]$ defined by $f(0) = 1$ and
$f(x) = 1 - \frac{x}{2 + \log(1 + 1 / x)}$ for $x \in (0, 1]$, attaining its maximum at
$x^\star = 0$ with vanishing near-optimality dimension that is not attained at $d = 0$. -/
noncomputable def nonOptLogPayoff (x : Icc (0 : ℝ) 1) : ℝ :=
  if x.val = 0 then 1 else 1 - x.val / (2 + Real.log (1 + 1 / x.val))

/-- Definitional unfolding of `Metric.nonOptLogPayoff`. -/
theorem nonOptLogPayoff_def (x : Icc (0 : ℝ) 1) :
    nonOptLogPayoff x =
      if x.val = 0 then 1 else 1 - x.val / (2 + Real.log (1 + 1 / x.val)) :=
  rfl

private noncomputable def nonOptLogAux (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t / (2 + Real.log (1 + 1 / t))

private lemma nonOptLogPayoff_eq_one_sub_aux (x : Icc (0 : ℝ) 1) :
    nonOptLogPayoff x = 1 - nonOptLogAux x.val := by
  by_cases hx : x.val = 0
  · simp [nonOptLogPayoff, nonOptLogAux, hx]
  · have hx_pos : 0 < x.val := lt_of_le_of_ne x.property.1 (Ne.symm hx)
    simp [nonOptLogPayoff, nonOptLogAux, hx, hx_pos.not_ge]

private lemma two_lt_two_add_log {t : ℝ} (ht : 0 < t) :
    2 < 2 + Real.log (1 + 1 / t) := by
  have hlog : 0 < Real.log (1 + 1 / t) := Real.log_pos (by linarith [one_div_pos.mpr ht])
  linarith

private lemma nonOptLogAux_nonneg (t : ℝ) : 0 ≤ nonOptLogAux t := by
  dsimp only [nonOptLogAux]
  split_ifs with ht
  · exact le_rfl
  · have ht_pos : 0 < t := lt_of_not_ge ht
    exact div_nonneg ht_pos.le (by linarith [two_lt_two_add_log ht_pos])

private lemma nonOptLogAux_le_half_mul {t : ℝ} (ht : 0 ≤ t) : nonOptLogAux t ≤ t / 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [nonOptLogAux]
  · simp only [nonOptLogAux, ht_pos.not_ge, ↓reduceIte]
    exact div_le_div_of_nonneg_left ht_pos.le zero_lt_two (two_lt_two_add_log ht_pos).le

private lemma nonOptLogAux_mono_and_lip {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ nonOptLogAux y - nonOptLogAux x ∧ nonOptLogAux y - nonOptLogAux x ≤ y - x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [nonOptLogAux, le_rfl, ↓reduceIte, sub_zero]
    exact ⟨nonOptLogAux_nonneg y, (nonOptLogAux_le_half_mul hxy).trans (by linarith)⟩
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    let Lx : ℝ := 2 + Real.log (1 + 1 / x)
    let Ly : ℝ := 2 + Real.log (1 + 1 / y)
    have hLx2 : 2 < Lx := two_lt_two_add_log hx_pos
    have hLy2 : 2 < Ly := two_lt_two_add_log hy_pos
    have hLx_pos : 0 < Lx := by linarith
    have hLy_pos : 0 < Ly := by linarith
    have hLy_le_Lx : Ly ≤ Lx := by
      have hinv : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx_pos hxy
      have hpos_y : 0 < 1 + 1 / y := by positivity
      have hlog_le := Real.log_le_log hpos_y (by linarith : 1 + 1 / y ≤ 1 + 1 / x)
      dsimp only [Lx, Ly]
      linarith
    have hx_eq : nonOptLogAux x = x / Lx := by simp [nonOptLogAux, hx_pos.not_ge, Lx]
    have hy_eq : nonOptLogAux y = y / Ly := by simp [nonOptLogAux, hy_pos.not_ge, Ly]
    rw [hx_eq, hy_eq]
    refine ⟨?_, ?_⟩
    · have h1 : x / Lx ≤ y / Lx := div_le_div_of_nonneg_right hxy hLx_pos.le
      have h2 : y / Lx ≤ y / Ly := div_le_div_of_nonneg_left hy_pos.le hLy_pos hLy_le_Lx
      linarith
    · have hsplit : y / Ly - x / Lx = (y - x) / Ly + x * (Lx - Ly) / (Lx * Ly) := by
        field_simp [hLx_pos.ne', hLy_pos.ne']
        ring
      have hlog_diff : Lx - Ly ≤ (y - x) / x := by
        have hpos_x : 0 < 1 + 1 / x := by positivity
        have hpos_y : 0 < 1 + 1 / y := by positivity
        have hlog_eq : Lx - Ly = Real.log ((1 + 1 / x) / (1 + 1 / y)) := by
          dsimp only [Lx, Ly]
          rw [Real.log_div hpos_x.ne' hpos_y.ne']
          ring
        have hlog_le := Real.log_le_sub_one_of_pos (div_pos hpos_x hpos_y)
        have hid : (1 + 1 / x) / (1 + 1 / y) - 1 = (y - x) / (x * (y + 1)) := by
          field_simp [hx_pos.ne', hy_pos.ne']
          ring
        have hdiv_le : (y - x) / (x * (y + 1)) ≤ (y - x) / x :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hx_pos (by nlinarith)
        linarith
      have hterm1 : (y - x) / Ly ≤ (y - x) / 2 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) zero_lt_two hLy2.le
      have hmul_le : x * (Lx - Ly) ≤ y - x := by
        have hle := mul_le_mul_of_nonneg_left hlog_diff hx_pos.le
        rwa [mul_div_cancel₀ _ hx_pos.ne'] at hle
      have hterm2 : x * (Lx - Ly) / (Lx * Ly) ≤ (y - x) / 4 := by
        have hLxLy : 4 ≤ Lx * Ly := by nlinarith
        calc
          x * (Lx - Ly) / (Lx * Ly) ≤ (y - x) / (Lx * Ly) :=
            div_le_div_of_nonneg_right hmul_le (by positivity)
          _ ≤ (y - x) / 4 := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (by norm_num) hLxLy
      linarith

/-- Value of `Metric.nonOptLogPayoff` at $0$. -/
theorem nonOptLogPayoff_zero :
    nonOptLogPayoff ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 1 := by
  simp [nonOptLogPayoff]

/-- `Metric.nonOptLogPayoff` takes values in $[0, 1]$. -/
theorem nonOptLogPayoff_mem_Icc (x : Icc (0 : ℝ) 1) :
    nonOptLogPayoff x ∈ Icc (0 : ℝ) 1 := by
  rw [nonOptLogPayoff_eq_one_sub_aux]
  have h1 : 0 ≤ nonOptLogAux x.val := nonOptLogAux_nonneg x.val
  have h2 : nonOptLogAux x.val ≤ x.val / 2 := nonOptLogAux_le_half_mul x.property.1
  exact ⟨by linarith [x.property.2], by linarith⟩

/-- `Metric.nonOptLogPayoff` is $1$-Lipschitz on $[0, 1]$. -/
theorem abs_nonOptLogPayoff_sub_le (x y : Icc (0 : ℝ) 1) :
    |nonOptLogPayoff x - nonOptLogPayoff y| ≤ dist x y := by
  rw [nonOptLogPayoff_eq_one_sub_aux, nonOptLogPayoff_eq_one_sub_aux, Subtype.dist_eq, Real.dist_eq]
  have hsub :
      (1 - nonOptLogAux x.val) - (1 - nonOptLogAux y.val) =
          nonOptLogAux y.val - nonOptLogAux x.val := by
    ring
  rw [hsub]
  rcases le_total x.val y.val with hxy | hyx
  · obtain ⟨h0, hle⟩ := nonOptLogAux_mono_and_lip x.property.1 hxy
    rw [abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle
  · obtain ⟨h0, hle⟩ := nonOptLogAux_mono_and_lip y.property.1 hyx
    rw [abs_sub_comm, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle

/-- The near-optimality dimension of `Metric.nonOptLogPayoff` at $x^\star = 0$ is $0$ for every
$c, \varepsilon_0 > 0$. -/
theorem nearOptDim_nonOptLogPayoff_eq_zero {c ε₀ : ℝ} (hc : 0 < c) (hε₀ : 0 < ε₀) :
    nearOptDim nonOptLogPayoff dist ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ c ε₀ = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun d hd _ ↦ ?_) zero_le
  have hd_pos : (0 : ℝ) < d := NNReal.coe_pos.mpr hd
  let M : ℝ := 2 + 2 ^ (d : ℝ) / (d : ℝ)
  have hM_pos : 0 < M := by positivity
  let d₁ : ℝ := (d : ℝ) / (1 + (d : ℝ))
  have hd₁_nonneg : 0 ≤ d₁ := by positivity
  have hd₁_le : d₁ ≤ (d : ℝ) := div_le_self hd_pos.le (by linarith)
  let K : ℝ := (M * c) ^ (1 / (1 + (d : ℝ)))
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (mul_pos hM_pos hc) _
  let C₁ : ℝ := K / 2 + ε₀ ^ d₁
  have hC₁_pos : 0 < C₁ := by positivity
  have hbound : HasNearOptDimensionBound nonOptLogPayoff dist
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ c ε₀ C₁ d₁ := by
    refine hasNearOptDimensionBound_of_forall_card_le hd₁_nonneg hC₁_pos hc hε₀ ?_
    intro ε hε0 hε s hs
    have hU : ∀ x ∈ nearOptSet nonOptLogPayoff ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (c * ε),
        x.val ∈ Icc 0 (K * ε ^ (1 / (1 + (d : ℝ)))) := by
      intro x hx
      refine ⟨x.property.1, ?_⟩
      rcases eq_or_lt_of_le x.property.1 with hx0 | hx_pos
      · rw [← hx0]
        exact mul_nonneg hK_pos.le (Real.rpow_nonneg hε0.le _)
      · have hx_mem : x.val / (2 + Real.log (1 + 1 / x.val)) ≤ c * ε := by
          rw [mem_nearOptSet, nonOptLogPayoff_zero] at hx
          simp only [nonOptLogPayoff, hx_pos.ne', ↓reduceIte] at hx
          linarith
        have hlog_le : 2 + Real.log (1 + 1 / x.val) ≤ M * x.val ^ (-(d : ℝ)) := by
          have h1_le : 1 ≤ 1 / x.val := one_le_one_div hx_pos x.property.2
          have h1 : 1 + 1 / x.val ≤ 2 / x.val := by
            rw [show (2 : ℝ) / x.val = 1 / x.val + 1 / x.val by ring]
            linarith
          have hlog1 : Real.log (1 + 1 / x.val) ≤ Real.log (2 / x.val) :=
            Real.log_le_log (by positivity) h1
          have h2div_pos : 0 < 2 / x.val := by positivity
          have hpow_log : Real.log (2 / x.val) = (d : ℝ)⁻¹ * Real.log ((2 / x.val) ^ (d : ℝ)) := by
            rw [Real.log_rpow h2div_pos, inv_mul_cancel_left₀ hd_pos.ne']
          have hlog_pow_le : Real.log ((2 / x.val) ^ (d : ℝ)) ≤ (2 / x.val) ^ (d : ℝ) :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2div_pos _)).trans (by linarith)
          have hpow_eq : (2 / x.val) ^ (d : ℝ) = 2 ^ (d : ℝ) * x.val ^ (-(d : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr hx_pos.le),
              Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le]
          have hlog_bound :
              Real.log (1 + 1 / x.val) ≤ (2 ^ (d : ℝ) / (d : ℝ)) * x.val ^ (-(d : ℝ)) := by
            calc
              Real.log (1 + 1 / x.val) ≤ Real.log (2 / x.val) := hlog1
              _ = (d : ℝ)⁻¹ * Real.log ((2 / x.val) ^ (d : ℝ)) := hpow_log
              _ ≤ (d : ℝ)⁻¹ * (2 / x.val) ^ (d : ℝ) :=
                  mul_le_mul_of_nonneg_left hlog_pow_le (inv_nonneg.mpr hd_pos.le)
              _ = (2 ^ (d : ℝ) / (d : ℝ)) * x.val ^ (-(d : ℝ)) := by rw [hpow_eq]; ring
          have hxd_le_one : x.val ^ (d : ℝ) ≤ 1 := Real.rpow_le_one hx_pos.le x.property.2 hd_pos.le
          have h1_le_neg : 1 ≤ x.val ^ (-(d : ℝ)) := by
            rw [Real.rpow_neg hx_pos.le]
            exact (one_le_inv₀ (Real.rpow_pos_of_pos hx_pos _)).mpr hxd_le_one
          calc
            2 + Real.log (1 + 1 / x.val) ≤ 2 * x.val ^ (-(d : ℝ)) +
                (2 ^ (d : ℝ) / (d : ℝ)) * x.val ^ (-(d : ℝ)) := by linarith
            _ = M * x.val ^ (-(d : ℝ)) := by dsimp [M]; ring
        have hpos_L : 0 < 2 + Real.log (1 + 1 / x.val) := by linarith [two_lt_two_add_log hx_pos]
        have hx_le : x.val ≤ c * ε * (M * x.val ^ (-(d : ℝ))) :=
          ((div_le_iff₀ hpos_L).mp hx_mem).trans
            (mul_le_mul_of_nonneg_left hlog_le (mul_pos hc hε0).le)
        have hpow_mul : x.val ^ (1 + (d : ℝ)) ≤ M * c * ε := by
          have hxd_pos : 0 < x.val ^ (d : ℝ) := Real.rpow_pos_of_pos hx_pos _
          have hmul := mul_le_mul_of_nonneg_right hx_le hxd_pos.le
          have hleft : x.val * x.val ^ (d : ℝ) = x.val ^ (1 + (d : ℝ)) := by
            rw [Real.rpow_add hx_pos, Real.rpow_one]
          have hright : c * ε * (M * x.val ^ (-(d : ℝ))) * x.val ^ (d : ℝ) = M * c * ε := by
            have hcancel : x.val ^ (-(d : ℝ)) * x.val ^ (d : ℝ) = 1 := by
              rw [Real.rpow_neg hx_pos.le, inv_mul_cancel₀ hxd_pos.ne']
            calc
              c * ε * (M * x.val ^ (-(d : ℝ))) * x.val ^ (d : ℝ)
                = M * c * ε * (x.val ^ (-(d : ℝ)) * x.val ^ (d : ℝ)) := by ring
              _ = M * c * ε := by rw [hcancel, mul_one]
          rwa [hleft, hright] at hmul
        have h1d_pos : 0 < 1 + (d : ℝ) := by linarith
        have hrpow_x := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hpow_mul
          (one_div_nonneg.mpr h1d_pos.le)
        have hleft_id : (x.val ^ (1 + (d : ℝ))) ^ (1 / (1 + (d : ℝ))) = x.val := by
          rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel h1d_pos.ne', Real.rpow_one]
        have hright_eq : (M * c * ε) ^ (1 / (1 + (d : ℝ))) = K * ε ^ (1 / (1 + (d : ℝ))) := by
          rw [Real.mul_rpow (mul_pos hM_pos hc).le hε0.le]
        rwa [hleft_id, hright_eq] at hrpow_x
    have hcard := card_le_of_isSemimetricBallPacking_Icc hε0
      (mul_nonneg hK_pos.le (Real.rpow_nonneg hε0.le _)) hs hU
    have hexp_split : ε ^ (1 / (1 + (d : ℝ))) / ε = ε ^ (-d₁) := by
      have h1d_ne : 1 + (d : ℝ) ≠ 0 := by linarith
      nth_rw 2 [← Real.rpow_one ε]
      rw [← Real.rpow_sub hε0]
      congr 1
      dsimp only [d₁]
      field_simp [h1d_ne]
      ring
    have h1_le : 1 ≤ ε₀ ^ d₁ * ε ^ (-d₁) := by
      have hle_pow : ε ^ d₁ ≤ ε₀ ^ d₁ := Real.rpow_le_rpow hε0.le hε hd₁_nonneg
      have hpos_pow : 0 < ε ^ d₁ := Real.rpow_pos_of_pos hε0 _
      rw [Real.rpow_neg hε0.le, ← div_eq_mul_inv]
      exact (one_le_div hpos_pow).mpr hle_pow
    have hfirst : (K * ε ^ (1 / (1 + (d : ℝ))) - 0) / (2 * ε) = (K / 2) * ε ^ (-d₁) := by
      rw [sub_zero, show (K * ε ^ (1 / (1 + (d : ℝ)))) / (2 * ε) =
        (K / 2) * (ε ^ (1 / (1 + (d : ℝ))) / ε) by ring, hexp_split]
    calc
      (s.card : ℝ) ≤ (K * ε ^ (1 / (1 + (d : ℝ))) - 0) / (2 * ε) + 1 := hcard
      _ = (K / 2) * ε ^ (-d₁) + 1 := by rw [hfirst]
      _ ≤ (K / 2) * ε ^ (-d₁) + ε₀ ^ d₁ * ε ^ (-d₁) := by linarith
      _ = C₁ * ε ^ (-d₁) := by dsimp only [C₁]; ring
  have hle_d₁ := nearOptDim_le_of_hasNearOptDimensionBound hbound
  have hd₁_enn : ENNReal.ofReal d₁ ≤ (d : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hd₁_le
  simpa only [zero_add] using hle_d₁.trans hd₁_enn

/-- The infimal near-optimality dimension $0$ of `Metric.nonOptLogPayoff` at $x^\star = 0$ is not
attained at exponent $d = 0$ for any $c, \varepsilon_0 > 0$. -/
theorem not_exists_hasNearOptDimensionBound_zero_nonOptLogPayoff {c ε₀ : ℝ}
    (hc : 0 < c) (hε₀ : 0 < ε₀) :
    ¬ ∃ C > (0 : ℝ), HasNearOptDimensionBound nonOptLogPayoff dist
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ c ε₀ C 0 := by
  rintro ⟨C, _, hbound⟩
  let n : ℕ := Nat.floor C + 1
  have hn_gt : C < (n : ℝ) := by
    dsimp only [n]
    push_cast
    exact Nat.lt_floor_add_one C
  let ε : ℝ := min ε₀ (min (1 / (2 * (n : ℝ))) (1 / (2 * (n : ℝ) * Real.exp (2 * (n : ℝ) / c))))
  have hε_pos : 0 < ε := by
    refine lt_min hε₀ (lt_min (one_div_pos.mpr ?_) (one_div_pos.mpr ?_))
    · positivity
    · exact mul_pos (by positivity) (Real.exp_pos _)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have h2nε_le_one : 2 * (n : ℝ) * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (2 * (n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ))
    rwa [mul_one_div_cancel (by positivity)] at hmul
  have hexp_le : Real.exp (2 * (n : ℝ) / c) ≤ 1 / (2 * (n : ℝ) * ε) := by
    have h1 : ε ≤ 1 / (2 * (n : ℝ) * Real.exp (2 * (n : ℝ) / c)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 2 * (n : ℝ) * Real.exp (2 * (n : ℝ) / c))
    rw [mul_one_div_cancel (by positivity)] at hmul
    linarith
  let b : ℝ := 2 * (n : ℝ) * ε
  have hb_pos : 0 < b := by positivity
  have hlog_ge : 2 * (n : ℝ) / c ≤ 2 + Real.log (1 + 1 / b) := by
    have hlt_exp : Real.exp (2 * (n : ℝ) / c) < 1 + 1 / b := by
      dsimp only [b]
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt_exp
    rw [Real.log_exp] at hlog
    linarith
  have haux_b : nonOptLogAux b ≤ c * ε := by
    simp only [nonOptLogAux, hb_pos.not_ge, ↓reduceIte]
    have hdenom_pos : 0 < 2 + Real.log (1 + 1 / b) := by linarith [two_lt_two_add_log hb_pos]
    rw [div_le_iff₀ hdenom_pos]
    calc
      b = c * ε * (2 * (n : ℝ) / c) := by dsimp [b]; field_simp [hc.ne']
      _ ≤ c * ε * (2 + Real.log (1 + 1 / b)) :=
          mul_le_mul_of_nonneg_left hlog_ge (mul_pos hc hε_pos).le
  let pt : Fin n → Icc (0 : ℝ) 1 := fun k ↦
    ⟨(2 * (k : ℝ) + 1) * ε, ⟨by positivity, by
      have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      have hle_b : (2 * (k : ℝ) + 1) * ε ≤ b := by dsimp only [b]; nlinarith
      exact hle_b.trans h2nε_le_one⟩⟩
  have hpt_inj : Function.Injective pt := by
    intro j k hjk
    have hval : ((2 * (j : ℝ) + 1) * ε) = (2 * (k : ℝ) + 1) * ε := congrArg Subtype.val hjk
    have hjk_real : (j : ℝ) = (k : ℝ) := by
      have h1 := mul_right_cancel₀ hε_pos.ne' hval
      linarith
    exact Fin.ext (by exact_mod_cast hjk_real)
  let s : Finset (Icc (0 : ℝ) 1) := Finset.univ.image pt
  have hs_pack : IsSemimetricBallPacking dist
      (nearOptSet nonOptLogPayoff ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (c * ε)) ε s := by
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      have hball_sub : semimetricBall dist (pt k) ε ⊆
          nearOptSet nonOptLogPayoff ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (c * ε) := by
        intro y hy
        rw [mem_semimetricBall, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
        have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
        have hy_le_b : y.val ≤ b := by
          have hy_lt : y.val < (pt k).val + ε := by linarith [hy.2]
          dsimp only [pt, b] at hy_lt ⊢
          nlinarith
        have hy_aux : nonOptLogAux y.val ≤ nonOptLogAux b :=
          sub_nonneg.mp (nonOptLogAux_mono_and_lip y.property.1 hy_le_b).1
        rw [mem_nearOptSet, nonOptLogPayoff_zero, nonOptLogPayoff_eq_one_sub_aux]
        linarith
      exact ⟨hball_sub ((Metric.isSemimetric_dist (Icc (0 : ℝ) 1)).self_mem_semimetricBall hε_pos),
        hball_sub⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      have hjk_ne : j ≠ k := fun h ↦ hne (congrArg pt h)
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro z hzj hzk
      rw [mem_semimetricBall, Subtype.dist_eq, Real.dist_eq] at hzj hzk
      have htri : |(pt j).val - (pt k).val| < 2 * ε := by
        calc
          |(pt j).val - (pt k).val| = |((pt j).val - z.val) + (z.val - (pt k).val)| := by ring_nf
          _ ≤ |(pt j).val - z.val| + |z.val - (pt k).val| := abs_add_le _ _
          _ < ε + ε := by rw [abs_sub_comm z.val (pt k).val]; linarith
          _ = 2 * ε := by ring
      have hsep : 2 * ε ≤ |(pt j).val - (pt k).val| := by
        have hdiff : (pt j).val - (pt k).val = 2 * ((j : ℝ) - (k : ℝ)) * ε := by
          dsimp only [pt]; ring
        rw [hdiff, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hε_pos]
        have hjk_abs : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
          rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
          · have hreal : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have hreal : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            rw [abs_of_pos (by linarith)]; linarith
        nlinarith
      linarith
  have hcard_le : (s.card : ℝ) ≤ C := by
    have h1 : (s.card : ℕ∞) ≤
        semimetricPackingNumber dist
          (nearOptSet nonOptLogPayoff ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (c * ε)) ε :=
      hs_pack.card_le_semimetricPackingNumber
    have h2 := ENat.toNat_le_of_le_natCast
      (h1.trans_eq (ENat.natCast_toNat (hbound.ne_top hε_pos hε_le)).symm)
    have h3 : (s.card : ℝ) ≤
        ((semimetricPackingNumber dist
          (nearOptSet nonOptLogPayoff ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
            (c * ε)) ε).toNat : ℝ) := by
      exact_mod_cast h2
    have h4 := hbound.toNat_le hε_pos hε_le
    simp only [neg_zero, Real.rpow_zero, mul_one] at h4
    exact h3.trans h4
  have hs_card : s.card = n := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  rw [hs_card] at hcard_le
  linarith

end Witnesses

end Metric

end
