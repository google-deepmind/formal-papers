module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Paracontracting Operators and Unions of Nonexpansive Maps

This module develops paracontracting operators on pseudometric and normed spaces, upper
semicontinuous finite-set selector maps, finite unions of operators and their common and weak
fixed-point sets, Krasnoselskii--Mann set-valued updates, and uniform strict descent on compact
subsets:

- Paracontracting operators (`IsParacontractingOn`): maps $T : X \to X$ satisfying
  $\mathrm{dist}(z, T(x)) \le \mathrm{dist}(z, x)$ for all $z \in C \cap \mathrm{Fix}(T)$ and
  $x \in C$, and strictly $\mathrm{dist}(z, T(y)) < \mathrm{dist}(z, y)$ whenever
  $y \in C \setminus \mathrm{Fix}(T)$. Includes bridges from Krasnoselskii averages of
  nonexpansive operators in real inner product spaces and from contractions, as well as the
  closedness and uniform ball compactness consequences of bounded compactness.
- Upper semicontinuous finite-set selectors (`IsSelectorUpperSemicontinuousOn`) and set-valued
  unions (`unionOperator`, `commonFixedPointsOn`, `unionFixedPointsOn`, `krasnoselskiiAvgSet`).
- Quantitative uniform strict descent on compact subsets (`exists_pos_dist_le_sub_of_isCompact`)
  together with finite-exceedance to asymptotic-zero helpers
  (`encard_setOf_le_of_forall_card_filter_range_le`, `tendsto_zero_of_forall_pos_encard_le`).
- Positive, negative, and sharpness witnesses separating paracontractions from general
  nonexpansive operators.

## Main declarations

- `IsParacontractingOn`, `isParacontractingOn_def`, `isParacontractingOn_iff`,
  `IsParacontractingOn.dist_le`, `IsParacontractingOn.dist_lt`, `isParacontractingOn_id`,
  `IsParacontractingOn.mono`, `IsParacontractingOn.isQuasiNonexpansiveOn`,
  `IsNonexpansiveOn.isParacontractingOn_krasnoselskiiAvg`,
  `ContractingWith.isParacontractingOn`
- `isClosed_of_forall_isCompact_closedBall_inter`, `isCompact_closedBall_inter_of_forall`
- `IsSelectorUpperSemicontinuousOn`, `isSelectorUpperSemicontinuousOn_def`,
  `isSelectorUpperSemicontinuousOn_iff`, `isSelectorUpperSemicontinuousOn_const`,
  `IsSelectorUpperSemicontinuousOn.eventually_subset`
- `unionOperator`, `unionOperator_def`, `mem_unionOperator_iff`, `unionOperator_eq_image`
- `commonFixedPointsOn`, `commonFixedPointsOn_def`, `mem_commonFixedPointsOn_iff`,
  `commonFixedPointsOn_subset`, `commonFixedPointsOn_eq_iInter_fixedPointsOn`
- `unionFixedPointsOn`, `unionFixedPointsOn_def`, `mem_unionFixedPointsOn_iff`,
  `unionFixedPointsOn_subset`, `commonFixedPointsOn_subset_unionFixedPointsOn`
- `krasnoselskiiAvgSet`, `krasnoselskiiAvgSet_def`, `mem_krasnoselskiiAvgSet_iff`,
  `krasnoselskiiAvgSet_eq_image`, `krasnoselskiiAvgSet_subset_of_convex`,
  `iterate_krasnoselskiiAvgSet_mem`
- `exists_pos_dist_le_sub_of_isCompact`, `encard_setOf_le_of_forall_card_filter_range_le`,
  `tendsto_zero_of_forall_pos_encard_le`
- `isParacontractingOn_half_smul`, `not_isParacontractingOn_neg_univ`,
  `exists_isNonexpansiveOn_and_not_isParacontractingOn`, `not_exists_pos_dist_le_sub_neg_id`

## References

* Alexander J. Zaslavski, *Global Convergence of Algorithms Based on Unions of Nonexpansive
  Maps*, arXiv:2304.09537 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology

section Paracontracting

variable {X : Type*} [PseudoMetricSpace X]

/-- An operator $T : X \to X$ on a pseudometric space is *paracontracting* on $C \subseteq X$
if for every $z \in C \cap \mathrm{Fix}(T)$, every $x \in C$, and every $y \in C \setminus
\mathrm{Fix}(T)$, we have $\mathrm{dist}(z, T(x)) \le \mathrm{dist}(z, x)$ and
$\mathrm{dist}(z, T(y)) < \mathrm{dist}(z, y)$. -/
def IsParacontractingOn (C : Set X) (T : X → X) : Prop :=
  (∀ z ∈ fixedPointsOn C T, ∀ x ∈ C, dist z (T x) ≤ dist z x) ∧
    (∀ z ∈ fixedPointsOn C T, ∀ y ∈ C \ fixedPointsOn C T, dist z (T y) < dist z y)

/-- Definitional equality for `IsParacontractingOn`. -/
theorem isParacontractingOn_def (C : Set X) (T : X → X) :
    IsParacontractingOn C T =
      ((∀ z ∈ fixedPointsOn C T, ∀ x ∈ C, dist z (T x) ≤ dist z x) ∧
        (∀ z ∈ fixedPointsOn C T, ∀ y ∈ C \ fixedPointsOn C T, dist z (T y) < dist z y)) :=
  rfl

/-- Pointwise distance characterization of `IsParacontractingOn`. -/
@[simp, grind =]
theorem isParacontractingOn_iff {C : Set X} {T : X → X} :
    IsParacontractingOn C T ↔
      (∀ z ∈ fixedPointsOn C T, ∀ x ∈ C, dist z (T x) ≤ dist z x) ∧
        (∀ z ∈ fixedPointsOn C T, ∀ y ∈ C \ fixedPointsOn C T, dist z (T y) < dist z y) :=
  Iff.rfl

/-- Nonexpansiveness toward fixed points for a paracontracting operator on $C$. -/
theorem IsParacontractingOn.dist_le {C : Set X} {T : X → X} (hT : IsParacontractingOn C T)
    {z : X} (hz : z ∈ fixedPointsOn C T) {x : X} (hx : x ∈ C) :
    dist z (T x) ≤ dist z x :=
  hT.1 z hz x hx

/-- Strict distance contraction toward fixed points off $\mathrm{Fix}(T)$ for a paracontracting
operator on $C$. -/
theorem IsParacontractingOn.dist_lt {C : Set X} {T : X → X} (hT : IsParacontractingOn C T)
    {z : X} (hz : z ∈ fixedPointsOn C T) {y : X} (hy : y ∈ C \ fixedPointsOn C T) :
    dist z (T y) < dist z y :=
  hT.2 z hz y hy

/-- The identity map is paracontracting on any subset $C \subseteq X$. -/
theorem isParacontractingOn_id (C : Set X) : IsParacontractingOn C (id : X → X) := by
  refine ⟨fun _ _ _ _ ↦ le_rfl, fun z _ y hy ↦ ?_⟩
  exfalso
  exact hy.2 ⟨hy.1, rfl⟩

/-- Paracontractivity is monotone under passing to subsets $C' \subseteq C$. -/
theorem IsParacontractingOn.mono {C C' : Set X} {T : X → X} (hT : IsParacontractingOn C T)
    (hsub : C' ⊆ C) : IsParacontractingOn C' T := by
  refine ⟨fun z hz x hx ↦ hT.dist_le ⟨hsub hz.1, hz.2⟩ (hsub hx), fun z hz y hy ↦ ?_⟩
  refine hT.dist_lt ⟨hsub hz.1, hz.2⟩ ⟨hsub hy.1, fun hyC ↦ hy.2 ⟨hy.1, hyC.2⟩⟩

end Paracontracting

section NormedAndInnerProductBridges

/-- Every paracontracting operator on a subset $C$ of a normed group with a fixed point in $C$
is quasi-nonexpansive on $C$. -/
theorem IsParacontractingOn.isQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {T : E → E} (hT : IsParacontractingOn C T) (hF : (fixedPointsOn C T).Nonempty) :
    IsQuasiNonexpansiveOn C T := by
  refine ⟨hF, fun x hx p hp ↦ ?_⟩
  simpa [dist_eq_norm, norm_sub_rev] using hT.dist_le hp hx

/-- In a real inner product space, every $\alpha$-averaged nonexpansive operator with
$\alpha \in (0, 1)$ is paracontracting on $C$. -/
theorem IsNonexpansiveOn.isParacontractingOn_krasnoselskiiAvg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {N : E → E}
    (hN : IsNonexpansiveOn C N) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    IsParacontractingOn C (_root_.krasnoselskiiAvg t N) := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have hwt : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsq : ∀ z ∈ fixedPointsOn C (_root_.krasnoselskiiAvg t N), ∀ x ∈ C,
      ‖_root_.krasnoselskiiAvg t N x - z‖ ^ 2 ≤
        ‖x - z‖ ^ 2 - t * (1 - t) * ‖x - N x‖ ^ 2 := by
    intro z hz x hx
    have hz_fp : Function.IsFixedPt N z := (isFixedPt_krasnoselskiiAvg_iff ht0).mp hz.2
    have hzC : z ∈ C := hz.1
    rw [norm_krasnoselskiiAvg_sub_fixedPt_sq t x hz_fp]
    have hNx : ‖N x - z‖ ≤ ‖x - z‖ := by simpa [hz_fp.eq] using hN hx hzC
    have hNx_sq : ‖N x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNx 2
    linarith [mul_le_mul_of_nonneg_left hNx_sq ht.1.le]
  refine ⟨fun z hz x hx ↦ ?_, fun z hz y hy ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, norm_sub_rev z (_root_.krasnoselskiiAvg t N x),
      norm_sub_rev z x]
    have h1 := hsq z hz x hx
    have hnonneg : 0 ≤ t * (1 - t) * ‖x - N x‖ ^ 2 := mul_nonneg hwt.le (sq_nonneg _)
    have hle : ‖_root_.krasnoselskiiAvg t N x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by linarith
    have habs := sq_le_sq.mp hle
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  · rw [dist_eq_norm, dist_eq_norm, norm_sub_rev z (_root_.krasnoselskiiAvg t N y),
      norm_sub_rev z y]
    have hne : _root_.krasnoselskiiAvg t N y ≠ y := fun heq ↦ hy.2 ⟨hy.1, heq⟩
    have hNy : N y ≠ y := fun heq ↦
      hne ((isFixedPt_krasnoselskiiAvg_of_isFixedPt heq t).eq)
    have hpos : 0 < ‖y - N y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hNy.symm)
    have h1 := hsq z hz y hy.1
    have hlt : ‖_root_.krasnoselskiiAvg t N y - z‖ ^ 2 < ‖y - z‖ ^ 2 := by
      linarith [mul_pos hwt hpos]
    have habs := sq_lt_sq.mp hlt
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Every strict contraction (`ContractingWith K T`) on a metric space is paracontracting on
every subset $C \subseteq X$. -/
theorem _root_.ContractingWith.isParacontractingOn {X : Type*} [MetricSpace X] {K : NNReal}
    {T : X → X} (hT : ContractingWith K T) (C : Set X) : IsParacontractingOn C T := by
  refine ⟨fun z hz x _ ↦ ?_, fun z hz y hy ↦ ?_⟩
  · have hle := (hT.2.dist_le_mul z x).trans
      (mul_le_of_le_one_left dist_nonneg (NNReal.coe_le_one.mpr hT.1.le))
    rwa [hz.2.eq] at hle
  · have hne_y : T y ≠ y := fun hfp ↦ hy.2 ⟨hy.1, hfp⟩
    have hne_zy : z ≠ y := by
      rintro rfl
      exact hne_y hz.2.eq
    have hlt := (hT.2.dist_le_mul z y).trans_lt
      (mul_lt_of_lt_one_left (dist_pos.mpr hne_zy) (NNReal.coe_lt_one.mpr hT.1))
    rwa [hz.2.eq] at hlt

end NormedAndInnerProductBridges

section BoundedCompactness

/-- If every closed ball $\overline{B}(\theta, R) \cap C$ ($R > 0$) around a point $\theta$ in a
metric space is compact, then $C$ is closed. -/
theorem isClosed_of_forall_isCompact_closedBall_inter {X : Type*} [MetricSpace X] {C : Set X}
    {θ : X} (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C)) : IsClosed C := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  set R : ℝ := dist x θ + 1
  have hR : 0 < R := by positivity
  have hK : IsCompact (Metric.closedBall θ R ∩ C) := hA1 R hR
  have hev : ∀ᶠ n in atTop, u n ∈ Metric.closedBall θ R ∩ C := by
    have hball : ∀ᶠ n in atTop, u n ∈ Metric.ball x 1 :=
      hlim.eventually (Metric.ball_mem_nhds x zero_lt_one)
    refine hball.mono fun n hn ↦ ⟨?_, hu n⟩
    rw [Metric.mem_closedBall]
    calc dist (u n) θ ≤ dist (u n) x + dist x θ := dist_triangle _ _ _
      _ ≤ 1 + dist x θ := add_le_add (Metric.mem_ball.mp hn).le le_rfl
      _ = R := by ring
  exact (hK.isClosed.mem_of_frequently_of_tendsto hev.frequently hlim).2

/-- If $\overline{B}(\theta, R) \cap C$ is compact for every $R > 0$ in a metric space, then
$\overline{B}(x, R) \cap C$ is compact for every center $x \in X$ and radius $R > 0$. -/
theorem isCompact_closedBall_inter_of_forall {X : Type*} [MetricSpace X] {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C)) (x : X) {R : ℝ}
    (hR : 0 < R) : IsCompact (Metric.closedBall x R ∩ C) := by
  have hC : IsClosed C := isClosed_of_forall_isCompact_closedBall_inter hA1
  have hbig : IsCompact (Metric.closedBall θ (R + dist x θ) ∩ C) :=
    hA1 (R + dist x θ) (by positivity)
  refine hbig.of_isClosed_subset (Metric.isClosed_closedBall.inter hC) ?_
  intro y hy
  refine ⟨?_, hy.2⟩
  rw [Metric.mem_closedBall]
  exact (dist_triangle y x θ).trans (add_le_add (Metric.mem_closedBall.mp hy.1) le_rfl)

end BoundedCompactness

section SelectorsAndUnions

/-- A finite-set selector $\phi : X \to \mathcal{P}(\iota)$ is upper semicontinuous on
$C \subseteq X$ if for every $x \in C$ there exists $\delta > 0$ such that
$\phi(y) \subseteq \phi(x)$ for all $y \in \overline{B}(x, \delta) \cap C$. -/
def IsSelectorUpperSemicontinuousOn {X ι : Type*} [PseudoMetricSpace X] (C : Set X)
    (φ : X → Finset ι) : Prop :=
  ∀ x ∈ C, ∃ δ > 0, ∀ y ∈ Metric.closedBall x δ ∩ C, φ y ⊆ φ x

/-- Definitional equality for `IsSelectorUpperSemicontinuousOn`. -/
theorem isSelectorUpperSemicontinuousOn_def {X ι : Type*} [PseudoMetricSpace X] (C : Set X)
    (φ : X → Finset ι) :
    IsSelectorUpperSemicontinuousOn C φ =
      (∀ x ∈ C, ∃ δ > 0, ∀ y ∈ Metric.closedBall x δ ∩ C, φ y ⊆ φ x) :=
  rfl

/-- Characterization of `IsSelectorUpperSemicontinuousOn`. -/
@[simp, grind =]
theorem isSelectorUpperSemicontinuousOn_iff {X ι : Type*} [PseudoMetricSpace X] {C : Set X}
    {φ : X → Finset ι} :
    IsSelectorUpperSemicontinuousOn C φ ↔
      ∀ x ∈ C, ∃ δ > 0, ∀ y ∈ Metric.closedBall x δ ∩ C, φ y ⊆ φ x :=
  Iff.rfl

/-- Every constant selector $\phi(x) = S$ is upper semicontinuous on any subset $C$. -/
theorem isSelectorUpperSemicontinuousOn_const {X ι : Type*} [PseudoMetricSpace X] (C : Set X)
    (S : Finset ι) : IsSelectorUpperSemicontinuousOn C (fun _ ↦ S) :=
  fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ Subset.rfl⟩

/-- If $\phi$ is upper semicontinuous on $C$ and a sequence $(x_k)$ in $C$ converges to $x_* \in C$,
then eventually $\phi(x_k) \subseteq \phi(x_*)$. -/
theorem IsSelectorUpperSemicontinuousOn.eventually_subset {X ι : Type*} [PseudoMetricSpace X]
    {C : Set X} {φ : X → Finset ι} (hφ : IsSelectorUpperSemicontinuousOn C φ) {x : ℕ → X}
    {x_star : X} (hxC : ∀ k, x k ∈ C) (hx_star : x_star ∈ C)
    (hlim : Tendsto x atTop (𝓝 x_star)) : ∀ᶠ k in atTop, φ (x k) ⊆ φ x_star := by
  obtain ⟨δ, hδ, hsub⟩ := hφ x_star hx_star
  have hball : ∀ᶠ k in atTop, x k ∈ Metric.closedBall x_star δ :=
    hlim.eventually (Metric.closedBall_mem_nhds x_star hδ)
  exact hball.mono fun k hk ↦ hsub (x k) ⟨hk, hxC k⟩

/-- The structured set-valued union operator $T(x) = \{T_i(x) \mid i \in \phi(x)\}$ associated
with an indexed family $(T_i)_{i \in \iota}$ and selector $\phi$. -/
def unionOperator {X ι : Type*} (T : ι → X → X) (φ : X → Finset ι) (x : X) : Set X :=
  {y : X | ∃ i ∈ φ x, T i x = y}

/-- Definitional equality for `unionOperator`. -/
theorem unionOperator_def {X ι : Type*} (T : ι → X → X) (φ : X → Finset ι) (x : X) :
    unionOperator T φ x = {y : X | ∃ i ∈ φ x, T i x = y} :=
  rfl

/-- Membership characterization for `unionOperator`. -/
@[simp, grind =]
theorem mem_unionOperator_iff {X ι : Type*} {T : ι → X → X} {φ : X → Finset ι} {x y : X} :
    y ∈ unionOperator T φ x ↔ ∃ i ∈ φ x, T i x = y :=
  Iff.rfl

/-- Image characterization $T(x) = (i \mapsto T_i(x))(\phi(x))$ for `unionOperator`. -/
theorem unionOperator_eq_image {X ι : Type*} (T : ι → X → X) (φ : X → Finset ι) (x : X) :
    unionOperator T φ x = (fun i ↦ T i x) '' (φ x : Set ι) :=
  rfl

/-- The strong (common) fixed-point set $\overline{F}(T) = \{z \in C \mid \forall i,\, T_i(z) = z\}$
of a family of operators on $C$. -/
def commonFixedPointsOn {X ι : Type*} (C : Set X) (T : ι → X → X) : Set X :=
  {z ∈ C | ∀ i, T i z = z}

/-- Definitional equality for `commonFixedPointsOn`. -/
theorem commonFixedPointsOn_def {X ι : Type*} (C : Set X) (T : ι → X → X) :
    commonFixedPointsOn C T = {z ∈ C | ∀ i, T i z = z} :=
  rfl

/-- Membership characterization for `commonFixedPointsOn`. -/
@[simp, grind =]
theorem mem_commonFixedPointsOn_iff {X ι : Type*} {C : Set X} {T : ι → X → X} {z : X} :
    z ∈ commonFixedPointsOn C T ↔ z ∈ C ∧ ∀ i, T i z = z :=
  Iff.rfl

/-- Every common fixed point on $C$ lies in $C$. -/
theorem commonFixedPointsOn_subset {X ι : Type*} (C : Set X) (T : ι → X → X) :
    commonFixedPointsOn C T ⊆ C :=
  fun _ hz ↦ hz.1

/-- The common fixed-point locus on $C$ is the intersection of the individual subset fixed-point
loci $C \cap \mathrm{Fix}(T_i)$ (when $\iota$ is nonempty). -/
theorem commonFixedPointsOn_eq_iInter_fixedPointsOn {X ι : Type*} [Nonempty ι] (C : Set X)
    (T : ι → X → X) : commonFixedPointsOn C T = ⋂ i : ι, fixedPointsOn C (T i) := by
  ext z
  simp [Function.IsFixedPt, forall_and]

/-- The weak fixed-point set $F(T) = \{z \in C \mid z \in T(z)\}$ of the set-valued union
operator on $C$. -/
def unionFixedPointsOn {X ι : Type*} (C : Set X) (T : ι → X → X) (φ : X → Finset ι) : Set X :=
  {z ∈ C | z ∈ unionOperator T φ z}

/-- Definitional equality for `unionFixedPointsOn`. -/
theorem unionFixedPointsOn_def {X ι : Type*} (C : Set X) (T : ι → X → X) (φ : X → Finset ι) :
    unionFixedPointsOn C T φ = {z ∈ C | z ∈ unionOperator T φ z} :=
  rfl

/-- Membership characterization for `unionFixedPointsOn`. -/
@[simp, grind =]
theorem mem_unionFixedPointsOn_iff {X ι : Type*} {C : Set X} {T : ι → X → X}
    {φ : X → Finset ι} {z : X} :
    z ∈ unionFixedPointsOn C T φ ↔ z ∈ C ∧ ∃ i ∈ φ z, T i z = z :=
  Iff.rfl

/-- Every weak fixed point of the union operator on $C$ lies in $C$. -/
theorem unionFixedPointsOn_subset {X ι : Type*} (C : Set X) (T : ι → X → X)
    (φ : X → Finset ι) : unionFixedPointsOn C T φ ⊆ C :=
  fun _ hz ↦ hz.1

/-- Whenever $\phi(z)$ is nonempty for all $z \in C$, every strong common fixed point is a weak
fixed point of the union operator: $\overline{F}(T) \subseteq F(T)$. -/
theorem commonFixedPointsOn_subset_unionFixedPointsOn {X ι : Type*} {C : Set X} {T : ι → X → X}
    {φ : X → Finset ι} (hφ : ∀ z ∈ C, (φ z).Nonempty) :
    commonFixedPointsOn C T ⊆ unionFixedPointsOn C T φ := by
  intro z hz
  obtain ⟨i, hi⟩ := hφ z hz.1
  exact ⟨hz.1, i, hi, hz.2 i⟩

/-- The Krasnoselskii--Mann set-valued step $(1 - t) x + t T(x) =
\{(1 - t) x + t T_i(x) \mid i \in \phi(x)\}$ in a real vector space. -/
def krasnoselskiiAvgSet {E ι : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ) (T : ι → E → E)
    (φ : E → Finset ι) (x : E) : Set E :=
  {y : E | ∃ i ∈ φ x, krasnoselskiiAvg t (T i) x = y}

/-- Definitional equality for `krasnoselskiiAvgSet`. -/
theorem krasnoselskiiAvgSet_def {E ι : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ)
    (T : ι → E → E) (φ : E → Finset ι) (x : E) :
    krasnoselskiiAvgSet t T φ x = {y : E | ∃ i ∈ φ x, krasnoselskiiAvg t (T i) x = y} :=
  rfl

/-- Membership characterization for `krasnoselskiiAvgSet`. -/
@[simp, grind =]
theorem mem_krasnoselskiiAvgSet_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] {t : ℝ}
    {T : ι → E → E} {φ : E → Finset ι} {x y : E} :
    y ∈ krasnoselskiiAvgSet t T φ x ↔ ∃ i ∈ φ x, krasnoselskiiAvg t (T i) x = y :=
  Iff.rfl

/-- Affine-image identity $(1 - t) x + t T(x)$ for `krasnoselskiiAvgSet`. -/
theorem krasnoselskiiAvgSet_eq_image {E ι : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ)
    (T : ι → E → E) (φ : E → Finset ι) (x : E) :
    krasnoselskiiAvgSet t T φ x = (fun y ↦ (1 - t) • x + t • y) '' unionOperator T φ x := by
  ext z
  simp only [mem_krasnoselskiiAvgSet_iff, mem_image, mem_unionOperator_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨T i x, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- When $C$ is convex, each $T_i$ maps $C$ into $C$, and $t \in [0, 1]$, the Krasnoselskii--Mann
set $(1 - t) x + t T(x)$ lies in $C$ for every $x \in C$. -/
theorem krasnoselskiiAvgSet_subset_of_convex {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {T : ι → E → E} (hT : ∀ i, MapsTo (T i) C C)
    (φ : E → Finset ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : E} (hx : x ∈ C) :
    krasnoselskiiAvgSet t T φ x ⊆ C := by
  rintro _ ⟨i, _, rfl⟩
  exact mapsTo_krasnoselskiiAvg hC (hT i) ht hx

/-- Any Krasnoselskii--Mann sequence $x_{t+1} \in (1 - \lambda_t) x_t + \lambda_t T(x_t)$
starting at $x_0 \in C$ with $\lambda_t \in [0, 1]$, $C$ convex, and $T_i(C) \subseteq C$
remains in $C$ for all $t \in \mathbb{N}$. -/
theorem iterate_krasnoselskiiAvgSet_mem {E ι : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {T : ι → E → E} (hT : ∀ i, MapsTo (T i) C C) (φ : E → Finset ι)
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1) {x : ℕ → E} (hx0 : x 0 ∈ C)
    (hstep : ∀ t, x (t + 1) ∈ krasnoselskiiAvgSet (lam t) T φ (x t)) (t : ℕ) :
    x t ∈ C := by
  induction t with
  | zero => exact hx0
  | succ k ih => exact krasnoselskiiAvgSet_subset_of_convex hC hT φ (hlam k) ih (hstep k)

end SelectorsAndUnions

section QuantitativeDescent

private theorem exists_pos_dist_le_sub_of_isCompact_single {X : Type*} [MetricSpace X]
    {C K : Set X} (hKC : K ⊆ C) (hK : IsCompact K) {T : X → X} (hT_cont : ContinuousOn T C)
    (hT_para : IsParacontractingOn C T) {z_star : X} (hz : z_star ∈ fixedPointsOn C T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ε < dist x (T x) → dist z_star (T x) ≤ dist z_star x - δ := by
  by_contra! hno
  choose x hxK hx_gt hx_dist using fun k : ℕ ↦ hno ((k + 1 : ℝ)⁻¹) (by positivity)
  obtain ⟨x_star, hx_starK, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  have hx_starC : x_star ∈ C := hKC hx_starK
  have hTlim : Tendsto (fun k ↦ T (x (φ k))) atTop (𝓝 (T x_star)) :=
    (hT_cont.continuousWithinAt hx_starC).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun k ↦ hKC (hxK (φ k))))
  have hdisp_lim :
      Tendsto (fun k ↦ dist (x (φ k)) (T (x (φ k)))) atTop (𝓝 (dist x_star (T x_star))) :=
    hlim.dist hTlim
  have hleft_lim :
      Tendsto (fun k ↦ dist z_star (T (x (φ k)))) atTop (𝓝 (dist z_star (T x_star))) :=
    tendsto_const_nhds.dist hTlim
  have hright_lim :
      Tendsto (fun k ↦ dist z_star (x (φ k))) atTop (𝓝 (dist z_star x_star)) :=
    tendsto_const_nhds.dist hlim
  have hinv_lim : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hsub_lim :
      Tendsto (fun k ↦ dist z_star (x (φ k)) - ((φ k : ℝ) + 1)⁻¹) atTop
        (𝓝 (dist z_star x_star)) := by
    simpa only [sub_zero] using hright_lim.sub hinv_lim
  have hdisp_ge : ε ≤ dist x_star (T x_star) :=
    ge_of_tendsto hdisp_lim (Eventually.of_forall fun k ↦ (hx_gt (φ k)).le)
  have hdist_ge : dist z_star x_star ≤ dist z_star (T x_star) :=
    le_of_tendsto_of_tendsto' hsub_lim hleft_lim fun k ↦ (hx_dist (φ k)).le
  have hne : T x_star ≠ x_star := by
    intro hfp
    have h0 : dist x_star (T x_star) = 0 := by rw [hfp, dist_self]
    linarith
  have hlt := hT_para.dist_lt hz ⟨hx_starC, fun hfp ↦ hne hfp.2.eq⟩
  linarith

/-- **Uniform strict descent on compact subsets**: for a finite family $(T_i)_{i \in \iota}$ of
continuous paracontracting operators on $C \subseteq X$, a compact subset $K \subseteq C$, a
common fixed point $z_* \in \overline{F}(T)$, and $\varepsilon > 0$, there exists $\delta > 0$
such that $\mathrm{dist}(z_*, T_s(x)) \le \mathrm{dist}(z_*, x) - \delta$ whenever $s \in \iota$,
$x \in K$, and $\mathrm{dist}(x, T_s(x)) > \varepsilon$. -/
theorem exists_pos_dist_le_sub_of_isCompact {X ι : Type*} [MetricSpace X] [Finite ι]
    [Nonempty ι] {C K : Set X} (hKC : K ⊆ C) (hK : IsCompact K) {T : ι → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C) (hT_para : ∀ i, IsParacontractingOn C (T i))
    {z_star : X} (hz : z_star ∈ commonFixedPointsOn C T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ι, ∀ x ∈ K, ε < dist x (T s x) → dist z_star (T s x) ≤ dist z_star x - δ := by
  rcases nonempty_fintype ι with ⟨_⟩
  have hsingle : ∀ s : ι, ∃ δ > 0,
      ∀ x ∈ K, ε < dist x (T s x) → dist z_star (T s x) ≤ dist z_star x - δ := fun s ↦
    exists_pos_dist_le_sub_of_isCompact_single hKC hK (hT_cont s) (hT_para s) ⟨hz.1, hz.2 s⟩ hε
  choose δ hδ_pos hδ_le using hsingle
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hδ_pos s, fun s x hxK hgt ↦ ?_⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty δ ≤ δ s :=
    Finset.inf'_le δ (Finset.mem_univ s)
  linarith [hδ_le s x hxK hgt]

/-- If every initial segment $\{t < n \mid P(t)\}$ has cardinality at most $Q$, then the full
set $\{t \in \mathbb{N} \mid P(t)\}$ has extended cardinality at most $Q$. -/
theorem encard_setOf_le_of_forall_card_filter_range_le (P : ℕ → Prop) [DecidablePred P]
    {Q : ℕ} (h : ∀ n : ℕ, ((Finset.range n).filter P).card ≤ Q) :
    Set.encard {t : ℕ | P t} ≤ (Q : ℕ∞) := by
  by_cases hfin : ({t : ℕ | P t} : Set ℕ).Finite
  · let F : Finset ℕ := hfin.toFinset
    let N : ℕ := F.sup id + 1
    have hsub : F ⊆ (Finset.range N).filter P := fun t ht ↦ by
      have htS : P t := (hfin.mem_toFinset).mp ht
      have hle : t ≤ F.sup id := Finset.le_sup (f := id) ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), htS⟩
    have hcard : F.card ≤ Q := (Finset.card_le_card hsub).trans (h N)
    rw [hfin.encard_eq_coe_toFinset_card]
    exact Nat.cast_le.mpr hcard
  · exfalso
    obtain ⟨F, hFS, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hfin (Q + 1))
    let N : ℕ := F.sup id + 1
    have hsub : F ⊆ (Finset.range N).filter P := fun t ht ↦ by
      have htS : P t := hFS ht
      have hle : t ≤ F.sup id := Finset.le_sup (f := id) ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), htS⟩
    have hle : Q + 1 ≤ Q := by
      calc Q + 1 = F.card := hFcard.symm
        _ ≤ ((Finset.range N).filter P).card := Finset.card_le_card hsub
        _ ≤ Q := h N
    omega

/-- If a nonnegative real sequence $(d_t)_{t \in \mathbb{N}}$ exceeds every $\varepsilon \in (0, 1)$
only finitely many times, then $\lim_{t \to \infty} d_t = 0$. -/
theorem tendsto_zero_of_forall_pos_encard_le {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t)
    (hcard : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ Q : ℕ, Set.encard {t : ℕ | ε < d t} ≤ (Q : ℕ∞)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_lt_one : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨Q, hQ⟩ := hcard ε' ⟨hε'_pos, hε'_lt_one⟩
  have hfin : ({t : ℕ | ε' < d t} : Set ℕ).Finite := Set.finite_of_encard_le_coe hQ
  by_cases hne : hfin.toFinset.Nonempty
  · refine ⟨hfin.toFinset.max' hne + 1, fun t ht ↦ ?_⟩
    have hnot : t ∉ hfin.toFinset := fun hmem ↦
      Nat.not_lt_of_ge (Finset.le_max' hfin.toFinset t hmem) ht
    have hle : d t ≤ ε' := not_lt.mp fun hgt ↦ hnot ((hfin.mem_toFinset).mpr hgt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd t)]
    exact hle.trans_lt hε'_lt
  · refine ⟨0, fun t _ ↦ ?_⟩
    have hnot : t ∉ hfin.toFinset := fun hmem ↦ hne ⟨t, hmem⟩
    have hle : d t ≤ ε' := not_lt.mp fun hgt ↦ hnot ((hfin.mem_toFinset).mpr hgt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd t)]
    exact hle.trans_lt hε'_lt

end QuantitativeDescent

section SeparationWitnesses

/-- On any real inner product space, the half-identity map $x \mapsto \frac{1}{2} x$ is
paracontracting on the whole space. -/
theorem isParacontractingOn_half_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsParacontractingOn Set.univ (fun x : E ↦ (1 / 2 : ℝ) • x) := by
  have hid : IsNonexpansiveOn (Set.univ : Set E) (0 : E → E) := fun _ _ _ _ ↦ by simp
  have hpara := hid.isParacontractingOn_krasnoselskiiAvg (t := 1 / 2) (by norm_num)
  have heq : krasnoselskiiAvg (1 / 2 : ℝ) (0 : E → E) = fun x : E ↦ (1 / 2 : ℝ) • x := by
    ext x
    simp [krasnoselskiiAvg_apply]
    norm_num
  rwa [heq] at hpara

/-- On any nontrivial real normed space, the reflection $x \mapsto -x$ is not paracontracting on
the whole space, since $0$ is fixed and $\|-v - 0\| = \|v - 0\|$ for every $v \ne 0$. -/
theorem not_isParacontractingOn_neg_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsParacontractingOn Set.univ (fun x : E ↦ -x) := by
  intro hpara
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hz : (0 : E) ∈ fixedPointsOn Set.univ (fun x : E ↦ -x) := ⟨mem_univ _, neg_zero⟩
  have hne : -v ≠ v := by
    intro h
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel v
    exact hv ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hy : v ∈ (Set.univ : Set E) \ fixedPointsOn Set.univ (fun x : E ↦ -x) :=
    ⟨mem_univ _, fun hfp ↦ hne hfp.2.eq⟩
  have hlt := hpara.dist_lt hz hy
  simp only [dist_zero_left, norm_neg] at hlt
  exact lt_irrefl _ hlt

/-- Every nontrivial real inner product space admits both a paracontracting operator and a
nonexpansive operator that is not paracontracting. -/
theorem exists_isNonexpansiveOn_and_not_isParacontractingOn (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    (∃ T : E → E, IsParacontractingOn Set.univ T) ∧
      (∃ N : E → E, IsNonexpansiveOn Set.univ N ∧ ¬ IsParacontractingOn Set.univ N) := by
  refine ⟨⟨fun x : E ↦ (1 / 2 : ℝ) • x, isParacontractingOn_half_smul⟩,
    ⟨fun x : E ↦ -x, fun x _ y _ ↦ ?_, not_isParacontractingOn_neg_univ⟩⟩
  rw [neg_sub_neg, norm_sub_rev]

/-- Sharpness witness for uniform compact descent: on $[-1, 1] \subseteq \mathbb{R}$, the
nonexpansive reflection $T(x) = -x$ fixes $z_* = 0$, yet fails the uniform strict descent
conclusion at $x = 1$ with $\varepsilon = 1$. -/
theorem not_exists_pos_dist_le_sub_neg_id :
    ¬ ∃ δ > 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, (1 : ℝ) < dist x (-x) →
      dist (0 : ℝ) (-x) ≤ dist (0 : ℝ) x - δ := by
  rintro ⟨δ, hδ, h⟩
  have h1 := h 1 (by norm_num) (by simp [Real.dist_eq]; norm_num)
  simp only [Real.dist_eq, zero_sub, abs_neg, abs_one] at h1
  linarith

end SeparationWitnesses
