module

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus

/-!
# Proximal Normal Cones, Proximal Smoothness, and Uniformly Prox-Regular Sets

Theory of proximal normal cones, proximal smoothness (sets of positive Federer reach),
proper-space limiting normal equivalence, and uniformly $\rho$-prox-regular sets in real inner
product spaces (`PaperLib.Optimization` namespace), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Proximal normal cones (`PaperLib.Optimization.proximalNormalCone`)**:
   set-valued proximal normal cone
   $N^P(S; x) = \{v \mid x \in S \wedge \exists \sigma \ge 0,\ \forall y \in S,\
   \langle v, y - x \rangle \le \sigma \|y - x\|^2\}$ (empty off $S$), equivalence with positive
   moduli $\sigma > 0$, local ball bounds, metric nearest-point projection rays
   $x \in \Pi_S(x + \tau v)$ (`Metric.metricProjSet`) and unique-projection rays
   $x + t v \in \mathrm{Unp}(S)$ with $\pi_S(x + t v) = x$ (`Metric.nearestPointProj`), convex
   cone closure properties, inclusions
   $N^P(S; x) \subseteq \widehat{N}_S^{\mathrm{in}}(x) \subseteq N_S^{\mathrm{in}}(x)$ and
   $N^P(S; x) \subseteq N(S, x)$ (`Metric.federerNormalCone`), coincidence with
   `Optimization.normalCone` for convex sets, translation invariance, and the metric projection
   inclusion $x - p \in N^P(S; p)$ (and $x - \pi_S(x) \in N^P(S; \pi_S(x))$ on `Metric.unpSet S`).
2. **Sequential closure, proper-space proximal generation, interior criterion, and local
   convexity**:
   - Graph sequential closure of `VariationalAnalysis.innerLimitingNormalCone` in arbitrary real
     inner product spaces.
   - In proper spaces (`[ProperSpace H]`), local nearest-point existence under local closedness,
     sequential approximation of every primal Fréchet normal by proximal normals, coincidence of
     `innerLimitingNormalCone S x₀` with sequential limits of proximal normals, and the interior
     criterion `innerLimitingNormalCone S x₀ = {0} ↔ x₀ ∈ interior S`.
   - Local polar characterization of `innerLimitingNormalCone S x₀` when `S ∩ V` is convex on a
     neighborhood `V ∈ 𝓝 x₀` of `x₀ ∈ S`.
3. **Strict inclusion witnesses**:
   - For the two-line union `(ℝ ∙ u) ∪ (ℝ ∙ v)` in any real inner product space,
     characterization of `proximalNormalCone S 0` as `(Submodule.span ℝ {u, v})ᗮ` and strict
     inclusion `proximalNormalCone S 0 ⊂ innerLimitingNormalCone S 0` for orthogonal lines.
   - Exact collapse `proximalNormalCone coordAxesSet 0 = {0}` and strict inclusion into
     `innerLimitingNormalCone coordAxesSet 0` on `EuclideanSpace ℝ (Fin 2)`.
4. **Uniformly $\rho$-prox-regular sets (`PaperLib.Optimization.IsUniformlyProxRegular`)**:
   closed subsets $S$ with $\rho \in (0, +\infty]$ satisfying the global quadratic proximal-normal
   inequality $\langle \zeta, x' - x \rangle \le \frac{\|\zeta\|}{2\rho} \|x' - x\|^2$,
   monotonicity in $\rho$, membership of closed convex sets for every $\rho > 0$, translation
   invariance, and $1/\rho$-hypomonotonicity of the truncated proximal normal mapping
   $N^P(S; \cdot) \cap \overline{\mathbb{B}}(0, 1)$.
5. **Tubular neighborhoods and proximal smoothness (`PaperLib.Optimization.tubeSet`,
   `PaperLib.Optimization.closedTubeSet`, `PaperLib.Optimization.IsProximallySmooth`)**:
   open and closed $\gamma$-tubes, $\gamma$-proximal smoothness (`0 < γ`, `S.Nonempty`,
   `IsClosed S`, `ENNReal.ofReal γ ≤ Metric.federerReachEdist S`), unique projection on open and
   half-radius closed tubes, the Clarke–Stern–Wolenski quadratic normal inequality, and
   $2$-Lipschitz regularity of `Metric.nearestPointProj S` on `closedTubeSet S γ`.

## Main definitions

- `PaperLib.Optimization.proximalNormalCone`: set-valued proximal normal cone $N^P(S; x)$.
- `PaperLib.Optimization.IsUniformlyProxRegular`: uniform $\rho$-prox-regularity predicate
  (`0 < ρ ≤ ∞`).
- `PaperLib.Optimization.tubeSet`, `PaperLib.Optimization.closedTubeSet`: open and closed
  $\gamma$-tubular neighborhoods in any pseudometric space.
- `PaperLib.Optimization.IsProximallySmooth`: $\gamma$-proximal smoothness via
  `Metric.federerReachEdist`.

## Main results

- `PaperLib.Optimization.proximalNormalCone_def`,
  `PaperLib.Optimization.mem_proximalNormalCone_iff`,
  `PaperLib.Optimization.mem_proximalNormalCone_iff_exists_pos_norm_sq`,
  `PaperLib.Optimization.mem_proximalNormalCone_iff_exists_pos_ball`,
  `PaperLib.Optimization.mem_proximalNormalCone_iff_exists_pos_metricProjSet`,
  `PaperLib.Optimization.mem_proximalNormalCone_iff_exists_pos_nearestPointProj`,
  `PaperLib.Optimization.mem_of_mem_proximalNormalCone`,
  `PaperLib.Optimization.proximalNormalCone_of_notMem`,
  `PaperLib.Optimization.zero_mem_proximalNormalCone_iff`,
  `PaperLib.Optimization.zero_mem_proximalNormalCone`,
  `PaperLib.Optimization.smul_mem_proximalNormalCone`,
  `PaperLib.Optimization.add_mem_proximalNormalCone`,
  `PaperLib.Optimization.convex_proximalNormalCone`,
  `PaperLib.Optimization.proximalNormalCone_subset_innerFrechetNormalCone`,
  `PaperLib.Optimization.proximalNormalCone_subset_innerLimitingNormalCone`,
  `PaperLib.Optimization.proximalNormalCone_subset_federerNormalCone`,
  `PaperLib.Optimization.proximalNormalCone_eq_normalCone_of_convex`,
  `PaperLib.Optimization.proximalNormalCone_translate`,
  `PaperLib.Optimization.sub_mem_proximalNormalCone_of_mem_metricProjSet`,
  `PaperLib.Optimization.sub_nearestPointProj_mem_proximalNormalCone`.
- `PaperLib.Optimization.mem_innerLimitingNormalCone_of_seq_tendsto`,
  `PaperLib.Optimization.nonempty_metricProjSet_of_isClosed_inter_closedBall`,
  `PaperLib.Optimization.exists_proximalNormalCone_tendsto_of_mem_innerFrechetNormalCone`,
  `PaperLib.Optimization.mem_innerLimitingNormalCone_iff_exists_proximalNormalCone_seq`,
  `PaperLib.Optimization.innerLimitingNormalCone_eq_singleton_zero_iff_mem_interior`,
  `PaperLib.Optimization.innerLimitingNormalCone_eq_of_convex_inter`.
- `PaperLib.Optimization.inner_eq_zero_of_mem_proximalNormalCone_of_span_subset`,
  `PaperLib.Optimization.proximalNormalCone_union_span_singleton_zero`,
  `PaperLib.Optimization.proximalNormalCone_union_span_singleton_zero_of_span_eq_top`,
  `PaperLib.Optimization.notMem_proximalNormalCone_union_span_singleton_zero`,
  `PaperLib.Optimization.mem_innerLimitingNormalCone_union_span_singleton_zero`,
  `PaperLib.Optimization.proximalNormalCone_ssubset_innerLimitingNormalCone_of_orthogonal`,
  `PaperLib.Optimization.proximalNormalCone_coordAxesSet_zero`,
  `PaperLib.Optimization.proximalNormalCone_ssubset_innerLimitingNormalCone_coordAxesSet_zero`.
- `PaperLib.Optimization.isUniformlyProxRegular_def`,
  `PaperLib.Optimization.isUniformlyProxRegular_iff`,
  `PaperLib.Optimization.IsUniformlyProxRegular.isClosed`,
  `PaperLib.Optimization.IsUniformlyProxRegular.pos`,
  `PaperLib.Optimization.IsUniformlyProxRegular.inner_le`,
  `PaperLib.Optimization.IsUniformlyProxRegular.mono`,
  `PaperLib.Optimization.isUniformlyProxRegular_of_convex`,
  `PaperLib.Optimization.isUniformlyProxRegular_translate_iff`,
  `PaperLib.Optimization.IsUniformlyProxRegular.hypomonotone`.
- `PaperLib.Optimization.IsProximallySmooth.normal_ineq`,
  `PaperLib.Optimization.IsProximallySmooth.norm_nearestPointProj_sub_le`,
  `PaperLib.Optimization.IsProximallySmooth.nearestPointProj_lipschitzOn`.

## References

- F. H. Clarke, R. J. Stern, and P. R. Wolenski, *Proximal smoothness and the lower-$C^2$
  property*, J. Convex Anal. **2** (1995), no. 1–2, 117–144,
  DOI `10.68381/jca02008`.
- R. A. Poliquin, R. T. Rockafellar, and L. Thibault, *Local differentiability of distance
  functions*, Trans. Amer. Math. Soc. **352** (2000), no. 11, 5231–5249,
  DOI `10.1090/s0002-9947-00-02550-2`.
- H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. **93** (1959), 418–491,
  DOI `10.1090/s0002-9947-1959-0110078-1`.
- G. Colombo and M. D. P. Monteiro Marques, *Sweeping by a continuous prox-regular set*,
  J. Differential Equations **187** (2003), 46–62, DOI `10.1016/s0022-0396(02)00021-9`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, vol. 317, Springer, 1998, Ch. 6, DOI `10.1007/978-3-642-02431-3`.
- F. H. Clarke, Yu. S. Ledyaev, R. J. Stern, and P. R. Wolenski, *Nonsmooth Analysis and Control
  Theory*, Graduate Texts in Mathematics, vol. 178, Springer, 1998, DOI `10.1007/b97650`.
- F. H. Clarke, *Optimization and Nonsmooth Analysis*, SIAM, 1990, DOI `10.1137/1.9781611971309`.
- B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I: Basic Theory*,
  Grundlehren der mathematischen Wissenschaften, vol. 330, Springer, 2006, Sec. 1.1,
  DOI `10.1007/3-540-31247-1`.
* Emilio Vilches, *Well-posedness for integro-differential sweeping processes of Volterra type*,
  arXiv:2404.07279 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open _root_.Optimization (normalCone mem_normalCone_iff)
open VariationalAnalysis
open scoped ENNReal InnerProductSpace

namespace PaperLib.Optimization

private lemma tendsto_of_dist_lt_one_div_succ {E : Type*} [PseudoMetricSpace E]
    {a b : ℕ → E} {x : E} (hb : Tendsto b atTop (𝓝 x))
    (hdist : ∀ n : ℕ, dist (a n) (b n) < 1 / ((n : ℝ) + 1)) :
    Tendsto a atTop (𝓝 x) := by
  have hinv_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hinv_zero) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : dist (a n) (b n) < ε / 2 := by
    have hlt := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
    exact (hdist n).trans hlt
  calc
    dist (a n) x ≤ dist (a n) (b n) + dist (b n) x := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (hN₁ n (le_trans (le_max_left _ _) hn))
    _ = ε := add_halves ε

section ProximalNormalCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The proximal normal cone `N^P(S; x)` to `S : Set H` at `x : H`: empty when `x ∉ S`, and
otherwise the set of vectors `v : H` admitting `σ ≥ 0` with `⟪v, y - x⟫_ℝ ≤ σ * ‖y - x‖ ^ 2` for
all `y ∈ S`. -/
@[expose]
def proximalNormalCone (S : Set H) (x : H) : Set H :=
  {v : H | x ∈ S ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ σ * ‖y - x‖ ^ 2}

/-- Definitional unfolding of `PaperLib.Optimization.proximalNormalCone`. -/
theorem proximalNormalCone_def (S : Set H) (x : H) :
    proximalNormalCone S x =
      {v : H | x ∈ S ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ σ * ‖y - x‖ ^ 2} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.proximalNormalCone`. -/
@[grind =]
theorem mem_proximalNormalCone_iff {S : Set H} {x v : H} :
    v ∈ proximalNormalCone S x ↔
      x ∈ S ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ σ * ‖y - x‖ ^ 2 :=
  Iff.rfl

/-- Global quadratic support characterization of `proximalNormalCone` with strictly positive
modulus `σ > 0`. -/
theorem mem_proximalNormalCone_iff_exists_pos_norm_sq {S : Set H} {x v : H} :
    v ∈ proximalNormalCone S x ↔
      x ∈ S ∧ ∃ σ > (0 : ℝ), ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ σ * ‖y - x‖ ^ 2 := by
  rw [mem_proximalNormalCone_iff]
  constructor
  · rintro ⟨hx, σ, hσ, h⟩
    refine ⟨hx, σ + 1, by linarith, fun y hy ↦ ?_⟩
    calc
      ⟪v, y - x⟫_ℝ ≤ σ * ‖y - x‖ ^ 2 := h y hy
      _ ≤ (σ + 1) * ‖y - x‖ ^ 2 := by nlinarith [sq_nonneg ‖y - x‖]
  · rintro ⟨hx, σ, hσ, h⟩
    exact ⟨hx, σ, hσ.le, h⟩

/-- Metric nearest-point characterization of `PaperLib.Optimization.proximalNormalCone`:
`v ∈ proximalNormalCone S x` if and only if `x ∈ Metric.metricProjSet S (x + τ • v)` for some
`τ > 0`. -/
theorem mem_proximalNormalCone_iff_exists_pos_metricProjSet {S : Set H} {x v : H} :
    v ∈ proximalNormalCone S x ↔
      ∃ τ > (0 : ℝ), x ∈ Metric.metricProjSet S (x + τ • v) := by
  rw [mem_proximalNormalCone_iff_exists_pos_norm_sq]
  constructor
  · rintro ⟨hx, σ, hσ, hquad⟩
    refine ⟨1 / (2 * σ), by positivity, ?_⟩
    rw [Metric.mem_metricProjSet_iff_inner_le_norm_sq]
    refine ⟨hx, fun q hq ↦ ?_⟩
    rw [add_sub_cancel_left, real_inner_smul_left]
    have hmul : 2 * (1 / (2 * σ)) = σ⁻¹ := by field_simp
    calc
      2 * ((1 / (2 * σ)) * ⟪v, q - x⟫_ℝ) = σ⁻¹ * ⟪v, q - x⟫_ℝ := by
        rw [← mul_assoc, hmul]
      _ ≤ σ⁻¹ * (σ * ‖q - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad q hq) (inv_nonneg.mpr hσ.le)
      _ = ‖q - x‖ ^ 2 := inv_mul_cancel_left₀ hσ.ne' _
  · rintro ⟨τ, hτ, hxproj⟩
    obtain ⟨hx, hinner⟩ := Metric.mem_metricProjSet_iff_inner_le_norm_sq.mp hxproj
    refine ⟨hx, 1 / (2 * τ), by positivity, fun y hy ↦ ?_⟩
    have h1 := hinner y hy
    rw [add_sub_cancel_left, real_inner_smul_left] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- Local ball equivalence for `PaperLib.Optimization.proximalNormalCone`. -/
theorem mem_proximalNormalCone_iff_exists_pos_ball {S : Set H} {x v : H} :
    v ∈ proximalNormalCone S x ↔
      x ∈ S ∧ ∃ δ > (0 : ℝ), ∃ γ > (0 : ℝ),
        ∀ y ∈ S, ‖y - x‖ < δ → ⟪v, y - x⟫_ℝ ≤ γ * ‖y - x‖ ^ 2 := by
  rw [mem_proximalNormalCone_iff_exists_pos_norm_sq]
  refine ⟨fun ⟨hx, γ, hγ, hb⟩ ↦
    ⟨hx, 1, zero_lt_one, γ, hγ, fun y hy _ ↦ hb y hy⟩, ?_⟩
  rintro ⟨hx, δ, hδ, γ, hγ, hb⟩
  refine ⟨hx, max γ (‖v‖ / δ), lt_max_of_lt_left hγ, fun y hy ↦ ?_⟩
  rcases lt_or_ge ‖y - x‖ δ with hlt | hge
  · exact (hb y hy hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hdiv : ‖v‖ ≤ (‖v‖ / δ) * ‖y - x‖ :=
      (div_mul_cancel₀ _ hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_left hge (by positivity))
    have hquad : ‖v‖ * ‖y - x‖ ≤ (‖v‖ / δ) * ‖y - x‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    exact ((real_inner_le_norm v (y - x)).trans hquad).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Unique nearest-point ray characterization of `PaperLib.Optimization.proximalNormalCone`:
`v ∈ proximalNormalCone S x` if and only if `x ∈ S` and there exists `c > 0` such that
`x + t • v ∈ Metric.unpSet S` and `Metric.nearestPointProj S (x + t • v) = x` for every
`t ∈ Set.Ioo (0 : ℝ) c`. -/
theorem mem_proximalNormalCone_iff_exists_pos_nearestPointProj {S : Set H} {x v : H} :
    v ∈ proximalNormalCone S x ↔
      x ∈ S ∧ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ioo (0 : ℝ) c,
        x + t • v ∈ Metric.unpSet S ∧ Metric.nearestPointProj S (x + t • v) = x := by
  rw [mem_proximalNormalCone_iff_exists_pos_metricProjSet]
  constructor
  · rintro ⟨τ, hτ, hproj⟩
    refine ⟨Metric.metricProjSet_subset _ _ hproj, τ, hτ, fun t ht ↦ ?_⟩
    have hs : t / τ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(div_pos ht.1 hτ).le, (div_lt_one hτ).mpr ht.2⟩
    have hcomb : (1 - t / τ) • x + (t / τ) • (x + τ • v) = x + t • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hτ.ne']
      module
    refine ⟨?_, ?_⟩
    · rw [← hcomb]
      exact (Metric.combo_mem_unpSet_diff_medialAxisCore hproj hs).1
    · rw [← hcomb]
      exact Metric.nearestPointProj_combo_eq hproj hs
  · rintro ⟨_, c, hc, hray⟩
    obtain ⟨hunp, hproj⟩ := hray (c / 2) ⟨half_pos hc, half_lt_self hc⟩
    refine ⟨c / 2, half_pos hc, ?_⟩
    convert Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp using 1
    exact hproj.symm

/-- Any vector in `proximalNormalCone S x` forces the base point `x` to belong to `S`. -/
theorem mem_of_mem_proximalNormalCone {S : Set H} {x v : H}
    (hv : v ∈ proximalNormalCone S x) : x ∈ S :=
  hv.1

/-- Outside `S`, the proximal normal cone `proximalNormalCone S x` is empty. -/
theorem proximalNormalCone_of_notMem {S : Set H} {x : H} (hx : x ∉ S) :
    proximalNormalCone S x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- Zero belongs to `proximalNormalCone S x` if and only if `x ∈ S`. -/
@[grind =]
theorem zero_mem_proximalNormalCone_iff {S : Set H} {x : H} :
    (0 : H) ∈ proximalNormalCone S x ↔ x ∈ S :=
  ⟨mem_of_mem_proximalNormalCone, fun hx ↦ ⟨hx, 0, le_rfl, fun _ _ ↦ by simp⟩⟩

/-- Zero belongs to `proximalNormalCone S x` whenever `x ∈ S`. -/
theorem zero_mem_proximalNormalCone {S : Set H} {x : H} (hx : x ∈ S) :
    (0 : H) ∈ proximalNormalCone S x :=
  zero_mem_proximalNormalCone_iff.mpr hx

/-- `proximalNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_proximalNormalCone {S : Set H} {x v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ proximalNormalCone S x) : c • v ∈ proximalNormalCone S x := by
  rcases hv with ⟨hx, σ, hσ, hle⟩
  refine ⟨hx, c * σ, mul_nonneg hc hσ, fun y hy ↦ ?_⟩
  rw [real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle y hy) hc

/-- `proximalNormalCone S x` is closed under vector addition. -/
theorem add_mem_proximalNormalCone {S : Set H} {x u v : H}
    (hu : u ∈ proximalNormalCone S x) (hv : v ∈ proximalNormalCone S x) :
    u + v ∈ proximalNormalCone S x := by
  rcases hu with ⟨hx, σ₁, hσ₁, hle₁⟩
  rcases hv with ⟨_, σ₂, hσ₂, hle₂⟩
  refine ⟨hx, σ₁ + σ₂, add_nonneg hσ₁ hσ₂, fun y hy ↦ ?_⟩
  rw [inner_add_left, add_mul]
  exact add_le_add (hle₁ y hy) (hle₂ y hy)

/-- At every point `x : H`, `proximalNormalCone S x` is convex. -/
theorem convex_proximalNormalCone (S : Set H) (x : H) : Convex ℝ (proximalNormalCone S x) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_proximalNormalCone (smul_mem_proximalNormalCone ha hu)
      (smul_mem_proximalNormalCone hb hv)

/-- Every proximal normal belongs to the primal Fréchet normal cone
`VariationalAnalysis.innerFrechetNormalCone S x`. -/
theorem proximalNormalCone_subset_innerFrechetNormalCone (S : Set H) (x : H) :
    proximalNormalCone S x ⊆ innerFrechetNormalCone S x := by
  intro v hv
  rcases hv with ⟨hx, σ, hσ, hle⟩
  rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨hx, fun ε hε ↦ ⟨ε / (σ + 1), div_pos hε (by positivity), fun y hy hnorm ↦ ?_⟩⟩
  have h1 := hle y hy
  have h2 : σ * ‖y - x‖ ^ 2 ≤ (σ + 1) * (ε / (σ + 1)) * ‖y - x‖ := by
    rw [sq]
    have hmul : σ * ‖y - x‖ ≤ (σ + 1) * (ε / (σ + 1)) := by
      have hle_lt : ‖y - x‖ ≤ ε / (σ + 1) := hnorm.le
      calc
        σ * ‖y - x‖ ≤ (σ + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (σ + 1) * (ε / (σ + 1)) :=
          mul_le_mul_of_nonneg_left hle_lt (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  have h3 : (σ + 1) * (ε / (σ + 1)) = ε := mul_div_cancel₀ ε (by positivity)
  rw [h3] at h2
  exact h1.trans h2

/-- Every proximal normal belongs to the primal limiting normal cone
`VariationalAnalysis.innerLimitingNormalCone S x`. -/
theorem proximalNormalCone_subset_innerLimitingNormalCone (S : Set H) (x : H) :
    proximalNormalCone S x ⊆ innerLimitingNormalCone S x :=
  (proximalNormalCone_subset_innerFrechetNormalCone S x).trans
    (innerFrechetNormalCone_subset_innerLimitingNormalCone S x)

/-- For a convex set `S`, the proximal normal cone coincides with the convex normal cone
`Optimization.normalCone S x`. -/
theorem proximalNormalCone_eq_normalCone_of_convex {S : Set H} (hS : Convex ℝ S) (x : H) :
    proximalNormalCone S x = normalCone S x := by
  ext v
  rw [mem_proximalNormalCone_iff, mem_normalCone_iff]
  constructor
  · rintro ⟨hx, σ, hσ, hle⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    by_cases hyx : y = x
    · simp [hyx]
    · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let t : ℝ := min 1 (ε / ((σ + 1) * ‖y - x‖ ^ 2))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
      have ht_le : t ≤ 1 := min_le_left _ _
      have hmem : (1 - t) • x + t • y ∈ S :=
        hS hx hy (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
      have hsub : (1 - t) • x + t • y - x = t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hineq := hle ((1 - t) • x + t • y) hmem
      rw [hsub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hineq
      have hdiv : ⟪v, y - x⟫_ℝ ≤ (σ * t) * ‖y - x‖ ^ 2 := by
        have hlt : t * ⟪v, y - x⟫_ℝ ≤ t * ((σ * t) * ‖y - x‖ ^ 2) := by linarith
        exact le_of_mul_le_mul_left hlt ht_pos
      have hbound : (σ * t) * ‖y - x‖ ^ 2 ≤ ε := by
        have ht_bd : t ≤ ε / ((σ + 1) * ‖y - x‖ ^ 2) := min_le_right _ _
        calc
          (σ * t) * ‖y - x‖ ^ 2 ≤ ((σ + 1) * t) * ‖y - x‖ ^ 2 := by
            gcongr
            linarith
          _ = t * ((σ + 1) * ‖y - x‖ ^ 2) := by ring
          _ ≤ (ε / ((σ + 1) * ‖y - x‖ ^ 2)) * ((σ + 1) * ‖y - x‖ ^ 2) := by
            gcongr
          _ = ε := div_mul_cancel₀ ε (by positivity)
      exact hdiv.trans hbound
  · rintro ⟨hx, hle⟩
    exact ⟨hx, 0, le_rfl, fun y hy ↦ by simpa using hle y hy⟩

/-- Translation invariance of the proximal normal cone:
`v ∈ proximalNormalCone ((· + z) '' S) (x + z) ↔ v ∈ proximalNormalCone S x`. -/
theorem proximalNormalCone_translate (S : Set H) (x z v : H) :
    v ∈ proximalNormalCone ((· + z) '' S) (x + z) ↔ v ∈ proximalNormalCone S x := by
  simp only [mem_proximalNormalCone_iff, mem_image]
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, σ, hσ, hle⟩
    have hyx' : y = x := add_right_cancel hyx
    subst hyx'
    refine ⟨hy, σ, hσ, fun q hq ↦ ?_⟩
    simpa [add_sub_add_right_eq_sub] using hle (q + z) ⟨q, hq, rfl⟩
  · rintro ⟨hx, σ, hσ, hle⟩
    refine ⟨⟨x, hx, rfl⟩, σ, hσ, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    simpa [add_sub_add_right_eq_sub] using hle q hq

/-- Any metric projection point `p ∈ Metric.metricProjSet S x` satisfies
`x - p ∈ proximalNormalCone S p`. -/
theorem sub_mem_proximalNormalCone_of_mem_metricProjSet {S : Set H} {x p : H}
    (hp : p ∈ Metric.metricProjSet S x) : x - p ∈ proximalNormalCone S p := by
  obtain ⟨hpS, hinner⟩ := Metric.mem_metricProjSet_iff_inner_le_norm_sq.mp hp
  refine ⟨hpS, 1 / 2, by norm_num, fun y hy ↦ ?_⟩
  linarith [hinner y hy]

/-- Every proximal normal vector belongs to Federer's contingent normal cone
`Metric.federerNormalCone`. -/
theorem proximalNormalCone_subset_federerNormalCone (S : Set H) (x : H) :
    proximalNormalCone S x ⊆ Metric.federerNormalCone S x := by
  intro v hv
  obtain ⟨t, ht, hmem⟩ := mem_proximalNormalCone_iff_exists_pos_metricProjSet.mp hv
  have hfed := Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hmem
  rw [add_sub_cancel_left] at hfed
  simp only [Metric.mem_federerNormalCone_iff] at hfed ⊢
  intro w hw
  have hle := hfed w hw
  rw [real_inner_smul_left] at hle
  exact nonpos_of_mul_nonpos_right hle ht

/-- For any `x ∈ Metric.unpSet S`, the projection residual `x - Metric.nearestPointProj S x` lies
in `proximalNormalCone S (Metric.nearestPointProj S x)`. -/
theorem sub_nearestPointProj_mem_proximalNormalCone {S : Set H} {x : H}
    (hx : x ∈ Metric.unpSet S) :
    x - Metric.nearestPointProj S x ∈ proximalNormalCone S (Metric.nearestPointProj S x) :=
  sub_mem_proximalNormalCone_of_mem_metricProjSet
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx)

/-- Graph sequential closure of `VariationalAnalysis.innerLimitingNormalCone` in a real inner
product space: if `a n → x`, `w n → v`, and `w n ∈ innerLimitingNormalCone S (a n)` for every `n`,
then `v ∈ innerLimitingNormalCone S x`. -/
theorem mem_innerLimitingNormalCone_of_seq_tendsto {S : Set H} {x v : H}
    {a w : ℕ → H} (ha : Tendsto a atTop (𝓝 x))
    (hw : Tendsto w atTop (𝓝 v)) (hw_mem : ∀ n, w n ∈ innerLimitingNormalCone S (a n)) :
    v ∈ innerLimitingNormalCone S x := by
  classical
  have hex : ∀ n : ℕ, ∃ (u : H) (η : StrongDual ℝ H), dist u (a n) < 1 / ((n : ℝ) + 1) ∧
      dist η (innerSL ℝ (w n)) < 1 / ((n : ℝ) + 1) ∧ η ∈ frechetNormalCone S u := by
    intro n
    rcases mem_limitingNormalCone_iff.mp (mem_innerLimitingNormalCone_iff.mp (hw_mem n)) with
      ⟨u, η, hmem, hu_lim, hη_lim⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hu_lim) (1 / ((n : ℝ) + 1)) hpos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hη_lim) (1 / ((n : ℝ) + 1)) hpos
    exact ⟨u (max N₁ N₂), η (max N₁ N₂), hN₁ _ (le_max_left _ _),
      hN₂ _ (le_max_right _ _), hmem _⟩
  choose u η hu_dist hη_dist hη_mem using hex
  rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_iff]
  have hw_dual : Tendsto (fun n ↦ innerSL ℝ (w n)) atTop (𝓝 (innerSL ℝ v)) :=
    ((innerSL ℝ : H →L[ℝ] StrongDual ℝ H).continuous.tendsto v).comp hw
  exact ⟨u, η, hη_mem, tendsto_of_dist_lt_one_div_succ ha hu_dist,
    tendsto_of_dist_lt_one_div_succ hw_dual hη_dist⟩

end ProximalNormalCone

section NormedProper

variable {H : Type*} [NormedAddCommGroup H] [ProperSpace H]

/-- Local nearest-point existence in a proper normed group: if `x₀ ∈ S`, `r > 0`, and
`S ∩ closedBall x₀ r` is closed, then every `x` with `dist x x₀ < r / 2` has a nonempty metric
projection onto `S`, and every nearest point `π` satisfies `dist π x₀ ≤ 2 * dist x x₀ < r`. -/
theorem nonempty_metricProjSet_of_isClosed_inter_closedBall
    {S : Set H} {x₀ : H} {r : ℝ} (hx₀ : x₀ ∈ S) (hr : 0 < r)
    (hcl : IsClosed (S ∩ closedBall x₀ r)) {x : H} (hx : dist x x₀ < r / 2) :
    (Metric.metricProjSet S x).Nonempty ∧
      ∀ π ∈ Metric.metricProjSet S x, dist π x₀ ≤ 2 * dist x x₀ ∧ dist π x₀ < r := by
  have hK_comp : IsCompact (S ∩ closedBall x₀ r) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset hcl inter_subset_right
  have hK_ne : (S ∩ closedBall x₀ r).Nonempty :=
    ⟨x₀, hx₀, mem_closedBall_self hr.le⟩
  have hcont : ContinuousOn (fun y : H ↦ dist x y) (S ∩ closedBall x₀ r) :=
    (continuous_const.dist continuous_id).continuousOn
  rcases hK_comp.exists_isMinOn hK_ne hcont with ⟨π₀, hπ₀_mem, hπ₀_min⟩
  have hπ₀_proj : π₀ ∈ Metric.metricProjSet S x := by
    rw [Metric.mem_metricProjSet_iff]
    refine ⟨hπ₀_mem.1, fun y hy ↦ ?_⟩
    by_cases hyb : y ∈ closedBall x₀ r
    · exact hπ₀_min ⟨hy, hyb⟩
    · rw [mem_closedBall, not_le] at hyb
      have h₀ : dist x π₀ ≤ dist x x₀ := hπ₀_min ⟨hx₀, mem_closedBall_self hr.le⟩
      have htri : dist y x₀ ≤ dist x x₀ + dist x y := by
        linarith [dist_triangle y x x₀, dist_comm y x]
      linarith
  refine ⟨⟨π₀, hπ₀_proj⟩, fun π hπ ↦ ?_⟩
  have hmin := Metric.mem_metricProjSet_iff.mp hπ
  have hle : dist x π ≤ dist x x₀ := hmin.2 x₀ hx₀
  have htri : dist π x₀ ≤ dist π x + dist x x₀ := dist_triangle π x x₀
  rw [dist_comm π x] at htri
  exact ⟨by linarith, by linarith⟩

end NormedProper

section InnerProductProper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a proper real inner product space, every primal Fréchet normal at a locally closed point
`x₀ ∈ S` is a limit of proximal normals along a sequence in `S` converging to `x₀`. -/
theorem exists_proximalNormalCone_tendsto_of_mem_innerFrechetNormalCone [ProperSpace H]
    {S : Set H} {x₀ v : H} (hx₀ : x₀ ∈ S)
    (hcl : ∃ r > (0 : ℝ), IsClosed (S ∩ closedBall x₀ r))
    (hv : v ∈ innerFrechetNormalCone S x₀) :
    ∃ a w : ℕ → H, (∀ n, a n ∈ S) ∧ Tendsto a atTop (𝓝 x₀) ∧ Tendsto w atTop (𝓝 v) ∧
      ∀ n, w n ∈ proximalNormalCone S (a n) := by
  classical
  rcases hcl with ⟨r, hr, hcl_r⟩
  let t : ℕ → ℝ := fun n ↦ r / (4 * (‖v‖ + 1) * ((n : ℝ) + 1))
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by
    dsimp [t]
    positivity
  have hdist_lt : ∀ n, dist (x₀ + t n • v) x₀ < r / 2 := by
    intro n
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos n).le]
    dsimp [t]
    have h3 : ‖v‖ ≤ (‖v‖ + 1) * ((n : ℝ) + 1) := by
      nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) n]
    have hden : (0 : ℝ) < 4 * (‖v‖ + 1) * ((n : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  have hex : ∀ n, ∃ a : H, a ∈ Metric.metricProjSet S (x₀ + t n • v) ∧
      dist a x₀ ≤ 2 * dist (x₀ + t n • v) x₀ := by
    intro n
    rcases nonempty_metricProjSet_of_isClosed_inter_closedBall hx₀ hr hcl_r (hdist_lt n) with
      ⟨⟨a, ha⟩, hbound⟩
    exact ⟨a, ha, (hbound a ha).1⟩
  choose a ha_proj ha_dist using hex
  let w : ℕ → H := fun n ↦ (t n)⁻¹ • ((x₀ + t n • v) - a n)
  have ha_mem : ∀ n, a n ∈ S := fun n ↦ Metric.metricProjSet_subset S _ (ha_proj n)
  have hw_mem : ∀ n, w n ∈ proximalNormalCone S (a n) := by
    intro n
    exact smul_mem_proximalNormalCone (inv_nonneg.mpr (ht_pos n).le)
      (sub_mem_proximalNormalCone_of_mem_metricProjSet (ha_proj n))
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    have hconst : Tendsto (fun n : ℕ ↦ (r / (4 * (‖v‖ + 1))) * (1 / ((n : ℝ) + 1)))
        atTop (𝓝 ((r / (4 * (‖v‖ + 1))) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at hconst
    exact hconst.congr fun n ↦ by
      dsimp [t]
      field_simp
  have ha_lim : Tendsto a atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using ht_zero.mul_const (2 * ‖v‖))
    have hd : dist (x₀ + t n • v) x₀ = t n * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos n).le]
    linarith [ha_dist n]
  refine ⟨a, w, ha_mem, ha_lim, ?_, hw_mem⟩
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hv_fr := (mem_innerFrechetNormalCone_iff_exists_pos.mp hv).2 (ε / 4) (by positivity)
  rcases hv_fr with ⟨δ, hδ, hδ_ineq⟩
  rcases (Metric.tendsto_atTop.mp ha_lim) δ hδ with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hmin := Metric.mem_metricProjSet_iff_norm.mp (ha_proj n)
  have hle_norm : ‖(x₀ + t n • v) - a n‖ ≤ ‖(x₀ + t n • v) - x₀‖ := hmin.2 x₀ hx₀
  have hsq : ‖t n • v - (a n - x₀)‖ ^ 2 ≤ ‖t n • v‖ ^ 2 := by
    calc
      ‖t n • v - (a n - x₀)‖ ^ 2 = ‖(x₀ + t n • v) - a n‖ ^ 2 := by
        congr 2
        abel
      _ ≤ ‖(x₀ + t n • v) - x₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
      _ = ‖t n • v‖ ^ 2 := by rw [add_sub_cancel_left]
  rw [norm_sub_sq_real, real_inner_smul_left] at hsq
  have han_δ : ‖a n - x₀‖ < δ := by
    simpa [dist_eq_norm] using hN n hn
  have hfr_n : ⟪v, a n - x₀⟫_ℝ ≤ (ε / 4) * ‖a n - x₀‖ := hδ_ineq (a n) (ha_mem n) han_δ
  have hsq_bound : ‖a n - x₀‖ ^ 2 ≤ ((ε / 2) * t n) * ‖a n - x₀‖ := by
    have hmul := mul_le_mul_of_nonneg_left hfr_n (by positivity : 0 ≤ 2 * t n)
    linarith
  have han_bound : ‖a n - x₀‖ ≤ (ε / 2) * t n := by
    by_cases hzero : ‖a n - x₀‖ = 0
    · rw [hzero]
      positivity
    · have hpos_an : 0 < ‖a n - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      nlinarith
  have hw_sub : w n - v = -((t n)⁻¹ • (a n - x₀)) := by
    dsimp [w]
    have hsplit : (x₀ + t n • v) - a n = t n • v - (a n - x₀) := by abel
    rw [hsplit, smul_sub, inv_smul_smul₀ (ht_pos n).ne']
    abel
  rw [hw_sub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le),
    inv_mul_lt_iff₀ (ht_pos n)]
  nlinarith [ht_pos n]

/-- In a proper real inner product space, whenever `S ∩ closedBall x₀ r` is closed for some
`r > 0`, the primal limiting normal cone `VariationalAnalysis.innerLimitingNormalCone S x₀`
coincides with the sequential limits of `proximalNormalCone S`. -/
theorem mem_innerLimitingNormalCone_iff_exists_proximalNormalCone_seq [ProperSpace H]
    {S : Set H} {x₀ v : H}
    (hcl : ∃ r > (0 : ℝ), IsClosed (S ∩ closedBall x₀ r)) :
    v ∈ innerLimitingNormalCone S x₀ ↔
      ∃ a w : ℕ → H, (∀ n, a n ∈ S) ∧ Tendsto a atTop (𝓝 x₀) ∧ Tendsto w atTop (𝓝 v) ∧
        ∀ n, w n ∈ proximalNormalCone S (a n) := by
  classical
  constructor
  · intro hv
    rcases hcl with ⟨r, hr, hcl_r⟩
    rcases (mem_innerLimitingNormalCone_iff_exists_seq (S := S) (x := x₀) (v := v)).mp hv with
      ⟨u, z, hu_mem, hu_lim, hz_lim, hz_fr⟩
    rcases (Metric.tendsto_atTop.mp hu_lim) (r / 2) (half_pos hr) with ⟨N₀, hN₀⟩
    have hex : ∀ k : ℕ, ∃ a w : H, a ∈ S ∧
        dist a (u (k + N₀)) < 1 / ((k : ℝ) + 1) ∧
        dist w (z (k + N₀)) < 1 / ((k : ℝ) + 1) ∧
        w ∈ proximalNormalCone S a := by
      intro k
      have hu_close : dist (u (k + N₀)) x₀ < r / 2 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hsub_ball : closedBall (u (k + N₀)) (r / 2) ⊆ closedBall x₀ r := by
        intro y hy
        rw [mem_closedBall] at hy ⊢
        calc
          dist y x₀ ≤ dist y (u (k + N₀)) + dist (u (k + N₀)) x₀ := dist_triangle _ _ _
          _ ≤ r / 2 + r / 2 := add_le_add hy hu_close.le
          _ = r := add_halves r
      have hcl_uk : IsClosed (S ∩ closedBall (u (k + N₀)) (r / 2)) := by
        have heq : S ∩ closedBall (u (k + N₀)) (r / 2) =
            (S ∩ closedBall x₀ r) ∩ closedBall (u (k + N₀)) (r / 2) := by
          ext y
          exact ⟨fun ⟨hyS, hyB⟩ ↦ ⟨⟨hyS, hsub_ball hyB⟩, hyB⟩, fun ⟨⟨hyS, _⟩, hyB⟩ ↦ ⟨hyS, hyB⟩⟩
        rw [heq]
        exact hcl_r.inter isClosed_closedBall
      rcases exists_proximalNormalCone_tendsto_of_mem_innerFrechetNormalCone
          (hu_mem (k + N₀)) ⟨r / 2, half_pos hr, hcl_uk⟩ (hz_fr (k + N₀)) with
        ⟨ak, wk, hak_mem, hak_lim, hwk_lim, hwk_prox⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rcases (Metric.tendsto_atTop.mp hak_lim) (1 / ((k : ℝ) + 1)) hpos with ⟨M₁, hM₁⟩
      rcases (Metric.tendsto_atTop.mp hwk_lim) (1 / ((k : ℝ) + 1)) hpos with ⟨M₂, hM₂⟩
      exact ⟨ak (max M₁ M₂), wk (max M₁ M₂), hak_mem _,
        hM₁ _ (le_max_left _ _), hM₂ _ (le_max_right _ _), hwk_prox _⟩
    choose a w ha_mem ha_dist hw_dist hw_prox using hex
    have hu_shift : Tendsto (fun k ↦ u (k + N₀)) atTop (𝓝 x₀) :=
      (tendsto_add_atTop_iff_nat N₀).mpr hu_lim
    have hz_shift : Tendsto (fun k ↦ z (k + N₀)) atTop (𝓝 v) :=
      (tendsto_add_atTop_iff_nat N₀).mpr hz_lim
    exact ⟨a, w, ha_mem, tendsto_of_dist_lt_one_div_succ hu_shift ha_dist,
      tendsto_of_dist_lt_one_div_succ hz_shift hw_dist, hw_prox⟩
  · rintro ⟨a, w, ha_mem, ha_lim, hw_lim, hw_prox⟩
    rw [mem_innerLimitingNormalCone_iff_exists_seq]
    exact ⟨a, w, ha_mem, ha_lim, hw_lim,
      fun n ↦ proximalNormalCone_subset_innerFrechetNormalCone S (a n) (hw_prox n)⟩

/-- Interior characterization of the limiting normal cone in a proper real inner product space:
at a locally closed point `x₀ ∈ S`, `innerLimitingNormalCone S x₀ = {0}` if and only if
`x₀ ∈ interior S`. -/
theorem innerLimitingNormalCone_eq_singleton_zero_iff_mem_interior [ProperSpace H]
    {S : Set H} {x₀ : H} (hx₀ : x₀ ∈ S)
    (hcl : ∃ r > (0 : ℝ), IsClosed (S ∩ closedBall x₀ r)) :
    innerLimitingNormalCone S x₀ = {0} ↔ x₀ ∈ interior S := by
  classical
  constructor
  · intro hzero
    by_contra hx_not_int
    rcases hcl with ⟨r, hr, hcl_r⟩
    have hex_y : ∀ n : ℕ, ∃ y : H, dist y x₀ < r / (2 * ((n : ℝ) + 1)) ∧ y ∉ S := by
      intro n
      have hpos : 0 < r / (2 * ((n : ℝ) + 1)) := by positivity
      by_contra hsub
      push Not at hsub
      apply hx_not_int
      rw [mem_interior]
      exact ⟨ball x₀ (r / (2 * ((n : ℝ) + 1))), fun y hy ↦ hsub y hy, isOpen_ball,
        mem_ball_self hpos⟩
    choose y hy_dist hy_notMem using hex_y
    have hy_half : ∀ n, dist (y n) x₀ < r / 2 := by
      intro n
      have hle : r / (2 * ((n : ℝ) + 1)) ≤ r / 2 := by
        apply div_le_div_of_nonneg_left hr.le (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (hy_dist n).trans_le hle
    have hex_a : ∀ n, ∃ a : H, a ∈ Metric.metricProjSet S (y n) ∧
        dist a x₀ ≤ 2 * dist (y n) x₀ := by
      intro n
      rcases nonempty_metricProjSet_of_isClosed_inter_closedBall hx₀ hr hcl_r (hy_half n) with
        ⟨⟨a, ha⟩, hbound⟩
      exact ⟨a, ha, (hbound a ha).1⟩
    choose a ha_proj ha_dist using hex_a
    have ha_mem : ∀ n, a n ∈ S := fun n ↦ Metric.metricProjSet_subset S _ (ha_proj n)
    have hne : ∀ n, y n - a n ≠ 0 := by
      intro n hsub_eq
      exact hy_notMem n (sub_eq_zero.mp hsub_eq ▸ ha_mem n)
    let w : ℕ → H := fun n ↦ ‖y n - a n‖⁻¹ • (y n - a n)
    have hw_sphere : ∀ n, w n ∈ sphere (0 : H) 1 := by
      intro n
      rw [mem_sphere_zero_iff_norm]
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne n))]
    have hw_lim_cone : ∀ n, w n ∈ innerLimitingNormalCone S (a n) := by
      intro n
      exact proximalNormalCone_subset_innerLimitingNormalCone S (a n)
        (smul_mem_proximalNormalCone (inv_nonneg.mpr (norm_nonneg _))
          (sub_mem_proximalNormalCone_of_mem_metricProjSet (ha_proj n)))
    have ha_lim : Tendsto a atTop (𝓝 x₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hbound_zero : Tendsto (fun n : ℕ ↦ r * (1 / ((n : ℝ) + 1))) atTop (𝓝 (r * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at hbound_zero
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hbound_zero
      calc
        dist (a n) x₀ ≤ 2 * dist (y n) x₀ := ha_dist n
        _ ≤ 2 * (r / (2 * ((n : ℝ) + 1))) := by linarith [hy_dist n]
        _ = r * (1 / ((n : ℝ) + 1)) := by field_simp
    rcases (isCompact_sphere (0 : H) 1).tendsto_subseq hw_sphere with ⟨w₀, hw₀_sp, φ, hφ, hw₀_lim⟩
    have hw₀_mem : w₀ ∈ innerLimitingNormalCone S x₀ :=
      mem_innerLimitingNormalCone_of_seq_tendsto
        (ha_lim.comp hφ.tendsto_atTop) hw₀_lim (fun k ↦ hw_lim_cone (φ k))
    rw [hzero, mem_singleton_iff] at hw₀_mem
    rw [mem_sphere_zero_iff_norm, hw₀_mem, norm_zero] at hw₀_sp
    exact zero_ne_one hw₀_sp
  · intro hx_int
    ext v
    rw [mem_singleton_iff]
    constructor
    · intro hv
      rcases (mem_innerLimitingNormalCone_iff_exists_seq (S := S) (x := x₀) (v := v)).mp hv with
        ⟨u, z, _, hu_lim, hz_lim, hz_fr⟩
      have hopen : interior S ∈ 𝓝 x₀ := isOpen_interior.mem_nhds hx_int
      have hev_zero : (fun _ : ℕ ↦ (0 : H)) =ᶠ[atTop] z := by
        filter_upwards [hu_lim.eventually hopen] with n hun
        have hS_nhds : S ∈ 𝓝 (u n) := Filter.mem_of_superset
          (isOpen_interior.mem_nhds hun) interior_subset
        have hfr_zero : frechetNormalCone S (u n) = {0} :=
          frechetNormalCone_eq_singleton_zero_of_mem_nhds hS_nhds
        have hmem := mem_innerFrechetNormalCone_iff.mp (hz_fr n)
        rw [hfr_zero, mem_singleton_iff] at hmem
        exact ((innerSL_inj (𝕜 := ℝ) (x := z n) (y := (0 : H))).mp (by simpa using hmem)).symm
      exact tendsto_nhds_unique hz_lim (tendsto_const_nhds.congr' hev_zero)
    · rintro rfl
      exact innerFrechetNormalCone_subset_innerLimitingNormalCone S x₀
        (zero_mem_innerFrechetNormalCone_iff.mpr hx₀)

/-- Polar characterization of `VariationalAnalysis.innerLimitingNormalCone S x₀` when `S ∩ V` is
convex on a neighborhood `V ∈ 𝓝 x₀` of `x₀ ∈ S`. -/
theorem innerLimitingNormalCone_eq_of_convex_inter {S V : Set H} {x₀ : H}
    (hx₀ : x₀ ∈ S) (hV : V ∈ 𝓝 x₀) (hconv : Convex ℝ (S ∩ V)) :
    innerLimitingNormalCone S x₀ = {v : H | ∀ y ∈ S ∩ V, ⟪v, y - x₀⟫_ℝ ≤ 0} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv y hy
    rcases hv with ⟨u, η, hη_fr, hu_lim, hη_lim⟩
    have hev_V : ∀ᶠ n in atTop, u n ∈ S ∩ V := by
      filter_upwards [hu_lim.eventually hV] with n hun
      exact ⟨(hη_fr n).1, hun⟩
    have hev_nonpos : ∀ᶠ n in atTop, (η n) (y - u n) ≤ 0 := by
      filter_upwards [hev_V] with n hun
      by_contra hpos
      push Not at hpos
      have hyu_ne : ‖y - u n‖ ≠ 0 := by
        intro h0
        rw [norm_eq_zero.mp h0, map_zero] at hpos
        exact lt_irrefl 0 hpos
      set ε : ℝ := (η n) (y - u n) / (2 * ‖y - u n‖)
      have hε : 0 < ε := div_pos hpos (by positivity)
      rcases (mem_frechetNormalCone_iff_exists_pos.mp (hη_fr n)).2 ε hε with ⟨δ, hδ, hδ_ineq⟩
      set t : ℝ := min (1 / 2) (δ / (2 * ‖y - u n‖))
      have ht_pos : 0 < t := lt_min (by positivity) (div_pos hδ (by positivity))
      have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hcomb_mem : ((1 - t) • u n + t • y) ∈ S ∩ V :=
        hconv hun hy (by linarith) ht_pos.le (by linarith)
      have hdiff_eq : ((1 - t) • u n + t • y) - u n = t • (y - u n) := by module
      have hnorm_lt : ‖((1 - t) • u n + t • y) - u n‖ < δ := by
        rw [hdiff_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have ht_le : t ≤ δ / (2 * ‖y - u n‖) := min_le_right _ _
        calc
          t * ‖y - u n‖ ≤ (δ / (2 * ‖y - u n‖)) * ‖y - u n‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ
      have hineq := hδ_ineq _ hcomb_mem.1 hnorm_lt
      rw [hdiff_eq, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hineq
      have hmul_le : (η n) (y - u n) ≤ ε * ‖y - u n‖ := by
        have hrew : ε * (t * ‖y - u n‖) = t * (ε * ‖y - u n‖) := by ring
        rw [hrew] at hineq
        exact le_of_mul_le_mul_left hineq ht_pos
      have heps_val : ε * ‖y - u n‖ = (η n) (y - u n) / 2 := by
        dsimp [ε]
        field_simp
      linarith
    have hcont_eval : Tendsto (fun n ↦ (η n) (y - u n)) atTop (𝓝 ((innerSL ℝ v) (y - x₀))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdiff_zero : Tendsto
          (fun n ↦ ‖η n - innerSL ℝ v‖ * ‖y - u n‖ + ‖innerSL ℝ v‖ * ‖x₀ - u n‖)
          atTop (𝓝 (0 * ‖y - x₀‖ + ‖innerSL ℝ v‖ * 0)) := by
        refine Tendsto.add ?_ ?_
        · exact (tendsto_iff_norm_sub_tendsto_zero.mp hη_lim).mul
            (tendsto_const_nhds.sub hu_lim).norm
        · exact tendsto_const_nhds.mul
            (by simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim))
      rw [zero_mul, mul_zero, add_zero] at hdiff_zero
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiff_zero
      have hsplit : (η n) (y - u n) - (innerSL ℝ v) (y - x₀) =
          (η n - innerSL ℝ v) (y - u n) + (innerSL ℝ v) (x₀ - u n) := by
        simp only [sub_apply, map_sub]
        ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add
        ((η n - innerSL ℝ v).le_opNorm (y - u n))
        ((innerSL ℝ v).le_opNorm (x₀ - u n)))
    exact le_of_tendsto hcont_eval hev_nonpos
  · intro hpolar
    refine innerFrechetNormalCone_subset_innerLimitingNormalCone S x₀ ?_
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    rcases Metric.mem_nhds_iff.mp hV with ⟨δ, hδ, hball_sub⟩
    refine ⟨hx₀, fun ε hε ↦ ⟨δ, hδ, fun y hy hdist ↦ ?_⟩⟩
    have hyV : y ∈ V := hball_sub (by simpa [mem_ball, dist_eq_norm] using hdist)
    calc
      ⟪v, y - x₀⟫_ℝ ≤ 0 := hpolar y ⟨hy, hyV⟩
      _ ≤ ε * ‖y - x₀‖ := mul_nonneg hε.le (norm_nonneg _)

end InnerProductProper

section InnerProductStrictInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If the line `ℝ ∙ u` is contained in `S`, then every proximal normal `w` to `S` at `0` is
orthogonal to `u`. -/
theorem inner_eq_zero_of_mem_proximalNormalCone_of_span_subset
    {S : Set H} {u w : H} (hsub : (ℝ ∙ u : Set H) ⊆ S)
    (hw : w ∈ proximalNormalCone S 0) :
    ⟪w, u⟫_ℝ = 0 := by
  rcases mem_proximalNormalCone_iff_exists_pos_norm_sq.mp hw with ⟨_, σ, hσ, hquad⟩
  have hle_zero : ∀ z : H, (∀ t : ℝ, t • z ∈ S) → ⟪w, z⟫_ℝ ≤ 0 := by
    intro z hz
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let t : ℝ := ε / (σ * ‖z‖ ^ 2 + 1)
    have ht : 0 < t := div_pos hε (by positivity)
    have h1 := hquad (t • z) (hz t)
    rw [sub_zero, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at h1
    have h2 : ⟪w, z⟫_ℝ ≤ σ * t * ‖z‖ ^ 2 := by
      have hrew : σ * (t ^ 2 * ‖z‖ ^ 2) = t * (σ * t * ‖z‖ ^ 2) := by ring
      rw [hrew] at h1
      exact le_of_mul_le_mul_left h1 ht
    have h3 : σ * t * ‖z‖ ^ 2 ≤ ε := by
      have hden : 0 < σ * ‖z‖ ^ 2 + 1 := by positivity
      have hnum : σ * t * ‖z‖ ^ 2 = ε * ((σ * ‖z‖ ^ 2) / (σ * ‖z‖ ^ 2 + 1)) := by
        dsimp [t]
        ring
      rw [hnum]
      exact mul_le_of_le_one_right hε.le ((div_le_one hden).2 (by linarith))
    exact h2.trans h3
  have hpos : ⟪w, u⟫_ℝ ≤ 0 :=
    hle_zero u fun t ↦ hsub (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self u))
  have hneg : ⟪w, -u⟫_ℝ ≤ 0 :=
    hle_zero (-u) fun t ↦ by
      have hmem : (-t) • u ∈ (ℝ ∙ u : Set H) :=
        Submodule.smul_mem _ (-t) (Submodule.mem_span_singleton_self u)
      simpa [smul_neg, neg_smul] using hsub hmem
  rw [inner_neg_right] at hneg
  linarith

/-- At the origin of the union of two lines `(ℝ ∙ u) ∪ (ℝ ∙ v)` in any real inner product space,
the proximal normal cone equals the orthogonal complement of `Submodule.span ℝ {u, v}`. -/
theorem proximalNormalCone_union_span_singleton_zero (u v : H) :
    proximalNormalCone ((ℝ ∙ u : Set H) ∪ (ℝ ∙ v : Set H)) 0 =
      ((Submodule.span ℝ ({u, v} : Set H))ᗮ : Set H) := by
  ext w
  simp only [SetLike.mem_coe, Submodule.mem_orthogonal]
  constructor
  · intro hw z hz
    have hwu : ⟪w, u⟫_ℝ = 0 :=
      inner_eq_zero_of_mem_proximalNormalCone_of_span_subset subset_union_left hw
    have hwv : ⟪w, v⟫_ℝ = 0 :=
      inner_eq_zero_of_mem_proximalNormalCone_of_span_subset subset_union_right hw
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun r x _ hx ↦ by
      rw [real_inner_smul_left, hx, mul_zero]) hz
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [real_inner_comm]; exact hwu
    · rw [real_inner_comm]; exact hwv
  · intro horth
    rw [mem_proximalNormalCone_iff_exists_pos_norm_sq]
    refine ⟨Or.inl (Submodule.zero_mem _), 1, zero_lt_one, fun y hy ↦ ?_⟩
    have hy0 : ⟪w, y⟫_ℝ = 0 := by
      rcases hy with hyu | hyv
      · rcases Submodule.mem_span_singleton.mp hyu with ⟨c, rfl⟩
        rw [real_inner_smul_right, real_inner_comm,
          horth u (Submodule.subset_span (Set.mem_insert u {v})), mul_zero]
      · rcases Submodule.mem_span_singleton.mp hyv with ⟨c, rfl⟩
        rw [real_inner_smul_right, real_inner_comm,
          horth v (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))),
          mul_zero]
    rw [sub_zero, hy0, one_mul]
    exact sq_nonneg ‖y‖

/-- When `u` and `v` span the real inner product space `H`, the proximal normal cone to
`(ℝ ∙ u) ∪ (ℝ ∙ v)` at `0` collapses to `{0}`. -/
theorem proximalNormalCone_union_span_singleton_zero_of_span_eq_top {u v : H}
    (hspan : Submodule.span ℝ ({u, v} : Set H) = ⊤) :
    proximalNormalCone ((ℝ ∙ u : Set H) ∪ (ℝ ∙ v : Set H)) 0 = {0} := by
  rw [proximalNormalCone_union_span_singleton_zero, hspan]
  ext w
  simp only [SetLike.mem_coe, Submodule.mem_orthogonal, Submodule.mem_top, forall_const,
    mem_singleton_iff]
  exact ⟨fun h ↦ inner_self_eq_zero.mp (h w), fun hw z ↦ by rw [hw, inner_zero_right]⟩

/-- Any nonzero vector `v` does not belong to the proximal normal cone to `(ℝ ∙ u) ∪ (ℝ ∙ v)` at
`0`. -/
theorem notMem_proximalNormalCone_union_span_singleton_zero {u v : H} (hv : v ≠ 0) :
    v ∉ proximalNormalCone ((ℝ ∙ u : Set H) ∪ (ℝ ∙ v : Set H)) 0 := fun hmem ↦
  hv (inner_self_eq_zero.mp
    (inner_eq_zero_of_mem_proximalNormalCone_of_span_subset subset_union_right hmem))

/-- If `u ≠ 0` and `⟪u, v⟫_ℝ = 0` in any real inner product space, then `v` belongs to the primal
limiting normal cone to `(ℝ ∙ u) ∪ (ℝ ∙ v)` at `0`. -/
theorem mem_innerLimitingNormalCone_union_span_singleton_zero {u v : H}
    (hu : u ≠ 0) (huv : ⟪u, v⟫_ℝ = 0) :
    v ∈ innerLimitingNormalCone ((ℝ ∙ u : Set H) ∪ (ℝ ∙ v : Set H)) 0 := by
  rw [mem_innerLimitingNormalCone_iff]
  let a : ℕ → H := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • u
  refine ⟨a, fun _ ↦ innerSL ℝ v, fun n ↦ ?_, ?_, tendsto_const_nhds⟩
  · rw [← mem_innerFrechetNormalCone_iff, mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨Or.inl (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)),
      fun ε hε ↦ ?_⟩
    let t : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have ht : 0 < t := by dsimp [t]; positivity
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨t * ‖u‖, mul_pos ht hu_pos, fun y hy hdist ↦ ?_⟩
    rcases hy with hyu | hyv
    · rcases Submodule.mem_span_singleton.mp hyu with ⟨c, rfl⟩
      have hsub : c • u - a n = (c - t) • u := by
        dsimp [a, t]
        rw [sub_smul]
      rw [hsub, real_inner_smul_right, real_inner_comm, huv, mul_zero]
      exact mul_nonneg hε.le (norm_nonneg _)
    · rcases Submodule.mem_span_singleton.mp hyv with ⟨c, rfl⟩
      exfalso
      have hvu : ⟪c • v, a n⟫_ℝ = 0 := by
        dsimp [a]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, huv, mul_zero,
          mul_zero]
      have hnorm_an : ‖a n‖ = t * ‖u‖ := by
        dsimp [a, t]
        rw [norm_smul, Real.norm_of_nonneg ht.le]
      have hsq : (t * ‖u‖) ^ 2 ≤ ‖c • v - a n‖ ^ 2 := by
        rw [norm_sub_sq_real, hvu, mul_zero, sub_zero, hnorm_an]
        linarith [sq_nonneg ‖c • v‖]
      have hlt : ‖c • v - a n‖ ^ 2 < (t * ‖u‖) ^ 2 := by
        nlinarith [norm_nonneg (c • v - a n), mul_pos ht hu_pos, hdist]
      linarith
  · simpa [a] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u

/-- Strict inclusion `proximalNormalCone S 0 ⊂ innerLimitingNormalCone S 0` for the union
`S = (ℝ ∙ u) ∪ (ℝ ∙ v)` of two orthogonal nonzero lines in any real inner product space. -/
theorem proximalNormalCone_ssubset_innerLimitingNormalCone_of_orthogonal {u v : H}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : ⟪u, v⟫_ℝ = 0) :
    proximalNormalCone ((ℝ ∙ u : Set H) ∪ (ℝ ∙ v : Set H)) 0 ⊂
      innerLimitingNormalCone ((ℝ ∙ u : Set H) ∪ (ℝ ∙ v : Set H)) 0 := by
  rw [ssubset_iff_subset_ne]
  refine ⟨proximalNormalCone_subset_innerLimitingNormalCone _ 0, fun heq ↦ ?_⟩
  exact notMem_proximalNormalCone_union_span_singleton_zero hv
    (heq ▸ mem_innerLimitingNormalCone_union_span_singleton_zero hu huv)

end InnerProductStrictInclusion

section CoordAxesInclusion

/-- At the origin of the union `coordAxesSet` of the coordinate axes in `EuclideanSpace ℝ (Fin 2)`,
the proximal normal cone is `{0}`. -/
@[simp]
theorem proximalNormalCone_coordAxesSet_zero :
    proximalNormalCone coordAxesSet 0 = {0} := by
  apply Subset.antisymm
  · intro v hv
    have hfr := proximalNormalCone_subset_innerFrechetNormalCone coordAxesSet 0 hv
    rw [mem_innerFrechetNormalCone_iff, frechetNormalCone_coordAxesSet_zero,
      mem_singleton_iff] at hfr
    exact (innerSL_inj (𝕜 := ℝ) (x := v) (y := (0 : EuclideanSpace ℝ (Fin 2)))).mp
      (by simpa using hfr)
  · rw [singleton_subset_iff, zero_mem_proximalNormalCone_iff]
    exact zero_mem_coordAxesSet

/-- Strict inclusion `proximalNormalCone coordAxesSet 0 ⊂ innerLimitingNormalCone coordAxesSet 0`
at the origin in `EuclideanSpace ℝ (Fin 2)`. -/
theorem proximalNormalCone_ssubset_innerLimitingNormalCone_coordAxesSet_zero :
    proximalNormalCone coordAxesSet 0 ⊂ innerLimitingNormalCone coordAxesSet 0 := by
  rw [ssubset_iff_subset_ne]
  refine ⟨proximalNormalCone_subset_innerLimitingNormalCone coordAxesSet 0, ?_⟩
  intro heq
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_mem : e₁ ∈ innerLimitingNormalCone coordAxesSet 0 := by
    rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_coordAxesSet_zero_iff]
    left
    change ⟪e₁, EuclideanSpace.single 0 1⟫_ℝ = 0
    rw [PiLp.inner_apply]
    simp [e₁]
  rw [← heq, proximalNormalCone_coordAxesSet_zero, mem_singleton_iff] at he₁_mem
  have h1 : e₁ 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congr_arg (fun u ↦ u 1) he₁_mem
  simp [e₁] at h1

end CoordAxesInclusion

section UniformlyProxRegular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A subset `S : Set H` is uniformly `ρ`-prox-regular (`ρ ∈ (0, +∞]`) if `S` is closed, `0 < ρ`,
and for all `x ∈ S`, `ζ ∈ proximalNormalCone S x`, and `x' ∈ S`,
`⟪ζ, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖ζ‖ / 2) * ‖x' - x‖ ^ 2`. -/
@[expose]
def IsUniformlyProxRegular (S : Set H) (ρ : ℝ≥0∞) : Prop :=
  IsClosed S ∧ 0 < ρ ∧
    ∀ x ∈ S, ∀ ζ ∈ proximalNormalCone S x, ∀ x' ∈ S,
      ⟪ζ, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖ζ‖ / 2) * ‖x' - x‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.IsUniformlyProxRegular`. -/
theorem isUniformlyProxRegular_def (S : Set H) (ρ : ℝ≥0∞) :
    IsUniformlyProxRegular S ρ =
      (IsClosed S ∧ 0 < ρ ∧
        ∀ x ∈ S, ∀ ζ ∈ proximalNormalCone S x, ∀ x' ∈ S,
          ⟪ζ, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖ζ‖ / 2) * ‖x' - x‖ ^ 2) :=
  rfl

/-- Logical characterization of `PaperLib.Optimization.IsUniformlyProxRegular`. -/
@[grind =]
theorem isUniformlyProxRegular_iff {S : Set H} {ρ : ℝ≥0∞} :
    IsUniformlyProxRegular S ρ ↔
      IsClosed S ∧ 0 < ρ ∧
        ∀ x ∈ S, ∀ ζ ∈ proximalNormalCone S x, ∀ x' ∈ S,
          ⟪ζ, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖ζ‖ / 2) * ‖x' - x‖ ^ 2 :=
  Iff.rfl

/-- Every uniformly `ρ`-prox-regular set is closed. -/
theorem IsUniformlyProxRegular.isClosed {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) : IsClosed S :=
  hS.1

/-- The prox-regularity radius `ρ` of a uniformly `ρ`-prox-regular set is strictly positive. -/
theorem IsUniformlyProxRegular.pos {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) : 0 < ρ :=
  hS.2.1

/-- Quadratic normal inequality for a uniformly `ρ`-prox-regular set. -/
theorem IsUniformlyProxRegular.inner_le {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) {x : H} (hx : x ∈ S) {ζ : H}
    (hζ : ζ ∈ proximalNormalCone S x) {x' : H} (hx' : x' ∈ S) :
    ⟪ζ, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖ζ‖ / 2) * ‖x' - x‖ ^ 2 :=
  hS.2.2 x hx ζ hζ x' hx'

/-- Monotonicity of uniform prox-regularity with respect to decreasing radius `0 < ρ₁ ≤ ρ₂`. -/
theorem IsUniformlyProxRegular.mono {S : Set H} {ρ₁ ρ₂ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ₂) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    IsUniformlyProxRegular S ρ₁ := by
  refine ⟨hS.isClosed, hρ₁, fun x hx ζ hζ x' hx' ↦ ?_⟩
  have hinv_le : ρ₂⁻¹ ≤ ρ₁⁻¹ := ENNReal.inv_le_inv.mpr hρ
  have hinv_top : ρ₁⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hρ₁.ne'
  have htoReal_le : (ρ₂⁻¹).toReal ≤ (ρ₁⁻¹).toReal := ENNReal.toReal_mono hinv_top hinv_le
  refine (hS.inner_le hx hζ hx').trans ?_
  gcongr

/-- Every closed convex subset `S` is uniformly `ρ`-prox-regular for any `0 < ρ` (including
`ρ = ⊤`). -/
theorem isUniformlyProxRegular_of_convex {S : Set H} (hclosed : IsClosed S)
    (hconv : Convex ℝ S) {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    IsUniformlyProxRegular S ρ := by
  refine ⟨hclosed, hρ, fun x _hx ζ hζ x' hx' ↦ ?_⟩
  rw [proximalNormalCone_eq_normalCone_of_convex hconv, mem_normalCone_iff] at hζ
  have hnonneg : 0 ≤ ((ρ⁻¹).toReal * ‖ζ‖ / 2) * ‖x' - x‖ ^ 2 := by
    have := ENNReal.toReal_nonneg (a := ρ⁻¹)
    positivity
  exact (hζ.2 x' hx').trans hnonneg

/-- Translation invariance of uniform `ρ`-prox-regularity. -/
theorem isUniformlyProxRegular_translate_iff (S : Set H) (z : H) (ρ : ℝ≥0∞) :
    IsUniformlyProxRegular ((· + z) '' S) ρ ↔ IsUniformlyProxRegular S ρ := by
  have hclosed_iff : IsClosed ((· + z) '' S) ↔ IsClosed S := by
    simpa [Homeomorph.addRight] using (Homeomorph.addRight z).isClosed_image (s := S)
  simp only [isUniformlyProxRegular_iff, hclosed_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx ζ hζ x' hx'
    have hmem : ζ ∈ proximalNormalCone ((· + z) '' S) (x + z) :=
      (proximalNormalCone_translate S x z ζ).mpr hζ
    simpa [add_sub_add_right_eq_sub] using
      h (x + z) (mem_image_of_mem _ hx) ζ hmem (x' + z) (mem_image_of_mem _ hx')
  · rintro h _ ⟨x, hx, rfl⟩ ζ hζ _ ⟨x', hx', rfl⟩
    rw [proximalNormalCone_translate] at hζ
    simpa [add_sub_add_right_eq_sub] using h x hx ζ hζ x' hx'

/-- Forward Colombo–Thibault hypomonotonicity: if `S` is uniformly `ρ`-prox-regular, then the
truncated proximal normal map `x ↦ proximalNormalCone S x ∩ Metric.closedBall 0 1` is
`(ρ⁻¹).toReal`-hypomonotone. -/
theorem IsUniformlyProxRegular.hypomonotone {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) :
    ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ := by
  intro x₁ hx₁ v₁ ⟨hv₁_cone, hv₁_ball⟩ x₂ hx₂ v₂ ⟨hv₂_cone, hv₂_ball⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv₁_ball hv₂_ball
  have h1 : ⟪v₁, x₂ - x₁⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖v₁‖ / 2) * ‖x₂ - x₁‖ ^ 2 :=
    hS.inner_le hx₁ hv₁_cone hx₂
  have h2 : ⟪v₂, x₁ - x₂⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖v₂‖ / 2) * ‖x₁ - x₂‖ ^ 2 :=
    hS.inner_le hx₂ hv₂_cone hx₁
  have htoReal_nn : 0 ≤ (ρ⁻¹).toReal := ENNReal.toReal_nonneg
  have h1' : ⟪v₁, x₂ - x₁⟫_ℝ ≤ ((ρ⁻¹).toReal / 2) * ‖x₁ - x₂‖ ^ 2 := by
    rw [norm_sub_rev] at h1
    exact h1.trans (by
      have := mul_le_mul_of_nonneg_left hv₁_ball htoReal_nn
      nlinarith [sq_nonneg ‖x₁ - x₂‖])
  have h2' : ⟪v₂, x₁ - x₂⟫_ℝ ≤ ((ρ⁻¹).toReal / 2) * ‖x₁ - x₂‖ ^ 2 :=
    h2.trans (by
      have := mul_le_mul_of_nonneg_left hv₂_ball htoReal_nn
      nlinarith [sq_nonneg ‖x₁ - x₂‖])
  have hcomb : -⟪v₁ - v₂, x₁ - x₂⟫_ℝ = ⟪v₁, x₂ - x₁⟫_ℝ + ⟪v₂, x₁ - x₂⟫_ℝ := by
    rw [inner_sub_left, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right]
    ring
  linarith

end UniformlyProxRegular

section TubeSets

variable {V : Type*} [PseudoMetricSpace V]

/-- Open `γ`-tubular neighborhood `{x | Metric.infDist x S < γ}` of a set `S`. -/
@[expose]
noncomputable def tubeSet (S : Set V) (γ : ℝ) : Set V :=
  {x : V | Metric.infDist x S < γ}

/-- Closed `γ`-tubular neighborhood `{x | Metric.infDist x S ≤ γ}` of a set `S`. -/
@[expose]
noncomputable def closedTubeSet (S : Set V) (γ : ℝ) : Set V :=
  {x : V | Metric.infDist x S ≤ γ}

/-- Membership characterization for `PaperLib.Optimization.tubeSet`. -/
@[simp]
theorem mem_tubeSet_iff {S : Set V} {γ : ℝ} {x : V} :
    x ∈ tubeSet S γ ↔ Metric.infDist x S < γ :=
  Iff.rfl

/-- Membership characterization for `PaperLib.Optimization.closedTubeSet`. -/
@[simp]
theorem mem_closedTubeSet_iff {S : Set V} {γ : ℝ} {x : V} :
    x ∈ closedTubeSet S γ ↔ Metric.infDist x S ≤ γ :=
  Iff.rfl

/-- Every open `γ`-tubular neighborhood is contained in the closed `γ`-tubular neighborhood. -/
theorem tubeSet_subset_closedTubeSet (S : Set V) (γ : ℝ) :
    tubeSet S γ ⊆ closedTubeSet S γ :=
  fun _ hx ↦ mem_closedTubeSet_iff.mpr (le_of_lt (mem_tubeSet_iff.mp hx))

/-- Monotonicity of `tubeSet S γ` in the tube radius `γ`. -/
@[gcongr]
theorem tubeSet_mono {S : Set V} {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    tubeSet S γ₁ ⊆ tubeSet S γ₂ :=
  fun _ hx ↦ mem_tubeSet_iff.mpr (lt_of_lt_of_le (mem_tubeSet_iff.mp hx) h)

/-- Monotonicity of `closedTubeSet S γ` in the tube radius `γ`. -/
@[gcongr]
theorem closedTubeSet_mono {S : Set V} {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    closedTubeSet S γ₁ ⊆ closedTubeSet S γ₂ :=
  fun _ hx ↦ mem_closedTubeSet_iff.mpr (le_trans (mem_closedTubeSet_iff.mp hx) h)

/-- Any set `S` is contained in its closed `γ`-tubular neighborhood for `0 ≤ γ`. -/
theorem subset_closedTubeSet_of_nonneg {S : Set V} {γ : ℝ} (hγ : 0 ≤ γ) :
    S ⊆ closedTubeSet S γ := by
  intro x hx
  rw [mem_closedTubeSet_iff, Metric.infDist_zero_of_mem hx]
  exact hγ

/-- Any set `S` is contained in its open `γ`-tubular neighborhood for `0 < γ`. -/
theorem subset_tubeSet_of_pos {S : Set V} {γ : ℝ} (hγ : 0 < γ) :
    S ⊆ tubeSet S γ := by
  intro x hx
  rw [mem_tubeSet_iff, Metric.infDist_zero_of_mem hx]
  exact hγ

end TubeSets

section ProximallySmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A closed nonempty set `S` in a real inner product space is `γ`-proximally smooth (`γ > 0`)
if its extended Federer reach is at least `γ`
(`ENNReal.ofReal γ ≤ Metric.federerReachEdist S`). -/
@[expose]
def IsProximallySmooth (S : Set H) (γ : ℝ) : Prop :=
  0 < γ ∧ S.Nonempty ∧ IsClosed S ∧ ENNReal.ofReal γ ≤ Metric.federerReachEdist S

/-- Definitional equality for `PaperLib.Optimization.IsProximallySmooth`. -/
theorem isProximallySmooth_def (S : Set H) (γ : ℝ) :
    IsProximallySmooth S γ =
      (0 < γ ∧ S.Nonempty ∧ IsClosed S ∧ ENNReal.ofReal γ ≤ Metric.federerReachEdist S) :=
  rfl

/-- Logical characterization of `PaperLib.Optimization.IsProximallySmooth`. -/
theorem isProximallySmooth_iff {S : Set H} {γ : ℝ} :
    IsProximallySmooth S γ ↔
      0 < γ ∧ S.Nonempty ∧ IsClosed S ∧ ENNReal.ofReal γ ≤ Metric.federerReachEdist S :=
  Iff.rfl

/-- Positivity of the radius `γ` for a `γ`-proximally smooth set. -/
theorem IsProximallySmooth.pos {S : Set H} {γ : ℝ} (h : IsProximallySmooth S γ) : 0 < γ :=
  h.1

/-- Nonemptiness of a `γ`-proximally smooth set. -/
theorem IsProximallySmooth.nonempty {S : Set H} {γ : ℝ} (h : IsProximallySmooth S γ) :
    S.Nonempty :=
  h.2.1

/-- Closedness of a `γ`-proximally smooth set. -/
theorem IsProximallySmooth.isClosed {S : Set H} {γ : ℝ} (h : IsProximallySmooth S γ) :
    IsClosed S :=
  h.2.2.1

/-- Lower bound `ENNReal.ofReal γ ≤ Metric.federerReachEdist S` for a `γ`-proximally smooth
set. -/
theorem IsProximallySmooth.le_federerReachEdist {S : Set H} {γ : ℝ}
    (h : IsProximallySmooth S γ) : ENNReal.ofReal γ ≤ Metric.federerReachEdist S :=
  h.2.2.2

/-- Downward monotonicity of proximal smoothness in the radius `γ`. -/
theorem IsProximallySmooth.mono {S : Set H} {γ₁ γ₂ : ℝ} (h : IsProximallySmooth S γ₂)
    (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) : IsProximallySmooth S γ₁ :=
  ⟨hγ₁, h.nonempty, h.isClosed, (ENNReal.ofReal_le_ofReal hle).trans h.le_federerReachEdist⟩

/-- Every nonempty closed convex set is `γ`-proximally smooth for any `γ > 0`. -/
theorem IsProximallySmooth.of_convex {S : Set H} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) {γ : ℝ} (hγ : 0 < γ) : IsProximallySmooth S γ :=
  ⟨hγ, hne, hclosed, (Metric.federerReachEdist_eq_top_of_convex hconv) ▸ le_top⟩

/-- Every point in the open `γ`-tube of a `γ`-proximally smooth set admits a unique nearest
point in `S`. -/
theorem IsProximallySmooth.tubeSet_subset_unpSet [ProperSpace H] {S : Set H} {γ : ℝ}
    (h : IsProximallySmooth S γ) : tubeSet S γ ⊆ Metric.unpSet S :=
  Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist h.nonempty h.isClosed
    h.le_federerReachEdist

/-- In a `2 * γ`-proximally smooth set `S`, the closed `γ`-tube lies inside
`Metric.unpSet S`. -/
theorem IsProximallySmooth.closedTubeSet_subset_unpSet [ProperSpace H] {S : Set H} {γ : ℝ}
    (h : IsProximallySmooth S (2 * γ)) : closedTubeSet S γ ⊆ Metric.unpSet S := by
  have hγ : 0 < γ := by linarith [h.pos]
  intro x hx
  rw [mem_closedTubeSet_iff] at hx
  exact h.tubeSet_subset_unpSet (lt_of_le_of_lt hx (by linarith))

/-- Every point `x` in the closed `γ`-tube of a `2 * γ`-proximally smooth set `S` projects onto
`Metric.nearestPointProj S x ∈ S`. -/
theorem IsProximallySmooth.nearestPointProj_mem_of_mem_closedTubeSet [ProperSpace H]
    {S : Set H} {γ : ℝ} (h : IsProximallySmooth S (2 * γ)) {x : H}
    (hx : x ∈ closedTubeSet S γ) : Metric.nearestPointProj S x ∈ S :=
  Metric.nearestPointProj_mem_of_mem_unpSet (h.closedTubeSet_subset_unpSet hx)

/-- Distance bound `‖x - Metric.nearestPointProj S x‖ ≤ γ` on `closedTubeSet S γ`. -/
theorem IsProximallySmooth.norm_sub_nearestPointProj_le [ProperSpace H] {S : Set H} {γ : ℝ}
    (h : IsProximallySmooth S (2 * γ)) {x : H} (hx : x ∈ closedTubeSet S γ) :
    ‖x - Metric.nearestPointProj S x‖ ≤ γ := by
  have hunp := h.closedTubeSet_subset_unpSet hx
  rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hunp]
  exact hx

/-- **Clarke–Stern–Wolenski normal inequality**: for a `2 * γ`-proximally smooth set `S` in a
real inner product space, every `x ∈ S`, `v ∈ proximalNormalCone S x`, and `y ∈ S`
satisfy `⟪v, y - x⟫_ℝ ≤ (‖v‖ / (4 * γ)) * ‖y - x‖ ^ 2`. -/
theorem IsProximallySmooth.normal_ineq {S : Set H} {γ : ℝ} (h : IsProximallySmooth S (2 * γ))
    {x v y : H} (hx : x ∈ S) (hv : v ∈ proximalNormalCone S x) (hy : y ∈ S) :
    ⟪v, y - x⟫_ℝ ≤ (‖v‖ / (4 * γ)) * ‖y - x‖ ^ 2 := by
  have hinner := (Metric.ofReal_le_federerReachEdist_iff_inner_le h.pos).mp
    h.le_federerReachEdist x hx y hy v (proximalNormalCone_subset_federerNormalCone S x hv)
  have hhalf :
      ‖v‖ / (2 * γ) * ‖y - x‖ ^ 2 = 2 * ((‖v‖ / (4 * γ)) * ‖y - x‖ ^ 2) := by ring
  linarith

/-- Pointwise `2`-Lipschitz bound for `Metric.nearestPointProj S` on the half-radius closed
tubular neighborhood `closedTubeSet S γ` of a `2 * γ`-proximally smooth set `S`. -/
theorem IsProximallySmooth.norm_nearestPointProj_sub_le [ProperSpace H] {S : Set H} {γ : ℝ}
    (h : IsProximallySmooth S (2 * γ)) {x y : H}
    (hx : x ∈ closedTubeSet S γ) (hy : y ∈ closedTubeSet S γ) :
    ‖Metric.nearestPointProj S x - Metric.nearestPointProj S y‖ ≤ 2 * ‖x - y‖ := by
  have hγ : 0 < γ := by linarith [h.pos]
  have hlip := Metric.norm_nearestPointProj_sub_le_of_le_federerReachEdist
    h.nonempty h.isClosed h.pos h.le_federerReachEdist (by linarith : γ < 2 * γ) x hx y hy
  have htwo : (2 * γ) / (2 * γ - γ) = 2 := by
    rw [show 2 * γ - γ = γ by ring]
    field_simp [hγ.ne']
  rwa [htwo] at hlip

/-- On the half-radius closed tubular neighborhood `closedTubeSet S γ` of a `2 * γ`-proximally
smooth set `S`, the nearest-point projection `Metric.nearestPointProj S` is `2`-Lipschitz. -/
theorem IsProximallySmooth.nearestPointProj_lipschitzOn [ProperSpace H] {S : Set H} {γ : ℝ}
    (h : IsProximallySmooth S (2 * γ)) :
    LipschitzOnWith 2 (Metric.nearestPointProj S) (closedTubeSet S γ) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  exact h.norm_nearestPointProj_sub_le hx hy

end ProximallySmooth

section ProximallySmoothWitnesses

/-- Non-vacuity on the non-convex unit sphere in `ℝ²`: `Metric.sphere 0 1` is `1`-proximally
smooth (`2 * (1 / 2)`-proximally smooth), so its nearest-point projection is `2`-Lipschitz on
`closedTubeSet (Metric.sphere 0 1) (1 / 2)`. -/
example :
    IsProximallySmooth (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (2 * (1 / 2 : ℝ)) ∧
      LipschitzOnWith 2
        (Metric.nearestPointProj (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (closedTubeSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2 : ℝ)) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  have hne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
  have hreach : ENNReal.ofReal (2 * (1 / 2 : ℝ)) ≤ Metric.federerReachEdist S := by
    rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Metric.federerReachEdist_sphere 0 zero_lt_one]
  have hs : IsProximallySmooth S (2 * (1 / 2 : ℝ)) :=
    ⟨by norm_num, hne, Metric.isClosed_sphere, hreach⟩
  exact ⟨hs, hs.nearestPointProj_lipschitzOn⟩

/-- Sharpness: the non-convex planar corner `Metric.planarCornerSet` has zero reach and is not
`γ`-proximally smooth for any `γ > 0`. -/
example {γ : ℝ} (hγ : 0 < γ) : ¬ IsProximallySmooth Metric.planarCornerSet γ := by
  intro h
  have hreach := h.le_federerReachEdist
  rw [Metric.federerReachEdist_planarCornerSet] at hreach
  exact not_lt_of_ge hreach (ENNReal.ofReal_pos.mpr hγ)

end ProximallySmoothWitnesses

end PaperLib.Optimization
