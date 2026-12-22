module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Lifschitz Characteristic of Metric Spaces

For a pseudometric space $(X, d)$ and a real parameter $c \ge 1$, the space $X$ has
*$c$-regular balls* (`Metric.AreCRegularBalls X c`) if for every $k < c$ there exist
$\mu, \alpha \in (0, 1)$ such that whenever $x, y \in X$ and $r > 0$ satisfy
$(1 - \mu)r \le d(x, y)$, the intersection $\overline{B}(x, (1 + \mu)r) \cap
\overline{B}(y, k(1 + \mu)r)$ is contained in a single closed ball $\overline{B}(z, \alpha r)$
for some $z \in X$. The *Lifschitz characteristic* (`Metric.lifschitzChar X : ℝ≥0∞`, with real
projection `Metric.lifschitzCharReal X : ℝ`) is the supremum of all such $c$.

We establish the core pseudometric and metric API (universal $1$-regularity, downward closure,
subsingleton degeneracy to $\infty$, the upper bound $\kappa(X) \le 2$ for nontrivial metric
spaces, and hence $\kappa_{\mathbb{R}}(X) \in [1, 2]$), a two-point intersection obstruction
criterion, and exact canonical evaluations on $\mathbb{R}$, $[0, 1]$, real inner product spaces
($\sqrt{2}$ in dimension $\ge 2$), $\ell^\infty_n$, $\ell^1(\mathbb{N})$, $\ell^\infty(\mathbb{N})$,
and closed unit balls in normed spaces.

## Main declarations

- `Metric.AreCRegularBalls`, `Metric.areCRegularBalls_def`, `Metric.areCRegularBalls_iff`:
  $c$-regularity of balls in a pseudometric space.
- `Metric.lifschitzChar`, `Metric.lifschitzChar_def`, `Metric.lifschitzCharReal`,
  `Metric.lifschitzCharReal_def`: extended and real-valued Lifschitz characteristic.
- `Metric.areCRegularBalls_one`, `Metric.one_le_lifschitzChar`, `Metric.areCRegularBalls_of_le`,
  `Metric.exists_mu_alpha_of_lt_lifschitzChar`, `Metric.lifschitzChar_eq_top_of_subsingleton`:
  universal $1$-regularity, downward closure, threshold extraction, and subsingleton degeneracy.
- `Metric.lifschitzChar_le_two_of_dist_ne_zero`, `Metric.lifschitzChar_le_two`,
  `Metric.lifschitzCharReal_mem_Icc`: upper bound $\kappa(X) \le 2$ and $\kappa(X) \in [1, 2]$ on
  nontrivial metric spaces.
- `Metric.lifschitzChar_le_of_obstruction`: two-point intersection obstruction criterion for upper
  bounds on $\kappa(X)$.
- `Metric.lifschitzChar_real`, `Metric.lifschitzChar_Icc_zero_one`: exact evaluation $\kappa = 2$
  on $\mathbb{R}$ and $[0, 1]$.
- `Metric.sqrt_two_le_lifschitzChar_innerProductSpace`,
  `Metric.lifschitzChar_eq_sqrt_two_of_orthonormal`, `Metric.lifschitzChar_euclideanSpace_two`,
  `Metric.lifschitzChar_lp_two`: inner-product lower bound $\sqrt{2} \le \kappa(H)$ and exact
  evaluation $\kappa(H) = \sqrt{2}$ in the presence of two orthonormal vectors.
- `Metric.lifschitzChar_piLp_top_eq_one`, `Metric.lifschitzChar_pi_eq_one`,
  `Metric.lifschitzChar_lp_one_eq_one`, `Metric.lifschitzChar_lp_top_eq_one`: exact evaluation
  $\kappa = 1$ on $\ell^\infty_n$ ($n \ge 2$), $\mathbb{R}^n$ ($n \ge 2$, sup metric),
  $\ell^1(\mathbb{N})$, and $\ell^\infty(\mathbb{N})$.
- `Metric.lifschitzChar_closedBall_le`, `Metric.lifschitzChar_closedBall_lp_one_eq_one`:
  closed-unit-ball monotonicity $\kappa(\overline{B}(0, 1)) \le \kappa(E)$ and evaluation
  $\kappa(\overline{B}_{\ell^1}(0, 1)) = 1$.

## References

* Rafael Espínola, Maria Japón, Daniel Souza, *Orbital Lipschitzian mappings and semigroup
  actions on metric spaces*, arXiv:2306.14303 (2023) (source licensed under CC BY 4.0).
-/

open Set
open scoped ENNReal RealInnerProductSpace

namespace Metric

/-! ### Definition and Core Pseudometric API -/

section CoreAPI

/-- A pseudometric space `X` has *`c`-regular balls* if `1 ≤ c` and for every `k < c` there exist
`μ, α ∈ (0, 1)` such that whenever `0 < r` and `(1 - μ) * r ≤ dist x y`, the intersection
`closedBall x ((1 + μ) * r) ∩ closedBall y (k * (1 + μ) * r)` lies in `closedBall z (α * r)` for
some `z : X`. -/
@[expose] public def AreCRegularBalls (X : Type*) [PseudoMetricSpace X] (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ k : ℝ, k < c → ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (x y : X) (r : ℝ), 0 < r → (1 - μ) * r ≤ dist x y →
      ∃ z : X, Metric.closedBall x ((1 + μ) * r) ∩ Metric.closedBall y (k * (1 + μ) * r) ⊆
        Metric.closedBall z (α * r)

/-- Definitional unfolding of `Metric.AreCRegularBalls`. -/
public theorem areCRegularBalls_def (X : Type*) [PseudoMetricSpace X] (c : ℝ) :
    AreCRegularBalls X c =
      (1 ≤ c ∧ ∀ k : ℝ, k < c → ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (x y : X) (r : ℝ), 0 < r → (1 - μ) * r ≤ dist x y →
          ∃ z : X, Metric.closedBall x ((1 + μ) * r) ∩ Metric.closedBall y (k * (1 + μ) * r) ⊆
            Metric.closedBall z (α * r)) :=
  rfl

/-- Unpacking characterization of `Metric.AreCRegularBalls`. -/
public theorem areCRegularBalls_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ} :
    AreCRegularBalls X c ↔
      1 ≤ c ∧ ∀ k : ℝ, k < c → ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (x y : X) (r : ℝ), 0 < r → (1 - μ) * r ≤ dist x y →
          ∃ z : X, Metric.closedBall x ((1 + μ) * r) ∩ Metric.closedBall y (k * (1 + μ) * r) ⊆
            Metric.closedBall z (α * r) :=
  Iff.rfl

/-- The *Lifschitz characteristic* `lifschitzChar X : ℝ≥0∞` of a pseudometric space `X`, defined as
the supremum of `ENNReal.ofReal c` over all `c : ℝ` for which `X` has `c`-regular balls. -/
@[expose] public noncomputable def lifschitzChar (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨆ (c : ℝ) (_ : AreCRegularBalls X c), ENNReal.ofReal c

/-- Definitional unfolding of `Metric.lifschitzChar`. -/
public theorem lifschitzChar_def (X : Type*) [PseudoMetricSpace X] :
    lifschitzChar X = ⨆ (c : ℝ) (_ : AreCRegularBalls X c), ENNReal.ofReal c :=
  rfl

/-- The real-valued *Lifschitz characteristic* `lifschitzCharReal X : ℝ`. -/
@[expose] public noncomputable def lifschitzCharReal (X : Type*) [PseudoMetricSpace X] : ℝ :=
  (lifschitzChar X).toReal

/-- Definitional unfolding of `Metric.lifschitzCharReal`. -/
public theorem lifschitzCharReal_def (X : Type*) [PseudoMetricSpace X] :
    lifschitzCharReal X = (lifschitzChar X).toReal :=
  rfl

private theorem exists_mu_alpha_of_lt_one {X : Type*} [PseudoMetricSpace X]
    {k : ℝ} (hk : k < 1) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (x y : X) (r : ℝ), 0 < r → (1 - μ) * r ≤ dist x y →
        ∃ z : X, Metric.closedBall x ((1 + μ) * r) ∩ Metric.closedBall y (k * (1 + μ) * r) ⊆
          Metric.closedBall z (α * r) := by
  by_cases hk0 : k ≤ 0
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun x y r hr _ ↦ ⟨y, fun w hw ↦ ?_⟩⟩
    have hwy : dist w y ≤ k * (1 + (1 / 2 : ℝ)) * r := hw.2
    have hnonpos : k * (1 + (1 / 2 : ℝ)) * r ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk0 (by norm_num)) hr.le
    exact Metric.mem_closedBall.mpr (hwy.trans (hnonpos.trans (by positivity)))
  · push Not at hk0
    let μ : ℝ := min ((1 - k) / (2 * k)) (1 / 2)
    have hμ0 : 0 < μ := lt_min (div_pos (sub_pos.mpr hk) (mul_pos two_pos hk0)) (by norm_num)
    have hμ1 : μ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hμ_le : μ ≤ (1 - k) / (2 * k) := min_le_left _ _
    let α : ℝ := (1 + k) / 2
    have hα0 : 0 < α := by dsimp [α]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    refine ⟨μ, ⟨hμ0, hμ1⟩, α, ⟨hα0, hα1⟩, fun x y r hr _ ↦ ⟨y, fun w hw ↦ ?_⟩⟩
    have hkμ : k * (1 + μ) ≤ α := by
      have hmul := mul_le_mul_of_nonneg_left hμ_le hk0.le
      have hdiv : k * ((1 - k) / (2 * k)) = (1 - k) / 2 := by
        field_simp [hk0.ne']
      rw [hdiv] at hmul
      linarith [show k * (1 + μ) = k + k * μ by ring, show α = (1 + k) / 2 from rfl]
    exact Metric.mem_closedBall.mpr
      (hw.2.trans (mul_le_mul_of_nonneg_right hkμ hr.le))

/-- Every pseudometric space has `1`-regular balls. -/
public theorem areCRegularBalls_one (X : Type*) [PseudoMetricSpace X] : AreCRegularBalls X 1 :=
  ⟨le_rfl, fun _ hk ↦ exists_mu_alpha_of_lt_one hk⟩

/-- Lower bound on `lifschitzChar X` from an explicit `AreCRegularBalls X c` witness. -/
public theorem le_lifschitzChar_of_areCRegularBalls {X : Type*} [PseudoMetricSpace X] {c : ℝ}
    (hc : AreCRegularBalls X c) : ENNReal.ofReal c ≤ lifschitzChar X :=
  le_iSup_of_le c (le_iSup (fun _ : AreCRegularBalls X c ↦ ENNReal.ofReal c) hc)

/-- Every pseudometric space has Lifschitz characteristic at least `1`. -/
public theorem one_le_lifschitzChar (X : Type*) [PseudoMetricSpace X] : 1 ≤ lifschitzChar X := by
  simpa using le_lifschitzChar_of_areCRegularBalls (areCRegularBalls_one X)

/-- Downward closure of `AreCRegularBalls`: if `1 ≤ c' ≤ c` and `X` has `c`-regular balls, then
`X` has `c'`-regular balls. -/
public theorem areCRegularBalls_of_le {X : Type*} [PseudoMetricSpace X] {c c' : ℝ}
    (hc' : 1 ≤ c') (hle : c' ≤ c) (hc : AreCRegularBalls X c) : AreCRegularBalls X c' :=
  ⟨hc', fun k hk ↦ hc.2 k (lt_of_lt_of_le hk hle)⟩

/-- If `ENNReal.ofReal k < lifschitzChar X`, then there exist witnesses `μ, α ∈ (0, 1)` for the
ball-intersection property at ratio `k`. -/
public theorem exists_mu_alpha_of_lt_lifschitzChar {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    (hk : ENNReal.ofReal k < lifschitzChar X) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (x y : X) (r : ℝ), 0 < r → (1 - μ) * r ≤ dist x y →
        ∃ z : X, Metric.closedBall x ((1 + μ) * r) ∩ Metric.closedBall y (k * (1 + μ) * r) ⊆
          Metric.closedBall z (α * r) := by
  rw [lifschitzChar_def] at hk
  obtain ⟨c, hc⟩ := lt_iSup_iff.mp hk
  obtain ⟨hreg, hkc⟩ := lt_iSup_iff.mp hc
  have hlt : k < c := by
    by_contra hle
    push Not at hle
    exact not_le_of_gt hkc (ENNReal.ofReal_le_ofReal hle)
  exact hreg.2 k hlt

/-- Every subsingleton pseudometric space has Lifschitz characteristic `⊤`. -/
public theorem lifschitzChar_eq_top_of_subsingleton (X : Type*) [PseudoMetricSpace X]
    [Subsingleton X] : lifschitzChar X = ⊤ := by
  by_contra hne
  let c : ℝ := max 1 (lifschitzCharReal X + 1)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hreg : AreCRegularBalls X c := ⟨hc1, fun k _ ↦
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun x _ r hr _ ↦ ⟨x, fun w _ ↦ by
        rw [Metric.mem_closedBall, Subsingleton.elim w x, dist_self]
        positivity⟩⟩⟩
  have hle : ENNReal.ofReal c ≤ lifschitzChar X := le_lifschitzChar_of_areCRegularBalls hreg
  have hlt : lifschitzChar X < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hne, ← lifschitzCharReal_def]
    refine ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by positivity) hc1) |>.mpr ?_
    exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  exact not_le_of_gt hlt hle

private theorem le_two_contradiction_aux {X : Type*} [PseudoMetricSpace X] {a b w : X}
    {M μ α : ℝ} (hMpos : 0 < M) (hμ0 : 0 < μ) (hα1 : α < 1)
    (hM_le : ∀ u : X, M ≤ max (dist u a) (dist u b))
    (hwa : dist w a < (1 + μ) * M) (hwb : dist w b < (1 + μ) * M)
    (hMw : M ≤ dist w a)
    (hreg : ∀ (x y : X) (r : ℝ), 0 < r → (1 - μ) * r ≤ dist x y →
      ∃ z : X, Metric.closedBall x ((1 + μ) * r) ∩ Metric.closedBall y (2 * (1 + μ) * r) ⊆
        Metric.closedBall z (α * r)) :
    False := by
  have hxy : (1 - μ) * M ≤ dist w a := by linarith [mul_pos hμ0 hMpos]
  obtain ⟨z, hz⟩ := hreg w a M hMpos hxy
  have ha_mem : a ∈ Metric.closedBall w ((1 + μ) * M) ∩ Metric.closedBall a (2 * (1 + μ) * M) :=
    ⟨Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hwa.le),
      Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)⟩
  have hb_mem : b ∈ Metric.closedBall w ((1 + μ) * M) ∩ Metric.closedBall a (2 * (1 + μ) * M) := by
    refine ⟨Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hwb.le),
      Metric.mem_closedBall.mpr ?_⟩
    calc dist b a ≤ dist b w + dist w a := dist_triangle b w a
      _ = dist w b + dist w a := by rw [dist_comm b w]
      _ ≤ (1 + μ) * M + (1 + μ) * M := add_le_add hwb.le hwa.le
      _ = 2 * (1 + μ) * M := by ring
  have hza : dist z a ≤ α * M := by rw [dist_comm]; exact Metric.mem_closedBall.mp (hz ha_mem)
  have hzb : dist z b ≤ α * M := by rw [dist_comm]; exact Metric.mem_closedBall.mp (hz hb_mem)
  have hMz := (hM_le z).trans (max_le hza hzb)
  linarith [mul_lt_mul_of_pos_right hα1 hMpos]

/-- Upper bound `lifschitzChar X ≤ 2` for any pseudometric space containing two points at
nonzero distance. -/
public theorem lifschitzChar_le_two_of_dist_ne_zero {X : Type*} [PseudoMetricSpace X]
    {a b : X} (hab : dist a b ≠ 0) :
    lifschitzChar X ≤ 2 := by
  have hpos : 0 < dist a b := dist_nonneg.lt_of_ne' hab
  by_contra hgt
  push Not at hgt
  have hgt' : ENNReal.ofReal 2 < lifschitzChar X := by simpa using hgt
  obtain ⟨μ, ⟨hμ0, _⟩, α, ⟨_, hα1⟩, hreg⟩ := exists_mu_alpha_of_lt_lifschitzChar hgt'
  let S : Set ℝ := Set.range fun w : X ↦ max (dist w a) (dist w b)
  have hSne : S.Nonempty := ⟨max (dist a a) (dist a b), a, rfl⟩
  have hS_lb : ∀ m ∈ S, dist a b / 2 ≤ m := by
    rintro m ⟨w, rfl⟩
    have htri : dist a b ≤ dist w a + dist w b := by
      rw [dist_comm w a]
      exact dist_triangle a w b
    linarith [le_max_left (dist w a) (dist w b), le_max_right (dist w a) (dist w b)]
  have hSbd : BddBelow S := ⟨dist a b / 2, hS_lb⟩
  let M : ℝ := sInf S
  have hMpos : 0 < M := lt_of_lt_of_le (half_pos hpos) (le_csInf hSne hS_lb)
  have hM_le : ∀ u : X, M ≤ max (dist u a) (dist u b) := fun u ↦ csInf_le hSbd ⟨u, rfl⟩
  have hMlt : M < (1 + μ) * M := by linarith [mul_pos hμ0 hMpos]
  obtain ⟨m, ⟨w, rfl⟩, hm⟩ := exists_lt_of_csInf_lt hSne hMlt
  have hwa : dist w a < (1 + μ) * M := lt_of_le_of_lt (le_max_left _ _) hm
  have hwb : dist w b < (1 + μ) * M := lt_of_le_of_lt (le_max_right _ _) hm
  rcases le_total (dist w b) (dist w a) with hba | hab_le
  · have hMw : M ≤ dist w a := by simpa [max_eq_left hba] using hM_le w
    exact le_two_contradiction_aux hMpos hμ0 hα1 hM_le hwa hwb hMw hreg
  · have hMw : M ≤ dist w b := by simpa [max_eq_right hab_le] using hM_le w
    have hM_le' : ∀ u : X, M ≤ max (dist u b) (dist u a) := fun u ↦ by
      rw [max_comm]; exact hM_le u
    exact le_two_contradiction_aux hMpos hμ0 hα1 hM_le' hwb hwa hMw hreg

end CoreAPI

/-! ### Metric Space Upper Bound and Obstruction Criterion -/

section MetricAPI

/-- Every nontrivial metric space satisfies `lifschitzChar X ≤ 2`. -/
public theorem lifschitzChar_le_two (X : Type*) [MetricSpace X] [Nontrivial X] :
    lifschitzChar X ≤ 2 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact lifschitzChar_le_two_of_dist_ne_zero (dist_ne_zero.mpr hab)

/-- On any nontrivial metric space, `lifschitzCharReal X ∈ Set.Icc 1 2`. -/
public theorem lifschitzCharReal_mem_Icc (X : Type*) [MetricSpace X] [Nontrivial X] :
    lifschitzCharReal X ∈ Set.Icc 1 2 := by
  have h1 : (1 : ℝ≥0∞) ≤ lifschitzChar X := one_le_lifschitzChar X
  have h2 : lifschitzChar X ≤ 2 := lifschitzChar_le_two X
  have htop : lifschitzChar X ≠ ⊤ := ne_top_of_le_ne_top (by simp) h2
  rw [Set.mem_Icc, lifschitzCharReal_def]
  exact ⟨by simpa using ENNReal.toReal_mono htop h1,
    by simpa using ENNReal.toReal_mono (by simp) h2⟩

/-- Two-point intersection obstruction criterion: if `0 ≤ k` and there exist centers `x, y : X`
at distance at least `1` whose closed balls of radii `1` and `k` both contain two points `p, q : X`
at distance at least `2`, then `lifschitzChar X ≤ ENNReal.ofReal k`. -/
public theorem lifschitzChar_le_of_obstruction {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    (hk : 0 ≤ k) {x y p q : X} (hxy : 1 ≤ dist x y)
    (hpx : dist p x ≤ 1) (hqx : dist q x ≤ 1)
    (hpy : dist p y ≤ k) (hqy : dist q y ≤ k)
    (hpq : 2 ≤ dist p q) :
    lifschitzChar X ≤ ENNReal.ofReal k := by
  by_contra hgt
  push Not at hgt
  obtain ⟨μ, ⟨hμ0, _⟩, α, ⟨_, hα1⟩, hreg⟩ := exists_mu_alpha_of_lt_lifschitzChar hgt
  have hxy' : (1 - μ) * 1 ≤ dist x y := by linarith
  obtain ⟨z, hz⟩ := hreg x y 1 zero_lt_one hxy'
  have hp_mem : p ∈ Metric.closedBall x ((1 + μ) * 1) ∩ Metric.closedBall y (k * (1 + μ) * 1) := by
    refine ⟨Metric.mem_closedBall.mpr (by linarith), Metric.mem_closedBall.mpr ?_⟩
    nlinarith
  have hq_mem : q ∈ Metric.closedBall x ((1 + μ) * 1) ∩ Metric.closedBall y (k * (1 + μ) * 1) := by
    refine ⟨Metric.mem_closedBall.mpr (by linarith), Metric.mem_closedBall.mpr ?_⟩
    nlinarith
  have hpz : dist p z ≤ α := by simpa using Metric.mem_closedBall.mp (hz hp_mem)
  have hqz : dist q z ≤ α := by simpa using Metric.mem_closedBall.mp (hz hq_mem)
  have htri : dist p q ≤ dist p z + dist q z := by rw [dist_comm q z]; exact dist_triangle p z q
  linarith

end MetricAPI

/-! ### Canonical Evaluations: `ℝ` and `[0, 1]` -/

section RealLine

private theorem real_interval_mid_bound {x y w R₁ R₂ a' b' : ℝ}
    (ha' : max (x - R₁) (y - R₂) ≤ a') (hb' : b' ≤ min (x + R₁) (y + R₂))
    (haw : a' ≤ w) (hwb : w ≤ b') :
    |w - (a' + b') / 2| ≤ (R₁ + R₂ - |x - y|) / 2 := by
  have hab : b' - a' ≤ R₁ + R₂ - |x - y| := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      have hb1 : b' ≤ x + R₁ := hb'.trans (min_le_left _ _)
      have ha2 : y - R₂ ≤ a' := (le_max_right _ _).trans ha'
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hb2 : b' ≤ y + R₂ := hb'.trans (min_le_right _ _)
      have ha1 : x - R₁ ≤ a' := (le_max_left _ _).trans ha'
      linarith
  have hmid : |w - (a' + b') / 2| ≤ (b' - a') / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem real_two_params {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      (k + (k + 2) * μ) / 2 ≤ α := by
  let μ : ℝ := min ((2 - k) / (2 * (k + 2))) (1 / 2)
  have hk2_pos : 0 < k + 2 := by linarith
  have hμ0 : 0 < μ := lt_min (div_pos (sub_pos.mpr hk2) (mul_pos two_pos hk2_pos)) (by norm_num)
  have hμ1 : μ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let α : ℝ := (k + 2) / 4
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  refine ⟨μ, ⟨hμ0, hμ1⟩, α, ⟨hα0, hα1⟩, ?_⟩
  have hμ_le : (k + 2) * μ ≤ (2 - k) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (min_le_left ((2 - k) / (2 * (k + 2))) (1 / 2)) hk2_pos.le
    have hdiv : (k + 2) * ((2 - k) / (2 * (k + 2))) = (2 - k) / 2 := by
      field_simp [hk2_pos.ne']
    linarith [hdiv]
  dsimp [α]
  linarith

/-- The real line `ℝ` has Lifschitz characteristic `2`. -/
public theorem lifschitzChar_real : lifschitzChar ℝ = 2 := by
  refine le_antisymm (lifschitzChar_le_two ℝ) ?_
  suffices h : AreCRegularBalls ℝ 2 by
    simpa using le_lifschitzChar_of_areCRegularBalls h
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  by_cases hk1 : k < 1
  · exact exists_mu_alpha_of_lt_one hk1
  · push Not at hk1
    obtain ⟨μ, hμ, α, hα, hbound⟩ := real_two_params (by linarith) hk
    refine ⟨μ, hμ, α, hα, fun x y r hr hxy ↦ ?_⟩
    let R₁ : ℝ := (1 + μ) * r
    let R₂ : ℝ := k * (1 + μ) * r
    let a : ℝ := max (x - R₁) (y - R₂)
    let b : ℝ := min (x + R₁) (y + R₂)
    refine ⟨(a + b) / 2, fun w hw ↦ Metric.mem_closedBall.mpr ?_⟩
    have hw1 : |w - x| ≤ R₁ := by simpa [Real.dist_eq] using hw.1
    have hw2 : |w - y| ≤ R₂ := by simpa [Real.dist_eq] using hw.2
    have haw : a ≤ w := max_le (by linarith [(abs_le.mp hw1).1]) (by linarith [(abs_le.mp hw2).1])
    have hwb : w ≤ b := le_min (by linarith [(abs_le.mp hw1).2]) (by linarith [(abs_le.mp hw2).2])
    have hmid := real_interval_mid_bound le_rfl le_rfl haw hwb
    have hxy' : (1 - μ) * r ≤ |x - y| := by simpa [Real.dist_eq] using hxy
    have hr12 : (R₁ + R₂ - |x - y|) / 2 ≤ α * r := by
      have h1 : R₁ + R₂ - |x - y| ≤ (k + (k + 2) * μ) * r := by
        dsimp only [R₁, R₂]
        linarith
      linarith [mul_le_mul_of_nonneg_right hbound hr.le]
    simpa [Real.dist_eq] using hmid.trans hr12

/-- The unit interval `Set.Icc (0 : ℝ) 1` has Lifschitz characteristic `2`. -/
public theorem lifschitzChar_Icc_zero_one : lifschitzChar (Set.Icc (0 : ℝ) 1) = 2 := by
  refine le_antisymm (lifschitzChar_le_two _) ?_
  suffices h : AreCRegularBalls (Set.Icc (0 : ℝ) 1) 2 by
    simpa using le_lifschitzChar_of_areCRegularBalls h
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  by_cases hk1 : k < 1
  · exact exists_mu_alpha_of_lt_one hk1
  · push Not at hk1
    obtain ⟨μ, hμ, α, hα, hbound⟩ := real_two_params (by linarith) hk
    refine ⟨μ, hμ, α, hα, fun x y r hr hxy ↦ ?_⟩
    let R₁ : ℝ := (1 + μ) * r
    let R₂ : ℝ := k * (1 + μ) * r
    let a' : ℝ := max (0 : ℝ) (max (x.val - R₁) (y.val - R₂))
    let b' : ℝ := min (1 : ℝ) (min (x.val + R₁) (y.val + R₂))
    by_cases hab' : a' ≤ b'
    · have hzmem : (a' + b') / 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [le_max_left (0 : ℝ) (max (x.val - R₁) (y.val - R₂))],
          by linarith [min_le_left (1 : ℝ) (min (x.val + R₁) (y.val + R₂))]⟩
      refine ⟨⟨(a' + b') / 2, hzmem⟩, fun w hw ↦ Metric.mem_closedBall.mpr ?_⟩
      have hw1 : |w.val - x.val| ≤ R₁ := by simpa [Subtype.dist_eq, Real.dist_eq] using hw.1
      have hw2 : |w.val - y.val| ≤ R₂ := by simpa [Subtype.dist_eq, Real.dist_eq] using hw.2
      have haw : a' ≤ w.val := max_le w.property.1
        (max_le (by linarith [(abs_le.mp hw1).1]) (by linarith [(abs_le.mp hw2).1]))
      have hwb : w.val ≤ b' := le_min w.property.2
        (le_min (by linarith [(abs_le.mp hw1).2]) (by linarith [(abs_le.mp hw2).2]))
      have hmid := real_interval_mid_bound
        (le_max_right (0 : ℝ) _) (min_le_right (1 : ℝ) _) haw hwb
      have hxy' : (1 - μ) * r ≤ |x.val - y.val| := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxy
      have hr12 : (R₁ + R₂ - |x.val - y.val|) / 2 ≤ α * r := by
        have h1 : R₁ + R₂ - |x.val - y.val| ≤ (k + (k + 2) * μ) * r := by
          dsimp only [R₁, R₂]
          linarith
        linarith [mul_le_mul_of_nonneg_right hbound hr.le]
      simpa [Subtype.dist_eq, Real.dist_eq] using hmid.trans hr12
    · refine ⟨x, fun w hw ↦ False.elim (hab' ?_)⟩
      have hw1 : |w.val - x.val| ≤ R₁ := by simpa [Subtype.dist_eq, Real.dist_eq] using hw.1
      have hw2 : |w.val - y.val| ≤ R₂ := by simpa [Subtype.dist_eq, Real.dist_eq] using hw.2
      have haw : a' ≤ w.val := max_le w.property.1
        (max_le (by linarith [(abs_le.mp hw1).1]) (by linarith [(abs_le.mp hw2).1]))
      have hwb : w.val ≤ b' := le_min w.property.2
        (le_min (by linarith [(abs_le.mp hw1).2]) (by linarith [(abs_le.mp hw2).2]))
      exact haw.trans hwb

end RealLine

/-! ### Inner Product Spaces -/

section InnerProduct

private theorem inner_combo_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (t : ℝ) :
    ‖u - t • v‖ ^ 2 = (1 - t) * ‖u‖ ^ 2 + t * ‖u - v‖ ^ 2 - t * (1 - t) * ‖v‖ ^ 2 := by
  have h1 : ‖u - t • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * t * inner ℝ u v + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
    ring
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  rw [h1, h2]
  ring

/-- Every real inner product space `H` has Lifschitz characteristic at least `√2`. -/
public theorem sqrt_two_le_lifschitzChar_innerProductSpace (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ENNReal.ofReal (Real.sqrt 2) ≤ lifschitzChar H := by
  refine le_lifschitzChar_of_areCRegularBalls ⟨by norm_num, fun k hk ↦ ?_⟩
  by_cases hk1 : k < 1
  · exact exists_mu_alpha_of_lt_one hk1
  · push Not at hk1
    have hk0 : 0 < k := by linarith
    have hk2 : k ^ 2 < 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hk
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    let t : ℝ := 1 - k ^ 2 / 2
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht1 : t < 1 := by dsimp [t]; nlinarith
    let A : ℝ := (1 - t) + t * k ^ 2
    let B : ℝ := t * (1 - t)
    have hA0 : 0 < A := by positivity
    have hB0 : 0 < B := mul_pos ht0 (sub_pos.mpr ht1)
    let δ : ℝ := (1 - k ^ 2 / 2) ^ 2
    have hδ0 : 0 < δ := sq_pos_of_pos (by dsimp [t] at ht0; exact ht0)
    have hδ1 : δ < 1 := by
      have : 0 < 1 - k ^ 2 / 2 := ht0
      have : 1 - k ^ 2 / 2 < 1 := ht1
      nlinarith
    have hAB : A - B = 1 - δ := by dsimp [A, B, δ, t]; ring
    let D : ℝ := 3 * A + 2 * B
    have hD0 : 0 < D := by positivity
    let μ : ℝ := min (δ / (2 * D)) (1 / 2)
    have hμ0 : 0 < μ := lt_min (div_pos hδ0 (mul_pos two_pos hD0)) (by norm_num)
    have hμ1 : μ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let α : ℝ := Real.sqrt (1 - δ / 2)
    have hα_sq_pos : 0 < 1 - δ / 2 := by linarith
    have hα_sq_lt : 1 - δ / 2 < 1 := by linarith
    have hα0 : 0 < α := Real.sqrt_pos.mpr hα_sq_pos
    have hα1 : α < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hα_sq_lt)
    refine ⟨μ, ⟨hμ0, hμ1⟩, α, ⟨hα0, hα1⟩, fun x y r hr hxy ↦ ?_⟩
    refine ⟨x + t • (y - x), fun w hw ↦ Metric.mem_closedBall.mpr ?_⟩
    have hwx : ‖w - x‖ ≤ (1 + μ) * r := by simpa [dist_eq_norm] using hw.1
    have hwy : ‖w - y‖ ≤ k * (1 + μ) * r := by simpa [dist_eq_norm] using hw.2
    have hxy_n : (1 - μ) * r ≤ ‖y - x‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hxy
    have hwx2 : ‖w - x‖ ^ 2 ≤ (1 + μ) ^ 2 * r ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (w - x)]) hwx
      linarith [show ((1 + μ) * r) ^ 2 = (1 + μ) ^ 2 * r ^ 2 by ring]
    have hwy2 : ‖w - y‖ ^ 2 ≤ k ^ 2 * (1 + μ) ^ 2 * r ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (w - y)]) hwy
      linarith [show (k * (1 + μ) * r) ^ 2 = k ^ 2 * (1 + μ) ^ 2 * r ^ 2 by ring]
    have hxy2 : (1 - μ) ^ 2 * r ^ 2 ≤ ‖y - x‖ ^ 2 := by
      have hnn : 0 ≤ (1 - μ) * r := mul_nonneg (by linarith) hr.le
      have := sq_le_sq' (by linarith) hxy_n
      linarith [show ((1 - μ) * r) ^ 2 = (1 - μ) ^ 2 * r ^ 2 by ring]
    have hid := inner_combo_norm_sq (w - x) (y - x) t
    have hwz_eq : w - (x + t • (y - x)) = (w - x) - t • (y - x) := by abel
    have hwy_eq : (w - x) - (y - x) = w - y := by abel
    rw [dist_eq_norm, hwz_eq]
    have hbound_sq : ‖(w - x) - t • (y - x)‖ ^ 2 ≤ (α * r) ^ 2 := by
      rw [hid, hwy_eq]
      have h1 : (1 - t) * ‖w - x‖ ^ 2 ≤ (1 - t) * ((1 + μ) ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left hwx2 (sub_nonneg.mpr ht1.le)
      have h2 : t * ‖w - y‖ ^ 2 ≤ t * (k ^ 2 * (1 + μ) ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left hwy2 ht0.le
      have h3 : B * ((1 - μ) ^ 2 * r ^ 2) ≤ B * ‖y - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hxy2 hB0.le
      have hμ_sq1 : (1 + μ) ^ 2 ≤ 1 + 3 * μ := by nlinarith
      have hμ_sq2 : 1 - 2 * μ ≤ (1 - μ) ^ 2 := by nlinarith
      have hDμ : D * μ ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_left (min_le_left (δ / (2 * D)) (1 / 2)) hD0.le
        have hdiv : D * (δ / (2 * D)) = δ / 2 := by field_simp [hD0.ne']
        linarith
      have hpoly : A * (1 + μ) ^ 2 - B * (1 - μ) ^ 2 ≤ 1 - δ / 2 := by
        have : A * (1 + μ) ^ 2 ≤ A * (1 + 3 * μ) := mul_le_mul_of_nonneg_left hμ_sq1 hA0.le
        have : B * (1 - 2 * μ) ≤ B * (1 - μ) ^ 2 := mul_le_mul_of_nonneg_left hμ_sq2 hB0.le
        dsimp [D] at hDμ
        linarith
      have hα2 : α ^ 2 = 1 - δ / 2 := Real.sq_sqrt hα_sq_pos.le
      calc (1 - t) * ‖w - x‖ ^ 2 + t * ‖w - y‖ ^ 2 - B * ‖y - x‖ ^ 2
          ≤ (A * (1 + μ) ^ 2 - B * (1 - μ) ^ 2) * r ^ 2 := by
            dsimp [A]
            linarith
        _ ≤ (1 - δ / 2) * r ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg r)
        _ = (α * r) ^ 2 := by rw [← hα2]; ring
    exact (abs_le_of_sq_le_sq' hbound_sq (mul_nonneg hα0.le hr.le)).2

/-- Any real inner product space `H` containing two orthonormal vectors has Lifschitz
characteristic equal to `√2`. -/
public theorem lifschitzChar_eq_sqrt_two_of_orthonormal (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (horth : ∃ u v : H, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0) :
    lifschitzChar H = ENNReal.ofReal (Real.sqrt 2) := by
  refine le_antisymm ?_ (sqrt_two_le_lifschitzChar_innerProductSpace H)
  obtain ⟨u, v, hu, hv, huv⟩ := horth
  have hupv : dist u v ≤ Real.sqrt 2 := by
    rw [dist_eq_norm]
    refine (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg 2)).2
    rw [norm_sub_sq_real, hu, hv, huv, Real.sq_sqrt (by norm_num)]
    norm_num
  have humv : dist (-u) v ≤ Real.sqrt 2 := by
    rw [dist_eq_norm]
    refine (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg 2)).2
    rw [norm_sub_sq_real, norm_neg, hu, hv, inner_neg_left, huv, Real.sq_sqrt (by norm_num)]
    norm_num
  exact lifschitzChar_le_of_obstruction (Real.sqrt_nonneg 2) (x := (0 : H)) (y := v)
    (p := u) (q := -u)
    (by simp [dist_zero_left, hv])
    (by simp [dist_zero_right, hu])
    (by simp [dist_zero_right, hu])
    hupv humv
    (by rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ u, norm_smul, Real.norm_of_nonneg
      (by norm_num), hu]; norm_num)

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` has Lifschitz characteristic `√2`. -/
public theorem lifschitzChar_euclideanSpace_two :
    lifschitzChar (EuclideanSpace ℝ (Fin 2)) = ENNReal.ofReal (Real.sqrt 2) := by
  refine lifschitzChar_eq_sqrt_two_of_orthonormal _
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [EuclideanSpace.inner_single_left]

/-- The Hilbert sequence space `ℓ²(ℕ, ℝ)` has Lifschitz characteristic `√2`. -/
public theorem lifschitzChar_lp_two :
    lifschitzChar (lp (fun _ : ℕ ↦ ℝ) 2) = ENNReal.ofReal (Real.sqrt 2) := by
  refine lifschitzChar_eq_sqrt_two_of_orthonormal _
    ⟨lp.single 2 0 1, lp.single 2 1 1, ?_, ?_, ?_⟩
  · simp [lp.norm_single]
  · simp [lp.norm_single]
  · rw [lp.inner_single_left, lp.single_apply_ne (hij := by decide)]
    simp

end InnerProduct

/-! ### `ℓ^∞`, `ℓ^1`, and Closed Unit Balls -/

section SequenceAndSupSpaces

private theorem pi_two_coord_norm_le_one (i₀ i₁ : ℕ) (hne : i₀ ≠ i₁) (a b : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (j : ℕ) :
    ‖Pi.single (M := fun _ : ℕ ↦ ℝ) i₀ a j - Pi.single (M := fun _ : ℕ ↦ ℝ) i₁ b j‖ ≤ 1 := by
  by_cases hj0 : j = i₀
  · subst hj0; simpa [Pi.single_eq_same, Pi.single_eq_of_ne hne] using ha
  · by_cases hj1 : j = i₁
    · subst hj1; simpa [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] using hb
    · simp [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1]

/-- For `2 ≤ n`, `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` has Lifschitz characteristic `1`. -/
public theorem lifschitzChar_piLp_top_eq_one {n : ℕ} (hn : 2 ≤ n) :
    lifschitzChar (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) = 1 := by
  refine le_antisymm ?_ (one_le_lifschitzChar _)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hcoord : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      dist (PiLp.single ⊤ i₀ a : PiLp ⊤ (fun _ : Fin n ↦ ℝ))
        (PiLp.single ⊤ i₁ b : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) ≤ 1 := by
    intro a b ha hb
    rw [dist_eq_norm, ← PiLp.norm_ofLp]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    change ‖Pi.single (M := fun _ : Fin n ↦ ℝ) i₀ a j -
      Pi.single (M := fun _ : Fin n ↦ ℝ) i₁ b j‖ ≤ 1
    by_cases hj0 : j = i₀
    · subst hj0; simpa [Pi.single_eq_same, Pi.single_eq_of_ne hne] using ha
    · by_cases hj1 : j = i₁
      · subst hj1; simpa [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] using hb
      · simp [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1]
  have hsame : ∀ i : Fin n,
      dist (PiLp.single ⊤ i (1 : ℝ) : PiLp ⊤ (fun _ : Fin n ↦ ℝ))
        (PiLp.single ⊤ i (-1 : ℝ)) = 2 := by
    intro i
    rw [dist_eq_norm, ← PiLp.norm_ofLp,
      show (PiLp.single ⊤ i (1 : ℝ) - PiLp.single ⊤ i (-1 : ℝ) :
        PiLp ⊤ (fun _ : Fin n ↦ ℝ)).ofLp = Pi.single i (2 : ℝ) by
        ext j; simp [Pi.single_apply]; split_ifs <;> ring]
    simp [Pi.norm_single]
  simpa using lifschitzChar_le_of_obstruction (k := 1) zero_le_one
    (x := (PiLp.single ⊤ i₁ (1 : ℝ) : PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
    (y := (PiLp.single ⊤ i₁ (-1 : ℝ) : PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
    (p := (PiLp.single ⊤ i₀ (1 : ℝ) : PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
    (q := (PiLp.single ⊤ i₀ (-1 : ℝ) : PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
    (by linarith [hsame i₁])
    (hcoord 1 1 (by norm_num) (by norm_num))
    (hcoord (-1) 1 (by norm_num) (by norm_num))
    (hcoord 1 (-1) (by norm_num) (by norm_num))
    (hcoord (-1) (-1) (by norm_num) (by norm_num))
    (by linarith [hsame i₀])

/-- For `2 ≤ n`, `Fin n → ℝ` (with the supremum metric) has Lifschitz characteristic `1`. -/
public theorem lifschitzChar_pi_eq_one {n : ℕ} (hn : 2 ≤ n) :
    lifschitzChar (Fin n → ℝ) = 1 := by
  refine le_antisymm ?_ (one_le_lifschitzChar _)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hcoord : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      dist (Pi.single (M := fun _ : Fin n ↦ ℝ) i₀ a)
        (Pi.single (M := fun _ : Fin n ↦ ℝ) i₁ b) ≤ 1 := by
    intro a b ha hb
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    change ‖Pi.single (M := fun _ : Fin n ↦ ℝ) i₀ a j -
      Pi.single (M := fun _ : Fin n ↦ ℝ) i₁ b j‖ ≤ 1
    by_cases hj0 : j = i₀
    · subst hj0; simpa [Pi.single_eq_same, Pi.single_eq_of_ne hne] using ha
    · by_cases hj1 : j = i₁
      · subst hj1; simpa [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] using hb
      · simp [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1]
  have hsame : ∀ i : Fin n,
      dist (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ))
        (Pi.single (M := fun _ : Fin n ↦ ℝ) i (-1 : ℝ)) = 2 := by
    intro i
    rw [dist_eq_norm, show Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) -
      Pi.single (M := fun _ : Fin n ↦ ℝ) i (-1 : ℝ) = Pi.single i (2 : ℝ) by
        ext j; simp [Pi.single_apply]; split_ifs <;> ring]
    simp [Pi.norm_single]
  simpa using lifschitzChar_le_of_obstruction (k := 1) zero_le_one
    (x := Pi.single (M := fun _ : Fin n ↦ ℝ) i₁ 1)
    (y := Pi.single (M := fun _ : Fin n ↦ ℝ) i₁ (-1))
    (p := Pi.single (M := fun _ : Fin n ↦ ℝ) i₀ 1)
    (q := Pi.single (M := fun _ : Fin n ↦ ℝ) i₀ (-1))
    (by linarith [hsame i₁])
    (hcoord 1 1 (by norm_num) (by norm_num))
    (hcoord (-1) 1 (by norm_num) (by norm_num))
    (hcoord 1 (-1) (by norm_num) (by norm_num))
    (hcoord (-1) (-1) (by norm_num) (by norm_num))
    (by linarith [hsame i₀])

/-- The sequence space `ℓ¹(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 1`) has Lifschitz characteristic `1`. -/
public theorem lifschitzChar_lp_one_eq_one : lifschitzChar (lp (fun _ : ℕ ↦ ℝ) 1) = 1 := by
  refine le_antisymm ?_ (one_le_lifschitzChar _)
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 1
  have hsum : ∀ a b : ℝ, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 a +
      lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 b‖ = |a| + |b| := by
    intro a b
    let f : ℕ → ℝ := fun i ↦ if i = 0 then a else b
    have hsum_eq : ∑ i ∈ ({0, 1} : Finset ℕ), lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (f i) =
        lp.single 1 0 a + lp.single 1 1 b := by
      rw [Finset.sum_pair (by decide)]; simp [f]
    have hnorm := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ)
      (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) f {0, 1}
    rw [hsum_eq, Finset.sum_pair (by decide)] at hnorm
    simpa [f, Real.norm_eq_abs] using hnorm
  have hxy : 1 ≤ dist (0 : lp (fun _ : ℕ ↦ ℝ) 1) (e₀ + e₁) := by
    rw [dist_zero_left, hsum 1 1]; norm_num
  have hpq : 2 ≤ dist e₀ e₁ := by
    rw [dist_eq_norm, show e₀ - e₁ = lp.single 1 0 (1 : ℝ) + lp.single 1 1 (-1) by
      dsimp [e₀, e₁]; rw [sub_eq_add_neg, ← lp.single_neg]]
    rw [hsum 1 (-1)]; norm_num
  simpa using lifschitzChar_le_of_obstruction (k := 1) zero_le_one
    (x := (0 : lp (fun _ : ℕ ↦ ℝ) 1)) (y := e₀ + e₁) (p := e₀) (q := e₁)
    hxy
    (by simp [e₀, dist_zero_right, lp.norm_single])
    (by simp [e₁, dist_zero_right, lp.norm_single])
    (by rw [dist_eq_norm, show e₀ - (e₀ + e₁) = -e₁ by abel, norm_neg]; simp [e₁, lp.norm_single])
    (by rw [dist_eq_norm, show e₁ - (e₀ + e₁) = -e₀ by abel, norm_neg]; simp [e₀, lp.norm_single])
    hpq

/-- The sequence space `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) has Lifschitz characteristic `1`. -/
public theorem lifschitzChar_lp_top_eq_one : lifschitzChar (lp (fun _ : ℕ ↦ ℝ) ⊤) = 1 := by
  refine le_antisymm ?_ (one_le_lifschitzChar _)
  have hcoord : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      dist (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 a)
        (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 1 b) ≤ 1 := by
    intro a b ha hb
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, lp.coeFn_single, lp.coeFn_single]
    exact pi_two_coord_norm_le_one 0 1 (by decide) a b ha hb j
  have hsame : ∀ i : ℕ,
      dist (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ i 1)
        (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ i (-1)) = 2 := by
    intro i
    rw [dist_eq_norm, ← lp.single_sub, show (1 : ℝ) - (-1) = 2 by norm_num,
      lp.norm_single (by simp)]
    norm_num
  simpa using lifschitzChar_le_of_obstruction (k := 1) zero_le_one
    (x := lp.single ⊤ 1 1) (y := lp.single ⊤ 1 (-1))
    (p := lp.single ⊤ 0 1) (q := lp.single ⊤ 0 (-1))
    (by linarith [hsame 1])
    (hcoord 1 1 (by norm_num) (by norm_num))
    (hcoord (-1) 1 (by norm_num) (by norm_num))
    (hcoord 1 (-1) (by norm_num) (by norm_num))
    (hcoord (-1) (-1) (by norm_num) (by norm_num))
    (by linarith [hsame 0])

/-- For any real normed space `E`, the closed unit ball `Metric.closedBall (0 : E) 1` has
Lifschitz characteristic at most `lifschitzChar E`. -/
public theorem lifschitzChar_closedBall_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    lifschitzChar (Metric.closedBall (0 : E) 1) ≤ lifschitzChar E := by
  rw [lifschitzChar_def]
  refine iSup₂_le fun c hc ↦ le_lifschitzChar_of_areCRegularBalls ⟨hc.1, fun k hk ↦ ?_⟩
  obtain ⟨μ, hμ, α, hα, hreg⟩ := hc.2 k hk
  refine ⟨μ, hμ, α, hα, fun x y r hr hxy ↦ ?_⟩
  by_cases hnonempty : (Metric.closedBall x ((1 + μ) * r) ∩
      Metric.closedBall y (k * (1 + μ) * r)).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hnonempty
    have hk0 : 0 ≤ k := by
      have h0 : 0 ≤ k * (1 + μ) * r := dist_nonneg.trans hw₀.2
      have hpos : 0 < (1 + μ) * r := mul_pos (by linarith [hμ.1]) hr
      rw [mul_assoc] at h0
      exact nonneg_of_mul_nonneg_left h0 hpos
    have hxy_upper : dist x y ≤ (1 + k) * (1 + μ) * r := by
      have h1 : dist x w₀ ≤ (1 + μ) * r := by rw [dist_comm]; exact hw₀.1
      have h2 : dist w₀ y ≤ k * (1 + μ) * r := hw₀.2
      linarith [dist_triangle x w₀ y]
    let S : ℝ := (2 + max k 1) * (1 + μ) * r + 1
    have hS_pos : 0 < S := by
      have : 0 ≤ (2 + max k 1) * (1 + μ) * r := by
        have h2m : 0 ≤ 2 + max k 1 := by linarith [le_max_right k 1]
        have h1μ : 0 ≤ 1 + μ := by linarith [hμ.1]
        exact mul_nonneg (mul_nonneg h2m h1μ) hr.le
      linarith
    have hS_gt1 : (1 + k) * (1 + μ) * r < S := by
      have h1μr : 0 ≤ (1 + μ) * r := mul_nonneg (by linarith [hμ.1]) hr.le
      have hkm : 1 + k ≤ 2 + max k 1 := by linarith [le_max_left k 1]
      linarith [mul_le_mul_of_nonneg_right hkm h1μr]
    have hS_gt2 : (1 + μ) * r < S := by
      have h1μr : 0 ≤ (1 + μ) * r := mul_nonneg (by linarith [hμ.1]) hr.le
      have h1m : 1 ≤ 2 + max k 1 := by linarith [le_max_right k 1]
      linarith [mul_le_mul_of_nonneg_right h1m h1μr]
    let T : E → E := fun u ↦ (1 / S) • (u - x)
    have hT_dist : ∀ u v : E, dist (T u) (T v) = dist u v / S := fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : T u - T v = (1 / S) • (u - v) := by
        dsimp [T]; rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [hsub, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hS_pos.le)]
      ring
    have hx_mem : T x ∈ Metric.closedBall (0 : E) 1 := by
      simp [T, sub_self, smul_zero, Metric.mem_closedBall]
    have hy_mem : T y ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy0 : T y = T y - T x := by simp [T]
      rw [hy0, ← dist_eq_norm, hT_dist, dist_comm, div_le_one hS_pos]
      exact hxy_upper.trans hS_gt1.le
    have hr'_pos : 0 < r / S := div_pos hr hS_pos
    have hxy' : (1 - μ) * (r / S) ≤ dist (⟨T x, hx_mem⟩ : Metric.closedBall (0 : E) 1)
        ⟨T y, hy_mem⟩ := by
      change (1 - μ) * (r / S) ≤ dist (T x) (T y)
      rw [hT_dist, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hxy hS_pos.le
    obtain ⟨z', hz'⟩ := hreg ⟨T x, hx_mem⟩ ⟨T y, hy_mem⟩ (r / S) hr'_pos hxy'
    refine ⟨x + S • z'.val, fun w hw ↦ Metric.mem_closedBall.mpr ?_⟩
    have hw_mem : T w ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hw0 : T w = T w - T x := by simp [T]
      rw [hw0, ← dist_eq_norm, hT_dist, div_le_one hS_pos]
      exact hw.1.trans hS_gt2.le
    have hw_in : (⟨T w, hw_mem⟩ : Metric.closedBall (0 : E) 1) ∈
        Metric.closedBall ⟨T x, hx_mem⟩ ((1 + μ) * (r / S)) ∩
        Metric.closedBall ⟨T y, hy_mem⟩ (k * (1 + μ) * (r / S)) := by
      refine ⟨?_, ?_⟩
      · change dist (T w) (T x) ≤ (1 + μ) * (r / S)
        rw [hT_dist, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hw.1 hS_pos.le
      · change dist (T w) (T y) ≤ k * (1 + μ) * (r / S)
        rw [hT_dist, show k * (1 + μ) * (r / S) = k * (1 + μ) * r / S by ring]
        exact div_le_div_of_nonneg_right hw.2 hS_pos.le
    have hTz' : dist (T w) z'.val ≤ α * (r / S) := hz' hw_in
    have hwz : dist w (x + S • z'.val) = S * dist (T w) z'.val := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : w - (x + S • z'.val) = S • (T w - z'.val) := by
        dsimp [T]
        rw [smul_sub, smul_smul, mul_one_div_cancel hS_pos.ne', one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hS_pos.le]
    rw [hwz]
    calc S * dist (T w) z'.val ≤ S * (α * (r / S)) := mul_le_mul_of_nonneg_left hTz' hS_pos.le
      _ = α * r := by field_simp [hS_pos.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hnonempty
    rw [hnonempty]
    exact ⟨x, Set.empty_subset _⟩

/-- The closed unit ball in `ℓ¹(ℕ, ℝ)` (`Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1`) has
Lifschitz characteristic `1`. -/
public theorem lifschitzChar_closedBall_lp_one_eq_one :
    lifschitzChar (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) = 1 :=
  le_antisymm
    ((lifschitzChar_closedBall_le _).trans lifschitzChar_lp_one_eq_one.le)
    (one_le_lifschitzChar _)

end SequenceAndSupSpaces

end Metric
