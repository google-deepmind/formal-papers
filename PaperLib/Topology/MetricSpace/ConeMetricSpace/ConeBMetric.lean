module

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Cone $b$-Metric Spaces and Positive Linear Operators on Cones

This module develops the theory of cone $b$-metric spaces over cones in real vector spaces and
real normed spaces, together with positive bounded linear operators, Gelfand spectral radius
contractions, and Neumann series on cones:

1. **Cone $b$-metric spaces (`PaperLib.ConeMetric.IsConeBMetric`)**: axiomatization with relaxed
   triangle constant $b \ge 1$, basic order/cone accessors, monotonicity in $b$, equivalence at
   $b = 1$ with `PaperLib.ConeMetric.IsConeMetric`, uniqueness of sequential limits over solid
   cones (without assuming normality), power-rescaled cone distances
   `PaperLib.ConeMetric.rpowConeDist` with constant $2^{p - 1}$ for $p \ge 1$, and completeness
   of `(X, rpowConeDist v dist p)` for any complete metric space `X` over a solid cone.
2. **Positive linear operators and Neumann series on cones**: order preservation for linear and
   continuous linear operators preserving a cone $P$, decay $A^n w \to 0$ when
   `gelfandRadius A < 1`, fixed-point comparison $u \le_P A u \implies u = 0$ in $P$, spectral
   radius rescaling for $1 \le b$, summability of $\sum_{n=0}^\infty A^n$, invertibility of
   $1 - A$ with `Ring.inverse (1 - A) = ∑' n : ℕ, A ^ n`, cone invariance of $(1 - A)^{-1}$ and
   Neumann partial-sum bounds, and the linear comparison estimate
   $u \le_P z + A u \implies u \le_P \bigl(\sum_{n=0}^\infty A^n\bigr) z$.

## Main definitions

- `PaperLib.ConeMetric.IsConeBMetric`, `PaperLib.ConeMetric.rpowConeDist`.

## Main results

- `PaperLib.ConeMetric.IsConeMetric.isConeBMetric`, `PaperLib.ConeMetric.isConeBMetric_one_iff`,
  `PaperLib.ConeMetric.IsConeBMetric.mono_const`,
  `PaperLib.ConeMetric.IsConeBMetric.convergesTo_unique`.
- `PaperLib.ConeMetric.isConeBMetric_rpowConeDist`,
  `PaperLib.ConeMetric.isComplete_rpowConeDist_dist`.
- `PaperLib.ConeMetric.coneLe_apply_of_mapsTo`, `PaperLib.ConeMetric.coneLe_apply_iff_mapsTo`,
  `PaperLib.ConeMetric.pow_apply_mem_of_mapsTo`,
  `PaperLib.ConeMetric.coneLe_pow_apply_of_mapsTo`,
  `PaperLib.ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one`,
  `PaperLib.ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one`,
  `PaperLib.ConeMetric.gelfandRadius_lt_one_of_smul_lt_one`.
- `PaperLib.ConeMetric.summable_pow_of_gelfandRadius_lt_one`,
  `PaperLib.ConeMetric.isUnit_one_sub_of_gelfandRadius_lt_one`,
  `PaperLib.ConeMetric.one_sub_inv_eq_tsum`,
  `PaperLib.ConeMetric.tsum_pow_apply_mem_cone`,
  `PaperLib.ConeMetric.one_sub_inv_apply_mem_cone`,
  `PaperLib.ConeMetric.one_sub_inv_apply_mem_cone_of_norm_lt_one`,
  `PaperLib.ConeMetric.geom_sum_coneLe_tsum_pow`,
  `PaperLib.ConeMetric.coneLe_tsum_pow_apply_of_coneLe_add`.

## References

- N. Hussain and M. H. Shah, *KKM mappings in cone $b$-metric spaces*, Computers & Mathematics
  with Applications **62** (2011), no. 4, 1677–1684, doi:10.1016/j.camwa.2011.06.004.
- H. Huang and S. Xu, *Fixed point theorems of contractive mappings in cone $b$-metric spaces
  and applications*, Fixed Point Theory and Applications **2013** (2013),
  doi:10.1186/1687-1812-2013-112.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer-Verlag, New York, 2003,
  doi:10.1007/978-0-387-21593-8.
- W. Rudin, *Functional Analysis*, McGraw-Hill, New York, 1991, ISBN 978-0-07-054236-5.
* Talat Nazir, Mujahid Abbas, Sergei Silvestrov, *Perov type T-contractive Mappings on Cone
  b-Metric Spaces with Generalized c-Distance*, arXiv:2208.12575 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology NNReal

namespace PaperLib.ConeMetric

/-! ### Cone $b$-Metric Spaces -/

section ConeBMetricAxioms

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A mapping $d : X \times X \to E$ is a *cone $b$-metric* with constant $b$ with respect to
$P \subseteq E$ if $1 \le b$, $0 \le_P d(x, y)$, $d(x, y) = 0 \iff x = y$, $d(x, y) = d(y, x)$,
and $d(x, z) \le_P b \cdot (d(x, y) + d(y, z))$ for all $x, y, z \in X$. -/
@[expose]
def IsConeBMetric (P : Set E) (b : ℝ) (d : X → X → E) : Prop :=
  1 ≤ b ∧ (∀ x y, coneLe P 0 (d x y)) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, coneLe P (d x z) (b • (d x y + d y z))

/-- Definitional unfolding of `PaperLib.ConeMetric.IsConeBMetric`. -/
lemma isConeBMetric_def (P : Set E) (b : ℝ) (d : X → X → E) :
    IsConeBMetric P b d =
      (1 ≤ b ∧ (∀ x y, coneLe P 0 (d x y)) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, coneLe P (d x z) (b • (d x y + d y z))) := rfl

/-- Unfolding characterization of `PaperLib.ConeMetric.IsConeBMetric`. -/
@[grind =]
lemma isConeBMetric_iff {P : Set E} {b : ℝ} {d : X → X → E} :
    IsConeBMetric P b d ↔
      1 ≤ b ∧ (∀ x y, coneLe P 0 (d x y)) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, coneLe P (d x z) (b • (d x y + d y z)) := Iff.rfl

/-- The relaxed triangle constant $b$ of a cone $b$-metric satisfies $1 \le b$. -/
lemma IsConeBMetric.one_le {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d) :
    1 ≤ b := hd.1

/-- The relaxed triangle constant $b$ of a cone $b$-metric is strictly positive. -/
lemma IsConeBMetric.pos {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d) :
    0 < b := zero_lt_one.trans_le hd.one_le

/-- The relaxed triangle constant $b$ of a cone $b$-metric is nonnegative. -/
lemma IsConeBMetric.b_nonneg {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d) :
    0 ≤ b := hd.pos.le

/-- Cone nonnegativity $0 \le_P d(x, y)$ of a cone $b$-metric. -/
lemma IsConeBMetric.coneLe_zero {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d)
    (x y : X) : coneLe P 0 (d x y) := hd.2.1 x y

/-- Every distance value $d(x, y)$ of a cone $b$-metric belongs to $P$. -/
lemma IsConeBMetric.mem_cone {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d)
    (x y : X) : d x y ∈ P := coneLe_zero_left.mp (hd.coneLe_zero x y)

/-- A cone $b$-metric vanishes if and only if its arguments are equal. -/
lemma IsConeBMetric.eq_zero_iff {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d)
    {x y : X} : d x y = 0 ↔ x = y := hd.2.2.1 x y

/-- Self-distance vanishes in any cone $b$-metric space. -/
lemma IsConeBMetric.self {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d) (x : X) :
    d x x = 0 := hd.eq_zero_iff.mpr rfl

/-- Symmetry of a cone $b$-metric. -/
lemma IsConeBMetric.symm {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d)
    (x y : X) : d x y = d y x := hd.2.2.2.1 x y

/-- Relaxed triangle inequality $d(x, z) \le_P b \cdot (d(x, y) + d(y, z))$ of a cone
$b$-metric. -/
lemma IsConeBMetric.triangle {P : Set E} {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d)
    (x y z : X) : coneLe P (d x z) (b • (d x y + d y z)) := hd.2.2.2.2 x y z

/-- Every cone metric space over a real vector space is a cone $b$-metric space with constant
$b = 1$. -/
theorem IsConeMetric.isConeBMetric {P : Set E} {d : X → X → E} (hd : IsConeMetric P d) :
    IsConeBMetric P 1 d :=
  ⟨le_rfl, hd.coneLe_zero, fun _ _ ↦ hd.eq_zero_iff, hd.symm, fun x y z ↦ by
    simpa only [one_smul] using hd.triangle x z y⟩

/-- A mapping $d : X \times X \to E$ is a cone $b$-metric with constant $b = 1$ if and only if
it is a cone metric. -/
theorem isConeBMetric_one_iff {P : Set E} {d : X → X → E} :
    IsConeBMetric P 1 d ↔ IsConeMetric P d := by
  refine ⟨fun hd ↦ ⟨hd.coneLe_zero, fun _ _ ↦ hd.eq_zero_iff, hd.symm, fun x y z ↦ ?_⟩,
    IsConeMetric.isConeBMetric⟩
  simpa only [one_smul] using hd.triangle x z y

end ConeBMetricAxioms

section NormedConeBMetricTheory

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of a cone $b$-metric in its constant: if $d$ is a cone $b$-metric over a cone
$P$ and $b \le b'$, then $d$ is also a cone $b'$-metric over $P$. -/
theorem IsConeBMetric.mono_const {P : Set E} (hP : IsCone P) {b b' : ℝ} {d : X → X → E}
    (hd : IsConeBMetric P b d) (hbb' : b ≤ b') : IsConeBMetric P b' d := by
  refine ⟨hd.one_le.trans hbb', hd.coneLe_zero, fun _ _ ↦ hd.eq_zero_iff, hd.symm, ?_⟩
  intro x y z
  refine hP.coneLe_trans (hd.triangle x y z) ?_
  rw [coneLe_iff, ← sub_smul]
  exact hP.smul_mem (sub_nonneg.mpr hbb') (hP.add_mem (hd.mem_cone x y) (hd.mem_cone y z))

/-- Over a solid cone (without assuming normality), limits of convergent sequences in a cone
$b$-metric space are unique. -/
theorem IsConeBMetric.convergesTo_unique {P : Set E} (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {b : ℝ} {d : X → X → E} (hd : IsConeBMetric P b d)
    {u : ℕ → X} {x y : X} (hx : ConvergesTo P d u x) (hy : ConvergesTo P d u y) : x = y := by
  obtain ⟨c₀, hc₀⟩ := hsolid
  have hle : ∀ k : ℕ, coneLe P (d x y) (((k : ℝ) + 1)⁻¹ • c₀) := by
    intro k
    let t : ℝ := (2 * b * ((k : ℝ) + 1))⁻¹
    have hb_pos : 0 < b := hd.pos
    have ht_pos : 0 < t := by positivity
    have hc_int : coneLl P 0 (t • c₀) :=
      coneLl_zero_left.mpr (smul_mem_interior_of_pos hP hc₀ ht_pos)
    obtain ⟨N₁, hN₁⟩ := convergesTo_iff_ge.mp hx (t • c₀) hc_int
    obtain ⟨N₂, hN₂⟩ := convergesTo_iff_ge.mp hy (t • c₀) hc_int
    let n : ℕ := max N₁ N₂
    have h1 : coneLe P (d (u n) x) (t • c₀) := coneLl_imp_coneLe (hN₁ n (le_max_left _ _))
    have h2 : coneLe P (d (u n) y) (t • c₀) := coneLl_imp_coneLe (hN₂ n (le_max_right _ _))
    have htri : coneLe P (d x y) (b • (d (u n) x + d (u n) y)) := by
      simpa only [hd.symm x (u n)] using hd.triangle x (u n) y
    have hsum : coneLe P (b • (d (u n) x + d (u n) y)) (b • (t • c₀ + t • c₀)) :=
      hP.coneLe_smul hd.b_nonneg (hP.coneLe_add_add h1 h2)
    have hscale : b • (t • c₀ + t • c₀) = ((k : ℝ) + 1)⁻¹ • c₀ := by
      rw [← add_smul, smul_smul]
      congr 1
      dsimp only [t]
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hb_pos.ne', hk_ne]
      norm_num
    exact hP.coneLe_trans htri (hscale ▸ hsum)
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • c₀ - d x y) atTop (𝓝 (-d x y)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [zero_smul, zero_sub] using (hinv.smul_const c₀).sub_const (d x y)
  have hneg : -d x y ∈ P := hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hle)
  exact hd.eq_zero_iff.mp (hP.eq_zero_of_neg_mem (hd.mem_cone x y) hneg)

end NormedConeBMetricTheory

/-! ### Power-Rescaled Cone $b$-Metrics -/

section RpowConeDist

/-- Power-rescaled cone distance $(x, y) \mapsto \varphi(x, y)^p \cdot v$ along a direction
vector $v \in E$ for a real exponent $p \in \mathbb{R}$. -/
@[expose]
noncomputable def rpowConeDist {X E : Type*} [SMul ℝ E]
    (v : E) (φ : X → X → ℝ) (p : ℝ) (x y : X) : E :=
  (φ x y ^ p) • v

/-- Definitional unfolding of `PaperLib.ConeMetric.rpowConeDist`. -/
lemma rpowConeDist_def {X E : Type*} [SMul ℝ E]
    (v : E) (φ : X → X → ℝ) (p : ℝ) (x y : X) :
    rpowConeDist v φ p x y = (φ x y ^ p) • v := rfl

/-- Pointwise formula for `PaperLib.ConeMetric.rpowConeDist`. -/
@[simp, grind =]
lemma rpowConeDist_apply {X E : Type*} [SMul ℝ E]
    (v : E) (φ : X → X → ℝ) (p : ℝ) (x y : X) :
    rpowConeDist v φ p x y = (φ x y ^ p) • v := rfl

private lemma rpow_add_le_two_rpow_mul {a c p : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 1 ≤ p) :
    (a + c) ^ p ≤ 2 ^ (p - 1) * (a ^ p + c ^ p) := by
  lift a to ℝ≥0 using ha
  lift c to ℝ≥0 using hc
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a c hp

/-- For any cone $P \subseteq E$, nonzero vector $v \in P \setminus \{0\}$, exponent $p \ge 1$,
and metric-like function $\varphi : X \times X \to \mathbb{R}$, the power-rescaled map
$(x, y) \mapsto \varphi(x, y)^p \cdot v$ is a cone $b$-metric over $P$ with constant
$b = 2^{p - 1}$. -/
theorem isConeBMetric_rpowConeDist {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {v : E} (hv : v ∈ P) (hv0 : v ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) {φ : X → X → ℝ}
    (hφ_nonneg : ∀ x y, 0 ≤ φ x y) (hφ_zero : ∀ x y, φ x y = 0 ↔ x = y)
    (hφ_symm : ∀ x y, φ x y = φ y x) (hφ_tri : ∀ x y z, φ x z ≤ φ x y + φ y z) :
    IsConeBMetric P (2 ^ (p - 1)) (rpowConeDist v φ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨Real.one_le_rpow one_le_two (sub_nonneg.mpr hp), ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [coneLe_zero_left, rpowConeDist_apply]
    exact hP.smul_mem (Real.rpow_nonneg (hφ_nonneg x y) p) hv
  · intro x y
    rw [rpowConeDist_apply, smul_eq_zero, or_iff_left hv0,
      Real.rpow_eq_zero (hφ_nonneg x y) hp_pos.ne']
    exact hφ_zero x y
  · intro x y
    rw [rpowConeDist_apply, rpowConeDist_apply, hφ_symm x y]
  · intro x y z
    rw [coneLe_iff, rpowConeDist_apply, rpowConeDist_apply, rpowConeDist_apply,
      ← add_smul, smul_smul, ← sub_smul]
    refine hP.smul_mem (sub_nonneg.mpr ?_) hv
    calc
      φ x z ^ p ≤ (φ x y + φ y z) ^ p :=
        Real.rpow_le_rpow (hφ_nonneg x z) (hφ_tri x y z) hp_pos.le
      _ ≤ 2 ^ (p - 1) * (φ x y ^ p + φ y z ^ p) :=
        rpow_add_le_two_rpow_mul (hφ_nonneg x y) (hφ_nonneg y z) hp

private lemma exists_not_coneLe_nat_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {v : E} (hv : v ∈ P) (hv0 : v ≠ 0) (c₀ : E) :
    ∃ N₀ : ℕ, ¬ coneLe P (((N₀ : ℝ) + 1) • v) c₀ := by
  by_contra! hle
  have hmem : ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ • c₀ - v ∈ P := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hscaled : ((k : ℝ) + 1)⁻¹ • (c₀ - ((k : ℝ) + 1) • v) ∈ P :=
      hP.smul_mem (inv_pos.mpr hk_pos).le (coneLe_iff.mp (hle k))
    rwa [smul_sub, inv_smul_smul₀ hk_pos.ne'] at hscaled
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • c₀ - v) atTop (𝓝 (-v)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [zero_smul, zero_sub] using (hinv.smul_const c₀).sub_const v
  have hneg : -v ∈ P := hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  exact hv0 (hP.eq_zero_of_neg_mem hv hneg)

/-- If $(X, \mathrm{dist})$ is a complete metric space, $P \subseteq E$ is a solid cone,
$v \in P$, and $p \ge 1$, then $(X, (x, y) \mapsto \mathrm{dist}(x, y)^p \cdot v)$ is a complete
cone $b$-metric space over $P$. -/
theorem isComplete_rpowConeDist_dist {X E : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) (hsolid : (interior P).Nonempty)
    {v : E} (hv : v ∈ P) {p : ℝ} (hp : 1 ≤ p) :
    IsComplete P (rpowConeDist v (dist : X → X → ℝ) p) := by
  rw [isComplete_iff]
  intro u hu
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨u 0, convergesTo_iff.mpr fun c hc ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    simpa only [rpowConeDist_apply, smul_zero] using hc
  · obtain ⟨c₀, hc₀⟩ := hsolid
    obtain ⟨N₀, hN₀⟩ := exists_not_coneLe_nat_smul hP hv hv0 c₀
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let δ : ℝ := ε ^ p / ((N₀ : ℝ) + 1)
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) + 1 := by positivity
      have hδ : 0 < δ := div_pos (Real.rpow_pos_of_pos hε p) hN₀_pos
      have hδc₀ : coneLl P 0 (δ • c₀) :=
        coneLl_zero_left.mpr (smul_mem_interior_of_pos hP hc₀ hδ)
      obtain ⟨m, hm⟩ := isCauchySeq_iff.mp hu (δ • c₀) hδc₀
      refine ⟨m, fun i hi j hj ↦ ?_⟩
      by_contra! hle_dist
      have hrpow_le : δ * ((N₀ : ℝ) + 1) ≤ dist (u i) (u j) ^ p := by
        have hdiv : δ * ((N₀ : ℝ) + 1) = ε ^ p := div_mul_cancel₀ (ε ^ p) hN₀_pos.ne'
        rw [hdiv]
        exact Real.rpow_le_rpow hε.le hle_dist hp_pos.le
      have hstep1 :
          coneLe P (δ • (((N₀ : ℝ) + 1) • v)) (rpowConeDist v dist p (u i) (u j)) := by
        rw [coneLe_iff, rpowConeDist_apply, smul_smul, ← sub_smul]
        exact hP.smul_mem (sub_nonneg.mpr hrpow_le) hv
      have hstep2 : coneLe P (rpowConeDist v dist p (u i) (u j)) (δ • c₀) :=
        coneLl_imp_coneLe (hm i hi j hj)
      have hscaled := hP.coneLe_smul (inv_pos.mpr hδ).le (hP.coneLe_trans hstep1 hstep2)
      rw [inv_smul_smul₀ hδ.ne', inv_smul_smul₀ hδ.ne'] at hscaled
      exact hN₀ hscaled
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨x, convergesTo_iff_ge.mpr fun c hc ↦ ?_⟩
    have hdist_zero : Tendsto (fun n : ℕ ↦ dist (u n) x) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hx
    have hrpow_zero : Tendsto (fun n : ℕ ↦ dist (u n) x ^ p) atTop (𝓝 0) :=
      hdist_zero.rpow_const_nhds_zero hp_pos
    have hzero : Tendsto (fun n : ℕ ↦ rpowConeDist v dist p (u n) x) atTop (𝓝 0) := by
      simpa only [rpowConeDist_apply, zero_smul] using hrpow_zero.smul_const v
    exact eventually_coneLl_of_tendsto_zero hzero hc

end RpowConeDist

/-! ### Positive Linear Operators and Neumann Series on Cones -/

section PositiveOperators

/-- A linear endomorphism preserving a subset $P \subseteq E$ is monotone with respect to
`coneLe P`. -/
theorem coneLe_apply_of_mapsTo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {A : E →ₗ[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) {x y : E}
    (hxy : coneLe P x y) : coneLe P (A x) (A y) := by
  rw [coneLe_iff, ← map_sub]
  exact hAP (y - x) hxy

/-- A linear endomorphism $A : E \to E$ is monotone with respect to `coneLe P` if and only if
$A$ maps $P$ into $P$. -/
theorem coneLe_apply_iff_mapsTo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {A : E →ₗ[ℝ] E} :
    (∀ x y : E, coneLe P x y → coneLe P (A x) (A y)) ↔ ∀ x ∈ P, A x ∈ P := by
  refine ⟨fun h x hx ↦ ?_, fun hAP _ _ hxy ↦ coneLe_apply_of_mapsTo hAP hxy⟩
  have hle := h 0 x (coneLe_zero_left.mpr hx)
  rwa [map_zero, coneLe_zero_left] at hle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every iterate $A^n$ ($n \in \mathbb{N}$) of a continuous linear endomorphism $A$ that maps
$P$ into $P$ also maps $P$ into $P$. -/
theorem pow_apply_mem_of_mapsTo {P : Set E} {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P)
    {x : E} (hx : x ∈ P) (n : ℕ) : (A ^ n) x ∈ P := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ']
    exact hAP _ ih

/-- Every iterate $A^n$ ($n \in \mathbb{N}$) of a continuous linear endomorphism $A$ preserving
$P$ is monotone with respect to `coneLe P`. -/
theorem coneLe_pow_apply_of_mapsTo {P : Set E} {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P)
    {x y : E} (hxy : coneLe P x y) (n : ℕ) : coneLe P ((A ^ n) x) ((A ^ n) y) := by
  rw [coneLe_iff, ← map_sub]
  exact pow_apply_mem_of_mapsTo hAP hxy n

/-- If the Gelfand spectral radius of a continuous linear operator $A : E \to E$ satisfies
$r(A) < 1$, then $A^n w \to 0$ as $n \to \infty$ for every $w \in E$. -/
theorem tendsto_pow_apply_zero_of_gelfandRadius_lt_one {A : E →L[ℝ] E}
    (hr : gelfandRadius A < 1) (w : E) :
    Tendsto (fun n : ℕ ↦ (A ^ n) w) atTop (𝓝 0) := by
  let r : ℝ := (gelfandRadius A + 1) / 2
  have hr_nonneg : 0 ≤ r := by positivity [gelfandRadius_nonneg A]
  have hAr : gelfandRadius A < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hAr
  have hlim : Tendsto (fun n : ℕ ↦ C * ‖w‖ * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr1).const_mul (C * ‖w‖)
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  calc
    ‖(A ^ n) w‖ ≤ ‖A ^ n‖ * ‖w‖ := ContinuousLinearMap.le_opNorm (A ^ n) w
    _ ≤ (C * r ^ n) * ‖w‖ := mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg w)
    _ = C * ‖w‖ * r ^ n := by ring

/-- If $P \subseteq E$ is a cone, $A : E \to E$ is a continuous linear operator mapping $P$
into $P$ with $r(A) < 1$, and $u \in P$ satisfies $u \le_P A u$, then $u = 0$. -/
theorem eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one {P : Set E} (hP : IsCone P)
    {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) (hr : gelfandRadius A < 1)
    {u : E} (hu : u ∈ P) (huA : coneLe P u (A u)) : u = 0 := by
  have hle : ∀ n : ℕ, coneLe P u ((A ^ n) u) := by
    intro n
    induction n with
    | zero => simpa using hP.coneLe_refl u
    | succ n ih =>
      have hstep : coneLe P ((A ^ n) u) ((A ^ (n + 1)) u) := by
        rw [pow_succ]
        exact coneLe_pow_apply_of_mapsTo hAP huA n
      exact hP.coneLe_trans ih hstep
  have htend : Tendsto (fun n : ℕ ↦ (A ^ n) u - u) atTop (𝓝 (-u)) := by
    simpa using (tendsto_pow_apply_zero_of_gelfandRadius_lt_one hr u).sub_const u
  have hneg : -u ∈ P := hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hle)
  exact hP.eq_zero_of_neg_mem hu hneg

/-- If $1 \le b$ and $r(b \cdot A) < 1$, then $r(A) < 1$. -/
theorem gelfandRadius_lt_one_of_smul_lt_one {b : ℝ} (hb : 1 ≤ b)
    {A : E →L[ℝ] E} (hr : gelfandRadius (b • A) < 1) : gelfandRadius A < 1 := by
  have hb_nonneg : 0 ≤ b := zero_le_one.trans hb
  have hsmul : gelfandRadius (b • A) = b * gelfandRadius A := by
    rw [gelfandRadius_smul, Real.norm_of_nonneg hb_nonneg]
  have hle : gelfandRadius A ≤ gelfandRadius (b • A) := by
    rw [hsmul]
    exact le_mul_of_one_le_left (gelfandRadius_nonneg A) hb
  exact hle.trans_lt hr

private lemma tsum_mem_of_mem {P : Set E} (hP : IsCone P) {f : ℕ → E}
    (hf_sum : Summable f) (hfP : ∀ n : ℕ, f n ∈ P) : (∑' n : ℕ, f n) ∈ P := by
  have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, f k) ∈ P := by
    intro N
    exact Finset.sum_induction f (fun x ↦ x ∈ P) (fun _ _ hx hy ↦ hP.add_mem hx hy)
      hP.zero_mem fun k _ ↦ hfP k
  exact hP.isClosed.mem_of_tendsto hf_sum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)

end PositiveOperators

section CompleteNeumann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a Banach space $E$, if $r(A) < 1$, then the Neumann series $\sum_{n=0}^\infty A^n$ is
summable in $E \to_L E$. -/
theorem summable_pow_of_gelfandRadius_lt_one {A : E →L[ℝ] E} (hr : gelfandRadius A < 1) :
    Summable (fun n : ℕ ↦ A ^ n) := by
  let r : ℝ := (gelfandRadius A + 1) / 2
  have hr_nonneg : 0 ≤ r := by positivity [gelfandRadius_nonneg A]
  have hAr : gelfandRadius A < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hAr
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_nonneg hr1).mul_left C) hbound

/-- On a Banach space $E$, if $r(A) < 1$, then $1 - A$ is a unit in $E \to_L E$. -/
theorem isUnit_one_sub_of_gelfandRadius_lt_one {A : E →L[ℝ] E} (hr : gelfandRadius A < 1) :
    IsUnit (1 - A) :=
  have hsum := summable_pow_of_gelfandRadius_lt_one hr
  ⟨⟨1 - A, ∑' n : ℕ, A ^ n, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

/-- On a Banach space $E$, if $r(A) < 1$, then the inverse of $1 - A$ equals the Neumann series
$\sum_{n=0}^\infty A^n$. -/
theorem one_sub_inv_eq_tsum {A : E →L[ℝ] E} (hr : gelfandRadius A < 1) :
    Ring.inverse (1 - A) = ∑' n : ℕ, A ^ n := by
  have hsum := summable_pow_of_gelfandRadius_lt_one hr
  let u : (E →L[ℝ] E)ˣ :=
    ⟨1 - A, ∑' n : ℕ, A ^ n, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩
  exact Ring.inverse_unit u

/-- If $P \subseteq E$ is a cone in a Banach space $E$ and $A : E \to E$ is a continuous linear
operator preserving $P$ with $r(A) < 1$, then $\bigl(\sum_{n=0}^\infty A^n\bigr) u \in P$ for
every $u \in P$. -/
theorem tsum_pow_apply_mem_cone {P : Set E} (hP : IsCone P)
    {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) (hr : gelfandRadius A < 1)
    {u : E} (hu : u ∈ P) : (∑' n : ℕ, A ^ n) u ∈ P := by
  have hsum := summable_pow_of_gelfandRadius_lt_one hr
  let ev : (E →L[ℝ] E) →L[ℝ] E :=
    { toFun := fun T ↦ T u
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const u }
  have happ : (∑' n : ℕ, A ^ n) u = ∑' n : ℕ, (A ^ n) u := ev.map_tsum hsum
  rw [happ]
  exact tsum_mem_of_mem hP (ev.summable hsum) (pow_apply_mem_of_mapsTo hAP hu)

/-- If $P \subseteq E$ is a cone in a Banach space $E$ and $A : E \to E$ is a continuous linear
operator preserving $P$ with $r(A) < 1$, then $(1 - A)^{-1} u \in P$ for every $u \in P$. -/
theorem one_sub_inv_apply_mem_cone {P : Set E} (hP : IsCone P)
    {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) (hr : gelfandRadius A < 1)
    {u : E} (hu : u ∈ P) : Ring.inverse (1 - A) u ∈ P := by
  rw [one_sub_inv_eq_tsum hr]
  exact tsum_pow_apply_mem_cone hP hAP hr hu

/-- If $P \subseteq E$ is a cone in a Banach space $E$ and $A : E \to E$ is a continuous linear
operator preserving $P$ with $\|A\| < 1$, then $1 - A$ is invertible and $(1 - A)^{-1} u \in P$
for every $u \in P$. -/
theorem one_sub_inv_apply_mem_cone_of_norm_lt_one {P : Set E} (hP : IsCone P)
    {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) (hnorm : ‖A‖ < 1) :
    IsUnit (1 - A) ∧ ∀ u ∈ P, Ring.inverse (1 - A) u ∈ P := by
  have hr : gelfandRadius A < 1 := (gelfandRadius_le_norm A).trans_lt hnorm
  exact ⟨isUnit_one_sub_of_gelfandRadius_lt_one hr,
    fun _ hu ↦ one_sub_inv_apply_mem_cone hP hAP hr hu⟩

/-- For a continuous linear operator $A : E \to E$ preserving a cone $P$ in a Banach space $E$
with $r(A) < 1$, every partial sum of the Neumann series at $u \in P$ is dominated in $P$ by
the full Neumann series: $\sum_{k=0}^{m-1} A^k u \le_P \bigl(\sum_{n=0}^\infty A^n\bigr) u$. -/
theorem geom_sum_coneLe_tsum_pow {P : Set E} (hP : IsCone P)
    {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) (hr : gelfandRadius A < 1)
    {u : E} (hu : u ∈ P) (m : ℕ) :
    coneLe P (∑ k ∈ Finset.range m, (A ^ k) u) ((∑' n : ℕ, A ^ n) u) := by
  have hsum := summable_pow_of_gelfandRadius_lt_one hr
  have hsplit : ∑' n : ℕ, A ^ n = (∑ k ∈ Finset.range m, A ^ k) + ∑' n : ℕ, A ^ (n + m) :=
    (hsum.sum_add_tsum_nat_add m).symm
  have htail : ∑' n : ℕ, A ^ (n + m) = A ^ m * ∑' n : ℕ, A ^ n := by
    have hpow : (fun n : ℕ ↦ A ^ (n + m)) = fun n : ℕ ↦ A ^ m * A ^ n := by
      ext n
      rw [add_comm, pow_add]
    rw [hpow, hsum.tsum_mul_left]
  have hdiff : (∑' n : ℕ, A ^ n) u - ∑ k ∈ Finset.range m, (A ^ k) u =
      (A ^ m) ((∑' n : ℕ, A ^ n) u) := by
    have hsum_app : (∑ k ∈ Finset.range m, A ^ k) u = ∑ k ∈ Finset.range m, (A ^ k) u :=
      sum_apply (Finset.range m) (fun k ↦ A ^ k) u
    rw [← hsum_app, ← sub_apply, sub_eq_of_eq_add' hsplit, htail]
    rfl
  rw [coneLe_iff, hdiff]
  exact pow_apply_mem_of_mapsTo hAP (tsum_pow_apply_mem_cone hP hAP hr hu) m

/-- If $P \subseteq E$ is a cone in a Banach space $E$, $A : E \to E$ is a continuous linear
operator preserving $P$ with $r(A) < 1$, and $u \in P$ satisfies $u \le_P z + A u$, then
$u \le_P \bigl(\sum_{n=0}^\infty A^n\bigr) z$. -/
theorem coneLe_tsum_pow_apply_of_coneLe_add {P : Set E} (hP : IsCone P)
    {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) (hr : gelfandRadius A < 1)
    {u z : E} : u ∈ P → coneLe P u (z + A u) → coneLe P u ((∑' n : ℕ, A ^ n) z) := by
  intro _ huz
  have hsum := summable_pow_of_gelfandRadius_lt_one hr
  let S : E →L[ℝ] E := ∑' n : ℕ, A ^ n
  have hinv : S * (1 - A) = 1 := hsum.tsum_pow_mul_one_sub
  have hSu : S (u - A u) = u := by
    calc
      S (u - A u) = S ((1 - A) u) := by simp
      _ = (S * (1 - A)) u := rfl
      _ = (1 : E →L[ℝ] E) u := by rw [hinv]
      _ = u := rfl
  have hdiff : S z - u = S (z + A u - u) := by
    calc
      S z - u = S z - S (u - A u) := by rw [hSu]
      _ = S (z - (u - A u)) := (map_sub S z (u - A u)).symm
      _ = S (z + A u - u) := by rw [sub_sub_eq_add_sub]
  rw [coneLe_iff]
  change S z - u ∈ P
  rw [hdiff]
  exact tsum_pow_apply_mem_cone hP hAP hr (coneLe_iff.mp huz)

end CompleteNeumann

end PaperLib.ConeMetric
