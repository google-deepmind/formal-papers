module

public import PaperLib.Dynamics.NilfactorGowers.IntervalGowersNorm
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Action

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Quotient Coset Metrics, Compact Projective Limits, and Pronilsystems

Under standard Lean axioms, analytical, topological, and ergodic infrastructure for compact
nilmanifolds and
inverse-limit pronilsystems: $1$-Lipschitz complex radial clamping, quotient metric topology
compatibility and Stone–Weierstrass Lipschitz density, compact metrizable $\mathbb{N}$-indexed
projective limits, the intrinsic `MeasureTheory.IsPronilsystem` predicate, finite-level $L^2(\mu)$
bounded Lipschitz nilmanifold pullback approximation, and concrete positive/negative pronilsystem
witnesses including the two-point discrete ergodic pronilsystem
$\mathrm{Multiplicative}\,\mathbb{Z} / 2\mathbb{Z}$.

## Main declarations

* `Complex.radialClamp`, `Complex.norm_radialClamp_le`, `Complex.norm_radialClamp_sub_le`,
  `Complex.lipschitzWith_one_radialClamp`, `Complex.continuous_radialClamp`.
* `QuotientGroup.cosetPseudoMetricSpace`, `QuotientGroup.cosetMetricSpace`,
  `QuotientGroup.metrizableSpace_quotient_of_isClosed`, `QuotientGroup.continuous_cosetDist_left`,
  `QuotientGroup.IsCosetLipschitz`, `QuotientGroup.cosetLipNorm`,
  `Metric.exists_lipschitzWith_uniform_approx`,
  `QuotientGroup.exists_isCosetLipschitz_uniform_approx`, `QuotientGroup.mapOfLe`.
* `MeasureTheory.ProjectiveLimit`, `MeasureTheory.projectiveLimitStep`,
  `MeasureTheory.compactSpace_projectiveLimit`, `MeasureTheory.metrizableSpace_projectiveLimit`,
  `MeasureTheory.exists_projectiveLimit_pullback_uniform_approx`.
* `MeasureTheory.IsPronilsystem`, `MeasureTheory.IsPronilsystem.compactSpace`,
  `MeasureTheory.IsPronilsystem.metrizableSpace`,
  `MeasureTheory.exists_biInvariant_fullMeasure_of_ae`,
  `MeasureTheory.exists_nilmanifold_factor_lipschitz_pullback_approx`.
* `MeasureTheory.evenIntSubgroup`, `MeasureTheory.evenIntQuotEquiv`,
  `MeasureTheory.evenIntQuotHaar`, `MeasureTheory.isPronilsystem_evenInt`,
  `MeasureTheory.ergodic_evenInt`, `MeasureTheory.not_isPronilsystem_const_zmodTwo`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: 1-Lipschitz Complex Radial Clamping -/

namespace Complex

section RadialClamp

/-- Radial clamping $\rho_M(z) = z \min(1, M / |z|)$ onto the closed disk of radius $M$ in
$\mathbb{C}$: fixes points with $\|z\| \le M$ and radially rescales points outside. -/
noncomputable def radialClamp (M : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ M then z else ((M / ‖z‖ : ℝ) : ℂ) * z

lemma radialClamp_def (M : ℝ) (z : ℂ) :
    radialClamp M z = if ‖z‖ ≤ M then z else ((M / ‖z‖ : ℝ) : ℂ) * z := rfl

@[simp, grind =] theorem radialClamp_zero_left (z : ℂ) : radialClamp 0 z = 0 := by
  rw [radialClamp_def]; split_ifs with hz
  · exact norm_le_zero_iff.mp hz
  · simp

@[simp, grind =] theorem radialClamp_zero_right (M : ℝ) : radialClamp M 0 = 0 := by
  rw [radialClamp_def]; split_ifs <;> simp

/-- `Complex.radialClamp M` acts as the identity on the closed disk $\|z\| \le M$. -/
theorem radialClamp_of_norm_le {M : ℝ} {z : ℂ} (hz : ‖z‖ ≤ M) : radialClamp M z = z := by
  rw [radialClamp_def, ite_eq_left hz]

/-- Norm bound $\|\rho_M(z)\| \le M$ for $M \ge 0$. -/
theorem norm_radialClamp_le {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖radialClamp M z‖ ≤ M := by
  rw [radialClamp_def]; split_ifs with hz
  · exact hz
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM (lt_of_not_ge hz)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM hzpos.le),
      div_mul_cancel₀ M hzpos.ne']

private lemma norm_sub_sq_eq (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * starRingEnd ℂ v).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp [Complex.normSq_apply]; ring

private lemma norm_radialScale_eq {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : ¬ ‖z‖ ≤ M) :
    ‖((M / ‖z‖ : ℝ) : ℂ) * z‖ = M := by
  have hzpos : 0 < ‖z‖ := hM.trans (lt_of_not_ge hz)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hM hzpos),
    div_mul_cancel₀ M hzpos.ne']

/-- $1$-Lipschitz contraction property $\|\rho_M(z) - \rho_M(w)\| \le \|z - w\|$ for $M \ge 0$. -/
theorem norm_radialClamp_sub_le {M : ℝ} (hM : 0 ≤ M) (z w : ℂ) :
    ‖radialClamp M z - radialClamp M w‖ ≤ ‖z - w‖ := by
  rcases hM.eq_or_lt with rfl | hMpos
  · simp
  · rw [radialClamp_def, radialClamp_def]
    have hre_le (a b : ℂ) : (a * starRingEnd ℂ b).re ≤ ‖a‖ * ‖b‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, RingHomIsometric.norm_map])
    have hsq {a b : ℂ} (h : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2) : ‖a‖ ≤ ‖b‖ := by
      nlinarith [norm_nonneg a, norm_nonneg b]
    have hmixed (u v : ℂ) (hu : ‖u‖ ≤ M) (hv : ¬ ‖v‖ ≤ M) :
        ‖u - ((M / ‖v‖ : ℝ) : ℂ) * v‖ ≤ ‖u - v‖ := by
      apply hsq
      have hvpos : 0 < ‖v‖ := hMpos.trans (lt_of_not_ge hv)
      have ht1 : M / ‖v‖ < 1 := (div_lt_one hvpos).mpr (lt_of_not_ge hv)
      have htv : (M / ‖v‖) * ‖v‖ = M := div_mul_cancel₀ M hvpos.ne'
      have hrev : (u * starRingEnd ℂ (((M / ‖v‖ : ℝ) : ℂ) * v)).re =
          (M / ‖v‖) * (u * starRingEnd ℂ v).re := by simp; ring
      rw [norm_sub_sq_eq, norm_sub_sq_eq, norm_radialScale_eq hMpos hv, hrev]
      have hcs : (u * starRingEnd ℂ v).re ≤ M * ‖v‖ :=
        (hre_le u v).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg v))
      nlinarith [sq_nonneg (‖v‖ - M)]
    by_cases hz : ‖z‖ ≤ M <;> by_cases hw : ‖w‖ ≤ M <;> simp only [hz, hw, ↓reduceIte]
    · exact le_rfl
    · exact hmixed z w hz hw
    · rw [norm_sub_rev _ w, norm_sub_rev z w]; exact hmixed w z hw hz
    · apply hsq
      have hzpos : 0 < ‖z‖ := hMpos.trans (lt_of_not_ge hz)
      have hwpos : 0 < ‖w‖ := hMpos.trans (lt_of_not_ge hw)
      let a : ℝ := M / ‖z‖; let b : ℝ := M / ‖w‖
      have ha0 : 0 < a := div_pos hMpos hzpos; have hb0 : 0 < b := div_pos hMpos hwpos
      have ha1 : a < 1 := (div_lt_one hzpos).mpr (lt_of_not_ge hz)
      have hb1 : b < 1 := (div_lt_one hwpos).mpr (lt_of_not_ge hw)
      have haz : a * ‖z‖ = M := div_mul_cancel₀ M hzpos.ne'
      have hbw : b * ‖w‖ = M := div_mul_cancel₀ M hwpos.ne'
      have hreab : (((a : ℂ) * z) * starRingEnd ℂ ((b : ℂ) * w)).re =
          (a * b) * (z * starRingEnd ℂ w).re := by simp; ring
      rw [norm_sub_sq_eq, norm_sub_sq_eq, norm_radialScale_eq hMpos hz,
        norm_radialScale_eq hMpos hw, hreab]
      have hab_lt : a * b < 1 := by nlinarith
      have hab_prod : (a * b) * (‖z‖ * ‖w‖) = M ^ 2 := by rw [mul_mul_mul_comm, haz, hbw, sq]
      nlinarith [hre_le z w, sq_nonneg (‖z‖ - ‖w‖)]

/-- `Complex.radialClamp M` is $1$-Lipschitz whenever $M \ge 0$. -/
theorem lipschitzWith_one_radialClamp {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 1 (radialClamp M) :=
  LipschitzWith.mk_one fun z w ↦ by simpa only [dist_eq_norm] using norm_radialClamp_sub_le hM z w

/-- Continuity of `Complex.radialClamp M` whenever $M \ge 0$. -/
theorem continuous_radialClamp {M : ℝ} (hM : 0 ≤ M) : Continuous (radialClamp M) :=
  (lipschitzWith_one_radialClamp hM).continuous

end RadialClamp

end Complex

/-! ### Section 2: Quotient Metric Topology, Coset Lipschitz Norm, and Stone–Weierstrass Density -/

private lemma exists_uniform_approx_of_separatesPoints {α : Type*} [TopologicalSpace α]
    [CompactSpace α] (A : StarSubalgebra ℂ C(α, ℂ)) (hA : A.SeparatesPoints) (f : C(α, ℂ))
    {ε : ℝ} (hε : 0 < ε) : ∃ g ∈ A, ∀ x : α, ‖f x - g x‖ ≤ ε := by
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
  obtain ⟨g, hgA, hfg⟩ := Metric.mem_closure_iff.mp ((SetLike.ext_iff.mp htop f).mpr trivial) ε hε
  exact ⟨g, hgA, fun x ↦
    by rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist x).trans hfg.le⟩

namespace Metric

/-- **Compact Metric Stone–Weierstrass Lipschitz Density**: on any compact metric space $\alpha$,
Lipschitz continuous functions are uniformly dense in $C(\alpha, \mathbb{C})$. -/
theorem exists_lipschitzWith_uniform_approx {α : Type*} [MetricSpace α] [CompactSpace α]
    (f : C(α, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : NNReal) (g : C(α, ℂ)), LipschitzWith K g ∧ ∀ x, ‖f x - g x‖ ≤ ε := by
  let A : StarSubalgebra ℂ C(α, ℂ) :=
    { carrier := {g : C(α, ℂ) | ∃ K : NNReal, LipschitzWith K g}
      mul_mem' := fun {g₁ g₂} ⟨K₁, hg₁⟩ ⟨K₂, hg₂⟩ ↦
        ⟨‖g₁‖₊ * K₂ + K₁ * ‖g₂‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ by
          have h1 := hg₁.dist_le_mul x y; have h2 := hg₂.dist_le_mul x y
          simp only [mul_apply, dist_eq_norm, NNReal.coe_add, NNReal.coe_mul,
            coe_nnNorm] at h1 h2 ⊢
          have hle := (norm_add_le (g₁ x * (g₂ x - g₂ y)) ((g₁ x - g₁ y) * g₂ y)).trans_eq
            (by rw [norm_mul, norm_mul])
          rw [show g₁ x * g₂ x - g₁ y * g₂ y = g₁ x * (g₂ x - g₂ y) + (g₁ x - g₁ y) * g₂ y by ring]
          have ha := mul_le_mul (ContinuousMap.norm_coe_le_norm g₁ x) h2
            (norm_nonneg _) (norm_nonneg _)
          have hb := mul_le_mul h1 (ContinuousMap.norm_coe_le_norm g₂ y) (norm_nonneg _)
            (mul_nonneg K₁.coe_nonneg dist_nonneg)
          linarith⟩
      one_mem' := ⟨0, LipschitzWith.const _⟩
      add_mem' := fun {g₁ g₂} ⟨K₁, hg₁⟩ ⟨K₂, hg₂⟩ ↦ ⟨K₁ + K₂, hg₁.add hg₂⟩
      zero_mem' := ⟨0, LipschitzWith.const _⟩
      algebraMap_mem' := fun c ↦ ⟨0, LipschitzWith.const c⟩
      star_mem' := fun {g} ⟨K, hg⟩ ↦ ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [ContinuousMap.star_apply, dist_eq_norm, ← star_sub, norm_star] using
          hg.dist_le_mul x y⟩ }
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    let φ : C(α, ℂ) := ⟨fun w ↦ (dist w y : ℂ),
      Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
    refine ⟨φ, ⟨φ, ⟨1, LipschitzWith.mk_one fun w₁ w₂ ↦ ?_⟩, rfl⟩,
      fun heq ↦ hxy (dist_eq_zero.mp (Complex.ofReal_injective (by simpa [φ] using heq)))⟩
    simpa only [φ, ContinuousMap.coe_mk, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using abs_dist_sub_le w₁ w₂ y
  obtain ⟨g, ⟨K, hK⟩, hfg⟩ := exists_uniform_approx_of_separatesPoints A hsep f hε
  exact ⟨K, g, hK, hfg⟩

end Metric

namespace QuotientGroup

section CosetPseudoMetric
variable {G : Type*} [Group G] [PseudoMetricSpace G]

/-- Strict inequality characterization of `QuotientGroup.cosetDist` under a right-invariant
pseudometric: $d_{G/\Gamma}(a\Gamma, b\Gamma) < r$ iff $\exists \gamma \in \Gamma$ with
$d(a\gamma, b) < r$. -/
theorem cosetDist_lt_iff (Γ : Subgroup G) (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y)
    (a b : G) (r : ℝ) :
    cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk b) < r ↔
      ∃ γ ∈ Γ, dist (a * γ) b < r := by
  rw [cosetDist_mk_of_rightInv hinv Γ a b]
  have hbdd : BddBelow {t : ℝ | ∃ γ ∈ Γ, t = dist (a * γ) b} :=
    ⟨0, fun _ ⟨_, _, ht⟩ ↦ ht ▸ dist_nonneg⟩
  rw [csInf_lt_iff hbdd ⟨dist (a * 1) b, 1, Γ.one_mem, rfl⟩]
  exact ⟨fun ⟨_, ⟨γ, hγ, rfl⟩, ht⟩ ↦ ⟨γ, hγ, ht⟩, fun ⟨γ, hγ, ht⟩ ↦ ⟨_, ⟨γ, hγ, rfl⟩, ht⟩⟩

/-- Open balls for `QuotientGroup.cosetDist` coincide with quotient images of open balls in $G$
whenever the metric on $G$ is right-invariant. -/
theorem image_ball_eq_cosetDist_lt (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (a : G) (r : ℝ) :
    (QuotientGroup.mk (s := Γ)) '' Metric.ball a r =
      {q : G ⧸ Γ | cosetDist Γ q (QuotientGroup.mk a) < r} := by
  ext q; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [Set.mem_image, Metric.mem_ball, Set.mem_ofPred_eq, cosetDist_lt_iff Γ hinv]
  refine ⟨fun ⟨x, hxa, hxb⟩ ↦
      ⟨b⁻¹ * x, QuotientGroup.eq.mp hxb.symm, by simpa [mul_inv_cancel_left] using hxa⟩,
    fun ⟨γ, hγ, hlt⟩ ↦ ⟨b * γ, hlt, QuotientGroup.eq.mpr (by simpa [mul_assoc] using Γ.inv_mem hγ)⟩⟩

/-- Homogeneous quotient `PseudoMetricSpace` on $G / \Gamma$ for a right-invariant pseudometric on
$G$, whose induced topology agrees definitionally (`rfl`) with the canonical quotient topology. -/
@[instance_reducible]
noncomputable def cosetPseudoMetricSpace (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) : PseudoMetricSpace (G ⧸ Γ) :=
  PseudoMetricSpace.replaceTopology
    { dist := cosetDist Γ, dist_self := cosetDist_self Γ,
      dist_comm := cosetDist_comm Γ, dist_triangle := cosetDist_triangle hinv Γ }
    (by
      let m : PseudoMetricSpace (G ⧸ Γ) :=
        { dist := cosetDist Γ, dist_self := cosetDist_self Γ,
          dist_comm := cosetDist_comm Γ, dist_triangle := cosetDist_triangle hinv Γ }
      ext U
      rw [@Metric.isOpen_iff (G ⧸ Γ) m U, isOpen_coinduced, Metric.isOpen_iff]
      refine ⟨fun hU q hq ↦ ?_, fun hU a ha ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨r, hr, hball⟩ := hU a hq
        refine ⟨r, hr, fun q' hq' ↦ ?_⟩
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q'
        obtain ⟨γ, hγ, hlt⟩ := (cosetDist_lt_iff Γ hinv b a r).mp hq'
        have hmk : QuotientGroup.mk (s := Γ) (b * γ) = QuotientGroup.mk b :=
          QuotientGroup.eq.mpr (by simpa [mul_assoc] using Γ.inv_mem hγ)
        exact hmk ▸ hball (Metric.mem_ball.mpr hlt)
      · obtain ⟨r, hr, hball⟩ := hU (QuotientGroup.mk a) ha
        exact ⟨r, hr, fun b hb ↦
          hball (Metric.mem_ball.mpr ((cosetDist_le_dist Γ b a).trans_lt hb))⟩)

@[simp] theorem cosetPseudoMetricSpace_dist (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (u v : G ⧸ Γ) :
    @dist _ (cosetPseudoMetricSpace Γ hinv).toDist u v = cosetDist Γ u v := rfl

/-- The topology of `QuotientGroup.cosetPseudoMetricSpace` agrees definitionally with the canonical
quotient topology on $G / \Gamma$. -/
theorem cosetPseudoMetricSpace_toTopologicalSpace (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) :
    (cosetPseudoMetricSpace Γ hinv).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (G ⧸ Γ)) := rfl

/-- Left-continuity of $u \mapsto d_{G/\Gamma}(u, v_0)$ in the quotient topology under a
right-invariant pseudometric on $G$. -/
theorem continuous_cosetDist_left (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (v₀ : G ⧸ Γ) :
    Continuous (fun u : G ⧸ Γ ↦ cosetDist Γ u v₀) := by
  let _ : PseudoMetricSpace (G ⧸ Γ) := cosetPseudoMetricSpace Γ hinv
  exact continuous_id.dist continuous_const

/-- Bounded Lipschitz regularity of a complex observable $F : G / \Gamma \to \mathbb{C}$ with
respect to the homogeneous coset distance `QuotientGroup.cosetDist`. -/
def IsCosetLipschitz (Γ : Subgroup G) (F : G ⧸ Γ → ℂ) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖F u‖ ≤ B) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ u v, dist (F u) (F v) ≤ L * cosetDist Γ u v)

lemma isCosetLipschitz_def (Γ : Subgroup G) (F : G ⧸ Γ → ℂ) :
    IsCosetLipschitz Γ F = ((∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖F u‖ ≤ B) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ u v, dist (F u) (F v) ≤ L * cosetDist Γ u v)) := rfl

@[simp, grind =] theorem isCosetLipschitz_iff (Γ : Subgroup G) (F : G ⧸ Γ → ℂ) :
    IsCosetLipschitz Γ F ↔ (∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖F u‖ ≤ B) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ u v, dist (F u) (F v) ≤ L * cosetDist Γ u v) := Iff.rfl

/-- Every coset-Lipschitz observable is continuous in the canonical quotient topology when the
ambient pseudometric on $G$ is right-invariant. -/
theorem IsCosetLipschitz.continuous {Γ : Subgroup G}
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) {F : G ⧸ Γ → ℂ}
    (hF : IsCosetLipschitz Γ F) : Continuous F := by
  let _ : PseudoMetricSpace (G ⧸ Γ) := cosetPseudoMetricSpace Γ hinv
  obtain ⟨_, L, hL0, hL⟩ := hF
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) hL).continuous

/-- Post-composing a coset-Lipschitz observable with `Complex.radialClamp M` ($M \ge 0$) preserves
`QuotientGroup.IsCosetLipschitz`. -/
theorem IsCosetLipschitz.radialClamp_comp {Γ : Subgroup G} {F : G ⧸ Γ → ℂ}
    (hF : IsCosetLipschitz Γ F) {M : ℝ} (hM : 0 ≤ M) :
    IsCosetLipschitz Γ (fun u ↦ Complex.radialClamp M (F u)) := by
  obtain ⟨_, L, hL0, hL⟩ := hF
  refine ⟨⟨M, hM, fun u ↦ Complex.norm_radialClamp_le hM (F u)⟩, ⟨L, hL0, fun u v ↦ ?_⟩⟩
  exact ((Complex.lipschitzWith_one_radialClamp hM).dist_le_mul (F u) (F v)).trans
    (by simpa using hL u v)

/-- Coset Lipschitz norm $\|F\|_{\mathrm{Lip}(G/\Gamma)} = \sup_{u} \|F(u)\| +
\sup_{u \ne v} d(F(u), F(v)) / d_{G/\Gamma}(u, v)$ on $G / \Gamma$. -/
noncomputable def cosetLipNorm (Γ : Subgroup G) (F : G ⧸ Γ → ℂ) : ℝ :=
  sSup (Set.range (fun u ↦ ‖F u‖)) +
    sSup (insert 0 {r : ℝ | ∃ u v, u ≠ v ∧ r = dist (F u) (F v) / cosetDist Γ u v})

lemma cosetLipNorm_def (Γ : Subgroup G) (F : G ⧸ Γ → ℂ) :
    cosetLipNorm Γ F = sSup (Set.range (fun u ↦ ‖F u‖)) +
      sSup (insert 0 {r : ℝ | ∃ u v, u ≠ v ∧ r = dist (F u) (F v) / cosetDist Γ u v}) := rfl

@[simp] theorem cosetLipNorm_zero (Γ : Subgroup G) : cosetLipNorm Γ 0 = 0 := by
  have h1 : Set.range (fun u : G ⧸ Γ ↦ ‖(0 : G ⧸ Γ → ℂ) u‖) = {0} := by ext x; simp
  have h2 : insert (0 : ℝ) {r : ℝ | ∃ u v : G ⧸ Γ, u ≠ v ∧
      r = dist ((0 : G ⧸ Γ → ℂ) u) ((0 : G ⧸ Γ → ℂ) v) / cosetDist Γ u v} = {0} :=
    Set.Subset.antisymm (by rintro r (rfl | ⟨_, _, -, hr⟩) <;> simp_all) (by simp)
  rw [cosetLipNorm_def, h1, h2]; simp

/-- Unconditional nonnegativity $0 \le \|F\|_{\mathrm{Lip}(G/\Gamma)}$. -/
theorem cosetLipNorm_nonneg (Γ : Subgroup G) (F : G ⧸ Γ → ℂ) : 0 ≤ cosetLipNorm Γ F :=
  add_nonneg (Real.sSup_nonneg <| by rintro _ ⟨u, rfl⟩; exact norm_nonneg _)
    (Real.sSup_nonneg <| by
      rintro r (rfl | ⟨u, v, -, rfl⟩); · exact le_rfl
      · exact div_nonneg dist_nonneg (cosetDist_nonneg Γ u v))

private lemma bddAbove_cosetLipQuotientSet (Γ : Subgroup G) {F : G ⧸ Γ → ℂ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ u v : G ⧸ Γ, dist (F u) (F v) ≤ L * cosetDist Γ u v) :
    BddAbove (insert (0 : ℝ)
      {r : ℝ | ∃ u v : G ⧸ Γ, u ≠ v ∧ r = dist (F u) (F v) / cosetDist Γ u v}) :=
  ⟨L, by
    rintro r (rfl | ⟨u, v, -, rfl⟩); · exact hL0
    · by_cases hd : cosetDist Γ u v = 0; · simp [hd, hL0]
      · exact (div_le_iff₀ ((cosetDist_nonneg Γ u v).lt_of_ne' hd)).mpr (hL u v)⟩

/-- Pointwise supremum bound $\|F(u)\| \le \|F\|_{\mathrm{Lip}(G/\Gamma)}$ for bounded
coset-Lipschitz observables. -/
theorem norm_apply_le_cosetLipNorm (Γ : Subgroup G) {F : G ⧸ Γ → ℂ} (hF : IsCosetLipschitz Γ F)
    (u : G ⧸ Γ) : ‖F u‖ ≤ cosetLipNorm Γ F := by
  obtain ⟨⟨B, _, hB⟩, ⟨L, hL0, hL⟩⟩ := hF
  have hsup : ‖F u‖ ≤ sSup (Set.range fun w : G ⧸ Γ ↦ ‖F w‖) :=
    le_csSup ⟨B, by rintro _ ⟨w, rfl⟩; exact hB w⟩ ⟨u, rfl⟩
  have hlip_nn : 0 ≤ sSup (insert (0 : ℝ)
      {r : ℝ | ∃ p q : G ⧸ Γ, p ≠ q ∧ r = dist (F p) (F q) / cosetDist Γ p q}) :=
    le_csSup (bddAbove_cosetLipQuotientSet Γ hL0 hL) (Set.mem_insert 0 _)
  rw [cosetLipNorm_def]; linarith

end CosetPseudoMetric

section CosetMetric
variable {G : Type*} [Group G] [MetricSpace G] [SeparatelyContinuousMul G]

/-- Homogeneous quotient `MetricSpace` on $G / \Gamma$ for a right-invariant metric on $G$ and a
closed subgroup $\Gamma \le G$, whose induced topology agrees definitionally (`rfl`) with the
canonical quotient topology. -/
@[instance_reducible]
noncomputable def cosetMetricSpace (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (hΓ : IsClosed (Γ : Set G)) :
    MetricSpace (G ⧸ Γ) :=
  MetricSpace.replaceTopology
    { toPseudoMetricSpace := cosetPseudoMetricSpace Γ hinv
      eq_of_dist_eq_zero := fun h ↦ (cosetDist_eq_zero_iff hinv hΓ _ _).mp h }
    rfl

@[simp] theorem cosetMetricSpace_dist (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (hΓ : IsClosed (Γ : Set G))
    (u v : G ⧸ Γ) : @dist _ (cosetMetricSpace Γ hinv hΓ).toDist u v = cosetDist Γ u v := rfl

/-- The topology of `QuotientGroup.cosetMetricSpace` agrees definitionally with the canonical
quotient topology on $G / \Gamma$. -/
theorem cosetMetricSpace_toTopologicalSpace (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (hΓ : IsClosed (Γ : Set G)) :
    (cosetMetricSpace Γ hinv hΓ).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (G ⧸ Γ)) := rfl

/-- Metrizability of the quotient $G / \Gamma$ for a closed subgroup $\Gamma$ of a metric group
with separately continuous multiplication and right-invariant metric. -/
theorem metrizableSpace_quotient_of_isClosed (Γ : Subgroup G)
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (hΓ : IsClosed (Γ : Set G)) :
    TopologicalSpace.MetrizableSpace (G ⧸ Γ) := by
  let _ : MetricSpace (G ⧸ Γ) := cosetMetricSpace Γ hinv hΓ; exact inferInstance

/-- Lipschitz bound $d(F(u), F(v)) \le \|F\|_{\mathrm{Lip}(G/\Gamma)} \, d_{G/\Gamma}(u, v)$ for
bounded coset-Lipschitz observables on a quotient by a closed subgroup $\Gamma \le G$. -/
theorem dist_le_cosetLipNorm_mul_cosetDist (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y)
    {Γ : Subgroup G} (hΓ : IsClosed (Γ : Set G)) {F : G ⧸ Γ → ℂ} (hF : IsCosetLipschitz Γ F)
    (u v : G ⧸ Γ) : dist (F u) (F v) ≤ cosetLipNorm Γ F * cosetDist Γ u v := by
  by_cases huv : u = v
  · simp [huv]
  · obtain ⟨⟨B, _, hB⟩, ⟨L, hL0, hL⟩⟩ := hF
    have hd_pos : 0 < cosetDist Γ u v :=
      (cosetDist_nonneg Γ u v).lt_of_ne' ((cosetDist_eq_zero_iff hinv hΓ u v).not.mpr huv)
    have hquot_le := le_csSup (bddAbove_cosetLipQuotientSet Γ hL0 hL)
      (Set.mem_insert_of_mem _ ⟨u, v, huv, rfl⟩)
    have hsup_nn : 0 ≤ sSup (Set.range fun w : G ⧸ Γ ↦ ‖F w‖) :=
      (norm_nonneg (F u)).trans (le_csSup ⟨B, by rintro _ ⟨w, rfl⟩; exact hB w⟩ ⟨u, rfl⟩)
    refine (div_le_iff₀ hd_pos).mp ?_; rw [cosetLipNorm_def]; linarith

/-- **Compact Nilmanifold Lipschitz Stone–Weierstrass Density**: every continuous observable on a
compact quotient $G / \Gamma$ (for a right-invariant metric and closed subgroup $\Gamma$) can be
uniformly approximated within any $\varepsilon > 0$ by a continuous coset-Lipschitz observable. -/
theorem exists_isCosetLipschitz_uniform_approx (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y)
    {Γ : Subgroup G} (hΓ : IsClosed (Γ : Set G)) [CompactSpace (G ⧸ Γ)]
    (f : C(G ⧸ Γ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : G ⧸ Γ → ℂ, Continuous g ∧ IsCosetLipschitz Γ g ∧ ∀ u, ‖f u - g u‖ ≤ ε := by
  let _ : MetricSpace (G ⧸ Γ) := cosetMetricSpace Γ hinv hΓ
  obtain ⟨K, g, hK, hfg⟩ := Metric.exists_lipschitzWith_uniform_approx f hε
  refine ⟨g, g.continuous, ⟨⟨‖g‖, norm_nonneg _, fun u ↦ ContinuousMap.norm_coe_le_norm g u⟩,
    ⟨K, K.coe_nonneg, fun u v ↦ hK.dist_le_mul u v⟩⟩, hfg⟩

end CosetMetric

/-- **Local isometry of discrete homogeneous quotients**: if $\Gamma \le G$ is discrete in a
metric topological group $G$ with right-invariant metric, then every point $p \in G / \Gamma$
admits a radius $\eta > 0$ such that $g \mapsto g \cdot p$ is an isometry on $B(1_G, \eta)$ with
respect to `QuotientGroup.cosetDist`. -/
theorem exists_isometryOn_coset_ball_of_discrete {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) [DiscreteTopology Γ]
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (p : G ⧸ Γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ g₁ ∈ Metric.ball (1 : G) η, ∀ g₂ ∈ Metric.ball (1 : G) η,
      cosetDist Γ (g₁ • p) (g₂ • p) = dist g₁ g₂ := by
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective p
  have hopen : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hUopen, hUeq⟩ := hopen
  have h1U : (1 : G) ∈ U := by
    have : (1 : Γ) ∈ (Subtype.val ⁻¹' U : Set Γ) := by rw [hUeq]; exact Set.mem_singleton _
    exact this
  have hconj : Continuous (fun x : G ↦ g₀⁻¹ * x * g₀) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hVopen : IsOpen ((fun x : G ↦ g₀⁻¹ * x * g₀) ⁻¹' U) := hUopen.preimage hconj
  have h1V : (1 : G) ∈ (fun x : G ↦ g₀⁻¹ * x * g₀) ⁻¹' U := by
    change g₀⁻¹ * 1 * g₀ ∈ U; simpa using h1U
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVopen 1 h1V
  refine ⟨r / 4, by positivity, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  rw [Metric.mem_ball] at hg₁ hg₂
  have hle : cosetDist Γ (g₁ • QuotientGroup.mk g₀) (g₂ • QuotientGroup.mk g₀) ≤ dist g₁ g₂ := by
    change cosetDist Γ (QuotientGroup.mk (g₁ * g₀)) (QuotientGroup.mk (g₂ * g₀)) ≤ dist g₁ g₂
    exact (cosetDist_le_dist Γ (g₁ * g₀) (g₂ * g₀)).trans_eq (hinv g₁ g₂ g₀)
  refine le_antisymm hle ?_
  change dist g₁ g₂ ≤ cosetDist Γ (QuotientGroup.mk (g₁ * g₀)) (QuotientGroup.mk (g₂ * g₀))
  rw [cosetDist_mk_of_rightInv hinv Γ]
  refine le_csInf ⟨dist (g₁ * g₀ * 1) (g₂ * g₀), 1, Γ.one_mem, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  by_cases hγ1 : γ = 1
  · subst hγ1; simp [hinv]
  · have hge : r ≤ dist (g₀ * γ * g₀⁻¹) 1 := by
      by_contra hlt; push Not at hlt
      have hmem : g₀⁻¹ * (g₀ * γ * g₀⁻¹) * g₀ ∈ U := hball (Metric.mem_ball.mpr hlt)
      have hγU : γ ∈ U := by simpa [mul_assoc] using hmem
      have : (⟨γ, hγ⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) := by rw [← hUeq]; exact hγU
      exact hγ1 (congrArg Subtype.val (Set.mem_singleton_iff.mp this))
    have hdist_eq : dist (g₁ * g₀ * γ) (g₂ * g₀) = dist (g₁ * (g₀ * γ * g₀⁻¹)) g₂ := by
      rw [← hinv (g₁ * (g₀ * γ * g₀⁻¹)) g₂ g₀]; simp [mul_assoc]
    have hdist_c : dist (g₁ * (g₀ * γ * g₀⁻¹)) (g₀ * γ * g₀⁻¹) = dist g₁ 1 := by
      simpa using hinv g₁ 1 (g₀ * γ * g₀⁻¹)
    have htri : dist (g₀ * γ * g₀⁻¹) 1 ≤
        dist (g₀ * γ * g₀⁻¹) (g₁ * (g₀ * γ * g₀⁻¹)) +
          dist (g₁ * (g₀ * γ * g₀⁻¹)) g₂ + dist g₂ 1 := by
      linarith [dist_triangle (g₀ * γ * g₀⁻¹) (g₁ * (g₀ * γ * g₀⁻¹)) g₂,
        dist_triangle (g₀ * γ * g₀⁻¹) g₂ 1]
    rw [dist_comm (g₀ * γ * g₀⁻¹) (g₁ * (g₀ * γ * g₀⁻¹)), hdist_c, ← hdist_eq] at htri
    have hg12 : dist g₁ g₂ < r / 2 :=
      (dist_triangle_right g₁ g₂ 1).trans_lt (by linarith)
    linarith

/-- Positive and negative `[Nontrivial]` witnesses for `QuotientGroup.IsCosetLipschitz` on the
$1$-step circle nilmanifold $\mathrm{Multiplicative}\,\mathbb{R} / \mathbb{Z}$. -/
theorem exists_nontrivial_isCosetLipschitz_witnesses :
    Nontrivial (Multiplicative ℝ ⧸ circleIntSubgroup) ∧
      @IsCosetLipschitz _ _ realMulMetricSpace.toPseudoMetricSpace
        circleIntSubgroup circleExpObs ∧
      ∃ F : Multiplicative ℝ ⧸ circleIntSubgroup → ℂ,
        ¬ @IsCosetLipschitz _ _ realMulMetricSpace.toPseudoMetricSpace circleIntSubgroup F := by
  let _ : MetricSpace (Multiplicative ℝ) := realMulMetricSpace
  have hne_of_lt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
      QuotientGroup.mk (s := circleIntSubgroup) (Multiplicative.ofAdd δ) ≠
        QuotientGroup.mk (s := circleIntSubgroup) (1 : Multiplicative ℝ) := fun h ↦ by
    obtain ⟨n, hn⟩ := mem_circleIntSubgroup_iff.mp (QuotientGroup.eq.mp h)
    have hδn : (-δ : ℝ) = (n : ℝ) := by simpa using hn
    have hlt : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
    have hgt : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
    omega
  refine ⟨⟨_, _, hne_of_lt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)⟩,
    ⟨⟨1, zero_le_one, norm_circleExpObs_le_one⟩,
      ⟨1, zero_le_one, fun u v ↦ by simpa using dist_circleExpObs_le_cosetDist u v⟩⟩, ?_⟩
  classical
  refine ⟨fun u ↦ if u = QuotientGroup.mk (1 : Multiplicative ℝ) then 1 else 0, fun hlip ↦ ?_⟩
  obtain ⟨_, L, hL0, hL⟩ := hlip
  let δ : ℝ := 1 / (2 * (L + 1))
  have hδ_pos : 0 < δ := by positivity
  have hne_δ := hne_of_lt hδ_pos (by rw [div_lt_one (by positivity)]; linarith)
  have hbound := hL (QuotientGroup.mk (Multiplicative.ofAdd δ)) (QuotientGroup.mk 1)
  simp only [hne_δ, ↓reduceIte, dist_zero_left, norm_one] at hbound
  have hcoset : cosetDist circleIntSubgroup
      (QuotientGroup.mk (Multiplicative.ofAdd δ)) (QuotientGroup.mk 1) ≤ δ :=
    (cosetDist_le_dist circleIntSubgroup (Multiplicative.ofAdd δ) 1).trans_eq
      (by change |δ - 0| = δ; rw [sub_zero, abs_of_pos hδ_pos])
  have hprod : L * δ < 1 := by
    have : L * δ ≤ (L + 1) * (1 / (2 * (L + 1))) := by nlinarith
    have : (L + 1) * (1 / (2 * (L + 1))) = 1 / 2 := by field_simp
    linarith
  nlinarith

section MapOfLe
variable {G H : Type*} [Group G] [Group H] {Γ : Subgroup G} {Δ : Subgroup H}

/-- Canonical quotient map $G / \Gamma \to H / \Delta$ induced by a group homomorphism
$\varphi : G \to H$ satisfying $\varphi(\Gamma) \le \Delta$. -/
def mapOfLe (φ : G →* H) (h : Γ.map φ ≤ Δ) : G ⧸ Γ → H ⧸ Δ :=
  Quotient.map' φ fun _ _ hxy ↦ by
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact h (by simpa [map_mul, map_inv] using Subgroup.mem_map_of_mem φ hxy)

@[simp, grind =] theorem mapOfLe_mk (φ : G →* H) (h : Γ.map φ ≤ Δ) (x : G) :
    mapOfLe φ h (QuotientGroup.mk x) = QuotientGroup.mk (φ x) := rfl

@[simp, grind =] theorem mapOfLe_smul (φ : G →* H) (h : Γ.map φ ≤ Δ) (g : G) (q : G ⧸ Γ) :
    mapOfLe φ h (g • q) = φ g • mapOfLe φ h q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change QuotientGroup.mk (φ (g * x)) = QuotientGroup.mk (φ g * φ x); rw [map_mul]

/-- Continuity of `QuotientGroup.mapOfLe` when $\varphi$ is continuous. -/
theorem continuous_mapOfLe [TopologicalSpace G] [TopologicalSpace H] {φ : G →* H}
    (h : Γ.map φ ≤ Δ) (hφ : Continuous φ) : Continuous (mapOfLe φ h) := by
  let _ : Setoid G := QuotientGroup.leftRel Γ
  exact continuous_coinduced_dom.mpr <| by
    rw [show mapOfLe φ h ∘ Quotient.mk' = QuotientGroup.mk ∘ φ from funext (mapOfLe_mk φ h)]
    exact continuous_quot_mk.comp hφ

end MapOfLe

end QuotientGroup

/-! ### Section 3: General $\mathbb{N}$-Indexed Compact Projective Limits -/

namespace MeasureTheory

section ProjectiveLimits
universe u
variable {X : ℕ → Type u}

/-- Topological inverse limit $\varprojlim_{m \in \mathbb{N}} X_m$ of a sequential projective
system $p_m : X_{m + 1} \to X_m$. -/
abbrev ProjectiveLimit (p : ∀ m, X (m + 1) → X m) : Type u :=
  {x : ∀ m, X m // ∀ m, p m (x (m + 1)) = x m}

/-- Composite transition map $X_{m'} \to X_m$ ($m \le m'$) obtained by iterating the bonding maps
$p_k : X_{k + 1} \to X_k$. -/
def projectiveLimitStep (p : ∀ m, X (m + 1) → X m) : ∀ (m' m : ℕ), m ≤ m' → X m' → X m
  | 0, _, h, x => (Nat.eq_zero_of_le_zero h).symm ▸ x
  | m' + 1, m, h, x =>
    if hm : m = m' + 1 then hm.symm ▸ x
    else projectiveLimitStep p m' m (Nat.le_of_lt_succ (lt_of_le_of_ne h hm)) (p m' x)

@[simp, grind =] theorem projectiveLimitStep_self (p : ∀ m, X (m + 1) → X m) (m : ℕ) (x : X m) :
    projectiveLimitStep p m m le_rfl x = x := by
  cases m with | zero => rfl | succ _ => simp [projectiveLimitStep]

/-- One-step unfolding of `projectiveLimitStep` along $m \le m' < m' + 1$. -/
theorem projectiveLimitStep_succ_left (p : ∀ m, X (m + 1) → X m) {m' m : ℕ} (h : m ≤ m')
    (x : X (m' + 1)) :
    projectiveLimitStep p (m' + 1) m (Nat.le_succ_of_le h) x =
      projectiveLimitStep p m' m h (p m' x) := by
  have hne : m ≠ m' + 1 := by omega
  simp [projectiveLimitStep, hne]

/-- Functoriality of `MeasureTheory.projectiveLimitStep` under composition. -/
theorem projectiveLimitStep_comp (p : ∀ m, X (m + 1) → X m) {m'' m' m : ℕ} (h₁ : m ≤ m')
    (h₂ : m' ≤ m'') (x : X m'') :
    projectiveLimitStep p m' m h₁ (projectiveLimitStep p m'' m' h₂ x) =
      projectiveLimitStep p m'' m (h₁.trans h₂) x := by
  induction m'' with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h₂; obtain rfl := Nat.eq_zero_of_le_zero h₁; rfl
  | succ m'' ih =>
    by_cases hm' : m' = m'' + 1
    · subst hm'; rw [projectiveLimitStep_self]
    · have h₂' : m' ≤ m'' := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hm')
      rw [projectiveLimitStep_succ_left p h₂' x, projectiveLimitStep_succ_left p (h₁.trans h₂') x]
      exact ih h₂' (p m'' x)

@[simp, grind =] theorem projectiveLimitStep_val_eq {p : ∀ m, X (m + 1) → X m}
    (x : ProjectiveLimit p) {m' m : ℕ} (h : m ≤ m') :
    projectiveLimitStep p m' m h (x.val m') = x.val m := by
  induction m' with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ m' ih =>
    by_cases hm : m = m' + 1
    · subst hm; exact projectiveLimitStep_self p _ _
    · have h' : m ≤ m' := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
      rw [projectiveLimitStep_succ_left p h', x.property m']; exact ih h'

/-- Continuity of `MeasureTheory.projectiveLimitStep` when every bonding map $p_k$ is continuous. -/
theorem continuous_projectiveLimitStep [∀ m, TopologicalSpace (X m)] {p : ∀ m, X (m + 1) → X m}
    (hp : ∀ m, Continuous (p m)) {m' m : ℕ} (h : m ≤ m') :
    Continuous (projectiveLimitStep p m' m h) := by
  induction m' with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact continuous_id
  | succ m' ih =>
    by_cases hm : m = m' + 1
    · subst hm
      exact (show projectiveLimitStep p (m' + 1) (m' + 1) h = id from
        funext (projectiveLimitStep_self p (m' + 1))) ▸ continuous_id
    · have h' : m ≤ m' := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
      exact (show projectiveLimitStep p (m' + 1) m h = projectiveLimitStep p m' m h' ∘ p m' from
        funext (projectiveLimitStep_succ_left p h')) ▸ (ih h').comp (hp m')

/-- Compactness of `MeasureTheory.ProjectiveLimit p` for compact Hausdorff spaces along continuous
bonding maps. -/
theorem compactSpace_projectiveLimit [∀ m, TopologicalSpace (X m)] [∀ m, CompactSpace (X m)]
    [∀ m, T2Space (X m)] {p : ∀ m, X (m + 1) → X m} (hp : ∀ m, Continuous (p m)) :
    CompactSpace (ProjectiveLimit p) :=
  isCompact_iff_compactSpace.mp
    (IsClosed.isCompact (s := {x : ∀ m, X m | ∀ m, p m (x (m + 1)) = x m}) <| by
      rw [Set.ofPred_forall]; exact isClosed_iInter fun m ↦
        isClosed_eq ((hp m).comp (continuous_apply (m + 1))) (continuous_apply m))

/-- Metrizability of `MeasureTheory.ProjectiveLimit p` for compact metrizable spaces. -/
theorem metrizableSpace_projectiveLimit [∀ m, TopologicalSpace (X m)] [∀ m, CompactSpace (X m)]
    [∀ m, TopologicalSpace.MetrizableSpace (X m)] (p : ∀ m, X (m + 1) → X m) :
    TopologicalSpace.MetrizableSpace (ProjectiveLimit p) := by
  have _ := TopologicalSpace.metrizableSpace_of_t3_secondCountable (∀ m, X m)
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- **Projective-Limit Stone–Weierstrass Pullback Density**: every continuous complex-valued
function on a space $Z$ homeomorphic to $\varprojlim_m X_m$ (of compact Hausdorff spaces along
continuous bonding maps) can be uniformly approximated within any $\varepsilon > 0$ by the pullback
of a continuous function from some finite level $m$. -/
theorem exists_projectiveLimit_pullback_uniform_approx {Z : Type*} [TopologicalSpace Z]
    [∀ m, TopologicalSpace (X m)] [∀ m, CompactSpace (X m)] [∀ m, T2Space (X m)]
    {p : ∀ m, X (m + 1) → X m} (hp : ∀ m, Continuous (p m)) (e : Z ≃ₜ ProjectiveLimit p)
    (f : C(Z, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (F : C(X m, ℂ)), ∀ z : Z, ‖f z - F ((e z).val m)‖ ≤ ε := by
  have _ : CompactSpace (ProjectiveLimit p) := compactSpace_projectiveLimit hp
  have _ : CompactSpace Z := e.symm.compactSpace
  let lift {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (F : C(X m₁, ℂ)) : C(X m₂, ℂ) :=
    F.comp ⟨projectiveLimitStep p m₂ m₁ h, continuous_projectiveLimitStep hp h⟩
  let A : StarSubalgebra ℂ C(Z, ℂ) :=
    { carrier := {g | ∃ (m : ℕ) (F : C(X m, ℂ)), ∀ z, g z = F ((e z).val m)}
      mul_mem' := fun {g₁ g₂} ⟨m₁, F₁, hg₁⟩ ⟨m₂, F₂, hg₂⟩ ↦
        ⟨max m₁ m₂, lift (le_max_left m₁ m₂) F₁ * lift (le_max_right m₁ m₂) F₂, fun z ↦ by
          simp only [lift, mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
            projectiveLimitStep_val_eq, ← hg₁ z, ← hg₂ z]⟩
      one_mem' := ⟨0, 1, fun _ ↦ rfl⟩
      add_mem' := fun {g₁ g₂} ⟨m₁, F₁, hg₁⟩ ⟨m₂, F₂, hg₂⟩ ↦
        ⟨max m₁ m₂, lift (le_max_left m₁ m₂) F₁ + lift (le_max_right m₁ m₂) F₂, fun z ↦ by
          simp only [lift, add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
            projectiveLimitStep_val_eq, ← hg₁ z, ← hg₂ z]⟩
      zero_mem' := ⟨0, 0, fun _ ↦ rfl⟩
      algebraMap_mem' := fun c ↦ ⟨0, ContinuousMap.const _ c, fun _ ↦ rfl⟩
      star_mem' := fun {g} ⟨m, F, hg⟩ ↦ ⟨m, star F, fun z ↦ by simp [hg z]⟩ }
  have hsep : A.SeparatesPoints := fun z₁ z₂ hz ↦ by
    obtain ⟨m, hm⟩ := Function.ne_iff.mp fun h ↦ hz (e.injective (Subtype.ext h))
    obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hm)
    let F : C(X m, ℂ) := ⟨fun w ↦ (φ w : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    let coord : C(Z, X m) := ⟨fun z ↦ (e z).val m,
      ((continuous_apply m).comp continuous_subtypeVal).comp e.continuous⟩
    refine ⟨F.comp coord, ⟨_, ⟨m, F, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    simp [F, coord, hφ0 (Set.mem_singleton _), hφ1 (Set.mem_singleton _)]
  obtain ⟨g, ⟨m, F, hg⟩, hfg⟩ := exists_uniform_approx_of_separatesPoints A hsep f hε
  exact ⟨m, F, fun z ↦ by simpa only [hg z] using hfg z⟩

end ProjectiveLimits

/-! ### Section 4: Canonical `IsPronilsystem` Predicate and Factor Pullback Engine -/

section Pronilsystem
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

/-- An **$s$-step pronilsystem** $(Z, \mathcal{B}(Z), \nu, S)$ ($s \ge 1$) is a Borel
probability-preserving system topologically and measure-theoretically isomorphic to a countable
projective limit $\varprojlim_{m \in \mathbb{N}} (G_m / \Gamma_m, \mu_m, T_{\tau_m})$ of compact
$s$-step nilmanifolds over second-countable finite-dimensional real Lie groups equipped with
right-invariant metrics. -/
def IsPronilsystem (s : ℕ) (ν : Measure Z) (S : Z → Z) : Prop :=
  1 ≤ s ∧ BorelSpace Z ∧ IsProbabilityMeasure ν ∧ MeasurePreserving S ν ν ∧
    ∃ (G : ℕ → Type) (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
      (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, SecondCountableTopology (G m))
      (Γ : ∀ m, Subgroup (G m)) (_ : ∀ m, (Γ m).IsNilmanifoldLattice s)
      (μ : ∀ m, @Measure (G m ⧸ Γ m) (borel _)) (τ : ∀ m, G m)
      (φ : ∀ m, G (m + 1) →* G m) (hlat : ∀ m, (Γ (m + 1)).map (φ m) ≤ Γ m)
      (e : Z ≃ₜ ProjectiveLimit (fun m ↦ QuotientGroup.mapOfLe (φ m) (hlat m))),
      (∀ m, TopologicalGroup.IsFiniteDimRealLieGroup (G m)) ∧
      (∀ m (x y z : G m), dist (x * z) (y * z) = dist x y) ∧
      (∀ m, @IsProbabilityMeasure _ (borel _) (μ m)) ∧
      (∀ m, @SMulInvariantMeasure (G m) (G m ⧸ Γ m) _ (borel _) (μ m)) ∧
      (∀ m, Continuous (φ m)) ∧ (∀ m, φ m (τ (m + 1)) = τ m) ∧
      (∀ m, Function.Surjective (QuotientGroup.mapOfLe (φ m) (hlat m))) ∧
      (∀ m, @Measure.map _ _ (borel _) (borel _)
        (QuotientGroup.mapOfLe (φ m) (hlat m)) (μ (m + 1)) = μ m) ∧
      (∀ z m, (e (S z)).val m = τ m • (e z).val m) ∧
      (∀ m, @Measure.map _ _ _ (borel _) (fun z ↦ (e z).val m) ν = μ m)

lemma isPronilsystem_def (s : ℕ) (ν : Measure Z) (S : Z → Z) :
    IsPronilsystem s ν S =
      (1 ≤ s ∧ BorelSpace Z ∧ IsProbabilityMeasure ν ∧ MeasurePreserving S ν ν ∧
        ∃ (G : ℕ → Type) (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
          (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, SecondCountableTopology (G m))
          (Γ : ∀ m, Subgroup (G m)) (_ : ∀ m, (Γ m).IsNilmanifoldLattice s)
          (μ : ∀ m, @Measure (G m ⧸ Γ m) (borel _)) (τ : ∀ m, G m)
          (φ : ∀ m, G (m + 1) →* G m) (hlat : ∀ m, (Γ (m + 1)).map (φ m) ≤ Γ m)
          (e : Z ≃ₜ ProjectiveLimit (fun m ↦ QuotientGroup.mapOfLe (φ m) (hlat m))),
          (∀ m, TopologicalGroup.IsFiniteDimRealLieGroup (G m)) ∧
          (∀ m (x y z : G m), dist (x * z) (y * z) = dist x y) ∧
          (∀ m, @IsProbabilityMeasure _ (borel _) (μ m)) ∧
          (∀ m, @SMulInvariantMeasure (G m) (G m ⧸ Γ m) _ (borel _) (μ m)) ∧
          (∀ m, Continuous (φ m)) ∧ (∀ m, φ m (τ (m + 1)) = τ m) ∧
          (∀ m, Function.Surjective (QuotientGroup.mapOfLe (φ m) (hlat m))) ∧
          (∀ m, @Measure.map _ _ (borel _) (borel _)
            (QuotientGroup.mapOfLe (φ m) (hlat m)) (μ (m + 1)) = μ m) ∧
          (∀ z m, (e (S z)).val m = τ m • (e z).val m) ∧
          (∀ m, @Measure.map _ _ _ (borel _) (fun z ↦ (e z).val m) ν = μ m)) := rfl

@[simp] theorem not_isPronilsystem_zero (ν : Measure Z) (S : Z → Z) : ¬ IsPronilsystem 0 ν S :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

/-- The underlying topological space of any pronilsystem is compact. -/
theorem IsPronilsystem.compactSpace {s : ℕ} {ν : Measure Z} {S : Z → Z} (h : IsPronilsystem s ν S) :
    CompactSpace Z := by
  obtain ⟨_, _, _, _, G, _, _, _, _, Γ, _, _, _, φ, hlat, e,
    _, _, _, _, hφ_cont, _, _, _, _, _⟩ := h
  let X : ℕ → Type := fun m ↦ G m ⧸ Γ m
  have
    htc
    (m :
    ℕ) :=
    Subgroup.IsUniformLattice.t2Space_and_compactSpace_quotient (Γ m)
  have _ : ∀ m, T2Space (X m) := fun m ↦ (htc m).1
  have _ : ∀ m, CompactSpace (X m) := fun m ↦ (htc m).2
  let p : ∀ m, X (m + 1) → X m := fun m ↦ QuotientGroup.mapOfLe (φ m) (hlat m)
  have _ : CompactSpace (ProjectiveLimit p) :=
    compactSpace_projectiveLimit fun m ↦ QuotientGroup.continuous_mapOfLe (hlat m) (hφ_cont m)
  exact e.symm.compactSpace

/-- The underlying topological space of any pronilsystem is metrizable. -/
theorem IsPronilsystem.metrizableSpace {s : ℕ} {ν : Measure Z} {S : Z → Z}
    (h : IsPronilsystem s ν S) : TopologicalSpace.MetrizableSpace Z := by
  obtain ⟨_, _, _, _, G, _, _, _, _, Γ, _, _, _, φ, hlat, e,
    _, hinv, _, _, _, _, _, _, _, _⟩ := h
  let X : ℕ → Type := fun m ↦ G m ⧸ Γ m
  have _ : ∀ m, CompactSpace (X m) := fun m ↦
    (Subgroup.IsUniformLattice.t2Space_and_compactSpace_quotient
      (Γ m)).2
  have _ : ∀ m, TopologicalSpace.MetrizableSpace (X m) := fun m ↦
    QuotientGroup.metrizableSpace_quotient_of_isClosed (Γ m) (hinv m)
      (Subgroup.IsUniformLattice.isClosed (Γ m))
  let p : ∀ m, X (m + 1) → X m := fun m ↦ QuotientGroup.mapOfLe (φ m) (hlat m)
  have _ : TopologicalSpace.MetrizableSpace (ProjectiveLimit p) :=
    metrizableSpace_projectiveLimit p
  exact e.isEmbedding.metrizableSpace

end Pronilsystem

section PullbackEngine

/-- **Bi-invariant full-measure extraction**: on a probability space equipped with a
measure-preserving measurable equivalence $T : X \simeq_m X$, any property holding $\mu$-a.e. holds
everywhere on a strictly $T$-bi-invariant measurable set $X_0 \subseteq X$ of full measure. -/
theorem exists_biInvariant_fullMeasure_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {P : X → Prop}
    (hP : ∀ᵐ x ∂μ, P x) :
    ∃ X₀ : Set X, MeasurableSet X₀ ∧ μ X₀ = 1 ∧ μ X₀ᶜ = 0 ∧ T ⁻¹' X₀ = X₀ ∧ ∀ x ∈ X₀, P x := by
  obtain ⟨N, hNP, hmN, hμN⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp hP)
  let A : Set X := Nᶜ; have hmA : MeasurableSet A := hmN.compl
  have hTsymm : MeasurePreserving T.symm μ μ := hT.symm T
  let X₀ : Set X := (⋂ n : ℕ, (T^[n]) ⁻¹' A) ∩ (⋂ n : ℕ, (T.symm^[n]) ⁻¹' A)
  have hmX₀ : MeasurableSet X₀ :=
    (MeasurableSet.iInter fun n ↦ (hT.iterate n).measurable hmA).inter
      (MeasurableSet.iInter fun n ↦ (hTsymm.iterate n).measurable hmA)
  have hnull : μ X₀ᶜ = 0 := by
    rw [Set.compl_inter, Set.compl_iInter, Set.compl_iInter]
    refine measure_union_null (measure_iUnion_null fun n ↦ ?_) (measure_iUnion_null fun n ↦ ?_) <;>
    · rw [← Set.preimage_compl]
      first
      | rw [(hT.iterate n).measure_preimage hmA.compl.nullMeasurableSet]
      | rw [(hTsymm.iterate n).measure_preimage hmA.compl.nullMeasurableSet]
      simpa [A] using hμN
  refine ⟨X₀, hmX₀, (prob_compl_eq_zero_iff hmX₀).mp hnull, hnull, ?_, fun x hx ↦ ?_⟩
  · ext x; simp only [X₀, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨hf, hb⟩ ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩, fun ⟨hf, hb⟩ ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
    · rcases n with _ | n; · simpa using hb 1
      · simpa [Function.iterate_succ_apply] using hf n
    · simpa [Function.iterate_succ_apply] using hb (n + 1)
    · simpa [Function.iterate_succ_apply] using hf (n + 1)
    · rcases n with _ | n; · simpa using hf 1
      · simpa [Function.iterate_succ_apply] using hb n
  · exact not_not.mp fun hnP ↦ (by simpa [X₀] using Set.mem_iInter.mp hx.1 0 : x ∈ A) (hNP hnP)

private lemma exists_factor_measurable_pullback_approx {X Z : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] [mZ : MeasurableSpace Z] (hm : m ≤ m₀) {μ : Measure X}
    [IsProbabilityMeasure μ] {ν : Measure Z} [IsProbabilityMeasure ν] {Φ : X → Z}
    (hΦ_surj : ∀ A : Set X, MeasurableSet[m] A →
      ∃ B : Set Z, MeasurableSet[mZ] B ∧ (A : Set X) =ᵐ[μ] Φ ⁻¹' B)
    {g : X → ℂ} (hg_sm : StronglyMeasurable[m] g) (hg_top : MemLp g ⊤ μ) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : Z → ℂ, MemLp ψ 2 ν ∧ eLpNorm (fun x ↦ g x - ψ (Φ x)) 2 μ ≤ ENNReal.ofReal η := by
  have hg_trim : MemLp (m0 := m) g 2 (μ.trim hm) := by
    rw [MemLp, inhmgELpNorm_trim hm hg_sm]; exact hg_top.mono_exponent le_top
  obtain ⟨s₀, hs₀_lt, _⟩ :=
    @MemLp.exists_simpleFunc_eLpNorm_sub_lt X m 2 ℂ _ g (μ.trim hm) hg_trim (by norm_num)
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη).ne'
  rw [eLpNorm_trim hm (hg_sm.sub s₀.stronglyMeasurable)] at hs₀_lt
  let R : Finset ℂ := @SimpleFunc.range X ℂ m s₀
  choose B hB_meas hB_ae using fun c : ℂ ↦
    hΦ_surj (s₀ ⁻¹' {c}) (@SimpleFunc.measurableSet_preimage X ℂ m s₀ {c})
  let ψ : Z → ℂ := fun z ↦ ∑ c ∈ R, (B c).indicator (fun _ ↦ c) z
  have hψ_lp : MemLp ψ 2 ν :=
    memLp_finsetSum R fun c _ ↦ (memLp_const c).indicator (hB_meas c).nullMeasurableSet
  have hae_eq : (fun x ↦ ψ (Φ x)) =ᵐ[μ] s₀ := by
    have hall : ∀ c ∈ R, (fun x ↦ (B c).indicator (fun _ ↦ c) (Φ x)) =ᵐ[μ]
        (s₀ ⁻¹' {c}).indicator (fun _ ↦ c) := fun c _ ↦ by
      filter_upwards [hB_ae c] with x hx
      by_cases hmem : Φ x ∈ B c
      · rw [indicator_of_mem hmem, indicator_of_mem (hx.mpr hmem)]
      · rw [indicator_of_notMem hmem, indicator_of_notMem (fun h ↦ hmem (hx.mp h))]
    filter_upwards [(ae_ball_iff R.countable_toSet).mpr hall] with x hx
    calc ψ (Φ x) = ∑ c ∈ R, (s₀ ⁻¹' {c}).indicator (fun _ ↦ c) x :=
          Finset.sum_congr rfl fun c hc ↦ hx c hc
      _ = s₀ x := by
          rw [Finset.sum_eq_single (s₀ x)]
          · exact indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton (s₀ x))) _
          · exact fun c _ hc ↦ indicator_of_notMem
              (fun h ↦ hc (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h)).symm) _
          · exact fun h ↦ False.elim (h (@SimpleFunc.mem_range_self X ℂ m s₀ x))
  exact ⟨ψ, hψ_lp,
    (eLpNorm_congr_ae (EventuallyEq.sub (EventuallyEq.refl _ _) hae_eq)).le.trans hs₀_lt.le⟩

private lemma exists_continuous_pullback_eLpNorm_two_approx {X Z : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] [TopologicalSpace Z] [mZ : MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace.MetrizableSpace Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Z} [IsProbabilityMeasure ν] (hm : m ≤ m₀) {Φ : X → Z}
    (hΦ_mp : MeasurePreserving Φ μ ν)
    (hΦ_surj : ∀ A : Set X, MeasurableSet[m] A →
      ∃ B : Set Z, MeasurableSet[mZ] B ∧ (A : Set X) =ᵐ[μ] Φ ⁻¹' B)
    {g : X → ℂ} (hg_sm : StronglyMeasurable[m] g) (hg_top : MemLp g ⊤ μ) {η : ℝ} (hη : 0 < η) :
    ∃ H : C(Z, ℂ), eLpNorm (fun x ↦ g x - H (Φ x)) 2 μ ≤ ENNReal.ofReal η := by
  have h2 : 0 < η / 2 := half_pos hη
  obtain ⟨ψ, hψ_lp, hψ_err⟩ :=
    exists_factor_measurable_pullback_approx (ν := ν) hm hΦ_surj hg_sm hg_top h2
  obtain ⟨H₀, hH₀_err, hH₀_lp⟩ := hψ_lp.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr h2).ne'
  refine ⟨H₀.toContinuousMap, ?_⟩
  have h12 : eLpNorm (fun x ↦ ψ (Φ x) - H₀ (Φ x)) 2 μ ≤ ENNReal.ofReal (η / 2) :=
    (eLpNorm_comp_measurePreserving (p := 2)
      (hψ_lp.sub hH₀_lp).aestronglyMeasurable hΦ_mp).le.trans hH₀_err
  rw [show (fun x ↦ g x - H₀.toContinuousMap (Φ x)) =
      (fun x ↦ g x - ψ (Φ x)) + (fun x ↦ ψ (Φ x) - H₀ (Φ x)) by ext x; dsimp; ring]
  exact (eLpNorm_add_le one_le_two).trans
    ((add_le_add hψ_err h12).trans_eq (by rw [← ENNReal.ofReal_add h2.le h2.le, add_halves]))

/-- **Finite-Level Lipschitz Nilmanifold Pullback Approximation**: given an invertible
measure-preserving probability system $(X, \mathcal{B}, \mu, T)$, a factor sub-$\sigma$-algebra
$m \le m_0$ measurably isomorphic modulo $\mu$-null sets to an $s$-step pronilsystem $(Z, \nu, S)$
via $\Phi : X \to Z$, and a finite family $(g_i)_{i \in \iota}$ of $m$-strongly-measurable
observables bounded $\mu$-a.e. by $M \ge 0$, every $\eta > 0$ admits a compact $s$-step nilmanifold
$(G / \Gamma, \mu_{\mathrm{nil}}, T_\tau)$, a $T$-bi-invariant full-measure set $X_0$, an
$m$-measurable factor map $\pi : X \to G / \Gamma$ equivariant on $X_0$, and continuous
$M$-bounded coset-Lipschitz observables $F_i : G / \Gamma \to \mathbb{C}$ satisfying
$\|g_i - F_i \circ \pi\|_{L^2(\mu)} \le \eta$ for all $i \in \iota$. -/
theorem exists_nilmanifold_factor_lipschitz_pullback_approx {ι X Z : Type*} [Finite ι]
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] [TopologicalSpace Z] [mZ : MeasurableSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    (hm : m ≤ m₀) {s : ℕ} {ν : Measure Z} {S : Z → Z} (hpro : IsPronilsystem s ν S)
    {Φ : X → Z} (hΦ_m : Measurable[m, mZ] Φ) (hΦ_map : Measure.map Φ μ = ν)
    (hΦ_ae : ∀ᵐ x ∂μ, Φ (T x) = S (Φ x))
    (hΦ_surj : ∀ A : Set X, MeasurableSet[m] A →
      ∃ B : Set Z, MeasurableSet[mZ] B ∧ (A : Set X) =ᵐ[μ] Φ ⁻¹' B)
    {g : ι → X → ℂ} (hg_sm : ∀ i, StronglyMeasurable[m] (g i)) {M : ℝ} (hM : 0 ≤ M)
    (hg_bdd : ∀ i, ∀ᵐ x ∂μ, ‖g i x‖ ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ (G : Type) (_ : Group G) (_ : MetricSpace G) (_ : IsTopologicalGroup G)
      (_ : SecondCountableTopology G) (Γ : Subgroup G) (_ : Γ.IsNilmanifoldLattice s)
      (μ_nil : @Measure (G ⧸ Γ) (borel _)) (τ : G) (X₀ : Set X) (π : X → G ⧸ Γ)
      (F : ι → G ⧸ Γ → ℂ),
      TopologicalGroup.IsFiniteDimRealLieGroup G ∧
      (∀ x y z : G, dist (x * z) (y * z) = dist x y) ∧
      @IsProbabilityMeasure _ (borel _) μ_nil ∧
      @SMulInvariantMeasure G (G ⧸ Γ) _ (borel _) μ_nil ∧
      MeasurableSet X₀ ∧ μ X₀ = 1 ∧ μ X₀ᶜ = 0 ∧ T ⁻¹' X₀ = X₀ ∧
      (∀ x ∈ X₀, π (T x) = τ • π x) ∧
      @Measurable X (G ⧸ Γ) m (borel _) π ∧
      @Measure.map X (G ⧸ Γ) m₀ (borel _) π μ = μ_nil ∧
      ∀ i, Continuous (F i) ∧ QuotientGroup.IsCosetLipschitz Γ (F i) ∧ (∀ u, ‖F i u‖ ≤ M) ∧
        eLpNorm (fun x ↦ g i x - F i (π x)) 2 μ ≤ ENNReal.ofReal η := by
  cases nonempty_fintype ι
  have _ : BorelSpace Z := hpro.2.1; have _ : IsProbabilityMeasure ν := hpro.2.2.1
  have _ : CompactSpace Z := hpro.compactSpace
  have _ : TopologicalSpace.MetrizableSpace Z := hpro.metrizableSpace
  obtain ⟨_, _, _, _, G, instG, instM, instTG, instSC, Γ, instLat, μ_lev, τ, φ, hlat, e,
    hLie, hinv, hprob, hsmul, hφ_cont, _, _, _, he_step, he_map⟩ := hpro
  have hΦ_mp : MeasurePreserving Φ μ ν := ⟨hΦ_m.mono hm le_rfl, hΦ_map⟩
  have h2 : 0 < η / 2 := half_pos hη; have h4 : 0 < η / 4 := by linarith
  have hg_top (i : ι) : MemLp (g i) ⊤ μ :=
    memLp_top_of_bound ((hg_sm i).mono hm).aestronglyMeasurable M (hg_bdd i)
  choose H hH_err using fun i ↦
    exists_continuous_pullback_eLpNorm_two_approx hm hΦ_mp hΦ_surj (hg_sm i) (hg_top i) h2
  let Y : ℕ → Type := fun k ↦ G k ⧸ Γ k
  have
    htc
    (k :
    ℕ) :=
    Subgroup.IsUniformLattice.t2Space_and_compactSpace_quotient (Γ k)
  have _ : ∀ k, T2Space (Y k) := fun k ↦ (htc k).1
  have _ : ∀ k, CompactSpace (Y k) := fun k ↦ (htc k).2
  let p : ∀ k, Y (k + 1) → Y k := fun k ↦ QuotientGroup.mapOfLe (φ k) (hlat k)
  have hp_cont : ∀ k, Continuous (p k) := fun k ↦
    QuotientGroup.continuous_mapOfLe (hlat k) (hφ_cont k)
  choose mᵢ Fᵢ hFᵢ using fun i ↦
    exists_projectiveLimit_pullback_uniform_approx hp_cont e (H i) h4
  let n : ℕ := Finset.univ.sup mᵢ
  have hle_n (i : ι) : mᵢ i ≤ n := Finset.le_sup (f := mᵢ) (Finset.mem_univ i)
  let F' : ι → C(G n ⧸ Γ n, ℂ) := fun i ↦
    (Fᵢ i).comp ⟨projectiveLimitStep p n (mᵢ i) (hle_n i),
      continuous_projectiveLimitStep hp_cont (hle_n i)⟩
  choose F₀ hF₀_cont hF₀_lip hF₀_err using fun i ↦
    QuotientGroup.exists_isCosetLipschitz_uniform_approx (hinv n)
      (Subgroup.IsUniformLattice.isClosed (Γ n)) (F' i) h4
  obtain ⟨X₀, hX₀_m, hX₀_one, hX₀_c, hX₀_inv, hX₀_eq⟩ :=
    exists_biInvariant_fullMeasure_of_ae hT hΦ_ae
  let _ : MeasurableSpace (G n ⧸ Γ n) := borel (G n ⧸ Γ n)
  have _ : BorelSpace (G n ⧸ Γ n) := ⟨rfl⟩
  have hpZ_cont : Continuous (fun z : Z ↦ (e z).val n) :=
    ((continuous_apply n).comp continuous_subtypeVal).comp e.continuous
  have hpZ_meas : Measurable (fun z : Z ↦ (e z).val n) := hpZ_cont.measurable
  refine ⟨G n, instG n, instM n, instTG n, instSC n, Γ n, instLat n, μ_lev n, τ n, X₀,
    fun x ↦ (e (Φ x)).val n, fun i u ↦ Complex.radialClamp M (F₀ i u),
    hLie n, hinv n, hprob n, hsmul n, hX₀_m, hX₀_one, hX₀_c, hX₀_inv,
    fun x hx ↦ by dsimp only; rw [hX₀_eq x hx, he_step (Φ x) n],
    hpZ_meas.comp hΦ_m, ?_, fun i ↦ ?_⟩
  · rw [← he_map n, ← hΦ_map]; exact (Measure.map_map hpZ_meas (hΦ_m.mono hm le_rfl)).symm
  · refine ⟨(Complex.continuous_radialClamp hM).comp (hF₀_cont i),
      (hF₀_lip i).radialClamp_comp hM, fun u ↦ Complex.norm_radialClamp_le hM _, ?_⟩
    have hHF₀ (z : Z) : ‖H i z - F₀ i ((e z).val n)‖ ≤ η / 2 := by
      have hstep : F' i ((e z).val n) = Fᵢ i ((e z).val (mᵢ i)) := by
        simp only [F', ContinuousMap.comp_apply, ContinuousMap.coe_mk, projectiveLimitStep_val_eq]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (H i z) (F' i ((e z).val n)) (F₀ i ((e z).val n))
      have h2' := hF₀_err i ((e z).val n)
      rw [hstep] at h1 h2'; linarith [hFᵢ i z]
    have h23 : eLpNorm (fun x ↦ H i (Φ x) - F₀ i ((e (Φ x)).val n)) 2 μ ≤
        ENNReal.ofReal (η / 2) := by
      have hasm : AEStronglyMeasurable (fun x ↦ H i (Φ x) - F₀ i ((e (Φ x)).val n)) μ :=
        (((H i).continuous.sub ((hF₀_cont i).comp hpZ_cont)).measurable.comp
          hΦ_mp.measurable).aestronglyMeasurable
      simpa using eLpNorm_le_of_ae_bound hasm (Eventually.of_forall fun x ↦ hHF₀ (Φ x))
    have htri : eLpNorm (fun x ↦ g i x - F₀ i ((e (Φ x)).val n)) 2 μ ≤ ENNReal.ofReal η := by
      rw [show (fun x ↦ g i x - F₀ i ((e (Φ x)).val n)) =
          (fun x ↦ g i x - H i (Φ x)) + (fun x ↦ H i (Φ x) - F₀ i ((e (Φ x)).val n)) by
        ext x; dsimp; ring]
      exact (eLpNorm_add_le one_le_two).trans ((add_le_add (hH_err i) h23).trans_eq
        (by rw [← ENNReal.ofReal_add h2.le h2.le, add_halves]))
    have hasm_clamp : AEStronglyMeasurable
        (fun x ↦ g i x - Complex.radialClamp M (F₀ i ((e (Φ x)).val n))) μ :=
      (((hg_sm i).mono hm).aestronglyMeasurable).sub
        ((((Complex.continuous_radialClamp hM).comp ((hF₀_cont i).comp hpZ_cont)).measurable.comp
          hΦ_mp.measurable).aestronglyMeasurable)
    refine (eLpNorm_mono_ae hasm_clamp ?_).trans htri
    filter_upwards [hg_bdd i] with x hx
    simpa only [Real.norm_eq_abs, abs_norm, Complex.radialClamp_of_norm_le hx] using
      Complex.norm_radialClamp_sub_le hM (g i x) (F₀ i ((e (Φ x)).val n))

end PullbackEngine

/-! ### Section 5: standard Lean axioms Concrete Pronilsystem Witnesses -/

section ConcreteWitnesses

/-- Proper uniform lattice $2\mathbb{Z} \le \mathrm{Multiplicative}\,\mathbb{Z}$ given by the
kernel of reduction modulo $2$. -/
def evenIntSubgroup : Subgroup (Multiplicative ℤ) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).ker

lemma evenIntSubgroup_def :
    evenIntSubgroup = (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).ker := rfl

@[simp, grind =] theorem mem_evenIntSubgroup_iff {x : Multiplicative ℤ} :
    x ∈ evenIntSubgroup ↔ ((Multiplicative.toAdd x : ℤ) : ZMod 2) = 0 := by
  rw [evenIntSubgroup_def, MonoidHom.mem_ker]; exact Multiplicative.toAdd.injective.eq_iff

/-- Explicit computable equivalence
$(\mathrm{Multiplicative}\,\mathbb{Z}) / (2\mathbb{Z}) \simeq \mathbb{Z}/2\mathbb{Z}$. -/
def evenIntQuotEquiv : Multiplicative ℤ ⧸ evenIntSubgroup ≃ ZMod 2 where
  toFun := Quotient.lift (fun x : Multiplicative ℤ ↦ ((Multiplicative.toAdd x : ℤ) : ZMod 2))
    fun x y hxy ↦ by
      have h0 := mem_evenIntSubgroup_iff.mp ((QuotientGroup.leftRel_apply).mp hxy)
      simp only [toAdd_mul, toAdd_inv, Int.cast_add, Int.cast_neg] at h0
      exact eq_of_sub_eq_zero (by linear_combination -h0)
  invFun z := QuotientGroup.mk (Multiplicative.ofAdd (z.val : ℤ))
  left_inv q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine QuotientGroup.eq.mpr (mem_evenIntSubgroup_iff.mpr ?_)
    have hadd : ∀ a : ZMod 2, a + a = 0 := by decide
    simpa using hadd ((Multiplicative.toAdd x : ℤ) : ZMod 2)
  right_inv z := by simp

@[simp, grind =] theorem evenIntQuotEquiv_mk (x : Multiplicative ℤ) :
    evenIntQuotEquiv (QuotientGroup.mk x) = ((Multiplicative.toAdd x : ℤ) : ZMod 2) := rfl

@[simp, grind =] theorem evenIntQuotEquiv_symm_zero :
    evenIntQuotEquiv.symm 0 = QuotientGroup.mk (1 : Multiplicative ℤ) := rfl

@[simp, grind =] theorem evenIntQuotEquiv_symm_one :
    evenIntQuotEquiv.symm 1 = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) := rfl

private lemma evenIntQuot_eq_or (q : Multiplicative ℤ ⧸ evenIntSubgroup) :
    q = QuotientGroup.mk 1 ∨ q = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 (evenIntQuotEquiv q) with h0 | h1
  · exact Or.inl (evenIntQuotEquiv.injective (h0.trans Int.cast_zero.symm))
  · exact Or.inr (evenIntQuotEquiv.injective (h1.trans Int.cast_one.symm))

/-- Uniform $G$-invariant Borel probability measure $\frac{1}{2}(\delta_{\bar{0}} +
\delta_{\bar{1}})$ on $(\mathrm{Multiplicative}\,\mathbb{Z}) / (2\mathbb{Z})$. -/
noncomputable def evenIntQuotHaar : @Measure (Multiplicative ℤ ⧸ evenIntSubgroup) (borel _) :=
  (2⁻¹ : ℝ≥0∞) • (@Measure.dirac _ (borel _) (QuotientGroup.mk 1) +
    @Measure.dirac _ (borel _) (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))))

lemma evenIntQuotHaar_def :
    evenIntQuotHaar = (2⁻¹ : ℝ≥0∞) • (@Measure.dirac _ (borel _) (QuotientGroup.mk 1) +
      @Measure.dirac _ (borel _) (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)))) := rfl

/-- `MeasureTheory.evenIntQuotHaar` is a probability measure. -/
theorem isProbabilityMeasure_evenIntQuotHaar :
    @IsProbabilityMeasure _ (borel _) evenIntQuotHaar := by
  let _ : MeasurableSpace (Multiplicative ℤ ⧸ evenIntSubgroup) := borel _
  refine ⟨?_⟩
  simp only [evenIntQuotHaar_def, smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    smul_eq_mul, (by norm_num : (1 : ℝ≥0∞) + 1 = 2)]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Left-translation invariance of `MeasureTheory.evenIntQuotHaar`. -/
theorem smulInvariantMeasure_evenIntQuotHaar :
    @SMulInvariantMeasure (Multiplicative ℤ) (Multiplicative ℤ ⧸ evenIntSubgroup) _
      (borel _) evenIntQuotHaar := by
  let Q := Multiplicative ℤ ⧸ evenIntSubgroup; let _ : MeasurableSpace Q := borel Q
  have _ : DiscreteTopology Q := QuotientGroup.discreteTopology (isOpen_discrete _)
  have _ : BorelSpace Q := ⟨rfl⟩
  refine ⟨fun c s hs ↦ ?_⟩
  let q₀ : Q := QuotientGroup.mk 1; let q₁ : Q := QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))
  have hm := hs.preimage (continuous_of_discreteTopology (f := fun x : Q ↦ c • x)).measurable
  rw [evenIntQuotHaar_def, smul_apply, smul_apply, add_apply, add_apply,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  congr 1
  have hpre (q : Q) : ((fun x : Q ↦ c • x) ⁻¹' s).indicator (1 : Q → ℝ≥0∞) q =
      s.indicator 1 (c • q) := by by_cases hq : c • q ∈ s <;> simp [hq]
  rw [hpre, hpre]
  have hq₁_eq : q₁ = Multiplicative.ofAdd (1 : ℤ) • q₀ := by
    change q₁ = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ) * 1); rw [mul_one]
  have hc_comm : c • q₁ = Multiplicative.ofAdd (1 : ℤ) • (c • q₀) := by
    rw [hq₁_eq, smul_smul, mul_comm, ← smul_smul]
  rcases evenIntQuot_eq_or (c • q₀) with h0 | h1
  · rw [h0, hc_comm, h0, ← hq₁_eq]
  · have h11 : Multiplicative.ofAdd (1 : ℤ) • q₁ = q₀ :=
      QuotientGroup.eq.mpr (mem_evenIntSubgroup_iff.mpr (by decide))
    rw [h1, hc_comm, h1, h11, add_comm]

private lemma measurePreserving_evenIntStep :
    @MeasurePreserving _ _ (borel _) (borel _)
      (QuotientGroup.niltranslation evenIntSubgroup (Multiplicative.ofAdd (1 : ℤ)))
      evenIntQuotHaar evenIntQuotHaar := by
  let _ : MeasurableSpace (Multiplicative ℤ ⧸ evenIntSubgroup) := borel _
  have _ : BorelSpace (Multiplicative ℤ ⧸ evenIntSubgroup) := ⟨rfl⟩
  have _ : SMulInvariantMeasure (Multiplicative ℤ) (Multiplicative ℤ ⧸ evenIntSubgroup)
      evenIntQuotHaar := smulInvariantMeasure_evenIntQuotHaar
  have _ : MeasurableConstSMul (Multiplicative ℤ) (Multiplicative ℤ ⧸ evenIntSubgroup) :=
    ⟨fun g ↦ (continuous_const_smul g).measurable⟩
  rw [QuotientGroup.niltranslation_def]
  exact measurePreserving_smul (Multiplicative.ofAdd (1 : ℤ)) evenIntQuotHaar

/-- Positive pronilsystem witness: for every $s \ge 1$, the two-point discrete quotient
$(\mathrm{Multiplicative}\,\mathbb{Z}) / (2\mathbb{Z})$ with uniform measure `evenIntQuotHaar` and
odd-coset translation is an $s$-step pronilsystem. -/
theorem isPronilsystem_evenInt {s : ℕ} (hs : 1 ≤ s) :
    @IsPronilsystem (Multiplicative ℤ ⧸ evenIntSubgroup) _ (borel _) s evenIntQuotHaar
      (QuotientGroup.niltranslation evenIntSubgroup (Multiplicative.ofAdd (1 : ℤ))) := by
  let Q := Multiplicative ℤ ⧸ evenIntSubgroup; let _ : MeasurableSpace Q := borel Q
  have _ : Finite Q := Finite.of_equiv (ZMod 2) evenIntQuotEquiv.symm
  have _ : evenIntSubgroup.IsCocompact := ⟨inferInstance⟩
  have hdeg : Group.HasFiltrationDegree (Group.lowerCentralFiltration (Multiplicative ℤ)) s := by
    rw [Group.hasFiltrationDegree_lowerCentralFiltration_iff]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
    rw [Subgroup.lowerCentralSeries_succ, eq_bot_iff, Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨x, -, y, -, rfl⟩; simp [commutatorElement_def, mul_right_comm x y x⁻¹]
  have hlat : evenIntSubgroup.IsNilmanifoldLattice s :=
    (Subgroup.isNilmanifoldLattice_iff s evenIntSubgroup).mpr ⟨hdeg, ⟨inferInstance⟩⟩
  have hmap_le : evenIntSubgroup.map (MonoidHom.id (Multiplicative ℤ)) ≤ evenIntSubgroup := by simp
  have hmap_id : QuotientGroup.mapOfLe (MonoidHom.id (Multiplicative ℤ)) hmap_le = id := by
    ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl
  let e : Q ≃ₜ ProjectiveLimit
      (fun _ : ℕ ↦ QuotientGroup.mapOfLe (MonoidHom.id (Multiplicative ℤ)) hmap_le) :=
    { toFun := fun q ↦ ⟨fun _ ↦ q, fun _ ↦ congrFun hmap_id q⟩
      invFun := fun z ↦ z.val 0, left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (funext fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => exact ih.trans (by simpa [hmap_id] using (z.property m).symm))
      continuous_toFun := (continuous_pi fun _ ↦ continuous_id).subtype_mk _
      continuous_invFun := (continuous_apply 0).comp continuous_subtypeVal }
  refine ⟨hs, ⟨rfl⟩, isProbabilityMeasure_evenIntQuotHaar, measurePreserving_evenIntStep,
    fun _ ↦ Multiplicative ℤ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ evenIntSubgroup, fun _ ↦ hlat, fun _ ↦ evenIntQuotHaar,
    fun _ ↦ Multiplicative.ofAdd (1 : ℤ), fun _ ↦ MonoidHom.id (Multiplicative ℤ),
    fun _ ↦ hmap_le, e,
    fun _ ↦ TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology (Multiplicative ℤ),
    fun _ x y z ↦ by
      change dist (Multiplicative.toAdd (x * z)) (Multiplicative.toAdd (y * z)) =
        dist (Multiplicative.toAdd x) (Multiplicative.toAdd y)
      simp [dist_add_right],
    fun _ ↦ isProbabilityMeasure_evenIntQuotHaar, fun _ ↦ smulInvariantMeasure_evenIntQuotHaar,
    fun _ ↦ continuous_id, fun _ ↦ rfl, fun _ ↦ hmap_id ▸ Function.surjective_id,
    fun _ ↦ hmap_id ▸ Measure.map_id, fun z _ ↦ QuotientGroup.niltranslation_apply _ _ z,
    fun _ ↦ Measure.map_id⟩

/-- Odd-coset translation on $(\mathrm{Multiplicative}\,\mathbb{Z}) / (2\mathbb{Z})$ is ergodic
with respect to `MeasureTheory.evenIntQuotHaar`. -/
theorem ergodic_evenInt :
    @Ergodic (Multiplicative ℤ ⧸ evenIntSubgroup) (borel _)
      (QuotientGroup.niltranslation evenIntSubgroup (Multiplicative.ofAdd (1 : ℤ)))
      evenIntQuotHaar := by
  let Q := Multiplicative ℤ ⧸ evenIntSubgroup; let _ : MeasurableSpace Q := borel Q
  have _ : DiscreteTopology Q := QuotientGroup.discreteTopology (isOpen_discrete _)
  have _ : BorelSpace Q := ⟨rfl⟩
  let T : Q → Q := QuotientGroup.niltranslation evenIntSubgroup (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨measurePreserving_evenIntStep, ⟨fun B _ hinv ↦ eventuallyEmptyOrUniv_iff.mpr ?_⟩⟩
  let q₀ : Q := QuotientGroup.mk 1; let q₁ : Q := QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))
  have hq₀_pos : evenIntQuotHaar {q₀} ≠ 0 := by
    rw [evenIntQuotHaar_def, smul_apply, add_apply,
      Measure.dirac_apply' _ (isOpen_discrete _).measurableSet,
      Measure.dirac_apply' _ (isOpen_discrete _).measurableSet,
      Set.indicator_of_mem (Set.mem_singleton q₀), Pi.one_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) (by simp)
  have hstep₀ : T q₀ = q₁ := by
    dsimp only [T]; rw [QuotientGroup.niltranslation_apply]
    change QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ) * 1) = q₁; rw [mul_one]
  have h01 : q₀ ∈ B ↔ q₁ ∈ B := by
    have hq₀_eq : q₀ ∈ T ⁻¹' B ↔ q₀ ∈ B := by
      by_contra hne
      exact hq₀_pos (measure_mono_null
        (Set.singleton_subset_iff.mpr hne) (mem_ae_iff.mp hinv))
    exact (by simpa [hstep₀] using hq₀_eq : q₁ ∈ B ↔ q₀ ∈ B).symm
  by_cases h0 : q₀ ∈ B
  · exact Or.inl (Eventually.of_forall fun q ↦ by
      rcases evenIntQuot_eq_or q with rfl | rfl; exacts [h0, h01.mp h0])
  · exact Or.inr (Eventually.of_forall fun q ↦ by
      rcases evenIntQuot_eq_or q with rfl | rfl; exacts [h0, mt h01.mpr h0])

/-- Negative pronilsystem witness: no constant map on the nontrivial space `ZMod 2` forms an
$s$-step pronilsystem. -/
theorem not_isPronilsystem_const_zmodTwo (s : ℕ) (ν : Measure (ZMod 2)) (z₀ : ZMod 2) :
    ¬ IsPronilsystem s ν (fun _ ↦ z₀) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, τ, _, _, e, _, _, _, _, _, _, _, _, he_step, _⟩
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  exact h01 (e.injective (Subtype.ext (funext fun m ↦
    smul_left_cancel (τ m) ((he_step 0 m).symm.trans (he_step 1 m)))))

end ConcreteWitnesses

end MeasureTheory
