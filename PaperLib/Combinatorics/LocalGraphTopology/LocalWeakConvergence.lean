module

public import PaperLib.Combinatorics.LocalGraphTopology.Completeness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Inverse-Radius Local Metric, Empirical Root Measures, and Local Weak Convergence

Extends the local graph topology on `RootedCountableClass` and `LocallyFiniteRootedClass` with the
rational inverse-radius ultrametric, continuous local observables, the Borel locus of infinite
rooted graphs, and Benjamini–Schramm local weak convergence of finite graphs:
- **Inverse-radius local metric**: `invLocalDist c₁ c₂ = sInf {1 / (1 + R) | c₁.ballClass R =
  c₂.ballClass R}`, its sharp threshold equivalences (`invLocalDist_le_inv_add_one_iff`,
  `invLocalDist_lt_inv_add_one_iff`), ultrametricity (`invLocalDist_ultrametric`), and uniform
  equivalence with `localDist` on `LocallyFiniteRootedClass` (`uniformContinuous_invLocalDist`,
  `invLocalDist_tendsto_iff_localDist_tendsto`).
- **Root degree, ball cardinalities, clopen cylinders, and infinite-graph Borel locus**:
  `LocallyFiniteRootedClass.rootDegree`, `LocallyFiniteRootedClass.ballCard`, clopen cylinders
  `LocallyFiniteRootedClass.ballCylinder R b`, local constancy and measurability of `R`-local
  maps (`isLocallyConstant_ballClass`, `isLocallyConstant_rootDegree`,
  `isLocallyConstant_ballCard`), and the `Gδ` Borel locus `InfiniteLocallyFiniteRootedClass`.
- **Empirical root measures and Benjamini–Schramm local weak convergence**: connected-component
  rooted classes (`componentRootedClass`), empirical root probability measures
  (`empiricalRootMeasure`, `empiricalRootProbabilityMeasure`), local weak convergence
  (`TendstoLocallyWeakly`), convergence of expectations of bounded `R`-local observables
  (`TendstoLocallyWeakly.tendsto_integral_of_isLocalObservable`), the clopen-cylinder Portmanteau
  characterization (`tendsto_probabilityMeasure_iff_forall_ballCylinder`,
  `tendstoLocallyWeakly_iff_forall_ballCylinder`), and convergence of cycle graphs to the
  bi-infinite line graph on `ℤ` (`zLineGraph`, `zLineRootedClass`,
  `tendstoLocallyWeakly_cycleGraph_dirac_zLine`).

## Main declarations

- `SimpleGraph.invLocalDist`, `SimpleGraph.invLocalDist_def`, `SimpleGraph.invLocalDist_nonneg`,
  `SimpleGraph.invLocalDist_le_one`, `SimpleGraph.invLocalDist_self`,
  `SimpleGraph.invLocalDist_comm`, `SimpleGraph.invLocalDist_le_inv_add_one_iff`,
  `SimpleGraph.invLocalDist_lt_inv_add_one_iff`, `SimpleGraph.invLocalDist_eq_zero_iff`,
  `SimpleGraph.invLocalDist_ultrametric`, `SimpleGraph.invLocalDist_triangle`,
  `SimpleGraph.eq_of_invLocalDist_eq_zero`, `SimpleGraph.uniformContinuous_invLocalDist`,
  `SimpleGraph.invLocalDist_tendsto_iff_localDist_tendsto`,
  `SimpleGraph.tendsto_locallyFiniteRootedClass_iff_invLocalDist`.
- `SimpleGraph.instMeasurableSpaceRootedCountableClass`,
  `SimpleGraph.instBorelSpaceRootedCountableClass`,
  `SimpleGraph.LocallyFiniteRootedClass.rootDegree`,
  `SimpleGraph.LocallyFiniteRootedClass.ballCard`,
  `SimpleGraph.LocallyFiniteRootedClass.ballCard_zero`,
  `SimpleGraph.LocallyFiniteRootedClass.ballCard_one`,
  `SimpleGraph.LocallyFiniteRootedClass.ballCylinder`,
  `SimpleGraph.isOpen_ballCylinder`, `SimpleGraph.isClosed_ballCylinder`,
  `SimpleGraph.isClopen_ballCylinder`, `SimpleGraph.measurableSet_ballCylinder`,
  `SimpleGraph.isLocallyConstant_ballClass`, `SimpleGraph.isLocallyConstant_rootDegree`,
  `SimpleGraph.isLocallyConstant_ballCard`, `SimpleGraph.continuous_rootDegree`,
  `SimpleGraph.continuous_ballCard`, `SimpleGraph.measurable_rootDegree`,
  `SimpleGraph.measurable_ballCard`, `SimpleGraph.InfiniteLocallyFiniteRootedClass`,
  `SimpleGraph.mem_infiniteLocallyFiniteRootedClass_iff_infinite`,
  `SimpleGraph.isGδ_infiniteLocallyFiniteRootedClass`,
  `SimpleGraph.measurableSet_infiniteLocallyFiniteRootedClass`.
- `SimpleGraph.componentRootedClass`, `SimpleGraph.componentRootedClass_ballClass_eq_iff`,
  `SimpleGraph.ballClass_componentRootedClass`, `SimpleGraph.empiricalRootMeasure`,
  `SimpleGraph.isProbabilityMeasure_empiricalRootMeasure`,
  `SimpleGraph.empiricalRootProbabilityMeasure`, `SimpleGraph.empiricalRootMeasure_apply`,
  `SimpleGraph.integral_empiricalRootMeasure`, `SimpleGraph.IsLocalObservable`,
  `SimpleGraph.IsLocalObservable.isLocallyConstant`, `SimpleGraph.IsLocalObservable.continuous`,
  `SimpleGraph.IsLocalObservable.measurable`, `SimpleGraph.TendstoLocallyWeakly`,
  `SimpleGraph.TendstoLocallyWeakly.tendsto_integral_of_isLocalObservable`,
  `SimpleGraph.TendstoLocallyWeakly.tendsto_measureReal_ballCylinder`,
  `SimpleGraph.tendsto_probabilityMeasure_iff_forall_ballCylinder`,
  `SimpleGraph.tendstoLocallyWeakly_iff_forall_ballCylinder`,
  `SimpleGraph.zLineGraph`, `SimpleGraph.zLineRootedClass`,
  `SimpleGraph.tendstoLocallyWeakly_cycleGraph_dirac_zLine`.

## References

* Michael Ren, Nike Sun, *Locality of critical percolation on expanding graph sequences*,
  arXiv:2212.05943 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace SimpleGraph

/-! ### Inverse-Radius Local Distance and Uniform Equivalence -/

section InverseRadiusMetric

private def invLocalDistSet (c₁ c₂ : RootedCountableClass) : Set ℝ :=
  {x : ℝ | ∃ R : ℕ, c₁.ballClass R = c₂.ballClass R ∧ x = 1 / (1 + (R : ℝ))}

private lemma invLocalDistSet_nonempty (c₁ c₂ : RootedCountableClass) :
    (invLocalDistSet c₁ c₂).Nonempty :=
  ⟨1, 0, RootedCountableClass.ballClass_zero_eq c₁ c₂, by norm_num⟩

private lemma invLocalDistSet_bddBelow (c₁ c₂ : RootedCountableClass) :
    BddBelow (invLocalDistSet c₁ c₂) :=
  ⟨0, by rintro x ⟨R, -, rfl⟩; positivity⟩

private lemma exists_inv_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 / (1 + (R : ℝ)) < ε := by
  obtain ⟨R, hR⟩ := exists_nat_gt ε⁻¹
  refine ⟨R, ?_⟩
  have hlt : ε⁻¹ < 1 + (R : ℝ) := hR.trans (by linarith)
  simpa [one_div, inv_inv] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hε)).mpr hlt

/-- The rational-valued inverse-radius local distance on `RootedCountableClass`, given by the
infimum of `1 / (1 + R)` over all radii `R : ℕ` at which the closed `R`-balls coincide. -/
noncomputable def invLocalDist (c₁ c₂ : RootedCountableClass) : ℝ :=
  sInf {x : ℝ | ∃ R : ℕ, c₁.ballClass R = c₂.ballClass R ∧ x = 1 / (1 + (R : ℝ))}

/-- Unfolding lemma for `SimpleGraph.invLocalDist`. -/
theorem invLocalDist_def (c₁ c₂ : RootedCountableClass) :
    invLocalDist c₁ c₂ =
      sInf {x : ℝ | ∃ R : ℕ, c₁.ballClass R = c₂.ballClass R ∧ x = 1 / (1 + (R : ℝ))} := rfl

/-- The inverse-radius local distance is nonnegative. -/
theorem invLocalDist_nonneg (c₁ c₂ : RootedCountableClass) : 0 ≤ invLocalDist c₁ c₂ :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ by positivity

/-- Every pair of rooted countable graph classes has inverse-radius distance at most `1`. -/
theorem invLocalDist_le_one (c₁ c₂ : RootedCountableClass) : invLocalDist c₁ c₂ ≤ 1 := by
  have hmem : (1 : ℝ) ∈ invLocalDistSet c₁ c₂ :=
    ⟨0, RootedCountableClass.ballClass_zero_eq c₁ c₂, by norm_num⟩
  exact csInf_le (invLocalDistSet_bddBelow c₁ c₂) hmem

/-- Upper bound `invLocalDist c₁ c₂ ≤ 1 / (1 + R)` from agreement of closed `R`-balls. -/
theorem invLocalDist_le_inv_add_one_of_ballClass_eq {c₁ c₂ : RootedCountableClass} {R : ℕ}
    (h : c₁.ballClass R = c₂.ballClass R) :
    invLocalDist c₁ c₂ ≤ 1 / (1 + (R : ℝ)) :=
  csInf_le (invLocalDistSet_bddBelow c₁ c₂) ⟨R, h, rfl⟩

/-- Closed-ball threshold equivalence for `invLocalDist`: `invLocalDist c₁ c₂ ≤ 1 / (1 + R)` if and
only if the closed `R`-balls of `c₁` and `c₂` coincide. -/
theorem invLocalDist_le_inv_add_one_iff {c₁ c₂ : RootedCountableClass} {R : ℕ} :
    invLocalDist c₁ c₂ ≤ 1 / (1 + (R : ℝ)) ↔ c₁.ballClass R = c₂.ballClass R := by
  refine ⟨fun hle ↦ by_contra fun hne ↦ ?_, invLocalDist_le_inv_add_one_of_ballClass_eq⟩
  cases R with
  | zero => exact hne (RootedCountableClass.ballClass_zero_eq c₁ c₂)
  | succ k =>
    have hlb : 1 / ((k + 1 : ℕ) : ℝ) ≤ invLocalDist c₁ c₂ := by
      refine le_csInf (invLocalDistSet_nonempty c₁ c₂) ?_
      rintro x ⟨m, hm, rfl⟩
      have hmk : m ≤ k := by
        by_contra hgt
        exact hne (RootedCountableClass.ballClass_eq_of_le (by omega) hm)
      have hpos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      have hle_nat : 1 + m ≤ k + 1 := by omega
      have hle_den : 1 + (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
      exact one_div_le_one_div_of_le hpos hle_den
    have hlt : 1 / (1 + ((k + 1 : ℕ) : ℝ)) < 1 / ((k + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hden : ((k + 1 : ℕ) : ℝ) < 1 + ((k + 1 : ℕ) : ℝ) := by linarith
      exact one_div_lt_one_div_of_lt hpos hden
    linarith

/-- Strict threshold equivalence for `invLocalDist`: `invLocalDist c₁ c₂ < 1 / (1 + R)` if and only
if the closed `(R + 1)`-balls of `c₁` and `c₂` coincide. -/
theorem invLocalDist_lt_inv_add_one_iff {c₁ c₂ : RootedCountableClass} {R : ℕ} :
    invLocalDist c₁ c₂ < 1 / (1 + (R : ℝ)) ↔ c₁.ballClass (R + 1) = c₂.ballClass (R + 1) := by
  refine ⟨fun hlt ↦ by_contra fun hne ↦ ?_, fun heq ↦ ?_⟩
  · have hlb : 1 / (1 + (R : ℝ)) ≤ invLocalDist c₁ c₂ := by
      refine le_csInf (invLocalDistSet_nonempty c₁ c₂) ?_
      rintro x ⟨m, hm, rfl⟩
      have hmR : m ≤ R := by
        by_contra hgt
        exact hne (RootedCountableClass.ballClass_eq_of_le (by omega) hm)
      have hpos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      have hle_den : 1 + (m : ℝ) ≤ 1 + (R : ℝ) := by exact_mod_cast Nat.add_le_add_left hmR 1
      exact one_div_le_one_div_of_le hpos hle_den
    linarith
  · refine (invLocalDist_le_inv_add_one_of_ballClass_eq heq).trans_lt ?_
    have hpos : (0 : ℝ) < 1 + (R : ℝ) := by positivity
    have hden : 1 + (R : ℝ) < 1 + ((R + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact one_div_lt_one_div_of_lt hpos hden

/-- Exact evaluation of `invLocalDist` at the agreement radius `R`: if `c₁` and `c₂` agree on
closed `R`-balls and disagree on closed `(R + 1)`-balls, then `invLocalDist c₁ c₂ = 1 / (1 + R)`. -/
theorem invLocalDist_eq_inv_add_one {c₁ c₂ : RootedCountableClass} {R : ℕ}
    (heq : c₁.ballClass R = c₂.ballClass R) (hne : c₁.ballClass (R + 1) ≠ c₂.ballClass (R + 1)) :
    invLocalDist c₁ c₂ = 1 / (1 + (R : ℝ)) :=
  le_antisymm (invLocalDist_le_inv_add_one_of_ballClass_eq heq)
    (not_lt.mp fun hlt ↦ hne (invLocalDist_lt_inv_add_one_iff.mp hlt))

/-- `invLocalDist c₁ c₂ = 0` if and only if all closed `R`-balls of `c₁` and `c₂` coincide. -/
theorem invLocalDist_eq_zero_iff {c₁ c₂ : RootedCountableClass} :
    invLocalDist c₁ c₂ = 0 ↔ ∀ R : ℕ, c₁.ballClass R = c₂.ballClass R := by
  refine ⟨fun h0 R ↦ invLocalDist_le_inv_add_one_iff.mp (h0 ▸ by positivity), fun hall ↦ ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (invLocalDist_nonneg c₁ c₂)
  obtain ⟨R, hR⟩ := exists_inv_add_one_lt hε
  linarith [invLocalDist_le_inv_add_one_of_ballClass_eq (hall R)]

/-- `invLocalDist` vanishes on the diagonal. -/
@[simp] theorem invLocalDist_self (c : RootedCountableClass) : invLocalDist c c = 0 :=
  invLocalDist_eq_zero_iff.mpr fun _ ↦ rfl

/-- `invLocalDist` is symmetric. -/
theorem invLocalDist_comm (c₁ c₂ : RootedCountableClass) :
    invLocalDist c₁ c₂ = invLocalDist c₂ c₁ := by
  have hset : invLocalDistSet c₁ c₂ = invLocalDistSet c₂ c₁ := by
    ext x; simp [invLocalDistSet, eq_comm]
  exact congrArg sInf hset

/-- `invLocalDist` satisfies the strong triangle (ultrametric) inequality. -/
theorem invLocalDist_ultrametric (c₁ c₂ c₃ : RootedCountableClass) :
    invLocalDist c₁ c₃ ≤ max (invLocalDist c₁ c₂) (invLocalDist c₂ c₃) := by
  classical
  by_cases h : ∀ R : ℕ, c₁.ballClass R = c₃.ballClass R
  · rw [invLocalDist_eq_zero_iff.mpr h]
    exact le_max_of_le_left (invLocalDist_nonneg c₁ c₂)
  · have hex := not_forall.mp h
    let n := Nat.find hex
    have h1 : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := by omega
      have hspec := Nat.find_spec hex
      change ¬c₁.ballClass n = c₃.ballClass n at hspec
      rw [hn0] at hspec
      exact hspec (RootedCountableClass.ballClass_zero_eq c₁ c₃)
    have heq : c₁.ballClass (n - 1) = c₃.ballClass (n - 1) :=
      by_contra fun hne ↦ Nat.find_min hex (by omega) hne
    have hne : c₁.ballClass ((n - 1) + 1) ≠ c₃.ballClass ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel h1]; exact Nat.find_spec hex
    rw [invLocalDist_eq_inv_add_one heq hne]
    by_cases h12 : c₁.ballClass ((n - 1) + 1) = c₂.ballClass ((n - 1) + 1)
    · exact le_max_of_le_right
        (not_lt.mp fun hlt ↦ hne (h12.trans (invLocalDist_lt_inv_add_one_iff.mp hlt)))
    · exact le_max_of_le_left (not_lt.mp fun hlt ↦ h12 (invLocalDist_lt_inv_add_one_iff.mp hlt))

/-- `invLocalDist` satisfies the triangle inequality. -/
theorem invLocalDist_triangle (c₁ c₂ c₃ : RootedCountableClass) :
    invLocalDist c₁ c₃ ≤ invLocalDist c₁ c₂ + invLocalDist c₂ c₃ :=
  (invLocalDist_ultrametric c₁ c₂ c₃).trans (max_le
    (le_add_of_nonneg_right (invLocalDist_nonneg c₂ c₃))
    (le_add_of_nonneg_left (invLocalDist_nonneg c₁ c₂)))

/-- Two locally finite rooted classes at zero `invLocalDist` distance are equal. -/
theorem eq_of_invLocalDist_eq_zero {x y : LocallyFiniteRootedClass}
    (h : invLocalDist x.val y.val = 0) : x = y := by
  refine Subtype.ext (eq_of_localDist_eq_zero_of_isLocallyFinite x.property y.property ?_)
  rw [dist_eq_localDist, localDist_eq_zero_iff]
  exact invLocalDist_eq_zero_iff.mp h

/-- Uniform continuity of `invLocalDist` in both arguments on
`LocallyFiniteRootedClass × LocallyFiniteRootedClass`, establishing uniform equivalence with
`localDist`. -/
theorem uniformContinuous_invLocalDist :
    UniformContinuous (fun p : LocallyFiniteRootedClass × LocallyFiniteRootedClass ↦
      invLocalDist p.1.val p.2.val) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_inv_add_one_lt hε
  refine ⟨Real.exp (-(R : ℝ)), Real.exp_pos _, fun {p q} hpq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hpq
  have hb1 : p.1.val.ballClass R = q.1.val.ballClass R := localDist_le_exp_neg_iff.mp hpq.1.le
  have hb2 : p.2.val.ballClass R = q.2.val.ballClass R := localDist_le_exp_neg_iff.mp hpq.2.le
  have hd1 : invLocalDist p.1.val q.1.val ≤ 1 / (1 + (R : ℝ)) :=
    invLocalDist_le_inv_add_one_of_ballClass_eq hb1
  have hd2 : invLocalDist p.2.val q.2.val ≤ 1 / (1 + (R : ℝ)) :=
    invLocalDist_le_inv_add_one_of_ballClass_eq hb2
  have hup : invLocalDist p.1.val p.2.val - invLocalDist q.1.val q.2.val ≤ 1 / (1 + (R : ℝ)) := by
    have hultra : invLocalDist p.1.val p.2.val ≤
        max (invLocalDist p.1.val q.1.val)
          (max (invLocalDist q.1.val q.2.val) (invLocalDist q.2.val p.2.val)) :=
      (invLocalDist_ultrametric p.1.val q.1.val p.2.val).trans
        (max_le_max_left _ (invLocalDist_ultrametric q.1.val q.2.val p.2.val))
    rw [invLocalDist_comm q.2.val p.2.val] at hultra
    have hnonneg : (0 : ℝ) ≤ 1 / (1 + (R : ℝ)) := by positivity
    rcases le_max_iff.mp hultra with h1 | h2
    · linarith [invLocalDist_nonneg q.1.val q.2.val]
    · rcases le_max_iff.mp h2 with h2a | h2b <;> linarith [invLocalDist_nonneg q.1.val q.2.val]
  have hdn : invLocalDist q.1.val q.2.val - invLocalDist p.1.val p.2.val ≤ 1 / (1 + (R : ℝ)) := by
    have hultra : invLocalDist q.1.val q.2.val ≤
        max (invLocalDist q.1.val p.1.val)
          (max (invLocalDist p.1.val p.2.val) (invLocalDist p.2.val q.2.val)) :=
      (invLocalDist_ultrametric q.1.val p.1.val q.2.val).trans
        (max_le_max_left _ (invLocalDist_ultrametric p.1.val p.2.val q.2.val))
    rw [invLocalDist_comm q.1.val p.1.val] at hultra
    have hnonneg : (0 : ℝ) ≤ 1 / (1 + (R : ℝ)) := by positivity
    rcases le_max_iff.mp hultra with h1 | h2
    · linarith [invLocalDist_nonneg p.1.val p.2.val]
    · rcases le_max_iff.mp h2 with h2a | h2b <;> linarith [invLocalDist_nonneg p.1.val p.2.val]
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hR

/-- Continuity of `invLocalDist` on `LocallyFiniteRootedClass × LocallyFiniteRootedClass`. -/
theorem continuous_invLocalDist :
    Continuous (fun p : LocallyFiniteRootedClass × LocallyFiniteRootedClass ↦
      invLocalDist p.1.val p.2.val) :=
  uniformContinuous_invLocalDist.continuous

/-- Sequential convergence in `LocallyFiniteRootedClass` is equivalent to
`invLocalDist (x n) y → 0`. -/
theorem tendsto_locallyFiniteRootedClass_iff_invLocalDist {x : ℕ → LocallyFiniteRootedClass}
    {y : LocallyFiniteRootedClass} :
    Filter.Tendsto x Filter.atTop (nhds y) ↔
      Filter.Tendsto (fun n ↦ invLocalDist (x n).val y.val) Filter.atTop (nhds 0) := by
  rw [LocallyFiniteRootedClass.tendsto_atTop_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h R ↦ ?_⟩
  · obtain ⟨R, hR⟩ := exists_inv_add_one_lt hε
    obtain ⟨N, hN⟩ := h R
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (invLocalDist_nonneg _ _)]
    exact (invLocalDist_le_inv_add_one_of_ballClass_eq (hN n hn)).trans_lt hR
  · obtain ⟨N, hN⟩ := h (1 / (1 + (R : ℝ))) (by positivity)
    refine ⟨N, fun n hn ↦ invLocalDist_le_inv_add_one_iff.mp ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (invLocalDist_nonneg _ _)] at hlt
    exact hlt.le

/-- `invLocalDist` and `localDist` determine the same convergent sequences on
`LocallyFiniteRootedClass`. -/
theorem invLocalDist_tendsto_iff_localDist_tendsto {x : ℕ → LocallyFiniteRootedClass}
    {y : LocallyFiniteRootedClass} :
    Filter.Tendsto (fun n ↦ invLocalDist (x n).val y.val) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n ↦ localDist (x n).val y.val) Filter.atTop (nhds 0) := by
  rw [← tendsto_locallyFiniteRootedClass_iff_invLocalDist, tendsto_iff_dist_tendsto_zero]
  rfl

end InverseRadiusMetric

/-! ### Borel Structure, Local Invariants, Clopen Cylinders, and the Infinite-Graph Locus -/

section BorelAndCylinders

/-- Borel measurable space on `RootedCountableClass` induced by its local pseudometric topology. -/
noncomputable instance instMeasurableSpaceRootedCountableClass :
    MeasurableSpace RootedCountableClass :=
  borel RootedCountableClass

/-- `RootedCountableClass` is a Borel measurable space. -/
instance instBorelSpaceRootedCountableClass : BorelSpace RootedCountableClass := ⟨rfl⟩

/-- Pointed-isomorphic graphs have equal root degree. -/
theorem neighborSet_ncard_eq_of_isIso {x y : RootedCountableGraph} (h : x.IsIso y) :
    (x.graph.neighborSet x.root).ncard = (y.graph.neighborSet y.root).ncard := by
  obtain ⟨e⟩ := h
  let φ : x.graph.neighborSet x.root ≃ y.graph.neighborSet y.root :=
    { toFun := fun u ↦ ⟨e u.val, by
        have h1 := e.map_adj_iff.mpr u.property
        rw [e.map_root] at h1
        exact h1⟩
      invFun := fun w ↦ ⟨e.symm w.val, by
        have h1 := e.symm.map_adj_iff.mpr w.property
        rw [e.symm.map_root] at h1
        exact h1⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val) }
  rw [Set.ncard_def, Set.ncard_def, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq,
    ENat.card_congr φ]

/-- Pointed-isomorphic graphs have equal closed `R`-ball cardinalities. -/
theorem closedBallSet_ncard_eq_of_isIso (R : ℕ) {x y : RootedCountableGraph} (h : x.IsIso y) :
    (x.graph.closedBallSet x.root R).ncard = (y.graph.closedBallSet y.root R).ncard := by
  obtain ⟨e⟩ := h
  rw [Set.ncard_def, Set.ncard_def, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq,
    ENat.card_congr (e.restrictClosedBall R).toIso.toEquiv]

/-- The degree of the root vertex in a locally finite rooted isomorphism class. -/
noncomputable def LocallyFiniteRootedClass.rootDegree (x : LocallyFiniteRootedClass) : ℕ :=
  RootedCountableClass.lift (fun g ↦ (g.graph.neighborSet g.root).ncard)
    (fun _ _ h ↦ neighborSet_ncard_eq_of_isIso h) x.val

/-- The cardinality of the closed `R`-ball around the root in a locally finite rooted isomorphism
class. -/
noncomputable def LocallyFiniteRootedClass.ballCard (R : ℕ) (x : LocallyFiniteRootedClass) : ℕ :=
  RootedCountableClass.lift (fun g ↦ (g.graph.closedBallSet g.root R).ncard)
    (fun _ _ h ↦ closedBallSet_ncard_eq_of_isIso R h) x.val

/-- Evaluation of `LocallyFiniteRootedClass.rootDegree` on a `RootedCountableGraph`
representative. -/
@[simp] theorem LocallyFiniteRootedClass.rootDegree_mk (g : RootedCountableGraph)
    (hg : g.IsLocallyFinite) :
    LocallyFiniteRootedClass.rootDegree ⟨RootedCountableClass.mk g, hg⟩ =
      (g.graph.neighborSet g.root).ncard := rfl

/-- Evaluation of `LocallyFiniteRootedClass.ballCard` on a `RootedCountableGraph` representative. -/
@[simp] theorem LocallyFiniteRootedClass.ballCard_mk (R : ℕ) (g : RootedCountableGraph)
    (hg : g.IsLocallyFinite) :
    LocallyFiniteRootedClass.ballCard R ⟨RootedCountableClass.mk g, hg⟩ =
      (g.graph.closedBallSet g.root R).ncard := rfl

/-- The closed `0`-ball around the root has cardinality `1`. -/
@[simp] theorem LocallyFiniteRootedClass.ballCard_zero (x : LocallyFiniteRootedClass) :
    x.ballCard 0 = 1 := by
  rcases x with ⟨c, hc⟩
  obtain ⟨g, rfl⟩ := RootedCountableClass.exists_rep c
  dsimp [LocallyFiniteRootedClass.ballCard]
  have hset : g.graph.closedBallSet g.root 0 = {g.root} := by
    ext u; simp
  rw [hset, Set.ncard_singleton]

/-- The closed `1`-ball around the root has cardinality `1 + x.rootDegree`. -/
theorem LocallyFiniteRootedClass.ballCard_one (x : LocallyFiniteRootedClass) :
    x.ballCard 1 = 1 + x.rootDegree := by
  rcases x with ⟨c, hc⟩
  obtain ⟨g, rfl⟩ := RootedCountableClass.exists_rep c
  have hg : g.graph.IsLocallyFinite := hc
  dsimp [LocallyFiniteRootedClass.ballCard, LocallyFiniteRootedClass.rootDegree]
  have hset : g.graph.closedBallSet g.root 1 = insert g.root (g.graph.neighborSet g.root) := by
    rw [closedBallSet_succ_eq_biUnion]
    simp
  rw [hset, Set.ncard_insert_of_notMem (by simp) (hg g.root), add_comm]

/-- Closed ball cardinalities are monotone in the radius. -/
theorem LocallyFiniteRootedClass.ballCard_mono (x : LocallyFiniteRootedClass) {k R : ℕ}
    (hkR : k ≤ R) : x.ballCard k ≤ x.ballCard R := by
  rcases x with ⟨c, hc⟩
  obtain ⟨g, rfl⟩ := RootedCountableClass.exists_rep c
  have hg : g.graph.IsLocallyFinite := hc
  dsimp [LocallyFiniteRootedClass.ballCard]
  exact Set.ncard_le_ncard (closedBallSet_mono g.graph g.root hkR)
    (hg.finite_closedBallSet g.root R)

/-- Every closed `R`-ball in a locally finite rooted class has positive cardinality. -/
theorem LocallyFiniteRootedClass.ballCard_pos (x : LocallyFiniteRootedClass) (R : ℕ) :
    1 ≤ x.ballCard R :=
  (x.ballCard_zero).symm.trans_le (x.ballCard_mono (Nat.zero_le R))

/-- Equal closed `R`-ball classes have equal closed `R`-ball cardinalities. -/
theorem LocallyFiniteRootedClass.ballCard_eq_of_ballClass_eq
    {x y : LocallyFiniteRootedClass} {R : ℕ}
    (h : x.val.ballClass R = y.val.ballClass R) : x.ballCard R = y.ballCard R := by
  rcases x with ⟨cx, hcx⟩
  rcases y with ⟨cy, hcy⟩
  obtain ⟨gx, rfl⟩ := RootedCountableClass.exists_rep cx
  obtain ⟨gy, rfl⟩ := RootedCountableClass.exists_rep cy
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
    RootedCountableClass.mk_eq_iff] at h
  obtain ⟨e⟩ := h
  let φ := (gx.closedBallPointedIso R).symm.trans (e.trans (gy.closedBallPointedIso R))
  dsimp [LocallyFiniteRootedClass.ballCard]
  rw [Set.ncard_def, Set.ncard_def, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq,
    ENat.card_congr φ.toIso.toEquiv]

/-- Equal closed `1`-ball classes have equal root degrees. -/
theorem LocallyFiniteRootedClass.rootDegree_eq_of_ballClass_one_eq {x y : LocallyFiniteRootedClass}
    (h : x.val.ballClass 1 = y.val.ballClass 1) : x.rootDegree = y.rootDegree := by
  have h1 := LocallyFiniteRootedClass.ballCard_eq_of_ballClass_eq h
  rw [x.ballCard_one, y.ballCard_one] at h1
  omega

/-- The radius-`R` cylinder set `{x : LocallyFiniteRootedClass | x.1.ballClass R = b}` determined
by a target closed `R`-ball class `b`. -/
def LocallyFiniteRootedClass.ballCylinder (R : ℕ) (b : RootedCountableClass) :
    Set LocallyFiniteRootedClass :=
  {x : LocallyFiniteRootedClass | x.val.ballClass R = b}

/-- Unfolding lemma for `LocallyFiniteRootedClass.ballCylinder`. -/
theorem LocallyFiniteRootedClass.ballCylinder_def (R : ℕ) (b : RootedCountableClass) :
    LocallyFiniteRootedClass.ballCylinder R b =
      {x : LocallyFiniteRootedClass | x.val.ballClass R = b} := rfl

/-- Membership characterization for `LocallyFiniteRootedClass.ballCylinder`. -/
@[simp, grind =] theorem LocallyFiniteRootedClass.mem_ballCylinder {R : ℕ}
    {b : RootedCountableClass} {x : LocallyFiniteRootedClass} :
    x ∈ LocallyFiniteRootedClass.ballCylinder R b ↔ x.val.ballClass R = b := Iff.rfl

/-- Every radius-`R` cylinder set in `LocallyFiniteRootedClass` is open. -/
theorem isOpen_ballCylinder (R : ℕ) (b : RootedCountableClass) :
    IsOpen (LocallyFiniteRootedClass.ballCylinder R b) :=
  (isOpen_eq_ballClass b R).preimage continuous_subtypeVal

/-- Every radius-`R` cylinder set in `LocallyFiniteRootedClass` is closed. -/
theorem isClosed_ballCylinder (R : ℕ) (b : RootedCountableClass) :
    IsClosed (LocallyFiniteRootedClass.ballCylinder R b) :=
  (isClosed_eq_ballClass b R).preimage continuous_subtypeVal

/-- Every radius-`R` cylinder set in `LocallyFiniteRootedClass` is clopen. -/
theorem isClopen_ballCylinder (R : ℕ) (b : RootedCountableClass) :
    IsClopen (LocallyFiniteRootedClass.ballCylinder R b) :=
  ⟨isClosed_ballCylinder R b, isOpen_ballCylinder R b⟩

/-- Every radius-`R` cylinder set in `LocallyFiniteRootedClass` is Borel measurable. -/
theorem measurableSet_ballCylinder (R : ℕ) (b : RootedCountableClass) :
    MeasurableSet (LocallyFiniteRootedClass.ballCylinder R b) :=
  (isOpen_ballCylinder R b).measurableSet

/-- The closed `R`-ball map `x ↦ x.1.ballClass R` on `LocallyFiniteRootedClass` is locally
constant. -/
theorem isLocallyConstant_ballClass (R : ℕ) :
    IsLocallyConstant (fun x : LocallyFiniteRootedClass ↦ x.val.ballClass R) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr fun b ↦ isOpen_ballCylinder R b

/-- The root degree `LocallyFiniteRootedClass.rootDegree` is locally constant on
`LocallyFiniteRootedClass`. -/
theorem isLocallyConstant_rootDegree :
    IsLocallyConstant LocallyFiniteRootedClass.rootDegree :=
  IsLocallyConstant.iff_isOpen_fiber.mpr fun d ↦
    isOpen_iff_mem_nhds.mpr fun x (hx : x.rootDegree = d) ↦
      Filter.mem_of_superset ((isOpen_ballCylinder 1 (x.val.ballClass 1)).mem_nhds rfl)
        fun y (hy : y.val.ballClass 1 = x.val.ballClass 1) ↦
          (LocallyFiniteRootedClass.rootDegree_eq_of_ballClass_one_eq hy).trans hx

/-- The closed `R`-ball cardinality `LocallyFiniteRootedClass.ballCard R` is locally constant on
`LocallyFiniteRootedClass`. -/
theorem isLocallyConstant_ballCard (R : ℕ) :
    IsLocallyConstant (LocallyFiniteRootedClass.ballCard R) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr fun d ↦
    isOpen_iff_mem_nhds.mpr fun x (hx : x.ballCard R = d) ↦
      Filter.mem_of_superset ((isOpen_ballCylinder R (x.val.ballClass R)).mem_nhds rfl)
        fun y (hy : y.val.ballClass R = x.val.ballClass R) ↦
          (LocallyFiniteRootedClass.ballCard_eq_of_ballClass_eq hy).trans hx

/-- The root degree is continuous on `LocallyFiniteRootedClass`. -/
theorem continuous_rootDegree : Continuous LocallyFiniteRootedClass.rootDegree :=
  isLocallyConstant_rootDegree.continuous

/-- The closed `R`-ball cardinality is continuous on `LocallyFiniteRootedClass`. -/
theorem continuous_ballCard (R : ℕ) : Continuous (LocallyFiniteRootedClass.ballCard R) :=
  (isLocallyConstant_ballCard R).continuous

/-- The root degree is Borel measurable on `LocallyFiniteRootedClass`. -/
theorem measurable_rootDegree : Measurable LocallyFiniteRootedClass.rootDegree :=
  continuous_rootDegree.measurable

/-- The closed `R`-ball cardinality is Borel measurable on `LocallyFiniteRootedClass`. -/
theorem measurable_ballCard (R : ℕ) : Measurable (LocallyFiniteRootedClass.ballCard R) :=
  (continuous_ballCard R).measurable

/-- The locus of infinite locally finite rooted isomorphism classes, characterized by having
arbitrarily large finite closed `R`-balls around the root. -/
def InfiniteLocallyFiniteRootedClass : Set LocallyFiniteRootedClass :=
  {x : LocallyFiniteRootedClass | ∀ k : ℕ, ∃ R : ℕ, k ≤ x.ballCard R}

/-- Unfolding lemma for `SimpleGraph.InfiniteLocallyFiniteRootedClass`. -/
theorem infiniteLocallyFiniteRootedClass_def :
    InfiniteLocallyFiniteRootedClass =
      {x : LocallyFiniteRootedClass | ∀ k : ℕ, ∃ R : ℕ, k ≤ x.ballCard R} := rfl

/-- Membership characterization for `SimpleGraph.InfiniteLocallyFiniteRootedClass`. -/
@[simp, grind =] theorem mem_infiniteLocallyFiniteRootedClass {x : LocallyFiniteRootedClass} :
    x ∈ InfiniteLocallyFiniteRootedClass ↔ ∀ k : ℕ, ∃ R : ℕ, k ≤ x.ballCard R := Iff.rfl

/-- A locally finite rooted isomorphism class belongs to `InfiniteLocallyFiniteRootedClass` if and
only if its representatives have infinitely many vertices. -/
theorem mem_infiniteLocallyFiniteRootedClass_iff_infinite (x : LocallyFiniteRootedClass) :
    x ∈ InfiniteLocallyFiniteRootedClass ↔
      ∀ g : RootedCountableGraph, RootedCountableClass.mk g = x.val → g.verts.Infinite := by
  rcases x with ⟨c, hc⟩
  obtain ⟨g₀, rfl⟩ := RootedCountableClass.exists_rep c
  have hg₀ : g₀.graph.IsLocallyFinite := hc
  refine ⟨fun hinf g hmk ↦ ?_, fun hall k ↦ ?_⟩
  · rw [RootedCountableClass.mk_eq_iff] at hmk
    obtain ⟨e⟩ := hmk
    have hverts : g₀.verts.Infinite ↔ g.verts.Infinite := by
      rw [← Set.infinite_coe_iff, ← Set.infinite_coe_iff]
      exact e.toIso.toEquiv.infinite_iff.symm
    refine hverts.mp ?_
    by_contra hnot
    have hfin : g₀.verts.Finite := Set.not_infinite.mp hnot
    obtain ⟨R, hR⟩ := hinf ((Set.univ : Set g₀.verts).ncard + 1)
    dsimp [LocallyFiniteRootedClass.ballCard] at hR
    have _ : Finite g₀.verts := hfin.to_subtype
    have hle : (g₀.graph.closedBallSet g₀.root R).ncard ≤ (Set.univ : Set g₀.verts).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    omega
  · have hinf : (Set.univ : Set g₀.verts).Infinite :=
      Set.infinite_univ_iff.mpr (hall g₀ rfl).to_subtype
    obtain ⟨S, -, hScard⟩ := hinf.exists_subset_ncard_eq k
    have hSfin : S.Finite := hScard.1
    let R := hSfin.toFinset.sup fun u ↦ g₀.graph.dist g₀.root u
    refine ⟨R, ?_⟩
    dsimp [LocallyFiniteRootedClass.ballCard]
    have hsub : S ⊆ g₀.graph.closedBallSet g₀.root R := by
      intro u hu
      rw [mem_closedBallSet, ← (g₀.connected g₀.root u).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun w ↦ g₀.graph.dist g₀.root w)
        (hSfin.mem_toFinset.mpr hu))
    exact hScard.2 ▸ Set.ncard_le_ncard hsub (hg₀.finite_closedBallSet g₀.root R)

/-- `InfiniteLocallyFiniteRootedClass` is a `Gδ` subset of `LocallyFiniteRootedClass`. -/
theorem isGδ_infiniteLocallyFiniteRootedClass :
    IsGδ InfiniteLocallyFiniteRootedClass := by
  have heq : InfiniteLocallyFiniteRootedClass =
      ⋂ k : ℕ, ⋃ R : ℕ, {x : LocallyFiniteRootedClass | k ≤ x.ballCard R} := by
    ext x; simp
  rw [heq]
  refine IsGδ.iInter_of_isOpen fun k ↦ isOpen_iUnion fun R ↦ ?_
  exact (continuous_ballCard R).isOpen_preimage (Set.Ici k) (isOpen_discrete _)

/-- `InfiniteLocallyFiniteRootedClass` is a Borel measurable subset of
`LocallyFiniteRootedClass`. -/
theorem measurableSet_infiniteLocallyFiniteRootedClass :
    MeasurableSet InfiniteLocallyFiniteRootedClass :=
  isGδ_infiniteLocallyFiniteRootedClass.measurableSet

end BorelAndCylinders

/-! ### Component Rooted Classes, Empirical Root Measures, and Local Weak Convergence -/

section LocalWeakConvergence

private lemma walk_mem_connectedComponentSupp {V : Type*} {G : SimpleGraph V} {v u : V}
    (p : G.Walk v u) : ∀ w ∈ p.support, w ∈ (G.connectedComponentMk v).supp := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact ConnectedComponent.connectedComponentMk_mem
  | @cons a b c hadj q ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwq
    · exact ConnectedComponent.connectedComponentMk_mem
    · have hcomp : G.connectedComponentMk a = G.connectedComponentMk b :=
        ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      rw [hcomp]
      exact ih w hwq

private lemma exists_connectedComponent_walk_of_walk {V : Type*} {G : SimpleGraph V} {v u : V}
    (p : G.Walk v u) :
    ∃ p' : (G.connectedComponentMk v).toSimpleGraph.Walk
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
        ⟨u, walk_mem_connectedComponentSupp p u (p.end_mem_support)⟩,
      p'.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b c hadj q ih =>
    have hcomp : G.connectedComponentMk a = G.connectedComponentMk b :=
      ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    obtain ⟨q', hq'⟩ := ih
    let e : (G.connectedComponentMk b).toSimpleGraph ≃g (G.connectedComponentMk a).toSimpleGraph :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.val, (ConnectedComponent.mem_supp_iff _ _).mpr
              (((ConnectedComponent.mem_supp_iff _ _).mp x.property).trans hcomp.symm)⟩
            invFun := fun x ↦ ⟨x.val, (ConnectedComponent.mem_supp_iff _ _).mpr
              (((ConnectedComponent.mem_supp_iff _ _).mp x.property).trans hcomp)⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    refine ⟨Walk.cons (show (G.connectedComponentMk a).toSimpleGraph.Adj
        ⟨a, ConnectedComponent.connectedComponentMk_mem⟩
        ⟨b, (ConnectedComponent.mem_supp_iff _ _).mpr hcomp.symm⟩ from hadj)
      (q'.map e.toHom), ?_⟩
    simp [hq']

private def componentClosedBallPointedIso {V : Type*} (G : SimpleGraph V) (v : V) (R : ℕ) :
    PointedIso
      ((G.connectedComponentMk v).toSimpleGraph.closedBallGraph
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ R)
      ((G.connectedComponentMk v).toSimpleGraph.closedBallRoot
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ R)
      (G.closedBallGraph v R) (G.closedBallRoot v R) :=
  let C := G.connectedComponentMk v
  let v₀ : C := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  { toIso :=
      { toEquiv :=
          { toFun := fun u ↦ ⟨u.val.val,
              (C.toSimpleGraph_hom.edist_le v₀ u.val).trans u.property⟩
            invFun := fun u ↦
              have hreach : G.Reachable v u.val :=
                reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) u.property)
              have huC : u.val ∈ C.supp := ConnectedComponent.mem_supp_iff C u.val |>.mpr
                (ConnectedComponent.sound hreach).symm
              ⟨⟨u.val, huC⟩, by
                rw [mem_closedBallSet]
                obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
                  (ne_top_of_le_ne_top (ENat.natCast_ne_top R) u.property)
                obtain ⟨p', hlen⟩ := exists_connectedComponent_walk_of_walk p
                calc C.toSimpleGraph.edist v₀ ⟨u.val, huC⟩
                    ≤ p'.length := p'.edist_le
                  _ = G.edist v u.val := by rw [hlen, hp]
                  _ ≤ R := u.property⟩
            left_inv := fun u ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun u ↦ Subtype.ext rfl }
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    map_root' := Subtype.ext rfl }

/-- The locally finite rooted isomorphism class of the connected component of `v` in a locally
finite simple graph `G`. -/
noncomputable def componentRootedClass {V : Type*} (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    (v : V) : LocallyFiniteRootedClass :=
  let C := G.connectedComponentMk v
  have hconn : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  have hlf : C.toSimpleGraph.IsLocallyFinite := hG.induce C.supp
  have _ : Countable C := hconn.countable_of_isLocallyFinite hlf
  let v₀ : C := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  let g := RootedCountableGraph.ofCountable C.toSimpleGraph hconn v₀
  let iso := RootedCountableGraph.ofCountablePointedIso C.toSimpleGraph hconn v₀
  ⟨RootedCountableClass.mk g,
    (RootedCountableClass.isLocallyFinite_mk g).mpr (iso.toIso.isLocallyFinite_iff.mp hlf)⟩

/-- When `G` is already connected, `componentRootedClass G hG v` coincides with the rooted class
of `(G, v)`. -/
theorem componentRootedClass_eq_of_connected {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) (hG : G.IsLocallyFinite) (v : V) :
    (componentRootedClass G hG v).val =
      RootedCountableClass.mk (RootedCountableGraph.ofCountable G hconn v) := by
  let C := G.connectedComponentMk v
  let v₀ : C := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  let e : C.toSimpleGraph ≃g G :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun u ↦ ⟨u, (ConnectedComponent.mem_supp_iff C u).mpr
            (ConnectedComponent.sound (hconn v u)).symm⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hp : PointedIso C.toSimpleGraph v₀ G v := ⟨e, rfl⟩
  rw [componentRootedClass, RootedCountableClass.mk_eq_iff]
  exact ⟨(RootedCountableGraph.ofCountablePointedIso C.toSimpleGraph
    C.connected_toSimpleGraph v₀).symm.trans
    (hp.trans (RootedCountableGraph.ofCountablePointedIso G hconn v))⟩

/-- Two vertices in locally finite graphs have equal closed `R`-ball classes in
`componentRootedClass` if and only if their closed `R`-ball graphs are pointed-isomorphic. -/
theorem componentRootedClass_ballClass_eq_iff {V W : Type*} (G₁ : SimpleGraph V)
    (hG₁ : G₁.IsLocallyFinite) (v₁ : V) (G₂ : SimpleGraph W) (hG₂ : G₂.IsLocallyFinite) (v₂ : W)
    (R : ℕ) :
    (componentRootedClass G₁ hG₁ v₁).val.ballClass R =
        (componentRootedClass G₂ hG₂ v₂).val.ballClass R ↔
      IsPointedIso (G₁.closedBallGraph v₁ R) (G₁.closedBallRoot v₁ R)
        (G₂.closedBallGraph v₂ R) (G₂.closedBallRoot v₂ R) := by
  let C₁ := G₁.connectedComponentMk v₁
  let C₂ := G₂.connectedComponentMk v₂
  have hc₁ : C₁.toSimpleGraph.Connected := C₁.connected_toSimpleGraph
  have hc₂ : C₂.toSimpleGraph.Connected := C₂.connected_toSimpleGraph
  have _ : Countable C₁ := hc₁.countable_of_isLocallyFinite (hG₁.induce C₁.supp)
  have _ : Countable C₂ := hc₂.countable_of_isLocallyFinite (hG₂.induce C₂.supp)
  let v₁₀ : C₁ := ⟨v₁, ConnectedComponent.connectedComponentMk_mem⟩
  let v₂₀ : C₂ := ⟨v₂, ConnectedComponent.connectedComponentMk_mem⟩
  let g₁ := RootedCountableGraph.ofCountable C₁.toSimpleGraph hc₁ v₁₀
  let g₂ := RootedCountableGraph.ofCountable C₂.toSimpleGraph hc₂ v₂₀
  let φ₁ := ((g₁.closedBallPointedIso R).trans
    ((RootedCountableGraph.ofCountablePointedIso C₁.toSimpleGraph hc₁ v₁₀).symm.restrictClosedBall
      R)).trans
    (componentClosedBallPointedIso G₁ v₁ R)
  let φ₂ := ((g₂.closedBallPointedIso R).trans
    ((RootedCountableGraph.ofCountablePointedIso C₂.toSimpleGraph hc₂ v₂₀).symm.restrictClosedBall
      R)).trans
    (componentClosedBallPointedIso G₂ v₂ R)
  change (RootedCountableClass.mk g₁).ballClass R =
    (RootedCountableClass.mk g₂).ballClass R ↔ _
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
    RootedCountableClass.mk_eq_iff]
  refine ⟨fun h ↦ h.elim fun e ↦ ⟨φ₁.symm.trans (e.trans φ₂)⟩,
    fun h ↦ h.elim fun e ↦ ⟨φ₁.trans (e.trans φ₂.symm)⟩⟩

/-- If `(G₁, v₁)` and `(G₂, v₂)` have pointed-isomorphic closed `R`-balls, then their component
rooted classes agree at radius `R`. -/
theorem ballClass_componentRootedClass {V W : Type*} (G₁ : SimpleGraph V)
    (hG₁ : G₁.IsLocallyFinite) (v₁ : V) (G₂ : SimpleGraph W) (hG₂ : G₂.IsLocallyFinite) (v₂ : W)
    (R : ℕ)
    (h : IsPointedIso (G₁.closedBallGraph v₁ R) (G₁.closedBallRoot v₁ R)
      (G₂.closedBallGraph v₂ R) (G₂.closedBallRoot v₂ R)) :
    (componentRootedClass G₁ hG₁ v₁).val.ballClass R =
      (componentRootedClass G₂ hG₂ v₂).val.ballClass R :=
  (componentRootedClass_ballClass_eq_iff G₁ hG₁ v₁ G₂ hG₂ v₂ R).mpr h

/-- The empirical root measure `|V|⁻¹ ∑_{v ∈ V} δ_{ρ_G(v)}` of a finite simple graph `G`
on `LocallyFiniteRootedClass`. -/
noncomputable def empiricalRootMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Measure LocallyFiniteRootedClass :=
  (Fintype.card V : ℝ≥0∞)⁻¹ •
    ∑ v : V, Measure.dirac (componentRootedClass G (IsLocallyFinite.of_finite G) v)

/-- The empirical root measure of any nonempty finite simple graph is a probability measure. -/
instance isProbabilityMeasure_empiricalRootMeasure {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : IsProbabilityMeasure (empiricalRootMeasure G) where
  measure_univ := by
    have hcard : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [empiricalRootMeasure, ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)]

/-- The empirical root measure packaged as a `MeasureTheory.ProbabilityMeasure` on
`LocallyFiniteRootedClass`. -/
noncomputable def empiricalRootProbabilityMeasure {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass :=
  ⟨empiricalRootMeasure G, isProbabilityMeasure_empiricalRootMeasure G⟩

/-- Evaluation of `empiricalRootMeasure G` on a Borel measurable set `A`. -/
theorem empiricalRootMeasure_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    {A : Set LocallyFiniteRootedClass}
    [DecidablePred fun v : V ↦ componentRootedClass G (IsLocallyFinite.of_finite G) v ∈ A]
    (hA : MeasurableSet A) :
    empiricalRootMeasure G A =
      ((Finset.univ.filter fun v : V ↦
        componentRootedClass G (IsLocallyFinite.of_finite G) v ∈ A).card : ℝ≥0∞) /
        (Fintype.card V : ℝ≥0∞) := by
  classical
  have hsum : ∀ s : Finset V,
      (∑ v ∈ s, Measure.dirac (componentRootedClass G (IsLocallyFinite.of_finite G) v)) A =
      ((s.filter fun v : V ↦
        componentRootedClass G (IsLocallyFinite.of_finite G) v ∈ A).card : ℝ≥0∞) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ hA, ih, Finset.filter_insert]
      by_cases hmem : componentRootedClass G (IsLocallyFinite.of_finite G) a ∈ A
      · have hnot : a ∉ s.filter (fun v : V ↦
            componentRootedClass G (IsLocallyFinite.of_finite G) v ∈ A) := by simp [ha]
        simp [hmem, Finset.card_insert_of_notMem hnot, add_comm]
      · simp [hmem]
  have huniv := hsum Finset.univ
  convert congrArg (fun x : ℝ≥0∞ ↦ ((Fintype.card V : ℝ≥0∞)⁻¹) * x) huniv using 1
  · simp [empiricalRootMeasure, smul_eq_mul]
  · rw [div_eq_mul_inv, mul_comm]

/-- Real-valued evaluation of `empiricalRootMeasure G` on a Borel measurable set `A`. -/
theorem empiricalRootMeasure_real_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    {A : Set LocallyFiniteRootedClass}
    [DecidablePred fun v : V ↦ componentRootedClass G (IsLocallyFinite.of_finite G) v ∈ A]
    (hA : MeasurableSet A) :
    (empiricalRootMeasure G).real A =
      ((Finset.univ.filter fun v : V ↦
        componentRootedClass G (IsLocallyFinite.of_finite G) v ∈ A).card : ℝ) /
        (Fintype.card V : ℝ) := by
  rw [Measure.real, empiricalRootMeasure_apply G hA, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Expectation of any real-valued function under `empiricalRootMeasure G`. -/
theorem integral_empiricalRootMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : LocallyFiniteRootedClass → ℝ) :
    ∫ x, f x ∂empiricalRootMeasure G =
      (∑ v : V, f (componentRootedClass G (IsLocallyFinite.of_finite G) v)) /
        (Fintype.card V : ℝ) := by
  classical
  have hint : ∀ s : Finset V,
      Integrable f (∑ v ∈ s,
        Measure.dirac (componentRootedClass G (IsLocallyFinite.of_finite G) v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (integrable_dirac (by simp)).add_measure ih
  have hsum : ∀ s : Finset V,
      ∫ x, f x ∂(∑ v ∈ s,
        Measure.dirac (componentRootedClass G (IsLocallyFinite.of_finite G) v)) =
      ∑ v ∈ s, f (componentRootedClass G (IsLocallyFinite.of_finite G) v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (integrable_dirac (by simp)) (hint s), integral_dirac, ih]
  rw [empiricalRootMeasure, integral_smul_measure, hsum Finset.univ,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- A function `f : LocallyFiniteRootedClass → Y` is an `R`-local observable if `f x` depends only
on the closed `R`-ball isomorphism class `x.1.ballClass R`. -/
def IsLocalObservable {Y : Type*} (R : ℕ) (f : LocallyFiniteRootedClass → Y) : Prop :=
  ∀ x y : LocallyFiniteRootedClass, x.val.ballClass R = y.val.ballClass R → f x = f y

/-- Unfolding lemma for `SimpleGraph.IsLocalObservable`. -/
theorem isLocalObservable_def {Y : Type*} (R : ℕ) (f : LocallyFiniteRootedClass → Y) :
    IsLocalObservable R f =
      ∀ x y : LocallyFiniteRootedClass, x.val.ballClass R = y.val.ballClass R → f x = f y := rfl

/-- Characterization of `SimpleGraph.IsLocalObservable`. -/
@[simp, grind =] theorem isLocalObservable_iff {Y : Type*} {R : ℕ}
    {f : LocallyFiniteRootedClass → Y} :
    IsLocalObservable R f ↔
      ∀ x y : LocallyFiniteRootedClass, x.val.ballClass R = y.val.ballClass R → f x = f y := Iff.rfl

/-- Every `R`-local observable is locally constant on `LocallyFiniteRootedClass`. -/
theorem IsLocalObservable.isLocallyConstant {Y : Type*} {R : ℕ}
    {f : LocallyFiniteRootedClass → Y} (hf : IsLocalObservable R f) :
    IsLocallyConstant f :=
  IsLocallyConstant.iff_isOpen_fiber.mpr fun d ↦
    isOpen_iff_mem_nhds.mpr fun x (hx : f x = d) ↦
      Filter.mem_of_superset ((isOpen_ballCylinder R (x.val.ballClass R)).mem_nhds rfl)
        fun y (hy : y.val.ballClass R = x.val.ballClass R) ↦ (hf y x hy).trans hx

/-- Every `R`-local observable into a topological space is continuous. -/
theorem IsLocalObservable.continuous {Y : Type*} [TopologicalSpace Y] {R : ℕ}
    {f : LocallyFiniteRootedClass → Y} (hf : IsLocalObservable R f) :
    Continuous f :=
  hf.isLocallyConstant.continuous

/-- Every `R`-local observable into any measurable space is measurable. -/
theorem IsLocalObservable.measurable {Y : Type*} [MeasurableSpace Y] {R : ℕ}
    {f : LocallyFiniteRootedClass → Y} (hf : IsLocalObservable R f) :
    Measurable f := by
  intro s _
  let B : Set RootedCountableClass :=
    (fun x : LocallyFiniteRootedClass ↦ x.val.ballClass R) '' (f ⁻¹' s)
  have hB : B.Countable := by
    refine countable_finite_rootedCountableClass.mono ?_
    rintro b ⟨x, -, rfl⟩
    exact RootedCountableClass.ballClass_finite_rep x.property R
  have hpre : f ⁻¹' s = ⋃ b ∈ B, LocallyFiniteRootedClass.ballCylinder R b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, LocallyFiniteRootedClass.mem_ballCylinder,
      exists_prop, B, Set.mem_image]
    refine ⟨fun hx ↦ ⟨x.val.ballClass R, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    rwa [hf x y hxy]
  rw [hpre]
  exact MeasurableSet.biUnion hB fun b _ ↦ measurableSet_ballCylinder R b

/-- Benjamini–Schramm local weak convergence: a sequence of nonempty finite simple graphs `G n`
converges locally weakly to a Borel probability measure `μ` on `LocallyFiniteRootedClass` if the
empirical root probability measures `empiricalRootProbabilityMeasure (G n)` converge weakly
to `μ`. -/
def TendstoLocallyWeakly {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n))
    (μ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass) : Prop :=
  Filter.Tendsto (fun n ↦ empiricalRootProbabilityMeasure (G n)) Filter.atTop (nhds μ)

/-- Unfolding lemma for `SimpleGraph.TendstoLocallyWeakly`. -/
theorem tendstoLocallyWeakly_def {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n))
    (μ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass) :
    TendstoLocallyWeakly G μ =
      Filter.Tendsto (fun n ↦ empiricalRootProbabilityMeasure (G n)) Filter.atTop (nhds μ) := rfl

/-- Characterization of Benjamini–Schramm local weak convergence via bounded continuous test
functions (`MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`). -/
theorem tendstoLocallyWeakly_iff_forall_integral_tendsto {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] (G : ∀ n, SimpleGraph (V n))
    (μ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass) :
    TendstoLocallyWeakly G μ ↔
      ∀ f : LocallyFiniteRootedClass →ᵇ ℝ,
        Filter.Tendsto (fun n ↦ ∫ x, f x ∂empiricalRootMeasure (G n)) Filter.atTop
          (nhds (∫ x, f x ∂(μ : Measure LocallyFiniteRootedClass))) :=
  MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

/-- If `G n` converges locally weakly to `μ`, then for every bounded `R`-local observable `f`,
the empirical expectations `∫ x, f x ∂empiricalRootMeasure (G n)` converge to `∫ x, f x ∂μ`. -/
theorem TendstoLocallyWeakly.tendsto_integral_of_isLocalObservable {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)] {G : ∀ n, SimpleGraph (V n)}
    {μ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass}
    (h : TendstoLocallyWeakly G μ) {R : ℕ} {f : LocallyFiniteRootedClass → ℝ}
    (hloc : IsLocalObservable R f) {C : ℝ} (hbdd : ∀ x : LocallyFiniteRootedClass, ‖f x‖ ≤ C) :
    Filter.Tendsto (fun n ↦ ∫ x, f x ∂empiricalRootMeasure (G n)) Filter.atTop
      (nhds (∫ x, f x ∂(μ : Measure LocallyFiniteRootedClass))) := by
  let fb : LocallyFiniteRootedClass →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hloc.continuous C hbdd
  exact (tendstoLocallyWeakly_iff_forall_integral_tendsto G μ).mp h fb

/-- If `G n` converges locally weakly to `μ`, then the empirical probability of every radius-`R`
ball cylinder `ballCylinder R b` converges to `μ (ballCylinder R b)`. -/
theorem TendstoLocallyWeakly.tendsto_measureReal_ballCylinder {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)] {G : ∀ n, SimpleGraph (V n)}
    {μ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass}
    (h : TendstoLocallyWeakly G μ) (R : ℕ) (b : RootedCountableClass) :
    Filter.Tendsto
      (fun n ↦ (empiricalRootMeasure (G n)).real (LocallyFiniteRootedClass.ballCylinder R b))
      Filter.atTop
      (nhds ((μ : Measure LocallyFiniteRootedClass).real
        (LocallyFiniteRootedClass.ballCylinder R b))) := by
  have hclopen : IsClopen (LocallyFiniteRootedClass.ballCylinder R b) := isClopen_ballCylinder R b
  have ht := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hclopen
  have hreal := NNReal.tendsto_coe.mpr ht
  rw [MeasureTheory.ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact hreal

private def ballCylinderSystem : Set (Set LocallyFiniteRootedClass) :=
  {A : Set LocallyFiniteRootedClass |
    ∃ (R : ℕ) (b : RootedCountableClass), A = LocallyFiniteRootedClass.ballCylinder R b}

private lemma isPiSystem_ballCylinderSystem : IsPiSystem ballCylinderSystem := by
  rintro A₁ ⟨R₁, b₁, rfl⟩ A₂ ⟨R₂, b₂, rfl⟩ ⟨x, hx₁, hx₂⟩
  refine ⟨max R₁ R₂, x.val.ballClass (max R₁ R₂), ?_⟩
  ext y
  simp only [Set.mem_inter_iff, LocallyFiniteRootedClass.mem_ballCylinder] at hx₁ hx₂ ⊢
  refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, fun hy ↦ ⟨?_, ?_⟩⟩
  · have hx_eq : x.val.ballClass (max R₁ R₂) = y.val.ballClass (max R₁ R₂) := by
      rcases le_total R₁ R₂ with h12 | h21
      · rw [max_eq_right h12, hx₂, hy₂]
      · rw [max_eq_left h21, hx₁, hy₁]
    exact hx_eq.symm
  · calc y.val.ballClass R₁
        = (y.val.ballClass (max R₁ R₂)).ballClass R₁ :=
            (RootedCountableClass.ballClass_ballClass y.val (le_max_left R₁ R₂)).symm
      _ = (x.val.ballClass (max R₁ R₂)).ballClass R₁ := by rw [hy]
      _ = x.val.ballClass R₁ := RootedCountableClass.ballClass_ballClass x.val (le_max_left R₁ R₂)
      _ = b₁ := hx₁
  · calc y.val.ballClass R₂
        = (y.val.ballClass (max R₁ R₂)).ballClass R₂ :=
            (RootedCountableClass.ballClass_ballClass y.val (le_max_right R₁ R₂)).symm
      _ = (x.val.ballClass (max R₁ R₂)).ballClass R₂ := by rw [hy]
      _ = x.val.ballClass R₂ := RootedCountableClass.ballClass_ballClass x.val (le_max_right R₁ R₂)
      _ = b₂ := hx₂

/-- Clopen-cylinder Portmanteau characterization of weak convergence on
`LocallyFiniteRootedClass`: a sequence of Borel probability measures `μs n` converges weakly to `μ`
if and only if `μs n (ballCylinder R b) → μ (ballCylinder R b)` for every `R` and `b`. -/
theorem tendsto_probabilityMeasure_iff_forall_ballCylinder
    {μs : ℕ → MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass}
    {μ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass} :
    Filter.Tendsto μs Filter.atTop (nhds μ) ↔
      ∀ (R : ℕ) (b : RootedCountableClass),
        Filter.Tendsto (fun n ↦ μs n (LocallyFiniteRootedClass.ballCylinder R b))
          Filter.atTop (nhds (μ (LocallyFiniteRootedClass.ballCylinder R b))) := by
  refine ⟨fun h R b ↦
    MeasureTheory.ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h
      (isClopen_ballCylinder R b), fun hcyl ↦ ?_⟩
  refine isPiSystem_ballCylinderSystem.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨R, b, rfl⟩
    exact measurableSet_ballCylinder R b
  · intro u hu x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu x hx
    obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹
    have hexp : Real.exp (-(r : ℝ)) < ε := by
      rw [Real.exp_neg]
      have h1 : ε⁻¹ < Real.exp (r : ℝ) := hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)])
      simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos (r : ℝ)) (inv_pos.mpr hε)).mpr h1
    refine ⟨LocallyFiniteRootedClass.ballCylinder r
        (x.val.ballClass r), ⟨r, x.val.ballClass r, rfl⟩,
      (isOpen_ballCylinder r (x.val.ballClass r)).mem_nhds rfl, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball]
    exact (localDist_le_exp_neg_iff.mpr hy).trans_lt hexp
  · rintro _ ⟨R, b, rfl⟩
    exact hcyl R b

/-- Clopen-cylinder Portmanteau characterization of Benjamini–Schramm local weak convergence:
`G n` converges locally weakly to `μ` if and only if for every radius `R` and every finite rooted
class `b`, the proportion of vertices of `G n` whose closed `R`-ball lies in `b` converges to
`μ (ballCylinder R b)`. -/
theorem tendstoLocallyWeakly_iff_forall_ballCylinder {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] (G : ∀ n, SimpleGraph (V n))
    (μ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass) :
    TendstoLocallyWeakly G μ ↔
      ∀ (R : ℕ) (b : RootedCountableClass),
        Filter.Tendsto
          (fun n ↦ empiricalRootProbabilityMeasure (G n)
            (LocallyFiniteRootedClass.ballCylinder R b))
          Filter.atTop (nhds (μ (LocallyFiniteRootedClass.ballCylinder R b))) :=
  tendsto_probabilityMeasure_iff_forall_ballCylinder

end LocalWeakConvergence

/-! ### Nontrivial Witnesses: Cycle Graphs Converging to `ℤ` -/

section Witnesses

/-- The bi-infinite line graph on `ℤ`, joining integers at distance `1`. -/
def zLineGraph : SimpleGraph ℤ where
  Adj a b := Int.natAbs (a - b) = 1
  symm := ⟨fun _ _ h ↦ by rwa [← Int.natAbs_neg, neg_sub]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Connectivity of `zLineGraph`. -/
theorem zLineGraph_connected : zLineGraph.Connected := by
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨0⟩ }
  suffices h : ∀ (n : ℕ) (m : ℤ), zLineGraph.Reachable m (m + n) by
    rcases le_total a b with hab | hba
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
      exact (show b = a + n by omega) ▸ h n a
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hba)
      exact (show a = b + n by omega) ▸ (h n b).symm
  intro n
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    refine (ih m).trans (Adj.reachable ?_)
    change Int.natAbs ((m + n) - (m + (n + 1 : ℕ))) = 1
    rw [show (m + n : ℤ) - (m + (n + 1 : ℕ)) = -1 by push_cast; ring]
    rfl

/-- Local finiteness of `zLineGraph`. -/
theorem zLineGraph_isLocallyFinite : zLineGraph.IsLocallyFinite := fun m ↦
  ((Set.finite_singleton (m - 1)).insert (m + 1)).subset fun n hn ↦ by
    rcases Int.natAbs_eq_iff.mp hn with h | h
    · right; change n = m - 1; omega
    · left; omega

/-- The bi-infinite line graph on `ℤ` rooted at `0` as a `LocallyFiniteRootedClass`. -/
noncomputable def zLineRootedClass : LocallyFiniteRootedClass :=
  ⟨RootedCountableClass.mk
      (RootedCountableGraph.ofCountable zLineGraph zLineGraph_connected 0),
    (RootedCountableClass.isLocallyFinite_mk _).mpr
      ((RootedCountableGraph.ofCountablePointedIso zLineGraph zLineGraph_connected
        0).toIso.isLocallyFinite_iff.mp zLineGraph_isLocallyFinite)⟩

/-- Finite cycle graph on `Fin (n + 3)`. -/
def finCycleGraph (n : ℕ) : SimpleGraph (Fin (n + 3)) where
  Adj i j := (i.val + 1) % (n + 3) = j.val ∨ (j.val + 1) % (n + 3) = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    have hi := i.isLt
    rcases h with h | h
    · by_cases hi1 : i.val + 1 < n + 3
      · rw [Nat.mod_eq_of_lt hi1] at h; omega
      · have hi2 : i.val = n + 2 := by omega
        rw [hi2, show (n + 2 + 1) % (n + 3) = 0 by simp] at h; omega
    · by_cases hi1 : i.val + 1 < n + 3
      · rw [Nat.mod_eq_of_lt hi1] at h; omega
      · have hi2 : i.val = n + 2 := by omega
        rw [hi2, show (n + 2 + 1) % (n + 3) = 0 by simp] at h; omega⟩

private def cycleShiftPointedIso (n : ℕ) (v : Fin (n + 3)) :
    PointedIso (finCycleGraph n) 0 (finCycleGraph n) v where
  toIso :=
    { toEquiv :=
        { toFun := fun i ↦ ⟨(i.val + v.val) % (n + 3), Nat.mod_lt _ (by omega)⟩
          invFun := fun j ↦ ⟨(j.val + (n + 3 - v.val)) % (n + 3), Nat.mod_lt _ (by omega)⟩
          left_inv := fun i ↦ Fin.ext (by
            have hi := i.isLt; have hv := v.isLt
            calc ((i.val + v.val) % (n + 3) + (n + 3 - v.val)) % (n + 3)
                = (i.val + v.val + (n + 3 - v.val)) % (n + 3) := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (i.val + (n + 3)) % (n + 3) := by congr 1; omega
              _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi])
          right_inv := fun j ↦ Fin.ext (by
            have hj := j.isLt; have hv := v.isLt
            calc ((j.val + (n + 3 - v.val)) % (n + 3) + v.val) % (n + 3)
                = (j.val + (n + 3 - v.val) + v.val) % (n + 3) := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (j.val + (n + 3)) % (n + 3) := by congr 1; omega
              _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]) }
      map_rel_iff' := fun {a b} ↦ by
        have ha := a.isLt; have hb := b.isLt; have hv := v.isLt
        change (((a.val + v.val) % (n + 3) + 1) % (n + 3) = (b.val + v.val) % (n + 3) ∨
            ((b.val + v.val) % (n + 3) + 1) % (n + 3) = (a.val + v.val) % (n + 3)) ↔
          ((a.val + 1) % (n + 3) = b.val ∨ (b.val + 1) % (n + 3) = a.val)
        have hstep : ∀ x y : ℕ, x < n + 3 → y < n + 3 →
            (((x + v.val) % (n + 3) + 1) % (n + 3) = (y + v.val) % (n + 3) ↔
              (x + 1) % (n + 3) = y) := by
          intro x y hx hy
          have h1 : ((x + v.val) % (n + 3) + 1) % (n + 3) =
              ((x + 1) % (n + 3) + v.val) % (n + 3) := by
            calc ((x + v.val) % (n + 3) + 1) % (n + 3)
                = (x + v.val + 1) % (n + 3) := by simp [Nat.add_mod]
              _ = ((x + 1) + v.val) % (n + 3) := by ring_nf
              _ = ((x + 1) % (n + 3) + v.val) % (n + 3) := by simp [Nat.add_mod]
          rw [h1]
          refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
          set r := (x + 1) % (n + 3)
          have hr1 : r < n + 3 := Nat.mod_lt _ (by omega)
          by_cases hxv : r + v.val < n + 3
          · by_cases hyv : y + v.val < n + 3
            · rw [Nat.mod_eq_of_lt hxv, Nat.mod_eq_of_lt hyv] at heq; omega
            · have hsuby : y + v.val - (n + 3) < n + 3 := by omega
              rw [Nat.mod_eq_of_lt hxv, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt hsuby] at heq; omega
          · have hsubr : r + v.val - (n + 3) < n + 3 := by omega
            by_cases hyv : y + v.val < n + 3
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsubr,
                Nat.mod_eq_of_lt hyv] at heq; omega
            · have hsuby : y + v.val - (n + 3) < n + 3 := by omega
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsubr,
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsuby] at heq; omega
        rw [hstep a.val b.val ha hb, hstep b.val a.val hb ha] }
  map_root' := Fin.ext (by simp [Nat.mod_eq_of_lt v.isLt])

private lemma zLine_edist_zero (k : ℤ) : zLineGraph.edist 0 k = Int.natAbs k := by
  have hwalk : ∀ (n : ℕ) (m : ℤ), zLineGraph.edist m (m + n) ≤ n := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      calc zLineGraph.edist m (m + (n + 1 : ℕ))
          ≤ zLineGraph.edist m (m + n) + zLineGraph.edist (m + n) (m + (n + 1 : ℕ)) :=
            zLineGraph.edist_triangle
        _ ≤ n + 1 := by
            refine add_le_add (ih m) (edist_eq_one_iff_adj.mpr ?_).le
            change Int.natAbs ((m + n) - (m + (n + 1 : ℕ))) = 1
            rw [show (m + n : ℤ) - (m + (n + 1 : ℕ)) = -1 by push_cast; ring]; rfl
        _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  refine le_antisymm ?_ ?_
  · rcases le_total 0 k with hk | hk
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk
      subst hn; simpa using hwalk n 0
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk)
      have hk' : k = -(n : ℤ) := by omega
      subst hk'
      rw [edist_comm]
      simpa using hwalk n (-(n : ℤ))
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (zLineGraph_connected 0 k).coe_dist_eq_edist.ge)
    suffices hlen : ∀ {a b : ℤ} (q : zLineGraph.Walk a b), Int.natAbs (a - b) ≤ q.length by
      rw [← hp, Nat.cast_le]
      simpa using hlen p
    intro a b q
    induction q with
    | nil => simp
    | @cons x y z hadj r ih =>
      have hxy : Int.natAbs (x - y) = 1 := hadj
      rw [Walk.length_cons]
      have htri : Int.natAbs (x - z) ≤ Int.natAbs (x - y) + Int.natAbs (y - z) := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (x - y) (y - z)
      omega

private lemma cycleGraph_edist_zero_le (n : ℕ) (x : Fin (n + 3)) :
    (finCycleGraph n).edist 0 x ≤ min x.val (n + 3 - x.val) := by
  have hf : ∀ (k : ℕ) (hk : k < n + 3), (finCycleGraph n).edist 0 ⟨k, hk⟩ ≤ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc (finCycleGraph n).edist 0 ⟨k + 1, hk⟩
          ≤ (finCycleGraph n).edist 0 ⟨k, by omega⟩ +
              (finCycleGraph n).edist ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
            (finCycleGraph n).edist_triangle
        _ ≤ k + 1 := add_le_add (ih (by omega))
            (edist_eq_one_iff_adj.mpr (Or.inl (Nat.mod_eq_of_lt hk))).le
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hb : ∀ (d : ℕ) (hd : d ≤ n + 3),
      (finCycleGraph n).edist 0 ⟨(n + 3 - d) % (n + 3), Nat.mod_lt _ (by omega)⟩ ≤ d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      let u : Fin (n + 3) := ⟨(n + 3 - d) % (n + 3), Nat.mod_lt _ (by omega)⟩
      let w : Fin (n + 3) := ⟨(n + 3 - (d + 1)) % (n + 3), Nat.mod_lt _ (by omega)⟩
      have hadj : (finCycleGraph n).Adj w u := by
        left
        change ((n + 3 - (d + 1)) % (n + 3) + 1) % (n + 3) = (n + 3 - d) % (n + 3)
        have hlt : n + 3 - (d + 1) < n + 3 := by omega
        have h1 : n + 3 - (d + 1) + 1 = n + 3 - d := by omega
        rw [Nat.mod_eq_of_lt hlt, h1]
      calc (finCycleGraph n).edist 0 w
          ≤ (finCycleGraph n).edist 0 u + (finCycleGraph n).edist u w :=
            (finCycleGraph n).edist_triangle
        _ ≤ d + 1 := add_le_add (ih (by omega)) (edist_eq_one_iff_adj.mpr hadj.symm).le
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hx := hb (n + 3 - x.val) (Nat.sub_le _ _)
  have hsub : (⟨(n + 3 - (n + 3 - x.val)) % (n + 3), Nat.mod_lt _ (by omega)⟩ : Fin (n + 3)) = x :=
    Fin.ext (by dsimp; rw [Nat.sub_sub_self x.isLt.le, Nat.mod_eq_of_lt x.isLt])
  rw [hsub] at hx
  have hmin : (finCycleGraph n).edist 0 x ≤ min (x.val : ℕ∞) ((n + 3 - x.val : ℕ) : ℕ∞) :=
    le_min (hf x.val x.isLt) hx
  exact hmin.trans_eq (by push_cast; rfl)

private lemma cycleGraph_edist_zero_ge (n : ℕ) (x : Fin (n + 3)) :
    (min x.val (n + 3 - x.val) : ℕ∞) ≤ (finCycleGraph n).edist 0 x := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (by simp) (cycleGraph_edist_zero_le n x))
  suffices hlen : ∀ {a b : Fin (n + 3)} (q : (finCycleGraph n).Walk a b),
      min a.val (n + 3 - a.val) ≤ min b.val (n + 3 - b.val) + q.length by
    have h0 := hlen p.reverse
    rw [Walk.length_reverse, Fin.val_zero, Nat.sub_zero, min_eq_left (Nat.zero_le _)] at h0
    rw [← hp]
    have hle_nat : min x.val (n + 3 - x.val) ≤ p.length := by omega
    exact Nat.cast_le.mpr hle_nat
  intro a b q
  induction q with
  | nil => simp
  | @cons u v w hadj r ih =>
    have hu := u.isLt; have hv := v.isLt
    have hstep : min u.val (n + 3 - u.val) ≤ min v.val (n + 3 - v.val) + 1 := by
      rcases hadj with h | h
      · change (u.val + 1) % (n + 3) = v.val at h
        by_cases hu1 : u.val + 1 < n + 3
        · rw [Nat.mod_eq_of_lt hu1] at h; omega
        · have hu2 : u.val = n + 2 := by omega
          rw [hu2, show (n + 2 + 1) % (n + 3) = 0 by simp] at h; omega
      · change (v.val + 1) % (n + 3) = u.val at h
        by_cases hv1 : v.val + 1 < n + 3
        · rw [Nat.mod_eq_of_lt hv1] at h; omega
        · have hv2 : v.val = n + 2 := by omega
          rw [hv2, show (n + 2 + 1) % (n + 3) = 0 by simp] at h; omega
    rw [Walk.length_cons]
    omega

private lemma cycleGraph_closedBall_iso_zLine (R n : ℕ) (hn : 2 * R ≤ n) :
    IsPointedIso
      ((finCycleGraph n).closedBallGraph 0 R) ((finCycleGraph n).closedBallRoot 0 R)
      (zLineGraph.closedBallGraph 0 R) (zLineGraph.closedBallRoot 0 R) := by
  let toZ : Fin (n + 3) → ℤ := fun x ↦
    if x.val ≤ R then (x.val : ℤ) else -((n + 3 - x.val : ℕ) : ℤ)
  let fromZ : ℤ → Fin (n + 3) := fun k ↦
    if 0 ≤ k then ⟨k.toNat % (n + 3), Nat.mod_lt _ (by omega)⟩
    else ⟨(n + 3 - (-k).toNat) % (n + 3), Nat.mod_lt _ (by omega)⟩
  have hmod_val : ∀ (a : ℕ) (ha : a < n + 3),
      (⟨a % (n + 3), Nat.mod_lt _ (by omega)⟩ : Fin (n + 3)).val = a := fun a ha ↦
    Nat.mod_eq_of_lt ha
  have hmem_cyc : ∀ x : Fin (n + 3),
      x ∈ (finCycleGraph n).closedBallSet 0 R ↔ min x.val (n + 3 - x.val) ≤ R := by
    intro x
    rw [mem_closedBallSet]
    refine ⟨fun h ↦ Nat.cast_le.mp ((cycleGraph_edist_zero_ge n x).trans h),
      fun h ↦ (cycleGraph_edist_zero_le n x).trans (Nat.cast_le.mpr h)⟩
  have hmem_z : ∀ k : ℤ, k ∈ zLineGraph.closedBallSet 0 R ↔ Int.natAbs k ≤ R := by
    intro k
    rw [mem_closedBallSet, zLine_edist_zero, Nat.cast_le]
  refine ⟨{
    toIso :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨toZ x.val, by
              have hx := (hmem_cyc x.val).mp x.property; rw [hmem_z]; dsimp only [toZ]; split_ifs
                  <;> omega⟩
            invFun := fun k ↦ ⟨fromZ k.val, by
              have hk := (hmem_z k.val).mp k.property; rw [hmem_cyc]; dsimp only [fromZ]
              split_ifs with h1
              · have hv := hmod_val k.val.toNat (by omega); omega
              · have hv := hmod_val (n + 3 - (-k.val).toNat) (by omega); omega⟩
            left_inv := fun x ↦ Subtype.ext (Fin.ext (by
              have hx := (hmem_cyc x.val).mp x.property; have hxlt := x.val.isLt
              dsimp only [toZ, fromZ]
              split_ifs with h1 h2 h3
              · exact hmod_val x.val.val hxlt
              · omega
              · omega
              · have hsub_eq :
                    n + 3 - (-(-((n + 3 - x.val.val : ℕ) : ℤ))).toNat = x.val.val := by omega
                exact (congrArg (· % (n + 3)) hsub_eq).trans (Nat.mod_eq_of_lt hxlt)))
            right_inv := fun k ↦ Subtype.ext (by
              have hk := (hmem_z k.val).mp k.property; dsimp only [toZ, fromZ]
              split_ifs with h1 h2 h3
              · have hv := hmod_val k.val.toNat (by omega); omega
              · have hv := hmod_val k.val.toNat (by omega); omega
              · have hv := hmod_val (n + 3 - (-k.val).toNat) (by omega); omega
              · have hv := hmod_val (n + 3 - (-k.val).toNat) (by omega); omega) }
        map_rel_iff' := fun {x y} ↦ by
          have hx := (hmem_cyc x.val).mp x.property; have hy := (hmem_cyc y.val).mp y.property
          have hxlt := x.val.isLt; have hylt := y.val.isLt
          change Int.natAbs (toZ x.val - toZ y.val) = 1 ↔
            ((x.val.val + 1) % (n + 3) = y.val.val ∨ (y.val.val + 1) % (n + 3) = x.val.val)
          dsimp only [toZ]
          have hmod0 : (n + 2 + 1) % (n + 3) = 0 := by
            rw [show n + 2 + 1 = n + 3 by omega, Nat.mod_self]
          split_ifs with h1 h2 h3
          · have hlt1 : x.val.val + 1 < n + 3 := by omega
            have hlt2 : y.val.val + 1 < n + 3 := by omega
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
          · have hlt1 : x.val.val + 1 < n + 3 := by omega
            rw [Nat.mod_eq_of_lt hlt1]
            by_cases hyl : y.val.val + 1 < n + 3
            · rw [Nat.mod_eq_of_lt hyl]; omega
            · have hy_eq : y.val.val = n + 2 := by omega
              rw [hy_eq, hmod0]; omega
          · have hlt2 : y.val.val + 1 < n + 3 := by omega
            rw [Nat.mod_eq_of_lt hlt2]
            by_cases hxl : x.val.val + 1 < n + 3
            · rw [Nat.mod_eq_of_lt hxl]; omega
            · have hx_eq : x.val.val = n + 2 := by omega
              rw [hx_eq, hmod0]; omega
          · by_cases hxl : x.val.val + 1 < n + 3
            · by_cases hyl : y.val.val + 1 < n + 3
              · rw [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl]; omega
              · have hy_eq : y.val.val = n + 2 := by omega
                rw [Nat.mod_eq_of_lt hxl, hy_eq, hmod0]; omega
            · have hx_eq : x.val.val = n + 2 := by omega
              by_cases hyl : y.val.val + 1 < n + 3
              · rw [hx_eq, hmod0, Nat.mod_eq_of_lt hyl]; omega
              · have hy_eq : y.val.val = n + 2 := by omega
                rw [hx_eq, hy_eq]; omega }
    map_root' := Subtype.ext (by simp [toZ]) }⟩

/-- Positive Benjamini–Schramm convergence witness: the sequence of cycle graphs `C_{n + 3}`
converges locally weakly as `n → ∞` to the Dirac measure concentrated on the bi-infinite line
graph `(ℤ, 0)`. -/
theorem tendstoLocallyWeakly_cycleGraph_dirac_zLine :
    TendstoLocallyWeakly (fun n : ℕ ↦ finCycleGraph n)
      (⟨Measure.dirac zLineRootedClass, Measure.dirac.isProbabilityMeasure⟩ :
        MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass) := by
  classical
  refine tendsto_probabilityMeasure_iff_forall_ballCylinder.mpr fun R b ↦ ?_
  refine tendsto_atTop_of_eventually_const (i₀ := 2 * R) fun n hn ↦ ?_
  have hcomp : ∀ v : Fin (n + 3),
      componentRootedClass (finCycleGraph n) (IsLocallyFinite.of_finite _) v =
        componentRootedClass (finCycleGraph n) (IsLocallyFinite.of_finite _) 0 := by
    intro v
    apply Subtype.ext
    refine eq_of_localDist_eq_zero_of_isLocallyFinite (componentRootedClass _ _ v).property
      (componentRootedClass _ _ 0).property (localDist_eq_zero_iff.mpr fun r ↦ ?_)
    exact ballClass_componentRootedClass _ _ v _ _ 0 r
      ⟨(cycleShiftPointedIso n v).symm.restrictClosedBall r⟩
  have hball0 :
      (componentRootedClass (finCycleGraph n) (IsLocallyFinite.of_finite _) 0).val.ballClass R =
        zLineRootedClass.val.ballClass R := by
    have hz : zLineRootedClass =
        componentRootedClass zLineGraph zLineGraph_isLocallyFinite 0 := by
      apply Subtype.ext
      exact (componentRootedClass_eq_of_connected zLineGraph zLineGraph_connected
        zLineGraph_isLocallyFinite 0).symm
    rw [hz]
    exact ballClass_componentRootedClass (finCycleGraph n) _ 0
      zLineGraph zLineGraph_isLocallyFinite 0 R (cycleGraph_closedBall_iso_zLine R n hn)
  let μZ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass :=
    ⟨Measure.dirac zLineRootedClass, Measure.dirac.isProbabilityMeasure⟩
  change empiricalRootProbabilityMeasure (finCycleGraph n)
      (LocallyFiniteRootedClass.ballCylinder R b) =
    μZ (LocallyFiniteRootedClass.ballCylinder R b)
  rw [← ENNReal.coe_inj, MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change empiricalRootMeasure (finCycleGraph n) (LocallyFiniteRootedClass.ballCylinder R b) =
    Measure.dirac zLineRootedClass (LocallyFiniteRootedClass.ballCylinder R b)
  rw [Measure.dirac_apply' _ (measurableSet_ballCylinder R b),
    empiricalRootMeasure_apply (finCycleGraph n) (measurableSet_ballCylinder R b)]
  simp only [LocallyFiniteRootedClass.mem_ballCylinder, hcomp, hball0]
  by_cases hb : zLineRootedClass.val.ballClass R = b
  · have h1 : ((Finset.univ.filter fun _ : Fin (n + 3) ↦
        zLineRootedClass.val.ballClass R = b).card : ℝ≥0∞) /
        (Fintype.card (Fin (n + 3)) : ℝ≥0∞) = ((n : ℝ≥0∞) + 3) / ((n : ℝ≥0∞) + 3) := by
      simp only [hb, Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
        Nat.cast_ofNat]
    rw [h1, Set.indicator_of_mem (by rw [LocallyFiniteRootedClass.mem_ballCylinder]; exact hb),
      Pi.one_apply]
    exact ENNReal.div_self (by simp) (by simp)
  · have h1 : ((Finset.univ.filter fun _ : Fin (n + 3) ↦
        zLineRootedClass.val.ballClass R = b).card : ℝ≥0∞) /
        (Fintype.card (Fin (n + 3)) : ℝ≥0∞) = 0 := by
      simp only [hb, Finset.filter_false, Finset.card_empty, CharP.cast_eq_zero, ENNReal.zero_div]
    rw [h1, Set.indicator_of_notMem (by rw [LocallyFiniteRootedClass.mem_ballCylinder]; exact hb)]

/-- Negative witness for local weak limits: by uniqueness of weak limits on a Polish space, the
cycle graphs `C_{n + 3}` do not converge locally weakly to the Dirac measure on the isolated
one-vertex graph. -/
theorem not_tendstoLocallyWeakly_cycleGraph_dirac_rootBall :
    ¬ TendstoLocallyWeakly (fun n : ℕ ↦ finCycleGraph n)
      (⟨Measure.dirac
          (componentRootedClass (⊥ : SimpleGraph Unit) (IsLocallyFinite.of_finite _) ()),
        Measure.dirac.isProbabilityMeasure⟩ :
        MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass) := by
  intro hbad
  let pt0 : LocallyFiniteRootedClass :=
    componentRootedClass (⊥ : SimpleGraph Unit) (IsLocallyFinite.of_finite _) ()
  let μZ : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass :=
    ⟨Measure.dirac zLineRootedClass, Measure.dirac.isProbabilityMeasure⟩
  let μ0 : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass :=
    ⟨Measure.dirac pt0, Measure.dirac.isProbabilityMeasure⟩
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ empiricalRootProbabilityMeasure (finCycleGraph n))
      Filter.atTop (nhds μZ) := tendstoLocallyWeakly_cycleGraph_dirac_zLine
  have hlim2 : Filter.Tendsto (fun n : ℕ ↦ empiricalRootProbabilityMeasure (finCycleGraph n))
      Filter.atTop (nhds μ0) := hbad
  have hmeas : Measure.dirac zLineRootedClass = Measure.dirac pt0 :=
    congrArg MeasureTheory.ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim1 hlim2)
  have hpt : zLineRootedClass = pt0 := by
    have h1 := congrArg (fun m : Measure LocallyFiniteRootedClass ↦ m {zLineRootedClass}) hmeas
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at h1
    by_contra hne
    have hne' : pt0 ∉ ({zLineRootedClass} : Set LocallyFiniteRootedClass) := Ne.symm hne
    rw [Set.indicator_of_notMem hne'] at h1
    exact one_ne_zero h1
  have hdeg := congrArg LocallyFiniteRootedClass.rootDegree hpt
  have hdeg_z : zLineRootedClass.rootDegree = 2 := by
    dsimp [zLineRootedClass, LocallyFiniteRootedClass.rootDegree]
    let isoZ := RootedCountableGraph.ofCountablePointedIso zLineGraph zLineGraph_connected 0
    have hset :
        (RootedCountableGraph.ofCountable zLineGraph zLineGraph_connected 0).graph.neighborSet
          (RootedCountableGraph.ofCountable zLineGraph zLineGraph_connected 0).root =
        isoZ.toIso '' zLineGraph.neighborSet 0 := by
      ext u; simp only [mem_neighborSet, Set.mem_image]
      refine ⟨fun hu ↦ ⟨isoZ.symm u, ?_, ?_⟩, ?_⟩
      · have h1 := isoZ.symm.map_adj_iff.mpr hu; simpa [isoZ] using h1
      · simp
      · rintro ⟨w, hw, rfl⟩; exact isoZ.map_adj_iff.mpr hw
    rw [hset, Set.ncard_image_of_injective _ isoZ.toIso.injective]
    have hzn : zLineGraph.neighborSet 0 = ({-1, 1} : Set ℤ) := by
      ext k; simp only [mem_neighborSet, zLineGraph, zero_sub, Int.natAbs_neg, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega
    rw [hzn, Set.ncard_pair (by decide)]
  have hdeg_0 : pt0.rootDegree = 0 := by
    have hconn0 : (⊥ : SimpleGraph Unit).Connected :=
      ⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩
    have hpt0 : pt0.val = RootedCountableClass.mk
        (RootedCountableGraph.ofCountable (⊥ : SimpleGraph Unit) hconn0 ()) :=
      componentRootedClass_eq_of_connected (⊥ : SimpleGraph Unit) hconn0
        (IsLocallyFinite.of_finite _) ()
    have hsub : pt0 = ⟨RootedCountableClass.mk
        (RootedCountableGraph.ofCountable (⊥ : SimpleGraph Unit) hconn0 ()), hpt0 ▸ pt0.property⟩ :=
      Subtype.ext hpt0
    rw [hsub]; dsimp [LocallyFiniteRootedClass.rootDegree]
    let iso0 := RootedCountableGraph.ofCountablePointedIso (⊥ : SimpleGraph Unit) hconn0 ()
    have hemp :
        (RootedCountableGraph.ofCountable (⊥ : SimpleGraph Unit) hconn0 ()).graph.neighborSet
          (RootedCountableGraph.ofCountable (⊥ : SimpleGraph Unit) hconn0 ()).root = ∅ := by
      ext u; simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hu; have h1 := iso0.symm.map_adj_iff.mpr hu; simp at h1
    rw [hemp, Set.ncard_empty]
  omega

end Witnesses

end SimpleGraph
