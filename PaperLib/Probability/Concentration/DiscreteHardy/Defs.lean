module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Birth–Death Dirichlet Forms and Discrete Hardy–Poincaré Inequalities

This module develops the nearest-neighbor birth–death Dirichlet calculus on `ℕ`, the associated
discrete Hardy and birth–death Poincaré functional inequalities, Miclo's discrete Muckenhoupt
constant `C_μ`, two-sided Hardy–Poincaré optimal-constant comparisons, and positive and negative
benchmark probability measures on `ℕ`, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.birthDeathDiff`: forward discrete difference operator
  `Df(k) = f(k + 1) - f(k)` on `ℕ → ℝ`.
* `PaperLib.ProbabilityTheory.HasFiniteJumps`: functions `f : ℕ → ℝ` that are eventually constant
  (`∃ N, ∀ k ≥ N, f k = f N`).
* `PaperLib.ProbabilityTheory.birthDeathExtEnergy`,
  `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`,
  `PaperLib.ProbabilityTheory.birthDeathDirichletForm`: `[0, ∞]`-valued quadratic energy, the
  birth–death Dirichlet domain `ℋ = {f ∈ L²(μ) : ∑ (Df(k))² μ_k < ∞}`, and the bilinear Dirichlet
  form `ℰ(f, g) = ∑ Df(k) Dg(k) μ_k`.
* `PaperLib.ProbabilityTheory.SatisfiesDiscreteHardy`,
  `PaperLib.ProbabilityTheory.SatisfiesBirthDeathPoincare`,
  `PaperLib.ProbabilityTheory.discreteHardyConst`,
  `PaperLib.ProbabilityTheory.birthDeathPoincareConst`,
  `PaperLib.ProbabilityTheory.muckenhouptMicloConst`: discrete Hardy and birth–death Poincaré
  predicates, their optimal constants `Ĉ_H, Ĉ_P ∈ ℝ≥0∞`, and the discrete Muckenhoupt–Miclo
  constant `C_μ = ⨆_{k ≥ 1} μ[k, ∞) ∑_{l < k} μ_l⁻¹`.
* `PaperLib.ProbabilityTheory.telescopingNatMeasure`: heavy-tailed probability measure
  `μ({k}) = ((k + 1)(k + 2))⁻¹` on `ℕ`.

## Main results

* `PaperLib.ProbabilityTheory.sum_range_birthDeathDiff`, finite-jump closure under unary/binary
  operations, and `PaperLib.ProbabilityTheory.HasFiniteJumps.memLp` /
  `PaperLib.ProbabilityTheory.HasFiniteJumps.inBirthDeathDirichletDomain`.
* `PaperLib.ProbabilityTheory.summable_birthDeathDiff_mul_of_inDomain`, bilinearity, Lipschitz
  contraction (`PaperLib.ProbabilityTheory.birthDeathDirichletForm_comp_lipschitzWith_le`),
  finite-sum reduction, and zero-energy characterization
  (`PaperLib.ProbabilityTheory.birthDeathDirichletForm_self_eq_zero_iff`) on full support.
* `PaperLib.ProbabilityTheory.birthDeathPoincareConst_le_two_mul_discreteHardyConst`,
  `PaperLib.ProbabilityTheory.two_mul_discreteHardyConst_le_birthDeathPoincareConst`,
  `PaperLib.ProbabilityTheory.exists_satisfiesBirthDeathPoincare_iff_exists_satisfiesDiscreteHardy`:
  the two-sided comparison `2 μ_0 Ĉ_H ≤ Ĉ_P ≤ 2 Ĉ_H` and qualitative equivalence on full support.
* `PaperLib.ProbabilityTheory.muckenhouptMicloConst_geometricMeasure_le`,
  `PaperLib.ProbabilityTheory.satisfiesDiscreteHardy_geometricMeasure`,
  `PaperLib.ProbabilityTheory.satisfiesBirthDeathPoincare_geometricMeasure`: positive benchmark
  witnesses on `ProbabilityTheory.geometricMeasure`.
* `PaperLib.ProbabilityTheory.muckenhouptMicloConst_telescopingNatMeasure`,
  `PaperLib.ProbabilityTheory.discreteHardyConst_telescopingNatMeasure`,
  `PaperLib.ProbabilityTheory.birthDeathPoincareConst_telescopingNatMeasure`,
  `PaperLib.ProbabilityTheory.not_satisfiesDiscreteHardy_telescopingNatMeasure`,
  `PaperLib.ProbabilityTheory.not_satisfiesBirthDeathPoincare_telescopingNatMeasure`: negative
  benchmark refuting both inequalities for `PaperLib.ProbabilityTheory.telescopingNatMeasure`.

## References

* B. Muckenhoupt, *Hardy's inequality with weights*, Studia Math. (1972),
  DOI `10.4064/sm-44-1-31-38`.
* S. G. Bobkov, F. Götze, *Discrete isoperimetric and Poincaré-type inequalities*,
  Probab. Theory Relat. Fields (1999), DOI `10.1007/s004400050225`.
* M. Fukushima, Y. Oshima, M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd ed.,
  Walter de Gruyter, 2011, DOI `10.1515/9783110218091`.
* D. A. Levin, Y. Peres, E. L. Wilmer, *Markov Chains and Mixing Times*,
  American Mathematical Society, 2008, DOI `10.1090/mbk/058`.
* L. Miclo, *An example of application of discrete Hardy's inequalities*,
  Markov Process. Relat. Fields **5** (1999), 319--330.
* Bartłomiej Polaczyk, *$P$-log-Sobolev inequalities on $\mathbb{N}$*, arXiv:2309.01263 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Forward difference and finite-jump functions -/

section ForwardDiff

/-- Forward discrete difference operator $Df(k) = f(k + 1) - f(k)$ on
$\mathbb{N} \to \mathbb{R}$. -/
def birthDeathDiff (f : ℕ → ℝ) (k : ℕ) : ℝ := f (k + 1) - f k

theorem birthDeathDiff_def (f : ℕ → ℝ) : birthDeathDiff f = fun k ↦ f (k + 1) - f k := by rfl

@[grind =]
theorem birthDeathDiff_apply (f : ℕ → ℝ) (k : ℕ) : birthDeathDiff f k = f (k + 1) - f k := by rfl

@[simp]
theorem birthDeathDiff_const (c : ℝ) : birthDeathDiff (fun _ ↦ c) = 0 := by
  ext k; simp [birthDeathDiff_apply]

@[simp]
theorem birthDeathDiff_zero : birthDeathDiff 0 = 0 := by ext k; simp [birthDeathDiff_apply]

/-- Pointwise additivity of `PaperLib.ProbabilityTheory.birthDeathDiff`. -/
theorem birthDeathDiff_add (f g : ℕ → ℝ) (k : ℕ) :
    birthDeathDiff (f + g) k = birthDeathDiff f k + birthDeathDiff g k := by
  simp only [birthDeathDiff_apply, Pi.add_apply]; ring

/-- Pointwise subtractivity of `PaperLib.ProbabilityTheory.birthDeathDiff`. -/
theorem birthDeathDiff_sub (f g : ℕ → ℝ) (k : ℕ) :
    birthDeathDiff (f - g) k = birthDeathDiff f k - birthDeathDiff g k := by
  simp only [birthDeathDiff_apply, Pi.sub_apply]; ring

/-- Pointwise negation rule for `PaperLib.ProbabilityTheory.birthDeathDiff`. -/
theorem birthDeathDiff_neg (f : ℕ → ℝ) (k : ℕ) :
    birthDeathDiff (-f) k = -birthDeathDiff f k := by
  simp only [birthDeathDiff_apply, Pi.neg_apply]; ring

/-- Constant scalar multiplication rule for `PaperLib.ProbabilityTheory.birthDeathDiff`. -/
theorem birthDeathDiff_const_mul (c : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    birthDeathDiff (fun n ↦ c * f n) k = c * birthDeathDiff f k := by
  simp only [birthDeathDiff_apply]; ring

/-- Adding an additive constant does not change `PaperLib.ProbabilityTheory.birthDeathDiff`. -/
theorem birthDeathDiff_add_const (f : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    birthDeathDiff (fun n ↦ f n + c) k = birthDeathDiff f k := by
  simp only [birthDeathDiff_apply]; ring

/-- Subtracting an additive constant does not change `PaperLib.ProbabilityTheory.birthDeathDiff`. -/
theorem birthDeathDiff_sub_const (f : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    birthDeathDiff (fun n ↦ f n - c) k = birthDeathDiff f k := by
  simp only [birthDeathDiff_apply]; ring

/-- Telescoping sum identity $\sum_{k=0}^{n-1} Df(k) = f(n) - f(0)$ for
`PaperLib.ProbabilityTheory.birthDeathDiff`. -/
theorem sum_range_birthDeathDiff (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, birthDeathDiff f k = f n - f 0 := by
  simpa only [birthDeathDiff_apply] using Finset.sum_range_sub f n

/-- If $f$ is constant from index $N$ onward, then $Df(k) = 0$ for all $k \ge N$. -/
theorem birthDeathDiff_eq_zero_of_eq_on_Ici {f : ℕ → ℝ} {N k : ℕ}
    (hf : ∀ m ≥ N, f m = f N) (hk : N ≤ k) : birthDeathDiff f k = 0 := by
  rw [birthDeathDiff_apply, hf (k + 1) (by omega), hf k hk, sub_self]

/-- Predicate on $f : \mathbb{N} \to \mathbb{R}$ asserting that $f$ has finitely many jumps, i.e.,
is eventually constant ($f(k) = f(N)$ for all $k \ge N$). -/
def HasFiniteJumps (f : ℕ → ℝ) : Prop := ∃ N : ℕ, ∀ k ≥ N, f k = f N

theorem hasFiniteJumps_def (f : ℕ → ℝ) : HasFiniteJumps f = ∃ N : ℕ, ∀ k ≥ N, f k = f N := by rfl

@[grind =]
theorem hasFiniteJumps_iff {f : ℕ → ℝ} : HasFiniteJumps f ↔ ∃ N : ℕ, ∀ k ≥ N, f k = f N := by rfl

/-- Every constant function on $\mathbb{N}$ has finitely many jumps. -/
theorem hasFiniteJumps_const (c : ℝ) : HasFiniteJumps (fun _ ↦ c) := ⟨0, fun _ _ ↦ rfl⟩

/-- Post-composition with any function $g : \mathbb{R} \to \mathbb{R}$ preserves
`PaperLib.ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.comp {f : ℕ → ℝ} (hf : HasFiniteJumps f) (g : ℝ → ℝ) :
    HasFiniteJumps (g ∘ f) := by
  obtain ⟨N, hN⟩ := hf; exact ⟨N, fun k hk ↦ congrArg g (hN k hk)⟩

/-- Pointwise addition preserves `PaperLib.ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.add {f g : ℕ → ℝ} (hf : HasFiniteJumps f) (hg : HasFiniteJumps g) :
    HasFiniteJumps (f + g) := by
  obtain ⟨N₁, hN₁⟩ := hf; obtain ⟨N₂, hN₂⟩ := hg
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  simp only [Pi.add_apply, hN₁ k ((le_max_left _ _).trans hk), hN₂ k ((le_max_right _ _).trans hk),
    hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)]

/-- Pointwise negation preserves `PaperLib.ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.neg {f : ℕ → ℝ} (hf : HasFiniteJumps f) : HasFiniteJumps (-f) :=
  hf.comp Neg.neg

/-- Pointwise subtraction preserves `PaperLib.ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.sub {f g : ℕ → ℝ} (hf : HasFiniteJumps f) (hg : HasFiniteJumps g) :
    HasFiniteJumps (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise multiplication preserves `PaperLib.ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.mul {f g : ℕ → ℝ} (hf : HasFiniteJumps f) (hg : HasFiniteJumps g) :
    HasFiniteJumps (f * g) := by
  obtain ⟨N₁, hN₁⟩ := hf; obtain ⟨N₂, hN₂⟩ := hg
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  simp only [Pi.mul_apply, hN₁ k ((le_max_left _ _).trans hk), hN₂ k ((le_max_right _ _).trans hk),
    hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)]

/-- Scalar multiplication by a constant preserves `PaperLib.ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.const_mul {f : ℕ → ℝ} (hf : HasFiniteJumps f) (c : ℝ) :
    HasFiniteJumps (fun k ↦ c * f k) :=
  hf.comp (fun x ↦ c * x)

/-- Adding a constant preserves `PaperLib.ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.add_const {f : ℕ → ℝ} (hf : HasFiniteJumps f) (c : ℝ) :
    HasFiniteJumps (fun k ↦ f k + c) :=
  hf.comp (fun x ↦ x + c)

/-- Subtracting a constant preserves `PaperLib.ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.sub_const {f : ℕ → ℝ} (hf : HasFiniteJumps f) (c : ℝ) :
    HasFiniteJumps (fun k ↦ f k - c) :=
  hf.comp (fun x ↦ x - c)

/-- Every finite-jump function on $\mathbb{N}$ has range bounded above in $\mathbb{R}$. -/
theorem HasFiniteJumps.bddAbove_range {f : ℕ → ℝ} (hf : HasFiniteJumps f) :
    BddAbove (Set.range f) := by
  obtain ⟨N, hN⟩ := hf
  refine (((Finset.range (N + 1)).image f).bddAbove).mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  rcases lt_or_ge k N with hk | hk
  · exact ⟨k, by omega, rfl⟩
  · exact ⟨N, by omega, (hN k hk).symm⟩

/-- Every finite-jump function belongs to $L^p(\mu)$ for any $p \in [0, \infty]$ and finite measure
$\mu$ on $\mathbb{N}$. -/
theorem HasFiniteJumps.memLp {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf : HasFiniteJumps f) (p : ℝ≥0∞) : MemLp f p μ := by
  obtain ⟨C, hC⟩ := (hf.comp norm).bddAbove_range
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun k ↦ hC ⟨k, rfl⟩)

/-- Every finite-jump function is Bochner integrable with respect to any finite measure $\mu$ on
$\mathbb{N}$. -/
theorem HasFiniteJumps.integrable {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf : HasFiniteJumps f) : Integrable f μ :=
  memLp_one_iff_integrable.mp (hf.memLp 1)

/-- The natural-number cast $k \mapsto (k : \mathbb{R})$ does not have finitely many jumps. -/
theorem not_hasFiniteJumps_natCast : ¬ HasFiniteJumps (fun k : ℕ ↦ (k : ℝ)) := by
  rintro ⟨N, hN⟩; have h := hN (N + 1) (by omega); push_cast at h; linarith

end ForwardDiff

/-! ### Birth–death Dirichlet domain and bilinear form -/

section DirichletForm

/-- Extended $[0, \infty]$-valued birth–death quadratic energy
$\sum_{k=0}^\infty (Df(k))^2 \mu(\{k\})$. -/
def birthDeathExtEnergy (μ : Measure ℕ) (f : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (birthDeathDiff f k ^ 2) * μ {k}

theorem birthDeathExtEnergy_def (μ : Measure ℕ) (f : ℕ → ℝ) :
    birthDeathExtEnergy μ f = ∑' k : ℕ, ENNReal.ofReal (birthDeathDiff f k ^ 2) * μ {k} := by rfl

@[simp]
theorem birthDeathExtEnergy_const (μ : Measure ℕ) (c : ℝ) :
    birthDeathExtEnergy μ (fun _ ↦ c) = 0 := by simp [birthDeathExtEnergy_def]

/-- Adding a constant leaves `PaperLib.ProbabilityTheory.birthDeathExtEnergy` invariant. -/
theorem birthDeathExtEnergy_add_const (μ : Measure ℕ) (f : ℕ → ℝ) (c : ℝ) :
    birthDeathExtEnergy μ (fun k ↦ f k + c) = birthDeathExtEnergy μ f := by
  simp_rw [birthDeathExtEnergy_def, birthDeathDiff_add_const]

/-- Subtracting a constant leaves `PaperLib.ProbabilityTheory.birthDeathExtEnergy` invariant. -/
theorem birthDeathExtEnergy_sub_const (μ : Measure ℕ) (f : ℕ → ℝ) (c : ℝ) :
    birthDeathExtEnergy μ (fun k ↦ f k - c) = birthDeathExtEnergy μ f := by
  simp_rw [birthDeathExtEnergy_def, birthDeathDiff_sub_const]

/-- Membership in the birth–death Dirichlet domain
$\mathcal{H} = \{f \in L^2(\mathbb{N}, \mu) : \sum_{k=0}^\infty (Df(k))^2 \mu(\{k\}) < \infty\}$. -/
def InBirthDeathDirichletDomain (μ : Measure ℕ) (f : ℕ → ℝ) : Prop :=
  MemLp f 2 μ ∧ Summable (fun k : ℕ ↦ birthDeathDiff f k ^ 2 * μ.real {k})

theorem inBirthDeathDirichletDomain_def (μ : Measure ℕ) (f : ℕ → ℝ) :
    InBirthDeathDirichletDomain μ f =
      (MemLp f 2 μ ∧ Summable (fun k : ℕ ↦ birthDeathDiff f k ^ 2 * μ.real {k})) := by rfl

@[grind =]
theorem inBirthDeathDirichletDomain_iff {μ : Measure ℕ} {f : ℕ → ℝ} :
    InBirthDeathDirichletDomain μ f ↔
      MemLp f 2 μ ∧ Summable (fun k : ℕ ↦ birthDeathDiff f k ^ 2 * μ.real {k}) := by rfl

/-- Every function in `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain` lies in
$L^2(\mu)$. -/
theorem InBirthDeathDirichletDomain.memLp {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) : MemLp f 2 μ := hf.1

/-- Every function in `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain` has summable
weighted squared forward differences. -/
theorem InBirthDeathDirichletDomain.summable {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) :
    Summable (fun k : ℕ ↦ birthDeathDiff f k ^ 2 * μ.real {k}) := hf.2

private lemma birthDeathExtEnergy_eq_tsum_ofReal {μ : Measure ℕ} [IsFiniteMeasure μ] (f : ℕ → ℝ) :
    birthDeathExtEnergy μ f =
      ∑' k : ℕ, ENNReal.ofReal (birthDeathDiff f k ^ 2 * μ.real {k}) := by
  rw [birthDeathExtEnergy_def]; congr 1 with k
  rw [ENNReal.ofReal_mul (sq_nonneg _), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ {k})]

/-- For a finite measure $\mu$ on $\mathbb{N}$, a function belongs to the birth–death Dirichlet
domain if and only if it belongs to $L^2(\mu)$ and its extended energy
`PaperLib.ProbabilityTheory.birthDeathExtEnergy` is finite. -/
theorem inBirthDeathDirichletDomain_iff_birthDeathExtEnergy_lt_top {μ : Measure ℕ}
    [IsFiniteMeasure μ] {f : ℕ → ℝ} :
    InBirthDeathDirichletDomain μ f ↔ MemLp f 2 μ ∧ birthDeathExtEnergy μ f < ⊤ := by
  rw [inBirthDeathDirichletDomain_iff, birthDeathExtEnergy_eq_tsum_ofReal]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.tsum_ofReal_lt_top, fun h ↦ ?_⟩
  have hnn (k : ℕ) : 0 ≤ birthDeathDiff f k ^ 2 * μ.real {k} :=
    mul_nonneg (sq_nonneg _) measureReal_nonneg
  simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal h.ne

/-- Constant functions belong to `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain` for
any finite measure $\mu$ on $\mathbb{N}$. -/
theorem inBirthDeathDirichletDomain_const {μ : Measure ℕ} [IsFiniteMeasure μ] (c : ℝ) :
    InBirthDeathDirichletDomain μ (fun _ ↦ c) := ⟨memLp_const c, by simp⟩

/-- Negation closure of `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`. -/
theorem InBirthDeathDirichletDomain.neg {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) : InBirthDeathDirichletDomain μ (-f) :=
  ⟨hf.1.neg, by simpa only [birthDeathDiff_neg, neg_sq] using hf.2⟩

/-- Addition closure of `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`. -/
theorem InBirthDeathDirichletDomain.add {μ : Measure ℕ} {f g : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) (hg : InBirthDeathDirichletDomain μ g) :
    InBirthDeathDirichletDomain μ (f + g) := by
  refine ⟨hf.1.add hg.1, Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg) (fun k ↦ ?_)
    ((hf.2.mul_left 2).add (hg.2.mul_left 2))⟩
  rw [birthDeathDiff_add]
  have hsq : (birthDeathDiff f k + birthDeathDiff g k) ^ 2 ≤
      2 * birthDeathDiff f k ^ 2 + 2 * birthDeathDiff g k ^ 2 := by
    nlinarith [sq_nonneg (birthDeathDiff f k - birthDeathDiff g k)]
  linarith [mul_le_mul_of_nonneg_right hsq (measureReal_nonneg (μ := μ) (s := {k}))]

/-- Subtraction closure of `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`. -/
theorem InBirthDeathDirichletDomain.sub {μ : Measure ℕ} {f g : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) (hg : InBirthDeathDirichletDomain μ g) :
    InBirthDeathDirichletDomain μ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication closure of `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`. -/
theorem InBirthDeathDirichletDomain.const_mul {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) (c : ℝ) :
    InBirthDeathDirichletDomain μ (fun k ↦ c * f k) := by
  refine ⟨hf.1.const_mul c, (hf.2.mul_left (c ^ 2)).congr fun k ↦ ?_⟩
  rw [birthDeathDiff_const_mul]; ring

/-- Adding a constant preserves `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain` under a
finite measure. -/
theorem InBirthDeathDirichletDomain.add_const {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) (c : ℝ) :
    InBirthDeathDirichletDomain μ (fun k ↦ f k + c) :=
  hf.add (inBirthDeathDirichletDomain_const c)

/-- Subtracting a constant preserves `PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`
under a finite measure. -/
theorem InBirthDeathDirichletDomain.sub_const {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) (c : ℝ) :
    InBirthDeathDirichletDomain μ (fun k ↦ f k - c) :=
  hf.sub (inBirthDeathDirichletDomain_const c)

/-- Post-composition with a $K$-Lipschitz function preserves
`PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain` under a finite measure $\mu$. -/
theorem InBirthDeathDirichletDomain.comp_lipschitzWith {μ : Measure ℕ} [IsFiniteMeasure μ]
    {f : ℕ → ℝ} (hf : InBirthDeathDirichletDomain μ f) {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) : InBirthDeathDirichletDomain μ (g ∘ f) := by
  refine ⟨?_, Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg)
    (fun k ↦ ?_) (hf.2.mul_left ((K : ℝ) ^ 2))⟩
  · refine ((hf.1.norm.const_mul (K : ℝ)).add (memLp_const ‖g 0‖)).mono'
      Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun k ↦ ?_)
    have hlip : ‖g (f k) - g 0‖ ≤ (K : ℝ) * ‖f k‖ := by
      simpa only [dist_eq_norm, sub_zero] using hg.dist_le_mul (f k) 0
    calc ‖(g ∘ f) k‖ = ‖(g (f k) - g 0) + g 0‖ := by simp
      _ ≤ ‖g (f k) - g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * ‖f k‖ + ‖g 0‖ := by linarith
  · have hlip : |birthDeathDiff (g ∘ f) k| ≤ (K : ℝ) * |birthDeathDiff f k| := by
      simpa only [birthDeathDiff_apply, Function.comp_apply, Real.dist_eq] using
        hg.dist_le_mul (f (k + 1)) (f k)
    have hsq : birthDeathDiff (g ∘ f) k ^ 2 ≤ (K : ℝ) ^ 2 * birthDeathDiff f k ^ 2 := by
      simpa only [← sq, sq_abs, mul_pow] using mul_le_mul hlip hlip (abs_nonneg _) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hsq (measureReal_nonneg (μ := μ) (s := {k}))]

private lemma summable_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun k : ℕ ↦ μ.real {k}) := by
  have hint : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μ := integrable_const 1
  rw [← Measure.sum_smul_dirac μ, integrable_sum_dirac_iff fun k ↦ measure_ne_top μ {k}] at hint
  simpa only [norm_one, mul_one, measureReal_def] using hint

/-- Every bounded function $f : \mathbb{N} \to \mathbb{R}$ belongs to
`PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain` under any finite measure $\mu$. -/
theorem inBirthDeathDirichletDomain_of_bdd {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℕ → ℝ}
    {C : ℝ} (hf : ∀ k, |f k| ≤ C) : InBirthDeathDirichletDomain μ f := by
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  refine ⟨MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun k ↦ by simpa only [Real.norm_eq_abs] using hf k),
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg) (fun k ↦ ?_)
      ((summable_measureReal_singleton μ).mul_left ((2 * C) ^ 2))⟩
  have hdiff : |birthDeathDiff f k| ≤ 2 * C :=
    (abs_sub _ _).trans ((add_le_add (hf (k + 1)) (hf k)).trans_eq (by ring))
  have hsq : birthDeathDiff f k ^ 2 ≤ (2 * C) ^ 2 := by
    simpa only [← sq, sq_abs] using mul_le_mul hdiff hdiff (abs_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right hsq measureReal_nonneg

/-- Every finite-jump function belongs to
`PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain` under any finite measure $\mu$ on
$\mathbb{N}$. -/
theorem HasFiniteJumps.inBirthDeathDirichletDomain {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf : HasFiniteJumps f) : InBirthDeathDirichletDomain μ f := by
  obtain ⟨C, hC⟩ := (hf.comp abs).bddAbove_range
  exact inBirthDeathDirichletDomain_of_bdd fun k ↦ hC ⟨k, rfl⟩

/-- The bilinear birth–death Dirichlet form
$\mathcal{E}(f, g) = \sum_{k=0}^\infty Df(k)\,Dg(k)\,\mu(\{k\})$ on $\mathbb{N}$. -/
def birthDeathDirichletForm (μ : Measure ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, birthDeathDiff f k * birthDeathDiff g k * μ.real {k}

theorem birthDeathDirichletForm_def (μ : Measure ℕ) (f g : ℕ → ℝ) :
    birthDeathDirichletForm μ f g =
      ∑' k : ℕ, birthDeathDiff f k * birthDeathDiff g k * μ.real {k} := by rfl

/-- Cauchy–Schwarz summability of $k \mapsto Df(k)\,Dg(k)\,\mu(\{k\})$ for any
$f, g \in \mathcal{H}$. -/
theorem summable_birthDeathDiff_mul_of_inDomain {μ : Measure ℕ} {f g : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) (hg : InBirthDeathDirichletDomain μ g) :
    Summable (fun k : ℕ ↦ birthDeathDiff f k * birthDeathDiff g k * μ.real {k}) := by
  refine Summable.of_norm_bounded ((hf.2.add hg.2).div_const 2) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
  have hamgm : |birthDeathDiff f k| * |birthDeathDiff g k| ≤
      (birthDeathDiff f k ^ 2 + birthDeathDiff g k ^ 2) / 2 := by
    nlinarith [sq_nonneg (|birthDeathDiff f k| - |birthDeathDiff g k|),
      sq_abs (birthDeathDiff f k), sq_abs (birthDeathDiff g k)]
  linarith [mul_le_mul_of_nonneg_right hamgm (measureReal_nonneg (μ := μ) (s := {k}))]

/-- Symmetry $\mathcal{E}(f, g) = \mathcal{E}(g, f)$ of
`PaperLib.ProbabilityTheory.birthDeathDirichletForm`. -/
theorem birthDeathDirichletForm_comm (μ : Measure ℕ) (f g : ℕ → ℝ) :
    birthDeathDirichletForm μ f g = birthDeathDirichletForm μ g f := by
  simp only [birthDeathDirichletForm_def, mul_comm (birthDeathDiff f _)]

/-- Nonnegativity $\mathcal{E}(f, f) \ge 0$ of the quadratic birth–death Dirichlet form. -/
theorem birthDeathDirichletForm_self_nonneg (μ : Measure ℕ) (f : ℕ → ℝ) :
    0 ≤ birthDeathDirichletForm μ f f :=
  tsum_nonneg fun _ ↦ mul_nonneg (mul_self_nonneg _) measureReal_nonneg

@[simp]
theorem birthDeathDirichletForm_const_left (μ : Measure ℕ) (c : ℝ) (g : ℕ → ℝ) :
    birthDeathDirichletForm μ (fun _ ↦ c) g = 0 := by simp [birthDeathDirichletForm_def]

@[simp]
theorem birthDeathDirichletForm_const_right (μ : Measure ℕ) (f : ℕ → ℝ) (c : ℝ) :
    birthDeathDirichletForm μ f (fun _ ↦ c) = 0 := by simp [birthDeathDirichletForm_def]

/-- Quadratic representation $\mathcal{E}(f, f) = \sum_{k=0}^\infty (Df(k))^2 \mu(\{k\})$ of
`PaperLib.ProbabilityTheory.birthDeathDirichletForm`. -/
theorem birthDeathDirichletForm_self_eq_tsum_sq (μ : Measure ℕ) (f : ℕ → ℝ) :
    birthDeathDirichletForm μ f f = ∑' k : ℕ, birthDeathDiff f k ^ 2 * μ.real {k} := by
  rw [birthDeathDirichletForm_def]
  congr 1 with k; ring

/-- Post-composition with a $K$-Lipschitz map contracts the quadratic birth–death Dirichlet form by
at most $K^2$. -/
theorem birthDeathDirichletForm_comp_lipschitzWith_le {μ : Measure ℕ} [IsFiniteMeasure μ]
    {f : ℕ → ℝ} (hf : InBirthDeathDirichletDomain μ f) {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) :
    birthDeathDirichletForm μ (g ∘ f) (g ∘ f) ≤
      (K : ℝ) ^ 2 * birthDeathDirichletForm μ f f := by
  rw [birthDeathDirichletForm_self_eq_tsum_sq, birthDeathDirichletForm_self_eq_tsum_sq,
    ← tsum_mul_left]
  refine (hf.comp_lipschitzWith hg).2.tsum_le_tsum (fun k ↦ ?_) (hf.2.mul_left ((K : ℝ) ^ 2))
  have hlip : |birthDeathDiff (g ∘ f) k| ≤ (K : ℝ) * |birthDeathDiff f k| := by
    simpa only [birthDeathDiff_apply, Function.comp_apply, Real.dist_eq] using
      hg.dist_le_mul (f (k + 1)) (f k)
  have hsq : birthDeathDiff (g ∘ f) k ^ 2 ≤ (K : ℝ) ^ 2 * birthDeathDiff f k ^ 2 := by
    simpa only [← sq, sq_abs, mul_pow] using mul_le_mul hlip hlip (abs_nonneg _) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hsq (measureReal_nonneg (μ := μ) (s := {k}))]

/-- For $f \in \mathcal{H}$ under a finite measure $\mu$, casting $\mathcal{E}(f, f)$ to
$\mathbb{R}_{\ge 0}^\infty$ recovers `PaperLib.ProbabilityTheory.birthDeathExtEnergy`. -/
theorem ofReal_birthDeathDirichletForm_self {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) :
    ENNReal.ofReal (birthDeathDirichletForm μ f f) = birthDeathExtEnergy μ f := by
  rw [birthDeathDirichletForm_self_eq_tsum_sq, birthDeathExtEnergy_eq_tsum_ofReal,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg) hf.2]

/-- Left additivity of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` on
`PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`. -/
theorem birthDeathDirichletForm_add_left {μ : Measure ℕ} {f₁ f₂ g : ℕ → ℝ}
    (hf₁ : InBirthDeathDirichletDomain μ f₁) (hf₂ : InBirthDeathDirichletDomain μ f₂)
    (hg : InBirthDeathDirichletDomain μ g) :
    birthDeathDirichletForm μ (f₁ + f₂) g =
      birthDeathDirichletForm μ f₁ g + birthDeathDirichletForm μ f₂ g := by
  rw [birthDeathDirichletForm_def, birthDeathDirichletForm_def, birthDeathDirichletForm_def,
    ← (summable_birthDeathDiff_mul_of_inDomain hf₁ hg).tsum_add
      (summable_birthDeathDiff_mul_of_inDomain hf₂ hg)]
  congr 1 with k; rw [birthDeathDiff_add]; ring

/-- Right additivity of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` on
`PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`. -/
theorem birthDeathDirichletForm_add_right {μ : Measure ℕ} {f g₁ g₂ : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) (hg₁ : InBirthDeathDirichletDomain μ g₁)
    (hg₂ : InBirthDeathDirichletDomain μ g₂) :
    birthDeathDirichletForm μ f (g₁ + g₂) =
      birthDeathDirichletForm μ f g₁ + birthDeathDirichletForm μ f g₂ := by
  rw [birthDeathDirichletForm_comm, birthDeathDirichletForm_add_left hg₁ hg₂ hf,
    birthDeathDirichletForm_comm μ g₁ f, birthDeathDirichletForm_comm μ g₂ f]

/-- Left subtractivity of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` on
`PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`. -/
theorem birthDeathDirichletForm_sub_left {μ : Measure ℕ} {f₁ f₂ g : ℕ → ℝ}
    (hf₁ : InBirthDeathDirichletDomain μ f₁) (hf₂ : InBirthDeathDirichletDomain μ f₂)
    (hg : InBirthDeathDirichletDomain μ g) :
    birthDeathDirichletForm μ (f₁ - f₂) g =
      birthDeathDirichletForm μ f₁ g - birthDeathDirichletForm μ f₂ g := by
  rw [birthDeathDirichletForm_def, birthDeathDirichletForm_def, birthDeathDirichletForm_def,
    ← (summable_birthDeathDiff_mul_of_inDomain hf₁ hg).tsum_sub
      (summable_birthDeathDiff_mul_of_inDomain hf₂ hg)]
  congr 1 with k; rw [birthDeathDiff_sub]; ring

/-- Right subtractivity of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` on
`PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain`. -/
theorem birthDeathDirichletForm_sub_right {μ : Measure ℕ} {f g₁ g₂ : ℕ → ℝ}
    (hf : InBirthDeathDirichletDomain μ f) (hg₁ : InBirthDeathDirichletDomain μ g₁)
    (hg₂ : InBirthDeathDirichletDomain μ g₂) :
    birthDeathDirichletForm μ f (g₁ - g₂) =
      birthDeathDirichletForm μ f g₁ - birthDeathDirichletForm μ f g₂ := by
  rw [birthDeathDirichletForm_comm, birthDeathDirichletForm_sub_left hg₁ hg₂ hf,
    birthDeathDirichletForm_comm μ g₁ f, birthDeathDirichletForm_comm μ g₂ f]

/-- Left scalar linearity of `PaperLib.ProbabilityTheory.birthDeathDirichletForm`. -/
theorem birthDeathDirichletForm_const_mul_left (μ : Measure ℕ) (c : ℝ) (f g : ℕ → ℝ) :
    birthDeathDirichletForm μ (fun k ↦ c * f k) g = c * birthDeathDirichletForm μ f g := by
  rw [birthDeathDirichletForm_def, birthDeathDirichletForm_def, ← tsum_mul_left]
  congr 1 with k; rw [birthDeathDiff_const_mul]; ring

/-- Right scalar linearity of `PaperLib.ProbabilityTheory.birthDeathDirichletForm`. -/
theorem birthDeathDirichletForm_const_mul_right (μ : Measure ℕ) (f : ℕ → ℝ) (c : ℝ) (g : ℕ → ℝ) :
    birthDeathDirichletForm μ f (fun k ↦ c * g k) = c * birthDeathDirichletForm μ f g := by
  rw [birthDeathDirichletForm_comm, birthDeathDirichletForm_const_mul_left,
    birthDeathDirichletForm_comm]

/-- Left translation invariance of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` under
adding a constant. -/
theorem birthDeathDirichletForm_add_const_left (μ : Measure ℕ) (f : ℕ → ℝ) (c : ℝ) (g : ℕ → ℝ) :
    birthDeathDirichletForm μ (fun k ↦ f k + c) g = birthDeathDirichletForm μ f g := by
  simp_rw [birthDeathDirichletForm_def, birthDeathDiff_add_const]

/-- Right translation invariance of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` under
adding a constant. -/
theorem birthDeathDirichletForm_add_const_right (μ : Measure ℕ) (f g : ℕ → ℝ) (c : ℝ) :
    birthDeathDirichletForm μ f (fun k ↦ g k + c) = birthDeathDirichletForm μ f g := by
  simp_rw [birthDeathDirichletForm_def, birthDeathDiff_add_const]

/-- Left translation invariance of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` under
subtracting a constant. -/
theorem birthDeathDirichletForm_sub_const_left (μ : Measure ℕ) (f : ℕ → ℝ) (c : ℝ) (g : ℕ → ℝ) :
    birthDeathDirichletForm μ (fun k ↦ f k - c) g = birthDeathDirichletForm μ f g := by
  simp_rw [birthDeathDirichletForm_def, birthDeathDiff_sub_const]

/-- Right translation invariance of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` under
subtracting a constant. -/
theorem birthDeathDirichletForm_sub_const_right (μ : Measure ℕ) (f g : ℕ → ℝ) (c : ℝ) :
    birthDeathDirichletForm μ f (fun k ↦ g k - c) = birthDeathDirichletForm μ f g := by
  simp_rw [birthDeathDirichletForm_def, birthDeathDiff_sub_const]

/-- Finite-sum reduction of `PaperLib.ProbabilityTheory.birthDeathDirichletForm` when either
argument is constant on $[N, \infty)$. -/
theorem birthDeathDirichletForm_eq_sum_range_of_eq_on_Ici (μ : Measure ℕ) {f g : ℕ → ℝ} {N : ℕ}
    (h : (∀ k ≥ N, f k = f N) ∨ (∀ k ≥ N, g k = g N)) :
    birthDeathDirichletForm μ f g =
      ∑ k ∈ Finset.range N, birthDeathDiff f k * birthDeathDiff g k * μ.real {k} := by
  rw [birthDeathDirichletForm_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hkN : N ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
  rcases h with hf | hg
  · rw [birthDeathDiff_eq_zero_of_eq_on_Ici hf hkN, zero_mul, zero_mul]
  · rw [birthDeathDiff_eq_zero_of_eq_on_Ici hg hkN, mul_zero, zero_mul]

/-- For a finite measure $\mu$ on $\mathbb{N}$ with full support ($\mu(\{k\}) \neq 0$ for all $k$),
a function $f \in \mathcal{H}$ has zero Dirichlet energy $\mathcal{E}(f, f) = 0$ if and only if $f$
is constant. -/
theorem birthDeathDirichletForm_self_eq_zero_iff {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {f : ℕ → ℝ} (hf : InBirthDeathDirichletDomain μ f) :
    birthDeathDirichletForm μ f f = 0 ↔ ∀ k, f k = f 0 := by
  constructor
  · intro h0
    have hsq : (fun k : ℕ ↦ birthDeathDiff f k * birthDeathDiff f k * μ.real {k}) =
        fun k : ℕ ↦ birthDeathDiff f k ^ 2 * μ.real {k} := by ext k; ring
    rw [birthDeathDirichletForm_def, hsq] at h0
    have hstep (k : ℕ) : f (k + 1) = f k := by
      have hterm : birthDeathDiff f k ^ 2 * μ.real {k} = 0 :=
        le_antisymm (h0 ▸ hf.2.le_tsum k fun j _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg)
          (mul_nonneg (sq_nonneg _) measureReal_nonneg)
      have hμk : μ.real {k} ≠ 0 := (ENNReal.toReal_pos (hsupp k) (measure_ne_top μ {k})).ne'
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_right hμk),
        birthDeathDiff_apply f k]
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k, ih]
  · intro hconst
    rw [funext hconst, birthDeathDirichletForm_const_left]

end DirichletForm

/-! ### Discrete Hardy, birth–death Poincaré, and Muckenhoupt–Miclo constants -/

section InequalitiesAndConstants

private lemma integral_eq_tsum_measureReal {μ : Measure ℕ} [IsFiniteMeasure μ] (g : ℕ → ℝ) :
    ∫ l, g l ∂μ = ∑' l : ℕ, g l * μ.real {l} := by
  conv_lhs => rw [← Measure.sum_smul_dirac μ]
  rw [integral_sum_dirac fun l ↦ measure_ne_top μ {l}]
  congr 1 with l; rw [smul_eq_mul, mul_comm, measureReal_def]

/-- Predicate asserting that $\mu$ satisfies the discrete Hardy inequality on $\mathbb{N}$ with
constant $C \ge 0$: $\int (f(l) - f(0))^2\,d\mu(l) \le C\,\mathcal{E}(f, f)$ for all
$f \in \mathcal{H}$. -/
def SatisfiesDiscreteHardy (μ : Measure ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f →
    ∫ l, (f l - f 0) ^ 2 ∂μ ≤ C * birthDeathDirichletForm μ f f

theorem satisfiesDiscreteHardy_def (μ : Measure ℕ) (C : ℝ) :
    SatisfiesDiscreteHardy μ C = (0 ≤ C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f →
      ∫ l, (f l - f 0) ^ 2 ∂μ ≤ C * birthDeathDirichletForm μ f f) := by rfl

@[grind =]
theorem satisfiesDiscreteHardy_iff {μ : Measure ℕ} {C : ℝ} :
    SatisfiesDiscreteHardy μ C ↔ 0 ≤ C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f →
      ∫ l, (f l - f 0) ^ 2 ∂μ ≤ C * birthDeathDirichletForm μ f f := by rfl

/-- Series reformulation of `PaperLib.ProbabilityTheory.SatisfiesDiscreteHardy` under a finite
measure $\mu$ on $\mathbb{N}$. -/
theorem satisfiesDiscreteHardy_iff_tsum {μ : Measure ℕ} [IsFiniteMeasure μ] {C : ℝ} :
    SatisfiesDiscreteHardy μ C ↔ 0 ≤ C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f →
      ∑' l : ℕ, (f l - f 0) ^ 2 * μ.real {l} ≤ C * birthDeathDirichletForm μ f f := by
  rw [satisfiesDiscreteHardy_iff]; simp_rw [integral_eq_tsum_measureReal]

/-- Pointwise series estimate
$\sum_{l=0}^\infty (f(l) - f(0))^2 \mu(\{l\}) \le C\,\mathcal{E}(f, f)$ for any
$f \in \mathcal{H}$ when $\mu$ satisfies `PaperLib.ProbabilityTheory.SatisfiesDiscreteHardy`. -/
theorem SatisfiesDiscreteHardy.tsum_le {μ : Measure ℕ} [IsFiniteMeasure μ] {C : ℝ}
    (hH : SatisfiesDiscreteHardy μ C) {f : ℕ → ℝ} (hf : InBirthDeathDirichletDomain μ f) :
    ∑' l : ℕ, (f l - f 0) ^ 2 * μ.real {l} ≤ C * birthDeathDirichletForm μ f f :=
  (satisfiesDiscreteHardy_iff_tsum.mp hH).2 f hf

/-- Monotonicity of `PaperLib.ProbabilityTheory.SatisfiesDiscreteHardy` in the constant $C$. -/
theorem SatisfiesDiscreteHardy.mono {μ : Measure ℕ} {C C' : ℝ}
    (hH : SatisfiesDiscreteHardy μ C) (hCC' : C ≤ C') : SatisfiesDiscreteHardy μ C' :=
  ⟨hH.1.trans hCC', fun f hf ↦ (hH.2 f hf).trans
    (mul_le_mul_of_nonneg_right hCC' (birthDeathDirichletForm_self_nonneg μ f))⟩

/-- Any discrete Hardy constant $C$ for a fully supported probability measure $\mu$ on $\mathbb{N}$
is strictly positive ($C > 0$). -/
theorem SatisfiesDiscreteHardy.pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ} (hH : SatisfiesDiscreteHardy μ C) : 0 < C := by
  let f : ℕ → ℝ := fun l ↦ if l = 0 then 0 else 1
  have hfj : HasFiniteJumps f := ⟨1, fun k hk ↦ by simp [f, Nat.ne_of_gt hk]⟩
  have hE : birthDeathDirichletForm μ f f = μ.real {0} := by
    rw [birthDeathDirichletForm_eq_sum_range_of_eq_on_Ici μ (N := 1)
      (Or.inl fun k hk ↦ by simp [f, Nat.ne_of_gt hk]), Finset.sum_range_one]
    simp [f, birthDeathDiff_apply]
  have hsum : Summable (fun l : ℕ ↦ (f l - f 0) ^ 2 * μ.real {l}) :=
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg)
      (fun l ↦ by by_cases hl : l = 0 <;> simp [f, hl]) (summable_measureReal_singleton μ)
  have h1 : μ.real {1} ≤ ∑' l : ℕ, (f l - f 0) ^ 2 * μ.real {l} := by
    simpa [f] using hsum.le_tsum 1 fun l _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hbound : μ.real {1} ≤ C * μ.real {0} :=
    h1.trans ((hH.tsum_le hfj.inBirthDeathDirichletDomain).trans_eq (by rw [hE]))
  have hμ0 : 0 < μ.real {0} := ENNReal.toReal_pos (hsupp 0) (measure_ne_top μ {0})
  have hμ1 : 0 < μ.real {1} := ENNReal.toReal_pos (hsupp 1) (measure_ne_top μ {1})
  exact pos_of_mul_pos_left (hμ1.trans_le hbound) hμ0.le

/-- Predicate asserting that $\mu$ satisfies the birth–death Poincaré inequality on $\mathbb{N}$
with constant $C \ge 0$: $\mathrm{Var}_\mu(f) \le \frac{C}{2}\,\mathcal{E}(f, f)$ for all
$f \in \mathcal{H}$. -/
def SatisfiesBirthDeathPoincare (μ : Measure ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f →
    variance f μ ≤ (C / 2) * birthDeathDirichletForm μ f f

theorem satisfiesBirthDeathPoincare_def (μ : Measure ℕ) (C : ℝ) :
    SatisfiesBirthDeathPoincare μ C = (0 ≤ C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f →
      variance f μ ≤ (C / 2) * birthDeathDirichletForm μ f f) := by rfl

@[grind =]
theorem satisfiesBirthDeathPoincare_iff {μ : Measure ℕ} {C : ℝ} :
    SatisfiesBirthDeathPoincare μ C ↔ 0 ≤ C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f →
      variance f μ ≤ (C / 2) * birthDeathDirichletForm μ f f := by rfl

/-- Monotonicity of `PaperLib.ProbabilityTheory.SatisfiesBirthDeathPoincare` in the constant $C$. -/
theorem SatisfiesBirthDeathPoincare.mono {μ : Measure ℕ} {C C' : ℝ}
    (hP : SatisfiesBirthDeathPoincare μ C) (hCC' : C ≤ C') : SatisfiesBirthDeathPoincare μ C' :=
  ⟨hP.1.trans hCC', fun f hf ↦ (hP.2 f hf).trans
    (mul_le_mul_of_nonneg_right (by linarith) (birthDeathDirichletForm_self_nonneg μ f))⟩

/-- Any birth–death Poincaré constant $C$ for a fully supported probability measure $\mu$ on
$\mathbb{N}$ is strictly positive ($C > 0$). -/
theorem SatisfiesBirthDeathPoincare.pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ} (hP : SatisfiesBirthDeathPoincare μ C) : 0 < C := by
  let f : ℕ → ℝ := ({0} : Set ℕ).indicator 1
  have hfj : HasFiniteJumps f := ⟨1, fun k hk ↦ by simp [f, Nat.ne_of_gt hk]⟩
  have hf : InBirthDeathDirichletDomain μ f := hfj.inBirthDeathDirichletDomain
  have hE : birthDeathDirichletForm μ f f = μ.real {0} := by
    rw [birthDeathDirichletForm_eq_sum_range_of_eq_on_Ici μ (N := 1)
      (Or.inl fun k hk ↦ by simp [f, Nat.ne_of_gt hk]), Finset.sum_range_one]
    simp [f, birthDeathDiff_apply]
  have hfsq : f ^ 2 = f := by ext l; by_cases hl : l = 0 <;> simp [f, hl]
  have hfint : ∫ l, f l ∂μ = μ.real {0} := integral_indicator_one (measurableSet_singleton 0)
  have hvar : variance f μ = μ.real {0} * (1 - μ.real {0}) := by
    rw [variance_eq_sub hf.1, hfsq, hfint]; ring
  have hμ0 : 0 < μ.real {0} := ENNReal.toReal_pos (hsupp 0) (measure_ne_top μ {0})
  have hμ1 : 0 < μ.real {1} := ENNReal.toReal_pos (hsupp 1) (measure_ne_top μ {1})
  have hpair : μ.real {0} + μ.real {1} ≤ 1 := by
    have hle : μ.real (({0, 1} : Finset ℕ) : Set ℕ) ≤ μ.real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    rwa [← sum_measureReal_singleton, Finset.sum_pair zero_ne_one, probReal_univ] at hle
  have hbound := hP.2 f hf
  rw [hvar, hE] at hbound
  have hC2 : 0 < C / 2 := pos_of_mul_pos_left ((mul_pos hμ0 (by linarith)).trans_le hbound) hμ0.le
  linarith

/-- Optimal $[0, \infty]$-valued discrete Hardy constant
$\hat{C}_H = \sup_{f \in \mathcal{H},\,\mathcal{E}(f, f) > 0}
  \frac{\int (f(l) - f(0))^2\,d\mu(l)}{\mathcal{E}(f, f)}$. -/
def discreteHardyConst (μ : Measure ℕ) : ℝ≥0∞ :=
  ⨆ f : {f : ℕ → ℝ // InBirthDeathDirichletDomain μ f ∧ 0 < birthDeathDirichletForm μ f f},
    ENNReal.ofReal ((∫ l, (f.val l - f.val 0) ^ 2 ∂μ) / birthDeathDirichletForm μ f.val f.val)

theorem discreteHardyConst_def (μ : Measure ℕ) :
    discreteHardyConst μ =
      ⨆ f : {f : ℕ → ℝ // InBirthDeathDirichletDomain μ f ∧ 0 < birthDeathDirichletForm μ f f},
        ENNReal.ofReal ((∫ l, (f.val l -
          f.val 0) ^ 2 ∂μ) / birthDeathDirichletForm μ f.val f.val) := by rfl

/-- Optimal $[0, \infty]$-valued birth–death Poincaré constant
$\hat{C}_P = 2 \sup_{f \in \mathcal{H},\,\mathcal{E}(f, f) > 0}
  \frac{\mathrm{Var}_\mu(f)}{\mathcal{E}(f, f)}$. -/
def birthDeathPoincareConst (μ : Measure ℕ) : ℝ≥0∞ :=
  2 * ⨆ f : {f : ℕ → ℝ // InBirthDeathDirichletDomain μ f ∧ 0 < birthDeathDirichletForm μ f f},
    ENNReal.ofReal (variance f.val μ / birthDeathDirichletForm μ f.val f.val)

theorem birthDeathPoincareConst_def (μ : Measure ℕ) :
    birthDeathPoincareConst μ =
      2 * ⨆ f : {f : ℕ → ℝ // InBirthDeathDirichletDomain μ f ∧ 0 < birthDeathDirichletForm μ f f},
        ENNReal.ofReal (variance f.val μ / birthDeathDirichletForm μ f.val f.val) := by rfl

/-- Discrete Muckenhoupt–Miclo constant
$C_\mu = \sup_{k \ge 1} \mu([k, \infty)) \sum_{l=0}^{k-1} \mu(\{l\})^{-1} \in [0, \infty]$. -/
def muckenhouptMicloConst (μ : Measure ℕ) : ℝ≥0∞ :=
  ⨆ k : {k : ℕ // 1 ≤ k}, μ (Set.Ici k.val) * ∑ l ∈ Finset.range k.val, (μ {l})⁻¹

theorem muckenhouptMicloConst_def (μ : Measure ℕ) :
    muckenhouptMicloConst μ =
      ⨆ k : {k : ℕ // 1 ≤ k}, μ (Set.Ici k.val) * ∑ l ∈ Finset.range k.val, (μ {l})⁻¹ := by rfl

/-- Upper-bound characterization of `PaperLib.ProbabilityTheory.muckenhouptMicloConst` avoiding
subtype coercions. -/
theorem muckenhouptMicloConst_le_iff {μ : Measure ℕ} {c : ℝ≥0∞} :
    muckenhouptMicloConst μ ≤ c ↔
      ∀ k : ℕ, 1 ≤ k → μ (Set.Ici k) * ∑ l ∈ Finset.range k, (μ {l})⁻¹ ≤ c := by
  rw [muckenhouptMicloConst_def, iSup_le_iff, Subtype.forall]

/-- For a fully supported probability measure $\mu$ on $\mathbb{N}$ and $C \ge 0$, the optimal
constant bound $\hat{C}_H \le C$ holds if and only if $\mu$ satisfies the discrete Hardy inequality
with constant $C$. -/
theorem discreteHardyConst_le_ofReal_iff {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ} (hC : 0 ≤ C) :
    discreteHardyConst μ ≤ ENNReal.ofReal C ↔ SatisfiesDiscreteHardy μ C := by
  rw [discreteHardyConst_def, satisfiesDiscreteHardy_iff]
  constructor
  · intro hle
    refine ⟨hC, fun f hf ↦ ?_⟩
    rcases eq_or_lt_of_le (birthDeathDirichletForm_self_nonneg μ f) with h0 | hpos
    · simp [(birthDeathDirichletForm_self_eq_zero_iff hsupp hf).mp h0.symm, ← h0]
    · have hterm : ENNReal.ofReal ((∫ l, (f l - f 0) ^ 2 ∂μ) / birthDeathDirichletForm μ f f) ≤
          ENNReal.ofReal C :=
        (le_iSup (fun g : {g : ℕ → ℝ //
            InBirthDeathDirichletDomain μ g ∧ 0 < birthDeathDirichletForm μ g g} ↦
          ENNReal.ofReal ((∫ l, (g.val l -
            g.val 0) ^ 2 ∂μ) / birthDeathDirichletForm μ g.val g.val))
          ⟨f, hf, hpos⟩).trans hle
      exact (div_le_iff₀ hpos).mp ((ENNReal.ofReal_le_ofReal_iff hC).mp hterm)
  · rintro ⟨_, hH⟩
    exact iSup_le fun f ↦
      ENNReal.ofReal_le_ofReal ((div_le_iff₀ f.property.2).mpr (hH f.val f.property.1))

/-- For a fully supported probability measure $\mu$ on $\mathbb{N}$ and $C \ge 0$, the optimal
constant bound $\hat{C}_P \le C$ holds if and only if $\mu$ satisfies the birth–death Poincaré
inequality with constant $C$. -/
theorem birthDeathPoincareConst_le_ofReal_iff {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ} (hC : 0 ≤ C) :
    birthDeathPoincareConst μ ≤ ENNReal.ofReal C ↔ SatisfiesBirthDeathPoincare μ C := by
  have hC2 : ENNReal.ofReal C = 2 * ENNReal.ofReal (C / 2) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul zero_le_two]; ring_nf
  rw [birthDeathPoincareConst_def, hC2,
    ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num), satisfiesBirthDeathPoincare_iff]
  constructor
  · intro hle
    refine ⟨hC, fun f hf ↦ ?_⟩
    rcases eq_or_lt_of_le (birthDeathDirichletForm_self_nonneg μ f) with h0 | hpos
    · rw [funext ((birthDeathDirichletForm_self_eq_zero_iff hsupp hf).mp h0.symm),
        birthDeathDirichletForm_const_left, mul_zero]
      exact (by simpa using
        variance_add_const (X := (0 : ℕ → ℝ)) aestronglyMeasurable_zero (f 0) :
        variance (fun _ : ℕ ↦ f 0) μ = 0).le
    · have hterm : ENNReal.ofReal (variance f μ / birthDeathDirichletForm μ f f) ≤
          ENNReal.ofReal (C / 2) :=
        (le_iSup (fun g : {g : ℕ → ℝ //
            InBirthDeathDirichletDomain μ g ∧ 0 < birthDeathDirichletForm μ g g} ↦
          ENNReal.ofReal (variance g.val μ / birthDeathDirichletForm μ g.val g.val))
          ⟨f, hf, hpos⟩).trans hle
      exact (div_le_iff₀ hpos).mp ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hterm)
  · rintro ⟨_, hP⟩
    exact iSup_le fun f ↦
      ENNReal.ofReal_le_ofReal ((div_le_iff₀ f.property.2).mpr (hP f.val f.property.1))

/-- For any fully supported probability measure $\mu$ on $\mathbb{N}$, the discrete
Muckenhoupt–Miclo constant $C_\mu$ is strictly positive. -/
theorem muckenhouptMicloConst_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) : 0 < muckenhouptMicloConst μ := by
  rw [muckenhouptMicloConst_def]
  refine lt_of_lt_of_le ?_ (le_iSup (fun k : {k : ℕ // 1 ≤ k} ↦
    μ (Set.Ici k.val) * ∑ l ∈ Finset.range k.val, (μ {l})⁻¹) ⟨1, le_rfl⟩)
  rw [Finset.sum_range_one]
  have hIci : μ (Set.Ici 1) ≠ 0 := fun h0 ↦
    hsupp 1 (measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)) h0)
  exact pos_iff_ne_zero.mpr (mul_ne_zero hIci (ENNReal.inv_ne_zero.mpr (measure_ne_top μ {0})))

end InequalitiesAndConstants

/-! ### Hardy–Poincaré comparison and benchmark witnesses -/

section ComparisonAndBenchmarks

private lemma variance_le_integral_sub_sq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {f : ℕ → ℝ} (hf : MemLp f 2 μ) (c : ℝ) : variance f μ ≤ ∫ l, (f l - c) ^ 2 ∂μ := by
  have hshift : variance f μ = variance (fun l ↦ f l + -c) μ :=
    (variance_add_const hf.aestronglyMeasurable (-c)).symm
  have hlp : MemLp (fun l ↦ f l + -c) 2 μ := hf.add (memLp_const (-c))
  rw [hshift, variance_eq_sub hlp]
  have hnn : 0 ≤ (∫ l, (f l + -c) ∂μ) ^ 2 := sq_nonneg _
  have heq : ∫ l, ((fun l ↦ f l + -c) ^ 2) l ∂μ = ∫ l, (f l - c) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun l ↦ by simp [sub_eq_add_neg])
  linarith

private lemma measureReal_zero_mul_integral_sub_zero_sq_le_variance {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {f : ℕ → ℝ} (hf : MemLp f 2 μ) :
    μ.real {0} * ∫ l, (f l - f 0) ^ 2 ∂μ ≤ variance f μ := by
  let g : ℕ → ℝ := fun l ↦ f l - f 0
  have hg : MemLp g 2 μ := hf.sub (memLp_const (f 0))
  have hg0 : g 0 = 0 := sub_self (f 0)
  have hvar : variance f μ = (∫ l, g l ^ 2 ∂μ) - (∫ l, g l ∂μ) ^ 2 := by
    have hshift : variance f μ = variance g μ := by
      simpa only [g, sub_eq_add_neg] using (variance_add_const hf.aestronglyMeasurable (-f 0)).symm
    rw [hshift, variance_eq_sub hg]; rfl
  let s : Set ℕ := ({0} : Set ℕ)ᶜ
  let ind : ℕ → ℝ := s.indicator 1
  have hind_lp : MemLp ind 2 μ :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun l ↦ by by_cases hl : l = 0 <;> simp [ind, s, hl])
  have hind_int : ∫ l, ind l ∂μ = 1 - μ.real {0} := by
    change ∫ l, s.indicator 1 l ∂μ = 1 - μ.real {0}
    rw [integral_indicator_one (measurableSet_singleton 0).compl,
      probReal_compl_eq_one_sub (measurableSet_singleton 0)]
  set a : ℝ := 1 - μ.real {0}
  set b : ℝ := ∫ l, g l ∂μ
  have ha_eq : a = μ.real s := (probReal_compl_eq_one_sub (measurableSet_singleton 0)).symm
  have ha_nn : 0 ≤ a := ha_eq ▸ measureReal_nonneg
  have hcs : b ^ 2 ≤ a * ∫ l, g l ^ 2 ∂μ := by
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have htr : (μ s).toReal = 0 := by rw [← measureReal_def, ← ha_eq, ← ha0]
      have hμs : μ s = 0 :=
        (ENNReal.toReal_eq_zero_iff (μ s)).mp htr |>.resolve_right (measure_ne_top μ s)
      have hgae : g =ᵐ[μ] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun l hl ↦ ?_) hμs
        intro hl0
        rcases Set.mem_singleton_iff.mp hl0 with rfl; exact hl hg0
      have hb0 : b = 0 := by simpa [b] using integral_congr_ae hgae
      simp [hb0, ← ha0]
    · let q : ℕ → ℝ := fun l ↦ a * g l - b * ind l
      have hq_nn : 0 ≤ ∫ l, q l ^ 2 ∂μ := integral_nonneg fun l ↦ sq_nonneg (q l)
      have hpw : (fun l ↦ q l ^ 2) =
          fun l ↦ (a ^ 2 * g l ^ 2 - 2 * a * b * g l) + b ^ 2 * ind l := by
        ext l
        by_cases hl : l = 0
        · simp [q, ind, s, hl, hg0]
        · simp [q, ind, s, hl]; ring
      have hg_int : Integrable g μ := hg.integrable one_le_two
      have hgsq_int : Integrable (fun l ↦ g l ^ 2) μ := hg.integrable_sq
      have hsub_int : Integrable (fun l ↦ a ^ 2 * g l ^ 2 - 2 * a * b * g l) μ :=
        (hgsq_int.const_mul (a ^ 2)).sub (hg_int.const_mul (2 * a * b))
      have hint_eq : ∫ l, q l ^ 2 ∂μ =
          a ^ 2 * (∫ l, g l ^ 2 ∂μ) - 2 * a * b * b + b ^ 2 * a := by
        rw [hpw, integral_add hsub_int ((hind_lp.integrable one_le_two).const_mul (b ^ 2)),
          integral_sub (hgsq_int.const_mul (a ^ 2)) (hg_int.const_mul (2 * a * b)),
          integral_const_mul, integral_const_mul, integral_const_mul, hind_int]
      have hprod : 0 ≤ a * (a * (∫ l, g l ^ 2 ∂μ) - b ^ 2) := by linarith
      nlinarith [nonneg_of_mul_nonneg_right hprod ha_pos]
  rw [hvar]
  have hid : μ.real {0} * (∫ l, g l ^ 2 ∂μ) = (∫ l, g l ^ 2 ∂μ) - a * (∫ l, g l ^ 2 ∂μ) := by
    ring
  linarith

/-- Upper Hardy–Poincaré comparison $\hat{C}_P \le 2 \hat{C}_H$ for any probability measure $\mu$ on
$\mathbb{N}$. -/
theorem birthDeathPoincareConst_le_two_mul_discreteHardyConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] :
    birthDeathPoincareConst μ ≤ 2 * discreteHardyConst μ := by
  rw [birthDeathPoincareConst_def, discreteHardyConst_def]
  refine mul_le_mul_right (iSup_le fun f ↦ le_iSup_of_le f (ENNReal.ofReal_le_ofReal ?_)) 2
  exact div_le_div_of_nonneg_right (variance_le_integral_sub_sq f.property.1.1
    (f.val 0)) f.property.2.le

/-- Lower Hardy–Poincaré comparison $2 \mu(\{0\}) \hat{C}_H \le \hat{C}_P$ for any probability
measure $\mu$ on $\mathbb{N}$. -/
theorem two_mul_discreteHardyConst_le_birthDeathPoincareConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] :
    2 * μ {0} * discreteHardyConst μ ≤ birthDeathPoincareConst μ := by
  rw [birthDeathPoincareConst_def, discreteHardyConst_def, mul_assoc, ENNReal.mul_iSup]
  gcongr with f
  have hμ0 : μ {0} = ENNReal.ofReal (μ.real {0}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {0})]
  rw [hμ0, ← ENNReal.ofReal_mul measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (measureReal_zero_mul_integral_sub_zero_sq_le_variance f.property.1.1) f.property.2.le

/-- If $\mu$ satisfies the discrete Hardy inequality with constant $C$, then $\mu$ satisfies the
birth–death Poincaré inequality with constant $2 C$. -/
theorem SatisfiesDiscreteHardy.satisfiesBirthDeathPoincare {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {C : ℝ} (hH : SatisfiesDiscreteHardy μ C) :
    SatisfiesBirthDeathPoincare μ (2 * C) := by
  refine ⟨by linarith [hH.1], fun f hf ↦ ?_⟩
  calc variance f μ ≤ ∫ l, (f l - f 0) ^ 2 ∂μ := variance_le_integral_sub_sq hf.1 (f 0)
    _ ≤ C * birthDeathDirichletForm μ f f := hH.2 f hf
    _ = (2 * C / 2) * birthDeathDirichletForm μ f f := by ring

/-- For a fully supported probability measure $\mu$ on $\mathbb{N}$, any birth–death Poincaré
constant $C$ bounds $\hat{C}_H \le C / (2 \mu(\{0\}))$. -/
theorem discreteHardyConst_le_of_satisfiesBirthDeathPoincare {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ}
    (hP : SatisfiesBirthDeathPoincare μ C) :
    discreteHardyConst μ ≤ ENNReal.ofReal (C / (2 * μ.real {0})) := by
  have hμ0_pos : 0 < μ.real {0} := ENNReal.toReal_pos (hsupp 0) (measure_ne_top μ {0})
  have hfac_eq : 2 * μ {0} = ENNReal.ofReal (2 * μ.real {0}) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ENNReal.ofReal_mul zero_le_two, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ {0})]
  have hfac_ne0 : 2 * μ {0} ≠ 0 := mul_ne_zero (by norm_num) (hsupp 0)
  have hfac_top : 2 * μ {0} ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ {0})
  rw [← ENNReal.mul_le_mul_iff_right hfac_ne0 hfac_top]
  refine two_mul_discreteHardyConst_le_birthDeathPoincareConst.trans
    (((birthDeathPoincareConst_le_ofReal_iff hsupp hP.1).mpr hP).trans_eq ?_)
  rw [hfac_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [hμ0_pos.ne']

/-- For a fully supported probability measure $\mu$ on $\mathbb{N}$, if $\mu$ satisfies the
birth–death Poincaré inequality with constant $C$, then $\mu$ satisfies the discrete Hardy
inequality with constant $C / (2 \mu(\{0\}))$. -/
theorem SatisfiesBirthDeathPoincare.satisfiesDiscreteHardy {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ}
    (hP : SatisfiesBirthDeathPoincare μ C) :
    SatisfiesDiscreteHardy μ (C / (2 * μ.real {0})) := by
  have hμ0_pos : 0 < μ.real {0} := ENNReal.toReal_pos (hsupp 0) (measure_ne_top μ {0})
  exact (discreteHardyConst_le_ofReal_iff hsupp (div_nonneg hP.1 (by positivity))).mp
    (discreteHardyConst_le_of_satisfiesBirthDeathPoincare hsupp hP)

/-- A fully supported probability measure on $\mathbb{N}$ satisfies the birth–death Poincaré
inequality with some finite constant if and only if it satisfies the discrete Hardy inequality with
some finite constant. -/
theorem exists_satisfiesBirthDeathPoincare_iff_exists_satisfiesDiscreteHardy {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) :
    (∃ C, SatisfiesBirthDeathPoincare μ C) ↔ (∃ C, SatisfiesDiscreteHardy μ C) :=
  ⟨fun ⟨_, hP⟩ ↦ ⟨_, hP.satisfiesDiscreteHardy hsupp⟩,
    fun ⟨_, hH⟩ ↦ ⟨_, hH.satisfiesBirthDeathPoincare⟩⟩

/-! #### Positive benchmark witness: geometric distribution -/

/-- For an interior parameter $0 < p < 1$, `ProbabilityTheory.geometricMeasure` has full support on
$\mathbb{N}$. -/
theorem geometricMeasure_singleton_ne_zero {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (k : ℕ) : geometricMeasure p {k} ≠ 0 := by
  have hp_ne0 : p ≠ 0 := by intro h; simp [h] at hp0
  rw [geometricMeasure_singleton hp_ne0]
  exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos (sub_pos.mpr hp1) k) hp0)).ne'

/-- Explicit upper bound $C_\mu \le \frac{1 - p}{p^2}$ on the discrete Muckenhoupt–Miclo constant of
`ProbabilityTheory.geometricMeasure` for $0 < p < 1$. -/
theorem muckenhouptMicloConst_geometricMeasure_le {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    muckenhouptMicloConst (geometricMeasure p) ≤
      ENNReal.ofReal ((1 - (p : ℝ)) / (p : ℝ) ^ 2) := by
  have hp_ne0 : p ≠ 0 := by intro h; simp [h] at hp0
  set r : ℝ := 1 - (p : ℝ)
  have hr0 : 0 < r := sub_pos.mpr hp1
  rw [muckenhouptMicloConst_def]
  refine iSup_le fun k ↦ ?_
  have htail : geometricMeasure p (Set.Ici k.val) = ENNReal.ofReal (r ^ k.val) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (geometricMeasure p) (Set.Ici k.val)),
      ← measureReal_def]
    exact congrArg ENNReal.ofReal (TauCeti.Probability.geometricMeasure_real_Ici hp_ne0 k.val)
  have hsum : (∑ l ∈ Finset.range k.val, (geometricMeasure p {l})⁻¹) =
      ENNReal.ofReal (∑ l ∈ Finset.range k.val, (r ^ l * (p : ℝ))⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ ↦ inv_nonneg.mpr
      (mul_nonneg (pow_nonneg hr0.le l) hp0.le)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [geometricMeasure_singleton hp_ne0, ENNReal.ofReal_inv_of_pos (mul_pos (pow_pos hr0 l) hp0)]
  rw [htail, hsum, ← ENNReal.ofReal_mul (pow_nonneg hr0.le k.val)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hreflect : r ^ k.val * (∑ l ∈ Finset.range k.val, (r ^ l * (p : ℝ))⁻¹) =
      r * (p : ℝ)⁻¹ * ∑ j ∈ Finset.range k.val, r ^ j := by
    rw [Finset.mul_sum]
    have hcongr : (∑ l ∈ Finset.range k.val, r ^ k.val * (r ^ l * (p : ℝ))⁻¹) =
        ∑ l ∈ Finset.range k.val, r * (p : ℝ)⁻¹ * r ^ (k.val - 1 - l) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l < k.val := Finset.mem_range.mp hl
      have hexp : k.val = l + 1 + (k.val - 1 - l) := by omega
      have hrl : r ^ l ≠ 0 := (pow_pos hr0 l).ne'
      conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
      field_simp [hrl, hp0.ne']
    rw [hcongr, ← Finset.mul_sum, Finset.sum_range_reflect]
  have hgeom : (∑ j ∈ Finset.range k.val, r ^ j) * (p : ℝ) ≤ 1 := by
    have hp_eq : (p : ℝ) = 1 - r := by simp [r]
    rw [hp_eq, geom_sum_mul_neg]; linarith [pow_nonneg hr0.le k.val]
  have hsum_le : ∑ j ∈ Finset.range k.val, r ^ j ≤ (p : ℝ)⁻¹ :=
    ((le_inv_mul_iff₀' hp0).mpr (by linarith)).trans_eq (mul_one _)
  rw [hreflect]
  calc r * (p : ℝ)⁻¹ * ∑ j ∈ Finset.range k.val, r ^ j
      ≤ r * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hr0.le (inv_nonneg.mpr hp0.le))
    _ = r / (p : ℝ) ^ 2 := by field_simp [hp0.ne']

/-- Finiteness $C_\mu < \infty$ of `PaperLib.ProbabilityTheory.muckenhouptMicloConst` for
`ProbabilityTheory.geometricMeasure` with $0 < p < 1$. -/
theorem muckenhouptMicloConst_geometricMeasure_lt_top {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : muckenhouptMicloConst (geometricMeasure p) < ⊤ :=
  (muckenhouptMicloConst_geometricMeasure_le hp0 hp1).trans_lt ENNReal.ofReal_lt_top

private lemma sum_range_sum_range_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ l ∈ Finset.range N, ∑ j ∈ Finset.range l, F l j =
      ∑ j ∈ Finset.range N, ∑ l ∈ Finset.Ico (j + 1) N, F l j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib,
      Finset.sum_range_succ (n := N), Finset.Ico_self, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_Ico_succ_top (Finset.mem_range.mp hj)]

/-- Direct Cauchy–Schwarz proof that `ProbabilityTheory.geometricMeasure` ($0 < p < 1$) satisfies
the discrete Hardy inequality with explicit constant $\frac{1 - p}{(1 - \sqrt{1 - p})^2}$. -/
theorem satisfiesDiscreteHardy_geometricMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    SatisfiesDiscreteHardy (geometricMeasure p)
      ((1 - (p : ℝ)) / (1 - Real.sqrt (1 - (p : ℝ))) ^ 2) := by
  have hp_ne0 : p ≠ 0 := by intro h; simp [h] at hp0
  set r : ℝ := 1 - (p : ℝ)
  have hr0 : 0 < r := sub_pos.mpr hp1
  set s : ℝ := Real.sqrt r
  have hs0 : 0 < s := Real.sqrt_pos.mpr hr0
  have hsq_s : s ^ 2 = r := Real.sq_sqrt hr0.le
  have hs1 : s < 1 := by nlinarith [hsq_s, sub_lt_self (1 : ℝ) hp0]
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  set t : ℝ := Real.sqrt s
  have hsq_t : t ^ 2 = s := Real.sq_sqrt hs0.le
  have hgeom_s (m : ℕ) : ∑ k ∈ Finset.range m, s ^ k ≤ (1 - s)⁻¹ := by
    have h1 : (∑ k ∈ Finset.range m, s ^ k) * (1 - s) ≤ 1 := by
      rw [geom_sum_mul_neg]; linarith [pow_nonneg hs0.le m]
    exact ((le_inv_mul_iff₀' h1s).mpr (by linarith)).trans_eq (mul_one _)
  rw [satisfiesDiscreteHardy_iff_tsum]
  refine ⟨div_nonneg hr0.le (sq_nonneg _), fun f hf ↦ ?_⟩
  have hsum_lhs : Summable (fun l : ℕ ↦ (f l - f 0) ^ 2 * (geometricMeasure p).real {l}) := by
    have hint : Integrable (fun l ↦ (f l - f 0) ^ 2) (geometricMeasure p) :=
      (hf.1.sub (memLp_const (f 0))).integrable_sq
    rw [← Measure.sum_smul_dirac (geometricMeasure p),
      integrable_sum_dirac_iff fun l ↦ measure_ne_top _ {l}] at hint
    exact hint.congr fun l ↦ by rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm, measureReal_def]
  refine hsum_lhs.tsum_le_of_sum_range_le fun N ↦ ?_
  have hterm_le (l : ℕ) : (f l - f 0) ^ 2 * (geometricMeasure p).real {l} ≤
      (1 - s)⁻¹ * ∑ j ∈ Finset.range l, (p : ℝ) * s ^ (l + 1 + j) * birthDeathDiff f j ^ 2 := by
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have htel : t ^ (l - 1) * (f l - f 0) =
          ∑ j ∈ Finset.range l, t ^ (l - 1 - j) * (t ^ j * birthDeathDiff f j) := by
        rw [← sum_range_birthDeathDiff f l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjl : j < l := Finset.mem_range.mp hj
        have hexp : l - 1 - j + j = l - 1 := by omega
        rw [← mul_assoc, ← pow_add, hexp]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range l)
        (fun j ↦ t ^ (l - 1 - j)) (fun j ↦ t ^ j * birthDeathDiff f j)
      rw [← htel, mul_pow, ← pow_mul, mul_comm (l - 1) 2, pow_mul, hsq_t] at hcs
      have hcs_raw : s ^ (l - 1) * (f l - f 0) ^ 2 ≤
          (∑ j ∈ Finset.range l, s ^ (l - 1 - j)) *
            ∑ j ∈ Finset.range l, s ^ j * birthDeathDiff f j ^ 2 := by
        refine hcs.trans_eq ?_
        congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
        · rw [← pow_mul, mul_comm _ 2, pow_mul, hsq_t]
        · rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, hsq_t]
      have hrefl : ∑ j ∈ Finset.range l, s ^ (l - 1 - j) ≤ (1 - s)⁻¹ := by
        rw [Finset.sum_range_reflect]; exact hgeom_s l
      have hcs2 : s ^ (l - 1) * (f l - f 0) ^ 2 ≤
          (1 - s)⁻¹ * ∑ j ∈ Finset.range l, s ^ j * birthDeathDiff f j ^ 2 :=
        hcs_raw.trans (mul_le_mul_of_nonneg_right hrefl
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hs0.le j) (sq_nonneg _)))
      have hmul := mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hp0.le (pow_nonneg hs0.le (l + 1)))
      have hlhs : (p : ℝ) * s ^ (l + 1) * (s ^ (l - 1) * (f l - f 0) ^ 2) =
          (f l - f 0) ^ 2 * (geometricMeasure p).real {l} := by
        rw [geometricMeasure_real_singleton hp_ne0]
        have hexp : l + 1 + (l - 1) = 2 * l := by omega
        calc (p : ℝ) * s ^ (l + 1) * (s ^ (l - 1) * (f l - f 0) ^ 2)
            = (f l - f 0) ^ 2 * (s ^ (l + 1) * s ^ (l - 1) * (p : ℝ)) := by ring
          _ = (f l - f 0) ^ 2 * (s ^ (2 * l) * (p : ℝ)) := by rw [← pow_add, hexp]
          _ = (f l - f 0) ^ 2 * (r ^ l * (p : ℝ)) := by rw [pow_mul, hsq_s]
      have hrhs : (p : ℝ) * s ^ (l + 1) *
          ((1 - s)⁻¹ * ∑ j ∈ Finset.range l, s ^ j * birthDeathDiff f j ^ 2) =
          (1 - s)⁻¹ * ∑ j ∈ Finset.range l, (p : ℝ) * s ^ (l + 1 + j) * birthDeathDiff f j ^ 2 := by
        rw [← mul_assoc, mul_comm ((p : ℝ) * s ^ (l + 1)) (1 - s)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
      linarith
  calc ∑ l ∈ Finset.range N, (f l - f 0) ^ 2 * (geometricMeasure p).real {l}
      ≤ ∑ l ∈ Finset.range N, (1 - s)⁻¹ * ∑ j ∈ Finset.range l,
          (p : ℝ) * s ^ (l + 1 + j) * birthDeathDiff f j ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ hterm_le l
    _ = (1 - s)⁻¹ * ∑ j ∈ Finset.range N, ∑ l ∈ Finset.Ico (j + 1) N,
          (p : ℝ) * s ^ (l + 1 + j) * birthDeathDiff f j ^ 2 := by
        rw [← Finset.mul_sum, sum_range_sum_range_swap]
    _ ≤ (1 - s)⁻¹ * ∑ j ∈ Finset.range N,
          r * (1 - s)⁻¹ * (birthDeathDiff f j ^ 2 * (geometricMeasure p).real {j}) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr h1s.le)
        rw [Finset.sum_Ico_eq_sum_range]
        have hinner : (∑ m ∈ Finset.range (N - (j + 1)),
            (p : ℝ) * s ^ (j + 1 + m + 1 + j) * birthDeathDiff f j ^ 2) =
            r * (birthDeathDiff f j ^ 2 * (geometricMeasure p).real {j}) *
              ∑ m ∈ Finset.range (N - (j + 1)), s ^ m := by
          rw [Finset.mul_sum, geometricMeasure_real_singleton hp_ne0]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hexp : j + 1 + m + 1 + j = 2 * j + 2 + m := by omega
          rw [hexp, pow_add, pow_add, pow_mul, hsq_s]; ring
        rw [hinner]
        calc r * (birthDeathDiff f j ^ 2 * (geometricMeasure p).real {j}) *
              ∑ m ∈ Finset.range (N - (j + 1)), s ^ m
            ≤ r * (birthDeathDiff f j ^ 2 * (geometricMeasure p).real {j}) * (1 - s)⁻¹ :=
              mul_le_mul_of_nonneg_left (hgeom_s _)
                (mul_nonneg hr0.le (mul_nonneg (sq_nonneg _) measureReal_nonneg))
          _ = r * (1 - s)⁻¹ * (birthDeathDiff f j ^ 2 * (geometricMeasure p).real {j}) := by ring
    _ = (r / (1 - s) ^ 2) * ∑ j ∈ Finset.range N,
          birthDeathDiff f j ^ 2 * (geometricMeasure p).real {j} := by
        rw [← Finset.mul_sum]; field_simp [h1s.ne']
    _ ≤ (r / (1 - s) ^ 2) * birthDeathDirichletForm (geometricMeasure p) f f := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hr0.le (sq_nonneg _))
        rw [birthDeathDirichletForm_self_eq_tsum_sq]
        exact hf.2.sum_le_tsum (Finset.range N)
          fun k _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg

/-- `ProbabilityTheory.geometricMeasure` ($0 < p < 1$) satisfies the birth–death Poincaré
inequality with explicit finite constant $\frac{2 (1 - p)}{(1 - \sqrt{1 - p})^2}$. -/
theorem satisfiesBirthDeathPoincare_geometricMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    SatisfiesBirthDeathPoincare (geometricMeasure p)
      (2 * ((1 - (p : ℝ)) / (1 - Real.sqrt (1 - (p : ℝ))) ^ 2)) :=
  (satisfiesDiscreteHardy_geometricMeasure hp0 hp1).satisfiesBirthDeathPoincare

/-! #### Negative benchmark witness: heavy-tailed telescoping measure on `ℕ` -/

/-- Heavy-tailed probability measure on $\mathbb{N}$ with telescoping atom weights
$\mu(\{k\}) = \frac{1}{(k + 1)(k + 2)}$. -/
def telescopingNatMeasure : Measure ℕ :=
  Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (((k + 1 : ℝ) * (k + 2))⁻¹) • Measure.dirac k)

theorem telescopingNatMeasure_def :
    telescopingNatMeasure =
      Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (((k + 1 : ℝ) * (k + 2))⁻¹) • Measure.dirac k) := by
  rfl

private lemma telescoping_weight_eq_sub (k : ℕ) :
    (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ = ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

private lemma sum_range_telescoping_weight (n : ℕ) :
    ∑ k ∈ Finset.range n, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ = 1 - ((n : ℝ) + 1)⁻¹ := by
  have hcongr : (∑ k ∈ Finset.range n, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) =
      ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹ - (((k + 1 : ℕ) : ℝ) + 1)⁻¹) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [telescoping_weight_eq_sub]; push_cast; ring
  rw [hcongr, Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n]; simp

private lemma hasSum_one_telescopingNatMeasure :
    HasSum (fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
        tendsto_natCast_atTop_atTop))
  exact hlim.congr fun n ↦ (sum_range_telescoping_weight n).symm

/-- `PaperLib.ProbabilityTheory.telescopingNatMeasure` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureTelescopingNatMeasure :
    IsProbabilityMeasure telescopingNatMeasure :=
  hasSum_one_telescopingNatMeasure.isProbabilityMeasure_sum_dirac fun k ↦ by positivity

@[simp]
theorem telescopingNatMeasure_singleton (k : ℕ) :
    telescopingNatMeasure {k} = ENNReal.ofReal ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) := by
  rw [telescopingNatMeasure_def, Measure.sum_smul_dirac_singleton]

@[simp]
theorem telescopingNatMeasure_real_singleton (k : ℕ) :
    telescopingNatMeasure.real {k} = (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
  rw [measureReal_def, telescopingNatMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]

/-- `PaperLib.ProbabilityTheory.telescopingNatMeasure` has full support on $\mathbb{N}$. -/
theorem telescopingNatMeasure_singleton_ne_zero (k : ℕ) : telescopingNatMeasure {k} ≠ 0 := by
  rw [telescopingNatMeasure_singleton]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- Exact real tail mass $\mu([k, \infty)) = \frac{1}{k + 1}$ of
`PaperLib.ProbabilityTheory.telescopingNatMeasure`. -/
theorem telescopingNatMeasure_real_Ici (k : ℕ) :
    telescopingNatMeasure.real (Set.Ici k) = ((k : ℝ) + 1)⁻¹ := by
  have hcompl : Set.Ici k = ((Finset.range k : Set ℕ))ᶜ := by ext j; simp
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp_rw [telescopingNatMeasure_real_singleton]
  rw [sum_range_telescoping_weight]; ring

/-- Exact extended-real tail mass $\mu([k, \infty)) = \mathrm{ofReal}((k + 1)^{-1})$ of
`PaperLib.ProbabilityTheory.telescopingNatMeasure`. -/
theorem telescopingNatMeasure_Ici (k : ℕ) :
    telescopingNatMeasure (Set.Ici k) = ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top telescopingNatMeasure (Set.Ici k)),
    ← measureReal_def, telescopingNatMeasure_real_Ici]

/-- `PaperLib.ProbabilityTheory.telescopingNatMeasure` has infinite discrete Muckenhoupt–Miclo
constant $C_\mu = \infty$. -/
theorem muckenhouptMicloConst_telescopingNatMeasure :
    muckenhouptMicloConst telescopingNatMeasure = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let k : ℕ := Nat.ceil (r : ℝ) + 1
  have hk1 : 1 ≤ k := by omega
  have hrk : (r : ℝ) ≤ k :=
    (Nat.le_ceil (r : ℝ)).trans (by simp only [k, Nat.cast_add, Nat.cast_one]; linarith)
  rw [muckenhouptMicloConst_def]
  refine le_trans ?_ (le_iSup (fun j : {j : ℕ // 1 ≤ j} ↦
    telescopingNatMeasure (Set.Ici j.val) * ∑ l ∈ Finset.range j.val, (telescopingNatMeasure {l})⁻¹)
    ⟨k, hk1⟩)
  have hsum : (∑ l ∈ Finset.range k, (telescopingNatMeasure {l})⁻¹) =
      ENNReal.ofReal (∑ l ∈ Finset.range k, ((l : ℝ) + 1) * ((l : ℝ) + 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ ↦ by positivity]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [telescopingNatMeasure_singleton, ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
  have htel : ∑ l ∈ Finset.range k, ((l : ℝ) + 1) * ((l : ℝ) + 2) =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 3 := by
    have hcongr : (∑ l ∈ Finset.range k, ((l : ℝ) + 1) * ((l : ℝ) + 2)) =
        ∑ l ∈ Finset.range k, ((((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) + 1) *
          (((l + 1 : ℕ) : ℝ) + 2) / 3) - ((l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) / 3)) :=
      Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
    rw [hcongr, Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 3) k]
    simp
  rw [telescopingNatMeasure_Ici, hsum, ← ENNReal.ofReal_mul (by positivity), htel,
    ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk_cast : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hprod : ((k : ℝ) + 1)⁻¹ * ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 3) =
      (k : ℝ) * ((k : ℝ) + 2) / 3 := by field_simp
  rw [hprod]; nlinarith

/-- `PaperLib.ProbabilityTheory.telescopingNatMeasure` has infinite optimal discrete Hardy constant
$\hat{C}_H = \infty$. -/
theorem discreteHardyConst_telescopingNatMeasure :
    discreteHardyConst telescopingNatMeasure = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let k : ℕ := Nat.ceil (r : ℝ) + 1
  have hk1 : 1 ≤ k := by omega
  have hrk : (r : ℝ) ≤ k :=
    (Nat.le_ceil (r : ℝ)).trans (by simp only [k, Nat.cast_add, Nat.cast_one]; linarith)
  let fk : ℕ → ℝ := fun l ↦ min (l : ℝ) (k : ℝ)
  have hfk_eq (l : ℕ) (hl : l ≥ k) : fk l = fk k := by
    simp only [fk, min_eq_right (by exact_mod_cast hl : (k : ℝ) ≤ l), min_self]
  have hfk_jumps : HasFiniteJumps fk := ⟨k, hfk_eq⟩
  have hfk_dom : InBirthDeathDirichletDomain telescopingNatMeasure fk :=
    hfk_jumps.inBirthDeathDirichletDomain
  have hE : birthDeathDirichletForm telescopingNatMeasure fk fk = (k : ℝ) / ((k : ℝ) + 1) := by
    rw [birthDeathDirichletForm_eq_sum_range_of_eq_on_Ici _ (N := k) (Or.inl hfk_eq)]
    have hcongr : (∑ l ∈ Finset.range k,
        birthDeathDiff fk l * birthDeathDiff fk l * telescopingNatMeasure.real {l}) =
        ∑ l ∈ Finset.range k, (((l : ℝ) + 1) * ((l : ℝ) + 2))⁻¹ := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l < k := Finset.mem_range.mp hl
      have h1 : (((l + 1 : ℕ) : ℝ)) ≤ k := by exact_mod_cast hlk
      have h2 : (l : ℝ) ≤ k := by exact_mod_cast hlk.le
      have hdiff : birthDeathDiff fk l = 1 := by
        simp only [birthDeathDiff_apply, fk, min_eq_left h1, min_eq_left h2]; push_cast; ring
      rw [hdiff, telescopingNatMeasure_real_singleton, one_mul, one_mul]
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hcongr, sum_range_telescoping_weight]; field_simp; ring
  have hE_pos : 0 < birthDeathDirichletForm telescopingNatMeasure fk fk := by
    rw [hE]; have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  have hint_ge : (k : ℝ) ^ 2 * ((k : ℝ) + 1)⁻¹ ≤
      ∫ l, (fk l - fk 0) ^ 2 ∂telescopingNatMeasure := by
    have hfk_int : Integrable (fun l ↦ (fk l - fk 0) ^ 2) telescopingNatMeasure :=
      (hfk_dom.1.sub (memLp_const (fk 0))).integrable_sq
    have hind_le (l : ℕ) :
        (Set.Ici k).indicator (fun _ ↦ (k : ℝ) ^ 2) l ≤ (fk l - fk 0) ^ 2 := by
      by_cases hl : k ≤ l
      · have hmem : l ∈ Set.Ici k := hl
        have hfk_l : fk l = k := min_eq_right (by exact_mod_cast hl)
        have hfk_0 : fk 0 = 0 := by simp [fk]
        rw [Set.indicator_of_mem hmem, hfk_l, hfk_0, sub_zero]
      · rw [Set.indicator_of_notMem hl]; exact sq_nonneg _
    have hmono := integral_mono
      ((integrable_const ((k : ℝ) ^ 2)).indicator MeasurableSet.of_discrete) hfk_int hind_le
    rwa [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm,
      telescopingNatMeasure_real_Ici] at hmono
  rw [discreteHardyConst_def, ← ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ (le_iSup (fun f : {f : ℕ → ℝ //
      InBirthDeathDirichletDomain telescopingNatMeasure f ∧
        0 < birthDeathDirichletForm telescopingNatMeasure f f} ↦
    ENNReal.ofReal ((∫ l, (f.val l - f.val 0) ^ 2 ∂telescopingNatMeasure) /
      birthDeathDirichletForm telescopingNatMeasure f.val f.val)) ⟨fk, hfk_dom, hE_pos⟩)
  dsimp only
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hE_pos, hE]
  calc (r : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))
      ≤ (k : ℝ) * ((k : ℝ) / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_right hrk (by positivity)
    _ = (k : ℝ) ^ 2 * ((k : ℝ) + 1)⁻¹ := by ring
    _ ≤ ∫ l, (fk l - fk 0) ^ 2 ∂telescopingNatMeasure := hint_ge

/-- `PaperLib.ProbabilityTheory.telescopingNatMeasure` has infinite optimal birth–death Poincaré
constant $\hat{C}_P = \infty$. -/
theorem birthDeathPoincareConst_telescopingNatMeasure :
    birthDeathPoincareConst telescopingNatMeasure = ⊤ := by
  rw [← top_le_iff]
  have hle := two_mul_discreteHardyConst_le_birthDeathPoincareConst (μ := telescopingNatMeasure)
  have hne : 2 * telescopingNatMeasure {0} ≠ 0 :=
    mul_ne_zero (by norm_num) (telescopingNatMeasure_singleton_ne_zero 0)
  rwa [discreteHardyConst_telescopingNatMeasure, ENNReal.mul_top hne] at hle

/-- `PaperLib.ProbabilityTheory.telescopingNatMeasure` fails the discrete Hardy inequality for every
constant $C \in \mathbb{R}$. -/
theorem not_satisfiesDiscreteHardy_telescopingNatMeasure (C : ℝ) :
    ¬ SatisfiesDiscreteHardy telescopingNatMeasure C := by
  intro hH
  have hle := (discreteHardyConst_le_ofReal_iff
    telescopingNatMeasure_singleton_ne_zero hH.1).mpr hH
  rw [discreteHardyConst_telescopingNatMeasure] at hle
  exact ENNReal.ofReal_lt_top.not_ge hle

/-- `PaperLib.ProbabilityTheory.telescopingNatMeasure` fails the birth–death Poincaré inequality
for every constant $C \in \mathbb{R}$. -/
theorem not_satisfiesBirthDeathPoincare_telescopingNatMeasure (C : ℝ) :
    ¬ SatisfiesBirthDeathPoincare telescopingNatMeasure C := by
  intro hP
  have hle := (birthDeathPoincareConst_le_ofReal_iff
    telescopingNatMeasure_singleton_ne_zero hP.1).mpr hP
  rw [birthDeathPoincareConst_telescopingNatMeasure] at hle
  exact ENNReal.ofReal_lt_top.not_ge hle

/-- The identity cast $k \mapsto (k : \mathbb{R})$ does not belong to
`PaperLib.ProbabilityTheory.InBirthDeathDirichletDomain` under
`PaperLib.ProbabilityTheory.telescopingNatMeasure` (even though its constant unit differences
have finite extended energy). -/
theorem not_inBirthDeathDirichletDomain_natCast_telescopingNatMeasure :
    ¬ InBirthDeathDirichletDomain telescopingNatMeasure (fun k : ℕ ↦ (k : ℝ)) := by
  intro hdom
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) telescopingNatMeasure := hdom.1.integrable_sq
  rw [← Measure.sum_smul_dirac telescopingNatMeasure,
    integrable_sum_dirac_iff fun k ↦ measure_ne_top _ {k}] at hint
  have hge (k : ℕ) (hk : k ≥ 1) :
      (1 / 6 : ℝ) ≤ (telescopingNatMeasure {k}).toReal * ‖(k : ℝ) ^ 2‖ := by
    rw [← measureReal_def, telescopingNatMeasure_real_singleton, Real.norm_of_nonneg (sq_nonneg _)]
    have hk_cast : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hden : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
    rw [div_le_iff₀ (by norm_num), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith
  have hle : (1 / 6 : ℝ) ≤ 0 :=
    ge_of_tendsto hint.tendsto_atTop_zero (Filter.eventually_atTop.mpr ⟨1, hge⟩)
  norm_num at hle

end ComparisonAndBenchmarks

end PaperLib.ProbabilityTheory
