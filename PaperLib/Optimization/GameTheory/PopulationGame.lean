module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import PaperLib.Optimization.GameTheory.Kakutani
public import PaperLib.Optimization.VariationalAnalysis.VectorFieldProj
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Compactness.Compact
import PaperLib.Analysis.ODE.NagumoViability
import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Classical Population Games, Tangent Cones of Simplices, and Evolutionary Dynamics

This module formalizes the foundational theory of classical multi-population games and
evolutionary mean dynamics (Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press,
2010, Chapters 2 and 4–6):

- Scaled population-state simplices `GameTheory.scaledSimplex` in $A \to \mathbb{R}$ and their
  Euclidean counterparts `GameTheory.scaledSimplexEuclid` in `EuclideanSpace ℝ A`, together with
  compactness, convexity, nonemptiness, and both the ray characterization and algebraic
  characterization of the Bouligand tangent cone `tangentConeAt ℝ≥0 (scaledSimplex A m) x`.
- Simplex best-response correspondences `GameTheory.bestRespSimplex` and classical multi-population
  games `GameTheory.PopulationGame`, with Nash equilibrium
  (`GameTheory.PopulationGame.IsNashEquilibrium`) and Nash equilibrium existence
  (`GameTheory.PopulationGame.exists_isNashEquilibrium`, Sandholm Theorem 2.1.1) proved via
  Kakutani's fixed-point theorem (`GameTheory.kakutani_fixed_point`).
- Revision-protocol mean dynamics (`GameTheory.revisionMeanDynamic`), Nash stationarity
  (`GameTheory.SatisfiesNashStationarity`), and equivalence between rest points of mean dynamics
  and Nash equilibria (`GameTheory.PopulationGame.isRestPoint_iff_isNashEquilibrium`).
- The set-valued and single-valued best-response dynamics (`GameTheory.bestResponseSetDynamic`) and
  the Euclidean tangent-cone projection dynamic (`GameTheory.projectionDynamic`, built on
  `PaperLib.Optimization.vectorFieldProj`), proving Nash stationarity of both (Sandholm Theorems
  6.1.4 and 6.3.5) and idempotence of the projection dynamic on tangent-cone vectors.
- Concrete two-population matching-pennies witnesses demonstrating equilibrium existence,
  non-equilibrium separation, and projection-dynamic stationarity.

## Main declarations

- `GameTheory.scaledSimplex`, `GameTheory.scaledSimplexEuclid`: mass-$m$ simplices in
  $A \to \mathbb{R}$ and `EuclideanSpace ℝ A`.
- `GameTheory.tangentConeAt_scaledSimplex_eq_ray`,
  `GameTheory.tangentConeAt_scaledSimplex_eq_algebraic`: ray and algebraic characterizations of
  the tangent cone of a scaled simplex.
- `GameTheory.bestRespSimplex`, `GameTheory.PopulationGame`,
  `GameTheory.PopulationGame.IsNashEquilibrium`,
  `GameTheory.PopulationGame.exists_isNashEquilibrium`: classical population games and Nash
  equilibrium existence.
- `GameTheory.revisionMeanDynamic`, `GameTheory.SatisfiesNashStationarity`,
  `GameTheory.PopulationGame.IsRestPoint`,
  `GameTheory.PopulationGame.isRestPoint_iff_isNashEquilibrium`: evolutionary mean dynamics and
  Nash stationarity.
- `GameTheory.bestResponseSetDynamic`, `GameTheory.zero_mem_bestResponseSetDynamic_iff`,
  `GameTheory.projectionDynamic`, `GameTheory.projectionDynamic_eq_self_of_mem_tangentConeAt`,
  `GameTheory.projectionDynamic_satisfiesNashStationarity`: best-response and projection dynamics.

## References

* Ezzat Elokda, Saverio Bolognani, Andrea Censi, Florian Dörfler, Emilio Frazzoli, *Dynamic
  Population Games: A Tractable Intersection of Mean-Field Games and Population Games*,
  arXiv:2104.14662 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace GameTheory

/-! ### Scaled simplices and their tangent cones -/

section ScaledSimplex

/-- The scaled simplex $X(A, m) = \{\sigma : A \to \mathbb{R} \mid (\forall a,\, 0 \le \sigma(a))
\land \sum_{a \in A} \sigma(a) = m\}$ of nonnegative distributions with total mass $m$. -/
def scaledSimplex (A : Type*) [Fintype A] (m : ℝ) : Set (A → ℝ) :=
  {σ : A → ℝ | (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = m}

/-- Definitional unfolding of `GameTheory.scaledSimplex`. -/
lemma scaledSimplex_def (A : Type*) [Fintype A] (m : ℝ) :
    scaledSimplex A m = {σ : A → ℝ | (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = m} := by
  rfl

/-- Euclidean-space version of `scaledSimplex A m` inside `EuclideanSpace ℝ A`. -/
def scaledSimplexEuclid (A : Type*) [Fintype A] (m : ℝ) : Set (EuclideanSpace ℝ A) :=
  {σ : EuclideanSpace ℝ A | (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = m}

/-- Definitional unfolding of `GameTheory.scaledSimplexEuclid`. -/
lemma scaledSimplexEuclid_def (A : Type*) [Fintype A] (m : ℝ) :
    scaledSimplexEuclid A m = {σ : EuclideanSpace ℝ A | (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = m} := by
  rfl

variable {A : Type*} [Fintype A]

/-- Membership characterization for `GameTheory.scaledSimplex`. -/
@[simp]
lemma mem_scaledSimplex_iff {m : ℝ} {σ : A → ℝ} :
    σ ∈ scaledSimplex A m ↔ (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = m := by
  rfl

/-- Membership in the unit-mass scaled simplex coincides with `ProbabilityTheory.IsProbDist`. -/
lemma mem_scaledSimplex_one_iff_isProbDist {σ : A → ℝ} :
    σ ∈ scaledSimplex A 1 ↔ ProbabilityTheory.IsProbDist σ := by
  rw [mem_scaledSimplex_iff, ProbabilityTheory.isProbDist_iff]

/-- The zero-mass scaled simplex consists solely of the zero vector. -/
@[simp]
lemma scaledSimplex_zero : scaledSimplex A 0 = {0} := by
  ext σ
  simp only [mem_scaledSimplex_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnn, hsum⟩
    ext a
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn b).mp hsum a (Finset.mem_univ a)
  · rintro rfl
    exact ⟨fun _ ↦ le_rfl, by simp⟩

/-- A point mass of weight $m \ge 0$ lies in `scaledSimplex A m`. -/
lemma single_mem_scaledSimplex [DecidableEq A] {m : ℝ} (hm : 0 ≤ m) (a₀ : A) :
    Pi.single a₀ m ∈ scaledSimplex A m := by
  refine ⟨fun a ↦ ?_, by simp⟩
  by_cases h : a = a₀
  · subst h; simp [hm]
  · simp [Pi.single_eq_of_ne h]

/-- Scaling an element of `scaledSimplex A 1` by $m \ge 0$ lies in `scaledSimplex A m`. -/
lemma smul_mem_scaledSimplex {m : ℝ} (hm : 0 ≤ m) {p : A → ℝ} (hp : p ∈ scaledSimplex A 1) :
    m • p ∈ scaledSimplex A m := by
  refine ⟨fun a ↦ mul_nonneg hm (hp.1 a), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hp.2, mul_one]

/-- Every entry of $\sigma \in \mathrm{scaledSimplex}\ A\ m$ lies in $[0, m]$. -/
lemma mem_Icc_of_mem_scaledSimplex {m : ℝ} {σ : A → ℝ} (hσ : σ ∈ scaledSimplex A m) (a : A) :
    σ a ∈ Set.Icc 0 m :=
  ⟨hσ.1 a, hσ.2 ▸ Finset.single_le_sum (fun b _ ↦ hσ.1 b) (Finset.mem_univ a)⟩

/-- `scaledSimplex A m` is nonempty whenever $A$ is nonempty and $m \ge 0$. -/
lemma nonempty_scaledSimplex [Nonempty A] {m : ℝ} (hm : 0 ≤ m) :
    (scaledSimplex A m).Nonempty := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact ⟨Pi.single a₀ m, single_mem_scaledSimplex hm a₀⟩

/-- `scaledSimplex A m` is convex for every $m \in \mathbb{R}$. -/
lemma convex_scaledSimplex (m : ℝ) : Convex ℝ (scaledSimplex A m) := by
  intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hσ₁.1 x)) (mul_nonneg hb (hσ₂.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hσ₁.2, hσ₂.2]
  calc a * m + b * m = (a + b) * m := by ring
    _ = m := by rw [hab, one_mul]

/-- `scaledSimplex A m` is closed in $A \to \mathbb{R}$. -/
lemma isClosed_scaledSimplex (m : ℝ) : IsClosed (scaledSimplex A m) := by
  have h1 : IsClosed {σ : A → ℝ | ∀ a, 0 ≤ σ a} := by
    have : {σ : A → ℝ | ∀ a, 0 ≤ σ a} = ⋂ a : A, {σ : A → ℝ | 0 ≤ σ a} := by ext; simp
    rw [this]
    exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
  have h2 : IsClosed {σ : A → ℝ | ∑ a, σ a = m} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a) continuous_const
  exact h1.inter h2

/-- `scaledSimplex A m` is compact in $A \to \mathbb{R}$ for every $m \in \mathbb{R}$. -/
lemma isCompact_scaledSimplex (m : ℝ) : IsCompact (scaledSimplex A m) := by
  have hbox : IsCompact (Set.univ.pi fun _ : A ↦ Set.Icc (0 : ℝ) m) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_scaledSimplex m) fun σ hσ a _ ↦ ?_
  exact mem_Icc_of_mem_scaledSimplex hσ a

/-- Membership characterization for `GameTheory.scaledSimplexEuclid`. -/
@[simp]
lemma mem_scaledSimplexEuclid_iff {m : ℝ} {σ : EuclideanSpace ℝ A} :
    σ ∈ scaledSimplexEuclid A m ↔ (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = m := by
  rfl

/-- Membership transfer between `scaledSimplex` and `scaledSimplexEuclid`. -/
lemma toLp_mem_scaledSimplexEuclid_iff {m : ℝ} {σ : A → ℝ} :
    (WithLp.toLp 2 σ : EuclideanSpace ℝ A) ∈ scaledSimplexEuclid A m ↔ σ ∈ scaledSimplex A m := by
  rfl

/-- `scaledSimplexEuclid A m` is the image of `scaledSimplex A m` under `WithLp.toLp 2`. -/
lemma scaledSimplexEuclid_eq_image (m : ℝ) :
    scaledSimplexEuclid A m =
      (fun σ : A → ℝ ↦ (WithLp.toLp 2 σ : EuclideanSpace ℝ A)) '' scaledSimplex A m := by
  ext σ
  constructor
  · intro hσ
    exact ⟨WithLp.ofLp σ, hσ, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact hτ

/-- `scaledSimplexEuclid A m` is convex in `EuclideanSpace ℝ A`. -/
lemma convex_scaledSimplexEuclid (m : ℝ) : Convex ℝ (scaledSimplexEuclid A m) := by
  intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hσ₁.1 x)) (mul_nonneg hb (hσ₂.1 x)), ?_⟩
  change ∑ x, (a * σ₁ x + b * σ₂ x) = m
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hσ₁.2, hσ₂.2]
  calc a * m + b * m = (a + b) * m := by ring
    _ = m := by rw [hab, one_mul]

/-- `scaledSimplexEuclid A m` is closed in `EuclideanSpace ℝ A`. -/
lemma isClosed_scaledSimplexEuclid (m : ℝ) : IsClosed (scaledSimplexEuclid A m) := by
  have heq : scaledSimplexEuclid A m = (EuclideanSpace.equiv A ℝ) ⁻¹' scaledSimplex A m := by
    ext σ; rfl
  rw [heq]
  exact (isClosed_scaledSimplex m).preimage (EuclideanSpace.equiv A ℝ).continuous

private lemma add_smul_mem_scaledSimplex_of_algebraic {m : ℝ} {x y : A → ℝ}
    (hx : x ∈ scaledSimplex A m) (hsum_y : ∑ a, y a = 0) (hbdry : ∀ a, x a = 0 → 0 ≤ y a) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t → t ≤ M⁻¹ → x + t • y ∈ scaledSimplex A m := by
  let g : A → ℝ := fun a ↦ |y a| / (if 0 < x a then x a else 1)
  have hg_nonneg : ∀ a : A, 0 ≤ g a := fun a ↦ by
    refine div_nonneg (abs_nonneg _) ?_
    by_cases h : 0 < x a
    · simp [h, h.le]
    · simp [h]
  let M : ℝ := 1 + ∑ a : A, g a
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ a : A, g a := Finset.sum_nonneg fun a _ ↦ hg_nonneg a
    linarith
  refine ⟨M, hM_pos, fun t ht htM ↦ ⟨fun a ↦ ?_, ?_⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le (hx.1 a) with hxa0 | hxa_pos
    · rw [← hxa0, zero_add]
      exact mul_nonneg ht.le (hbdry a hxa0.symm)
    · have hterm_le : |y a| / x a ≤ M := by
        have hval : g a = |y a| / x a := by simp [g, hxa_pos]
        have hsingle : g a ≤ ∑ b : A, g b :=
          Finset.single_le_sum (fun b _ ↦ hg_nonneg b) (Finset.mem_univ a)
        linarith
      have hdiv_le : t * |y a| ≤ x a := by
        have h1 : t * (|y a| / x a) ≤ 1 :=
          (mul_le_mul htM hterm_le (div_nonneg (abs_nonneg _) hxa_pos.le)
            (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀ hM_pos.ne')
        have h2 : t * |y a| / x a ≤ 1 := by simpa [mul_div_assoc] using h1
        exact (div_le_one hxa_pos).mp h2
      have hneg : -|y a| ≤ y a := neg_abs_le (y a)
      nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hsum_y, mul_zero, add_zero]

/-- **Algebraic characterization of the tangent cone of a scaled simplex**: for
$x \in \mathrm{scaledSimplex}\ A\ m$, a vector $y : A \to \mathbb{R}$ lies in
`tangentConeAt ℝ≥0 (scaledSimplex A m) x` if and only if $\sum_{a \in A} y(a) = 0$ and
$y(a) \ge 0$ for every boundary coordinate $a$ with $x(a) = 0$. -/
theorem tangentConeAt_scaledSimplex_eq_algebraic {m : ℝ} {x : A → ℝ}
    (hx : x ∈ scaledSimplex A m) :
    tangentConeAt ℝ≥0 (scaledSimplex A m) x =
      {y : A → ℝ | ∑ a, y a = 0 ∧ ∀ a, x a = 0 → 0 ≤ y a} := by
  ext y
  rw [ODE.mem_tangentConeAt_nnreal_iff_seq]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, z, hh_pos, _, hz_mem, hlim⟩
    have hsum_lim :
        Tendsto (fun k ↦ ∑ a, ((h k)⁻¹ • (z k - x)) a) atTop (𝓝 (∑ a, y a)) :=
      (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a).tendsto y |>.comp hlim
    have hsum_zero : ∀ k, ∑ a, ((h k)⁻¹ • (z k - x)) a = 0 := fun k ↦ by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, (hz_mem k).2, hx.2, sub_self, mul_zero]
    have hsum_eq : ∑ a, y a = 0 :=
      tendsto_nhds_unique hsum_lim (by simpa only [hsum_zero] using tendsto_const_nhds)
    refine ⟨hsum_eq, fun a hxa ↦ ?_⟩
    have hcoord : Tendsto (fun k ↦ ((h k)⁻¹ • (z k - x)) a) atTop (𝓝 (y a)) :=
      (continuous_apply a).tendsto y |>.comp hlim
    refine ge_of_tendsto' hcoord fun k ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hxa, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (hh_pos k).le) ((hz_mem k).1 a)
  · rintro ⟨hsum_y, hbdry⟩
    obtain ⟨M, hM_pos, hmem_step⟩ :=
      add_smul_mem_scaledSimplex_of_algebraic hx hsum_y hbdry
    let h : ℕ → ℝ := fun k ↦ (M * ((k : ℝ) + 1))⁻¹
    have hh_pos : ∀ k, 0 < h k := fun k ↦
      inv_pos.mpr (mul_pos hM_pos (by positivity))
    have hh_le : ∀ k, h k ≤ M⁻¹ := fun k ↦ by
      refine inv_anti₀ hM_pos ?_
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hh_tendsto : Tendsto h atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * M⁻¹) atTop (𝓝 (0 * M⁻¹)) :=
        h0.mul tendsto_const_nhds
      rw [zero_mul] at h1
      refine h1.congr fun k ↦ ?_
      simp [h]
    refine ⟨h, fun k ↦ x + h k • y, hh_pos, hh_tendsto,
      fun k ↦ hmem_step (h k) (hh_pos k) (hh_le k), ?_⟩
    have hconst : (fun k ↦ (h k)⁻¹ • ((x + h k • y) - x)) = fun _ ↦ y := by
      funext k
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hh_pos k).ne', one_smul]
    rw [hconst]
    exact tendsto_const_nhds

/-- **Ray characterization of the tangent cone of a scaled simplex** (Sandholm 2010, p. 40):
for $x \in \mathrm{scaledSimplex}\ A\ m$,
$$T X(A, m)(x) = \{y : A \to \mathbb{R} \mid \exists z \in \mathrm{scaledSimplex}\ A\ m,\;
\exists \varepsilon \ge 0,\; y = \varepsilon \cdot (z - x)\}.$$ -/
theorem tangentConeAt_scaledSimplex_eq_ray {m : ℝ} {x : A → ℝ}
    (hx : x ∈ scaledSimplex A m) :
    tangentConeAt ℝ≥0 (scaledSimplex A m) x =
      {y : A → ℝ | ∃ z ∈ scaledSimplex A m, ∃ ε : ℝ, 0 ≤ ε ∧ y = ε • (z - x)} := by
  ext y
  constructor
  · intro hy
    rw [tangentConeAt_scaledSimplex_eq_algebraic hx] at hy
    obtain ⟨M, hM_pos, hmem_step⟩ :=
      add_smul_mem_scaledSimplex_of_algebraic hx hy.1 hy.2
    refine ⟨x + M⁻¹ • y, hmem_step M⁻¹ (inv_pos.mpr hM_pos) le_rfl, M, hM_pos.le, ?_⟩
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
  · rintro ⟨z, hz, ε, hε, rfl⟩
    have hsub : z - x ∈ tangentConeAt ℝ≥0 (scaledSimplex A m) x :=
      ODE.sub_mem_tangentConeAt_of_convex (convex_scaledSimplex m) hx hz
    exact ODE.smul_mem_tangentConeAt hsub ⟨ε, hε⟩

/-- Transfer of tangent-cone membership between `scaledSimplex A m` and
`scaledSimplexEuclid A m` via `WithLp.toLp 2`. -/
theorem toLp_mem_tangentConeAt_scaledSimplexEuclid_iff {m : ℝ} {x y : A → ℝ} :
    (WithLp.toLp 2 y : EuclideanSpace ℝ A) ∈
        tangentConeAt ℝ≥0 (scaledSimplexEuclid A m) (WithLp.toLp 2 x) ↔
      y ∈ tangentConeAt ℝ≥0 (scaledSimplex A m) x := by
  rw [ODE.mem_tangentConeAt_nnreal_iff_seq, ODE.mem_tangentConeAt_nnreal_iff_seq]
  constructor
  · rintro ⟨h, z, hh_pos, hh_lim, hz_mem, hlim⟩
    refine ⟨h, fun k ↦ WithLp.ofLp (z k), hh_pos, hh_lim, fun k ↦ hz_mem k, ?_⟩
    exact (EuclideanSpace.equiv A ℝ).continuous.tendsto _ |>.comp hlim
  · rintro ⟨h, z, hh_pos, hh_lim, hz_mem, hlim⟩
    refine ⟨h, fun k ↦ (WithLp.toLp 2 (z k) : EuclideanSpace ℝ A),
      hh_pos, hh_lim, fun k ↦ hz_mem k, ?_⟩
    exact (EuclideanSpace.equiv A ℝ).symm.continuous.tendsto _ |>.comp hlim

end ScaledSimplex

/-! ### Simplex best response and classical population games -/

section PopulationGameDefs

/-- The best-response correspondence on the mass-$m$ simplex `scaledSimplex A m` for a payoff
vector $v : A \to \mathbb{R}$:
$$B(A, m, v) = \left\{\sigma \in X(A, m) \;\middle|\; \forall \sigma' \in X(A, m),\;
\sum_{a \in A} (\sigma(a) - \sigma'(a))\, v(a) \ge 0\right\}.$$ -/
def bestRespSimplex (A : Type*) [Fintype A] (m : ℝ) (v : A → ℝ) : Set (A → ℝ) :=
  {σ ∈ scaledSimplex A m | ∀ σ' ∈ scaledSimplex A m, 0 ≤ ∑ a, (σ a - σ' a) * v a}

/-- Definitional unfolding of `GameTheory.bestRespSimplex`. -/
lemma bestRespSimplex_def (A : Type*) [Fintype A] (m : ℝ) (v : A → ℝ) :
    bestRespSimplex A m v =
      {σ ∈ scaledSimplex A m | ∀ σ' ∈ scaledSimplex A m, 0 ≤ ∑ a, (σ a - σ' a) * v a} := by
  rfl

variable {A : Type*} [Fintype A]

/-- Membership characterization for `GameTheory.bestRespSimplex`. -/
@[simp]
lemma mem_bestRespSimplex_iff {m : ℝ} {v σ : A → ℝ} :
    σ ∈ bestRespSimplex A m v ↔
      σ ∈ scaledSimplex A m ∧ ∀ σ' ∈ scaledSimplex A m, 0 ≤ ∑ a, (σ a - σ' a) * v a := by
  rfl

/-- `bestRespSimplex A m v` is a subset of `scaledSimplex A m`. -/
lemma bestRespSimplex_subset {m : ℝ} {v : A → ℝ} :
    bestRespSimplex A m v ⊆ scaledSimplex A m :=
  fun _ h ↦ h.1

/-- Equivalence of `bestRespSimplex A m (f x)` with `GameTheory.argmaxOn` of the linear expected
payoff $\sigma \mapsto \sum_a \sigma(a) v(a)$. -/
lemma bestRespSimplex_eq_argmaxOn {E : Type*} (m : ℝ) (f : E → A → ℝ) (x : E) :
    bestRespSimplex A m (f x) =
      argmaxOn (scaledSimplex A m) (fun e σ ↦ ∑ a, σ a * f e a) x := by
  ext σ
  simp only [mem_bestRespSimplex_iff, mem_argmaxOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun σ' _ ↦ ?_
  have hdiff : ∑ a, (σ a - σ' a) * f x a = ∑ a, σ a * f x a - ∑ a, σ' a * f x a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ sub_mul (σ a) (σ' a) (f x a)
  rw [hdiff, sub_nonneg]

/-- Action-wise characterization of `bestRespSimplex`: for $m \ge 0$,
$\sigma \in \mathrm{bestRespSimplex}\ A\ m\ v$ iff $\sigma \in \mathrm{scaledSimplex}\ A\ m$ and
every action $a$ satisfies $m \cdot v(a) \le \sum_b \sigma(b) v(b)$. -/
lemma mem_bestRespSimplex_iff_mul_le_sum {m : ℝ} (hm : 0 ≤ m) {v σ : A → ℝ} :
    σ ∈ bestRespSimplex A m v ↔
      σ ∈ scaledSimplex A m ∧ ∀ a : A, m * v a ≤ ∑ b, σ b * v b := by
  classical
  simp only [mem_bestRespSimplex_iff]
  refine and_congr_right fun hσ ↦ ⟨fun h a ↦ ?_, fun h σ' hσ' ↦ ?_⟩
  · have h1 := h (Pi.single a m) (single_mem_scaledSimplex hm a)
    have h2 : ∑ b, (σ b - Pi.single (M := fun _ ↦ ℝ) a m b) * v b =
        ∑ b, σ b * v b - m * v a := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Pi.single_eq_of_ne hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    linarith
  · have hdiff : ∑ a, (σ a - σ' a) * v a = ∑ a, σ a * v a - ∑ a, σ' a * v a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ sub_mul (σ a) (σ' a) (v a)
    rw [hdiff, sub_nonneg]
    rcases eq_or_lt_of_le hm with rfl | hm_pos
    · have h0 : σ = 0 := by simpa [scaledSimplex_zero] using hσ
      have h0' : σ' = 0 := by simpa [scaledSimplex_zero] using hσ'
      simp [h0, h0']
    · calc ∑ a, σ' a * v a
          = ∑ a, (σ' a / m) * (m * v a) := Finset.sum_congr rfl fun a _ ↦ by
              field_simp [hm_pos.ne']
        _ ≤ ∑ a, (σ' a / m) * (∑ b, σ b * v b) := Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (h a) (div_nonneg (hσ'.1 a) hm)
        _ = (∑ a, σ' a) / m * (∑ b, σ b * v b) := by
              rw [← Finset.sum_mul, Finset.sum_div]
        _ = ∑ b, σ b * v b := by rw [hσ'.2, div_self hm_pos.ne', one_mul]

/-- Support characterization of `bestRespSimplex`: any action carrying strictly positive mass in
$\sigma \in \mathrm{bestRespSimplex}\ A\ m\ v$ maximizes $v$. -/
lemma le_of_pos_of_mem_bestRespSimplex {m : ℝ} {v σ : A → ℝ}
    (hσ : σ ∈ bestRespSimplex A m v) {a b : A} (ha : 0 < σ a) :
    v b ≤ v a := by
  classical
  by_cases hab : a = b
  · subst hab; exact le_rfl
  · let σ' : A → ℝ := fun c ↦ if c = a then 0 else if c = b then σ b + σ a else σ c
    have hba : b ≠ a := Ne.symm hab
    have hσ'_mem : σ' ∈ scaledSimplex A m := by
      refine ⟨fun c ↦ ?_, ?_⟩
      · simp only [σ']
        split_ifs
        · exact le_rfl
        · exact add_nonneg (hσ.1.1 b) ha.le
        · exact hσ.1.1 c
      · have hdiff : ∑ c : A, (σ' c - σ c) = 0 := by
          have hpt : ∀ c : A, σ' c - σ c =
              (if c = b then σ a else 0) - (if c = a then σ a else 0) := fun c ↦ by
            simp only [σ']
            by_cases hca : c = a
            · subst hca; simp [hab]
            · by_cases hcb : c = b
              · subst hcb; simp [hba]
              · simp [hca, hcb]
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp
        have hsub := Finset.sum_sub_distrib (s := Finset.univ) (f := σ') (g := σ)
        linarith [hσ.1.2]
    have hineq := hσ.2 σ' hσ'_mem
    have hval : ∑ c : A, (σ c - σ' c) * v c = σ a * (v a - v b) := by
      have hpt : ∀ c : A, (σ c - σ' c) * v c =
          (if c = a then σ a * v a else 0) - (if c = b then σ a * v b else 0) := fun c ↦ by
        simp only [σ']
        by_cases hca : c = a
        · subst hca; simp [hab]
        · by_cases hcb : c = b
          · subst hcb; simp [hba]
          · simp [hca, hcb]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      ring
    rw [hval] at hineq
    have hsub : 0 ≤ v a - v b := nonneg_of_mul_nonneg_right hineq ha
    linarith

/-- Nonemptiness of `bestRespSimplex A m v` for nonempty $A$ and $m \ge 0$. -/
lemma nonempty_bestRespSimplex [Nonempty A] {m : ℝ} (hm : 0 ≤ m) (v : A → ℝ) :
    (bestRespSimplex A m v).Nonempty := by
  have heq : bestRespSimplex A m v =
      argmaxOn (scaledSimplex A m) (fun (_ : Unit) σ ↦ ∑ a, σ a * v a) () :=
    bestRespSimplex_eq_argmaxOn m (fun _ ↦ v) ()
  rw [heq]
  exact nonempty_argmaxOn (nonempty_scaledSimplex hm) (isCompact_scaledSimplex m)
    (continuous_finsetSum Finset.univ fun a _ ↦
      (continuous_apply a).mul continuous_const).continuousOn

/-- Convexity of `bestRespSimplex A m v`. -/
lemma convex_bestRespSimplex (m : ℝ) (v : A → ℝ) :
    Convex ℝ (bestRespSimplex A m v) := by
  intro σ₁ hσ₁ σ₂ hσ₂ s t hs ht hst
  refine ⟨convex_scaledSimplex m hσ₁.1 hσ₂.1 hs ht hst, fun σ' hσ' ↦ ?_⟩
  have hcomb : ∑ a, ((s • σ₁ + t • σ₂) a - σ' a) * v a =
      s * ∑ a, (σ₁ a - σ' a) * v a + t * ∑ a, (σ₂ a - σ' a) * v a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (s * σ₁ a + t * σ₂ a - σ' a) * v a
        = (s * σ₁ a + t * σ₂ a - (s + t) * σ' a) * v a := by rw [hst, one_mul]
      _ = s * ((σ₁ a - σ' a) * v a) + t * ((σ₂ a - σ' a) * v a) := by ring
  rw [hcomb]
  exact add_nonneg (mul_nonneg hs (hσ₁.2 σ' hσ')) (mul_nonneg ht (hσ₂.2 σ' hσ'))

/-- Closed-graph regularity (Berge upper hemicontinuity) of the parametric best-response
correspondence $x \mapsto \mathrm{bestRespSimplex}\ A\ m\ (f(x))$ for continuous $f$ on $X$. -/
theorem hasClosedGraphOn_bestRespSimplex {E : Type*} [TopologicalSpace E] {X : Set E}
    (m : ℝ) {f : E → A → ℝ} (hf : ContinuousOn f X) :
    HasClosedGraphOn X (scaledSimplex A m) (fun x ↦ bestRespSimplex A m (f x)) := by
  have heq : (fun x ↦ bestRespSimplex A m (f x)) =
      argmaxOn (scaledSimplex A m) (fun e σ ↦ ∑ a, σ a * f e a) := by
    funext x
    exact bestRespSimplex_eq_argmaxOn m f x
  rw [heq]
  refine hasClosedGraphOn_argmaxOn ?_
  refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
  have h1 : ContinuousOn (fun p : E × (A → ℝ) ↦ p.2 a) (X ×ˢ scaledSimplex A m) :=
    ((continuous_apply a).comp continuous_snd).continuousOn
  have h2 : ContinuousOn (fun p : E × (A → ℝ) ↦ f p.1 a) (X ×ˢ scaledSimplex A m) :=
    ((continuous_apply a).comp_continuousOn hf).comp continuous_fst.continuousOn
      fun p hp ↦ hp.1
  exact h1.mul h2

/-- A classical multi-population game (Sandholm 2010, Chapter 2) with finite set of populations
`P`, finite per-population action spaces `A ρ`, static nonnegative population masses `mass ρ`, and
continuous payoff maps `payoff ρ` defined on the social state space
$X = \prod_{\rho \in P} \mathrm{scaledSimplex}\ (A_\rho)\ m_\rho$. -/
structure PopulationGame (P : Type*) (A : P → Type*) [Fintype P] [∀ ρ, Fintype (A ρ)] where
  /-- Static nonnegative mass $m_\rho \ge 0$ of each population $\rho \in P$. -/
  mass : P → ℝ
  /-- Nonnegativity of population masses. -/
  mass_nonneg : ∀ ρ, 0 ≤ mass ρ
  /-- Payoff vector $F_\rho(\chi) \in \mathbb{R}^{|A_\rho|}$ to actions of population $\rho$. -/
  payoff : ∀ ρ, (∀ σ, A σ → ℝ) → (A ρ → ℝ)
  /-- Continuity of each payoff map on the social state space $X$. -/
  continuousOn_payoff :
    ∀ ρ, ContinuousOn (payoff ρ) (Set.univ.pi fun σ ↦ scaledSimplex (A σ) (mass σ))

namespace PopulationGame

variable {P : Type*} {A : P → Type*} [Fintype P] [∀ ρ, Fintype (A ρ)]

/-- The population-state simplex $X_\rho = \mathrm{scaledSimplex}\ (A_\rho)\ m_\rho$ of population
$\rho$ in `F`. -/
def stateSet (F : PopulationGame P A) (ρ : P) : Set (A ρ → ℝ) :=
  scaledSimplex (A ρ) (F.mass ρ)

/-- Definitional unfolding of `PopulationGame.stateSet`. -/
lemma stateSet_def (F : PopulationGame P A) (ρ : P) :
    F.stateSet ρ = scaledSimplex (A ρ) (F.mass ρ) := by
  rfl

/-- Membership characterization for `PopulationGame.stateSet`. -/
@[simp]
lemma mem_stateSet_iff (F : PopulationGame P A) (ρ : P) {σ : A ρ → ℝ} :
    σ ∈ F.stateSet ρ ↔ (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = F.mass ρ := by
  rfl

/-- The social state space $X = \prod_{\rho \in P} X_\rho$ of `F`. -/
def socialStateSet (F : PopulationGame P A) : Set (∀ ρ, A ρ → ℝ) :=
  Set.univ.pi F.stateSet

/-- Definitional unfolding of `PopulationGame.socialStateSet`. -/
lemma socialStateSet_def (F : PopulationGame P A) :
    F.socialStateSet = Set.univ.pi F.stateSet := by
  rfl

/-- Membership characterization for `PopulationGame.socialStateSet`. -/
@[simp]
lemma mem_socialStateSet_iff (F : PopulationGame P A) {χ : ∀ ρ, A ρ → ℝ} :
    χ ∈ F.socialStateSet ↔ ∀ ρ, χ ρ ∈ F.stateSet ρ := by
  simp [socialStateSet_def, Set.mem_pi]

/-- Nonemptiness of `F.socialStateSet` when every population has at least one action. -/
lemma nonempty_socialStateSet [∀ ρ, Nonempty (A ρ)] (F : PopulationGame P A) :
    F.socialStateSet.Nonempty := by
  have hne : ∀ ρ, (F.stateSet ρ).Nonempty := fun ρ ↦ nonempty_scaledSimplex (F.mass_nonneg ρ)
  exact ⟨fun ρ ↦ (hne ρ).choose, by simp [mem_socialStateSet_iff, fun ρ ↦ (hne ρ).choose_spec]⟩

/-- Compactness of `F.socialStateSet`. -/
lemma isCompact_socialStateSet (F : PopulationGame P A) :
    IsCompact F.socialStateSet :=
  isCompact_univ_pi fun ρ ↦ isCompact_scaledSimplex (F.mass ρ)

/-- Convexity of `F.socialStateSet`. -/
lemma convex_socialStateSet (F : PopulationGame P A) :
    Convex ℝ F.socialStateSet :=
  convex_pi fun ρ _ ↦ convex_scaledSimplex (F.mass ρ)

/-- The best-response correspondence $B_\rho(\chi) \subseteq X_\rho$ of population $\rho$ at social
state $\chi$ in `F`. -/
def bestResp (F : PopulationGame P A) (ρ : P) (χ : ∀ σ, A σ → ℝ) : Set (A ρ → ℝ) :=
  bestRespSimplex (A ρ) (F.mass ρ) (F.payoff ρ χ)

/-- Definitional unfolding of `PopulationGame.bestResp`. -/
lemma bestResp_def (F : PopulationGame P A) (ρ : P) (χ : ∀ σ, A σ → ℝ) :
    F.bestResp ρ χ = bestRespSimplex (A ρ) (F.mass ρ) (F.payoff ρ χ) := by
  rfl

/-- Membership characterization for `PopulationGame.bestResp`. -/
@[simp]
lemma mem_bestResp_iff (F : PopulationGame P A) (ρ : P) {χ : ∀ σ, A σ → ℝ} {σ : A ρ → ℝ} :
    σ ∈ F.bestResp ρ χ ↔
      σ ∈ F.stateSet ρ ∧ ∀ σ' ∈ F.stateSet ρ, 0 ≤ ∑ a, (σ a - σ' a) * F.payoff ρ χ a := by
  rfl

/-- A social state $\chi \in X$ is a **Nash equilibrium** of the population game `F` if every
population plays a best response: $\chi_\rho \in B_\rho(\chi)$ for all $\rho \in P$. -/
def IsNashEquilibrium (F : PopulationGame P A) (χ : ∀ ρ, A ρ → ℝ) : Prop :=
  χ ∈ F.socialStateSet ∧ ∀ ρ, χ ρ ∈ F.bestResp ρ χ

/-- Definitional unfolding of `PopulationGame.IsNashEquilibrium`. -/
lemma isNashEquilibrium_def (F : PopulationGame P A) (χ : ∀ ρ, A ρ → ℝ) :
    F.IsNashEquilibrium χ = (χ ∈ F.socialStateSet ∧ ∀ ρ, χ ρ ∈ F.bestResp ρ χ) := by
  rfl

/-- Equivalence characterization of `PopulationGame.IsNashEquilibrium`. -/
@[simp]
lemma isNashEquilibrium_iff (F : PopulationGame P A) {χ : ∀ ρ, A ρ → ℝ} :
    F.IsNashEquilibrium χ ↔ χ ∈ F.socialStateSet ∧ ∀ ρ, χ ρ ∈ F.bestResp ρ χ := by
  rfl

/-- **Existence of Nash equilibria in classical population games** (Sandholm 2010, Theorem 2.1.1):
every classical population game with nonempty finite action spaces admits at least one Nash
equilibrium. -/
theorem exists_isNashEquilibrium [∀ ρ, Nonempty (A ρ)] (F : PopulationGame P A) :
    ∃ χ : ∀ ρ, A ρ → ℝ, F.IsNashEquilibrium χ := by
  let B : (∀ ρ, A ρ → ℝ) → Set (∀ ρ, A ρ → ℝ) := fun χ ↦ Set.univ.pi fun ρ ↦ F.bestResp ρ χ
  have hsub : ∀ χ ∈ F.socialStateSet, B χ ⊆ F.socialStateSet := fun χ _ γ hγ ρ _ ↦
    bestRespSimplex_subset (hγ ρ (Set.mem_univ ρ))
  have hne : ∀ χ ∈ F.socialStateSet, (B χ).Nonempty := fun χ _ ↦ by
    have hρ : ∀ ρ, (F.bestResp ρ χ).Nonempty := fun ρ ↦
      nonempty_bestRespSimplex (F.mass_nonneg ρ) (F.payoff ρ χ)
    exact ⟨fun ρ ↦ (hρ ρ).choose, fun ρ _ ↦ (hρ ρ).choose_spec⟩
  have hconv : ∀ χ ∈ F.socialStateSet, Convex ℝ (B χ) := fun χ _ ↦
    convex_pi fun ρ _ ↦ convex_bestRespSimplex (F.mass ρ) (F.payoff ρ χ)
  have hclosed : HasClosedGraphOn F.socialStateSet F.socialStateSet B :=
    HasClosedGraphOn.pi fun ρ ↦
      hasClosedGraphOn_bestRespSimplex (F.mass ρ) (F.continuousOn_payoff ρ)
  obtain ⟨χ, hχ_mem, hχ_fix⟩ :=
    kakutani_fixed_point F.nonempty_socialStateSet F.isCompact_socialStateSet
      F.convex_socialStateSet hsub hne hconv hclosed
  exact ⟨χ, hχ_mem, fun ρ ↦ hχ_fix ρ (Set.mem_univ ρ)⟩

end PopulationGame

end PopulationGameDefs

/-! ### Evolutionary mean dynamics, Nash stationarity, best-response and projection dynamics -/

section EvolutionaryDynamics

/-- Set-valued best-response dynamic $H^{\mathrm{BR}}(v, \sigma) = B(A, m, v) - \sigma$
(Sandholm 2010, Section 6.1). -/
def bestResponseSetDynamic (A : Type*) [Fintype A] (m : ℝ) (v σ : A → ℝ) : Set (A → ℝ) :=
  {y : A → ℝ | ∃ b ∈ bestRespSimplex A m v, y = b - σ}

/-- Definitional unfolding of `GameTheory.bestResponseSetDynamic`. -/
lemma bestResponseSetDynamic_def (A : Type*) [Fintype A] (m : ℝ) (v σ : A → ℝ) :
    bestResponseSetDynamic A m v σ = {y : A → ℝ | ∃ b ∈ bestRespSimplex A m v, y = b - σ} := by
  rfl

/-- **Euclidean projection dynamic** (Sandholm 2010, Section 6.3): projects the payoff vector
$v : A \to \mathbb{R}$ onto the Bouligand tangent cone of the mass-$m$ simplex at $\sigma$ via the
Hilbert-space tangent-cone projection `PaperLib.Optimization.vectorFieldProj`. -/
noncomputable def projectionDynamic (A : Type*) [Fintype A] (m : ℝ) (v σ : A → ℝ) : A → ℝ :=
  WithLp.ofLp (PaperLib.Optimization.vectorFieldProj (scaledSimplexEuclid A m)
    (WithLp.toLp 2 σ : EuclideanSpace ℝ A) (WithLp.toLp 2 v : EuclideanSpace ℝ A))

/-- Definitional unfolding of `GameTheory.projectionDynamic`. -/
lemma projectionDynamic_def (A : Type*) [Fintype A] (m : ℝ) (v σ : A → ℝ) :
    projectionDynamic A m v σ =
      WithLp.ofLp (PaperLib.Optimization.vectorFieldProj (scaledSimplexEuclid A m)
        (WithLp.toLp 2 σ : EuclideanSpace ℝ A) (WithLp.toLp 2 v : EuclideanSpace ℝ A)) := by
  rfl

variable {A : Type*} [Fintype A]

/-- Mean dynamic vector field induced by an asynchronous revision protocol
$\zeta(v, \sigma)[a_1 \mid a]$ on a population state $\sigma$:
$$H_\zeta(v, \sigma)[a] = \sum_{a' \in A} \sigma(a')\, \zeta(v, \sigma, a', a) - \sigma(a).$$ -/
def revisionMeanDynamic (ζ : (A → ℝ) → (A → ℝ) → A → A → ℝ) (v σ : A → ℝ) : A → ℝ :=
  fun a ↦ ∑ a', σ a' * ζ v σ a' a - σ a

/-- Definitional unfolding of `GameTheory.revisionMeanDynamic`. -/
lemma revisionMeanDynamic_def (ζ : (A → ℝ) → (A → ℝ) → A → A → ℝ) (v σ : A → ℝ) :
    revisionMeanDynamic ζ v σ = fun a ↦ ∑ a', σ a' * ζ v σ a' a - σ a := by
  rfl

/-- Evaluation of `GameTheory.revisionMeanDynamic` at an action $a$. -/
@[simp]
lemma revisionMeanDynamic_apply (ζ : (A → ℝ) → (A → ℝ) → A → A → ℝ) (v σ : A → ℝ) (a : A) :
    revisionMeanDynamic ζ v σ a = ∑ a', σ a' * ζ v σ a' a - σ a := by
  rfl

/-- Any revision protocol taking values in `scaledSimplex A 1` produces a mean dynamic vector in
the tangent cone `tangentConeAt ℝ≥0 (scaledSimplex A m) σ`. -/
theorem revisionMeanDynamic_mem_tangentConeAt {ζ : (A → ℝ) → (A → ℝ) → A → A → ℝ}
    {m : ℝ} {v σ : A → ℝ} (hσ : σ ∈ scaledSimplex A m)
    (hζ : ∀ a', ζ v σ a' ∈ scaledSimplex A 1) :
    revisionMeanDynamic ζ v σ ∈ tangentConeAt ℝ≥0 (scaledSimplex A m) σ := by
  rw [tangentConeAt_scaledSimplex_eq_ray hσ]
  let z : A → ℝ := fun a ↦ ∑ a', σ a' * ζ v σ a' a
  have hz : z ∈ scaledSimplex A m := by
    refine ⟨fun a ↦ Finset.sum_nonneg fun a' _ ↦ mul_nonneg (hσ.1 a') ((hζ a').1 a), ?_⟩
    calc ∑ a, ∑ a', σ a' * ζ v σ a' a
        = ∑ a', ∑ a, σ a' * ζ v σ a' a := Finset.sum_comm
      _ = ∑ a', σ a' * ∑ a, ζ v σ a' a := Finset.sum_congr rfl fun a' _ ↦
            (Finset.mul_sum ..).symm
      _ = ∑ a', σ a' := Finset.sum_congr rfl fun a' _ ↦ by rw [(hζ a').2, mul_one]
      _ = m := hσ.2
  refine ⟨z, hz, 1, zero_le_one, ?_⟩
  ext a
  simp [z]

/-- **Nash stationarity** (Sandholm 2010, Chapter 5): a mean dynamic $H$ on the mass-$m$ simplex
satisfies Nash stationarity if its zeros on `scaledSimplex A m` coincide with the best-response
correspondence `bestRespSimplex A m`. -/
def SatisfiesNashStationarity (m : ℝ) (H : (A → ℝ) → (A → ℝ) → (A → ℝ)) : Prop :=
  ∀ (v σ : A → ℝ), σ ∈ scaledSimplex A m → (H v σ = 0 ↔ σ ∈ bestRespSimplex A m v)

/-- Definitional unfolding of `GameTheory.SatisfiesNashStationarity`. -/
lemma satisfiesNashStationarity_def (m : ℝ) (H : (A → ℝ) → (A → ℝ) → (A → ℝ)) :
    SatisfiesNashStationarity m H =
      (∀ (v σ : A → ℝ), σ ∈ scaledSimplex A m → (H v σ = 0 ↔ σ ∈ bestRespSimplex A m v)) := by
  rfl

/-- Equivalence characterization of `GameTheory.SatisfiesNashStationarity`. -/
@[simp]
lemma satisfiesNashStationarity_iff {m : ℝ} {H : (A → ℝ) → (A → ℝ) → (A → ℝ)} :
    SatisfiesNashStationarity m H ↔
      ∀ (v σ : A → ℝ), σ ∈ scaledSimplex A m → (H v σ = 0 ↔ σ ∈ bestRespSimplex A m v) := by
  rfl

/-- Membership characterization for `GameTheory.bestResponseSetDynamic`. -/
@[simp]
lemma mem_bestResponseSetDynamic_iff {m : ℝ} {v σ y : A → ℝ} :
    y ∈ bestResponseSetDynamic A m v σ ↔ ∃ b ∈ bestRespSimplex A m v, y = b - σ := by
  rfl

/-- **Nash stationarity of the set-valued best-response dynamic** (Sandholm 2010, Theorem 6.1.4):
$0 \in B(A, m, v) - \sigma$ if and only if $\sigma \in B(A, m, v)$. -/
theorem zero_mem_bestResponseSetDynamic_iff {m : ℝ} {v σ : A → ℝ} :
    0 ∈ bestResponseSetDynamic A m v σ ↔ σ ∈ bestRespSimplex A m v := by
  simp only [mem_bestResponseSetDynamic_iff]
  constructor
  · rintro ⟨b, hb, h0⟩
    have heq : b = σ := sub_eq_zero.mp h0.symm
    exact heq ▸ hb
  · intro hσ
    exact ⟨σ, hσ, (sub_self σ).symm⟩

/-- Revision-protocol derivation of the best-response dynamic: if agents switch independently of
their current action to a probability distribution $q \in \mathrm{scaledSimplex}\ A\ 1$ supported on
payoff maximizers of $v$, then `revisionMeanDynamic` equals $m \cdot q - \sigma$ with
$m \cdot q \in \mathrm{bestRespSimplex}\ A\ m\ v$. -/
theorem revisionMeanDynamic_bestResponseSwitch {m : ℝ} (hm : 0 ≤ m) {v σ q : A → ℝ}
    (hσ : σ ∈ scaledSimplex A m) (hq : q ∈ scaledSimplex A 1)
    (hopt : ∀ a b, 0 < q a → v b ≤ v a) :
    revisionMeanDynamic (fun _ _ _ a₁ ↦ q a₁) v σ = m • q - σ ∧
      m • q ∈ bestRespSimplex A m v := by
  refine ⟨?_, ?_⟩
  · ext a
    simp only [revisionMeanDynamic_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_mul, hσ.2]
  · refine (mem_bestRespSimplex_iff_mul_le_sum hm).mpr ⟨smul_mem_scaledSimplex hm hq, fun b ↦ ?_⟩
    have hsum : ∑ a, (m • q) a * v a = m * ∑ a, q a * v a := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hsum]
    have hle : v b ≤ ∑ a, q a * v a := by
      calc v b = (∑ a, q a) * v b := by rw [hq.2, one_mul]
        _ = ∑ a, q a * v b := Finset.sum_mul ..
        _ ≤ ∑ a, q a * v a := Finset.sum_le_sum fun a _ ↦ by
            rcases eq_or_lt_of_le (hq.1 a) with h0 | hpos
            · simp [← h0]
            · exact mul_le_mul_of_nonneg_left (hopt a b hpos) (hq.1 a)
    exact mul_le_mul_of_nonneg_left hle hm

/-- Nash stationarity of a single-valued best-response selector $b(v, \sigma) \in B(A, m, v)$
whenever the best response is unique (or fixed-point-preserving on $B(A, m, v)$). -/
theorem bestResponseSelector_eq_zero_iff {m : ℝ} {v σ b : A → ℝ}
    (hb : b ∈ bestRespSimplex A m v) (huniq : σ ∈ bestRespSimplex A m v → b = σ) :
    b - σ = 0 ↔ σ ∈ bestRespSimplex A m v := by
  constructor
  · intro h0
    exact sub_eq_zero.mp h0 ▸ hb
  · intro hσ
    rw [huniq hσ, sub_self]

/-- `projectionDynamic A m v σ` always lies in `tangentConeAt ℝ≥0 (scaledSimplex A m) σ` for
$\sigma \in \mathrm{scaledSimplex}\ A\ m$. -/
theorem projectionDynamic_mem_tangentConeAt {m : ℝ} {v σ : A → ℝ}
    (hσ : σ ∈ scaledSimplex A m) :
    projectionDynamic A m v σ ∈ tangentConeAt ℝ≥0 (scaledSimplex A m) σ := by
  rw [← toLp_mem_tangentConeAt_scaledSimplexEuclid_iff, projectionDynamic_def]
  exact PaperLib.Optimization.vectorFieldProj_mem_tangentConeAt (E := EuclideanSpace ℝ A)
    (convex_scaledSimplexEuclid m) (toLp_mem_scaledSimplexEuclid_iff.mpr hσ)
    (WithLp.toLp 2 v : EuclideanSpace ℝ A)

/-- **Idempotence of the projection dynamic on tangent vectors**: if $v$ already lies in
`tangentConeAt ℝ≥0 (scaledSimplex A m) σ`, then `projectionDynamic A m v σ = v`. -/
theorem projectionDynamic_eq_self_of_mem_tangentConeAt {m : ℝ} {v σ : A → ℝ}
    (hσ : σ ∈ scaledSimplex A m) (hv : v ∈ tangentConeAt ℝ≥0 (scaledSimplex A m) σ) :
    projectionDynamic A m v σ = v := by
  have hσE : (WithLp.toLp 2 σ : EuclideanSpace ℝ A) ∈ scaledSimplexEuclid A m :=
    toLp_mem_scaledSimplexEuclid_iff.mpr hσ
  have hvE : (WithLp.toLp 2 v : EuclideanSpace ℝ A) ∈
      tangentConeAt ℝ≥0 (scaledSimplexEuclid A m) (WithLp.toLp 2 σ) :=
    toLp_mem_tangentConeAt_scaledSimplexEuclid_iff.mpr hv
  have hproj :
      (WithLp.toLp 2 v : EuclideanSpace ℝ A) =
        PaperLib.Optimization.vectorFieldProj (E := EuclideanSpace ℝ A) (scaledSimplexEuclid A m)
          (WithLp.toLp 2 σ) (WithLp.toLp 2 v) :=
    PaperLib.Optimization.vectorFieldProj_eq_of_mem_tangentConeAt_of_normal
      (E := EuclideanSpace ℝ A) (convex_scaledSimplexEuclid m) hσE hvE
      (fun _ _ ↦ by simp) (by simp)
  rw [projectionDynamic_def, ← hproj]

/-- **Nash stationarity of the projection dynamic** (Sandholm 2010, Theorem 6.3.5): for every
$m \in \mathbb{R}$, `projectionDynamic A m` satisfies `SatisfiesNashStationarity`. -/
theorem projectionDynamic_satisfiesNashStationarity (m : ℝ) :
    SatisfiesNashStationarity m (projectionDynamic A m) := by
  intro v σ hσ
  have hσE : (WithLp.toLp 2 σ : EuclideanSpace ℝ A) ∈ scaledSimplexEuclid A m :=
    toLp_mem_scaledSimplexEuclid_iff.mpr hσ
  have hzero : projectionDynamic A m v σ = 0 ↔
      PaperLib.Optimization.vectorFieldProj (E := EuclideanSpace ℝ A) (scaledSimplexEuclid A m)
        (WithLp.toLp 2 σ) (WithLp.toLp 2 v) = 0 := by
    constructor
    · intro h
      exact (EuclideanSpace.equiv A ℝ).injective (by simpa [projectionDynamic_def] using h)
    · intro h
      simp [projectionDynamic_def, h]
  rw [hzero, PaperLib.Optimization.vectorFieldProj_eq_zero_iff_inner_le_zero
    (E := EuclideanSpace ℝ A) (convex_scaledSimplexEuclid m) hσE, mem_bestRespSimplex_iff]
  constructor
  · intro hnorm
    refine ⟨hσ, fun σ' hσ' ↦ ?_⟩
    have hinner := hnorm (WithLp.toLp 2 σ' : EuclideanSpace ℝ A)
      (toLp_mem_scaledSimplexEuclid_iff.mpr hσ')
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial, dotProduct, PiLp.sub_apply] at hinner
    have hrew : ∑ a, (σ a - σ' a) * v a = -(∑ a, (σ' a - σ a) * v a) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  · rintro ⟨_, hbr⟩ y hy
    have hinner : 0 ≤ ∑ a, (σ a - y a) * v a := hbr (WithLp.ofLp y) hy
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    have hrew : ∑ a, (y a - σ a) * v a = -(∑ a, (σ a - y a) * v a) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith

namespace PopulationGame

variable {P : Type*} {A : P → Type*} [Fintype P] [∀ ρ, Fintype (A ρ)]

/-- A social state $\chi \in X$ is a **rest point** of the evolutionary mean dynamics
$\dot{\chi}_\rho = \eta_\rho H_\rho(F_\rho(\chi), \chi_\rho)$ of `F` if every population vector
field vanishes at $\chi$. -/
def IsRestPoint (F : PopulationGame P A) (η : P → ℝ)
    (H : ∀ ρ, (A ρ → ℝ) → (A ρ → ℝ) → (A ρ → ℝ)) (χ : ∀ ρ, A ρ → ℝ) : Prop :=
  χ ∈ F.socialStateSet ∧ ∀ ρ, η ρ • H ρ (F.payoff ρ χ) (χ ρ) = 0

/-- Definitional unfolding of `PopulationGame.IsRestPoint`. -/
lemma isRestPoint_def (F : PopulationGame P A) (η : P → ℝ)
    (H : ∀ ρ, (A ρ → ℝ) → (A ρ → ℝ) → (A ρ → ℝ)) (χ : ∀ ρ, A ρ → ℝ) :
    F.IsRestPoint η H χ = (χ ∈ F.socialStateSet ∧ ∀ ρ, η ρ • H ρ (F.payoff ρ χ) (χ ρ) = 0) := by
  rfl

/-- Equivalence characterization of `PopulationGame.IsRestPoint`. -/
@[simp]
lemma isRestPoint_iff (F : PopulationGame P A) (η : P → ℝ)
    (H : ∀ ρ, (A ρ → ℝ) → (A ρ → ℝ) → (A ρ → ℝ)) {χ : ∀ ρ, A ρ → ℝ} :
    F.IsRestPoint η H χ ↔ χ ∈ F.socialStateSet ∧ ∀ ρ, η ρ • H ρ (F.payoff ρ χ) (χ ρ) = 0 := by
  rfl

/-- Under positive revision rates $\eta_\rho > 0$ and Nash-stationary mean dynamics $H_\rho$, the
rest points of the classical evolutionary dynamics coincide with the Nash equilibria of `F`. -/
theorem isRestPoint_iff_isNashEquilibrium (F : PopulationGame P A) {η : P → ℝ}
    (hη : ∀ ρ, 0 < η ρ) {H : ∀ ρ, (A ρ → ℝ) → (A ρ → ℝ) → (A ρ → ℝ)}
    (hNS : ∀ ρ, SatisfiesNashStationarity (F.mass ρ) (H ρ)) {χ : ∀ ρ, A ρ → ℝ} :
    F.IsRestPoint η H χ ↔ F.IsNashEquilibrium χ := by
  simp only [isRestPoint_iff, isNashEquilibrium_iff]
  refine and_congr_right fun hχ ↦ forall_congr' fun ρ ↦ ?_
  rw [smul_eq_zero, or_iff_right (hη ρ).ne', hNS ρ (F.payoff ρ χ) (χ ρ) (hχ ρ (Set.mem_univ ρ)),
    bestResp_def]

end PopulationGame

end EvolutionaryDynamics

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Two-population matching-pennies population game on `Fin 2` with unit masses:
population `0` earns $(\chi_1(0) - \chi_1(1),\, \chi_1(1) - \chi_1(0))$ and population `1` earns
$(\chi_0(1) - \chi_0(0),\, \chi_0(0) - \chi_0(1))$. -/
noncomputable def matchingPenniesPopGame : PopulationGame (Fin 2) (fun _ ↦ Fin 2) where
  mass := fun _ ↦ 1
  mass_nonneg := fun _ ↦ zero_le_one
  payoff := fun ρ χ a ↦
    if ρ = 0 then
      if a = 0 then χ 1 0 - χ 1 1 else χ 1 1 - χ 1 0
    else
      if a = 0 then χ 0 1 - χ 0 0 else χ 0 0 - χ 0 1
  continuousOn_payoff := fun ρ ↦ by
    refine continuousOn_pi.mpr fun a ↦ ?_
    have hcoord (σ b : Fin 2) :
        Continuous (fun χ : Fin 2 → Fin 2 → ℝ ↦ χ σ b) :=
      (continuous_apply b).comp (continuous_apply σ)
    fin_cases ρ <;> fin_cases a <;>
      exact ((hcoord _ _).sub (hcoord _ _)).continuousOn

/-- The uniform distribution $(1/2, 1/2)$ in both populations is a Nash equilibrium of
`matchingPenniesPopGame`. -/
theorem isNashEquilibrium_matchingPenniesPopGame_uniform :
    matchingPenniesPopGame.IsNashEquilibrium (fun _ _ ↦ (1 / 2 : ℝ)) := by
  have hmem :
      (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 / 2 : ℝ)) ∈ matchingPenniesPopGame.socialStateSet := by
    rw [PopulationGame.mem_socialStateSet_iff]
    intro ρ
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1
    simp
  refine ⟨hmem, fun ρ ↦ ⟨hmem ρ (Set.mem_univ ρ), fun σ' _ ↦ ?_⟩⟩
  fin_cases ρ <;> simp [matchingPenniesPopGame]

/-- Pure strategies $(1, 0)$ in both populations do not form a Nash equilibrium of
`matchingPenniesPopGame`. -/
theorem not_isNashEquilibrium_matchingPenniesPopGame_pure :
    ¬ matchingPenniesPopGame.IsNashEquilibrium (fun _ ↦ Pi.single (0 : Fin 2) (1 : ℝ)) := by
  intro hne
  have h1 := (hne.2 1).2 (Pi.single (1 : Fin 2) (1 : ℝ))
    (single_mem_scaledSimplex zero_le_one (1 : Fin 2))
  simp [matchingPenniesPopGame, Fin.sum_univ_two] at h1
  linarith

/-- At the uniform Nash equilibrium of `matchingPenniesPopGame`, the projection dynamic vanishes
for every population. -/
theorem projectionDynamic_matchingPennies_uniform_eq_zero (ρ : Fin 2) :
    projectionDynamic (Fin 2) (matchingPenniesPopGame.mass ρ)
      (matchingPenniesPopGame.payoff ρ (fun _ _ ↦ (1 / 2 : ℝ))) (fun _ ↦ (1 / 2 : ℝ)) = 0 := by
  have h := isNashEquilibrium_matchingPenniesPopGame_uniform
  exact (projectionDynamic_satisfiesNashStationarity (matchingPenniesPopGame.mass ρ)
    (matchingPenniesPopGame.payoff ρ (fun _ _ ↦ (1 / 2 : ℝ))) (fun _ ↦ (1 / 2 : ℝ))
    (h.1 ρ (Set.mem_univ ρ))).mpr (h.2 ρ)

end Witnesses

end GameTheory
