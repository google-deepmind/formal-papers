module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.ContactProcessPhaseTransition.OrientedContour
public import PaperLib.Probability.ContactProcessPhaseTransition.SubcriticalExtinction
public import PaperLib.Probability.Independence.DependencyGraph

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Brickwork Renormalization and Harris's Contact Process Phase Transition on $\mathbb{Z}^d$

This module develops brickwork renormalization and Harris's contact process phase transition,
synthesizing finite-graph product factorization, two-site full-infection gate bounds, oriented
quadrant site percolation Peierls bounds, and bounded-degree expected-mass decay to prove
Harris's non-degenerate phase transition for the contact process across all spatial dimensions
$d \ge 1$ on the nearest-neighbor integer lattice $\mathbb{Z}^d$:

1. **Brickwork gate geometry and finite-horizon domination on $\mathbb{Z}$**:
   two-vertex gate intervals `ProbabilityTheory.brickworkGate` $I_{x, y} = \{x - y, x - y + 1\}$,
   finite spatial windows `ProbabilityTheory.brickworkWindow` $F_M = [-M, M + 1] \cap \mathbb{Z}$,
   pairwise disjointness across each $\ell_1$-slice `ProbabilityTheory.orientedLevelFinset`,
   single-site parent-child overlaps, and the $M$-step semigroup domination
   $\mathbb{P}_p^{\mathrm{op}}(\mathcal{S}_{M - 1}^{\mathrm{op}}) \le
   (P_{M T}^{G_{\mathbb{Z}}[F_M], \lambda}\mathbf{1}_{\mathrm{surv}})(\{0\})$.
2. **Explicit supercritical survival on $\mathbb{Z}$ and critical bounds on $\mathbb{Z}^d$**:
   supercritical density $\theta^{\mathrm{cp}}(\lambda, x) \ge 895 / 1024 > 0$ for
   $\lambda \ge 45056$, the zero-dimensional degenerate boundary case
   $\theta_{\mathbb{Z}^0}^{\mathrm{cp}}(\lambda, x) = 0$ and
   $\lambda_c^{\mathrm{cp}}(\mathbb{Z}^0, x) = \infty$, translation invariance, first-axis
   lattice embedding `SimpleGraph.intLineToLatticeHom`, and the sharp critical-rate window
   $0 < \frac{1}{2 d} \le \lambda_c^{\mathrm{cp}}(\mathbb{Z}^d, x) \le 45056 < \infty$ for all
   $d \ge 1$.

## Main declarations
* `ProbabilityTheory.brickworkGate`, `ProbabilityTheory.brickworkWindow`.
* `ProbabilityTheory.pairwiseDisjoint_brickworkGate`,
  `ProbabilityTheory.brickworkGate_inter_add_left`,
  `ProbabilityTheory.brickworkGate_inter_add_right`.
* `ProbabilityTheory.orientedLevelEvent_le_finiteSubgraphSurv_intLineGraph`,
  `ProbabilityTheory.orientedTheta_le_exhaustionSurvProbVert_intLineGraph`,
  `ProbabilityTheory.orientedTheta_le_contactThetaVert_intLineGraph`.
* `ProbabilityTheory.contactThetaVert_intLineGraph_ge_of_le`,
  `ProbabilityTheory.intLineGraph_contactCritRate_bounds`.
* `SimpleGraph.intLineToLatticeHom`,
  `ProbabilityTheory.contactThetaVert_intLatticeGraph_zero`,
  `ProbabilityTheory.contactCritRate_intLatticeGraph_zero`,
  `ProbabilityTheory.contactThetaVert_intLatticeGraph_eq_zero_of_lt`,
  `ProbabilityTheory.contactThetaVert_intLatticeGraph_ge_of_le`,
  `ProbabilityTheory.intLatticeGraph_contactCritRate_bounds`.
-/

@[expose] public section

noncomputable section

open Combinatorics.Grid MeasureTheory SimpleGraph
open scoped ENNReal

namespace SimpleGraph

/-- Translation by $t \in \mathbb{Z}$ as a graph automorphism of `SimpleGraph.intLineGraph`. -/
def intLineTranslateIso (t : ℤ) : intLineGraph ≃g intLineGraph where
  toFun k := k + t
  invFun k := k - t
  left_inv k := add_sub_cancel_right k t
  right_inv k := sub_add_cancel k t
  map_rel_iff' := by simp [intLineGraph_adj, add_sub_add_right_eq_sub]

/-- Definitional expansion of the underlying map of `intLineTranslateIso`. -/
theorem intLineTranslateIso_def (t : ℤ) :
    (intLineTranslateIso t : ℤ → ℤ) = fun k ↦ k + t := rfl

/-- Pointwise evaluation of `intLineTranslateIso t` at `k`. -/
@[simp, grind =]
theorem intLineTranslateIso_apply (t k : ℤ) : intLineTranslateIso t k = k + t := rfl

/-- Pointwise evaluation of `(intLineTranslateIso t).symm` at `k`. -/
@[simp, grind =]
theorem intLineTranslateIso_symm_apply (t k : ℤ) : (intLineTranslateIso t).symm k = k - t := rfl

/-- First-coordinate-axis graph homomorphism $\mathbb{Z} \to \mathbb{Z}^d$ for $d \ge 1$, sending
$k \in \mathbb{Z}$ to $(k, 0, \dots, 0) \in \mathbb{Z}^d$. -/
def intLineToLatticeHom {d : ℕ} (hd : 1 ≤ d) : intLineGraph →g intLatticeGraph d where
  toFun k := intAxisPoint d ⟨0, hd⟩ k
  map_rel' {a b} hadj := by
    rw [intLatticeGraph_adj_iff_exists_unique_coord]
    refine ⟨⟨0, hd⟩, fun j hj ↦ ?_, ?_⟩
    · simp [hj]
    · simpa using intLineGraph_adj.mp hadj

/-- Pointwise evaluation of `intLineToLatticeHom hd` at `k`. -/
@[simp, grind =]
theorem intLineToLatticeHom_apply {d : ℕ} (hd : 1 ≤ d) (k : ℤ) :
    intLineToLatticeHom hd k = intAxisPoint d ⟨0, hd⟩ k := rfl

/-- `intLineToLatticeHom` maps the origin $0 \in \mathbb{Z}$ to $0 \in \mathbb{Z}^d$. -/
theorem intLineToLatticeHom_zero {d : ℕ} (hd : 1 ≤ d) :
    intLineToLatticeHom hd 0 = 0 := intAxisPoint_zero d ⟨0, hd⟩

/-- Injectivity of the first-axis lattice homomorphism `intLineToLatticeHom`. -/
theorem injective_intLineToLatticeHom {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (intLineToLatticeHom hd) := fun a b h ↦ by
  have h0 := congr_fun h ⟨0, hd⟩
  simpa [intLineToLatticeHom_apply] using h0

/-- Every vertex in `SimpleGraph.intLineGraph` has degree $2$. -/
@[simp]
theorem intLineGraph_degree (z : ℤ) : intLineGraph.degree z = 2 := by
  rw [← intLineGraph.card_neighborFinset_eq_degree]
  have heq : intLineGraph.neighborFinset z = {z - 1, z + 1} := by
    ext b
    simp only [mem_neighborFinset, intLineGraph_adj, Finset.mem_insert, Finset.mem_singleton]
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
  rw [heq, Finset.card_pair (by omega)]

/-- The integer line graph `SimpleGraph.intLineGraph` is regular of degree $2$. -/
theorem isRegularOfDegree_intLineGraph : intLineGraph.IsRegularOfDegree 2 := intLineGraph_degree

end SimpleGraph

namespace ProbabilityTheory

/-! ### Brickwork gate geometry on $\mathbb{Z}$ -/

section BrickworkGeometry

/-- Two-element brickwork gate interval $I_{x, y} = \{x - y, x - y + 1\} \subseteq \mathbb{Z}$
associated with $(x, y) \in \mathbb{N}^2$. -/
def brickworkGate (z : ℕ × ℕ) : Finset ℤ := {(z.1 : ℤ) - z.2, (z.1 : ℤ) - z.2 + 1}

/-- Definitional expansion of `brickworkGate`. -/
theorem brickworkGate_def (z : ℕ × ℕ) :
    brickworkGate z = {(z.1 : ℤ) - z.2, (z.1 : ℤ) - z.2 + 1} := rfl

/-- Membership characterization for `brickworkGate z`. -/
@[simp, grind =]
theorem mem_brickworkGate_iff {z : ℕ × ℕ} {k : ℤ} :
    k ∈ brickworkGate z ↔ k = (z.1 : ℤ) - z.2 ∨ k = (z.1 : ℤ) - z.2 + 1 := by
  rw [brickworkGate_def, Finset.mem_insert, Finset.mem_singleton]

/-- Every brickwork gate interval `brickworkGate z` has cardinality $2$. -/
@[simp]
theorem card_brickworkGate (z : ℕ × ℕ) : (brickworkGate z).card = 2 := by
  rw [brickworkGate_def, Finset.card_pair (by omega)]

/-- The origin brickwork gate is `brickworkGate (0, 0) = {0, 1}`. -/
@[simp]
theorem brickworkGate_zero : brickworkGate (0, 0) = {0, 1} := by
  ext k; simp [mem_brickworkGate_iff]

/-- Distinct sites on the same $\ell_1$-level $x + y = m$ determine disjoint gate intervals in
$\mathbb{Z}$. -/
theorem disjoint_brickworkGate_of_ne {z z' : ℕ × ℕ} {m : ℕ} (hz : z.1 + z.2 = m)
    (hz' : z'.1 + z'.2 = m) (hne : z ≠ z') : Disjoint (brickworkGate z) (brickworkGate z') := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  have hx_ne : z.1 ≠ z'.1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
  rcases mem_brickworkGate_iff.mp hk with rfl | rfl <;>
    rcases mem_brickworkGate_iff.mp hk' with heq | heq <;> omega

/-- For each level $m \in \mathbb{N}$, the $m + 1$ gate intervals $\{I_z : z \in L_m\}$ are
pairwise disjoint. -/
theorem pairwiseDisjoint_brickworkGate (m : ℕ) :
    Set.PairwiseDisjoint (orientedLevelFinset m : Set (ℕ × ℕ)) brickworkGate :=
  fun _ hz _ hz' hne ↦ disjoint_brickworkGate_of_ne
    (mem_orientedLevelFinset_iff.mp hz) (mem_orientedLevelFinset_iff.mp hz') hne

/-- Whenever $x + y \le m$, the gate interval $I_{x, y}$ lies inside
$[-m, m + 1] \cap \mathbb{Z}$. -/
theorem brickworkGate_subset_Icc {z : ℕ × ℕ} {m : ℕ} (hz : z.1 + z.2 ≤ m) :
    brickworkGate z ⊆ Finset.Icc (-(m : ℤ)) ((m : ℤ) + 1) := fun k hk ↦ by
  rw [Finset.mem_Icc]
  rcases mem_brickworkGate_iff.mp hk with rfl | rfl <;> omega

/-- Right-child gate overlap: $I_{x, y} \cap I_{x + 1, y} = \{x - y + 1\}$. -/
@[simp]
theorem brickworkGate_inter_add_left (x y : ℕ) :
    brickworkGate (x, y) ∩ brickworkGate (x + 1, y) = {(x : ℤ) - y + 1} := by
  ext k
  simp only [Finset.mem_inter, mem_brickworkGate_iff, Finset.mem_singleton, Nat.cast_add,
    Nat.cast_one]
  omega

/-- Up-child gate overlap: $I_{x, y} \cap I_{x, y + 1} = \{x - y\}$. -/
@[simp]
theorem brickworkGate_inter_add_right (x y : ℕ) :
    brickworkGate (x, y) ∩ brickworkGate (x, y + 1) = {(x : ℤ) - y} := by
  ext k
  simp only [Finset.mem_inter, mem_brickworkGate_iff, Finset.mem_singleton, Nat.cast_add,
    Nat.cast_one]
  omega

/-- Nonemptiness of the right-child gate intersection $I_{x, y} \cap I_{x + 1, y}$. -/
theorem nonempty_brickworkGate_inter_add_left (x y : ℕ) :
    (brickworkGate (x, y) ∩ brickworkGate (x + 1, y)).Nonempty := by
  rw [brickworkGate_inter_add_left]; exact Finset.singleton_nonempty _

/-- Nonemptiness of the up-child gate intersection $I_{x, y} \cap I_{x, y + 1}$. -/
theorem nonempty_brickworkGate_inter_add_right (x y : ℕ) :
    (brickworkGate (x, y) ∩ brickworkGate (x, y + 1)).Nonempty := by
  rw [brickworkGate_inter_add_right]; exact Finset.singleton_nonempty _

/-- Along any oriented step $z \to_{\mathrm{op}} z'$, the parent and child gate intervals share a
common integer site. -/
theorem nonempty_brickworkGate_inter_of_step {z z' : ℕ × ℕ} (h : OrientedQuadStep z z') :
    (brickworkGate z ∩ brickworkGate z').Nonempty := by
  rcases z with ⟨x, y⟩
  rcases orientedQuadStep_iff.mp h with rfl | rfl
  · exact nonempty_brickworkGate_inter_add_left x y
  · exact nonempty_brickworkGate_inter_add_right x y

/-- Finite spatial brickwork window $F_M = [-M, M + 1] \cap \mathbb{Z}$. -/
def brickworkWindow (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1)

/-- Definitional expansion of `brickworkWindow`. -/
theorem brickworkWindow_def (M : ℕ) :
    brickworkWindow M = Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1) := rfl

/-- Membership characterization for `brickworkWindow M`. -/
@[simp, grind =]
theorem mem_brickworkWindow_iff {M : ℕ} {k : ℤ} :
    k ∈ brickworkWindow M ↔ -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) + 1 := Finset.mem_Icc

/-- The origin $0 \in \mathbb{Z}$ belongs to every brickwork window `brickworkWindow M`. -/
theorem zero_mem_brickworkWindow (M : ℕ) : (0 : ℤ) ∈ brickworkWindow M := by
  rw [mem_brickworkWindow_iff]; omega

/-- Whenever $x + y \le M$, the gate interval `brickworkGate (x, y)` is contained in
`brickworkWindow M`. -/
theorem brickworkGate_subset_brickworkWindow {z : ℕ × ℕ} {M : ℕ} (hz : z.1 + z.2 ≤ M) :
    brickworkGate z ⊆ brickworkWindow M := brickworkGate_subset_Icc hz

end BrickworkGeometry

/-! ### Finite-horizon brickwork domination on `SimpleGraph.intLineGraph` -/

section BrickworkDomination

private def gateFullConfig {V ι : Type*} {B : ι → Set V} (u₀ v₀ : ∀ i, B i)
    (η : Finset V) (i : ι) : Bool := by
  classical exact decide ((u₀ i).val ∈ η ∧ (v₀ i).val ∈ η)

@[simp]
private lemma gateFullConfig_eq_true_iff {V ι : Type*} {B : ι → Set V}
    {u₀ v₀ : ∀ i, B i} {η : Finset V} {i : ι} :
    gateFullConfig u₀ v₀ η i = true ↔ (u₀ i).val ∈ η ∧ (v₀ i).val ∈ η := by
  classical simp [gateFullConfig]

@[simp]
private lemma gateFullConfig_eq_false_iff {V ι : Type*} {B : ι → Set V}
    {u₀ v₀ : ∀ i, B i} {η : Finset V} {i : ι} :
    gateFullConfig u₀ v₀ η i = false ↔ ¬ ((u₀ i).val ∈ η ∧ (v₀ i).val ∈ η) := by
  classical simp [gateFullConfig]

private def gateSuccessProb {V ι : Type*} (H : SimpleGraph V) (rate T : ℝ)
    (hT : 0 ≤ T) (B : ι → Set V) [∀ i, Fintype (B i)] (u₀ v₀ : ∀ i, B i) (ξ : Finset V)
    (i : ι) : unitInterval :=
  ⟨contactSemigroup (H.induce (B i)) rate T (bothInfectedObs (u₀ i) (v₀ i))
    (restrictFinset (B i) ξ),
   contactSemigroup_nonneg (H.induce (B i)) rate hT
     (fun η ↦ by
       rw [bothInfectedObs_eq_indicator]
       exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) η) _,
   (contactSemigroup_mono_fun (H.induce (B i)) rate hT
     (fun η ↦ by
       rw [bothInfectedObs_eq_indicator]
       exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) η) _).trans_eq
     (congrFun (contactSemigroup_const (H.induce (B i)) rate T 1) _)⟩

private theorem contactSemigroup_gate_bernoulli
    {V ι : Type*} [Fintype V] [Finite ι] (H : SimpleGraph V) (rate T : ℝ) (hT : 0 ≤ T)
    (B : ι → Set V) [∀ i, Fintype (B i)] (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hedge : ∀ ⦃u v : V⦄, H.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (u₀ v₀ : ∀ i, B i) (Φ : (ι → Bool) → ℝ) (ξ : Finset V) :
    contactSemigroup H rate T (fun η ↦ Φ (gateFullConfig u₀ v₀ η)) ξ =
      ∫ ω, Φ ω ∂bernoulliProdMeasure (gateSuccessProb H rate T hT B u₀ v₀ ξ) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let q := gateSuccessProb H rate T hT B u₀ v₀ ξ
  let g := gateFullConfig u₀ v₀
  let factor (ω : ι → Bool) (i : ι) (ζ : Finset (B i)) : ℝ :=
    if ω i then bothInfectedObs (u₀ i) (v₀ i) ζ else 1 - bothInfectedObs (u₀ i) (v₀ i) ζ
  have hfactor (ω : ι → Bool) (η : Finset V) :
      (∏ i : ι, factor ω i (restrictFinset (B i) η)) = if ω = g η then 1 else 0 := by
    by_cases hω : ω = g η
    · subst hω; simp only [↓reduceIte]; refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : (u₀ i).val ∈ η ∧ (v₀ i).val ∈ η
      · have hmem : u₀ i ∈ restrictFinset (B i) η ∧ v₀ i ∈ restrictFinset (B i) η := by simp [hi]
        simp [g, hi, factor, bothInfectedObs_eq_one_iff.mpr hmem]
      · have hnmem : ¬ (u₀ i ∈ restrictFinset (B i) η ∧ v₀ i ∈ restrictFinset (B i) η) := by
          simpa using hi
        simp [g, hi, factor, bothInfectedObs_eq_zero_iff.mpr hnmem]
    · simp only [hω, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i, ω i ≠ g η i := by
        by_contra hall; push Not at hall; exact hω (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hωi : ω i
      · have hgtrue : g η i = true := by cases hgi : g η i <;> simp_all
        have hmem : u₀ i ∈ restrictFinset (B i) η ∧ v₀ i ∈ restrictFinset (B i) η := by
          simp [gateFullConfig_eq_true_iff.mp hgtrue]
        simp [factor, hωi, bothInfectedObs_eq_one_iff.mpr hmem]
      · have hgfalse : g η i = false := by cases hgi : g η i <;> simp_all
        have hnmem : ¬ (u₀ i ∈ restrictFinset (B i) η ∧ v₀ i ∈ restrictFinset (B i) η) := by
          simpa using gateFullConfig_eq_false_iff.mp hgfalse
        simp [factor, hωi, bothInfectedObs_eq_zero_iff.mpr hnmem]
  have hexpand : (fun η : Finset V ↦ Φ (g η)) =
      ∑ ω : ι → Bool, Φ ω • fun η : Finset V ↦ ∏ i : ι, factor ω i (restrictFinset (B i) η) := by
    ext η; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfactor]; simp
  change contactSemigroup H rate T (fun η ↦ Φ (g η)) ξ = ∫ ω, Φ ω ∂bernoulliProdMeasure q
  rw [hexpand, contactSemigroup_def, map_sum, Finset.sum_apply]
  rw [integral_bernoulliProdMeasure_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def,
    contactSemigroup_prod_blocks H rate B hdisj hedge (factor ω) T ξ, mul_comm (Φ ω)]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hωi : ω i
  · dsimp only [factor]; simp only [hωi, Bool.false_eq_true, ↓reduceIte]
    change contactSemigroup (H.induce (B i)) rate T
      ((fun _ ↦ (1 : ℝ)) - bothInfectedObs (u₀ i) (v₀ i)) (restrictFinset (B i) ξ) = 1 - (q i : ℝ)
    rw [contactSemigroup_def, map_sub, Pi.sub_apply, jumpSemigroup_const, ← contactSemigroup_def]
    rfl
  · dsimp only [factor]; simp only [hωi, ↓reduceIte]; rfl

private theorem le_integral_bernoulliProdMeasure_of_active
    {ι : Type*} [Finite ι] (p : unitInterval) (q : ι → unitInterval)
    (P : ι → Prop) [DecidablePred P]
    (hq : ∀ i : ι, P i → p ≤ q i) {Φ : (ι → Bool) → ℝ} (hΦ_mono : Monotone Φ)
    (hΦ_inv : ∀ σ : ι → Bool, Φ (fun i ↦ if P i then σ i else true) = Φ σ) :
    ∫ σ, Φ σ ∂bernoulliHomMeasure ι p ≤ ∫ ω, Φ ω ∂bernoulliProdMeasure q := by
  let lift (σ : ι → Bool) (i : ι) : Bool := if P i then σ i else true
  let q' (i : ι) : unitInterval := if P i then q i else 1
  have hmap : (bernoulliProdMeasure q).map lift = bernoulliProdMeasure q' := by
    let g (i : ι) (b : Bool) : Bool := if P i then b else true
    have hg (i : ι) : Measurable (g i) := measurable_of_countable _
    have h1 : lift = fun ω i ↦ g i (ω i) := rfl
    rw [h1, bernoulliProdMeasure_def, bernoulliProdMeasure_def, Measure.infinitePi_map_pi _ hg]
    congr 1 with i
    rw [map_bernoulliMeasure' true false (hg i) (q i)]
    by_cases hi : P i <;> [simp [g, q', hi]; simp [g, q', hi, bernoulliMeasure_def]]
  have hpq' : (fun _ : ι ↦ p) ≤ q' := fun i ↦ by
    by_cases hi : P i
    · simpa [q', hi] using hq i hi
    · simp only [q', hi, ↓reduceIte]; exact Subtype.mk_le_mk.mpr p.property.2
  have hmono := integral_bernoulliProdMeasure_mono hpq' hΦ_mono
    Integrable.of_finite Integrable.of_finite
  rw [← bernoulliHomMeasure_def] at hmono
  refine hmono.trans_eq ?_
  rw [← hmap, integral_map (measurable_of_countable lift).aemeasurable
    Integrable.of_finite.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun σ ↦ hΦ_inv σ)

private def activeGatesOnWindow (M m : ℕ)
    (ξ : Finset ↥(brickworkWindow M : Set ℤ)) : Finset (ℕ × ℕ) :=
  (orientedLevelFinset m).filter fun z ↦
    ∃ w ∈ ξ, w.val ∈ brickworkGate z

private def brickworkLayerObs (p : unitInterval) (M m : ℕ)
    (ξ : Finset ↥(brickworkWindow M : Set ℤ)) : ℝ :=
  if m < M then orientedSliceReachProb p (M - 1) (activeGatesOnWindow M m ξ)
  else contactSurvObs ξ

private lemma brickworkLayerObs_mono (p : unitInterval) (M m : ℕ) :
    Monotone (brickworkLayerObs p M m) := fun ξ₁ ξ₂ h₁₂ ↦ by
  dsimp only [brickworkLayerObs]
  split_ifs with hm
  · refine orientedSliceReachProb_mono p (M - 1) fun z hz ↦ ?_
    obtain ⟨hzm, w, hw, hwg⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzm, w, h₁₂ hw, hwg⟩
  · exact contactSurvObs_mono h₁₂

private def brickworkMatchingGraph (M m : ℕ) : SimpleGraph ↥(brickworkWindow M : Set ℤ) where
  Adj a b := a ≠ b ∧ ∃ z ∈ orientedLevelFinset m, a.val ∈ brickworkGate z ∧ b.val ∈ brickworkGate z
  symm := ⟨fun _ _ ⟨hne, z, hz, ha, hb⟩ ↦ ⟨hne.symm, z, hz, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma brickworkMatchingGraph_le_induce {M m : ℕ} :
    brickworkMatchingGraph M m ≤ intLineGraph.induce (brickworkWindow M : Set ℤ) := by
  intro a b ⟨hne, z, _, ha, hb⟩
  have hval_ne : a.val ≠ b.val := fun heq ↦ hne (Subtype.ext heq)
  change intLineGraph.Adj a.val b.val
  rw [intLineGraph_adj]
  rcases mem_brickworkGate_iff.mp ha with ha' | ha' <;>
    rcases mem_brickworkGate_iff.mp hb with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hval_ne
  · rw [show a.val - b.val = -1 by omega]; norm_num
  · rw [show a.val - b.val = 1 by omega]; norm_num
  · exact absurd (ha'.trans hb'.symm) hval_ne

private lemma brickworkLayerObs_step_le
    {rate T : ℝ} (hrate : 1 ≤ rate) (hT : 0 < T)
    (hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1)
    {M m : ℕ} (hM : 1 ≤ M) (hm : m < M)
    (ξ : Finset ↥(brickworkWindow M : Set ℤ)) :
    let : Fintype ↥(brickworkWindow M : Set ℤ) := (brickworkWindow M).fintypeCoeSort
    let p : unitInterval := ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩
    brickworkLayerObs p M m ξ ≤
      contactSemigroup (intLineGraph.induce (brickworkWindow M : Set ℤ)) rate T
        (brickworkLayerObs p M (m + 1)) ξ := by
  classical
  let : Fintype ↥(brickworkWindow M : Set ℤ) := (brickworkWindow M).fintypeCoeSort
  let W := ↥(brickworkWindow M : Set ℤ)
  let p : unitInterval := ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩
  let ι := ↥(orientedLevelFinset m : Set (ℕ × ℕ))
  let : Fintype ι := (orientedLevelFinset m).fintypeCoeSort
  let B (i : ι) : Set W := {w : W | w.val ∈ brickworkGate i.val}
  let H := brickworkMatchingGraph M m
  have hdisj : Pairwise fun i j : ι ↦ Disjoint (B i) (B j) := fun i j hij ↦
    Set.disjoint_left.mpr fun w hwi hwj ↦ Finset.disjoint_left.mp
      (pairwiseDisjoint_brickworkGate m i.property j.property (Subtype.coe_ne_coe.mpr hij)) hwi hwj
  have hedge : ∀ ⦃u v : W⦄, H.Adj u v → ∃ i : ι, u ∈ B i ∧ v ∈ B i :=
    fun _ _ ⟨_, z, hz, hu, hv⟩ ↦ ⟨⟨z, hz⟩, hu, hv⟩
  have hu_mem (i : ι) : ((i.val.1 : ℤ) - i.val.2) ∈ brickworkWindow M :=
    brickworkGate_subset_brickworkWindow
        ((mem_orientedLevelFinset_iff.mp i.property).le.trans hm.le)
      (mem_brickworkGate_iff.mpr (Or.inl rfl))
  have hv_mem (i : ι) : ((i.val.1 : ℤ) - i.val.2 + 1) ∈ brickworkWindow M :=
    brickworkGate_subset_brickworkWindow
        ((mem_orientedLevelFinset_iff.mp i.property).le.trans hm.le)
      (mem_brickworkGate_iff.mpr (Or.inr rfl))
  let u₀ (i : ι) : B i :=
      ⟨⟨(i.val.1 : ℤ) - i.val.2, hu_mem i⟩, mem_brickworkGate_iff.mpr (Or.inl rfl)⟩
  let v₀ (i : ι) : B i :=
    ⟨⟨(i.val.1 : ℤ) - i.val.2 + 1, hv_mem i⟩, mem_brickworkGate_iff.mpr (Or.inr rfl)⟩
  have hadj_B (i : ι) : (H.induce (B i)).Adj (u₀ i) (v₀ i) := by
    change H.Adj (u₀ i).val (v₀ i).val
    refine ⟨fun h ↦ ?_, i.val, i.property, (u₀ i).property, (v₀ i).property⟩
    have hv : ((u₀ i).val : ℤ) = ((v₀ i).val : ℤ) := congrArg Subtype.val h
    dsimp only [u₀, v₀] at hv; omega
  let U := activeGatesOnWindow M m ξ
  have hU_sub : U ⊆ orientedLevelFinset m := Finset.filter_subset _ _
  let q := gateSuccessProb H rate T hT.le B u₀ v₀ ξ
  have hq_active (i : ι) (hi : i.val ∈ U) : p ≤ q i := by
    obtain ⟨_, w, hwξ, hwg⟩ := Finset.mem_filter.mp hi
    have hmem : u₀ i ∈ restrictFinset (B i) ξ ∨ v₀ i ∈ restrictFinset (B i) ξ := by
      rcases mem_brickworkGate_iff.mp hwg with hw1 | hw2
      · refine Or.inl (mem_restrictFinset.mpr ?_)
        have heq : (u₀ i).val = w := Subtype.ext hw1.symm
        exact heq ▸ hwξ
      · refine Or.inr (mem_restrictFinset.mpr ?_)
        have heq : (v₀ i).val = w := Subtype.ext hw2.symm
        exact heq ▸ hwξ
    exact Subtype.mk_le_mk.mpr (le_contactSemigroup_bothInfectedObs (hadj_B i) hrate hT.le hmem)
  suffices hH : brickworkLayerObs p M m ξ ≤
      contactSemigroup H rate T (brickworkLayerObs p M (m + 1)) ξ from
    hH.trans (contactSemigroup_le_of_le (brickworkLayerObs_mono p M (m + 1))
      brickworkMatchingGraph_le_induce le_rfl hT.le ξ)
  have hf_m : brickworkLayerObs p M m ξ = orientedSliceReachProb p (M - 1) U := by
    simp [brickworkLayerObs, hm, U]
  by_cases hm_lt : m < M - 1
  · let Φ (σ : ι → Bool) : ℝ := orientedSliceReachProb p (M - 1)
      ((orientedLevelFinset (m + 1)).filter fun z' ↦
        ∃ u : ι, u.val ∈ U ∧ σ u = true ∧ OrientedQuadStep u.val z')
    have hΦ_mono : Monotone Φ := fun σ₁ σ₂ h₁₂ ↦
      orientedSliceReachProb_mono p (M - 1) fun z' hz' ↦ by
        obtain ⟨hz'm, u, huU, hσ₁, hstep⟩ := Finset.mem_filter.mp hz'
        exact Finset.mem_filter.mpr ⟨hz'm, u, huU, Bool.le_iff_imp.mp (h₁₂ u) hσ₁, hstep⟩
    have hΦ_inv (σ : ι → Bool) : Φ (fun i ↦ if i.val ∈ U then σ i else true) = Φ σ := by
      dsimp only [Φ]; congr 1; ext z'
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun huU ↦ by simp [huU]
    have hpt (η : Finset W) : Φ (gateFullConfig u₀ v₀ η) ≤ brickworkLayerObs p M (m + 1) η := by
      have hm1 : m + 1 < M := by omega
      simp only [Φ, brickworkLayerObs, hm1, ↓reduceIte]
      refine orientedSliceReachProb_mono p (M - 1) fun z' hz' ↦ ?_
      obtain ⟨hz'm, u, _, hgate, hstep⟩ := Finset.mem_filter.mp hz'
      obtain ⟨huη, hvη⟩ := gateFullConfig_eq_true_iff.mp hgate
      obtain ⟨k, hk_inter⟩ := nonempty_brickworkGate_inter_of_step hstep
      obtain ⟨hku, hkz'⟩ := Finset.mem_inter.mp hk_inter
      refine Finset.mem_filter.mpr ⟨hz'm, ?_⟩
      rcases mem_brickworkGate_iff.mp hku with rfl | rfl
      · exact ⟨(u₀ u).val, huη, hkz'⟩
      · exact ⟨(v₀ u).val, hvη, hkz'⟩
    rw [hf_m, orientedSliceReachProb_succ p hm_lt hU_sub]
    exact (le_integral_bernoulliProdMeasure_of_active p q (fun i : ι ↦ i.val ∈ U) hq_active
      hΦ_mono hΦ_inv).trans ((contactSemigroup_gate_bernoulli H rate T hT.le B hdisj hedge u₀ v₀
        Φ ξ).symm.trans_le (contactSemigroup_mono_fun H rate hT.le hpt ξ))
  · have hm_eq : m = M - 1 := by omega
    subst hm_eq
    let Φ (σ : ι → Bool) : ℝ := if ∃ u : ι, u.val ∈ U ∧ σ u = true then 1 else 0
    have hΦ_mono : Monotone Φ := fun σ₁ σ₂ h₁₂ ↦ by
      dsimp only [Φ]
      split_ifs with hex₁ hex₂
      · exact le_rfl
      · obtain ⟨u, huU, h₁⟩ := hex₁
        exact (hex₂ ⟨u, huU, Bool.le_iff_imp.mp (h₁₂ u) h₁⟩).elim
      · norm_num
      · exact le_rfl
    have hΦ_inv (σ : ι → Bool) : Φ (fun i ↦ if i.val ∈ U then σ i else true) = Φ σ := by
      dsimp only [Φ]
      have heqv : (∃ u : ι, u.val ∈ U ∧ (if u.val ∈ U then σ u else true) = true) ↔
          ∃ u : ι, u.val ∈ U ∧ σ u = true :=
        exists_congr fun u ↦ and_congr_right fun huU ↦ by simp [huU]
      split_ifs with h₁ h₂ h₃
      · rfl
      · exact (h₂ (heqv.mp h₁)).elim
      · exact (h₁ (heqv.mpr h₃)).elim
      · rfl
    have hpt (η : Finset W) : Φ (gateFullConfig u₀ v₀ η) ≤ brickworkLayerObs p M (M - 1 + 1) η := by
      have hm1 : ¬ (M - 1 + 1 < M) := by omega
      simp only [Φ, brickworkLayerObs, hm1, ↓reduceIte]
      split_ifs with hex
      · obtain ⟨u, _, hgate⟩ := hex
        obtain ⟨huη, _⟩ := gateFullConfig_eq_true_iff.mp hgate
        rw [contactSurvObs_of_nonempty ⟨(u₀ u).val, huη⟩]
      · exact contactSurvObs_nonneg η
    rw [hf_m, orientedSliceReachProb_base p (M - 1) hU_sub]
    exact (le_integral_bernoulliProdMeasure_of_active p q (fun i : ι ↦ i.val ∈ U) hq_active
      hΦ_mono hΦ_inv).trans ((contactSemigroup_gate_bernoulli H rate T hT.le B hdisj hedge u₀ v₀
        Φ ξ).symm.trans_le (contactSemigroup_mono_fun H rate hT.le hpt ξ))

/-- **Finite-horizon brickwork domination (`contactSemigroup` form)**: for $\lambda \ge 1$,
$T > 0$, $p = e^{-2 T} - e^{-(1 + \lambda) T} \in [0, 1]$, and $M \ge 1$, level-$(M - 1)$
oriented quadrant site percolation survival is dominated by $M T$-step contact survival on
`SimpleGraph.intLineGraph` restricted to $F_M = [-M, M + 1] \cap \mathbb{Z}$ from $\{0\}$. -/
theorem orientedLevelEvent_le_contactSemigroup_intLineGraph
    {rate T : ℝ} (hrate : 1 ≤ rate) (hT : 0 < T)
    (hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1)
    {M : ℕ} (hM : 1 ≤ M) :
    (orientedQuadMeasure ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩).real
      (orientedLevelEvent (M - 1)) ≤
      @contactSemigroup ↥(brickworkWindow M : Set ℤ) (brickworkWindow M).fintypeCoeSort
        (intLineGraph.induce (brickworkWindow M : Set ℤ)) rate ((M : ℝ) * T) contactSurvObs
        (@restrictFinset ℤ (brickworkWindow M : Set ℤ)
          (brickworkWindow M).fintypeCoeSort {0}) := by
  let p : unitInterval := ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩
  let : Fintype ↥(brickworkWindow M : Set ℤ) := (brickworkWindow M).fintypeCoeSort
  let GW := intLineGraph.induce (brickworkWindow M : Set ℤ)
  have hiter : ∀ (k : ℕ) (hk : k ≤ M) (ξ : Finset ↥(brickworkWindow M : Set ℤ)),
      brickworkLayerObs p M (M - k) ξ ≤
        contactSemigroup GW rate ((k : ℝ) * T) (brickworkLayerObs p M M) ξ := by
    intro k
    induction k with
    | zero => intro _ ξ; simp
    | succ k ih =>
      intro hk ξ
      have hstep := brickworkLayerObs_step_le hrate hT hp hM (m := M - (k + 1)) (by omega) ξ
      have hsub : M - (k + 1) + 1 = M - k := by omega
      rw [hsub] at hstep
      have hcomp : ((k + 1 : ℕ) : ℝ) * T = T + (k : ℝ) * T := by push_cast; ring
      rw [hcomp, contactSemigroup_add]
      exact hstep.trans (contactSemigroup_mono_fun GW rate hT.le (ih (by omega)) ξ)
  let ξ₀ := restrictFinset (brickworkWindow M : Set ℤ) ({0} : Finset ℤ)
  have hU0 : activeGatesOnWindow M 0 ξ₀ = {(0, 0)} := by
    ext z
    simp only [activeGatesOnWindow, orientedLevelFinset_zero, Finset.mem_filter,
      Finset.mem_singleton]
    refine ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, ⟨0, zero_mem_brickworkWindow M⟩,
      mem_restrictFinset.mpr (Finset.mem_singleton_self 0), ?_⟩⟩
    subst hz; simp [brickworkGate_zero]
  have hm0 : 0 < M := by omega
  have hf0 : brickworkLayerObs p M 0 ξ₀ =
      (orientedQuadMeasure p).real (orientedLevelEvent (M - 1)) := by
    simp only [brickworkLayerObs, hm0, ↓reduceIte, hU0, orientedSliceReachProb_zero_singleton]
  have hfM : brickworkLayerObs p M M = contactSurvObs := by
    ext η; simp [brickworkLayerObs]
  have hgoal := hiter M le_rfl ξ₀
  rwa [Nat.sub_self, hf0, hfM] at hgoal

/-- **Finite-horizon brickwork domination (`finiteSubgraphSurv` form)**: for $\lambda \ge 1$,
$T > 0$, $p = e^{-2 T} - e^{-(1 + \lambda) T} \in [0, 1]$, and $M \ge 1$,
$\mathbb{P}_p^{\mathrm{op}}(\mathcal{S}_{M - 1}^{\mathrm{op}}) \le
(P_{M T}^{G_{\mathbb{Z}}[F_M], \lambda}\mathbf{1}_{\mathrm{surv}})(\{0\})$. -/
theorem orientedLevelEvent_le_finiteSubgraphSurv_intLineGraph
    {rate T : ℝ} (hrate : 1 ≤ rate) (hT : 0 < T)
    (hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1)
    {M : ℕ} (hM : 1 ≤ M) :
    (orientedQuadMeasure ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩).real
      (orientedLevelEvent (M - 1)) ≤
      finiteSubgraphSurv intLineGraph rate ((M : ℝ) * T) (brickworkWindow M) {0} := by
  rw [finiteSubgraphSurv_def]
  exact orientedLevelEvent_le_contactSemigroup_intLineGraph hrate hT hp hM

/-- Uniform finite-horizon lower bound $\theta_{\mathrm{op}}(p) \le
(P_{M T}^{G_{\mathbb{Z}}[F_M], \lambda}\mathbf{1}_{\mathrm{surv}})(\{0\})$ for $M \ge 1$. -/
theorem orientedTheta_le_finiteSubgraphSurv_intLineGraph
    {rate T : ℝ} (hrate : 1 ≤ rate) (hT : 0 < T)
    (hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1)
    {M : ℕ} (hM : 1 ≤ M) :
    orientedTheta ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩ ≤
      finiteSubgraphSurv intLineGraph rate ((M : ℝ) * T) (brickworkWindow M) {0} := by
  let p : unitInterval := ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩
  have hsub : orientedInfEvent ⊆ orientedLevelEvent (M - 1) :=
    orientedInfEvent_eq_iInter ▸ Set.iInter_subset orientedLevelEvent (M - 1)
  have hle : orientedTheta p ≤ (orientedQuadMeasure p).real (orientedLevelEvent (M - 1)) := by
    rw [orientedTheta_def]; exact measureReal_mono hsub (measure_ne_top _ _)
  exact hle.trans (orientedLevelEvent_le_finiteSubgraphSurv_intLineGraph hrate hT hp hM)

/-- Infinite-volume exhaustion domination: for $\lambda \ge 1$, $T > 0$,
$p = e^{-2 T} - e^{-(1 + \lambda) T} \in [0, 1]$, and every real time $t \ge 0$,
$\theta_{\mathrm{op}}(p) \le s_t^{\mathrm{cp}}(G_{\mathbb{Z}}, \lambda, 0)$. -/
theorem orientedTheta_le_exhaustionSurvProbVert_intLineGraph
    {rate T : ℝ} (hrate : 1 ≤ rate) (hT : 0 < T)
    (hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    orientedTheta ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩ ≤
      exhaustionSurvProbVert intLineGraph rate t 0 := by
  obtain ⟨K, hK⟩ := exists_nat_ge (t / T)
  let M : ℕ := max K 1
  have hM : 1 ≤ M := le_max_right K 1
  have htMT : t ≤ (M : ℝ) * T := by
    have hKM : (K : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left K 1)
    exact (div_le_iff₀ hT).mp (hK.trans hKM)
  have hMT_nn : 0 ≤ (M : ℝ) * T := ht.trans htMT
  have h0_mem : ({0} : Finset ℤ) ⊆ brickworkWindow M :=
    Finset.singleton_subset_iff.mpr (zero_mem_brickworkWindow M)
  rw [exhaustionSurvProbVert_apply]
  exact (orientedTheta_le_finiteSubgraphSurv_intLineGraph hrate hT hp hM).trans <|
    (le_exhaustionSurvProb intLineGraph rate hMT_nn h0_mem).trans
      (exhaustionSurvProb_anti intLineGraph rate ht htMT {0})

/-- Asymptotic survival domination: for $\lambda \ge 1$, $T > 0$, and
$p = e^{-2 T} - e^{-(1 + \lambda) T} \in [0, 1]$,
$\theta_{\mathrm{op}}(p) \le \theta_{G_{\mathbb{Z}}}^{\mathrm{cp}}(\lambda, 0)$. -/
theorem orientedTheta_le_contactThetaVert_intLineGraph
    {rate T : ℝ} (hrate : 1 ≤ rate) (hT : 0 < T)
    (hp : Real.exp (-2 * T) - Real.exp (-(1 + rate) * T) ∈ Set.Icc (0 : ℝ) 1) :
    orientedTheta ⟨Real.exp (-2 * T) - Real.exp (-(1 + rate) * T), hp⟩ ≤
      contactThetaVert intLineGraph rate 0 := by
  rw [contactThetaVert_apply, le_contactTheta_iff]
  intro t ht
  simpa using orientedTheta_le_exhaustionSurvProbVert_intLineGraph hrate hT hp ht

end BrickworkDomination

/-! ### Explicit supercritical survival and critical bounds on $\mathbb{Z}$ -/

section IntLinePhaseTransition

/-- Numerical gate estimate at $T = 1 / 4096$: for every $\lambda \ge 45056$,
$1023 / 1024 \le e^{-2 / 4096} - e^{-(1 + \lambda) / 4096} \le 1$. -/
theorem brickwork_gate_prob_ge_of_le {rate : ℝ} (hrate : 45056 ≤ rate) :
    (1023 : ℝ) / 1024 ≤ Real.exp (-2 * (1 / 4096 : ℝ)) - Real.exp (-(1 + rate) * (1 / 4096 : ℝ)) ∧
      Real.exp (-2 * (1 / 4096 : ℝ)) - Real.exp (-(1 + rate) * (1 / 4096 : ℝ)) ≤ 1 := by
  have h1 : (1 : ℝ) - 2 / 4096 ≤ Real.exp (-2 * (1 / 4096 : ℝ)) := by
    linarith [Real.add_one_le_exp (-2 * (1 / 4096 : ℝ))]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : ((2 : ℝ) ^ 11 : ℝ) ≤ Real.exp 11 := by
    calc (2 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) he2 11
      _ = Real.exp 11 := by rw [← Real.exp_natCast_mul]; norm_num
  have hexp11 : Real.exp 11 ≤ Real.exp ((1 + rate) * (1 / 4096 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2048 : (2048 : ℝ) ≤ Real.exp ((1 + rate) * (1 / 4096 : ℝ)) := by
    have hp2 : (2 : ℝ) ^ 11 = 2048 := by norm_num
    linarith
  have hneg : Real.exp (-(1 + rate) * (1 / 4096 : ℝ)) ≤ (2048 : ℝ)⁻¹ := by
    rw [show -(1 + rate) * (1 / 4096 : ℝ) = -((1 + rate) * (1 / 4096 : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ (by norm_num) h2048
  have hhi : Real.exp (-2 * (1 / 4096 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hpos : 0 ≤ Real.exp (-(1 + rate) * (1 / 4096 : ℝ)) := Real.exp_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Translation invariance of `contactThetaVert` on `SimpleGraph.intLineGraph`. -/
theorem contactThetaVert_intLineGraph_eq (rate : ℝ) (z : ℤ) :
    contactThetaVert intLineGraph rate z = contactThetaVert intLineGraph rate 0 := by
  symm
  simpa [contactThetaVert_apply] using (intLineTranslateIso z).contactTheta_eq rate {0}

/-- Translation invariance of `contactCritRate` on `SimpleGraph.intLineGraph`. -/
theorem contactCritRate_intLineGraph_eq (z : ℤ) :
    contactCritRate intLineGraph z = contactCritRate intLineGraph 0 := by
  symm
  simpa using (intLineTranslateIso z).contactCritRate_eq 0

/-- Subcritical extinction on $\mathbb{Z}$: for $\lambda < 1 / 2$ and $z \in \mathbb{Z}$,
$\theta_{G_{\mathbb{Z}}}^{\mathrm{cp}}(\lambda, z) = 0$. -/
theorem contactThetaVert_intLineGraph_eq_zero_of_lt_half {rate : ℝ} (hrate : rate < 1 / 2)
    (z : ℤ) : contactThetaVert intLineGraph rate z = 0 := by
  have hsub : max rate 0 * (2 : ℕ) < 1 := by
    by_cases h0 : rate ≤ 0
    · simp [max_eq_right h0]
    · rw [max_eq_left (not_le.mp h0).le]; push_cast; linarith
  exact isRegularOfDegree_intLineGraph.contactTheta_eq_zero hsub {z}

/-- **Explicit supercritical contact survival on $\mathbb{Z}$**: for $\lambda \ge 45056$ and
$z \in \mathbb{Z}$, $\theta_{G_{\mathbb{Z}}}^{\mathrm{cp}}(\lambda, z) \ge 895 / 1024$. -/
theorem contactThetaVert_intLineGraph_ge_of_le {rate : ℝ} (hrate : 45056 ≤ rate) (z : ℤ) :
    (895 : ℝ) / 1024 ≤ contactThetaVert intLineGraph rate z := by
  obtain ⟨hlo, hhi⟩ := brickwork_gate_prob_ge_of_le hrate
  have hp : Real.exp (-2 * (1 / 4096 : ℝ)) - Real.exp (-(1 + rate) * (1 / 4096 : ℝ)) ∈
      Set.Icc (0 : ℝ) 1 := ⟨by linarith, hhi⟩
  rw [contactThetaVert_intLineGraph_eq rate z]
  exact (orientedTheta_ge_of_le (p := ⟨_, hp⟩) hlo).trans
    (orientedTheta_le_contactThetaVert_intLineGraph (by linarith) (by norm_num) hp)

/-- Strict positivity $\theta_{G_{\mathbb{Z}}}^{\mathrm{cp}}(\lambda, z) > 0$ for
$\lambda \ge 45056$ on `SimpleGraph.intLineGraph`. -/
theorem contactThetaVert_intLineGraph_pos_of_le {rate : ℝ} (hrate : 45056 ≤ rate) (z : ℤ) :
    0 < contactThetaVert intLineGraph rate z :=
  lt_of_lt_of_le (by norm_num) (contactThetaVert_intLineGraph_ge_of_le hrate z)

/-- Hammersley lower bound $1 / 2 \le \lambda_c^{\mathrm{cp}}(G_{\mathbb{Z}}, z)$ on
`SimpleGraph.intLineGraph`. -/
theorem half_le_contactCritRate_intLineGraph (z : ℤ) :
    (1 / 2 : ℝ≥0∞) ≤ contactCritRate intLineGraph z := by
  have h := isRegularOfDegree_intLineGraph.le_contactCritRate (by omega) z
  have hval : ENNReal.ofReal (((2 : ℕ) : ℝ)⁻¹) = (1 / 2 : ℝ≥0∞) := by
    rw [Nat.cast_ofNat, ← one_div, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  rwa [hval] at h

/-- Upper critical bound $\lambda_c^{\mathrm{cp}}(G_{\mathbb{Z}}, z) \le 45056$ on $\mathbb{Z}$. -/
theorem contactCritRate_intLineGraph_le (z : ℤ) :
    contactCritRate intLineGraph z ≤ 45056 := by
  rw [contactCritRate_def]
  have hval : ENNReal.ofReal (45056 : ℝ) = (45056 : ℝ≥0∞) := by norm_num
  rw [← hval]
  exact sInf_le ⟨45056, ⟨by norm_num, contactThetaVert_intLineGraph_pos_of_le le_rfl z⟩, rfl⟩

/-- Finiteness $\lambda_c^{\mathrm{cp}}(G_{\mathbb{Z}}, z) < \infty$ on $\mathbb{Z}$. -/
theorem contactCritRate_intLineGraph_lt_top (z : ℤ) :
    contactCritRate intLineGraph z < ⊤ :=
  (contactCritRate_intLineGraph_le z).trans_lt ENNReal.coe_lt_top

/-- **Two-sided critical-rate bounds on $\mathbb{Z}$**: for every $z \in \mathbb{Z}$,
$1 / 2 \le \lambda_c^{\mathrm{cp}}(G_{\mathbb{Z}}, z) \le 45056 < \infty$. -/
theorem intLineGraph_contactCritRate_bounds (z : ℤ) :
    (1 / 2 : ℝ≥0∞) ≤ contactCritRate intLineGraph z ∧
      contactCritRate intLineGraph z ≤ 45056 ∧
      contactCritRate intLineGraph z < ⊤ :=
  ⟨half_le_contactCritRate_intLineGraph z, contactCritRate_intLineGraph_le z,
    contactCritRate_intLineGraph_lt_top z⟩

end IntLinePhaseTransition

/-! ### Harris's contact process phase transition on $\mathbb{Z}^d$ -/

section IntLatticePhaseTransition

/-- Zero-dimensional finite-seed boundary extinction: on $\mathbb{Z}^0$,
$\theta_{\mathbb{Z}^0}^{\mathrm{cp}}(\lambda, A) = 0$ for all $\lambda \in \mathbb{R}$ and
$A \subseteq \mathbb{Z}^0$. -/
@[simp]
theorem contactTheta_intLatticeGraph_zero (rate : ℝ) (A : Finset (Fin 0 → ℤ)) :
    contactTheta (intLatticeGraph 0) rate A = 0 :=
  contactTheta_eq_zero_of_finite (intLatticeGraph 0) rate A

/-- Zero-dimensional boundary extinction: on $\mathbb{Z}^0$,
$\theta_{\mathbb{Z}^0}^{\mathrm{cp}}(\lambda, x) = 0$ for all $\lambda \in \mathbb{R}$. -/
theorem contactThetaVert_intLatticeGraph_zero (rate : ℝ) (x : Fin 0 → ℤ) :
    contactThetaVert (intLatticeGraph 0) rate x = 0 :=
  contactTheta_intLatticeGraph_zero rate {x}

/-- Zero-dimensional boundary critical rate: on $\mathbb{Z}^0$,
$\lambda_c^{\mathrm{cp}}(\mathbb{Z}^0, x) = \infty$. -/
@[simp]
theorem contactCritRate_intLatticeGraph_zero (x : Fin 0 → ℤ) :
    contactCritRate (intLatticeGraph 0) x = ⊤ :=
  contactCritRate_eq_top_of_finite (intLatticeGraph 0) x

/-- Translation invariance of `contactThetaVert` on `SimpleGraph.intLatticeGraph d`. -/
theorem contactThetaVert_intLatticeGraph_eq {d : ℕ} (rate : ℝ) (x : Fin d → ℤ) :
    contactThetaVert (intLatticeGraph d) rate x =
      contactThetaVert (intLatticeGraph d) rate 0 := by
  symm
  simpa [contactThetaVert_apply] using (intLatticeTranslateIso x).contactTheta_eq rate {0}

/-- Translation invariance of `contactCritRate` on `SimpleGraph.intLatticeGraph d`. -/
theorem contactCritRate_intLatticeGraph_eq {d : ℕ} (x : Fin d → ℤ) :
    contactCritRate (intLatticeGraph d) x = contactCritRate (intLatticeGraph d) 0 := by
  symm
  simpa using (intLatticeTranslateIso x).contactCritRate_eq 0

/-- **Subcritical finite-seed extinction on $\mathbb{Z}^d$**: for $d \ge 1$,
$\lambda < 1 / (2 d)$, and any finite initial set $A \subseteq \mathbb{Z}^d$,
$\theta_{\mathbb{Z}^d}^{\mathrm{cp}}(\lambda, A) = 0$. -/
theorem contactTheta_intLatticeGraph_eq_zero_of_lt {d : ℕ} (hd : 1 ≤ d) {rate : ℝ}
    (hrate : rate < 1 / (2 * (d : ℝ))) (A : Finset (Fin d → ℤ)) :
    contactTheta (intLatticeGraph d) rate A = 0 := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hsub : max rate 0 * (2 * d : ℕ) < 1 := by
    by_cases h0 : rate ≤ 0
    · simp [max_eq_right h0]
    · rw [max_eq_left (not_le.mp h0).le, Nat.cast_mul, Nat.cast_ofNat]
      exact (lt_div_iff₀ hd_pos).mp hrate
  exact (isRegularOfDegree_intLatticeGraph d).contactTheta_eq_zero hsub A

/-- **Subcritical single-vertex extinction on $\mathbb{Z}^d$**: for $d \ge 1$,
$\lambda < 1 / (2 d)$, and $x \in \mathbb{Z}^d$,
$\theta_{\mathbb{Z}^d}^{\mathrm{cp}}(\lambda, x) = 0$. -/
theorem contactThetaVert_intLatticeGraph_eq_zero_of_lt {d : ℕ} (hd : 1 ≤ d) {rate : ℝ}
    (hrate : rate < 1 / (2 * (d : ℝ))) (x : Fin d → ℤ) :
    contactThetaVert (intLatticeGraph d) rate x = 0 :=
  contactTheta_intLatticeGraph_eq_zero_of_lt hd hrate {x}

/-- **Supercritical contact survival on $\mathbb{Z}^d$ for all $d \ge 1$**: for $\lambda \ge 45056$
and $x \in \mathbb{Z}^d$, $\theta_{\mathbb{Z}^d}^{\mathrm{cp}}(\lambda, x) \ge 895 / 1024$. -/
theorem contactThetaVert_intLatticeGraph_ge_of_le {d : ℕ} (hd : 1 ≤ d) {rate : ℝ}
    (hrate : 45056 ≤ rate) (x : Fin d → ℤ) :
    (895 : ℝ) / 1024 ≤ contactThetaVert (intLatticeGraph d) rate x := by
  rw [contactThetaVert_intLatticeGraph_eq rate x]
  have hhom := (intLineToLatticeHom hd).contactTheta_le_of_injective
    (injective_intLineToLatticeHom hd) rate {0}
  have hmap : ({0} : Finset ℤ).map ⟨intLineToLatticeHom hd, injective_intLineToLatticeHom hd⟩ =
      {(0 : Fin d → ℤ)} := by simp
  rw [hmap] at hhom
  exact (contactThetaVert_intLineGraph_ge_of_le hrate 0).trans hhom

/-- Strict positivity $\theta_{\mathbb{Z}^d}^{\mathrm{cp}}(\lambda, x) > 0$ for $d \ge 1$,
$\lambda \ge 45056$, and $x \in \mathbb{Z}^d$. -/
theorem contactThetaVert_intLatticeGraph_pos_of_le {d : ℕ} (hd : 1 ≤ d) {rate : ℝ}
    (hrate : 45056 ≤ rate) (x : Fin d → ℤ) :
    0 < contactThetaVert (intLatticeGraph d) rate x :=
  lt_of_lt_of_le (by norm_num) (contactThetaVert_intLatticeGraph_ge_of_le hd hrate x)

/-- Strict positivity $0 < \mathrm{ofReal}(1 / (2 d))$ in $\mathbb{R}_{\ge 0}^\infty$ for
$d \ge 1$. -/
theorem one_div_two_mul_pos_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    0 < ENNReal.ofReal (1 / (2 * (d : ℝ))) :=
  ENNReal.ofReal_pos.mpr (div_pos zero_lt_one (by positivity))

/-- **Hammersley lower critical bound on $\mathbb{Z}^d$**: for $d \ge 1$ and $x \in \mathbb{Z}^d$,
$\frac{1}{2 d} \le \lambda_c^{\mathrm{cp}}(\mathbb{Z}^d, x)$. -/
theorem one_div_two_mul_le_contactCritRate_intLatticeGraph {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ℤ) :
    ENNReal.ofReal (1 / (2 * (d : ℝ))) ≤ contactCritRate (intLatticeGraph d) x := by
  have h := (isRegularOfDegree_intLatticeGraph d).le_contactCritRate (by omega) x
  simpa [one_div, Nat.cast_mul] using h

/-- **Brickwork upper critical bound on $\mathbb{Z}^d$**: for $d \ge 1$ and $x \in \mathbb{Z}^d$,
$\lambda_c^{\mathrm{cp}}(\mathbb{Z}^d, x) \le 45056$. -/
theorem contactCritRate_intLatticeGraph_le {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    contactCritRate (intLatticeGraph d) x ≤ 45056 := by
  rw [contactCritRate_intLatticeGraph_eq x, ← intLineToLatticeHom_zero hd]
  exact ((intLineToLatticeHom hd).le_contactCritRate_of_injective
    (injective_intLineToLatticeHom hd) 0).trans (contactCritRate_intLineGraph_le 0)

/-- Finiteness $\lambda_c^{\mathrm{cp}}(\mathbb{Z}^d, x) < \infty$ for all $d \ge 1$ and
$x \in \mathbb{Z}^d$. -/
theorem contactCritRate_intLatticeGraph_lt_top {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    contactCritRate (intLatticeGraph d) x < ⊤ :=
  (contactCritRate_intLatticeGraph_le hd x).trans_lt ENNReal.coe_lt_top

/-- **Harris's critical-rate bounds on $\mathbb{Z}^d$**: for every dimension $d \ge 1$ and lattice
site $x \in \mathbb{Z}^d$,
$0 < \frac{1}{2 d} \le \lambda_c^{\mathrm{cp}}(\mathbb{Z}^d, x) \le 45056 < \infty$. -/
theorem intLatticeGraph_contactCritRate_bounds {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    0 < ENNReal.ofReal (1 / (2 * (d : ℝ))) ∧
      ENNReal.ofReal (1 / (2 * (d : ℝ))) ≤ contactCritRate (intLatticeGraph d) x ∧
      contactCritRate (intLatticeGraph d) x ≤ 45056 ∧
      contactCritRate (intLatticeGraph d) x < ⊤ :=
  ⟨one_div_two_mul_pos_of_one_le hd,
    one_div_two_mul_le_contactCritRate_intLatticeGraph hd x,
    contactCritRate_intLatticeGraph_le hd x,
    contactCritRate_intLatticeGraph_lt_top hd x⟩

/-- Non-vacuity and dimensional separation witness for Harris's contact process phase transition:
for every $d \ge 1$, $\mathbb{Z}^d$ contains distinct vertices and exhibits a finite positive
critical rate with subcritical extinction at $\lambda = 1 / (4 d) > 0$ and supercritical survival
$\ge 895 / 1024$ at $\lambda = 45056$, whereas the zero-dimensional lattice $\mathbb{Z}^0$ has
$\lambda_c^{\mathrm{cp}}(\mathbb{Z}^0, 0) = \infty$. -/
theorem exists_intLatticeGraph_contact_phase_transition_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ (u v : Fin d → ℤ) (r_sub r_sup : ℝ),
      u ≠ v ∧ 0 < r_sub ∧ r_sub < r_sup ∧
      contactThetaVert (intLatticeGraph d) r_sub u = 0 ∧
      (895 : ℝ) / 1024 ≤ contactThetaVert (intLatticeGraph d) r_sup u ∧
      0 < contactCritRate (intLatticeGraph d) u ∧
      contactCritRate (intLatticeGraph d) u < ⊤ ∧
      contactCritRate (intLatticeGraph 0) 0 = ⊤ := by
  refine ⟨0, intAxisPoint d ⟨0, hd⟩ 1, 1 / (4 * (d : ℝ)), 45056, ?_, by positivity, ?_, ?_,
    contactThetaVert_intLatticeGraph_ge_of_le hd le_rfl 0,
    (one_div_two_mul_pos_of_one_le hd).trans_le
      (one_div_two_mul_le_contactCritRate_intLatticeGraph hd 0),
    contactCritRate_intLatticeGraph_lt_top hd 0,
    contactCritRate_intLatticeGraph_zero 0⟩
  · intro heq
    have h0 := congr_fun heq ⟨0, hd⟩
    simp at h0
  · have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hsub_le : 1 / (4 * (d : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · refine contactThetaVert_intLatticeGraph_eq_zero_of_lt hd ?_ 0
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

end IntLatticePhaseTransition

end ProbabilityTheory

end
