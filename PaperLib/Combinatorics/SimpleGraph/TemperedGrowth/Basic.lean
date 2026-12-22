module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tempered Degree Growth of Locally Finite Simple Graphs

Core definitions and path-counting bounds for locally finite simple graphs of tempered degree
growth:

1. **Graph animals and degree averages**: finite connected induced vertex subsets
   (`SimpleGraph.IsAnimal`), degree-function averages (`SimpleGraph.animalAvg`), and
   ball-constrained animal families (`SimpleGraph.animalFamily`).
2. **Tempered degree growth**: tempered radius sequences (`SimpleGraph.IsTemperedSequence`) and
   global temperedness (`SimpleGraph.IsTempered`), with bound and test-function monotonicity.
3. **Ball-constrained simple paths and exponential counting bound**: simple paths from `x` inside
   `G.metricBall x r` of length `≥ r` (`SimpleGraph.ballSimplePaths`), fixed-cardinality slices
   (`SimpleGraph.ballSimplePathsCard`), finiteness under `[G.LocallyFinite]`, and the universal
   exponential counting estimate `SimpleGraph.ncard_ballSimplePathsCard_le` under standard Lean
   axioms.

## Main declarations

- `SimpleGraph.IsAnimal`, `SimpleGraph.isAnimal_def`, `SimpleGraph.isAnimal_iff`,
  `SimpleGraph.IsAnimal.finite`, `SimpleGraph.IsAnimal.connected`,
  `SimpleGraph.IsAnimal.nonempty`, `SimpleGraph.IsAnimal.pos_ncard`,
  `SimpleGraph.isAnimal_singleton`, `SimpleGraph.isAnimal_walk_support`.
- `SimpleGraph.animalAvg`, `SimpleGraph.animalAvg_def`, `SimpleGraph.animalAvg_empty`,
  `SimpleGraph.animalAvg_eq_zero_of_infinite`, `SimpleGraph.animalAvg_eq_div_sum`,
  `SimpleGraph.animalAvg_le_of_forall`, `SimpleGraph.animalAvg_le_animalAvg_of_forall`.
- `SimpleGraph.animalFamily`, `SimpleGraph.animalFamily_def`,
  `SimpleGraph.mem_animalFamily_iff`, `SimpleGraph.finite_animalFamily`.
- `SimpleGraph.IsTemperedSequence`, `SimpleGraph.isTemperedSequence_def`,
  `SimpleGraph.isTemperedSequence_iff`, `SimpleGraph.IsTempered`,
  `SimpleGraph.isTempered_def`, `SimpleGraph.isTempered_iff`,
  `SimpleGraph.IsTemperedSequence.mono_bound`, `SimpleGraph.IsTemperedSequence.mono_fun`,
  `SimpleGraph.IsTempered.mono_bound`, `SimpleGraph.IsTempered.mono_fun`,
  `SimpleGraph.isTempered_of_forall_degree_le`.
- `SimpleGraph.ballSimplePaths`, `SimpleGraph.ballSimplePaths_def`,
  `SimpleGraph.mem_ballSimplePaths_iff`, `SimpleGraph.ballSimplePathsCard`,
  `SimpleGraph.ballSimplePathsCard_def`, `SimpleGraph.mem_ballSimplePathsCard_iff`,
  `SimpleGraph.ballSimplePathsCard_eq_empty_of_le`,
  `SimpleGraph.ncard_support_of_isPath`,
  `SimpleGraph.support_mem_animalFamily_of_mem_ballSimplePaths`,
  `SimpleGraph.finite_ballSimplePaths`, `SimpleGraph.finite_ballSimplePathsCard`,
  `SimpleGraph.ncard_ballSimplePathsCard_le`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section Animals

variable {V : Type*}

/-- A **graph animal** in `G : SimpleGraph V` is a finite vertex subset `A ⊆ V` whose induced
subgraph `G.induce A` is connected (in particular `A` is nonempty). -/
def IsAnimal (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Finite ∧ (G.induce A).Connected

/-- Definitional expansion of `SimpleGraph.IsAnimal`. -/
lemma isAnimal_def (G : SimpleGraph V) (A : Set V) :
    G.IsAnimal A = (A.Finite ∧ (G.induce A).Connected) := rfl

/-- Characterization equivalence for `SimpleGraph.IsAnimal`. -/
@[simp, grind =]
lemma isAnimal_iff {G : SimpleGraph V} {A : Set V} :
    G.IsAnimal A ↔ A.Finite ∧ (G.induce A).Connected := Iff.rfl

/-- Every graph animal is finite. -/
lemma IsAnimal.finite {G : SimpleGraph V} {A : Set V} (h : G.IsAnimal A) : A.Finite :=
  h.1

/-- The induced subgraph on a graph animal is connected. -/
lemma IsAnimal.connected {G : SimpleGraph V} {A : Set V} (h : G.IsAnimal A) :
    (G.induce A).Connected :=
  h.2

/-- Every graph animal is nonempty. -/
lemma IsAnimal.nonempty {G : SimpleGraph V} {A : Set V} (h : G.IsAnimal A) : A.Nonempty := by
  obtain ⟨⟨x, hx⟩⟩ := h.2.nonempty
  exact ⟨x, hx⟩

/-- Every graph animal has strictly positive cardinality `0 < A.ncard`. -/
lemma IsAnimal.pos_ncard {G : SimpleGraph V} {A : Set V} (h : G.IsAnimal A) : 0 < A.ncard :=
  (Set.ncard_pos h.finite).mpr h.nonempty

/-- Every singleton `{x}` is a graph animal in `G`. -/
theorem isAnimal_singleton (G : SimpleGraph V) (x : V) : G.IsAnimal {x} := by
  refine ⟨Set.finite_singleton x, { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨x, rfl⟩⟩ }⟩
  have hu : u.val = x := Set.mem_singleton_iff.mp u.property
  have hv : v.val = x := Set.mem_singleton_iff.mp v.property
  have heq : u = v := Subtype.ext (hu.trans hv.symm)
  subst heq
  exact ⟨Walk.nil⟩

private lemma walk_reachable_induce_support {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    ∀ (z : V) (hz : z ∈ p.support),
      (G.induce {v | v ∈ p.support}).Reachable ⟨x, p.start_mem_support⟩ ⟨z, hz⟩ := by
  induction p with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact Reachable.refl _
  | @cons a b c hab q ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact Reachable.refl _
    · have hab_ind : (G.induce {v | v ∈ (Walk.cons hab q).support}).Adj
          ⟨a, (Walk.cons hab q).start_mem_support⟩
          ⟨b, by simp only [Walk.support_cons, List.mem_cons]; right; exact q.start_mem_support⟩ :=
        hab
      have hq_reach :
          (G.induce {v | v ∈ (Walk.cons hab q).support}).Reachable
            ⟨b, by simp only [Walk.support_cons, List.mem_cons]; right; exact q.start_mem_support⟩
            ⟨z, by simp only [Walk.support_cons, List.mem_cons]; right; exact hzq⟩ := by
        let emb : G.induce {v | v ∈ q.support} →g
            G.induce {v | v ∈ (Walk.cons hab q).support} :=
          { toFun := fun u ↦
              ⟨u.val, by simp only [Walk.support_cons, List.mem_cons]; right; exact u.property⟩
            map_rel' := fun h ↦ h }
        exact (ih z hzq).map emb
      exact hab_ind.reachable.trans hq_reach

/-- The support `{v | v ∈ p.support}` of any walk `p : G.Walk x y` is a graph animal. -/
theorem isAnimal_walk_support {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    G.IsAnimal {v | v ∈ p.support} := by
  refine ⟨p.support.finite_toSet,
    { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨x, p.start_mem_support⟩⟩ }⟩
  have hu := walk_reachable_induce_support p u.val u.property
  have hv := walk_reachable_induce_support p v.val v.property
  exact hu.symm.trans hv

/-- The average value `(∑ᶠ v ∈ A, g (G.degree v)) / (A.ncard : ℝ)` of a degree function
`g : ℕ → ℝ` over a vertex set `A`. Defaults to `0` when `A = ∅` or `A` is infinite. -/
noncomputable def animalAvg (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ) (A : Set V) : ℝ :=
  (∑ᶠ v ∈ A, g (G.degree v)) / (A.ncard : ℝ)

/-- Definitional expansion of `SimpleGraph.animalAvg`. -/
lemma animalAvg_def (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ) (A : Set V) :
    G.animalAvg g A = (∑ᶠ v ∈ A, g (G.degree v)) / (A.ncard : ℝ) := rfl

/-- The animal average over the empty set equals `0`. -/
@[simp]
lemma animalAvg_empty (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ) :
    G.animalAvg g ∅ = 0 := by
  simp [animalAvg]

/-- The animal average over an infinite set equals `0` (matching the guarded totalization). -/
lemma animalAvg_eq_zero_of_infinite (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ)
    {A : Set V} (hinf : A.Infinite) : G.animalAvg g A = 0 := by
  simp [animalAvg, hinf.ncard]

/-- For a finite set `A`, `G.animalAvg g A` equals the finset average over `hfin.toFinset`. -/
lemma animalAvg_eq_div_sum (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ) {A : Set V}
    (hfin : A.Finite) :
    G.animalAvg g A = (∑ v ∈ hfin.toFinset, g (G.degree v)) / (A.ncard : ℝ) := by
  rw [animalAvg, finsum_mem_eq_finite_toFinset_sum _ hfin]

/-- Upper bound on `G.animalAvg g A` from a pointwise upper bound on `A`, for finite nonempty
`A`. -/
lemma animalAvg_le_of_forall (G : SimpleGraph V) [G.LocallyFinite] {g : ℕ → ℝ} {A : Set V} {c : ℝ}
    (hfin : A.Finite) (hne : A.Nonempty) (hb : ∀ v ∈ A, g (G.degree v) ≤ c) :
    G.animalAvg g A ≤ c := by
  rw [animalAvg_eq_div_sum G g hfin]
  have hpos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr hne)
  rw [div_le_iff₀ hpos]
  calc ∑ v ∈ hfin.toFinset, g (G.degree v)
      ≤ ∑ _v ∈ hfin.toFinset, c := Finset.sum_le_sum fun v hv ↦ hb v (hfin.mem_toFinset.mp hv)
    _ = (hfin.toFinset.card : ℝ) * c := by simp
    _ = c * (A.ncard : ℝ) := by
      rw [mul_comm, ← Set.ncard_coe_finset, hfin.coe_toFinset]

/-- Pointwise monotonicity of `G.animalAvg` in the degree function `g` (unconditional). -/
lemma animalAvg_le_animalAvg_of_forall (G : SimpleGraph V) [G.LocallyFinite] {g₁ g₂ : ℕ → ℝ}
    {A : Set V} (h : ∀ v ∈ A, g₁ (G.degree v) ≤ g₂ (G.degree v)) :
    G.animalAvg g₁ A ≤ G.animalAvg g₂ A := by
  by_cases hfin : A.Finite
  · rw [animalAvg_eq_div_sum G g₁ hfin, animalAvg_eq_div_sum G g₂ hfin]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun v hv ↦ h v (hfin.mem_toFinset.mp hv)) (Nat.cast_nonneg _)
  · rw [animalAvg_eq_zero_of_infinite G g₁ hfin, animalAvg_eq_zero_of_infinite G g₂ hfin]

/-- The family $\mathcal{A}_r(x)$ of graph animals `A` containing `x`, contained in
`G.metricBall x r`, and of cardinality `≥ r + 1`. -/
def animalFamily (G : SimpleGraph V) (x : V) (r : ℕ) : Set (Set V) :=
  {A | A ⊆ G.metricBall x r ∧ x ∈ A ∧ r + 1 ≤ A.ncard ∧ G.IsAnimal A}

/-- Definitional expansion of `SimpleGraph.animalFamily`. -/
lemma animalFamily_def (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.animalFamily x r = {A | A ⊆ G.metricBall x r ∧ x ∈ A ∧ r + 1 ≤ A.ncard ∧ G.IsAnimal A} :=
  rfl

/-- Membership characterization of `SimpleGraph.animalFamily`. -/
@[simp, grind =]
lemma mem_animalFamily_iff {G : SimpleGraph V} {x : V} {r : ℕ} {A : Set V} :
    A ∈ G.animalFamily x r ↔ A ⊆ G.metricBall x r ∧ x ∈ A ∧ r + 1 ≤ A.ncard ∧ G.IsAnimal A :=
  Iff.rfl

/-- In a locally finite graph, the animal family `G.animalFamily x r` is finite for every
`x` and `r`. -/
theorem finite_animalFamily (G : SimpleGraph V) [G.LocallyFinite] (x : V) (r : ℕ) :
    (G.animalFamily x r).Finite :=
  (G.finite_metricBall x r).powerset.subset fun _ hA ↦ hA.1

end Animals

section TemperedGrowth

variable {V : Type*}

/-- A sequence `N : ℕ → ℕ` is **`(g, a)`-tempered at `x`** for `G` if it is strictly increasing,
strictly positive, and every animal `A ∈ G.animalFamily x (N k)` has `G.animalAvg g A ≤ a`. -/
def IsTemperedSequence (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ) (a : ℝ) (x : V)
    (N : ℕ → ℕ) : Prop :=
  StrictMono N ∧ (∀ k : ℕ, 0 < N k) ∧ ∀ k : ℕ, ∀ A ∈ G.animalFamily x (N k), G.animalAvg g A ≤ a

/-- Definitional expansion of `SimpleGraph.IsTemperedSequence`. -/
lemma isTemperedSequence_def (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ) (a : ℝ) (x : V)
    (N : ℕ → ℕ) :
    G.IsTemperedSequence g a x N =
      (StrictMono N ∧ (∀ k : ℕ, 0 < N k) ∧
        ∀ k : ℕ, ∀ A ∈ G.animalFamily x (N k), G.animalAvg g A ≤ a) := rfl

/-- Logical characterization of `SimpleGraph.IsTemperedSequence`. -/
@[simp, grind =]
lemma isTemperedSequence_iff {G : SimpleGraph V} [G.LocallyFinite] {g : ℕ → ℝ} {a : ℝ} {x : V}
    {N : ℕ → ℕ} :
    G.IsTemperedSequence g a x N ↔
      StrictMono N ∧ (∀ k : ℕ, 0 < N k) ∧
        ∀ k : ℕ, ∀ A ∈ G.animalFamily x (N k), G.animalAvg g A ≤ a := Iff.rfl

/-- A locally finite graph `G` is **`(g, a)`-tempered** (`IsTempered`) if every vertex `x` admits a
`(g, a)`-tempered sequence `N : ℕ → ℕ`. -/
def IsTempered (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ x : V, ∃ N : ℕ → ℕ, G.IsTemperedSequence g a x N

/-- Definitional expansion of `SimpleGraph.IsTempered`. -/
lemma isTempered_def (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ → ℝ) (a : ℝ) :
    G.IsTempered g a = (∀ x : V, ∃ N : ℕ → ℕ, G.IsTemperedSequence g a x N) := rfl

/-- Logical characterization of `SimpleGraph.IsTempered`. -/
@[simp, grind =]
lemma isTempered_iff {G : SimpleGraph V} [G.LocallyFinite] {g : ℕ → ℝ} {a : ℝ} :
    G.IsTempered g a ↔ ∀ x : V, ∃ N : ℕ → ℕ, G.IsTemperedSequence g a x N := Iff.rfl

/-- Monotonicity of `IsTemperedSequence` in the upper bound `a`. -/
lemma IsTemperedSequence.mono_bound {G : SimpleGraph V} [G.LocallyFinite] {g : ℕ → ℝ}
    {a₁ a₂ : ℝ} {x : V} {N : ℕ → ℕ} (hN : G.IsTemperedSequence g a₁ x N) (ha : a₁ ≤ a₂) :
    G.IsTemperedSequence g a₂ x N :=
  ⟨hN.1, hN.2.1, fun k A hA ↦ (hN.2.2 k A hA).trans ha⟩

/-- Monotonicity of `IsTemperedSequence` in the degree function `g`. -/
lemma IsTemperedSequence.mono_fun {G : SimpleGraph V} [G.LocallyFinite] {g₁ g₂ : ℕ → ℝ} {a : ℝ}
    {x : V} {N : ℕ → ℕ} (hN : G.IsTemperedSequence g₂ a x N) (hg : ∀ n : ℕ, g₁ n ≤ g₂ n) :
    G.IsTemperedSequence g₁ a x N :=
  ⟨hN.1, hN.2.1, fun k A hA ↦
    (G.animalAvg_le_animalAvg_of_forall fun v _ ↦ hg (G.degree v)).trans (hN.2.2 k A hA)⟩

/-- Monotonicity of `IsTempered` in the upper bound `a`. -/
theorem IsTempered.mono_bound {G : SimpleGraph V} [G.LocallyFinite] {g : ℕ → ℝ} {a₁ a₂ : ℝ}
    (hG : G.IsTempered g a₁) (ha : a₁ ≤ a₂) : G.IsTempered g a₂ := fun x ↦
  let ⟨N, hN⟩ := hG x
  ⟨N, hN.mono_bound ha⟩

/-- Monotonicity of `IsTempered` in the degree function `g`. -/
theorem IsTempered.mono_fun {G : SimpleGraph V} [G.LocallyFinite] {g₁ g₂ : ℕ → ℝ} {a : ℝ}
    (hG : G.IsTempered g₂ a) (hg : ∀ n : ℕ, g₁ n ≤ g₂ n) : G.IsTempered g₁ a := fun x ↦
  let ⟨N, hN⟩ := hG x
  ⟨N, hN.mono_fun hg⟩

/-- Any locally finite graph satisfying `g (G.degree v) ≤ a` for all vertices `v` is
`(g, a)`-tempered. -/
theorem isTempered_of_forall_degree_le (G : SimpleGraph V) [G.LocallyFinite] {g : ℕ → ℝ} {a : ℝ}
    (h : ∀ v : V, g (G.degree v) ≤ a) : G.IsTempered g a := fun _ ↦
  ⟨fun k ↦ k + 1, fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1, fun _ ↦ Nat.succ_pos _,
    fun _ _ hA ↦ G.animalAvg_le_of_forall hA.2.2.2.finite hA.2.2.2.nonempty fun v _ ↦ h v⟩

end TemperedGrowth

section SimplePathCounting

variable {V : Type*}

/-- The set $\varTheta_r(x)$ of simple paths (injective walks) originating at `x` of length
`≥ r` whose entire vertex support lies in `G.metricBall x r`. -/
def ballSimplePaths (G : SimpleGraph V) (x : V) (r : ℕ) : Set (Σ y : V, G.Walk x y) :=
  {ϑ | ϑ.2.IsPath ∧ r ≤ ϑ.2.length ∧ ∀ v ∈ ϑ.2.support, v ∈ G.metricBall x r}

/-- Definitional expansion of `SimpleGraph.ballSimplePaths`. -/
lemma ballSimplePaths_def (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.ballSimplePaths x r =
      {ϑ | ϑ.2.IsPath ∧ r ≤ ϑ.2.length ∧ ∀ v ∈ ϑ.2.support, v ∈ G.metricBall x r} := rfl

/-- Membership characterization of `SimpleGraph.ballSimplePaths`. -/
@[simp, grind =]
lemma mem_ballSimplePaths_iff {G : SimpleGraph V} {x : V} {r : ℕ} {ϑ : Σ y : V, G.Walk x y} :
    ϑ ∈ G.ballSimplePaths x r ↔
      ϑ.2.IsPath ∧ r ≤ ϑ.2.length ∧ ∀ v ∈ ϑ.2.support, v ∈ G.metricBall x r := Iff.rfl

/-- The slice $\varTheta_r^M(x)$ of simple paths in `G.ballSimplePaths x r` having `M`
vertices (equivalently length `M - 1`, i.e., `ϑ.2.length + 1 = M`). -/
def ballSimplePathsCard (G : SimpleGraph V) (x : V) (r M : ℕ) : Set (Σ y : V, G.Walk x y) :=
  {ϑ ∈ G.ballSimplePaths x r | ϑ.2.length + 1 = M}

/-- Definitional expansion of `SimpleGraph.ballSimplePathsCard`. -/
lemma ballSimplePathsCard_def (G : SimpleGraph V) (x : V) (r M : ℕ) :
    G.ballSimplePathsCard x r M = {ϑ ∈ G.ballSimplePaths x r | ϑ.2.length + 1 = M} := rfl

/-- Membership characterization of `SimpleGraph.ballSimplePathsCard`. -/
@[simp, grind =]
lemma mem_ballSimplePathsCard_iff {G : SimpleGraph V} {x : V} {r M : ℕ}
    {ϑ : Σ y : V, G.Walk x y} :
    ϑ ∈ G.ballSimplePathsCard x r M ↔ ϑ ∈ G.ballSimplePaths x r ∧ ϑ.2.length + 1 = M := Iff.rfl

/-- For `M ≤ r`, the slice `G.ballSimplePathsCard x r M` is empty. -/
lemma ballSimplePathsCard_eq_empty_of_le (G : SimpleGraph V) (x : V) {r M : ℕ} (h : M ≤ r) :
    G.ballSimplePathsCard x r M = ∅ := by
  ext ϑ
  simp only [mem_ballSimplePathsCard_iff, mem_ballSimplePaths_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hϑ hlen
  omega

/-- The vertex support of a simple path `p : G.Walk x y` has cardinality `p.length + 1`. -/
lemma ncard_support_of_isPath {G : SimpleGraph V} {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    ({v | v ∈ p.support} : Set V).ncard = p.length + 1 := by
  classical
  have hcoe : ({v | v ∈ p.support} : Set V) = (p.support.toFinset : Set V) := by
    ext v; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, p.length_support]

/-- The vertex support of any simple path in `G.ballSimplePaths x r` belongs to
`G.animalFamily x r`. -/
theorem support_mem_animalFamily_of_mem_ballSimplePaths {G : SimpleGraph V} {x : V} {r : ℕ}
    {ϑ : Σ y : V, G.Walk x y} (hϑ : ϑ ∈ G.ballSimplePaths x r) :
    {v | v ∈ ϑ.2.support} ∈ G.animalFamily x r := by
  refine ⟨fun v hv ↦ hϑ.2.2 v hv, ϑ.2.start_mem_support, ?_, isAnimal_walk_support ϑ.2⟩
  rw [ncard_support_of_isPath hϑ.1]
  exact Nat.add_le_add_right hϑ.2.1 1

private lemma sigma_cons_pair_inj {G : SimpleGraph V} [G.LocallyFinite] (u : V) :
    Function.Injective
      (fun wp : (Σ w : {w : V // w ∈ G.neighborFinset u}, Σ y : V, G.Walk w.val y) ↦
        (⟨wp.2.1, Walk.cons ((G.mem_neighborFinset u wp.1.val).mp wp.1.property) wp.2.2⟩ :
          Σ y : V, G.Walk u y)) := by
  rintro ⟨⟨w₁, hw₁⟩, ⟨y₁, q₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨y₂, q₂⟩⟩ heq
  dsimp only at heq
  have hget : (Walk.cons ((G.mem_neighborFinset u w₁).mp hw₁) q₁).getVert 1 =
      (Walk.cons ((G.mem_neighborFinset u w₂).mp hw₂) q₂).getVert 1 := by
    exact congrArg (fun p : Σ y : V, G.Walk u y ↦ p.2.getVert 1) heq
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hget
  subst hget
  have hy : y₁ = y₂ := congrArg Sigma.fst heq
  subst hy
  have hwalk := eq_of_heq (Sigma.ext_iff.mp heq).2
  obtain ⟨_, hq⟩ := Walk.cons.inj hwalk
  obtain rfl := eq_of_heq hq
  rfl

private noncomputable def walksOfLength (G : SimpleGraph V) [G.LocallyFinite] (u : V) :
    ℕ → Finset (Σ y : V, G.Walk u y)
  | 0 => {⟨u, Walk.nil⟩}
  | m + 1 =>
    ((G.neighborFinset u).attach.sigma fun w ↦ walksOfLength G w.val m).map
      ⟨fun wp ↦ ⟨wp.2.1, Walk.cons ((G.mem_neighborFinset u wp.1.val).mp wp.1.property) wp.2.2⟩,
        sigma_cons_pair_inj u⟩

private lemma mem_walksOfLength (G : SimpleGraph V) [G.LocallyFinite] :
    ∀ (m : ℕ) (u : V) (p : Σ y : V, G.Walk u y),
      p ∈ walksOfLength G u m ↔ p.2.length = m
  | 0, u, ⟨y, q⟩ => by
    cases q with
    | nil => simp [walksOfLength]
    | @cons _ w _ hadj q' =>
      simp only [walksOfLength, Finset.mem_singleton, Walk.length_cons, Nat.add_one_ne_zero,
        iff_false]
      intro heq
      have hlen := congrArg (fun p : Σ y : V, G.Walk u y ↦ p.2.length) heq
      simp at hlen
  | m + 1, u, ⟨y, q⟩ => by
    simp only [walksOfLength, Finset.mem_map, Finset.mem_sigma, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Sigma.exists, Subtype.exists]
    constructor
    · rintro ⟨w, hw, y', q', hmem, heq⟩
      have hlen := congrArg (fun p : Σ y : V, G.Walk u y ↦ p.2.length) heq
      dsimp only at hlen
      rw [← hlen, Walk.length_cons, (mem_walksOfLength G m w ⟨y', q'⟩).mp hmem]
    · intro hlen
      cases q with
      | nil => simp at hlen
      | @cons _ w _ hadj q' =>
        simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨w, (G.mem_neighborFinset u w).mpr hadj, y, q',
          (mem_walksOfLength G m w ⟨y, q'⟩).mpr hlen, rfl⟩

/-- In a locally finite graph, every fixed-cardinality path slice `G.ballSimplePathsCard x r M`
is finite. -/
theorem finite_ballSimplePathsCard (G : SimpleGraph V) [G.LocallyFinite] (x : V) (r M : ℕ) :
    (G.ballSimplePathsCard x r M).Finite := by
  cases M with
  | zero =>
    rw [G.ballSimplePathsCard_eq_empty_of_le x (Nat.zero_le r)]
    exact Set.finite_empty
  | succ m =>
    refine (walksOfLength G x m).finite_toSet.subset fun ϑ hϑ ↦ ?_
    rw [Finset.mem_coe, mem_walksOfLength]
    have hlen : ϑ.2.length + 1 = m + 1 := hϑ.2
    omega

/-- In a locally finite graph, the ball-constrained simple path set `G.ballSimplePaths x r` is
finite. -/
theorem finite_ballSimplePaths (G : SimpleGraph V) [G.LocallyFinite] (x : V) (r : ℕ) :
    (G.ballSimplePaths x r).Finite := by
  have hsub : G.ballSimplePaths x r ⊆
      ⋃ m ∈ Finset.range ((G.metricBall x r).ncard + 1), (walksOfLength G x m : Set _) := by
    intro ϑ hϑ
    have hcard : ({v | v ∈ ϑ.2.support} : Set V).ncard ≤ (G.metricBall x r).ncard :=
      Set.ncard_le_ncard (fun v hv ↦ hϑ.2.2 v hv) (G.finite_metricBall x r)
    rw [ncard_support_of_isPath hϑ.1] at hcard
    refine Set.mem_biUnion (Finset.mem_range.mpr (by omega :
      ϑ.2.length < (G.metricBall x r).ncard + 1)) ?_
    rw [Finset.mem_coe, mem_walksOfLength]
  exact ((Finset.range _).finite_toSet.biUnion fun m _ ↦ (walksOfLength G x m).finite_toSet).subset
    hsub

private lemma sum_walksOfLength_inv_degree_le_one (G : SimpleGraph V) [G.LocallyFinite] :
    ∀ (m : ℕ) (u : V),
      ∑ p ∈ walksOfLength G u m, ∏ i : Fin m, (G.degree (p.2.getVert i) : ℝ)⁻¹ ≤ 1
  | 0, u => by simp [walksOfLength]
  | m + 1, u => by
    simp only [walksOfLength]
    rw [Finset.sum_map, Finset.sum_sigma]
    have hinner : ∀ w ∈ (G.neighborFinset u).attach,
        ∑ q ∈ walksOfLength G w.val m,
          (∏ i : Fin (m + 1),
            (G.degree ((Walk.cons ((G.mem_neighborFinset u w.val).mp w.property) q.2).getVert i)
              : ℝ)⁻¹) ≤
          (G.degree u : ℝ)⁻¹ := by
      intro w _
      have hterm : ∀ q : Σ y : V, G.Walk w.val y,
          (∏ i : Fin (m + 1),
            (G.degree ((Walk.cons ((G.mem_neighborFinset u w.val).mp w.property) q.2).getVert i)
              : ℝ)⁻¹) =
            (G.degree u : ℝ)⁻¹ * ∏ j : Fin m, (G.degree (q.2.getVert j) : ℝ)⁻¹ := by
        intro q
        rw [Fin.prod_univ_succ]
        congr 1
      simp_rw [hterm, ← Finset.mul_sum]
      calc (G.degree u : ℝ)⁻¹ *
            ∑ q ∈ walksOfLength G w.val m, ∏ j : Fin m, (G.degree (q.2.getVert j) : ℝ)⁻¹
          ≤ (G.degree u : ℝ)⁻¹ * 1 := by
            gcongr
            exact sum_walksOfLength_inv_degree_le_one G m w.val
        _ = (G.degree u : ℝ)⁻¹ := mul_one _
    calc ∑ w ∈ (G.neighborFinset u).attach,
          ∑ q ∈ walksOfLength G w.val m,
            ∏ i : Fin (m + 1),
              (G.degree ((Walk.cons ((G.mem_neighborFinset u w.val).mp w.property) q.2).getVert i)
                : ℝ)⁻¹
        ≤ ∑ _w ∈ (G.neighborFinset u).attach, (G.degree u : ℝ)⁻¹ :=
          Finset.sum_le_sum hinner
      _ = ((G.neighborFinset u).card : ℝ) * (G.degree u : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = (G.degree u : ℝ) * (G.degree u : ℝ)⁻¹ := by
          rw [G.card_neighborFinset_eq_degree]
      _ ≤ 1 := by
          by_cases hd : G.degree u = 0
          · simp [hd]
          · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd)]

private lemma one_le_degree_of_mem_support {G : SimpleGraph V} [G.LocallyFinite]
    {u w : V} (p : G.Walk u w) (hp : 1 ≤ p.length) {v : V} (hv : v ∈ p.support) :
    1 ≤ G.degree v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi_lt : i < p.length + 1 := p.length_support ▸ hi
  have hi' : i ≤ p.length := Nat.lt_succ_iff.mp hi_lt
  rw [← p.getVert_eq_support_getElem hi', ← G.card_neighborFinset_eq_degree]
  rcases eq_or_ne i 0 with rfl | hne
  · exact Finset.card_pos.mpr
      ⟨p.getVert 1, (G.mem_neighborFinset _ _).mpr (p.adj_getVert_succ hp)⟩
  · exact Finset.card_pos.mpr
      ⟨p.getVert (i - 1), (G.mem_neighborFinset _ _).mpr
        (p.adj_getVert_succ (i := i - 1) (by omega) |>.symm |> fun h ↦ by
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at h)⟩

private lemma sum_getVert_eq_sum_toFinset {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (f : V → ℝ) :
    ∑ i : Fin (p.length + 1), f (p.getVert i) =
      ∑ v ∈ (isAnimal_walk_support p).finite.toFinset, f v := by
  refine Finset.sum_bij (fun (i : Fin (p.length + 1)) _ ↦ p.getVert i) ?_ ?_ ?_ ?_
  · intro i _
    exact (isAnimal_walk_support p).finite.mem_toFinset.mpr (p.getVert_mem_support i)
  · intro i _ j _ hij
    have hi : i.val < p.support.length := by rw [p.length_support]; exact i.isLt
    have hj : j.val < p.support.length := by rw [p.length_support]; exact j.isLt
    rw [p.getVert_eq_support_getElem (Nat.lt_succ_iff.mp i.isLt),
      p.getVert_eq_support_getElem (Nat.lt_succ_iff.mp j.isLt)] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hij)
  · intro v hv
    have hmem : v ∈ p.support := (isAnimal_walk_support p).finite.mem_toFinset.mp hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hi' : i < p.length + 1 := by rwa [← p.length_support]
    refine ⟨⟨i, hi'⟩, Finset.mem_univ _, ?_⟩
    exact p.getVert_eq_support_getElem (Nat.lt_succ_iff.mp hi')
  · intro _ _
    rfl

/-- **Exponential counting bound for simple paths in balls**: for any real bound `a : ℝ` (not
necessarily non-negative), if `Real.log n ≤ g n` for all `n ≥ 1` and `N_seq` is `(g, a)`-tempered
at `x`, then `((G.ballSimplePathsCard x (N_seq k) M).ncard : ℝ) ≤ Real.exp (a * M)` for all
`k, M`. -/
theorem ncard_ballSimplePathsCard_le (G : SimpleGraph V) [G.LocallyFinite] {g : ℕ → ℝ} {a : ℝ}
    {x : V} {N_seq : ℕ → ℕ} (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (hN : G.IsTemperedSequence g a x N_seq) (k M : ℕ) :
    ((G.ballSimplePathsCard x (N_seq k) M).ncard : ℝ) ≤ Real.exp (a * M) := by
  by_cases hM : M ≤ N_seq k
  · rw [G.ballSimplePathsCard_eq_empty_of_le x hM]
    simp only [Set.ncard_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hMk : N_seq k < M := lt_of_not_ge hM
    have hk_pos : 0 < N_seq k := hN.2.1 k
    cases M with
    | zero => omega
    | succ m =>
      have hm_pos : 1 ≤ m := by omega
      have hfin := G.finite_ballSimplePathsCard x (N_seq k) (m + 1)
      have hsub : hfin.toFinset ⊆ walksOfLength G x m := fun ϑ hϑ ↦ by
        rw [mem_walksOfLength]
        have hlen : ϑ.2.length + 1 = m + 1 := (hfin.mem_toFinset.mp hϑ).2
        omega
      have hpath_bd : ∀ ϑ ∈ hfin.toFinset,
          Real.exp (-(a * ((m + 1 : ℕ) : ℝ))) ≤
            ∏ i : Fin m, (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ := by
        intro ϑ hϑ
        have hmem := hfin.mem_toFinset.mp hϑ
        have hlen' : ϑ.2.length + 1 = m + 1 := hmem.2
        have hlen : ϑ.2.length = m := by omega
        have hfam : {v | v ∈ ϑ.2.support} ∈ G.animalFamily x (N_seq k) :=
          G.support_mem_animalFamily_of_mem_ballSimplePaths hmem.1
        have havg : G.animalAvg g {v | v ∈ ϑ.2.support} ≤ a := hN.2.2 k _ hfam
        have hdeg : ∀ i : Fin (m + 1), 1 ≤ G.degree (ϑ.2.getVert i) := fun i ↦
          one_le_degree_of_mem_support ϑ.2 (hlen ▸ hm_pos) (ϑ.2.getVert_mem_support i)
        have hsum_log : ∑ i : Fin (m + 1), Real.log (G.degree (ϑ.2.getVert i) : ℝ) ≤
            a * ((m + 1 : ℕ) : ℝ) := by
          calc ∑ i : Fin (m + 1), Real.log (G.degree (ϑ.2.getVert i) : ℝ)
              ≤ ∑ i : Fin (m + 1), g (G.degree (ϑ.2.getVert i)) :=
                Finset.sum_le_sum fun i _ ↦ hg _ (hdeg i)
            _ = ∑ i : Fin (ϑ.2.length + 1),
                  g (G.degree (ϑ.2.getVert (i : Fin (ϑ.2.length + 1)))) := by
                refine Finset.sum_bij (fun (i : Fin (m + 1)) _ ↦ ⟨i.val, by omega⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun a₁ _ a₂ _ hab ↦ by simpa [Fin.ext_iff] using hab)
                  (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ ↦ rfl)
            _ = ∑ v ∈ (isAnimal_walk_support ϑ.2).finite.toFinset, g (G.degree v) :=
                sum_getVert_eq_sum_toFinset hmem.1.1 (fun v ↦ g (G.degree v))
            _ = ({v | v ∈ ϑ.2.support} : Set V).ncard *
                  G.animalAvg g {v | v ∈ ϑ.2.support} := by
                rw [animalAvg_eq_div_sum G g (isAnimal_walk_support ϑ.2).finite,
                  mul_div_cancel₀ _
                    (Nat.cast_ne_zero.mpr (isAnimal_walk_support ϑ.2).pos_ncard.ne')]
            _ = ((m + 1 : ℕ) : ℝ) * G.animalAvg g {v | v ∈ ϑ.2.support} := by
                rw [ncard_support_of_isPath hmem.1.1, hlen]
            _ ≤ ((m + 1 : ℕ) : ℝ) * a := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)
            _ = a * ((m + 1 : ℕ) : ℝ) := mul_comm _ _
        have hprod_pos : 0 < ∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ) :=
          Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hdeg i)
        have hprod_le : ∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ) ≤
            Real.exp (a * ((m + 1 : ℕ) : ℝ)) := by
          calc ∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ)
              = ∏ i : Fin (m + 1), Real.exp (Real.log (G.degree (ϑ.2.getVert i) : ℝ)) := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                exact (Real.exp_log (Nat.cast_pos.mpr (hdeg i))).symm
            _ = Real.exp (∑ i : Fin (m + 1), Real.log (G.degree (ϑ.2.getVert i) : ℝ)) :=
                (Real.exp_sum _ _).symm
            _ ≤ Real.exp (a * ((m + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hsum_log
        have hinv_le : Real.exp (-(a * ((m + 1 : ℕ) : ℝ))) ≤
            ∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ := by
          rw [Real.exp_neg]
          simpa only [Finset.prod_inv_distrib] using inv_anti₀ hprod_pos hprod_le
        have hsplit : (∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ)⁻¹) ≤
            ∏ i : Fin m, (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ := by
          rw [Fin.prod_univ_castSucc]
          have hnonneg : 0 ≤ ∏ i : Fin m, (G.degree (ϑ.2.getVert (i : Fin m)) : ℝ)⁻¹ :=
            Finset.prod_nonneg fun _ _ ↦ by positivity
          have hlast_le : (G.degree (ϑ.2.getVert (Fin.last m)) : ℝ)⁻¹ ≤ 1 := by
            exact inv_le_one_of_one_le₀ (by exact_mod_cast hdeg (Fin.last m))
          calc (∏ i : Fin m, (G.degree (ϑ.2.getVert (i.castSucc : Fin (m + 1))) : ℝ)⁻¹) *
                (G.degree (ϑ.2.getVert (Fin.last m)) : ℝ)⁻¹
              ≤ (∏ i : Fin m, (G.degree (ϑ.2.getVert (i : Fin m)) : ℝ)⁻¹) * 1 := by
                exact mul_le_mul_of_nonneg_left hlast_le hnonneg
            _ = ∏ i : Fin m, (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ := mul_one _
        exact hinv_le.trans hsplit
      have hsum_le :
          ((G.ballSimplePathsCard x (N_seq k) (m + 1)).ncard : ℝ) *
            Real.exp (-(a * ((m + 1 : ℕ) : ℝ))) ≤ 1 := by
        have hcard_eq : (G.ballSimplePathsCard x (N_seq k) (m + 1)).ncard = hfin.toFinset.card := by
          rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
        rw [hcard_eq]
        calc (hfin.toFinset.card : ℝ) * Real.exp (-(a * ((m + 1 : ℕ) : ℝ)))
            = ∑ _ϑ ∈ hfin.toFinset, Real.exp (-(a * ((m + 1 : ℕ) : ℝ))) := by simp
          _ ≤ ∑ ϑ ∈ hfin.toFinset, ∏ i : Fin m, (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ :=
              Finset.sum_le_sum hpath_bd
          _ ≤ ∑ p ∈ walksOfLength G x m, ∏ i : Fin m, (G.degree (p.2.getVert i) : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                Finset.prod_nonneg fun _ _ ↦ by positivity
          _ ≤ 1 := sum_walksOfLength_inv_degree_le_one G m x
      have hexp_pos : 0 < Real.exp (a * ((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
      calc ((G.ballSimplePathsCard x (N_seq k) (m + 1)).ncard : ℝ)
          = (((G.ballSimplePathsCard x (N_seq k) (m + 1)).ncard : ℝ) *
              Real.exp (-(a * ((m + 1 : ℕ) : ℝ)))) * Real.exp (a * ((m + 1 : ℕ) : ℝ)) := by
            rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne', mul_one]
        _ ≤ 1 * Real.exp (a * ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_le hexp_pos.le
        _ = Real.exp (a * ((m + 1 : ℕ) : ℝ)) := one_mul _

end SimplePathCounting

end SimpleGraph
