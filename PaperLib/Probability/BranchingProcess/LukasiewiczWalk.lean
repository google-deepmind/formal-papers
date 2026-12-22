module

public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import TauCeti.Probability.GeneratingFunction

/-!
# Ulam–Harris Generations, König's Infinity Lemma, and Łukasiewicz Coding

This module develops finite generation sets, geodesic balls, König's Infinity Lemma, and
Łukasiewicz–Lamperti random-walk coding on Ulam–Harris genealogical trees (`List ℕ → ℕ`),
building on `PaperLib.Probability.BranchingProcess.UlamHarrisTree`:

1. **Generations, geodesic balls, measurability, and König's Infinity Lemma**:
   computable finite generation sets `ProbabilityTheory.ulamHarrisGenFinset`, generation sizes
   `ProbabilityTheory.ulamHarrisGenSize`, closed geodesic balls
   `ProbabilityTheory.ulamHarrisBallFinset` and `ProbabilityTheory.ulamHarrisBallSize`, bottom-up
   and top-down branching recursions, product measurability on `(List ℕ → ℕ)`, and König's
   three-way equivalence (`List.TFAE`) for `ProbabilityTheory.HasInfiniteUlamHarrisRay`.
2. **Łukasiewicz–Lamperti random-walk coding and bounded-depth ordered trees**:
   the Łukasiewicz parent walk `ProbabilityTheory.parentWalk`, discrete Lamperti clock
   `ProbabilityTheory.lampertiClock`, discrete Lamperti population process
   `ProbabilityTheory.lampertiProcess`, finite rooted ordered trees
   `ProbabilityTheory.IsRootedOrderedTree` with child counts `ProbabilityTheory.treeOffspringCount`,
   depth `ProbabilityTheory.treeDepth`, root-branching `ProbabilityTheory.treeBranch`, bounded-depth
   tree families `ProbabilityTheory.boundedOrderedTrees`, Galton–Watson tree weights
   `ProbabilityTheory.gwTreeWeight`, and the bounded-offspring generating-function iterate identity
   $\sum_{T \in \mathcal{T}_{d, n}} W_\mu(T) = G_\mu^{\circ (n + 1)}(0)$.

## Main declarations

- `ProbabilityTheory.ulamHarrisGenFinset`, `ProbabilityTheory.ulamHarrisGenSize`,
  `ProbabilityTheory.ulamHarrisBallFinset`, `ProbabilityTheory.ulamHarrisBallSize`,
  `ProbabilityTheory.HasInfiniteUlamHarrisRay`,
  `ProbabilityTheory.tfae_hasInfiniteUlamHarrisRay`: finite generations, geodesic balls, and
  König's Infinity Lemma.
- `ProbabilityTheory.parentWalk`, `ProbabilityTheory.lampertiClock`,
  `ProbabilityTheory.lampertiProcess`: Łukasiewicz–Lamperti random-walk coding.
- `ProbabilityTheory.IsRootedOrderedTree`, `ProbabilityTheory.treeOffspringCount`,
  `ProbabilityTheory.treeDepth`, `ProbabilityTheory.treeBranch`,
  `ProbabilityTheory.boundedOrderedTrees`, `ProbabilityTheory.gwTreeWeight`,
  `ProbabilityTheory.sum_gwTreeWeight_boundedOrderedTrees_eq_iterate_pgf`: finite rooted ordered
  trees and the bounded-depth Galton–Watson extinction sum.
-/

@[expose] public section

namespace ProbabilityTheory

open Finset MeasureTheory

/-! ### 3. Generations, geodesic balls, and König's Infinity Lemma -/

section GenerationsBallsAndKonig

/-- The finite set $L_n(\omega)$ of alive Ulam–Harris words in generation $n$:
$L_0(\omega) = \{[]\}$ and $L_{n+1}(\omega) = \bigsqcup_{u \in L_n(\omega)} \{u \mathbin{++} [i] :
0 \le i < \omega(u)\}$. -/
def ulamHarrisGenFinset (ω : List ℕ → ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (ulamHarrisGenFinset ω n).biUnion fun u ↦
      (range (ω u)).image (fun i ↦ u ++ [i])

/-- At generation $n = 0$, the alive finite set $L_0(\omega)$ is the root singleton $\{[]\}$. -/
@[simp, grind =]
theorem ulamHarrisGenFinset_zero (ω : List ℕ → ℕ) :
    ulamHarrisGenFinset ω 0 = {[]} := rfl

/-- Recursive step for `ProbabilityTheory.ulamHarrisGenFinset`: $L_{n+1}(\omega)$ consists of all
children $u \mathbin{++} [i]$ ($i < \omega(u)$) of words $u \in L_n(\omega)$. -/
@[simp, grind =]
theorem ulamHarrisGenFinset_succ (ω : List ℕ → ℕ) (n : ℕ) :
    ulamHarrisGenFinset ω (n + 1) = (ulamHarrisGenFinset ω n).biUnion fun u ↦
      (range (ω u)).image (fun i ↦ u ++ [i]) := rfl

/-- Exact characterization $L_n(\omega) = \{u \in \mathcal{T}(\omega) : |u| = n\}$. -/
@[simp, grind =]
theorem mem_ulamHarrisGenFinset {ω : List ℕ → ℕ} {n : ℕ} {u : List ℕ} :
    u ∈ ulamHarrisGenFinset ω n ↔ u.length = n ∧ ulamHarrisAlive ω u = true := by
  induction n generalizing u with
  | zero =>
    simp only [ulamHarrisGenFinset_zero, mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ ulamHarrisAlive_nil ω⟩, fun h ↦ h.1⟩
  | succ n ih =>
    simp only [ulamHarrisGenFinset_succ, mem_biUnion, mem_image, mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, i, hi, rfl⟩
      rcases ih.mp hw with ⟨hgen, halive⟩
      refine ⟨by simp [hgen], ?_⟩
      rwa [ulamHarrisAlive_snoc, halive, Bool.true_and, decide_eq_true_eq]
    · rintro ⟨hgen, halive⟩
      have hne : u ≠ [] := mt List.length_eq_zero_iff.mpr (by omega)
      have hi_eq : u = u.dropLast ++ [u.getLast hne] := (List.dropLast_append_getLast hne).symm
      refine ⟨u.dropLast, ih.mpr ⟨?_, ?_⟩, u.getLast hne, ?_, hi_eq.symm⟩
      · rw [hi_eq, List.length_append, List.length_singleton] at hgen; omega
      · rw [hi_eq, ulamHarrisAlive_snoc, Bool.and_eq_true] at halive; exact halive.1
      · rw [hi_eq, ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at halive
        exact halive.2

/-- Strict-prefix locality of `ProbabilityTheory.ulamHarrisGenFinset`. -/
theorem ulamHarrisGenFinset_congr_of_length_lt {ω₁ ω₂ : List ℕ → ℕ} {n : ℕ}
    (h : ∀ v : List ℕ, v.length < n → ω₁ v = ω₂ v) :
    ulamHarrisGenFinset ω₁ n = ulamHarrisGenFinset ω₂ n := by
  ext u
  simp only [mem_ulamHarrisGenFinset]
  refine and_congr_right fun hu ↦ ?_
  rw [ulamHarrisAlive_congr_of_length_lt (hu ▸ h)]

/-- The generation-$n$ alive population size $Z_n(\omega) = |L_n(\omega)|$. -/
def ulamHarrisGenSize (ω : List ℕ → ℕ) (n : ℕ) : ℕ :=
  (ulamHarrisGenFinset ω n).card

/-- Pointwise evaluation of `ProbabilityTheory.ulamHarrisGenSize`. -/
@[grind =]
theorem ulamHarrisGenSize_apply (ω : List ℕ → ℕ) (n : ℕ) :
    ulamHarrisGenSize ω n = (ulamHarrisGenFinset ω n).card := rfl

/-- At generation $n = 0$, the alive population size $Z_0(\omega)$ is $1$. -/
@[simp, grind =]
theorem ulamHarrisGenSize_zero (ω : List ℕ → ℕ) :
    ulamHarrisGenSize ω 0 = 1 := rfl

/-- Set-cardinality representation of `ProbabilityTheory.ulamHarrisGenSize`. -/
theorem ulamHarrisGenSize_eq_ncard (ω : List ℕ → ℕ) (n : ℕ) :
    {u : List ℕ | u.length = n ∧ ulamHarrisAlive ω u = true}.ncard = ulamHarrisGenSize ω n := by
  have hset : {u : List ℕ | u.length = n ∧ ulamHarrisAlive ω u = true} =
      (ulamHarrisGenFinset ω n : Set (List ℕ)) := by
    ext u; simp
  rw [hset, Set.ncard_coe_finset, ulamHarrisGenSize_apply]

/-- Bottom-up generation recursion $Z_{n+1}(\omega) = \sum_{u \in L_n(\omega)} \omega(u)$. -/
theorem ulamHarrisGenSize_succ_eq_sum (ω : List ℕ → ℕ) (n : ℕ) :
    ulamHarrisGenSize ω (n + 1) = ∑ u ∈ ulamHarrisGenFinset ω n, ω u := by
  rw [ulamHarrisGenSize_apply, ulamHarrisGenFinset_succ, card_biUnion]
  · refine sum_congr rfl fun u _ ↦ ?_
    rw [card_image_of_injective _ fun _ _ h ↦ List.singleton_inj.mp (List.append_cancel_left h),
      card_range]
  · intro u _ v _ huv
    refine disjoint_left.mpr fun w hwu hwv ↦ huv ?_
    simp only [mem_image, mem_range] at hwu hwv
    rcases hwu with ⟨i, _, rfl⟩
    rcases hwv with ⟨j, _, heq⟩
    have hpar := congrArg List.dropLast heq
    simpa using hpar.symm

/-- Top-down decomposition of $L_{n+1}(\omega)$ across the children $[i]$ ($0 \le i < \omega([])$)
of the root. -/
theorem ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift (ω : List ℕ → ℕ) (n : ℕ) :
    ulamHarrisGenFinset ω (n + 1) =
      (range (ω [])).biUnion fun i ↦
        (ulamHarrisGenFinset (ulamHarrisShift [i] ω) n).map
          ⟨fun u ↦ i :: u, List.cons_injective⟩ := by
  ext w
  simp only [mem_ulamHarrisGenFinset, mem_biUnion, mem_range, mem_map, Function.Embedding.coeFn_mk]
  cases w with
  | nil => simp
  | cons i u =>
    simp only [List.length_cons, Nat.add_right_cancel_iff, ulamHarrisAlive_cons, Bool.and_eq_true,
      decide_eq_true_eq, List.cons.injEq]
    refine ⟨fun ⟨hgen, hi, halive⟩ ↦ ⟨i, hi, u, ⟨hgen, halive⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨j, hj, v, ⟨hgen, halive⟩, rfl, rfl⟩
    exact ⟨hgen, hj, halive⟩

/-- Top-down recursion $Z_{n+1}(\omega) = \sum_{i=0}^{\omega([]) - 1} Z_n(\theta_{[i]} \omega)$. -/
theorem ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift (ω : List ℕ → ℕ) (n : ℕ) :
    ulamHarrisGenSize ω (n + 1) =
      ∑ i ∈ range (ω []), ulamHarrisGenSize (ulamHarrisShift [i] ω) n := by
  rw [ulamHarrisGenSize_apply, ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift, card_biUnion]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [card_map, ulamHarrisGenSize_apply]
  · intro i _ j _ hij
    refine disjoint_left.mpr fun w hwi hwj ↦ hij ?_
    simp only [mem_map, Function.Embedding.coeFn_mk] at hwi hwj
    rcases hwi with ⟨u, _, rfl⟩
    rcases hwj with ⟨v, _, heq⟩
    exact (List.cons.inj heq).1.symm

/-- At generation $n = 1$, the alive population size $Z_1(\omega)$ equals the root offspring count
$\omega([])$. -/
@[simp, grind =]
theorem ulamHarrisGenSize_one (ω : List ℕ → ℕ) :
    ulamHarrisGenSize ω 1 = ω [] := by
  rw [ulamHarrisGenSize_succ_eq_sum]; simp

/-- Monotonicity of $Z_n(\omega)$ under coordinatewise domination $\omega_1 \le \omega_2$. -/
theorem ulamHarrisGenSize_mono {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂) (n : ℕ) :
    ulamHarrisGenSize ω₁ n ≤ ulamHarrisGenSize ω₂ n := by
  refine card_le_card fun u hu ↦ ?_
  rw [mem_ulamHarrisGenFinset] at hu ⊢
  exact ⟨hu.1, ulamHarrisAlive_mono hle hu.2⟩

/-- Product measurability of `ProbabilityTheory.ulamHarrisGenSize` $(\cdot)\;n$ on
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
@[fun_prop]
theorem measurable_ulamHarrisGenSize (n : ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisGenSize ω n) := by
  induction n with
  | zero =>
    simp only [ulamHarrisGenSize_zero]; exact measurable_const
  | succ n ih =>
    rw [funext fun ω ↦ ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift ω n]
    exact (measurable_from_prod_countable_left (f := fun p : (List ℕ → ℕ) × ℕ ↦
      ∑ i ∈ range p.2, ulamHarrisGenSize (ulamHarrisShift [i] p.1) n) fun k ↦
        Finset.measurable_sum (range k) fun i _ ↦
          ih.comp (measurable_ulamHarrisShift [i])).comp
      (measurable_id.prodMk (measurable_pi_apply []))

/-- The closed geodesic ball $B_R(\omega) = \bigsqcup_{n=0}^R L_n(\omega)$ of radius $R$ around
the root. -/
def ulamHarrisBallFinset (ω : List ℕ → ℕ) (R : ℕ) : Finset (List ℕ) :=
  (range (R + 1)).biUnion (ulamHarrisGenFinset ω)

/-- Pointwise evaluation of `ProbabilityTheory.ulamHarrisBallFinset`. -/
@[grind =]
theorem ulamHarrisBallFinset_apply (ω : List ℕ → ℕ) (R : ℕ) :
    ulamHarrisBallFinset ω R = (range (R + 1)).biUnion (ulamHarrisGenFinset ω) := rfl

/-- Exact characterization $B_R(\omega) = \{u \in \mathcal{T}(\omega) : |u| \le R\}$. -/
@[simp, grind =]
theorem mem_ulamHarrisBallFinset {ω : List ℕ → ℕ} {R : ℕ} {u : List ℕ} :
    u ∈ ulamHarrisBallFinset ω R ↔ u.length ≤ R ∧ ulamHarrisAlive ω u = true := by
  simp only [ulamHarrisBallFinset_apply, mem_biUnion, mem_range, mem_ulamHarrisGenFinset]
  exact ⟨fun ⟨_, hj, hgen, halive⟩ ↦ ⟨by omega, halive⟩,
    fun ⟨hle, halive⟩ ↦ ⟨u.length, by omega, rfl, halive⟩⟩

/-- The cardinality $|B_R(\omega)|$ of the closed geodesic ball of radius $R$. -/
def ulamHarrisBallSize (ω : List ℕ → ℕ) (R : ℕ) : ℕ :=
  (ulamHarrisBallFinset ω R).card

/-- Pointwise evaluation of `ProbabilityTheory.ulamHarrisBallSize`. -/
@[grind =]
theorem ulamHarrisBallSize_apply (ω : List ℕ → ℕ) (R : ℕ) :
    ulamHarrisBallSize ω R = (ulamHarrisBallFinset ω R).card := rfl

/-- Cumulative generation-sum formula $|B_R(\omega)| = \sum_{n=0}^R Z_n(\omega)$. -/
theorem ulamHarrisBallSize_eq_sum (ω : List ℕ → ℕ) (R : ℕ) :
    ulamHarrisBallSize ω R = ∑ n ∈ range (R + 1), ulamHarrisGenSize ω n := by
  rw [ulamHarrisBallSize_apply, ulamHarrisBallFinset_apply, card_biUnion]
  · rfl
  · intro i _ j _ hij
    refine disjoint_left.mpr fun u hui huj ↦ hij ?_
    rw [mem_ulamHarrisGenFinset] at hui huj
    exact hui.1.symm.trans huj.1

/-- Geodesic-ball cardinality formula for `ProbabilityTheory.ulamHarrisBallSize` in $T(\omega)$. -/
theorem ulamHarrisBallSize_eq_ncard_dist_le (ω : List ℕ → ℕ) (R : ℕ) :
    {u : ulamHarrisAliveSet ω | (aliveTreeGraph ω).dist (aliveRoot ω) u ≤ R}.ncard =
      ulamHarrisBallSize ω R := by
  let f : ulamHarrisAliveSet ω → List ℕ := Subtype.val
  have hinj : Function.Injective f := Subtype.val_injective
  have himg : f '' {u : ulamHarrisAliveSet ω | (aliveTreeGraph ω).dist (aliveRoot ω) u ≤ R} =
      (ulamHarrisBallFinset ω R : Set (List ℕ)) := by
    ext w
    simp only [f, Set.mem_image, Set.mem_ofPred, dist_aliveRoot, mem_coe, mem_ulamHarrisBallFinset]
    exact ⟨fun ⟨⟨u, hu⟩, hle, heq⟩ ↦ heq ▸ ⟨hle, hu⟩, fun ⟨hle, hw⟩ ↦ ⟨⟨w, hw⟩, hle, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ hinj, himg, Set.ncard_coe_finset, ulamHarrisBallSize_apply]

/-- Monotonicity of $|B_R(\omega)|$ under coordinatewise domination $\omega_1 \le \omega_2$. -/
theorem ulamHarrisBallSize_mono {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂) (R : ℕ) :
    ulamHarrisBallSize ω₁ R ≤ ulamHarrisBallSize ω₂ R := by
  rw [ulamHarrisBallSize_eq_sum, ulamHarrisBallSize_eq_sum]
  exact sum_le_sum fun j _ ↦ ulamHarrisGenSize_mono hle j

/-- Product measurability of `ProbabilityTheory.ulamHarrisBallSize` $(\cdot)\;R$ on
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
@[fun_prop]
theorem measurable_ulamHarrisBallSize (R : ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisBallSize ω R) := by
  rw [funext fun ω ↦ ulamHarrisBallSize_eq_sum ω R]
  exact Finset.measurable_sum (range (R + 1)) fun j _ ↦ measurable_ulamHarrisGenSize j

/-- A configuration $\omega : \mathrm{List}\;\mathbb{N} \to \mathbb{N}$ admits an infinite alive
ray if there exists $s : \mathbb{N} \to \mathbb{N}$ whose length-$n$ prefix
$[s(0), \dots, s(n - 1)]$ (`List.ofFn (fun i : Fin n ↦ s i)`) lies in $\mathcal{T}(\omega)$ for
all $n \in \mathbb{N}$. -/
def HasInfiniteUlamHarrisRay (ω : List ℕ → ℕ) : Prop :=
  ∃ s : ℕ → ℕ, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ s i) ∈ ulamHarrisAliveSet ω

/-- Characterization of `ProbabilityTheory.HasInfiniteUlamHarrisRay`. -/
@[simp, grind =]
theorem hasInfiniteUlamHarrisRay_iff (ω : List ℕ → ℕ) :
    HasInfiniteUlamHarrisRay ω ↔
      ∃ s : ℕ → ℕ, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ s i) ∈ ulamHarrisAliveSet ω := Iff.rfl

private lemma ulamHarrisGenSize_eq_zero_of_le {ω : List ℕ → ℕ} {m n : ℕ}
    (hm : ulamHarrisGenSize ω m = 0) (hmn : m ≤ n) : ulamHarrisGenSize ω n = 0 := by
  induction hmn with
  | refl => exact hm
  | @step k _ ih =>
    rw [ulamHarrisGenSize_apply, card_eq_zero] at ih ⊢
    rw [ulamHarrisGenFinset_succ, ih, biUnion_empty]

private lemma exists_lt_root_forall_ulamHarrisGenSize_pos {ω : List ℕ → ℕ}
    (hsurv : ∀ n : ℕ, 0 < ulamHarrisGenSize ω n) :
    ∃ i < ω [], ∀ n : ℕ, 0 < ulamHarrisGenSize (ulamHarrisShift [i] ω) n := by
  by_contra! h_ext
  have hex : ∀ i : ℕ, ∃ m : ℕ, i < ω [] → ulamHarrisGenSize (ulamHarrisShift [i] ω) m = 0 := by
    intro i
    by_cases hi : i < ω []
    · obtain ⟨m, hm⟩ := h_ext i hi
      exact ⟨m, fun _ ↦ Nat.eq_zero_of_le_zero hm⟩
    · exact ⟨0, fun hcontr ↦ (hi hcontr).elim⟩
  choose f hf using hex
  let M : ℕ := (range (ω [])).sup f
  have hzero : ulamHarrisGenSize ω (M + 1) = 0 := by
    rw [ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift]
    exact sum_eq_zero fun i hi ↦
      ulamHarrisGenSize_eq_zero_of_le (hf i (mem_range.mp hi)) (le_sup hi)
  exact (hsurv (M + 1)).ne' hzero

/-- **König's Infinity Lemma (ray vs. generation sizes)**: $\omega$ admits an infinite alive ray if
and only if $Z_n(\omega) > 0$ for every $n \in \mathbb{N}$. -/
theorem hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos (ω : List ℕ → ℕ) :
    HasInfiniteUlamHarrisRay ω ↔ ∀ n : ℕ, 0 < ulamHarrisGenSize ω n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩ n
    rw [ulamHarrisGenSize_apply, card_pos]
    exact ⟨List.ofFn (fun i : Fin n ↦ s i),
      mem_ulamHarrisGenFinset.mpr ⟨List.length_ofFn, hs n⟩⟩
  · intro hsurv
    let Surv := {K : List ℕ → ℕ // ∀ n : ℕ, 0 < ulamHarrisGenSize K n}
    let step : Surv → ℕ × Surv := fun x ↦
      let h := exists_lt_root_forall_ulamHarrisGenSize_pos x.property
      (Classical.choose h,
        ⟨ulamHarrisShift [Classical.choose h] x.val, (Classical.choose_spec h).2⟩)
    let state : ℕ → Surv := fun k ↦ (Prod.snd ∘ step)^[k] ⟨ω, hsurv⟩
    let s : ℕ → ℕ := fun k ↦ (step (state k)).1
    have hstep_lt : ∀ x : Surv, (step x).1 < x.val [] :=
      fun x ↦ (Classical.choose_spec (exists_lt_root_forall_ulamHarrisGenSize_pos x.property)).1
    have hstep_snd : ∀ x : Surv, (step x).2.val = ulamHarrisShift [(step x).1] x.val :=
      fun _ ↦ rfl
    have halive_state : ∀ (n : ℕ) (x : Surv),
        List.ofFn (fun i : Fin n ↦ (step ((Prod.snd ∘ step)^[i] x)).1) ∈
          ulamHarrisAliveSet x.val := by
      intro n
      induction n with
      | zero => exact fun _ ↦ nil_mem_ulamHarrisAliveSet _
      | succ n ih =>
        intro x
        rw [List.ofFn_succ, mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true,
          decide_eq_true_eq]
        simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ]
        refine ⟨hstep_lt x, ?_⟩
        rw [← hstep_snd x]
        have hshift : (fun i : Fin n ↦ (step ((Prod.snd ∘ step)^[(i : ℕ) + 1] x)).1) =
            fun i : Fin n ↦ (step ((Prod.snd ∘ step)^[(i : ℕ)] (step x).2)).1 := by
          ext i; rw [Function.iterate_succ_apply]
        rw [hshift]; exact ih (step x).2
    exact ⟨s, fun n ↦ halive_state n ⟨ω, hsurv⟩⟩

/-- **König's Infinity Lemma (infinite tree vs. generation sizes)**: $\mathcal{T}(\omega)$ is
infinite if and only if $Z_n(\omega) > 0$ for every $n \in \mathbb{N}$. -/
theorem infinite_ulamHarrisAliveSet_iff_forall_ulamHarrisGenSize_pos (ω : List ℕ → ℕ) :
    (ulamHarrisAliveSet ω).Infinite ↔ ∀ n : ℕ, 0 < ulamHarrisGenSize ω n := by
  refine ⟨fun hinf ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra! h
    rcases h with ⟨m, hm⟩
    have hsub : ulamHarrisAliveSet ω ⊆ (ulamHarrisBallFinset ω m : Set (List ℕ)) := by
      intro u hu
      rw [mem_coe, mem_ulamHarrisBallFinset]
      refine ⟨?_, hu⟩
      by_contra! hgt
      have hz := ulamHarrisGenSize_eq_zero_of_le (Nat.eq_zero_of_le_zero hm) hgt.le
      have hmem : u ∈ ulamHarrisGenFinset ω u.length :=
        mem_ulamHarrisGenFinset.mpr ⟨rfl, hu⟩
      exact (card_pos.mpr ⟨u, hmem⟩).ne' hz
    exact hinf ((ulamHarrisBallFinset ω m).finite_toSet.subset hsub)
  · obtain ⟨s, hs⟩ := (hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos ω).mpr hpos
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ List.ofFn (fun i : Fin n ↦ s i)) (fun m n h ↦ ?_) hs
    simpa only [List.length_ofFn] using congrArg List.length h

/-- **König's Infinity Lemma (ray vs. infinite tree)**: $\omega$ admits an infinite alive ray if
and only if $\mathcal{T}(\omega)$ is infinite. -/
theorem hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet (ω : List ℕ → ℕ) :
    HasInfiniteUlamHarrisRay ω ↔ (ulamHarrisAliveSet ω).Infinite :=
  (hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos ω).trans
    (infinite_ulamHarrisAliveSet_iff_forall_ulamHarrisGenSize_pos ω).symm

/-- **König's Infinity Lemma (`List.TFAE`)**: existence of an infinite alive ray, positivity of
every generation size $Z_n(\omega) > 0$, and infinitude of $\mathcal{T}(\omega)$ are equivalent. -/
theorem tfae_hasInfiniteUlamHarrisRay (ω : List ℕ → ℕ) :
    List.TFAE [HasInfiniteUlamHarrisRay ω, ∀ n : ℕ, 0 < ulamHarrisGenSize ω n,
      (ulamHarrisAliveSet ω).Infinite] := by
  tfae_have 1 ↔ 2 := hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos ω
  tfae_have 3 ↔ 2 := infinite_ulamHarrisAliveSet_iff_forall_ulamHarrisGenSize_pos ω
  tfae_finish

/-- Measurability of the survival event $\{\omega \mid \mathrm{HasInfiniteUlamHarrisRay}\;\omega\}$
in the product $\sigma$-algebra on $\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
theorem measurableSet_hasInfiniteUlamHarrisRay :
    MeasurableSet {ω : List ℕ → ℕ | HasInfiniteUlamHarrisRay ω} := by
  simp_rw [hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n ↦ (measurable_ulamHarrisGenSize n) measurableSet_Ioi

/-- Monotonicity of `ProbabilityTheory.HasInfiniteUlamHarrisRay` under coordinatewise domination. -/
theorem HasInfiniteUlamHarrisRay.mono {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂)
    (h : HasInfiniteUlamHarrisRay ω₁) : HasInfiniteUlamHarrisRay ω₂ :=
  let ⟨s, hs⟩ := h; ⟨s, fun n ↦ ulamHarrisAlive_mono hle (hs n)⟩

/-- Survival event $\{\omega \mid \mathrm{HasInfiniteUlamHarrisRay}\;\omega\}$ is an upper set. -/
theorem isUpperSet_hasInfiniteUlamHarrisRay :
    IsUpperSet {ω : List ℕ → ℕ | HasInfiniteUlamHarrisRay ω} :=
  fun _ _ hle h ↦ h.mono hle

private lemma hasInfiniteUlamHarrisRay_const_succ (d : ℕ) :
    HasInfiniteUlamHarrisRay (fun _ : List ℕ ↦ d + 1) := by
  refine ⟨fun _ ↦ 0, fun n ↦ ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨Nat.succ_pos d, ih⟩

private lemma not_hasInfiniteUlamHarrisRay_zero :
    ¬ HasInfiniteUlamHarrisRay (fun _ : List ℕ ↦ 0) := by
  rw [hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos]
  intro h; have h1 := h 1; rw [ulamHarrisGenSize_one] at h1; exact Nat.lt_irrefl 0 h1

/-- Non-vacuity witness for `ProbabilityTheory.HasInfiniteUlamHarrisRay`. -/
theorem exists_hasInfiniteUlamHarrisRay :
    ∃ ω : List ℕ → ℕ, HasInfiniteUlamHarrisRay ω :=
  ⟨fun _ ↦ 1, hasInfiniteUlamHarrisRay_const_succ 0⟩

/-- Non-tautology witness for `ProbabilityTheory.HasInfiniteUlamHarrisRay`. -/
theorem exists_not_hasInfiniteUlamHarrisRay :
    ∃ ω : List ℕ → ℕ, ¬ HasInfiniteUlamHarrisRay ω :=
  ⟨fun _ ↦ 0, not_hasInfiniteUlamHarrisRay_zero⟩

end GenerationsBallsAndKonig

/-! ### 4. Łukasiewicz–Lamperti random-walk coding and bounded-depth ordered trees -/

section LukasiewiczWalkAndOrderedTrees

/-- The Łukasiewicz parent walk $\bar X_m(\xi) = \sum_{r=0}^{m-1} (\xi_r - 1) \in \mathbb{Z}$
associated with an offspring sequence $\xi : \mathbb{N} \to \mathbb{N}$. -/
def parentWalk (ξ : ℕ → ℕ) (m : ℕ) : ℤ :=
  ∑ r ∈ range m, ((ξ r : ℤ) - 1)

/-- Pointwise evaluation of `ProbabilityTheory.parentWalk`. -/
@[simp, grind =]
theorem parentWalk_apply (ξ : ℕ → ℕ) (m : ℕ) :
    parentWalk ξ m = ∑ r ∈ range m, ((ξ r : ℤ) - 1) := rfl

/-- At step $m = 0$, the Łukasiewicz parent walk $\bar X_0(\xi)$ equals $0$. -/
@[grind =]
theorem parentWalk_zero (ξ : ℕ → ℕ) : parentWalk ξ 0 = 0 := rfl

/-- The discrete Lamperti clock $\Theta_n(\xi, x)$, defined recursively by $\Theta_0(\xi, x) = 0$
and $\Theta_{n+1}(\xi, x) = \Theta_n(\xi, x) + \max(x + \bar X_{\Theta_n(\xi, x)}(\xi), 0)$. -/
def lampertiClock (ξ : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => lampertiClock ξ x n + ((x : ℤ) + parentWalk ξ (lampertiClock ξ x n)).toNat

/-- At generation $n = 0$, the discrete Lamperti clock $\Theta_0(\xi, x)$ equals $0$. -/
@[simp, grind =]
theorem lampertiClock_zero (ξ : ℕ → ℕ) (x : ℕ) : lampertiClock ξ x 0 = 0 := rfl

/-- Recursive step for `ProbabilityTheory.lampertiClock`:
$\Theta_{n+1}(\xi, x) = \Theta_n(\xi, x) + \max(x + \bar X_{\Theta_n(\xi, x)}(\xi), 0)$. -/
@[simp, grind =]
theorem lampertiClock_succ (ξ : ℕ → ℕ) (x n : ℕ) :
    lampertiClock ξ x (n + 1) =
      lampertiClock ξ x n + ((x : ℤ) + parentWalk ξ (lampertiClock ξ x n)).toNat := rfl

/-- The discrete Lamperti population process
$X_n(\xi, x) = \max(x + \bar X_{\Theta_n(\xi, x)}(\xi), 0) \in \mathbb{N}$. -/
def lampertiProcess (ξ : ℕ → ℕ) (x n : ℕ) : ℕ :=
  ((x : ℤ) + parentWalk ξ (lampertiClock ξ x n)).toNat

/-- Pointwise evaluation of `ProbabilityTheory.lampertiProcess`. -/
@[simp, grind =]
theorem lampertiProcess_apply (ξ : ℕ → ℕ) (x n : ℕ) :
    lampertiProcess ξ x n = ((x : ℤ) + parentWalk ξ (lampertiClock ξ x n)).toNat := rfl

/-- Initial value $X_0(\xi, x) = x$ of the discrete Lamperti population process. -/
@[grind =]
theorem lampertiProcess_zero (ξ : ℕ → ℕ) (x : ℕ) :
    lampertiProcess ξ x 0 = x := by simp

private lemma parentWalk_lampertiClock_succ_sub (ξ : ℕ → ℕ) (x n : ℕ) :
    ((x : ℤ) + parentWalk ξ (lampertiClock ξ x (n + 1))) -
      ((x : ℤ) + parentWalk ξ (lampertiClock ξ x n)) =
      ∑ r ∈ range (lampertiProcess ξ x n), ((ξ (lampertiClock ξ x n + r) : ℤ) - 1) := by
  simp only [lampertiClock_succ, lampertiProcess_apply, parentWalk_apply]
  rw [sum_range_add]
  ring

private lemma parentWalk_lampertiClock_succ_eq_sum (ξ : ℕ → ℕ) (x n : ℕ)
    (h_toNat : (lampertiProcess ξ x n : ℤ) = (x : ℤ) + parentWalk ξ (lampertiClock ξ x n)) :
    (x : ℤ) + parentWalk ξ (lampertiClock ξ x (n + 1)) =
      ∑ r ∈ range (lampertiProcess ξ x n), (ξ (lampertiClock ξ x n + r) : ℤ) := by
  have h_diff := parentWalk_lampertiClock_succ_sub ξ x n
  have h_sum_sub : (∑ r ∈ range (lampertiProcess ξ x n),
      ((ξ (lampertiClock ξ x n + r) : ℤ) - 1)) =
      (∑ r ∈ range (lampertiProcess ξ x n), (ξ (lampertiClock ξ x n + r) : ℤ)) -
        (lampertiProcess ξ x n : ℤ) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  linarith

/-- Pathwise nonnegativity $x + \bar X_{\Theta_n(\xi, x)}(\xi) \ge 0$ of the stopped Łukasiewicz
walk along the Lamperti clock. -/
theorem lampertiWalk_nonneg (ξ : ℕ → ℕ) (x n : ℕ) :
    0 ≤ (x : ℤ) + parentWalk ξ (lampertiClock ξ x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h_toNat : (lampertiProcess ξ x n : ℤ) = (x : ℤ) + parentWalk ξ (lampertiClock ξ x n) :=
      Int.toNat_of_nonneg ih
    rw [parentWalk_lampertiClock_succ_eq_sum ξ x n h_toNat]
    exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Integer cast of the discrete Lamperti population process $X_n(\xi, x)$. -/
@[grind =]
theorem coe_lampertiProcess (ξ : ℕ → ℕ) (x n : ℕ) :
    (lampertiProcess ξ x n : ℤ) = (x : ℤ) + parentWalk ξ (lampertiClock ξ x n) :=
  Int.toNat_of_nonneg (lampertiWalk_nonneg ξ x n)

/-- Pathwise offspring-sum recursion for the discrete Lamperti population process:
$X_{n+1}(\xi, x) = \sum_{r=0}^{X_n(\xi, x) - 1} \xi_{\Theta_n(\xi, x) + r}$. -/
theorem lampertiProcess_succ (ξ : ℕ → ℕ) (x n : ℕ) :
    lampertiProcess ξ x (n + 1) =
      ∑ r ∈ range (lampertiProcess ξ x n), ξ (lampertiClock ξ x n + r) := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_lampertiProcess,
    parentWalk_lampertiClock_succ_eq_sum ξ x n (coe_lampertiProcess ξ x n), Nat.cast_sum]

/-- The discrete Lamperti clock $n \mapsto \Theta_n(\xi, x)$ is monotone. -/
theorem lampertiClock_mono (ξ : ℕ → ℕ) (x : ℕ) : Monotone (lampertiClock ξ x) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- A finite set $V \subseteq \mathrm{List}\;\mathbb{N}$ of Ulam–Harris words is a rooted ordered
tree if $[] \in V$, $V$ is prefix-closed, and $u \mathbin{++} [j] \in V$ with $i < j$ implies
$u \mathbin{++} [i] \in V$. -/
def IsRootedOrderedTree (V : Finset (List ℕ)) : Prop :=
  [] ∈ V ∧ (∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ V → u ∈ V) ∧
    (∀ ⦃u : List ℕ⦄ ⦃i j : ℕ⦄, u ++ [j] ∈ V → i < j → u ++ [i] ∈ V)

/-- Characterization of `ProbabilityTheory.IsRootedOrderedTree`. -/
@[simp, grind =]
theorem isRootedOrderedTree_iff (V : Finset (List ℕ)) :
    IsRootedOrderedTree V ↔
      [] ∈ V ∧ (∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ V → u ∈ V) ∧
        (∀ ⦃u : List ℕ⦄ ⦃i j : ℕ⦄, u ++ [j] ∈ V → i < j → u ++ [i] ∈ V) := Iff.rfl

private lemma isRootedOrderedTree_singleton_nil : IsRootedOrderedTree {[]} := by
  refine ⟨mem_singleton_self _, fun u v huv hv ↦ ?_, fun u i j hj _ ↦ ?_⟩
  · rw [mem_singleton] at hv ⊢; subst hv; simpa using huv
  · rw [mem_singleton] at hj; simp at hj

/-- Non-tautology witness for `ProbabilityTheory.IsRootedOrderedTree`. -/
theorem exists_not_isRootedOrderedTree : ∃ V : Finset (List ℕ), ¬ IsRootedOrderedTree V :=
  ⟨∅, fun h ↦ notMem_empty _ ((isRootedOrderedTree_iff ∅).mp h).1⟩

/-- The finite set of child indices $\{j \in \mathbb{N} : u \mathbin{++} [j] \in V\}$ of a vertex
$u$ in a finite word set $V$. -/
def treeChildIndices (V : Finset (List ℕ)) (u : List ℕ) : Finset ℕ :=
  (V.image (fun v ↦ v.getLastD 0)).filter (fun j ↦ u ++ [j] ∈ V)

/-- Membership characterization for `ProbabilityTheory.treeChildIndices`: $j$ lies in the child
index finset of $u$ in $V$ iff $u \mathbin{++} [j] \in V$. -/
@[simp, grind =]
theorem mem_treeChildIndices_iff {V : Finset (List ℕ)} {u : List ℕ} {j : ℕ} :
    j ∈ treeChildIndices V u ↔ u ++ [j] ∈ V := by
  simp only [treeChildIndices, mem_filter, mem_image, and_iff_right_iff_imp]
  exact fun hj ↦ ⟨u ++ [j], hj, by simp⟩

/-- The child count $k_u(V) = |\{j \in \mathbb{N} : u \mathbin{++} [j] \in V\}|$ of a vertex $u$
in $V$. -/
def treeOffspringCount (V : Finset (List ℕ)) (u : List ℕ) : ℕ :=
  (treeChildIndices V u).card

/-- Pointwise evaluation of `ProbabilityTheory.treeOffspringCount`. -/
@[simp, grind =]
theorem treeOffspringCount_apply (V : Finset (List ℕ)) (u : List ℕ) :
    treeOffspringCount V u = (treeChildIndices V u).card := rfl

/-- In a rooted ordered tree $V$, a child $u \mathbin{++} [j]$ belongs to $V$ if and only if
$j < k_u(V)$. -/
theorem IsRootedOrderedTree.snoc_mem_iff_lt_treeOffspringCount {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) {u : List ℕ} {j : ℕ} :
    u ++ [j] ∈ V ↔ j < treeOffspringCount V u := by
  have heq : treeChildIndices V u = range (treeOffspringCount V u) := by
    refine eq_of_subset_of_card_le (fun m hm ↦ ?_) (by simp)
    rw [mem_range, treeOffspringCount_apply]
    have hsub : range m ⊆ (treeChildIndices V u).erase m := fun i hi ↦
      mem_erase.mpr ⟨ne_of_lt (mem_range.mp hi), mem_treeChildIndices_iff.mpr
        (hV.2.2 (mem_treeChildIndices_iff.mp hm) (mem_range.mp hi))⟩
    have hcard := card_le_card hsub
    rw [card_range, card_erase_of_mem hm] at hcard
    exact Nat.lt_of_le_pred (card_pos.mpr ⟨m, hm⟩) hcard
  rw [← mem_treeChildIndices_iff, heq, mem_range]

/-- The depth $D(V) = \max_{w \in V} |w|$ of a finite word set $V$ ($D(\emptyset) = 0$). -/
def treeDepth (V : Finset (List ℕ)) : ℕ :=
  V.sup List.length

/-- Pointwise evaluation of `ProbabilityTheory.treeDepth`. -/
@[simp, grind =]
theorem treeDepth_apply (V : Finset (List ℕ)) :
    treeDepth V = V.sup List.length := rfl

private lemma length_le_treeDepth {V : Finset (List ℕ)} {u : List ℕ} (hu : u ∈ V) :
    u.length ≤ treeDepth V :=
  le_sup (f := List.length) hu

/-- The depth of the empty word set is $0$. -/
@[grind =]
theorem treeDepth_empty : treeDepth ∅ = 0 := rfl

/-- The depth of the root-only tree $\{[]\}$ is $0$. -/
@[grind =]
theorem treeDepth_singleton_nil : treeDepth {[]} = 0 := by simp

/-- The descendant subtree $V_v = \{w : v \mathbin{++} w \in V\} \cup \{[]\}$ rooted at $v$. -/
def treeSubtree (V : Finset (List ℕ)) (v : List ℕ) : Finset (List ℕ) :=
  insert [] ((V.filter (fun u ↦ v <+: u)).image (fun u ↦ u.drop v.length))

/-- Membership characterization for `ProbabilityTheory.treeSubtree`: whenever $v \in V$, a word
$w$ belongs to $V_v$ iff $v \mathbin{++} w \in V$. -/
theorem mem_treeSubtree_iff {V : Finset (List ℕ)} {v : List ℕ} (hv : v ∈ V) (w : List ℕ) :
    w ∈ treeSubtree V v ↔ v ++ w ∈ V := by
  simp only [treeSubtree, mem_insert, mem_image, mem_filter]
  refine ⟨?_, fun hvw ↦ Or.inr ⟨v ++ w, ⟨hvw, ⟨w, rfl⟩⟩, by simp⟩⟩
  rintro (rfl | ⟨u, ⟨hu, ⟨w', rfl⟩⟩, rfl⟩)
  · simpa using hv
  · simpa using hu

/-- Any descendant subtree $V_v$ ($v \in V$) of a rooted ordered tree is a rooted ordered tree. -/
theorem IsRootedOrderedTree.treeSubtree {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V)
    {v : List ℕ} (hv : v ∈ V) :
    IsRootedOrderedTree (ProbabilityTheory.treeSubtree V v) := by
  refine ⟨mem_insert_self _ _, fun u w huw hw ↦ ?_, fun u i j hj hij ↦ ?_⟩
  · rw [mem_treeSubtree_iff hv] at hw ⊢; rcases huw with ⟨z, rfl⟩
    exact hV.2.1 ⟨z, by rw [List.append_assoc]⟩ hw
  · rw [mem_treeSubtree_iff hv] at hj ⊢
    simp only [← List.append_assoc] at hj ⊢; exact hV.2.2 hj hij

/-- The root-joined ordered tree $\{[]\} \cup \bigcup_{i=0}^{k-1} \{i :: w : w \in F_i\}$ formed by
attaching $k$ subtrees $F_0, \dots, F_{k-1}$ under the root $[]$. -/
def treeBranch (k : ℕ) (F : Fin k → Finset (List ℕ)) : Finset (List ℕ) :=
  insert [] ((univ : Finset (Fin k)).biUnion fun i ↦ (F i).image (fun w ↦ (i : ℕ) :: w))

/-- Definitional unfolding of `ProbabilityTheory.treeBranch`. -/
theorem treeBranch_def (k : ℕ) (F : Fin k → Finset (List ℕ)) :
    treeBranch k F =
      insert [] ((univ : Finset (Fin k)).biUnion fun i ↦ (F i).image (fun w ↦ (i : ℕ) :: w)) := rfl

/-- Membership characterization for nonempty words in `ProbabilityTheory.treeBranch`: $j :: w$ lies
in `treeBranch k F` iff $j < k$ and $w \in F(\langle j, hj \rangle)$. -/
@[simp, grind =]
theorem cons_mem_treeBranch_iff {k : ℕ} {F : Fin k → Finset (List ℕ)} {j : ℕ} {w : List ℕ} :
    j :: w ∈ treeBranch k F ↔ ∃ hj : j < k, w ∈ F ⟨j, hj⟩ := by
  simp only [treeBranch, mem_insert, reduceCtorEq, mem_biUnion, mem_univ, true_and, mem_image,
    List.cons.injEq, false_or]
  constructor
  · rintro ⟨i, a, ha, ⟨rfl, rfl⟩⟩; exact ⟨i.isLt, ha⟩
  · rintro ⟨hj, hw⟩; exact ⟨⟨j, hj⟩, w, hw, rfl, rfl⟩

/-- Attaching $k$ rooted ordered trees via `ProbabilityTheory.treeBranch` yields a rooted ordered
tree. -/
theorem IsRootedOrderedTree.treeBranch {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) :
    IsRootedOrderedTree (ProbabilityTheory.treeBranch k F) := by
  refine ⟨mem_insert_self _ _, fun u v huv hv ↦ ?_, fun u i j hj hij ↦ ?_⟩
  · cases u with
    | nil => exact mem_insert_self _ _
    | cons j u' =>
      rcases huv with ⟨z, rfl⟩; rw [List.cons_append, cons_mem_treeBranch_iff] at hv
      rcases hv with ⟨hj, hv'⟩
      exact cons_mem_treeBranch_iff.mpr ⟨hj, (hF ⟨j, hj⟩).2.1 ⟨z, rfl⟩ hv'⟩
  · cases u with
    | nil =>
      simp only [List.nil_append, cons_mem_treeBranch_iff] at hj ⊢
      rcases hj with ⟨hj, _⟩; exact ⟨Nat.lt_trans hij hj, (hF ⟨i, Nat.lt_trans hij hj⟩).1⟩
    | cons m u' =>
      simp only [List.cons_append, cons_mem_treeBranch_iff] at hj ⊢
      rcases hj with ⟨hm, hj'⟩; exact ⟨hm, (hF ⟨m, hm⟩).2.2 hj' hij⟩

private lemma treeOffspringCount_treeBranch_nil {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) :
    treeOffspringCount (treeBranch k F) [] = k := by
  have h : treeChildIndices (treeBranch k F) [] = range k := by
    ext j
    rw [mem_treeChildIndices_iff, List.nil_append, cons_mem_treeBranch_iff, mem_range]
    exact ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ⟨hj, (hF ⟨j, hj⟩).1⟩⟩
  rw [treeOffspringCount_apply, h, card_range]

private lemma treeSubtree_singleton_treeBranch {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) (i : Fin k) :
    treeSubtree (treeBranch k F) [(i : ℕ)] = F i := by
  have hmem : ([(i : ℕ)] : List ℕ) ∈ treeBranch k F :=
    cons_mem_treeBranch_iff.mpr ⟨i.isLt, (hF i).1⟩
  ext w
  rw [mem_treeSubtree_iff hmem, List.singleton_append, cons_mem_treeBranch_iff]
  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨i.isLt, hw⟩⟩

private lemma treeDepth_treeBranch {k : ℕ} [NeZero k] {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) :
    treeDepth (treeBranch k F) = (univ.sup fun i : Fin k ↦ treeDepth (F i)) + 1 := by
  apply le_antisymm
  · rw [treeDepth_apply, treeBranch_def]
    refine Finset.sup_le fun u hu ↦ ?_
    rcases mem_insert.mp hu with rfl | hu'
    · simp
    · rcases mem_biUnion.mp hu' with ⟨i, _, hi⟩
      rcases mem_image.mp hi with ⟨w, hw, rfl⟩
      rw [List.length_cons]
      exact Nat.add_le_add_right
        ((length_le_treeDepth hw).trans
          (le_sup (f := fun j : Fin k ↦ treeDepth (F j)) (mem_univ i))) 1
  · have hk : 0 < k := NeZero.pos k
    let i₀ : Fin k := ⟨0, hk⟩
    have h1 : 1 ≤ treeDepth (treeBranch k F) := by
      have hm : ([(i₀ : ℕ)] : List ℕ) ∈ treeBranch k F :=
        cons_mem_treeBranch_iff.mpr ⟨i₀.isLt, (hF i₀).1⟩
      simpa using length_le_treeDepth hm
    rw [← Nat.le_sub_iff_add_le h1]
    refine Finset.sup_le (α := ℕ) fun i _ ↦ ?_
    rw [treeDepth_apply]
    refine Finset.sup_le (α := ℕ) fun w hw ↦ ?_
    rw [Nat.le_sub_iff_add_le h1]
    have hm : ((i : ℕ) :: w) ∈ treeBranch k F := cons_mem_treeBranch_iff.mpr ⟨i.isLt, hw⟩
    simpa [List.length_cons] using length_le_treeDepth hm

/-- Non-vacuity witness for `ProbabilityTheory.IsRootedOrderedTree`. -/
theorem exists_isRootedOrderedTree :
    ∃ V : Finset (List ℕ), IsRootedOrderedTree (insert [0] V) :=
  ⟨treeBranch 2 (fun _ ↦ {[]}), by
    have htree : IsRootedOrderedTree (treeBranch 2 (fun _ ↦ {[]})) :=
      IsRootedOrderedTree.treeBranch fun _ ↦ isRootedOrderedTree_singleton_nil
    have hmem : ([0] : List ℕ) ∈ treeBranch 2 (fun _ ↦ {[]}) :=
      cons_mem_treeBranch_iff.mpr ⟨by omega, mem_singleton_self _⟩
    simpa [insert_eq_of_mem hmem] using htree⟩

/-- The Galton–Watson tree weight $W_\mu(V) = \prod_{u \in V} \mu_{\mathbb{R}}(\{k_u(V)\})$ of a
finite word set $V$ under a measure $\mu$ on $\mathbb{N}$. -/
noncomputable def gwTreeWeight (μ : Measure ℕ) (V : Finset (List ℕ)) : ℝ :=
  ∏ u ∈ V, μ.real {treeOffspringCount V u}

/-- Pointwise evaluation of `ProbabilityTheory.gwTreeWeight`. -/
@[simp, grind =]
theorem gwTreeWeight_apply (μ : Measure ℕ) (V : Finset (List ℕ)) :
    gwTreeWeight μ V = ∏ u ∈ V, μ.real {treeOffspringCount V u} := rfl

/-- Root-branching factorization of `ProbabilityTheory.gwTreeWeight`:
$W_\mu(\mathrm{treeBranch}\;k\;F) = \mu_{\mathbb{R}}(\{k\}) \prod_{i=0}^{k-1} W_\mu(F_i)$. -/
theorem gwTreeWeight_treeBranch (μ : Measure ℕ) {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) :
    gwTreeWeight μ (treeBranch k F) = μ.real {k} * ∏ i : Fin k, gwTreeWeight μ (F i) := by
  have hcons : ∀ (i : Fin k) (w : List ℕ),
      treeOffspringCount (treeBranch k F) ((i : ℕ) :: w) = treeOffspringCount (F i) w := by
    intro i w; simp only [treeOffspringCount_apply]; congr 1; ext j
    simp [mem_treeChildIndices_iff]
  rw [gwTreeWeight_apply]; nth_rw 1 [treeBranch_def]; rw [prod_insert]
  · rw [treeOffspringCount_treeBranch_nil hF]; congr 1; rw [prod_biUnion]
    · refine prod_congr rfl fun i _ ↦ ?_
      rw [prod_image fun w₁ _ w₂ _ h ↦ (List.cons.inj h).2, gwTreeWeight_apply]
      exact prod_congr rfl fun w _ ↦ by rw [hcons]
    · intro i₁ _ i₂ _ hne; exact disjoint_left.mpr fun u hu₁ hu₂ ↦ by
        rw [mem_image] at hu₁ hu₂; rcases hu₁ with ⟨w₁, _, rfl⟩; rcases hu₂ with ⟨w₂, _, h⟩
        exact hne (Fin.ext (List.cons.inj h).1.symm)
  · simp

/-- The finite family $\mathcal{T}_{d, n}$ of $d$-bounded ordered Ulam–Harris trees of depth at
most $n$, defined recursively by $\mathcal{T}_{d, 0} = \{\{[]\}\}$ and joining $k < d$ subtrees at
the root. -/
def boundedOrderedTrees (d : ℕ) : ℕ → Finset (Finset (List ℕ))
  | 0 => {{[]}}
  | n + 1 =>
      (range d).biUnion fun k ↦
        (Fintype.piFinset fun _ : Fin k ↦ boundedOrderedTrees d n).image (treeBranch k)

/-- At depth bound $n = 0$, `ProbabilityTheory.boundedOrderedTrees` $d\;0$ contains only the
root-only tree $\{[]\}$. -/
@[simp, grind =]
theorem boundedOrderedTrees_zero (d : ℕ) :
    boundedOrderedTrees d 0 = {{[]}} := rfl

/-- Recursive step for `ProbabilityTheory.boundedOrderedTrees`: $\mathcal{T}_{d, n+1}$ is formed by
joining $k < d$ trees from $\mathcal{T}_{d, n}$ under the root. -/
@[simp, grind =]
theorem boundedOrderedTrees_succ (d n : ℕ) :
    boundedOrderedTrees d (n + 1) =
      (range d).biUnion fun k ↦
        (Fintype.piFinset fun _ : Fin k ↦ boundedOrderedTrees d n).image (treeBranch k) := rfl

/-- Every $T \in \mathcal{T}_{d, n}$ (`ProbabilityTheory.boundedOrderedTrees`) is a rooted ordered
tree (`ProbabilityTheory.IsRootedOrderedTree`). -/
theorem isRootedOrderedTree_of_mem_boundedOrderedTrees {d n : ℕ} {T : Finset (List ℕ)}
    (hT : T ∈ boundedOrderedTrees d n) : IsRootedOrderedTree T := by
  induction n generalizing T with
  | zero =>
    rw [boundedOrderedTrees_zero, mem_singleton] at hT
    exact hT ▸ isRootedOrderedTree_singleton_nil
  | succ n ih =>
    rw [boundedOrderedTrees_succ, mem_biUnion] at hT
    rcases hT with ⟨k, _, hk⟩
    rcases mem_image.mp hk with ⟨F, hF, rfl⟩
    exact IsRootedOrderedTree.treeBranch fun i ↦ ih (Fintype.mem_piFinset.mp hF i)

/-- Every $T \in \mathcal{T}_{d, n}$ (`ProbabilityTheory.boundedOrderedTrees`) has depth
$D(T) \le n$ (`ProbabilityTheory.treeDepth`). -/
theorem treeDepth_le_of_mem_boundedOrderedTrees {d n : ℕ} {T : Finset (List ℕ)}
    (hT : T ∈ boundedOrderedTrees d n) : treeDepth T ≤ n := by
  induction n generalizing T with
  | zero =>
    rw [boundedOrderedTrees_zero, mem_singleton] at hT
    rw [hT, treeDepth_singleton_nil]
  | succ n ih =>
    rw [boundedOrderedTrees_succ, mem_biUnion] at hT
    rcases hT with ⟨k, _, hk⟩
    rcases mem_image.mp hk with ⟨F, hF, rfl⟩
    rcases eq_zero_or_neZero k with rfl | _
    · have h0 : treeBranch 0 F = {[]} := by simp [treeBranch_def]
      rw [h0, treeDepth_singleton_nil]
      exact Nat.zero_le _
    · rw [treeDepth_treeBranch fun i ↦
        isRootedOrderedTree_of_mem_boundedOrderedTrees (Fintype.mem_piFinset.mp hF i)]
      exact Nat.add_le_add_right
        (Finset.sup_le fun i _ ↦ ih (Fintype.mem_piFinset.mp hF i)) 1

private lemma sum_gwTreeWeight_boundedOrderedTrees_zero (μ : Measure ℕ) (d : ℕ) :
    ∑ T ∈ boundedOrderedTrees d 0, gwTreeWeight μ T = μ.real {0} := by
  have hempty : treeChildIndices {[]} [] = ∅ := by ext j; simp
  rw [boundedOrderedTrees_zero, sum_singleton, gwTreeWeight_apply, prod_singleton,
    treeOffspringCount_apply, hempty, card_empty]

private lemma sum_gwTreeWeight_boundedOrderedTrees_succ (μ : Measure ℕ) (d n : ℕ) :
    ∑ T ∈ boundedOrderedTrees d (n + 1), gwTreeWeight μ T =
      ∑ k ∈ range d, μ.real {k} * (∑ T ∈ boundedOrderedTrees d n, gwTreeWeight μ T) ^ k := by
  rw [boundedOrderedTrees_succ, sum_biUnion]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_image]
    · have hterm : ∀ F ∈ Fintype.piFinset (fun _ : Fin k ↦ boundedOrderedTrees d n),
          gwTreeWeight μ (treeBranch k F) = μ.real {k} * ∏ i : Fin k, gwTreeWeight μ (F i) :=
        fun F hF ↦ gwTreeWeight_treeBranch μ fun i ↦
          isRootedOrderedTree_of_mem_boundedOrderedTrees (Fintype.mem_piFinset.mp hF i)
      rw [sum_congr rfl hterm, ← mul_sum,
        ← prod_univ_sum (fun _ : Fin k ↦ boundedOrderedTrees d n)
          (fun _ T ↦ gwTreeWeight μ T), prod_const, card_fin]
    · intro F₁ hF₁ F₂ hF₂ heq
      funext i
      have hT₁ := fun j ↦
        isRootedOrderedTree_of_mem_boundedOrderedTrees (Fintype.mem_piFinset.mp hF₁ j)
      have hT₂ := fun j ↦
        isRootedOrderedTree_of_mem_boundedOrderedTrees (Fintype.mem_piFinset.mp hF₂ j)
      rw [← treeSubtree_singleton_treeBranch hT₁ i, heq, treeSubtree_singleton_treeBranch hT₂ i]
  · intro k₁ _ k₂ _ hne
    refine disjoint_left.mpr fun T hT₁ hT₂ ↦ hne ?_
    rcases mem_image.mp hT₁ with ⟨F₁, hF₁, rfl⟩
    rcases mem_image.mp hT₂ with ⟨F₂, hF₂, heq⟩
    have h₁ := treeOffspringCount_treeBranch_nil fun i ↦
      isRootedOrderedTree_of_mem_boundedOrderedTrees (Fintype.mem_piFinset.mp hF₁ i)
    have h₂ := treeOffspringCount_treeBranch_nil fun i ↦
      isRootedOrderedTree_of_mem_boundedOrderedTrees (Fintype.mem_piFinset.mp hF₂ i)
    rw [← h₁, ← heq, h₂]

private lemma pgf_eq_sum_range_of_measure_Ici_eq_zero {μ : Measure ℕ} [IsFiniteMeasure μ] {d : ℕ}
    (hd : μ (Set.Ici d) = 0) (s : ℝ) :
    TauCeti.Probability.pgf id μ s = ∑ k ∈ range d, μ.real {k} * s ^ k := by
  have h_ae : ∀ᵐ k ∂μ, ‖s ^ k‖ ≤ max 1 (|s| ^ d) := by
    rw [ae_iff]
    refine measure_mono_null (fun k (hk : ¬ ‖s ^ k‖ ≤ max 1 (|s| ^ d)) ↦ ?_) hd
    rw [Set.mem_Ici]
    by_contra! hlt
    apply hk
    rw [norm_pow, Real.norm_eq_abs]
    rcases le_or_gt |s| 1 with hs | hs
    · exact (pow_le_one₀ (abs_nonneg s) hs).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ hs.le hlt.le).trans (le_max_right _ _)
  have hint : Integrable (fun k : ℕ ↦ s ^ k) μ :=
    (integrable_const (max 1 (|s| ^ d))).mono' (by fun_prop) h_ae
  rw [← (TauCeti.Probability.hasSum_pgf_of_integrable μ hint).tsum_eq]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hkd : d ≤ k := not_lt.mp (mt mem_range.mpr hk)
  have hμk : μ {k} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hkd) hd
  simp [Measure.real, hμk]

/-- For any probability measure $\mu$ on $\mathbb{N}$ satisfying $\mu([d, \infty)) = 0$, the sum of
Galton–Watson tree weights over $\mathcal{T}_{d, n}$ equals the $(n + 1)$-fold iterate of the
probability generating function $G_\mu$ at $0$:
$\sum_{T \in \mathcal{T}_{d, n}} W_\mu(T) = G_\mu^{\circ (n + 1)}(0)$. -/
theorem sum_gwTreeWeight_boundedOrderedTrees_eq_iterate_pgf (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {d : ℕ} (hd : μ (Set.Ici d) = 0) (n : ℕ) :
    ∑ T ∈ boundedOrderedTrees d n, gwTreeWeight μ T =
      (TauCeti.Probability.pgf id μ)^[n + 1] 0 := by
  induction n with
  | zero =>
    rw [sum_gwTreeWeight_boundedOrderedTrees_zero, Function.iterate_one,
      TauCeti.Probability.pgf_zero]
  | succ n ih =>
    rw [sum_gwTreeWeight_boundedOrderedTrees_succ, ih, Function.iterate_succ_apply' (n := n + 1),
      pgf_eq_sum_range_of_measure_Ici_eq_zero hd]

/-- For any finite rooted ordered tree $V \subseteq \mathrm{List}\;\mathbb{N}$, the alive set
$\mathcal{T}(\omega)$ equals $V$ if and only if $\omega(u) = k_u(V)$ for all $u \in V$. -/
theorem IsRootedOrderedTree.ulamHarrisAliveSet_eq_coe_iff {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (ω : List ℕ → ℕ) :
    ulamHarrisAliveSet ω = (V : Set (List ℕ)) ↔ ∀ u ∈ V, ω u = treeOffspringCount V u := by
  rw [Set.ext_iff]
  simp only [mem_ulamHarrisAliveSet_iff, mem_coe]
  constructor
  · intro halive u hu
    have hlt : ∀ i : ℕ, i < ω u ↔ i < treeOffspringCount V u := fun i ↦ by
      rw [← hV.snoc_mem_iff_lt_treeOffspringCount, ← halive (u ++ [i]), ulamHarrisAlive_snoc,
        Bool.and_eq_true, decide_eq_true_eq, (halive u).mpr hu]
      simp
    exact le_antisymm (not_lt.mp (mt (hlt (treeOffspringCount V u)).mp (lt_irrefl _)))
      (not_lt.mp (mt (hlt (ω u)).mpr (lt_irrefl _)))
  · intro hmatch w
    induction w using List.reverseRecOn with
    | nil => simp [hV.1]
    | append_singleton u i ih =>
      rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq, ih]
      refine ⟨fun ⟨hu, hi⟩ ↦ hV.snoc_mem_iff_lt_treeOffspringCount.mpr (hmatch u hu ▸ hi),
        fun hui ↦ ?_⟩
      have hu : u ∈ V := hV.2.1 ⟨[i], rfl⟩ hui
      exact ⟨hu, (hmatch u hu).symm ▸ hV.snoc_mem_iff_lt_treeOffspringCount.mp hui⟩

end LukasiewiczWalkAndOrderedTrees

end ProbabilityTheory
