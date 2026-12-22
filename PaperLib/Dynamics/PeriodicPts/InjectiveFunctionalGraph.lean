module

public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Support

/-!
# Functional Graph Component Trichotomy for Injective Self-Maps

This module formalizes the functional graph equivalence relation and connected components of a
self-map $\tau: I \to I$, the trichotomy of functional graph components for injective self-maps
into finite cycles, one-sided $\mathbb{N}$-chains, and two-sided $\mathbb{Z}$-chains, componentwise
and orbit-size characterizations of aperiodicity bridged to `Function.periodicPts`, and existence
of periodic points on finite nonempty sets together with non-degenerate transposition and shift
witnesses.

## Main declarations

- `Dynamics.FuncGraphRel`, `Dynamics.equivalence_funcGraphRel`, `Dynamics.funcGraphSetoid`,
  `Dynamics.funcGraphComp`, `Dynamics.HasPeriodicPoint`,
  `Dynamics.hasPeriodicPoint_iff_periodicPts_nonempty`, `Dynamics.IsCycleComponent`,
  `Dynamics.IsNatChainComponent`, `Dynamics.IsIntChainComponent`,
  `Dynamics.funcGraphComp_trichotomy`,
  `Dynamics.not_hasPeriodicPoint_iff_forall_funcGraphComp_chain`,
  `Dynamics.not_hasPeriodicPoint_iff_forall_quotient_chain`,
  `Dynamics.funcGraphComp_cycle_or_intChain_of_bijective`,
  `Dynamics.not_hasPeriodicPoint_iff_forall_orbit_infinite_of_injective`,
  `Dynamics.not_hasPeriodicPoint_iff_forall_zpow_orbit_infinite`,
  `Dynamics.hasPeriodicPoint_of_finite`: functional graph equivalence classes of injective maps,
  component trichotomy into finite cycles, $\mathbb{N}$-chains, and $\mathbb{Z}$-chains,
  equivalence of aperiodicity with all components being $\mathbb{N}$- or $\mathbb{Z}$-chains (and
  with all forward and two-sided orbits being infinite), and existence of periodic points on finite
  nonempty sets.

## Source correspondence

- Section: `Dynamics.FuncGraphRel`,
  `Dynamics.funcGraphComp`, `Dynamics.HasPeriodicPoint`, `Dynamics.funcGraphComp_trichotomy`
- Definition: `Dynamics.FuncGraphRel`,
  `Dynamics.funcGraphRel_def`, `Dynamics.funcGraphRel_iff`, `Dynamics.funcGraphSetoid`,
  `Dynamics.funcGraphSetoid_def`, `Dynamics.funcGraphComp`, `Dynamics.funcGraphComp_def`,
  `Dynamics.mem_funcGraphComp_iff`, `Dynamics.HasPeriodicPoint`, `Dynamics.hasPeriodicPoint_def`,
  `Dynamics.hasPeriodicPoint_iff`, `Dynamics.hasPeriodicPoint_iff_periodicPts_nonempty`,
  `Dynamics.IsCycleComponent`, `Dynamics.isCycleComponent_def`, `Dynamics.isCycleComponent_iff`,
  `Dynamics.IsNatChainComponent`, `Dynamics.isNatChainComponent_def`,
  `Dynamics.isNatChainComponent_iff`, `Dynamics.IsIntChainComponent`,
  `Dynamics.isIntChainComponent_def`, `Dynamics.isIntChainComponent_iff`
- Theorem: `Dynamics.funcGraphRel_refl`,
  `Dynamics.funcGraphRel_symm`, `Dynamics.funcGraphRel_trans`, `Dynamics.equivalence_funcGraphRel`,
  `Dynamics.iterate_mem_funcGraphComp`, `Dynamics.self_mem_funcGraphComp`,
  `Dynamics.tau_mem_funcGraphComp`, `Dynamics.mem_funcGraphComp_of_tau_mem`,
  `Dynamics.tau_mem_funcGraphComp_iff`, `Dynamics.funcGraphComp_eq_of_mem`,
  `Dynamics.iterate_mod_eq_of_periodic`, `Dynamics.isCycleComponent_funcGraphComp_of_periodic`,
  `Dynamics.isNatChainComponent_funcGraphComp_of_not_mem_range`, `Dynamics.funcGraphCompPerm`,
  `Dynamics.funcGraphCompPerm_def`, `Dynamics.funcGraphCompPerm_apply`,
  `Dynamics.funcGraphCompPerm_symm_apply`, `Dynamics.funcGraphCompPerm_val`,
  `Dynamics.funcGraphCompPerm_zpow_natCast_val`,
  `Dynamics.isIntChainComponent_funcGraphComp_of_subset_range`,
  `Dynamics.funcGraphComp_trichotomy`, `Dynamics.not_hasPeriodicPoint_on_comp_of_isNatChain`,
  `Dynamics.not_hasPeriodicPoint_iff_forall_funcGraphComp_chain`,
  `Dynamics.not_hasPeriodicPoint_iff_forall_quotient_chain`,
  `Dynamics.funcGraphComp_cycle_or_intChain_of_bijective`,
  `Dynamics.mem_periodicPts_of_finite_range`,
  `Dynamics.not_hasPeriodicPoint_iff_forall_orbit_infinite_of_injective`,
  `Dynamics.not_hasPeriodicPoint_iff_forall_zpow_orbit_infinite`,
  `Dynamics.hasPeriodicPoint_of_finite`
- Lemma: `Dynamics.coe_swap_fin_three_ne_id`,
  `Dynamics.funcGraphRel_swap_zero_one_fin_three`,
  `Dynamics.mem_funcGraphComp_swap_zero_one_fin_three`,
  `Dynamics.not_funcGraphRel_swap_zero_two_fin_three`,
  `Dynamics.not_mem_funcGraphComp_swap_zero_two_fin_three`,
  `Dynamics.exists_nontrivial_ne_funcGraphRel`, `Dynamics.exists_nontrivial_not_funcGraphRel`,
  `Dynamics.minimalPeriod_swap_fin_three`, `Dynamics.hasPeriodicPoint_swap_fin_three`,
  `Dynamics.not_hasPeriodicPoint_succ_int`, `Dynamics.exists_nontrivial_hasPeriodicPoint`,
  `Dynamics.exists_nontrivial_not_hasPeriodicPoint`,
  `Dynamics.funcGraphComp_swap_fin_three_zero`, `Dynamics.isCycleComponent_swap_fin_three`,
  `Dynamics.not_isCycleComponent_succ_int`, `Dynamics.zero_notMem_range_succ`,
  `Dynamics.isNatChainComponent_succ_nat`, `Dynamics.not_isNatChainComponent_swap_fin_three`,
  `Dynamics.isIntChainComponent_succ_int`, `Dynamics.not_isIntChainComponent_swap_fin_three`
-/

public section

namespace Dynamics

section FunctionalGraphComponents

variable {I : Type*}

/-- Two elements $i, j \in I$ lie in the same functional graph component of $\tau : I \to I$ if
there exist $m, n \in \mathbb{N}$ such that $\tau^m(i) = \tau^n(j)$. -/
@[expose] def FuncGraphRel (τ : I → I) (i j : I) : Prop :=
  ∃ m n : ℕ, (τ^[m]) i = (τ^[n]) j

/-- Definitional unfolding of `Dynamics.FuncGraphRel`. -/
lemma funcGraphRel_def (τ : I → I) (i j : I) :
    FuncGraphRel τ i j = ∃ m n : ℕ, (τ^[m]) i = (τ^[n]) j :=
  rfl

/-- Characterization of `Dynamics.FuncGraphRel`: $i$ and $j$ are related under $\tau$ if and only
if some forward iterates $\tau^m(i)$ and $\tau^n(j)$ coincide. -/
lemma funcGraphRel_iff (τ : I → I) (i j : I) :
    FuncGraphRel τ i j ↔ ∃ m n : ℕ, (τ^[m]) i = (τ^[n]) j :=
  Iff.rfl

/-- Reflexivity of the functional graph relation `Dynamics.FuncGraphRel`. -/
lemma funcGraphRel_refl (τ : I → I) (i : I) : FuncGraphRel τ i i :=
  ⟨0, 0, rfl⟩

/-- Symmetry of the functional graph relation `Dynamics.FuncGraphRel`. -/
lemma funcGraphRel_symm {τ : I → I} {i j : I} (h : FuncGraphRel τ i j) :
    FuncGraphRel τ j i := by
  rcases h with ⟨m, n, hmn⟩
  exact ⟨n, m, hmn.symm⟩

/-- Transitivity of the functional graph relation `Dynamics.FuncGraphRel`. -/
lemma funcGraphRel_trans {τ : I → I} {i j k : I} (hij : FuncGraphRel τ i j)
    (hjk : FuncGraphRel τ j k) : FuncGraphRel τ i k := by
  rcases hij with ⟨m₁, n₁, h1⟩
  rcases hjk with ⟨m₂, n₂, h2⟩
  refine ⟨m₂ + m₁, n₁ + n₂, ?_⟩
  rw [Function.iterate_add_apply, h1, ← Function.iterate_add_apply, add_comm m₂ n₁,
    Function.iterate_add_apply, h2, ← Function.iterate_add_apply]

/-- The functional graph relation `Dynamics.FuncGraphRel` of any self-map $\tau : I \to I$ is an
equivalence relation. -/
theorem equivalence_funcGraphRel (τ : I → I) : Equivalence (FuncGraphRel τ) where
  refl := funcGraphRel_refl τ
  symm := funcGraphRel_symm
  trans := funcGraphRel_trans

/-- The functional graph setoid on $I$ induced by $\tau : I \to I$. -/
@[expose] def funcGraphSetoid (τ : I → I) : Setoid I where
  r := FuncGraphRel τ
  iseqv := equivalence_funcGraphRel τ

/-- Definitional unfolding of `Dynamics.funcGraphSetoid`. -/
lemma funcGraphSetoid_def (τ : I → I) :
    funcGraphSetoid τ = ⟨FuncGraphRel τ, equivalence_funcGraphRel τ⟩ :=
  rfl

/-- The connected component (equivalence class) of $i \in I$ in the functional graph of
$\tau : I \to I$. -/
@[expose] def funcGraphComp (τ : I → I) (i : I) : Set I :=
  {j : I | FuncGraphRel τ i j}

/-- Definitional unfolding of `Dynamics.funcGraphComp`. -/
lemma funcGraphComp_def (τ : I → I) (i : I) :
    funcGraphComp τ i = {j : I | FuncGraphRel τ i j} :=
  rfl

/-- Membership in `Dynamics.funcGraphComp` is equivalent to `Dynamics.FuncGraphRel`. -/
@[simp, grind =]
lemma mem_funcGraphComp_iff (τ : I → I) (i j : I) :
    j ∈ funcGraphComp τ i ↔ FuncGraphRel τ i j :=
  Iff.rfl

/-- Every forward iterate $\tau^n(i)$ lies in the functional graph component of $i$. -/
lemma iterate_mem_funcGraphComp (τ : I → I) (i : I) (n : ℕ) :
    (τ^[n]) i ∈ funcGraphComp τ i :=
  ⟨n, 0, rfl⟩

/-- Every element $i \in I$ belongs to its own functional graph component
`Dynamics.funcGraphComp`. -/
lemma self_mem_funcGraphComp (τ : I → I) (i : I) : i ∈ funcGraphComp τ i :=
  iterate_mem_funcGraphComp τ i 0

/-- Each functional graph component `Dynamics.funcGraphComp` is forward-invariant under $\tau$. -/
lemma tau_mem_funcGraphComp (τ : I → I) {i j : I} (hj : j ∈ funcGraphComp τ i) :
    τ j ∈ funcGraphComp τ i := by
  rcases hj with ⟨m, n, hmn⟩
  refine ⟨m + 1, n, ?_⟩
  rw [Function.iterate_succ_apply' τ m i, hmn, ← Function.iterate_succ_apply' τ n j,
    Function.iterate_succ_apply τ n j]

/-- Each functional graph component `Dynamics.funcGraphComp` is backward-invariant under $\tau$. -/
lemma mem_funcGraphComp_of_tau_mem (τ : I → I) {i j : I} (hj : τ j ∈ funcGraphComp τ i) :
    j ∈ funcGraphComp τ i := by
  rcases hj with ⟨m, n, hmn⟩
  refine ⟨m, n + 1, ?_⟩
  rw [Function.iterate_succ_apply, hmn]

/-- An element $j \in I$ lies in the functional graph component of $i$ if and only if $\tau(j)$
lies in the functional graph component of $i$. -/
theorem tau_mem_funcGraphComp_iff (τ : I → I) (i j : I) :
    τ j ∈ funcGraphComp τ i ↔ j ∈ funcGraphComp τ i :=
  ⟨mem_funcGraphComp_of_tau_mem τ, tau_mem_funcGraphComp τ⟩

/-- If $j$ belongs to the functional graph component of $i$, then the functional graph components
of $j$ and $i$ coincide. -/
lemma funcGraphComp_eq_of_mem (τ : I → I) {i j : I} (hj : j ∈ funcGraphComp τ i) :
    funcGraphComp τ j = funcGraphComp τ i := by
  ext k
  exact ⟨funcGraphRel_trans hj, funcGraphRel_trans (funcGraphRel_symm hj)⟩

/-- A self-map $\tau : I \to I$ has a periodic point if there exist $i \in I$ and $k \ge 1$ such
that $\tau^k(i) = i$. -/
@[expose] def HasPeriodicPoint (τ : I → I) : Prop :=
  ∃ i : I, ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i

/-- Definitional unfolding of `Dynamics.HasPeriodicPoint`. -/
lemma hasPeriodicPoint_def (τ : I → I) :
    HasPeriodicPoint τ = ∃ i : I, ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i :=
  rfl

/-- Characterization of `Dynamics.HasPeriodicPoint`. -/
lemma hasPeriodicPoint_iff (τ : I → I) :
    HasPeriodicPoint τ ↔ ∃ i : I, ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i :=
  Iff.rfl

/-- `Dynamics.HasPeriodicPoint` holds for $\tau$ if and only if `Function.periodicPts` of $\tau$ is
nonempty. -/
theorem hasPeriodicPoint_iff_periodicPts_nonempty (τ : I → I) :
    HasPeriodicPoint τ ↔ (Function.periodicPts τ).Nonempty :=
  Iff.rfl

/-- A subset $C \subseteq I$ is a finite cycle component of $\tau : I \to I$ if there exist
$i_0 \in C$ and $k \ge 1$ such that $\tau^k(i_0) = i_0$ and $C = \{\tau^r(i_0) \mid 0 \le r <
k\}$. -/
@[expose] def IsCycleComponent (τ : I → I) (C : Set I) : Prop :=
  ∃ i₀ ∈ C, ∃ k : ℕ, 0 < k ∧ (τ^[k]) i₀ = i₀ ∧
    C = (fun r : Fin k ↦ (τ^[r.val]) i₀) '' Set.univ

/-- Definitional unfolding of `Dynamics.IsCycleComponent`. -/
lemma isCycleComponent_def (τ : I → I) (C : Set I) :
    IsCycleComponent τ C = ∃ i₀ ∈ C, ∃ k : ℕ, 0 < k ∧ (τ^[k]) i₀ = i₀ ∧
      C = (fun r : Fin k ↦ (τ^[r.val]) i₀) '' Set.univ :=
  rfl

/-- Characterization of `Dynamics.IsCycleComponent`. -/
lemma isCycleComponent_iff (τ : I → I) (C : Set I) :
    IsCycleComponent τ C ↔ ∃ i₀ ∈ C, ∃ k : ℕ, 0 < k ∧ (τ^[k]) i₀ = i₀ ∧
      C = (fun r : Fin k ↦ (τ^[r.val]) i₀) '' Set.univ :=
  Iff.rfl

/-- A subset $C \subseteq I$ is a one-sided $\mathbb{N}$-chain component of $\tau : I \to I$ if
there exists $i_0 \in C \setminus \mathrm{im}(\tau)$ such that $n \mapsto \tau^n(i_0)$ maps
$\mathbb{N}$ bijectively onto $C$ via `Set.BijOn`. -/
@[expose] def IsNatChainComponent (τ : I → I) (C : Set I) : Prop :=
  ∃ i₀ ∈ C, i₀ ∉ Set.range τ ∧ Set.BijOn (fun n : ℕ ↦ (τ^[n]) i₀) Set.univ C

/-- Definitional unfolding of `Dynamics.IsNatChainComponent`. -/
lemma isNatChainComponent_def (τ : I → I) (C : Set I) :
    IsNatChainComponent τ C =
      ∃ i₀ ∈ C, i₀ ∉ Set.range τ ∧ Set.BijOn (fun n : ℕ ↦ (τ^[n]) i₀) Set.univ C :=
  rfl

/-- Characterization of `Dynamics.IsNatChainComponent`. -/
lemma isNatChainComponent_iff (τ : I → I) (C : Set I) :
    IsNatChainComponent τ C ↔
      ∃ i₀ ∈ C, i₀ ∉ Set.range τ ∧ Set.BijOn (fun n : ℕ ↦ (τ^[n]) i₀) Set.univ C :=
  Iff.rfl

/-- A subset $C \subseteq I$ is a two-sided $\mathbb{Z}$-chain component of $\tau : I \to I$ if
$C$ contains no periodic point of $\tau$, $C \subseteq \mathrm{im}(\tau)$, and there exists a
bijection $e : \mathbb{Z} \xrightarrow{\sim} C$ intertwining $n \mapsto n + 1$ with $\tau$. -/
@[expose] def IsIntChainComponent (τ : I → I) (C : Set I) : Prop :=
  (∀ i ∈ C, ¬ ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i) ∧ C ⊆ Set.range τ ∧
    ∃ e : ℤ ≃ C, ∀ n : ℤ, τ (e n).val = (e (n + 1)).val

/-- Definitional unfolding of `Dynamics.IsIntChainComponent`. -/
lemma isIntChainComponent_def (τ : I → I) (C : Set I) :
    IsIntChainComponent τ C =
      ((∀ i ∈ C, ¬ ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i) ∧ C ⊆ Set.range τ ∧
        ∃ e : ℤ ≃ C, ∀ n : ℤ, τ (e n).val = (e (n + 1)).val) :=
  rfl

/-- Characterization of `Dynamics.IsIntChainComponent`. -/
lemma isIntChainComponent_iff (τ : I → I) (C : Set I) :
    IsIntChainComponent τ C ↔
      (∀ i ∈ C, ¬ ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i) ∧ C ⊆ Set.range τ ∧
        ∃ e : ℤ ≃ C, ∀ n : ℤ, τ (e n).val = (e (n + 1)).val :=
  Iff.rfl

/-- Periodicity reduction of iterates: if $\tau^k(i_0) = i_0$, then $\tau^m(i_0) =
\tau^{m \bmod k}(i_0)$ for all $m \in \mathbb{N}$. -/
lemma iterate_mod_eq_of_periodic {τ : I → I} {i₀ : I} {k : ℕ} (hk : (τ^[k]) i₀ = i₀)
    (m : ℕ) : (τ^[m]) i₀ = (τ^[m % k]) i₀ :=
  (Function.IsPeriodicPt.iterate_mod_apply hk m).symm

/-- If a functional graph component of an injective self-map $\tau$ contains a periodic point, then
that component is a finite cycle component. -/
lemma isCycleComponent_funcGraphComp_of_periodic {τ : I → I} (hτ : Function.Injective τ)
    {x i₀ : I} (hi₀ : i₀ ∈ funcGraphComp τ x) {k : ℕ} (hk0 : 0 < k) (hk : (τ^[k]) i₀ = i₀) :
    IsCycleComponent τ (funcGraphComp τ x) := by
  refine ⟨i₀, hi₀, k, hk0, hk, ?_⟩
  rw [← funcGraphComp_eq_of_mem τ hi₀]
  ext j
  simp only [mem_funcGraphComp_iff, Set.mem_image, Set.mem_univ, true_and]
  refine ⟨fun ⟨m, n, hmn⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r.val, 0, hr⟩⟩
  have h_pull : ∀ (n : ℕ) (j : I),
      (∃ r : Fin k, (τ^[r.val]) i₀ = (τ^[n]) j) → ∃ r : Fin k, (τ^[r.val]) i₀ = j := by
    intro n
    induction n with
    | zero =>
      intro j ⟨r, hr⟩
      exact ⟨r, hr⟩
    | succ n ih =>
      intro j ⟨r, hr⟩
      let r' : ℕ := (r.val + k - 1) % k
      have hr'_lt : r' < k := Nat.mod_lt _ hk0
      have hr'_succ : (r' + 1) % k = r.val := by
        have hpos : 1 ≤ r.val + k := Nat.le_add_left 1 r.val |>.trans (Nat.add_le_add_left hk0 _)
        calc (r' + 1) % k = (r.val + k - 1 + 1) % k := by rw [Nat.mod_add_mod]
          _ = (r.val + k) % k := by rw [Nat.sub_add_cancel hpos]
          _ = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      have hstep : τ ((τ^[r']) i₀) = (τ^[r.val]) i₀ := by
        rw [← Function.iterate_succ_apply' τ r' i₀, iterate_mod_eq_of_periodic hk (r' + 1),
          hr'_succ]
      rw [← hstep, Function.iterate_succ_apply' τ n j] at hr
      exact ih j ⟨⟨r', hr'_lt⟩, hτ hr⟩
  exact h_pull n j ⟨⟨m % k, Nat.mod_lt m hk0⟩,
    (iterate_mod_eq_of_periodic hk m).symm.trans hmn⟩

/-- If an aperiodic functional graph component of an injective map $\tau$ contains an element
outside $\mathrm{im}(\tau)$, then it is a one-sided $\mathbb{N}$-chain component. -/
lemma isNatChainComponent_funcGraphComp_of_not_mem_range {τ : I → I} (hτ : Function.Injective τ)
    {x : I} (h_noper : ∀ i ∈ funcGraphComp τ x, ¬ ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i)
    {i₀ : I} (hi₀ : i₀ ∈ funcGraphComp τ x) (hnr : i₀ ∉ Set.range τ) :
    IsNatChainComponent τ (funcGraphComp τ x) := by
  have hC_eq : funcGraphComp τ i₀ = funcGraphComp τ x := funcGraphComp_eq_of_mem τ hi₀
  refine ⟨i₀, hi₀, hnr, fun n _ ↦ ?_, fun m _ n _ hmn ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← hC_eq]
    exact iterate_mem_funcGraphComp τ i₀ n
  · dsimp only at hmn
    rcases le_total m n with hle | hle
    · by_contra hne
      have hpos : 0 < n - m := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
      have heq : (τ^[m]) ((τ^[n - m]) i₀) = (τ^[m]) i₀ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hmn]
      exact h_noper i₀ hi₀ ⟨n - m, hpos, hτ.iterate m heq⟩
    · by_contra hne
      have hpos : 0 < m - n := Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
      have heq : (τ^[n]) ((τ^[m - n]) i₀) = (τ^[n]) i₀ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hmn]
      exact h_noper i₀ hi₀ ⟨m - n, hpos, hτ.iterate n heq⟩
  · rw [← hC_eq, mem_funcGraphComp_iff] at hj
    rcases hj with ⟨m, n, hmn⟩
    rcases le_or_gt n m with hle | hlt
    · refine ⟨m - n, Set.mem_univ _, ?_⟩
      apply hτ.iterate n
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hmn]
    · exfalso
      have hn_eq : n = m + ((n - m - 1) + 1) := by omega
      have heq : (τ^[m]) i₀ = (τ^[m]) (τ ((τ^[n - m - 1]) j)) := by
        calc (τ^[m]) i₀ = (τ^[n]) j := hmn
          _ = (τ^[m + ((n - m - 1) + 1)]) j := by rw [← hn_eq]
          _ = (τ^[m]) (τ ((τ^[n - m - 1]) j)) := by
              rw [Function.iterate_add_apply, Function.iterate_succ_apply' τ (n - m - 1) j]
      exact hnr ⟨(τ^[n - m - 1]) j, (hτ.iterate m heq).symm⟩

/-- On a functional graph component of an injective self-map $\tau : I \to I$ that is contained in
$\mathrm{im}(\tau)$, the restriction of $\tau$ defines a permutation of the component. -/
@[expose] noncomputable def funcGraphCompPerm {τ : I → I} (hτ : Function.Injective τ) {x : I}
    (h_sub : funcGraphComp τ x ⊆ Set.range τ) : Equiv.Perm (funcGraphComp τ x) :=
  Equiv.ofBijective (fun y : funcGraphComp τ x ↦ ⟨τ y.val, tau_mem_funcGraphComp τ y.property⟩)
    ⟨fun _ _ hab ↦ Subtype.ext (hτ (congr_arg Subtype.val hab)), fun y ↦
      let ⟨z, hz⟩ := h_sub y.property
      ⟨⟨z, mem_funcGraphComp_of_tau_mem τ (hz.symm ▸ y.property)⟩, Subtype.ext hz⟩⟩

/-- Definitional unfolding of `Dynamics.funcGraphCompPerm`. -/
lemma funcGraphCompPerm_def {τ : I → I} (hτ : Function.Injective τ) {x : I}
    (h_sub : funcGraphComp τ x ⊆ Set.range τ) :
    funcGraphCompPerm hτ h_sub =
      Equiv.ofBijective (fun y : funcGraphComp τ x ↦ ⟨τ y.val, tau_mem_funcGraphComp τ y.property⟩)
        ⟨fun _ _ hab ↦ Subtype.ext (hτ (congr_arg Subtype.val hab)), fun y ↦
          let ⟨z, hz⟩ := h_sub y.property
          ⟨⟨z, mem_funcGraphComp_of_tau_mem τ (hz.symm ▸ y.property)⟩, Subtype.ext hz⟩⟩ :=
  rfl

/-- Evaluating `Dynamics.funcGraphCompPerm` at $y$ applies $\tau$ to the underlying element. -/
@[simp, grind =]
lemma funcGraphCompPerm_apply {τ : I → I} (hτ : Function.Injective τ) {x : I}
    (h_sub : funcGraphComp τ x ⊆ Set.range τ) (y : funcGraphComp τ x) :
    funcGraphCompPerm hτ h_sub y = ⟨τ y.val, tau_mem_funcGraphComp τ y.property⟩ :=
  rfl

/-- Evaluating the inverse of `Dynamics.funcGraphCompPerm` at the $\tau$-image of $y$ recovers
$y$. -/
@[simp]
lemma funcGraphCompPerm_symm_apply {τ : I → I} (hτ : Function.Injective τ) {x : I}
    (h_sub : funcGraphComp τ x ⊆ Set.range τ) (y : funcGraphComp τ x) :
    (funcGraphCompPerm hτ h_sub).symm ⟨τ y.val, tau_mem_funcGraphComp τ y.property⟩ = y := by
  simpa only [funcGraphCompPerm_apply] using (funcGraphCompPerm hτ h_sub).symm_apply_apply y

/-- Coercion of `Dynamics.funcGraphCompPerm` agrees with $\tau$ on component elements. -/
@[grind =]
lemma funcGraphCompPerm_val {τ : I → I} (hτ : Function.Injective τ) {x : I}
    (h_sub : funcGraphComp τ x ⊆ Set.range τ) (y : funcGraphComp τ x) :
    (funcGraphCompPerm hτ h_sub y).val = τ y.val :=
  rfl

/-- Nonnegative integer powers of `Dynamics.funcGraphCompPerm` agree with iterates of $\tau$ on
component elements. -/
@[grind =]
lemma funcGraphCompPerm_zpow_natCast_val {τ : I → I} (hτ : Function.Injective τ) {x : I}
    (h_sub : funcGraphComp τ x ⊆ Set.range τ) (k : ℕ) (y : funcGraphComp τ x) :
    (((funcGraphCompPerm hτ h_sub) ^ (k : ℤ)) y).val = (τ^[k]) y.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply,
      funcGraphCompPerm_val, ih, Function.iterate_succ_apply' τ k y.val]

/-- If an aperiodic functional graph component of an injective map $\tau$ is contained in
$\mathrm{im}(\tau)$, then it is a two-sided $\mathbb{Z}$-chain component. -/
lemma isIntChainComponent_funcGraphComp_of_subset_range {τ : I → I} (hτ : Function.Injective τ)
    {x : I} (h_noper : ∀ i ∈ funcGraphComp τ x, ¬ ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i)
    (h_sub : funcGraphComp τ x ⊆ Set.range τ) :
    IsIntChainComponent τ (funcGraphComp τ x) := by
  refine ⟨h_noper, h_sub, ?_⟩
  let g := funcGraphCompPerm hτ h_sub
  let x₀ : funcGraphComp τ x := ⟨x, self_mem_funcGraphComp τ x⟩
  let f : ℤ → funcGraphComp τ x := fun n ↦ (g ^ n) x₀
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · have hstep : ∀ {u v : ℤ}, u ≤ v → f u = f v → u = v := by
        intro u v huv heq
        by_contra hne
        have hsub_nonneg : 0 ≤ v - u := sub_nonneg.mpr huv
        lift v - u to ℕ using hsub_nonneg with k hk
        have hk_pos : 0 < k := by omega
        have hv : v = (k : ℤ) + u := by omega
        have hfk : (g ^ (k : ℤ)) (f u) = f u := by
          dsimp [f]
          rw [← Equiv.Perm.mul_apply, ← zpow_add, ← hv]
          exact heq.symm
        exact h_noper (f u).val (f u).property
          ⟨k, hk_pos, by rw [← funcGraphCompPerm_zpow_natCast_val hτ h_sub k (f u), hfk]⟩
      rcases le_total a b with hle | hle
      · exact hstep hle hab
      · exact (hstep hle hab.symm).symm
    · rcases y.property with ⟨m, n, hmn⟩
      refine ⟨(m : ℤ) - (n : ℤ), (g ^ (n : ℤ)).injective ?_⟩
      dsimp [f]
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
      apply Subtype.ext
      rw [funcGraphCompPerm_zpow_natCast_val, funcGraphCompPerm_zpow_natCast_val]
      exact hmn
  refine ⟨Equiv.ofBijective f hf_bij, fun n ↦ ?_⟩
  simp only [Equiv.ofBijective_apply, f]
  rw [add_comm n 1, zpow_one_add, Equiv.Perm.mul_apply, funcGraphCompPerm_val]

/-- Component trichotomy for an injective self-map $\tau : I \to I$: every connected component of
the functional graph of $\tau$ is a finite cycle component, a one-sided $\mathbb{N}$-chain
component, or a two-sided $\mathbb{Z}$-chain component. -/
theorem funcGraphComp_trichotomy {τ : I → I} (hτ : Function.Injective τ) (x : I) :
    IsCycleComponent τ (funcGraphComp τ x) ∨
      IsNatChainComponent τ (funcGraphComp τ x) ∨
      IsIntChainComponent τ (funcGraphComp τ x) := by
  by_cases hper : ∃ i₀ ∈ funcGraphComp τ x, ∃ k : ℕ, 0 < k ∧ (τ^[k]) i₀ = i₀
  · rcases hper with ⟨i₀, hi₀, k, hk0, hk⟩
    exact Or.inl (isCycleComponent_funcGraphComp_of_periodic hτ hi₀ hk0 hk)
  · push Not at hper
    have h_noper : ∀ i ∈ funcGraphComp τ x, ¬ ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i := by
      intro i hi ⟨k, hk0, hk⟩
      exact hper i hi k hk0 hk
    by_cases hsub : funcGraphComp τ x ⊆ Set.range τ
    · exact Or.inr (Or.inr (isIntChainComponent_funcGraphComp_of_subset_range hτ h_noper hsub))
    · rw [Set.not_subset] at hsub
      rcases hsub with ⟨i₀, hi₀, hnr⟩
      exact Or.inr (Or.inl (isNatChainComponent_funcGraphComp_of_not_mem_range hτ h_noper hi₀ hnr))

/-- A one-sided $\mathbb{N}$-chain component contains no periodic point of $\tau$. -/
lemma not_hasPeriodicPoint_on_comp_of_isNatChain {τ : I → I} {C : Set I}
    (h : IsNatChainComponent τ C) :
    ∀ i ∈ C, ¬ ∃ k : ℕ, 0 < k ∧ (τ^[k]) i = i := by
  rcases h with ⟨i₀, _, _, hbij⟩
  intro i hi ⟨k, hk0, hk⟩
  obtain ⟨n, _, hn⟩ := hbij.surjOn hi
  dsimp only at hn
  have heq : (τ^[n + k]) i₀ = (τ^[n]) i₀ := by
    rw [add_comm n k, Function.iterate_add_apply, hn, hk]
  have hnk : n + k = n := hbij.injOn (Set.mem_univ _) (Set.mem_univ _) heq
  omega

/-- For an injective self-map $\tau : I \to I$, $\tau$ has no periodic point if and only if every
functional graph component of $\tau$ is either a one-sided $\mathbb{N}$-chain component or a
two-sided $\mathbb{Z}$-chain component. -/
theorem not_hasPeriodicPoint_iff_forall_funcGraphComp_chain {τ : I → I}
    (hτ : Function.Injective τ) :
    ¬ HasPeriodicPoint τ ↔
      ∀ x : I, IsNatChainComponent τ (funcGraphComp τ x) ∨
        IsIntChainComponent τ (funcGraphComp τ x) := by
  refine ⟨fun hnp x ↦ ?_, fun h ⟨i, k, hk0, hk⟩ ↦ ?_⟩
  · rcases funcGraphComp_trichotomy hτ x with hcyc | hchain
    · rcases hcyc with ⟨i₀, _, k, hk0, hk, _⟩
      exact False.elim (hnp ⟨i₀, k, hk0, hk⟩)
    · exact hchain
  · rcases h i with hnat | hint
    · exact not_hasPeriodicPoint_on_comp_of_isNatChain hnat i (self_mem_funcGraphComp τ i)
        ⟨k, hk0, hk⟩
    · exact hint.1 i (self_mem_funcGraphComp τ i) ⟨k, hk0, hk⟩

/-- Quotient formulation of aperiodicity for an injective self-map $\tau : I \to I$: $\tau$ has
no periodic point if and only if every equivalence class in the quotient by
`Dynamics.funcGraphSetoid` is a one-sided $\mathbb{N}$-chain or a two-sided $\mathbb{Z}$-chain. -/
theorem not_hasPeriodicPoint_iff_forall_quotient_chain {τ : I → I} (hτ : Function.Injective τ) :
    ¬ HasPeriodicPoint τ ↔
      ∀ q : Quotient (funcGraphSetoid τ),
        IsNatChainComponent τ (funcGraphComp τ q.out) ∨
          IsIntChainComponent τ (funcGraphComp τ q.out) := by
  rw [not_hasPeriodicPoint_iff_forall_funcGraphComp_chain hτ]
  refine ⟨fun h q ↦ h q.out, fun h x ↦ ?_⟩
  let q : Quotient (funcGraphSetoid τ) := Quotient.mk (funcGraphSetoid τ) x
  have hmem : x ∈ funcGraphComp τ q.out := Quotient.exact (Quotient.out_eq q)
  rw [funcGraphComp_eq_of_mem τ hmem]
  exact h q

/-- If $\tau : I \to I$ is bijective, every functional graph component of $\tau$ is either a
finite cycle component or a two-sided $\mathbb{Z}$-chain component. -/
theorem funcGraphComp_cycle_or_intChain_of_bijective {τ : I → I} (hτ : Function.Bijective τ)
    (x : I) :
    IsCycleComponent τ (funcGraphComp τ x) ∨ IsIntChainComponent τ (funcGraphComp τ x) := by
  rcases funcGraphComp_trichotomy hτ.1 x with hcyc | hnat | hint
  · exact Or.inl hcyc
  · rcases hnat with ⟨i₀, _, hnr, _⟩
    exact False.elim (hnr (hτ.2 i₀))
  · exact Or.inr hint

/-- For an injective self-map $\tau : I \to I$, if the forward orbit
$\{\tau^n(i) \mid n \in \mathbb{N}\}$ is finite, then $i$ is a periodic point of $\tau$. -/
lemma mem_periodicPts_of_finite_range {τ : I → I} (hτ : Function.Injective τ) {i : I}
    (hfin : (Set.range fun n : ℕ ↦ (τ^[n]) i).Finite) :
    i ∈ Function.periodicPts τ := by
  have : Finite (Set.range fun n : ℕ ↦ (τ^[n]) i) := hfin.to_subtype
  obtain ⟨m, n, hne, hmn⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨(τ^[n]) i, Set.mem_range_self n⟩ : Set.range fun n : ℕ ↦ (τ^[n]) i))
  have hval : (τ^[m]) i = (τ^[n]) i := congr_arg Subtype.val hmn
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have heq : (τ^[m]) ((τ^[n - m]) i) = (τ^[m]) i := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt), hval]
    exact ⟨n - m, Nat.sub_pos_of_lt hlt, hτ.iterate m heq⟩
  · have heq : (τ^[n]) ((τ^[m - n]) i) = (τ^[n]) i := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt), hval]
    exact ⟨m - n, Nat.sub_pos_of_lt hlt, hτ.iterate n heq⟩

/-- For an injective self-map $\tau : I \to I$ (and in particular for any bijection), $\tau$ has
no periodic point if and only if every forward orbit $\{\tau^n(i) \mid n \in \mathbb{N}\}$ is
infinite. -/
theorem not_hasPeriodicPoint_iff_forall_orbit_infinite_of_injective {τ : I → I}
    (hτ : Function.Injective τ) :
    ¬ HasPeriodicPoint τ ↔ ∀ i : I, (Set.range fun n : ℕ ↦ (τ^[n]) i).Infinite := by
  refine ⟨fun hnp i hfin ↦ hnp ⟨i, mem_periodicPts_of_finite_range hτ hfin⟩,
    fun hinf ⟨i, k, hk0, hk⟩ ↦ hinf i ?_⟩
  have hsub : (Set.range fun n : ℕ ↦ (τ^[n]) i) ⊆
      Set.range (fun r : Fin k ↦ (τ^[r.val]) i) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨n % k, Nat.mod_lt n hk0⟩, (iterate_mod_eq_of_periodic hk n).symm⟩
  exact (Set.finite_range _).subset hsub

/-- For a permutation $e$ of $I$, $e$ has no periodic point if and only if every two-sided
$\mathbb{Z}$-orbit $\{(e^n)(i) \mid n \in \mathbb{Z}\}$ is infinite. -/
theorem not_hasPeriodicPoint_iff_forall_zpow_orbit_infinite (e : Equiv.Perm I) :
    ¬ HasPeriodicPoint e ↔ ∀ i : I, (Set.range fun n : ℤ ↦ (e ^ n) i).Infinite := by
  rw [not_hasPeriodicPoint_iff_forall_orbit_infinite_of_injective e.injective]
  refine ⟨fun h i ↦ (h i).mono ?_, fun h i hfin ↦ h i ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℤ), by dsimp only; rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  · obtain ⟨k, hk0, hk⟩ := mem_periodicPts_of_finite_range e.injective hfin
    have h_zpow_k : (e ^ (k : ℤ)) i = i := by
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact hk
    have hsub : (Set.range fun n : ℤ ↦ (e ^ n) i) ⊆
        Set.range (fun r : Fin k ↦ (e^[r.val]) i) := by
      rintro _ ⟨n, rfl⟩
      have hr_nonneg : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n (by omega)
      have hr_lt_int : n % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos n (by omega)
      have hdiv := Int.emod_add_mul_ediv n (k : ℤ)
      lift n % (k : ℤ) to ℕ using hr_nonneg with r hr
      have hr_lt : r < k := by omega
      have hn_eq : n = (r : ℤ) + (k : ℤ) * (n / (k : ℤ)) := by omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      dsimp
      symm
      rw [hn_eq, zpow_add, Equiv.Perm.mul_apply, zpow_mul,
        Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h_zpow_k, zpow_natCast, Equiv.Perm.coe_pow]
    exact (Set.finite_range _).subset hsub

/-- On a finite nonempty set $I$, every injective self-map $\tau : I \to I$ has a periodic
point. -/
theorem hasPeriodicPoint_of_finite [Finite I] [Nonempty I] {τ : I → I}
    (hτ : Function.Injective τ) : HasPeriodicPoint τ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (hasPeriodicPoint_iff_periodicPts_nonempty τ).mpr ⟨i, hτ.mem_periodicPts i⟩

end FunctionalGraphComponents

/-- On $\{0, 1, 2\}$, the transposition swapping $0$ and $1$ is distinct from the identity map. -/
theorem coe_swap_fin_three_ne_id :
    (⇑(Equiv.swap (0 : Fin 3) 1) : Fin 3 → Fin 3) ≠ id :=
  fun h ↦ absurd (congr_fun h 0) (by decide)

/-- Under the transposition swapping $0$ and $1$ on $\{0, 1, 2\}$, the distinct elements $0$ and
$1$ lie in the same functional graph component (`Dynamics.FuncGraphRel`). -/
theorem funcGraphRel_swap_zero_one_fin_three :
    FuncGraphRel (⇑(Equiv.swap (0 : Fin 3) 1)) 0 1 :=
  ⟨1, 0, by decide⟩

/-- Under the transposition swapping $0$ and $1$ on $\{0, 1, 2\}$, $1$ belongs to the functional
graph component of $0$. -/
theorem mem_funcGraphComp_swap_zero_one_fin_three :
    (1 : Fin 3) ∈ funcGraphComp (⇑(Equiv.swap (0 : Fin 3) 1)) 0 :=
  funcGraphRel_swap_zero_one_fin_three

/-- Under the transposition swapping $0$ and $1$ on $\{0, 1, 2\}$, $0$ and the fixed point $2$ do
not lie in the same functional graph component. -/
theorem not_funcGraphRel_swap_zero_two_fin_three :
    ¬ FuncGraphRel (⇑(Equiv.swap (0 : Fin 3) 1)) 0 2 := by
  let τ : Fin 3 → Fin 3 := ⇑(Equiv.swap 0 1)
  rintro ⟨m, n, hmn⟩
  have hfix : (τ^[n]) 2 = 2 := Function.IsFixedPt.iterate (by decide : τ 2 = 2) n
  have hmod : (τ^[m]) 0 = (τ^[m % 2]) 0 :=
    iterate_mod_eq_of_periodic (τ := τ) (i₀ := 0) (k := 2) (by decide) m
  have hne : ∀ r : Fin 2, (τ^[r.val]) 0 ≠ 2 := by decide
  exact hne ⟨m % 2, Nat.mod_lt m (by decide)⟩ (hmod.symm.trans (hmn.trans hfix))

/-- Under the transposition swapping $0$ and $1$ on $\{0, 1, 2\}$, $2$ does not belong to the
functional graph component of $0$. -/
theorem not_mem_funcGraphComp_swap_zero_two_fin_three :
    (2 : Fin 3) ∉ funcGraphComp (⇑(Equiv.swap (0 : Fin 3) 1)) 0 :=
  not_funcGraphRel_swap_zero_two_fin_three

/-- There exist a nontrivial type $I$, a self-map $\tau : I \to I$, and distinct elements
$i \neq j$ related under `Dynamics.FuncGraphRel`. -/
theorem exists_nontrivial_ne_funcGraphRel :
    ∃ (I : Type) (_ : Nontrivial I) (τ : I → I) (i j : I), i ≠ j ∧ FuncGraphRel τ i j :=
  ⟨Fin 3, inferInstance, ⇑(Equiv.swap 0 1), 0, 1, by decide, funcGraphRel_swap_zero_one_fin_three⟩

/-- There exist a nontrivial type $I$, a self-map $\tau : I \to I$, and elements $i, j \in I$ not
related under `Dynamics.FuncGraphRel`. -/
theorem exists_nontrivial_not_funcGraphRel :
    ∃ (I : Type) (_ : Nontrivial I) (τ : I → I) (i j : I), ¬ FuncGraphRel τ i j :=
  ⟨Fin 3, inferInstance, ⇑(Equiv.swap 0 1), 0, 2, not_funcGraphRel_swap_zero_two_fin_three⟩

/-- On $\{0, 1, 2\}$, the transposition swapping $0$ and $1$ gives $0$ minimal period $2$. -/
theorem minimalPeriod_swap_fin_three :
    Function.minimalPeriod (⇑(Equiv.swap (0 : Fin 3) 1)) 0 = 2 := by
  have hper : Function.IsPeriodicPt (⇑(Equiv.swap (0 : Fin 3) 1)) 2 0 := by decide
  have h1 : ¬ Function.IsPeriodicPt (⇑(Equiv.swap (0 : Fin 3) 1)) 1 0 := by decide
  have hpos : 0 < Function.minimalPeriod (⇑(Equiv.swap (0 : Fin 3) 1)) 0 :=
    hper.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod (⇑(Equiv.swap (0 : Fin 3) 1)) 0 ≤ 2 :=
    Nat.le_of_dvd (by decide) hper.minimalPeriod_dvd
  have hne1 : Function.minimalPeriod (⇑(Equiv.swap (0 : Fin 3) 1)) 0 ≠ 1 := by
    intro hmp
    exact h1 (hmp ▸ Function.isPeriodicPt_minimalPeriod _ _)
  omega

/-- The transposition swapping $0$ and $1$ on $\{0, 1, 2\}$ has a periodic point. -/
theorem hasPeriodicPoint_swap_fin_three :
    HasPeriodicPoint (⇑(Equiv.swap (0 : Fin 3) 1)) :=
  ⟨0, 2, by decide, by decide⟩

/-- The integer shift map $n \mapsto n + 1$ on $\mathbb{Z}$ has no periodic point. -/
theorem not_hasPeriodicPoint_succ_int : ¬ HasPeriodicPoint (fun n : ℤ ↦ n + 1) := by
  rintro ⟨i, k, hk0, hk⟩
  have hiter : ∀ m : ℕ, ((fun n : ℤ ↦ n + 1)^[m]) i = i + (m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      omega
  rw [hiter k] at hk
  omega

/-- There exist a nontrivial type $I$, a bijection $\tau : I \to I$ with $\tau \neq \mathrm{id}$,
and a point $x \in I$ of minimal period $2$ under $\tau$, whence `Dynamics.HasPeriodicPoint`
holds. -/
theorem exists_nontrivial_hasPeriodicPoint :
    ∃ (I : Type) (_ : Nontrivial I) (τ : I → I) (x : I),
      Function.Bijective τ ∧ τ ≠ id ∧ Function.minimalPeriod τ x = 2 ∧ HasPeriodicPoint τ :=
  ⟨Fin 3, inferInstance, ⇑(Equiv.swap 0 1), 0, (Equiv.swap 0 1).bijective,
    coe_swap_fin_three_ne_id, minimalPeriod_swap_fin_three, hasPeriodicPoint_swap_fin_three⟩

/-- There exist a nontrivial type $I$ and a self-map $\tau : I \to I$ with no periodic point. -/
theorem exists_nontrivial_not_hasPeriodicPoint :
    ∃ (I : Type) (_ : Nontrivial I) (τ : I → I), ¬ HasPeriodicPoint τ :=
  ⟨ℤ, inferInstance, fun n ↦ n + 1, not_hasPeriodicPoint_succ_int⟩

/-- Under the transposition swapping $0$ and $1$ on $\{0, 1, 2\}$, the functional graph component
of $0$ equals $\{0, 1\}$. -/
theorem funcGraphComp_swap_fin_three_zero :
    funcGraphComp (⇑(Equiv.swap (0 : Fin 3) 1)) 0 = {0, 1} := by
  ext ⟨n, hn⟩
  match n with
  | 0 =>
    exact iff_of_true (self_mem_funcGraphComp _ 0) (Set.mem_insert 0 {1})
  | 1 =>
    exact iff_of_true mem_funcGraphComp_swap_zero_one_fin_three
      (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
  | 2 =>
    refine iff_of_false not_mem_funcGraphComp_swap_zero_two_fin_three ?_
    rintro (h | h)
    · cases h
    · cases h
  | n + 3 => omega

/-- Under the transposition swapping $0$ and $1$ on $\{0, 1, 2\}$, the functional graph component
of $0$ is a finite cycle component (`Dynamics.IsCycleComponent`). -/
theorem isCycleComponent_swap_fin_three :
    IsCycleComponent (⇑(Equiv.swap (0 : Fin 3) 1))
      (funcGraphComp (⇑(Equiv.swap (0 : Fin 3) 1)) 0) :=
  isCycleComponent_funcGraphComp_of_periodic (k := 2) (Equiv.injective _)
    (self_mem_funcGraphComp _ 0) (by decide) (by decide)

/-- The functional graph component of $0$ under the integer shift $n \mapsto n + 1$ is not a
finite cycle component. -/
theorem not_isCycleComponent_succ_int :
    ¬ IsCycleComponent (fun n : ℤ ↦ n + 1) (funcGraphComp (fun n : ℤ ↦ n + 1) 0) :=
  fun ⟨i₀, _, k, hk0, hk, _⟩ ↦ not_hasPeriodicPoint_succ_int ⟨i₀, k, hk0, hk⟩

/-- Zero does not belong to the range of `Nat.succ`. -/
theorem zero_notMem_range_succ : (0 : ℕ) ∉ Set.range Nat.succ := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_zero n hn

/-- The functional graph component of $0$ under `Nat.succ` is a one-sided $\mathbb{N}$-chain
component. -/
theorem isNatChainComponent_succ_nat :
    IsNatChainComponent Nat.succ (funcGraphComp Nat.succ 0) := by
  refine isNatChainComponent_funcGraphComp_of_not_mem_range Nat.succ_injective
    (fun i _ ⟨k, hk0, hk⟩ ↦ ?_) (self_mem_funcGraphComp Nat.succ 0) zero_notMem_range_succ
  have hiter : ∀ m : ℕ, (Nat.succ^[m]) i = i + m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      omega
  rw [hiter k] at hk
  omega

/-- Under the transposition swapping $0$ and $1$ on $\{0, 1, 2\}$, the functional graph component
of $0$ is not a one-sided $\mathbb{N}$-chain component. -/
theorem not_isNatChainComponent_swap_fin_three :
    ¬ IsNatChainComponent (⇑(Equiv.swap (0 : Fin 3) 1))
      (funcGraphComp (⇑(Equiv.swap (0 : Fin 3) 1)) 0) :=
  fun hnat ↦ not_hasPeriodicPoint_on_comp_of_isNatChain hnat 0
    (self_mem_funcGraphComp _ 0) ⟨2, by decide, by decide⟩

/-- The functional graph component of $0$ under the integer shift $n \mapsto n + 1$ is a
two-sided $\mathbb{Z}$-chain component. -/
theorem isIntChainComponent_succ_int :
    IsIntChainComponent (fun n : ℤ ↦ n + 1) (funcGraphComp (fun n : ℤ ↦ n + 1) 0) :=
  isIntChainComponent_funcGraphComp_of_subset_range (Equiv.addRight (1 : ℤ)).injective
    (fun i _ ⟨k, hk0, hk⟩ ↦ not_hasPeriodicPoint_succ_int ⟨i, k, hk0, hk⟩)
    (fun y _ ↦ (Equiv.addRight (1 : ℤ)).surjective y)

/-- Under the transposition swapping $0$ and $1$ on $\{0, 1, 2\}$, the functional graph component
of $0$ is not a two-sided $\mathbb{Z}$-chain component. -/
theorem not_isIntChainComponent_swap_fin_three :
    ¬ IsIntChainComponent (⇑(Equiv.swap (0 : Fin 3) 1))
      (funcGraphComp (⇑(Equiv.swap (0 : Fin 3) 1)) 0) :=
  fun hint ↦ hint.1 0 (self_mem_funcGraphComp _ 0) ⟨2, by decide, by decide⟩

end Dynamics
