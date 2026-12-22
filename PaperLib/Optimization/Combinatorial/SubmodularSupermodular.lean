module

public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Submodular

/-!
# Narasimhan–Bilmes Submodular–Supermodular Procedure (SSP)

This module develops the Narasimhan–Bilmes Submodular–Supermodular Procedure (SSP) for minimizing
the difference $f(S) - g(S)$ of two submodular set functions on a finite ground set $\iota$:

* **Local-minimum sequence convergence**: `ConvergesToLocalMin`, `convergesToLocalMin_def`, and
  `convergesToLocalMin_iff`.
* **Permutation-based modular lower bound**: `sspPerm` (placing elements of $S$ before elements of
  $S^c$), `exists_chainPrefix_sspPerm_eq`, and the modular approximation
  `sspModularApprox g S T = g ∅ + ∑ e ∈ T, greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e`, together
  with global lower bounding (`sspModularApprox_le`), tightness at $S$ (`sspModularApprox_eq`),
  agreement at `Finset.univ` (`sspModularApprox_univ`), and the marginal-difference lower bound
  (`sspModularApprox_ge_sdiff`).
* **SSP local optimality and submodular subproblems**: `IsSSPLocalMin` and preservation of
  submodularity under subtracting the modular approximation (`isSubmodular_sub_sspModularApprox`).
* **SSP iteration and finite stabilization**: `sspMinimizer`, `sspStep`, strict descent outside
  SSP local minima (`sspStep_lt_of_not_isSSPLocalMin`), the trajectory `sspSeq`, the finite-horizon
  output `sspOutput` at $K = |\mathrm{Finset}\,\iota|$, local optimality of `sspOutput`
  (`isSSPLocalMin_sspOutput`), monotone objective descent (`sspOutput_le`), sequence convergence
  (`convergesToLocalMin_sspSeq`), and concrete `Fin 2` witnesses
  (`exists_isSSPLocalMin_diff_submodular_fin_two`, `exists_sspStep_strict_decrease_fin_two`).

## Main declarations

* `Optimization.Combinatorial.ConvergesToLocalMin`,
  `Optimization.Combinatorial.convergesToLocalMin_def`,
  `Optimization.Combinatorial.convergesToLocalMin_iff`: monotone nonincreasing objective sequences
  that eventually stabilize in value.
* `Optimization.Combinatorial.sspPerm`, `Optimization.Combinatorial.sspPerm_antitone`,
  `Optimization.Combinatorial.exists_chainPrefix_sspPerm_eq`: enumeration placing elements of $S$
  ahead of elements outside $S$.
* `Optimization.Combinatorial.sspModularApprox`,
  `Optimization.Combinatorial.sspModularApprox_def`,
  `Optimization.Combinatorial.sspModularApprox_apply`,
  `Optimization.Combinatorial.sspModularApprox_le`,
  `Optimization.Combinatorial.sspModularApprox_eq`,
  `Optimization.Combinatorial.sspModularApprox_univ`,
  `Optimization.Combinatorial.sspModularApprox_ge_sdiff`: modular minorant $m_S(T)$ of a
  submodular set function $g$ built from Edmonds' greedy vector along `sspPerm S`.
* `Optimization.Combinatorial.IsSSPLocalMin`,
  `Optimization.Combinatorial.isSSPLocalMin_def`,
  `Optimization.Combinatorial.isSSPLocalMin_iff`,
  `Optimization.Combinatorial.isSubmodular_sub_sspModularApprox`: SSP local minima and
  submodularity of the majorized subproblem $T \mapsto f(T) - m_S(T)$.
* `Optimization.Combinatorial.sspMinimizer`, `Optimization.Combinatorial.sspMinimizer_le`,
  `Optimization.Combinatorial.sspStep`, `Optimization.Combinatorial.sspStep_def`,
  `Optimization.Combinatorial.sspStep_of_isSSPLocalMin`,
  `Optimization.Combinatorial.sspStep_lt_of_not_isSSPLocalMin`,
  `Optimization.Combinatorial.sspSeq`, `Optimization.Combinatorial.sspSeq_zero`,
  `Optimization.Combinatorial.sspSeq_succ`, `Optimization.Combinatorial.sspOutput`,
  `Optimization.Combinatorial.sspOutput_def`,
  `Optimization.Combinatorial.isSSPLocalMin_sspOutput`,
  `Optimization.Combinatorial.convergesToLocalMin_sspSeq`,
  `Optimization.Combinatorial.sspOutput_le`: SSP majorization-minimization dynamics, strict
  descent, and finite convergence.
* `Optimization.Combinatorial.exists_isSSPLocalMin_diff_submodular_fin_two`,
  `Optimization.Combinatorial.exists_sspStep_strict_decrease_fin_two`: non-degenerate finite
  witnesses on `Fin 2`.

## References

* Erfaun Noorani, Yagiz Savas, Alec Koppel, John Baras, Ufuk Topcu, et al., *Collaborative
  Beamforming Under Localization Errors: A Discrete Optimization Approach*, arXiv:2003.12637
  (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.Combinatorial

/-! ### Local-minimum sequence convergence -/

section Convergence

/-- Convergence of a sequence $\{S_t\}_{t \in \mathbb{N}}$ of finite subsets with respect to an
objective $\phi : \mathrm{Finset}\,\iota \to \mathbb{R}$: the sequence is monotonically
nonincreasing in $\phi$ and eventually constant in objective value. -/
def ConvergesToLocalMin {ι : Type*} (φ : Finset ι → ℝ) (S : ℕ → Finset ι) : Prop :=
  (∃ M : ℕ, ∀ m n, M ≤ m → M ≤ n → φ (S m) = φ (S n)) ∧
    (∀ k l, l ≤ k → φ (S k) ≤ φ (S l))

/-- Definitional equality for `ConvergesToLocalMin`. -/
theorem convergesToLocalMin_def {ι : Type*} (φ : Finset ι → ℝ) (S : ℕ → Finset ι) :
    ConvergesToLocalMin φ S =
      ((∃ M : ℕ, ∀ m n, M ≤ m → M ≤ n → φ (S m) = φ (S n)) ∧
        (∀ k l, l ≤ k → φ (S k) ≤ φ (S l))) := by
  rfl

/-- Characterization of `ConvergesToLocalMin`. -/
@[simp]
theorem convergesToLocalMin_iff {ι : Type*} {φ : Finset ι → ℝ} {S : ℕ → Finset ι} :
    ConvergesToLocalMin φ S ↔
      (∃ M : ℕ, ∀ m n, M ≤ m → M ≤ n → φ (S m) = φ (S n)) ∧
        (∀ k l, l ≤ k → φ (S k) ≤ φ (S l)) := by
  rfl

end Convergence

/-! ### Permutation-based modular approximation of a submodular function -/

section ModularApprox

/-- Enumeration $\sigma_S : \mathrm{Fin}\,|\iota| \simeq \iota$ placing all elements of $S$ before
all elements outside $S$. -/
noncomputable def sspPerm {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Fin (Fintype.card ι) ≃ ι :=
  (exists_equiv_antitone (fun e : ι ↦ if e ∈ S then (1 : ℤ) else 0)).choose

/-- `sspPerm S` orders the indicator of $S$ antitonely. -/
theorem sspPerm_antitone {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Antitone ((fun e : ι ↦ if e ∈ S then (1 : ℤ) else 0) ∘ sspPerm S) :=
  (exists_equiv_antitone (fun e : ι ↦ if e ∈ S then (1 : ℤ) else 0)).choose_spec

/-- The prefix of length $|S|$ along `sspPerm S` equals $S$. -/
theorem exists_chainPrefix_sspPerm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ∃ hk : S.card < Fintype.card ι + 1, chainPrefix (sspPerm S) ⟨S.card, hk⟩ = S := by
  refine chainPrefix_eq_of_gt (sspPerm S) (fun e : ι ↦ if e ∈ S then (1 : ℤ) else 0)
    (sspPerm_antitone S) S fun x hx y hy ↦ ?_
  simp [hx, hy]

/-- Narasimhan–Bilmes modular approximation
$m_S(T) = g(\emptyset) + \sum_{e \in T} x_e^{g, \sigma_S}$ of a submodular function $g$ at $S$. -/
noncomputable def sspModularApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S T : Finset ι) : ℝ :=
  g ∅ + ∑ e ∈ T, greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e

/-- Definitional formula for `sspModularApprox`. -/
theorem sspModularApprox_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S T : Finset ι) :
    sspModularApprox g S T = g ∅ + ∑ e ∈ T, greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e := by
  rfl

/-- Pointwise evaluation of `sspModularApprox`. -/
@[simp]
theorem sspModularApprox_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S T : Finset ι) :
    sspModularApprox g S T = g ∅ + ∑ e ∈ T, greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e := by
  rfl

/-- For any submodular function $g$, its modular approximation $m_S$ is a global lower bound:
$m_S(T) \le g(T)$ for all $T$. -/
theorem sspModularApprox_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S T : Finset ι) :
    sspModularApprox g S T ≤ g T := by
  let g₀ : Finset ι → ℝ := fun U ↦ g U - g ∅
  have hg₀_empty : g₀ ∅ = 0 := sub_self (g ∅)
  have hg₀_sub : TauCeti.IsSubmodular g₀ := by
    rw [TauCeti.isSubmodular_def]
    intro A B
    have hAB := (TauCeti.isSubmodular_def g).mp hg A B
    dsimp only [g₀]
    linarith
  have hmem := greedyVec_mem_extendedPolymatroid hg₀_empty hg₀_sub (sspPerm S)
  rw [mem_extendedPolymatroid_iff] at hmem
  have hle : (∑ e ∈ T, greedyVec g₀ (sspPerm S) e) ≤ g T - g ∅ := hmem T
  rw [sspModularApprox_def]
  linarith

/-- The modular approximation $m_S$ is tight at $S$: $m_S(S) = g(S)$. -/
theorem sspModularApprox_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S : Finset ι) :
    sspModularApprox g S S = g S := by
  obtain ⟨hk, hpref⟩ := exists_chainPrefix_sspPerm_eq S
  have hsum : ∑ e ∈ S, greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e = g S - g ∅ := by
    calc
      ∑ e ∈ S, greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e
        = ∑ e ∈ chainPrefix (sspPerm S) ⟨S.card, hk⟩,
            greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e := by rw [hpref]
      _ = g (chainPrefix (sspPerm S) ⟨S.card, hk⟩) - g ∅ :=
          sum_greedyVec_chainPrefix_of_map_empty (sub_self (g ∅)) (sspPerm S) ⟨S.card, hk⟩
      _ = g S - g ∅ := by rw [hpref]
  rw [sspModularApprox_def, hsum]
  ring

/-- The modular approximation $m_S$ equals $g(\Omega)$ on the full ground set `Finset.univ`. -/
theorem sspModularApprox_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S : Finset ι) :
    sspModularApprox g S Finset.univ = g Finset.univ := by
  rw [sspModularApprox_def,
    sum_greedyVec_univ_of_map_empty (sub_self (g ∅)) (sspPerm S)]
  ring

/-- Submodularity of $g$ yields an $S$-independent marginal-difference lower bound on
`sspModularApprox g S Finset.univ`. -/
theorem sspModularApprox_ge_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S : Finset ι) :
    g ∅ + ∑ e : ι, (g Finset.univ - g (Finset.univ.erase e)) ≤
      sspModularApprox g S Finset.univ := by
  rw [sspModularApprox_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun e _ ↦ ?_)
  have heP : e ∉ chainPrefix (sspPerm S) ((sspPerm S).symm e).castSucc := by
    simpa only [Equiv.apply_symm_apply] using
      notMem_chainPrefix_castSucc (sspPerm S) ((sspPerm S).symm e)
  have hsub : chainPrefix (sspPerm S) ((sspPerm S).symm e).castSucc ⊆ Finset.univ.erase e :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, heP⟩
  have hdim := hg.marginalReturn_le_of_subset hsub (Finset.notMem_erase e Finset.univ)
  rw [marginalReturn_def, Finset.insert_erase (Finset.mem_univ e)] at hdim
  rwa [greedyVec_sub_const, greedyVec_apply]

end ModularApprox

/-! ### SSP local minima, submodular subproblems, and majorization-minimization dynamics -/

section SSPDynamics

/-- A subset $S$ is an SSP local minimum for minimizing $f - g$ if $S$ minimizes the modular
upper bound $T \mapsto f(T) - m_S(T)$. -/
def IsSSPLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) : Prop :=
  ∀ T : Finset ι, f S - sspModularApprox g S S ≤ f T - sspModularApprox g S T

/-- Definitional equality for `IsSSPLocalMin`. -/
theorem isSSPLocalMin_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) :
    IsSSPLocalMin f g S =
      (∀ T : Finset ι, f S - sspModularApprox g S S ≤ f T - sspModularApprox g S T) := by
  rfl

/-- Characterization of `IsSSPLocalMin`. -/
@[simp]
theorem isSSPLocalMin_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : Finset ι → ℝ} {S : Finset ι} :
    IsSSPLocalMin f g S ↔
      ∀ T : Finset ι, f S - sspModularApprox g S S ≤ f T - sspModularApprox g S T := by
  rfl

/-- Whenever $f$ is submodular, the SSP subproblem $T \mapsto f(T) - m_S(T)$ is submodular. -/
theorem isSubmodular_sub_sspModularApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Finset ι → ℝ} (hf : TauCeti.IsSubmodular f) (g : Finset ι → ℝ) (S : Finset ι) :
    TauCeti.IsSubmodular (fun T ↦ f T - sspModularApprox g S T) := by
  have hmod : TauCeti.IsSubmodular
      (fun T ↦ -g ∅ + ∑ e ∈ T, -greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e) :=
    (TauCeti.isSubmodular_const (-g ∅)).add (TauCeti.isSubmodular_finsetSum _)
  have hsum := hf.add hmod
  convert hsum using 1
  ext T
  simp only [sspModularApprox_apply, Finset.sum_neg_distrib]
  ring

/-- Global minimizer of the SSP subproblem $T \mapsto f(T) - m_S(T)$ over all finite subsets
of $\iota$. -/
noncomputable def sspMinimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) : Finset ι := by
  classical
  exact ((Finset.univ : Finset (Finset ι)).exists_min_image
    (fun T ↦ f T - sspModularApprox g S T) ⟨S, Finset.mem_univ S⟩).choose

/-- `sspMinimizer f g S` minimizes $T \mapsto f(T) - m_S(T)$ over all $T$. -/
theorem sspMinimizer_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S T : Finset ι) :
    f (sspMinimizer f g S) - sspModularApprox g S (sspMinimizer f g S) ≤
      f T - sspModularApprox g S T := by
  classical
  have hmin := ((Finset.univ : Finset (Finset ι)).exists_min_image
    (fun U ↦ f U - sspModularApprox g S U) ⟨S, Finset.mem_univ S⟩).choose_spec
  exact hmin.2 T (Finset.mem_univ T)

/-- One iteration of the Narasimhan–Bilmes SSP: stays at $S$ if `IsSSPLocalMin f g S` already
holds, otherwise updates to a global minimizer of $T \mapsto f(T) - m_S(T)$. -/
noncomputable def sspStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) : Finset ι := by
  classical
  exact if IsSSPLocalMin f g S then S else sspMinimizer f g S

/-- Definitional formula for `sspStep`. -/
theorem sspStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) :
    sspStep f g S =
      @ite (Finset ι) (IsSSPLocalMin f g S) (Classical.propDecidable _)
        S (sspMinimizer f g S) := by
  rfl

/-- At an SSP local minimum $S$, `sspStep f g S = S`. -/
theorem sspStep_of_isSSPLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : Finset ι → ℝ} {S : Finset ι} (hS : IsSSPLocalMin f g S) :
    sspStep f g S = S := by
  classical
  rw [sspStep_def, ite_eq_left hS]

/-- Away from an SSP local minimum, when $g$ is submodular, `sspStep` strictly decreases
$f - g$. -/
theorem sspStep_lt_of_not_isSSPLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) {S : Finset ι}
    (hS : ¬ IsSSPLocalMin f g S) :
    f (sspStep f g S) - g (sspStep f g S) < f S - g S := by
  have hstep : sspStep f g S = sspMinimizer f g S := by
    classical
    rw [sspStep_def, ite_eq_right hS]
  rw [hstep]
  rw [isSSPLocalMin_iff] at hS
  push Not at hS
  rcases hS with ⟨T₀, hT₀⟩
  have hmin : f (sspMinimizer f g S) - sspModularApprox g S (sspMinimizer f g S) ≤
      f T₀ - sspModularApprox g S T₀ := sspMinimizer_le f g S T₀
  have hle : sspModularApprox g S (sspMinimizer f g S) ≤ g (sspMinimizer f g S) :=
    sspModularApprox_le hg S (sspMinimizer f g S)
  have heq : sspModularApprox g S S = g S := sspModularApprox_eq g S
  linarith

/-- Iterated SSP sequence $S_t$ starting from initial subset $S_0$. -/
noncomputable def sspSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) : ℕ → Finset ι
  | 0 => S₀
  | t + 1 => sspStep f g (sspSeq f g S₀ t)

@[simp]
theorem sspSeq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) :
    sspSeq f g S₀ 0 = S₀ := by
  rfl

@[simp]
theorem sspSeq_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) (t : ℕ) :
    sspSeq f g S₀ (t + 1) = sspStep f g (sspSeq f g S₀ t) := by
  rfl

/-- Finite-horizon SSP output $S_K$ at $K = 2^{|\iota|} = |\mathrm{Finset}\,\iota|$. -/
noncomputable def sspOutput {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) : Finset ι :=
  sspSeq f g S₀ (Fintype.card (Finset ι))

/-- Definitional formula for `sspOutput`. -/
theorem sspOutput_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) :
    sspOutput f g S₀ = sspSeq f g S₀ (Fintype.card (Finset ι)) := by
  rfl

private lemma sspSeq_eq_of_isSSPLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) {t : ℕ}
    (ht : IsSSPLocalMin f g (sspSeq f g S₀ t)) :
    ∀ k : ℕ, sspSeq f g S₀ (t + k) = sspSeq f g S₀ t := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, sspSeq_succ, ih, sspStep_of_isSSPLocalMin ht]

private lemma sspSeq_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S₀ : Finset ι) :
    Antitone (fun t ↦ f (sspSeq f g S₀ t) - g (sspSeq f g S₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  by_cases hloc : IsSSPLocalMin f g (sspSeq f g S₀ t)
  · rw [sspSeq_succ, sspStep_of_isSSPLocalMin hloc]
  · exact (sspStep_lt_of_not_isSSPLocalMin f hg hloc).le

/-- The SSP output `sspOutput f g S₀` is always an SSP local minimum of $f - g$ whenever $g$ is
submodular (and in particular whenever both $f$ and $g$ are submodular). -/
theorem isSSPLocalMin_sspOutput {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S₀ : Finset ι) :
    IsSSPLocalMin f g (sspOutput f g S₀) := by
  rw [sspOutput_def]
  let K : ℕ := Fintype.card (Finset ι)
  by_contra hnot
  have hnot_le : ∀ t ≤ K, ¬ IsSSPLocalMin f g (sspSeq f g S₀ t) := fun t ht hloc ↦ by
    have hK := sspSeq_eq_of_isSSPLocalMin f g S₀ hloc (K - t)
    rw [Nat.add_sub_of_le ht] at hK
    exact hnot (hK ▸ hloc)
  have hstrict : ∀ i j : Fin (K + 1), i < j →
      f (sspSeq f g S₀ j.val) - g (sspSeq f g S₀ j.val) <
        f (sspSeq f g S₀ i.val) - g (sspSeq f g S₀ i.val) := by
    have hsucc : ∀ t < K,
        f (sspSeq f g S₀ (t + 1)) - g (sspSeq f g S₀ (t + 1)) <
          f (sspSeq f g S₀ t) - g (sspSeq f g S₀ t) := fun t ht ↦ by
      rw [sspSeq_succ]
      exact sspStep_lt_of_not_isSSPLocalMin f hg (hnot_le t ht.le)
    intro i j hij
    rcases Nat.exists_eq_add_of_lt (Fin.lt_def.mp hij) with ⟨d, hd⟩
    have hj_eq : j.val = i.val + 1 + d := by omega
    have hi_lt : i.val < K := by omega
    calc
      f (sspSeq f g S₀ j.val) - g (sspSeq f g S₀ j.val)
        = f (sspSeq f g S₀ (i.val + 1 + d)) - g (sspSeq f g S₀ (i.val + 1 + d)) := by rw [hj_eq]
      _ ≤ f (sspSeq f g S₀ (i.val + 1)) - g (sspSeq f g S₀ (i.val + 1)) :=
          sspSeq_antitone f hg S₀ (Nat.le_add_right _ d)
      _ < f (sspSeq f g S₀ i.val) - g (sspSeq f g S₀ i.val) := hsucc i.val hi_lt
  have hinj : Function.Injective (fun i : Fin (K + 1) ↦ sspSeq f g S₀ i.val) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hstrict i j hlt).ne (by rw [hij])
    · exact (hstrict j i hgt).ne (by rw [hij])
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hcard
  omega

/-- The SSP sequence $\{S_t\}_{t \in \mathbb{N}}$ converges to a local minimum of $f - g$ in the
sense of `ConvergesToLocalMin` whenever $g$ is submodular. -/
theorem convergesToLocalMin_sspSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S₀ : Finset ι) :
    ConvergesToLocalMin (fun T ↦ f T - g T) (sspSeq f g S₀) := by
  let K : ℕ := Fintype.card (Finset ι)
  have hK : IsSSPLocalMin f g (sspSeq f g S₀ K) := isSSPLocalMin_sspOutput f hg S₀
  refine ⟨⟨K, fun m n hm hn ↦ ?_⟩, fun k l hlk ↦ sspSeq_antitone f hg S₀ hlk⟩
  have hm_eq := sspSeq_eq_of_isSSPLocalMin f g S₀ hK (m - K)
  have hn_eq := sspSeq_eq_of_isSSPLocalMin f g S₀ hK (n - K)
  rw [Nat.add_sub_of_le hm] at hm_eq
  rw [Nat.add_sub_of_le hn] at hn_eq
  rw [hm_eq, hn_eq]

/-- The SSP output does not increase the difference objective $f - g$ relative to the initial
subset $S_0$. -/
theorem sspOutput_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S₀ : Finset ι) :
    f (sspOutput f g S₀) - g (sspOutput f g S₀) ≤ f S₀ - g S₀ := by
  rw [sspOutput_def]
  exact sspSeq_antitone f hg S₀ (Nat.zero_le _)

end SSPDynamics

/-! ### Non-degenerate finite witnesses on `Fin 2` -/

section FiniteWitnesses

private def cardFnFinTwo (S : Finset (Fin 2)) : ℝ := (S.card : ℝ)

private lemma isSubmodular_cardFnFinTwo : TauCeti.IsSubmodular cardFnFinTwo := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  dsimp only [cardFnFinTwo]
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  exact_mod_cast hcard.le

private noncomputable def nonemptyIndFinTwo (S : Finset (Fin 2)) : ℝ :=
  by classical exact if S = ∅ then 0 else 1

private lemma nonemptyIndFinTwo_empty : nonemptyIndFinTwo ∅ = 0 := by
  classical
  simp [nonemptyIndFinTwo]

private lemma nonemptyIndFinTwo_of_nonempty {S : Finset (Fin 2)} (hS : S.Nonempty) :
    nonemptyIndFinTwo S = 1 := by
  classical
  simp [nonemptyIndFinTwo, hS.ne_empty]

private lemma isSubmodular_nonemptyIndFinTwo : TauCeti.IsSubmodular nonemptyIndFinTwo := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  by_cases hA : A = ∅
  · subst hA; simp [nonemptyIndFinTwo_empty]
  · by_cases hB : B = ∅
    · subst hB; simp [nonemptyIndFinTwo_empty]
    · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA
      have hB_ne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
      have hAB_ne : (A ∪ B).Nonempty := hA_ne.mono Finset.subset_union_left
      rw [nonemptyIndFinTwo_of_nonempty hAB_ne, nonemptyIndFinTwo_of_nonempty hA_ne,
        nonemptyIndFinTwo_of_nonempty hB_ne]
      by_cases hInt : (A ∩ B).Nonempty
      · rw [nonemptyIndFinTwo_of_nonempty hInt]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hInt, nonemptyIndFinTwo_empty]
        norm_num

private lemma finTwo_subset_cases (T : Finset (Fin 2)) :
    T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
  · right; right; right
    ext x; fin_cases x <;> simp [h0, h1]
  · right; left
    ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left
    ext x; fin_cases x <;> simp [h0, h1]
  · left
    ext x; fin_cases x <;> simp [h0, h1]

/-- Non-degenerate finite witness on `Fin 2`: for two non-constant submodular set functions
$f, g : \mathrm{Finset}\,(\mathrm{Fin}\,2) \to \mathbb{R}$, there exists a nontrivial proper
subset $S \subsetneq \{0, 1\}$ ($S \ne \emptyset$, $S \ne \mathrm{univ}$) that is an SSP local
minimum of $f - g$. -/
theorem exists_isSSPLocalMin_diff_submodular_fin_two :
    ∃ (f g : Finset (Fin 2) → ℝ) (S : Finset (Fin 2)),
      TauCeti.IsSubmodular f ∧ TauCeti.IsSubmodular g ∧
        f ∅ ≠ f Finset.univ ∧ g ∅ ≠ g Finset.univ ∧
        S ≠ ∅ ∧ S ≠ Finset.univ ∧ IsSSPLocalMin f g S := by
  refine ⟨cardFnFinTwo, nonemptyIndFinTwo, {0},
    isSubmodular_cardFnFinTwo, isSubmodular_nonemptyIndFinTwo, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cardFnFinTwo]
  · rw [nonemptyIndFinTwo_empty, nonemptyIndFinTwo_of_nonempty Finset.univ_nonempty]
    norm_num
  · exact (Finset.singleton_nonempty 0).ne_empty
  · intro huniv
    have hmem : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := huniv ▸ Finset.mem_univ (1 : Fin 2)
    simp at hmem
  · rw [isSSPLocalMin_iff]
    have hS_val : cardFnFinTwo {0} - sspModularApprox nonemptyIndFinTwo {0} {0} = 0 := by
      rw [sspModularApprox_eq, cardFnFinTwo, Finset.card_singleton,
        nonemptyIndFinTwo_of_nonempty (Finset.singleton_nonempty 0)]
      norm_num
    have hx0 : greedyVec nonemptyIndFinTwo (sspPerm ({0} : Finset (Fin 2))) 0 = 1 := by
      have heq := sspModularApprox_eq nonemptyIndFinTwo ({0} : Finset (Fin 2))
      rw [sspModularApprox_apply, Finset.sum_singleton, greedyVec_sub_const,
        nonemptyIndFinTwo_empty, nonemptyIndFinTwo_of_nonempty (Finset.singleton_nonempty 0)] at heq
      linarith
    have hx1 : greedyVec nonemptyIndFinTwo (sspPerm ({0} : Finset (Fin 2))) 1 = 0 := by
      have huniv := sspModularApprox_univ nonemptyIndFinTwo ({0} : Finset (Fin 2))
      rw [sspModularApprox_apply, Fin.sum_univ_two, greedyVec_sub_const, hx0,
        nonemptyIndFinTwo_empty, nonemptyIndFinTwo_of_nonempty Finset.univ_nonempty] at huniv
      linarith
    intro T
    rw [hS_val]
    rcases finTwo_subset_cases T with rfl | rfl | rfl | rfl
    · simp [cardFnFinTwo, nonemptyIndFinTwo_empty]
    · linarith [hS_val]
    · simp [cardFnFinTwo, nonemptyIndFinTwo_empty, hx1]
    · rw [sspModularApprox_univ, cardFnFinTwo, Finset.card_fin,
        nonemptyIndFinTwo_of_nonempty Finset.univ_nonempty]
      norm_num

/-- Non-degenerate strict-descent witness on `Fin 2`: there exist non-constant submodular
functions $f, g : \mathrm{Finset}\,(\mathrm{Fin}\,2) \to \mathbb{R}$ and a subset $S$ that is
not an SSP local minimum, so `sspStep f g S ≠ S` and `sspStep` strictly decreases $f - g$. -/
theorem exists_sspStep_strict_decrease_fin_two :
    ∃ (f g : Finset (Fin 2) → ℝ) (S : Finset (Fin 2)),
      TauCeti.IsSubmodular f ∧ TauCeti.IsSubmodular g ∧
        ¬ IsSSPLocalMin f g S ∧
        sspStep f g S ≠ S ∧
        f (sspStep f g S) - g (sspStep f g S) < f S - g S := by
  have hnot : ¬ IsSSPLocalMin cardFnFinTwo nonemptyIndFinTwo Finset.univ := by
    intro hloc
    have h0 := (isSSPLocalMin_iff.mp hloc) ∅
    rw [sspModularApprox_univ, sspModularApprox_apply] at h0
    simp only [cardFnFinTwo, Finset.card_fin, Nat.cast_ofNat, Finset.card_empty, Nat.cast_zero,
      Finset.sum_empty, add_zero, nonemptyIndFinTwo_empty,
      nonemptyIndFinTwo_of_nonempty Finset.univ_nonempty] at h0
    linarith
  have hlt := sspStep_lt_of_not_isSSPLocalMin cardFnFinTwo isSubmodular_nonemptyIndFinTwo hnot
  refine ⟨cardFnFinTwo, nonemptyIndFinTwo, Finset.univ,
    isSubmodular_cardFnFinTwo, isSubmodular_nonemptyIndFinTwo, hnot, ?_, hlt⟩
  intro heq
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end FiniteWitnesses

end Optimization.Combinatorial
