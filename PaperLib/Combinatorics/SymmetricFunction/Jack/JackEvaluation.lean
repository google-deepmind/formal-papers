/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackLaurent
public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackSymmetrize
public import PaperLib.Combinatorics.SymmetricFunction.Jack.ThomaBase
public import PaperLib.Combinatorics.SymmetricFunction.JackPlancherel.Hooks
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Young.HookLength.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal Evaluation and Plancherel Specialization of Symmetric Jack Polynomials

Exact principal evaluation $P_\lambda(1^N; \theta)$ and Plancherel specialization
$P_\lambda(\mathrm{Planch}(t/\theta); \theta)$ for symmetric Jack polynomials over $\mathbb{R}$
($\theta > 0$) via Knop–Sahi recursion on nonsymmetric Jack polynomials.

## Main declarations
- `TauCeti.jackArm`, `TauCeti.jackLeg`, `TauCeti.jackLowerHook`, `TauCeti.jackUpperHook`,
  `TauCeti.jackHookRatio`, `TauCeti.jackContentProd` (with strict positivity and vanishing)
- `TauCeti.eval_one_nonsymmJack_eq_prod`, `TauCeti.eval_one_jackPoly_eq_prod`,
  `TauCeti.eval_one_jackPolyPart_eq_prod`, `TauCeti.eval_one_jackPolyPart_ne_zero_iff`
- `TauCeti.SymmetricFunction.thomaSpec_plancherel_stableJackP`,
  `TauCeti.SymmetricFunction.thomaSpec_plancherel_stableJackP_pos`
-/

public section
namespace TauCeti
open DirectSum Finset MvPolynomial

/-! ### 1. Young Diagram Arms, Legs, Jack Hooks, and Content Products -/
section JackHooks

/-- Arm length $a_\lambda(s) = \lambda_i - j - 1$ (0-indexed) of $s = (i, j)$ in $\lambda$. -/
@[expose] def jackArm {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) : ℕ :=
  (YoungDiagram.ofPartition lam).armLength s

/-- Definitional expansion of `TauCeti.jackArm`. -/
theorem jackArm_def {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackArm lam s = (YoungDiagram.ofPartition lam).armLength s := rfl

@[simp, grind =] theorem jackArm_apply {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackArm lam s = (YoungDiagram.ofPartition lam).rowLen s.1 - s.2 - 1 :=
  (YoungDiagram.ofPartition lam).armLength_def s

/-- Leg length $l_\lambda(s) = \lambda'_j - i - 1$ (0-indexed) of $s = (i, j)$ in $\lambda$. -/
@[expose] def jackLeg {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) : ℕ :=
  (YoungDiagram.ofPartition lam).legLength s

/-- Definitional expansion of `TauCeti.jackLeg`. -/
theorem jackLeg_def {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackLeg lam s = (YoungDiagram.ofPartition lam).legLength s := rfl

@[simp, grind =] theorem jackLeg_apply {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackLeg lam s = (YoungDiagram.ofPartition lam).colLen s.2 - s.1 - 1 :=
  (YoungDiagram.ofPartition lam).legLength_def s

/-- Leg length via the conjugate partition $\lambda'$: $l_\lambda(i, j) = \lambda'_j - i - 1$. -/
theorem jackLeg_eq_conjugate_rowLen {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackLeg lam s = (YoungDiagram.ofPartition lam.conjugate).rowLen s.2 - s.1 - 1 := by
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose, jackLeg_apply]

/-- Lower Jack hook $h_*^\lambda(s; \theta) = a_\lambda(s) + \theta l_\lambda(s) + \theta$,
the specialization $(u, v) = (\theta, 1)$ of `PaperLib.YoungDiagram.lowerHookLength`. -/
@[expose] def jackLowerHook (θ : ℝ) {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) : ℝ :=
  PaperLib.YoungDiagram.lowerHookLength θ 1 (YoungDiagram.ofPartition lam) s

/-- Specialization identity relating `TauCeti.jackLowerHook` to
`PaperLib.YoungDiagram.lowerHookLength`. -/
theorem jackLowerHook_eq_lowerHookLength (θ : ℝ) {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackLowerHook θ lam s =
      PaperLib.YoungDiagram.lowerHookLength θ 1 (YoungDiagram.ofPartition lam) s := rfl

/-- Definitional expansion of `TauCeti.jackLowerHook`. -/
theorem jackLowerHook_def (θ : ℝ) {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackLowerHook θ lam s = (jackArm lam s : ℝ) + θ * (jackLeg lam s : ℝ) + θ := by
  rw [jackLowerHook_eq_lowerHookLength, PaperLib.YoungDiagram.lowerHookLength_def, jackArm_def,
    jackLeg_def]
  push_cast
  ring

@[simp, grind =] theorem jackLowerHook_apply (θ : ℝ) {n : ℕ} (lam : n.Partition)
    (s : ℕ × ℕ) :
    jackLowerHook θ lam s = (jackArm lam s : ℝ) + θ * (jackLeg lam s : ℝ) + θ :=
  jackLowerHook_def θ lam s

/-- Upper Jack hook $h^*_\lambda(s; \theta) = a_\lambda(s) + \theta l_\lambda(s) + 1$,
the specialization $(u, v) = (\theta, 1)$ of `PaperLib.YoungDiagram.upperHookLength`. -/
@[expose] def jackUpperHook (θ : ℝ) {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) : ℝ :=
  PaperLib.YoungDiagram.upperHookLength θ 1 (YoungDiagram.ofPartition lam) s

/-- Specialization identity relating `TauCeti.jackUpperHook` to
`PaperLib.YoungDiagram.upperHookLength`. -/
theorem jackUpperHook_eq_upperHookLength (θ : ℝ) {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackUpperHook θ lam s =
      PaperLib.YoungDiagram.upperHookLength θ 1 (YoungDiagram.ofPartition lam) s := rfl

/-- Definitional expansion of `TauCeti.jackUpperHook`. -/
theorem jackUpperHook_def (θ : ℝ) {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    jackUpperHook θ lam s = (jackArm lam s : ℝ) + θ * (jackLeg lam s : ℝ) + 1 := by
  rw [jackUpperHook_eq_upperHookLength, PaperLib.YoungDiagram.upperHookLength_def, jackArm_def,
    jackLeg_def]
  push_cast
  ring

@[simp, grind =] theorem jackUpperHook_apply (θ : ℝ) {n : ℕ} (lam : n.Partition)
    (s : ℕ × ℕ) :
    jackUpperHook θ lam s = (jackArm lam s : ℝ) + θ * (jackLeg lam s : ℝ) + 1 :=
  jackUpperHook_def θ lam s

/-- Coordinate formula for `TauCeti.jackLowerHook` on $s \in \lambda$ via $\lambda, \lambda'$. -/
theorem jackLowerHook_eq_rowLen_sub {θ : ℝ} {n : ℕ} (lam : n.Partition) {s : ℕ × ℕ}
    (hs : s ∈ (YoungDiagram.ofPartition lam).cells) :
    jackLowerHook θ lam s = (((YoungDiagram.ofPartition lam).rowLen s.1 : ℝ) - (s.2 : ℝ) - 1) +
      θ * (((YoungDiagram.ofPartition lam.conjugate).rowLen s.2 : ℝ) - (s.1 : ℝ)) := by
  rw [jackLowerHook_eq_lowerHookLength,
    PaperLib.YoungDiagram.lowerHookLength_of_mem θ 1 ((YoungDiagram.mem_cells s).mp hs),
    YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
  ring

/-- Coordinate formula for `TauCeti.jackUpperHook` on $s \in \lambda$ via $\lambda, \lambda'$. -/
theorem jackUpperHook_eq_rowLen_sub {θ : ℝ} {n : ℕ} (lam : n.Partition) {s : ℕ × ℕ}
    (hs : s ∈ (YoungDiagram.ofPartition lam).cells) :
    jackUpperHook θ lam s = (((YoungDiagram.ofPartition lam).rowLen s.1 : ℝ) - (s.2 : ℝ)) +
      θ * (((YoungDiagram.ofPartition lam.conjugate).rowLen s.2 : ℝ) - (s.1 : ℝ) - 1) := by
  rw [jackUpperHook_eq_upperHookLength,
    PaperLib.YoungDiagram.upperHookLength_of_mem θ 1 ((YoungDiagram.mem_cells s).mp hs),
    YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
  ring

/-- Strict positivity of `TauCeti.jackLowerHook` when $\theta > 0$. -/
theorem jackLowerHook_pos {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) (s : ℕ × ℕ) :
    0 < jackLowerHook θ lam s :=
  PaperLib.YoungDiagram.lowerHookLength_pos hθ zero_le_one (YoungDiagram.ofPartition lam) s

/-- Strict positivity of `TauCeti.jackUpperHook` when $\theta \ge 0$. -/
theorem jackUpperHook_pos {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ} (lam : n.Partition)
    (s : ℕ × ℕ) : 0 < jackUpperHook θ lam s :=
  PaperLib.YoungDiagram.upperHookLength_pos hθ zero_lt_one (YoungDiagram.ofPartition lam) s

/-- The **Jack hook ratio** (`j_lambda`):
$j_\lambda(\theta) = \prod_{s \in \lambda} h^*_\lambda(s; \theta) / h_*^\lambda(s; \theta)$. -/
@[expose] noncomputable def jackHookRatio (θ : ℝ) {n : ℕ} (lam : n.Partition) : ℝ :=
  ∏ s ∈ (YoungDiagram.ofPartition lam).cells, jackUpperHook θ lam s / jackLowerHook θ lam s

/-- Definitional expansion of `TauCeti.jackHookRatio`. -/
theorem jackHookRatio_def (θ : ℝ) {n : ℕ} (lam : n.Partition) :
    jackHookRatio θ lam = ∏ s ∈ (YoungDiagram.ofPartition lam).cells,
      jackUpperHook θ lam s / jackLowerHook θ lam s := rfl

@[simp, grind =] theorem jackHookRatio_bot (θ : ℝ) (lam : (0 : ℕ).Partition) :
    jackHookRatio θ lam = 1 := by
  rw [jackHookRatio_def, Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition lam),
    Finset.prod_empty]

/-- Strict positivity of `TauCeti.jackHookRatio` when $\theta > 0$. -/
theorem jackHookRatio_pos {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    0 < jackHookRatio θ lam :=
  Finset.prod_pos fun s _ ↦ div_pos (jackUpperHook_pos hθ.le lam s) (jackLowerHook_pos hθ lam s)

/-- **Jack content product** $\prod_{(i, j) \in \lambda} (N\theta + j - \theta i)$ (0-indexed). -/
@[expose] noncomputable def jackContentProd (N : ℕ) (θ : ℝ) {n : ℕ}
    (lam : n.Partition) : ℝ :=
  ∏ s ∈ (YoungDiagram.ofPartition lam).cells, ((N : ℝ) * θ + (s.2 : ℝ) - θ * (s.1 : ℝ))

/-- Definitional expansion of `TauCeti.jackContentProd`. -/
theorem jackContentProd_def (N : ℕ) (θ : ℝ) {n : ℕ} (lam : n.Partition) :
    jackContentProd N θ lam = ∏ s ∈ (YoungDiagram.ofPartition lam).cells,
      ((N : ℝ) * θ + (s.2 : ℝ) - θ * (s.1 : ℝ)) := rfl

@[simp, grind =] theorem jackContentProd_bot (N : ℕ) (θ : ℝ) (lam : (0 : ℕ).Partition) :
    jackContentProd N θ lam = 1 := by
  rw [jackContentProd_def, Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition lam),
    Finset.prod_empty]

/-- Strict positivity of `TauCeti.jackContentProd` when $\ell(\lambda) \le N$ and $\theta > 0$. -/
theorem jackContentProd_pos {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {n : ℕ} {lam : n.Partition}
    (hcard : lam.parts.card ≤ N) : 0 < jackContentProd N θ lam := by
  refine Finset.prod_pos fun s hs ↦ ?_
  have hi : s.1 < lam.parts.card := by
    rw [← YoungDiagram.colLen_zero_ofPartition lam]
    exact YoungDiagram.lt_colLen_zero_of_mem ((YoungDiagram.mem_cells s).mp hs)
  have hiN : (s.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast lt_of_lt_of_le hi hcard
  nlinarith [Nat.cast_nonneg (α := ℝ) s.2]

/-- Vanishing of `TauCeti.jackContentProd` when $\ell(\lambda) > N$. -/
theorem jackContentProd_eq_zero_of_lt {N : ℕ} (θ : ℝ) {n : ℕ} {lam : n.Partition}
    (hlt : N < lam.parts.card) : jackContentProd N θ lam = 0 := by
  have hmem : (N, 0) ∈ (YoungDiagram.ofPartition lam).cells := by
    rwa [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.colLen_zero_ofPartition]
  exact Finset.prod_eq_zero hmem (by dsimp; rw [Nat.cast_zero, add_zero]; ring)

end JackHooks

/-! ### 2. Knop–Sahi Principal Evaluation of Nonsymmetric and Symmetric Jack Polynomials -/
section PrincipalEvaluation

/-- Cells $(i, j) \in \mathrm{Fin}\, N \times \mathbb{N}$ with $j < \eta_i$ of $\eta$. -/
@[expose] def compCells {N : ℕ} (η : Fin N → ℕ) : Finset (Fin N × ℕ) :=
  (univ : Finset (Fin N)).biUnion fun i ↦ (Finset.range (η i)).image fun j ↦ (i, j)

@[simp, grind =] theorem mem_compCells_iff {N : ℕ} {η : Fin N → ℕ} {s : Fin N × ℕ} :
    s ∈ compCells η ↔ s.2 < η s.1 := by rcases s with ⟨i, j⟩; simp [compCells]

/-- Arm length $a_\eta(i, j) = \eta_i - j - 1$ in the composition diagram of $\eta$. -/
@[expose] def compArm {N : ℕ} (η : Fin N → ℕ) (s : Fin N × ℕ) : ℕ := η s.1 - s.2 - 1

/-- Leg length $l_\eta(i, j) = \#\{r < i : j \le \eta_r < \eta_i\} +
\#\{r > i : j < \eta_r \le \eta_i\}$ in the Knop–Sahi composition diagram of $\eta$. -/
@[expose] def compLeg {N : ℕ} (η : Fin N → ℕ) (s : Fin N × ℕ) : ℕ :=
  #{r : Fin N | r < s.1 ∧ s.2 ≤ η r ∧ η r < η s.1} +
    #{r : Fin N | s.1 < r ∧ s.2 < η r ∧ η r ≤ η s.1}

/-- Co-leg rank $l'_\eta(i) = \#\{r < i : \eta_i \le \eta_r\} + \#\{r > i : \eta_i < \eta_r\}$. -/
@[expose] def compColeg {N : ℕ} (η : Fin N → ℕ) (i : Fin N) : ℕ :=
  #{r : Fin N | r < i ∧ η i ≤ η r} + #{r : Fin N | i < r ∧ η i < η r}

private def compLegSet {N : ℕ} (η : Fin N → ℕ) (s : Fin N × ℕ) : Finset (Fin N) :=
  univ.filter fun r ↦
    (r < s.1 ∧ s.2 ≤ η r ∧ η r < η s.1) ∨ (s.1 < r ∧ s.2 < η r ∧ η r ≤ η s.1)

private lemma compLeg_eq_card_compLegSet {N : ℕ} (η : Fin N → ℕ) (s : Fin N × ℕ) :
    compLeg η s = (compLegSet η s).card := by
  dsimp only [compLeg, compLegSet]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1)]; congr 1; ext; simp

private def compColegSet {N : ℕ} (η : Fin N → ℕ) (i : Fin N) : Finset (Fin N) :=
  univ.filter fun r ↦ (r < i ∧ η i ≤ η r) ∨ (i < r ∧ η i < η r)

private lemma compColeg_eq_card_compColegSet {N : ℕ} (η : Fin N → ℕ) (i : Fin N) :
    compColeg η i = (compColegSet η i).card := by
  dsimp only [compColeg, compColegSet]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1)]; congr 1; ext; simp

/-- Closed-form Knop–Sahi product for $E_\eta(1^N; \theta)$. -/
@[expose] noncomputable def nonsymmJackEvalProd (N : ℕ) (θ : ℝ) (η : Fin N → ℕ) : ℝ :=
  ∏ s ∈ compCells η, (((s.2 : ℝ) + 1) + θ * ((N - compColeg η s.1 : ℕ) : ℝ)) /
    (((compArm η s : ℝ) + 1) + θ * ((compLeg η s : ℝ) + 1))

/-- Definitional expansion of `TauCeti.nonsymmJackEvalProd`. -/
theorem nonsymmJackEvalProd_def (N : ℕ) (θ : ℝ) (η : Fin N → ℕ) :
    nonsymmJackEvalProd N θ η = ∏ s ∈ compCells η,
      (((s.2 : ℝ) + 1) + θ * ((N - compColeg η s.1 : ℕ) : ℝ)) /
        (((compArm η s : ℝ) + 1) + θ * ((compLeg η s : ℝ) + 1)) := rfl

@[simp, grind =] theorem nonsymmJackEvalProd_zero (N : ℕ) (θ : ℝ) :
    nonsymmJackEvalProd N θ 0 = 1 := by
  rw [nonsymmJackEvalProd_def, show compCells (0 : Fin N → ℕ) = ∅ by ext; simp,
    Finset.prod_empty]

private lemma cherednikEigenvalue_eq_sub_compColeg {N : ℕ} (θ : ℝ) (η : Fin N → ℕ)
    (i : Fin N) : cherednikEigenvalue θ η i = (η i : ℝ) - θ * (compColeg η i : ℝ) := by
  rw [cherednikEigenvalue_apply]; rfl

/-- Strict positivity of `TauCeti.nonsymmJackEvalProd` for $\theta \ge 0$. -/
theorem nonsymmJackEvalProd_pos {N : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (η : Fin N → ℕ) :
    0 < nonsymmJackEvalProd N θ η :=
  Finset.prod_pos fun s _ ↦ div_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) s.2,
          mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) (N - compColeg η s.1))])
    (by linarith [Nat.cast_nonneg (α := ℝ) (compArm η s),
          mul_nonneg hθ (show (0 : ℝ) ≤ (compLeg η s : ℝ) + 1 by positivity)])

/-- Evaluating `knopSahiPhi N f` at $(1, \dots, 1)$ leaves the value unchanged. -/
@[grind =] theorem eval_one_knopSahiPhi {N : ℕ} [NeZero N] (f : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (knopSahiPhi N f) =
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) f := by
  rw [knopSahiPhi_apply, eval_mul, eval_X, one_mul, eval_rename]; rfl

/-- Evaluating `adjSwap i hi f` at $(1, \dots, 1)$ leaves the value unchanged. -/
@[grind =] theorem eval_one_adjSwap {N : ℕ} (i : Fin N) (hi : i.val + 1 < N)
    (f : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (adjSwap i hi f) =
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) f := by
  rw [adjSwap_apply, swapVar_apply, eval_rename]; rfl

private noncomputable def compRowProd {N : ℕ} (θ : ℝ) (η : Fin N → ℕ) (i : Fin N) : ℝ :=
  ∏ j ∈ Finset.range (η i), (((j : ℝ) + 1) + θ * ((N - compColeg η i : ℕ) : ℝ)) /
    (((compArm η (i, j) : ℝ) + 1) + θ * ((compLeg η (i, j) : ℝ) + 1))

private lemma prod_compCells_eq {N : ℕ} (η : Fin N → ℕ) (f : Fin N × ℕ → ℝ) :
    ∏ s ∈ compCells η, f s = ∏ i : Fin N, ∏ j ∈ Finset.range (η i), f (i, j) := by
  rw [compCells, Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_image fun _ _ _ _ h ↦ by simpa using h
  · intro a _ b _ hab; refine Finset.disjoint_left.mpr fun s hsa hsb ↦ ?_
    simp only [Finset.mem_image] at hsa hsb
    obtain ⟨_, _, rfl⟩ := hsa; obtain ⟨_, _, h2⟩ := hsb
    exact hab (congrArg Prod.fst h2).symm

private lemma nonsymmJackEvalProd_eq_prod_rows {N : ℕ} (θ : ℝ) (η : Fin N → ℕ) :
    nonsymmJackEvalProd N θ η = ∏ i : Fin N, compRowProd θ η i := prod_compCells_eq η _

private lemma fin_sub_one_val_of_pos {N : ℕ} [NeZero N] {k : Fin N} (hk : 0 < k.val) :
    (k - 1).val = k.val - 1 := by
  have h1 : (1 : Fin N).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hk k.isLt)
  rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [h1]; omega)), h1]

private lemma fin_add_one_val_of_lt_last {N : ℕ} [NeZero N] {k : Fin N} (hk : k.val + 1 < N) :
    (k + 1).val = k.val + 1 := by
  have h1 : 1 < N := by omega
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk]

private lemma fin_last_add_one {N : ℕ} [NeZero N] :
    (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ : Fin N) + 1 = 0 := by
  ext; rcases eq_or_ne N 1 with rfl | hN; · simp
  rw [Fin.val_add, Fin.val_zero, Fin.val_one',
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (NeZero.pos N) hN.symm)]
  change (N - 1 + 1) % N = 0; rw [Nat.sub_add_cancel (NeZero.pos N), Nat.mod_self]

private lemma fin_zero_sub_one {N : ℕ} [NeZero N] :
    (0 : Fin N) - 1 = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ :=
  (eq_sub_iff_add_eq.mpr fin_last_add_one).symm

private lemma compLeg_knopSahiComp_lt {N : ℕ} [NeZero N] (η : Fin N → ℕ)
    {i : Fin N} (hi : i.val + 1 < N) (j : ℕ) :
    compLeg (knopSahiComp η) (i, j) = compLeg η (i + 1, j) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  have hil : i < last := Fin.lt_def.mpr (by change i.val < N - 1; omega)
  have hi_val : knopSahiComp η i = η (i + 1) := knopSahiComp_of_ne_last η hil.ne
  have hi1_val : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt_last hi
  rw [compLeg_eq_card_compLegSet, compLeg_eq_card_compLegSet]
  refine Finset.card_bij (fun r _ ↦ r + 1) (fun r hr ↦ ?_)
    (fun _ _ _ _ hab ↦ add_right_cancel hab) (fun t ht ↦ ⟨t - 1, ?_, sub_add_cancel t 1⟩)
  · simp only [compLegSet, mem_filter, mem_univ, true_and, hi_val] at hr ⊢
    by_cases hrlast : r = last
    · subst hrlast; rw [fin_last_add_one]
      rcases hr with ⟨hli, _, _⟩ | ⟨_, hjlt, hle⟩
      · exact absurd hli (not_lt_of_gt hil)
      · rw [knopSahiComp_last] at hjlt hle
        exact Or.inl
          ⟨Fin.lt_def.mpr (by rw [hi1_val]; exact Nat.succ_pos _), by omega, by omega⟩
    · have hr1_val : (r + 1).val = r.val + 1 := fin_add_one_val_of_lt_last
        (by have := r.isLt; have : r.val ≠ N - 1 := fun h ↦ hrlast (Fin.ext h); omega)
      rw [knopSahiComp_of_ne_last η hrlast] at hr; exact hr.imp (fun ⟨hri, h2⟩ ↦
          ⟨Fin.lt_def.mpr (by rw [hr1_val, hi1_val]; exact Nat.succ_lt_succ hri), h2⟩)
        fun ⟨hir, h2⟩ ↦
          ⟨Fin.lt_def.mpr (by rw [hi1_val, hr1_val]; exact Nat.succ_lt_succ hir), h2⟩
  · simp only [compLegSet, mem_filter, mem_univ, true_and, hi_val] at ht ⊢
    by_cases ht0 : t = 0
    · subst ht0; rw [fin_zero_sub_one]
      rcases ht with ⟨_, h1, h2⟩ | ⟨hi10, _, _⟩
      · rw [knopSahiComp_last]; exact Or.inr ⟨hil, by omega, by omega⟩
      · exact absurd hi10 (Fin.not_lt_zero _)
    · have htpos : 0 < t.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ht0)
      have ht1_val : (t - 1).val = t.val - 1 := fin_sub_one_val_of_pos htpos
      have ht1_ne : t - 1 ≠ last := Fin.ne_of_val_ne (by
        rw [ht1_val]; change t.val - 1 ≠ N - 1; have := t.isLt; omega)
      rw [knopSahiComp_of_ne_last η ht1_ne, sub_add_cancel]; exact ht.imp
        (fun ⟨hti, h2⟩ ↦ ⟨Fin.lt_def.mpr (by
          have h := Fin.lt_def.mp hti; rw [hi1_val] at h; rw [ht1_val]; omega), h2⟩)
        fun ⟨hit, h2⟩ ↦ ⟨Fin.lt_def.mpr (by
          have h := Fin.lt_def.mp hit; rw [hi1_val] at h; rw [ht1_val]; omega), h2⟩

private lemma compColeg_knopSahiComp_lt {N : ℕ} [NeZero N] (η : Fin N → ℕ)
    {i : Fin N} (hi : i.val + 1 < N) : compColeg (knopSahiComp η) i = compColeg η (i + 1) := by
  have heig := cherednikEigenvalue_knopSahi_lt (1 : ℝ) η i hi
  have hi1_eq : (⟨i.val + 1, hi⟩ : Fin N) = i + 1 := Fin.ext (fin_add_one_val_of_lt_last hi).symm
  have hilast : i ≠ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ :=
    Fin.ne_of_val_ne (by change i.val ≠ N - 1; omega)
  rw [hi1_eq, cherednikEigenvalue_eq_sub_compColeg, cherednikEigenvalue_eq_sub_compColeg,
    knopSahiComp_of_ne_last η hilast, one_mul, one_mul] at heig
  exact Nat.cast_injective (R := ℝ) (by linarith)

private lemma compColeg_knopSahiComp_last {N : ℕ} [NeZero N] (η : Fin N → ℕ) :
    compColeg (knopSahiComp η) ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ =
      compColeg η 0 := by
  have heig := cherednikEigenvalue_knopSahi_last (1 : ℝ) η
  rw [cherednikEigenvalue_eq_sub_compColeg, cherednikEigenvalue_eq_sub_compColeg,
    knopSahiComp_last, one_mul, one_mul, Nat.cast_add, Nat.cast_one] at heig
  exact Nat.cast_injective (R := ℝ) (by linarith)

private lemma compLeg_knopSahiComp_last_succ {N : ℕ} [NeZero N] (η : Fin N → ℕ) (j : ℕ) :
    compLeg (knopSahiComp η) (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩, j + 1) =
      compLeg η (0, j) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  rw [compLeg_eq_card_compLegSet, compLeg_eq_card_compLegSet]
  refine Finset.card_bij (fun r _ ↦ r + 1) (fun r hr ↦ ?_)
    (fun _ _ _ _ hab ↦ add_right_cancel hab) (fun t ht ↦ ⟨t - 1, ?_, sub_add_cancel t 1⟩)
  · simp only [compLegSet, mem_filter, mem_univ, true_and, knopSahiComp_last,
      Fin.not_lt_zero, false_and, false_or] at hr ⊢
    rcases hr with ⟨hr1, h2⟩ | ⟨hlr, _⟩
    · have hr_lt : r.val + 1 < N := by have := r.isLt; have : r.val < N - 1 := hr1; omega
      rw [knopSahiComp_of_ne_last η hr1.ne] at h2
      exact ⟨Fin.lt_def.mpr (by rw [fin_add_one_val_of_lt_last hr_lt]; exact Nat.succ_pos _),
        by omega, by omega⟩
    · exact absurd hlr (not_lt.mpr (Fin.le_def.mpr (by change r.val ≤ N - 1; omega)))
  · simp only [compLegSet, mem_filter, mem_univ, true_and, knopSahiComp_last,
      Fin.not_lt_zero, false_and, false_or] at ht ⊢
    have ht1_lt : t - 1 < last := Fin.lt_def.mpr (by
      rw [fin_sub_one_val_of_pos ht.1]; change t.val - 1 < N - 1; have := t.isLt; omega)
    rw [knopSahiComp_of_ne_last η ht1_lt.ne, sub_add_cancel]
    exact Or.inl ⟨ht1_lt, by omega, by omega⟩

private lemma compLeg_knopSahiComp_last_zero {N : ℕ} [NeZero N] (η : Fin N → ℕ) :
    compLeg (knopSahiComp η) (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩, 0) + 1 =
      N - compColeg η 0 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  have hlast_val : knopSahiComp η last = η 0 + 1 := knopSahiComp_last η
  rw [compLeg_eq_card_compLegSet, compColeg_eq_card_compColegSet]
  have hcard : (compLegSet (knopSahiComp η) (last, 0)).card =
      #{t : Fin N | 0 < t ∧ η t ≤ η 0} := by
    refine Finset.card_bij (fun r _ ↦ r + 1) (fun r hr ↦ ?_)
      (fun _ _ _ _ hab ↦ add_right_cancel hab) (fun t ht ↦ ⟨t - 1, ?_, sub_add_cancel t 1⟩)
    · simp only [compLegSet, mem_filter, mem_univ, true_and, hlast_val, Nat.zero_le] at hr ⊢
      rcases hr with ⟨hr1, h2⟩ | ⟨hlr, _⟩
      · have hr_lt : r.val + 1 < N := by have := r.isLt; have : r.val < N - 1 := hr1; omega
        rw [knopSahiComp_of_ne_last η hr1.ne] at h2
        exact ⟨Fin.lt_def.mpr (by rw [fin_add_one_val_of_lt_last hr_lt]; exact Nat.succ_pos _),
          by omega⟩
      · exact absurd hlr (not_lt.mpr (Fin.le_def.mpr (by change r.val ≤ N - 1; omega)))
    · simp only [compLegSet, mem_filter, mem_univ, true_and, hlast_val, Nat.zero_le] at ht ⊢
      have ht1_lt : t - 1 < last := Fin.lt_def.mpr (by
        rw [fin_sub_one_val_of_pos ht.1]; change t.val - 1 < N - 1; have := t.isLt; omega)
      rw [knopSahiComp_of_ne_last η ht1_lt.ne, sub_add_cancel]; exact Or.inl ⟨ht1_lt, by omega⟩
  rw [hcard, show compColegSet η 0 = univ.filter (fun t : Fin N ↦ 0 < t ∧ η 0 < η t) by
    ext; simp [compColegSet]]
  have hsum := congrArg Finset.card (show univ.erase (0 : Fin N) =
      (univ.filter fun t : Fin N ↦ 0 < t ∧ η t ≤ η 0) ∪
        (univ.filter fun t : Fin N ↦ 0 < t ∧ η 0 < η t) by
    ext t; simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
    exact ⟨fun ht0 ↦ have hpos := Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne ht0))
        (le_or_gt (η t) (η 0)).imp (And.intro hpos) (And.intro hpos),
      fun h ↦ h.elim (fun h1 ↦ h1.1.ne') fun h1 ↦ h1.1.ne'⟩)
  rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2)] at hsum
  have := NeZero.pos N; omega

/-- Invariance of `TauCeti.nonsymmJackEvalProd` under the Knop–Sahi shift `knopSahiComp`. -/
theorem nonsymmJackEvalProd_knopSahiComp {N : ℕ} [NeZero N] {θ : ℝ} (hθ : 0 ≤ θ)
    (η : Fin N → ℕ) :
    nonsymmJackEvalProd N θ (knopSahiComp η) = nonsymmJackEvalProd N θ η := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  rw [nonsymmJackEvalProd_eq_prod_rows, nonsymmJackEvalProd_eq_prod_rows]
  refine Finset.prod_bij (fun i _ ↦ i + 1) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ hab ↦ add_right_cancel hab)
    (fun t _ ↦ ⟨t - 1, mem_univ _, sub_add_cancel t 1⟩) fun i _ ↦ ?_
  by_cases hilast : i = last
  · subst hilast; rw [fin_last_add_one]; dsimp only [compRowProd]
    rw [knopSahiComp_last, compColeg_knopSahiComp_last]
    set c : ℝ := θ * ((N - compColeg η 0 : ℕ) : ℝ)
    have hden : ∏ j ∈ Finset.range (η 0 + 1),
          (((compArm (knopSahiComp η) (last, j) : ℝ) + 1) +
            θ * ((compLeg (knopSahiComp η) (last, j) : ℝ) + 1)) =
        (((η 0 : ℝ) + 1) + c) * ∏ j ∈ Finset.range (η 0),
          (((compArm η (0, j) : ℝ) + 1) + θ * ((compLeg η (0, j) : ℝ) + 1)) := by
      rw [Finset.prod_range_succ', mul_comm]; congr 1
      · rw [show compArm (knopSahiComp η) (last, 0) = η 0 by
          dsimp [compArm]; rw [knopSahiComp_last]; omega,
          (by exact_mod_cast compLeg_knopSahiComp_last_zero η :
            ((compLeg (knopSahiComp η) (last, 0) : ℝ) + 1) = ((N - compColeg η 0 : ℕ) : ℝ))]
      · exact Finset.prod_congr rfl fun j _ ↦ by
          rw [show compArm (knopSahiComp η) (last, j + 1) = compArm η (0, j) by
            dsimp [compArm]; rw [knopSahiComp_last]; omega, compLeg_knopSahiComp_last_succ]
    have htop_ne : ((η 0 : ℝ) + 1) + c ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (η 0),
        mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) (N - compColeg η 0))]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_range_succ _ (η 0), hden,
      mul_comm (((η 0 : ℝ) + 1) + c), mul_div_mul_right _ _ htop_ne]
  · have hi_lt : i.val + 1 < N := by
      have := i.isLt; have : i.val ≠ N - 1 := fun h ↦ hilast (Fin.ext h); omega
    dsimp only [compRowProd]
    rw [knopSahiComp_of_ne_last η hilast, compColeg_knopSahiComp_lt η hi_lt]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [show compArm (knopSahiComp η) (i, j) = compArm η (i + 1, j) by
        simp [compArm, knopSahiComp_of_ne_last η hilast], compLeg_knopSahiComp_lt η hi_lt j]

private lemma compColeg_adjSwap_of_ne {N : ℕ} (μ : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N)
    (hne : μ i ≠ μ ⟨i.val + 1, hi⟩) (k : Fin N) :
    compColeg (μ ∘ Equiv.swap i ⟨i.val + 1, hi⟩) k =
      compColeg μ (Equiv.swap i ⟨i.val + 1, hi⟩ k) := by
  have heig := cherednikEigenvalue_adjSwap (1 : ℝ) μ i hi hne k
  rw [cherednikEigenvalue_eq_sub_compColeg, cherednikEigenvalue_eq_sub_compColeg,
    Function.comp_apply, one_mul, one_mul] at heig
  exact Nat.cast_injective (R := ℝ) (by linarith)

private lemma compLeg_adjSwap_of_ne_row {N : ℕ} (μ : Fin N → ℕ) (i : Fin N)
    (hi : i.val + 1 < N) {k : Fin N} (hki : k ≠ i) (hki' : k ≠ ⟨i.val + 1, hi⟩) (j : ℕ) :
    compLeg (μ ∘ Equiv.swap i ⟨i.val + 1, hi⟩) (k, j) = compLeg μ (k, j) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩; let s : Equiv.Perm (Fin N) := Equiv.swap i i'
  have hsk : s k = k := Equiv.swap_apply_of_ne_of_ne hki hki'
  have hk_ne : k.val ≠ i.val ∧ k.val ≠ i.val + 1 := ⟨Fin.val_ne_of_ne hki, Fin.val_ne_of_ne hki'⟩
  have hrel : ∀ r : Fin N, (r < k ↔ s r < k) ∧ (k < r ↔ k < s r) := fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp only [s, Equiv.swap_apply_left, Fin.lt_def]
      change (r.val < k.val ↔ r.val + 1 < k.val) ∧ (k.val < r.val ↔ k.val < r.val + 1); omega
    · by_cases hri' : r = i'
      · subst hri'; simp only [s, Equiv.swap_apply_right, Fin.lt_def]
        change (i.val + 1 < k.val ↔ i.val < k.val) ∧ (k.val < i.val + 1 ↔ k.val < i.val); omega
      · simp [s, Equiv.swap_apply_of_ne_of_ne hri hri']
  change compLeg (μ ∘ s) (k, j) = compLeg μ (k, j)
  rw [compLeg_eq_card_compLegSet, compLeg_eq_card_compLegSet]
  refine Finset.card_bij (fun r _ ↦ s r) (fun r hr ↦ ?_)
    (fun _ _ _ _ hab ↦ s.injective hab) (fun t ht ↦ ⟨s t, ?_, Equiv.swap_apply_self i i' t⟩)
  · simp only [compLegSet, mem_filter, mem_univ, true_and, Function.comp_apply, hsk] at hr ⊢
    exact hr.imp (fun h ↦ ⟨(hrel r).1.mp h.1, h.2⟩) fun h ↦ ⟨(hrel r).2.mp h.1, h.2⟩
  · simp only [compLegSet, mem_filter, mem_univ, true_and, Function.comp_apply, hsk] at ht ⊢
    have hss : s (s t) = t := Equiv.swap_apply_self i i' t; rw [hss]
    exact ht.imp (fun h ↦ ⟨(hrel (s t)).1.mpr (hss.symm ▸ h.1), h.2⟩)
      fun h ↦ ⟨(hrel (s t)).2.mpr (hss.symm ▸ h.1), h.2⟩

private lemma compLeg_adjSwap_shorter {N : ℕ} (μ : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N)
    (hlt : μ i < μ ⟨i.val + 1, hi⟩) {j : ℕ} :
    compLeg (μ ∘ Equiv.swap i ⟨i.val + 1, hi⟩) (⟨i.val + 1, hi⟩, j) = compLeg μ (i, j) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩; let s : Equiv.Perm (Fin N) := Equiv.swap i i'
  have hsi' : (μ ∘ s) i' = μ i := by simp [s]
  have hsi : (μ ∘ s) i = μ i' := by simp [s]
  rw [compLeg_eq_card_compLegSet, compLeg_eq_card_compLegSet]; congr 1; ext r
  simp only [compLegSet, mem_filter, mem_univ, true_and]
  change ((r < i' ∧ j ≤ (μ ∘ s) r ∧ (μ ∘ s) r < (μ ∘ s) i') ∨
      (i' < r ∧ j < (μ ∘ s) r ∧ (μ ∘ s) r ≤ (μ ∘ s) i')) ↔
    (r < i ∧ j ≤ μ r ∧ μ r < μ i) ∨ (i < r ∧ j < μ r ∧ μ r ≤ μ i)
  rw [hsi']; refine ⟨fun h ↦ h.imp ?_ ?_, fun h ↦ h.imp ?_ ?_⟩
  · rintro ⟨hr1, h2⟩
    have hri : r ≠ i := fun he ↦ by subst he; rw [hsi] at h2; exact lt_asymm hlt h2.2
    have hrlt : r < i := Fin.lt_def.mpr (by
      have : r.val < i.val + 1 := hr1; have := Fin.val_ne_of_ne hri; omega)
    simpa [s, Equiv.swap_apply_of_ne_of_ne hri hr1.ne] using And.intro hrlt h2
  · rintro ⟨hr1, h2⟩
    have hri : r ≠ i := Fin.ne_of_val_ne (by have : i.val + 1 < r.val := hr1; omega)
    have hrgt : i < r := Fin.lt_def.mpr (by have : i.val + 1 < r.val := hr1; omega)
    simpa [s, Equiv.swap_apply_of_ne_of_ne hri hr1.ne'] using And.intro hrgt h2
  · rintro ⟨hr1, h2⟩
    have hri' : r ≠ i' := Fin.ne_of_val_ne (by
      have : r.val < i.val := hr1; change r.val ≠ i.val + 1; omega)
    have hrlt' : r < i' := Fin.lt_def.mpr (by
      have : r.val < i.val := hr1; change r.val < i.val + 1; omega)
    simpa [s, Equiv.swap_apply_of_ne_of_ne hr1.ne hri'] using And.intro hrlt' h2
  · rintro ⟨hr1, h2⟩
    have hri' : r ≠ i' := fun he ↦ by subst he; exact not_le_of_gt hlt h2.2
    have hrgt' : i' < r := Fin.lt_def.mpr (by
      have : i.val < r.val := hr1; have : r.val ≠ i.val + 1 := Fin.val_ne_of_ne hri'
      change i.val + 1 < r.val; omega)
    simpa [s, Equiv.swap_apply_of_ne_of_ne hr1.ne' hri'] using And.intro hrgt' h2

private lemma compLeg_adjSwap_longer {N : ℕ} (μ : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N)
    (hlt : μ i < μ ⟨i.val + 1, hi⟩) (j : ℕ) :
    compLeg (μ ∘ Equiv.swap i ⟨i.val + 1, hi⟩) (i, j) =
      if j = μ i then compLeg μ (⟨i.val + 1, hi⟩, j) - 1
      else compLeg μ (⟨i.val + 1, hi⟩, j) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩; let s : Equiv.Perm (Fin N) := Equiv.swap i i'
  have hsi : (μ ∘ s) i = μ i' := by simp [s]
  have hsi' : (μ ∘ s) i' = μ i := by simp [s]
  have hii'_lt : i < i' := Fin.lt_def.mpr (by change i.val < i.val + 1; omega)
  let A1 := univ.filter fun r : Fin N ↦ r < i ∧ j ≤ (μ ∘ s) r ∧ (μ ∘ s) r < μ i'
  let A2 := univ.filter fun r : Fin N ↦ i < r ∧ j < (μ ∘ s) r ∧ (μ ∘ s) r ≤ μ i'
  let B1 := univ.filter fun r : Fin N ↦ r < i' ∧ j ≤ μ r ∧ μ r < μ i'
  let B2 := univ.filter fun r : Fin N ↦ i' < r ∧ j < μ r ∧ μ r ≤ μ i'
  have hB1_eq : B1.erase i = A1 := by
    ext r; simp only [A1, B1, mem_erase, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hri, hrlt', h1, h2⟩ ↦ ?_, fun ⟨hrlt, h1, h2⟩ ↦ ?_⟩
    · have hrlt : r < i := Fin.lt_def.mpr (by
        have : r.val < i.val + 1 := hrlt'; have := Fin.val_ne_of_ne hri; omega)
      simpa [s, Equiv.swap_apply_of_ne_of_ne hri hrlt'.ne] using ⟨hrlt, h1, h2⟩
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrlt.ne (lt_trans hrlt hii'_lt).ne]
        at h1 h2; exact ⟨hrlt.ne, lt_trans hrlt hii'_lt, h1, h2⟩
  have hA2_eq : A2.erase i' = B2 := by
    ext r; simp only [A2, B2, mem_erase, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hri', hrgt, h1, h2⟩ ↦ ?_, fun ⟨hrgt', h1, h2⟩ ↦ ?_⟩
    · have hrgt' : i' < r := Fin.lt_def.mpr (by
        have : i.val < r.val := hrgt; have : r.val ≠ i.val + 1 := Fin.val_ne_of_ne hri'
        change i.val + 1 < r.val; omega)
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrgt.ne' hri'] at h1 h2
      exact ⟨hrgt', h1, h2⟩
    · simpa [s, Equiv.swap_apply_of_ne_of_ne (lt_trans hii'_lt hrgt').ne' hrgt'.ne'] using
        ⟨hrgt'.ne', lt_trans hii'_lt hrgt', h1, h2⟩
  change compLeg (μ ∘ s) (i, j) = _
  rw [show compLeg (μ ∘ s) (i, j) = A1.card + A2.card by dsimp only [compLeg, A1, A2]; rw [hsi],
    show compLeg μ (i', j) = B1.card + B2.card from rfl, ← hB1_eq, ← hA2_eq]
  split_ifs with hj
  · subst hj; have hi_in_B1 : i ∈ B1 := mem_filter.mpr ⟨mem_univ _, hii'_lt, le_rfl, hlt⟩
    rw [Finset.card_erase_of_mem hi_in_B1,
      Finset.erase_eq_of_notMem (fun h ↦ (mem_filter.mp h).2.2.1.ne' hsi')]
    have := Finset.card_pos.mpr ⟨i, hi_in_B1⟩; omega
  · by_cases hle : j < μ i
    · have hi_in_B1 : i ∈ B1 := mem_filter.mpr ⟨mem_univ _, hii'_lt, hle.le, hlt⟩
      have hi'_in_A2 : i' ∈ A2 :=
        mem_filter.mpr ⟨mem_univ _, hii'_lt, hsi'.symm ▸ hle, hsi'.symm ▸ hlt.le⟩
      rw [Finset.card_erase_of_mem hi_in_B1, Finset.card_erase_of_mem hi'_in_A2]
      have := Finset.card_pos.mpr ⟨i, hi_in_B1⟩
      have := Finset.card_pos.mpr ⟨i', hi'_in_A2⟩; omega
    · have hjgt : μ i < j := lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hj)
      rw [Finset.erase_eq_of_notMem (fun h ↦ not_le_of_gt hjgt (mem_filter.mp h).2.2.1),
        Finset.erase_eq_of_notMem (fun h ↦ by
          have := (mem_filter.mp h).2.2.1; rw [hsi'] at this; omega)]

private lemma compLeg_at_boundary_eq_sub_compColeg {N : ℕ} (μ : Fin N → ℕ) (i : Fin N)
    (hi : i.val + 1 < N) (hlt : μ i < μ ⟨i.val + 1, hi⟩) :
    (compLeg μ (⟨i.val + 1, hi⟩, μ i) : ℤ) =
      (compColeg μ i : ℤ) - (compColeg μ ⟨i.val + 1, hi⟩ : ℤ) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hii'_lt : i < i' := Fin.lt_def.mpr (by change i.val < i.val + 1; omega)
  have hi_mem1 : i ∈ univ.filter (fun r : Fin N ↦ r < i' ∧ μ i ≤ μ r ∧ μ r < μ i') :=
    mem_filter.mpr ⟨mem_univ _, hii'_lt, le_rfl, hlt⟩
  have hc1 := congrArg Finset.card (show univ.filter (fun r : Fin N ↦ r < i ∧ μ i ≤ μ r) =
      (univ.filter fun r : Fin N ↦ r < i' ∧ μ i' ≤ μ r) ∪
        ((univ.filter fun r : Fin N ↦ r < i' ∧ μ i ≤ μ r ∧ μ r < μ i').erase i) by
    ext r; simp only [mem_union, mem_erase, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hrlt, hle⟩ ↦
      (le_or_gt (μ i') (μ r)).imp (And.intro (lt_trans hrlt hii'_lt))
        fun hlt' ↦ ⟨hrlt.ne, lt_trans hrlt hii'_lt, hle, hlt'⟩, ?_⟩
    rintro (⟨hrlt', hge⟩ | ⟨hri, hrlt', hle, _⟩)
    · have hri : r ≠ i := fun h ↦ by subst h; exact not_le_of_gt hlt hge
      exact ⟨Fin.lt_def.mpr (by
        have : r.val < i.val + 1 := hrlt'; have :=
            Fin.val_ne_of_ne hri; omega), le_trans hlt.le hge⟩
    · exact ⟨Fin.lt_def.mpr (by
        have : r.val < i.val + 1 := hrlt'; have := Fin.val_ne_of_ne hri; omega), hle⟩)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hr1 hr2 ↦
      not_lt_of_ge (mem_filter.mp hr1).2.2 (mem_filter.mp (mem_erase.mp hr2).2).2.2.2),
    Finset.card_erase_of_mem hi_mem1] at hc1
  have hpos1 : 1 ≤ #{r : Fin N | r < i' ∧ μ i ≤ μ r ∧ μ r < μ i'} :=
    Finset.card_pos.mpr ⟨i, hi_mem1⟩
  have hc2 := congrArg Finset.card (show univ.filter (fun r : Fin N ↦ i < r ∧ μ i < μ r) =
      insert i' ((univ.filter fun r : Fin N ↦ i' < r ∧ μ i' < μ r) ∪
        (univ.filter fun r : Fin N ↦ i' < r ∧ μ i < μ r ∧ μ r ≤ μ i')) by
    ext r; simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hrgt, hgt⟩ ↦ ?_, ?_⟩
    · by_cases hri' : r = i'; · exact Or.inl hri'
      have hrgt' : i' < r := Fin.lt_def.mpr (by
        have : i.val < r.val := hrgt; have : r.val ≠ i.val + 1 := Fin.val_ne_of_ne hri'
        change i.val + 1 < r.val; omega)
      exact Or.inr <| (lt_or_ge (μ i') (μ r)).imp (And.intro hrgt') fun h ↦ ⟨hrgt', hgt, h⟩
    · rintro (rfl | ⟨hrgt', hgt'⟩ | ⟨hrgt', hgt, _⟩)
      · exact ⟨hii'_lt, hlt⟩
      · exact ⟨lt_trans hii'_lt hrgt', lt_trans hlt hgt'⟩
      · exact ⟨lt_trans hii'_lt hrgt', hgt⟩)
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ hr1 hr2 ↦
      not_le_of_gt (mem_filter.mp hr1).2.2 (mem_filter.mp hr2).2.2.2)] at hc2
  change (compLeg μ (i', μ i) : ℤ) = (compColeg μ i : ℤ) - (compColeg μ i' : ℤ)
  dsimp only [compLeg, compColeg]; omega

/-- Adjacent-swap ratio of `TauCeti.nonsymmJackEvalProd` when $\mu_i < \mu_{i+1}$. -/
theorem nonsymmJackEvalProd_adjSwap_of_lt {N : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (μ : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) (hlt : μ i < μ ⟨i.val + 1, hi⟩) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    let δ : ℝ := cherednikEigenvalue θ μ i' - cherednikEigenvalue θ μ i
    nonsymmJackEvalProd N θ (μ ∘ Equiv.swap i i') =
      (1 + θ / δ) * nonsymmJackEvalProd N θ μ := by
  intro i' δ; let s : Equiv.Perm (Fin N) := Equiv.swap i i'
  have hii' : i ≠ i' := Fin.ne_of_val_ne (by change i.val ≠ i.val + 1; omega)
  have hδ_pos : 0 < δ := by linarith [cherednikEigenvalue_succ_sub_ge hθ μ i hi hlt]
  have hδ_eq : δ = ((compArm μ (i', μ i) : ℝ) + 1) + θ * (compLeg μ (i', μ i) : ℝ) := by
    have ha : (compArm μ (i', μ i) : ℝ) + 1 = (μ i' : ℝ) - (μ i : ℝ) := by
      dsimp only [compArm]; rw [(by exact_mod_cast Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt) :
        ((μ i' - μ i - 1 : ℕ) : ℝ) + 1 = ((μ i' - μ i : ℕ) : ℝ)), Nat.cast_sub hlt.le]
    dsimp only [δ]
    rw [cherednikEigenvalue_eq_sub_compColeg, cherednikEigenvalue_eq_sub_compColeg, ha,
      (by exact_mod_cast compLeg_at_boundary_eq_sub_compColeg μ i hi hlt :
        (compLeg μ (i', μ i) : ℝ) = (compColeg μ i : ℝ) - (compColeg μ i' : ℝ))]; ring
  have hrow_ne : ∀ k : Fin N, k ≠ i → k ≠ i' →
      compRowProd θ (μ ∘ s) k = compRowProd θ μ k := fun k hki hki' ↦ by
    dsimp only [compRowProd]
    have hsk : Equiv.swap i i' k = k := Equiv.swap_apply_of_ne_of_ne hki hki'
    rw [show (μ ∘ s) k = μ k by simp [s, hsk], show compColeg (μ ∘ s) k = compColeg μ k by
      simpa [s, i', hsk] using compColeg_adjSwap_of_ne μ i hi hlt.ne k]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [show compArm (μ ∘ s) (k, j) = compArm μ (k, j) by simp [compArm, s, hsk],
        show compLeg (μ ∘ s) (k, j) = compLeg μ (k, j) from
          compLeg_adjSwap_of_ne_row μ i hi hki hki' j]
  have hrow_shorter : compRowProd θ (μ ∘ s) i' = compRowProd θ μ i := by
    dsimp only [compRowProd]
    rw [show (μ ∘ s) i' = μ i by simp [s], show compColeg (μ ∘ s) i' = compColeg μ i by
      simpa [s, i', Equiv.swap_apply_right] using compColeg_adjSwap_of_ne μ i hi hlt.ne i']
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [show compArm (μ ∘ s) (i', j) = compArm μ (i, j) by simp [compArm, s],
        show compLeg (μ ∘ s) (i', j) = compLeg μ (i, j) from
          compLeg_adjSwap_shorter μ i hi hlt]
  have hrow_longer : compRowProd θ (μ ∘ s) i = (1 + θ / δ) * compRowProd θ μ i' := by
    dsimp only [compRowProd]
    rw [show (μ ∘ s) i = μ i' by simp [s], show compColeg (μ ∘ s) i = compColeg μ i' by
      simpa [s, i', Equiv.swap_apply_left] using compColeg_adjSwap_of_ne μ i hi hlt.ne i]
    have hmem : μ i ∈ Finset.range (μ i') := Finset.mem_range.mpr hlt
    rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase (Finset.range (μ i')) _ hmem,
      ← mul_assoc]; congr 1
    · have hii'_lt : i < i' := Fin.lt_def.mpr (by change i.val < i.val + 1; omega)
      have hleg_pos : 1 ≤ compLeg μ (i', μ i) := by
        dsimp only [compLeg]
        have hpos : 1 ≤ #{r : Fin N | r < i' ∧ μ i ≤ μ r ∧ μ r < μ i'} :=
          Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hii'_lt, le_rfl, hlt⟩⟩
        omega
      have hden_eq : ((compArm μ (i', μ i) : ℝ) + 1) +
          θ * ((compLeg μ (i', μ i) : ℝ) + 1) = δ + θ := by rw [hδ_eq]; ring
      rw [show compArm (μ ∘ s) (i, μ i) = compArm μ (i', μ i) by simp [compArm, s], hden_eq,
        show ((compLeg (μ ∘ s) (i, μ i) : ℝ) + 1) = (compLeg μ (i', μ i) : ℝ) by
          change ((compLeg (μ ∘ Equiv.swap i i') (i, μ i) : ℝ) + 1) = _
          rw [compLeg_adjSwap_longer μ i hi hlt (μ i), ite_eq_left rfl, Nat.cast_sub hleg_pos,
            Nat.cast_one, sub_add_cancel], ← hδ_eq]
      field_simp [hδ_pos.ne', (show δ + θ ≠ 0 by linarith)]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [show compArm (μ ∘ s) (i, j) = compArm μ (i', j) by simp [compArm, s],
        show compLeg (μ ∘ s) (i, j) = compLeg μ (i', j) by
          change compLeg (μ ∘ Equiv.swap i i') (i, j) = _
          rw [compLeg_adjSwap_longer μ i hi hlt j, ite_eq_right (mem_erase.mp hj).1]]
  have hsplit : ∀ f : Fin N → ℝ, ∏ k : Fin N, f k =
      f i * (f i' * ∏ k ∈ (univ.erase i).erase i', f k) := fun f ↦ by
    rw [← Finset.mul_prod_erase _ _ (mem_univ i),
      ← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hii'.symm, mem_univ i'⟩)]
  rw [nonsymmJackEvalProd_eq_prod_rows, nonsymmJackEvalProd_eq_prod_rows,
    hsplit (compRowProd θ (μ ∘ s)), hsplit (compRowProd θ μ), hrow_longer, hrow_shorter,
    Finset.prod_congr rfl fun k hk ↦
      hrow_ne k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]; ring

private lemma eval_nonsymmJack_adjSwap_of_lt {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (μ : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N) (hlt : μ i < μ ⟨i.val + 1, hi⟩) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    let δ : ℝ := cherednikEigenvalue θ μ i' - cherednikEigenvalue θ μ i
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (nonsymmJack N θ (μ ∘ Equiv.swap i i')) =
      (1 + θ / δ) * MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (nonsymmJack N θ μ) := by
  intro i' δ
  have hδ_ne : δ ≠ 0 := by linarith [cherednikEigenvalue_succ_sub_ge hθ.le μ i hi hlt]
  let E := nonsymmJack N θ μ; let f : MvPolynomial (Fin N) ℝ := adjSwap i hi E + C (θ / δ) * E
  have hf_eq : f = nonsymmJack N θ (μ ∘ Equiv.swap i i') := by
    refine eq_nonsymmJack_of_cherednikOp_eq hθ (μ ∘ Equiv.swap i i') (fun k ↦ ?_) ?_
    · rw [cherednikEigenvalue_adjSwap θ μ i hi hlt.ne k]
      simp only [f, map_add, ← smul_eq_C_mul, LinearMap.map_smul]; by_cases hki : k = i
      · subst hki
        have hcoef : θ + (θ / δ) * cherednikEigenvalue θ μ k =
            cherednikEigenvalue θ μ i' * (θ / δ) := mul_right_cancel₀ hδ_ne <| by
          rw [add_mul, mul_right_comm (_ / _), div_mul_cancel₀ θ hδ_ne,
            mul_assoc (cherednikEigenvalue θ μ i'), div_mul_cancel₀ θ hδ_ne]; dsimp [δ]; ring
        rw [Equiv.swap_apply_left, eq_add_of_sub_eq (cherednikOp_comp_adjSwap θ k hi E),
          cherednikOp_nonsymmJack hθ μ i', cherednikOp_nonsymmJack hθ μ k, map_smul, smul_add,
          smul_smul, smul_smul, add_comm (θ • _), add_assoc, ← add_smul, hcoef, ← smul_smul]
      · by_cases hki' : k = i'
        · subst hki'
          have h1 : cherednikOp N θ i' (adjSwap i hi E) =
              adjSwap i hi (cherednikOp N θ i E) + (-θ) • E := by
            rw [eq_add_of_sub_eq (cherednikOp_succ_comp_adjSwap θ i hi E), add_comm, neg_smul]
          have hcoef : -θ + (θ / δ) * cherednikEigenvalue θ μ i' =
              cherednikEigenvalue θ μ i * (θ / δ) := mul_right_cancel₀ hδ_ne <| by
            rw [add_mul, mul_right_comm (_ / _), div_mul_cancel₀ θ hδ_ne,
              mul_assoc (cherednikEigenvalue θ μ i), div_mul_cancel₀ θ hδ_ne]
            dsimp [δ]; ring
          rw [Equiv.swap_apply_right, h1, cherednikOp_nonsymmJack hθ μ i,
            cherednikOp_nonsymmJack hθ μ i', map_smul, smul_add, smul_smul, smul_smul,
            add_assoc, ← add_smul, hcoef, ← smul_smul]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hki',
            cherednikOp_comp_adjSwap_of_ne θ k i hi hki (fun h ↦ hki' (Fin.ext h)),
            cherednikOp_nonsymmJack hθ μ k, map_smul, smul_add, smul_smul, smul_smul,
            mul_comm (θ / δ)]
    · let m := Finsupp.equivFunOnFinite.symm (μ ∘ Equiv.swap i i')
      have hnot_comp : ¬ compLe (⇑m) μ := fun hle ↦ by
        have hii'_lt : i < i' := Fin.lt_def.mpr (by change i.val < i.val + 1; omega)
        have hdesc : (μ ∘ Equiv.swap i i') i' < (μ ∘ Equiv.swap i i') i := by
          simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
        have hltc : compLt μ (μ ∘ Equiv.swap i i') := by
          have hswap : (μ ∘ Equiv.swap i i') ∘ Equiv.swap i i' = μ := by ext; simp
          simpa [hswap] using compLt_swap hii'_lt hdesc
        exact hltc.2 (compLe_antisymm (by simpa [m] using hle) hltc.1).symm
      rw [show f.coeff m = (adjSwap i hi E).coeff m + (C (θ / δ) * E).coeff m by
            simp [f, AddMonoidAlgebra.coeff_add],
        adjSwap_apply, coeff_swapVar, show m.mapDomain (Equiv.swap i i') =
          Finsupp.equivFunOnFinite.symm μ by ext; simp [m, Finsupp.mapDomain_equiv_apply],
        coeff_nonsymmJack_self hθ μ, coeff_C_mul,
        coeff_nonsymmJack_eq_zero_of_not_compLe hθ μ hnot_comp, mul_zero, add_zero]
  rw [← hf_eq]; simp only [f, E, map_add, eval_one_adjSwap, map_mul, eval_C]; ring

/-- **Knop–Sahi principal evaluation of nonsymmetric Jack polynomials**: for $\theta > 0$ and any
$\eta : \mathrm{Fin}\, N \to \mathbb{N}$, $E_\eta(1^N; \theta)$ equals
`nonsymmJackEvalProd N θ η`. -/
theorem eval_one_nonsymmJack_eq_prod {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (nonsymmJack N θ η) =
      nonsymmJackEvalProd N θ η := by
  let meas : (Fin N → ℕ) → ℕ × ℕ := fun α ↦
    (∑ k : Fin N, α k, ∑ k : Fin N, (N - 1 - k.val) * α k)
  induction η using WellFounded.induction
      (InvImage.wf meas (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf) with
  | h η ih =>
    by_cases hzero : ∀ k : Fin N, η k = 0
    · rw [show η = 0 from funext hzero, nonsymmJack_zero, map_one, nonsymmJackEvalProd_zero]
    · by_cases hmono : Monotone η
      · let _ : NeZero N := ⟨fun hN ↦ hzero fun k ↦ (hN ▸ k).elim0⟩
        let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
        have hlast_pos : 0 < η last := by
          obtain ⟨k, hk⟩ : ∃ k : Fin N, η k ≠ 0 := by
            by_contra h; push Not at h; exact hzero h
          exact lt_of_lt_of_le (Nat.pos_of_ne_zero hk)
            (hmono (Fin.le_def.mpr (by change k.val ≤ N - 1; omega)))
        let prev : Fin N → ℕ := fun k ↦ if k = 0 then η last - 1 else η (k - 1)
        have hback : knopSahiComp prev = η := by
          ext j; by_cases hj : j = last
          · subst hj; rw [knopSahiComp_last]; simp only [prev, ↓reduceIte]
            exact Nat.sub_add_cancel hlast_pos
          · have hj1 : j + 1 ≠ 0 := fun h ↦ hj (by
              have h' := congrArg (fun x : Fin N ↦ x - 1) h
              rwa [add_sub_cancel_right, fin_zero_sub_one] at h')
            rw [knopSahiComp_of_ne_last _ hj]; simp [prev, hj1]
        have hlt_meas : Prod.Lex (· < ·) (· < ·) (meas prev) (meas η) := by
          apply Prod.Lex.left; let e : Equiv.Perm (Fin N) := Equiv.subRight (1 : Fin N)
          have hadd : ∑ k : Fin N, (prev k + (if k = 0 then 1 else 0)) =
              ∑ k : Fin N, η (e k) := Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : k = 0
            · subst hk; change (η last - 1) + 1 = η ((0 : Fin N) - 1)
              rw [fin_zero_sub_one]; exact Nat.sub_add_cancel hlast_pos
            · simp [prev, e, hk]
          rw [Finset.sum_add_distrib, show ∑ k : Fin N, (if k = 0 then 1 else 0) = 1 by simp,
            Equiv.sum_comp e η] at hadd
          change ∑ k : Fin N, prev k < ∑ k : Fin N, η k; omega
        rw [← hback, ← knopSahiPhi_nonsymmJack hθ prev, eval_one_knopSahiPhi, ih prev hlt_meas,
          nonsymmJackEvalProd_knopSahiComp hθ.le]
      · obtain ⟨i, hi, hgt⟩ :
            ∃ i : Fin N, ∃ hi : i.val + 1 < N, η ⟨i.val + 1, hi⟩ < η i := by
          by_contra hno; push Not at hno; apply hmono; intro a b hab
          have haux : ∀ d (ha : a.val + d < N), η a ≤ η ⟨a.val + d, ha⟩ := fun d ↦ by
            induction d with
            | zero => intro _; exact le_rfl
            | succ d ihd => intro ha; exact (ihd (by omega)).trans (by
                simpa [Nat.add_assoc] using hno ⟨a.val + d, by omega⟩
                  (by simpa [Nat.add_assoc] using ha))
          have hab' : a.val ≤ b.val := hab
          rw [show b = ⟨a.val + (b.val - a.val), by omega⟩ from Fin.ext (by dsimp; omega)]
          exact haux (b.val - a.val) (by omega)
        let i' : Fin N := ⟨i.val + 1, hi⟩; let μ : Fin N → ℕ := η ∘ Equiv.swap i i'
        have hlt_μ : μ i < μ i' := by
          simpa [μ, i', Equiv.swap_apply_left, Equiv.swap_apply_right] using hgt
        have hlt_meas : Prod.Lex (· < ·) (· < ·) (meas μ) (meas η) := by
          have hii' : i ≠ i' := Fin.ne_of_val_ne (by change i.val ≠ i.val + 1; omega)
          have hsum : ∑ k : Fin N, μ k = ∑ k : Fin N, η k :=
            Equiv.sum_comp (Equiv.swap i i') η
          change Prod.Lex (· < ·) (· < ·)
            (∑ k : Fin N, μ k, ∑ k : Fin N, (N - 1 - k.val) * μ k)
            (∑ k : Fin N, η k, ∑ k : Fin N, (N - 1 - k.val) * η k)
          rw [hsum]; apply Prod.Lex.right
          have hsplit : ∀ f : Fin N → ℕ, ∑ k : Fin N, (N - 1 - k.val) * f k =
              (N - 1 - i.val) * f i + (N - 1 - i'.val) * f i' +
                ∑ k ∈ (univ.erase i).erase i', (N - 1 - k.val) * f k := fun f ↦ by
            rw [← Finset.add_sum_erase _ _ (mem_univ i),
              ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hii'.symm, mem_univ i'⟩)]; ring
          have hrest : ∑ k ∈ (univ.erase i).erase i', (N - 1 - k.val) * μ k =
              ∑ k ∈ (univ.erase i).erase i', (N - 1 - k.val) * η k :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [μ, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hk).2).1
                (mem_erase.mp hk).1]
          rw [hsplit μ, hsplit η, hrest]
          simp only [μ, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          have : N - 1 - i'.val + 1 = N - 1 - i.val := by
            change N - 1 - (i.val + 1) + 1 = N - 1 - i.val; omega
          nlinarith
        rw [show η = μ ∘ Equiv.swap i i' by ext; simp [μ],
          eval_nonsymmJack_adjSwap_of_lt hθ μ i hi hlt_μ, ih μ hlt_meas,
          nonsymmJackEvalProd_adjSwap_of_lt hθ.le μ i hi hlt_μ]

/-- Symmetric principal evaluation product for antitone $\lambda : \mathrm{Fin}\, N \to
\mathbb{N}$. -/
@[expose] noncomputable def symmJackEvalProd (N : ℕ) (θ : ℝ) (lam : Fin N → ℕ) : ℝ :=
  ∏ s ∈ compCells lam, ((N : ℝ) * θ + (s.2 : ℝ) - θ * (s.1.val : ℝ)) /
    ((compArm lam s : ℝ) + θ * (#{r : Fin N | s.1 < r ∧ s.2 < lam r} : ℝ) + θ)

private lemma card_compOrbit_mul_card_stab {N : ℕ} (lam : Fin N → ℕ)
    (π : Equiv.Perm (Fin N)) :
    (compOrbit lam).card * #{σ : Equiv.Perm (Fin N) | lam ∘ ⇑σ = lam ∘ ⇑π} =
      N.factorial := by
  have hpart : (univ : Finset (Equiv.Perm (Fin N))).card =
      ∑ α ∈ compOrbit lam, #{σ : Equiv.Perm (Fin N) | lam ∘ ⇑σ = α} :=
    Finset.card_eq_sum_card_image (fun σ : Equiv.Perm (Fin N) ↦ lam ∘ ⇑σ) univ
  rw [Finset.sum_congr rfl fun α hα ↦ ?_, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] at hpart
  · exact hpart.symm
  · obtain ⟨τ, rfl⟩ := mem_compOrbit_iff.mp hα
    refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹ * π) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ by simpa [mul_assoc] using congrArg (fun x ↦ x * π⁻¹ * τ) h)
      (fun ρ hρ ↦ ⟨ρ * π⁻¹ * τ, ?_, by group⟩)
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      ext k; exact (congrFun hσ (τ⁻¹ (π k))).trans (congrArg lam (τ.apply_symm_apply (π k)))
    · simp only [mem_filter, mem_univ, true_and] at hρ ⊢
      ext k; exact (congrFun hρ (π⁻¹ (τ k))).trans (congrArg lam (π.apply_symm_apply (τ k)))

private lemma compSortDesc_revPerm {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) :
    compSortDesc (lam ∘ ⇑Fin.revPerm) = lam := by
  rw [compSortDesc_eq_of_mem_compOrbit
    (compOrbit_comp_perm (self_mem_compOrbit lam) Fin.revPerm), compSortDesc_of_antitone hlam]

private lemma coeff_nonsymmJack_rev_eq_zero_of_ne {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {lam : Fin N → ℕ} (hlam : Antitone lam) {m : Fin N → ℕ}
    (hdom : compSortDesc m = lam) (hne : m ≠ lam ∘ ⇑Fin.revPerm) :
    (nonsymmJack N θ (lam ∘ ⇑Fin.revPerm)).coeff (Finsupp.equivFunOnFinite.symm m) = 0 := by
  by_contra hnz
  have hle := mem_support_nonsymmJack_compLe hθ (lam ∘ ⇑Fin.revPerm) (mem_support_iff.mpr hnz)
  have hsort_rev := compSortDesc_revPerm hlam
  rcases hle.2 with hsort_ne | heq | ⟨i₀, hpre, hlt⟩
  · exact hsort_ne (hdom.trans hsort_rev.symm)
  · exact hne (by simpa using heq)
  · obtain ⟨σ, hmσ⟩ : ∃ σ : Equiv.Perm (Fin N),
        m = (lam ∘ ⇑Fin.revPerm) ∘ ⇑σ := by
      let σ₁ := Tuple.sortDesc m; let σ₂ := Tuple.sortDesc (lam ∘ ⇑Fin.revPerm)
      have h1 : m ∘ ⇑σ₁ = (lam ∘ ⇑Fin.revPerm) ∘ ⇑σ₂ := hdom.trans hsort_rev.symm
      exact ⟨σ₂ * σ₁.symm, funext fun k ↦ by simpa using congrFun h1 (σ₁.symm k)⟩
    have hmono : Monotone (lam ∘ ⇑Fin.revPerm) := fun _ _ hab ↦ hlam (Fin.rev_le_rev.mpr hab)
    let V := (lam ∘ ⇑Fin.revPerm) i₀
    let Sm := univ.filter fun k : Fin N ↦ m k < V
    let Sr := univ.filter fun k : Fin N ↦ (lam ∘ ⇑Fin.revPerm) k < V
    have hcard_eq : Sm.card = Sr.card := Finset.card_bij (fun k _ ↦ σ k)
      (fun k hk ↦ by simpa [Sm, Sr, hmσ] using hk) (fun _ _ _ _ hab ↦ σ.injective hab)
      (fun t ht ↦ ⟨σ.symm t, by simpa [Sm, Sr, hmσ, σ.apply_symm_apply] using ht,
        σ.apply_symm_apply t⟩)
    have hle_card := Finset.card_le_card (s := insert i₀ Sr) (t := Sm) fun k hk ↦ by
      rcases mem_insert.mp hk with rfl | hkr
      · exact mem_filter.mpr ⟨mem_univ _, by simpa [V] using hlt⟩
      · have hklt_val : (lam ∘ ⇑Fin.revPerm) k < V := (mem_filter.mp hkr).2
        have hki₀ : k < i₀ := by
          by_contra hge; exact not_le_of_gt hklt_val (hmono (not_lt.mp hge))
        have hmk : m k = (lam ∘ ⇑Fin.revPerm) k := by simpa using hpre k hki₀
        exact mem_filter.mpr ⟨mem_univ _, hmk ▸ hklt_val⟩
    rw [Finset.card_insert_of_notMem (by simp [Sr, V]), hcard_eq] at hle_card; omega

private lemma eval_one_jackPoly_eq_orbit_card_mul {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {lam : Fin N → ℕ} (hlam : Antitone lam) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam) =
      ((compOrbit lam).card : ℝ) * nonsymmJackEvalProd N θ (lam ∘ ⇑Fin.revPerm) := by
  let η := lam ∘ ⇑Fin.revPerm; obtain ⟨c, _, hsym_eq⟩ := symmetrizePoly_nonsymmJack hθ η
  rw [compSortDesc_revPerm hlam] at hsym_eq
  let Stab := univ.filter fun σ : Equiv.Perm (Fin N) ↦ lam ∘ ⇑σ = η
  have hc_stab : c = (N.factorial : ℝ)⁻¹ * (Stab.card : ℝ) := by
    have hc_val := congrArg (fun p ↦ p.coeff (Finsupp.equivFunOnFinite.symm lam)) hsym_eq
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_jackPoly_self hθ hlam, smul_eq_mul,
      mul_one] at hc_val
    rw [← hc_val, symmetrizePoly_def, AddMonoidAlgebra.coeff_smul_apply, coeff_sum, smul_eq_mul]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun σ : Equiv.Perm (Fin N) ↦ lam ∘ ⇑σ = η)]
    have hmap_fn : ∀ σ : Equiv.Perm (Fin N), Finsupp.equivFunOnFinite.symm lam =
        (Finsupp.equivFunOnFinite.symm (lam ∘ ⇑σ)).mapDomain ⇑σ := fun σ ↦ by
      ext k; change lam k = ((Finsupp.equivFunOnFinite.symm (lam ∘ ⇑σ)).mapDomain σ) k
      rw [Finsupp.mapDomain_equiv_apply]; simp
    rw [Finset.sum_congr rfl (s₁ := Stab) fun σ hσ ↦ by
          rw [hmap_fn σ, coeff_rename_mapDomain ⇑σ σ.injective, (mem_filter.mp hσ).2,
            coeff_nonsymmJack_self hθ η],
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_eq_zero fun σ hσ ↦ by
        rw [hmap_fn σ, coeff_rename_mapDomain ⇑σ σ.injective]
        refine coeff_nonsymmJack_rev_eq_zero_of_ne hθ hlam ?_ (mem_filter.mp hσ).2
        rw [compSortDesc_eq_of_mem_compOrbit
          (compOrbit_comp_perm (self_mem_compOrbit lam) σ), compSortDesc_of_antitone hlam],
      add_zero]
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ))) hsym_eq
  rw [eval_one_symmetrizePoly, eval_one_nonsymmJack_eq_prod hθ η, smul_eq_C_mul, map_mul, eval_C,
    hc_stab] at hev
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hstab_ne : (Stab.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨Fin.revPerm, by simp [Stab, η]⟩).ne'
  have horb_cast : ((compOrbit lam).card : ℝ) * (Stab.card : ℝ) = (N.factorial : ℝ) := by
    exact_mod_cast card_compOrbit_mul_card_stab lam Fin.revPerm
  calc MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam)
      = ((N.factorial : ℝ) / (Stab.card : ℝ)) * nonsymmJackEvalProd N θ η := by
        field_simp [hfac_ne, hstab_ne] at hev ⊢; linarith
    _ = ((compOrbit lam).card : ℝ) * nonsymmJackEvalProd N θ η := by
        rw [← horb_cast, mul_div_cancel_right₀ _ hstab_ne]

private lemma compColeg_sortDesc_eq_val {N : ℕ} (η : Fin N → ℕ) (k : Fin N) :
    compColeg η (Tuple.sortDesc η k) = k.val := by
  let σ := Tuple.sortDesc η
  have hdesc := Tuple.eq_sortDesc_iff.mp (rfl : σ = Tuple.sortDesc η)
  have hunion : (compColegSet η (σ k)).card =
      #{j : Fin N | η (σ k) < η j ∨ (η (σ k) = η j ∧ j < σ k)} := by
    congr 1; ext j; simp only [compColegSet, mem_filter, mem_univ, true_and]
    rcases lt_trichotomy j (σ k) with h | rfl | h
    · simp only [h, not_lt_of_gt h, true_and, and_true]; omega
    · simp
    · simp [h, not_lt_of_gt h]
  have hbij : #{j : Fin N | η (σ k) < η j ∨ (η (σ k) = η j ∧ j < σ k)} =
      #{t : Fin N | t < k} := by
    refine Finset.card_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ hab ↦ σ.symm.injective hab)
      (fun t ht ↦ ⟨σ t, ?_, σ.symm_apply_apply t⟩)
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hkt; rw [not_lt] at hkt; have heq : σ (σ.symm j) = j := σ.apply_symm_apply j
      have hle : η j ≤ η (σ k) := by simpa [heq] using hdesc.1 hkt
      rcases hj with hlt | ⟨heqv, hjk⟩
      · exact not_lt_of_ge hle hlt
      · have hleσ : σ k ≤ σ (σ.symm j) := hdesc.2 hkt (by simp [heq, heqv])
        rw [heq] at hleσ; exact not_lt_of_ge hleσ hjk
    · simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact (hdesc.1 ht.le).lt_or_eq.imp id fun heqv ↦
        ⟨heqv, lt_of_le_of_ne (hdesc.2 ht.le heqv.symm) (σ.injective.ne ht.ne)⟩
  rw [compColeg_eq_card_compColegSet, hunion, hbij,
    ← Finset.card_image_of_injective _ Fin.val_injective,
    show (univ.filter fun t : Fin N ↦ t < k).image Fin.val = Finset.range k.val by
      ext a; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]
      exact ⟨fun ⟨_, hb, hab⟩ ↦ hab ▸ hb,
        fun ha ↦ ⟨⟨a, lt_trans ha k.isLt⟩, ha, rfl⟩⟩, Finset.card_range]

private lemma compLeg_rev_sortDesc_zero {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam)
    (i : Fin N) (hpos : 0 < lam i) :
    compLeg (lam ∘ ⇑Fin.revPerm) (Tuple.sortDesc (lam ∘ ⇑Fin.revPerm) i, 0) + 1 =
      N - i.val := by
  let η := lam ∘ ⇑Fin.revPerm; let σ := Tuple.sortDesc η
  have hηi : η (σ i) = lam i := congrFun (compSortDesc_revPerm hlam) i
  have hmono : Monotone η := fun _ _ hab ↦ hlam (Fin.rev_le_rev.mpr hab)
  have hcol : (compColegSet η (σ i)).card = i.val := by
    rw [← compColeg_eq_card_compColegSet, compColeg_sortDesc_eq_val]
  have hcards := congrArg Finset.card (show univ.erase (σ i) =
      compLegSet η (σ i, 0) ∪ compColegSet η (σ i) by
    ext r; simp only [compLegSet, compColegSet, mem_erase, mem_univ, and_true, mem_union,
      mem_filter, true_and, Nat.zero_le]
    refine ⟨fun hrne ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne hrne with hrlt | hrgt
      · exact (lt_or_ge (η r) (η (σ i))).imp (fun h1 ↦ Or.inl ⟨hrlt, h1⟩)
          fun h1 ↦ Or.inl ⟨hrlt, h1⟩
      · exact (le_or_gt (η r) (η (σ i))).imp
          (fun h1 ↦ Or.inr ⟨hrgt, lt_of_lt_of_le (by rwa [hηi]) (hmono hrgt.le), h1⟩)
          fun h1 ↦ Or.inr ⟨hrgt, h1⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;>
        [exact h.ne; exact h.ne'; exact h.ne; exact h.ne'])
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hL hR ↦ by
      simp only [compLegSet, compColegSet, mem_filter, mem_univ, true_and] at hL hR
      rcases hL with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ <;>
        rcases hR with ⟨h3, h4⟩ | ⟨h3, h4⟩
      all_goals first | exact not_le_of_gt h2 h4 | exact lt_asymm h1 h3 | exact not_lt_of_ge h2 h4),
      hcol, ← compLeg_eq_card_compLegSet] at hcards
  change compLeg η (σ i, 0) + 1 = N - i.val; have := i.isLt; omega

private lemma compLeg_rev_sortDesc_succ {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam)
    (i : Fin N) {j : ℕ} (hjlt_i : j + 1 < lam i) :
    compLeg (lam ∘ ⇑Fin.revPerm) (Tuple.sortDesc (lam ∘ ⇑Fin.revPerm) i, j + 1) =
      #{t : Fin N | i < t ∧ j < lam t} := by
  let η := lam ∘ ⇑Fin.revPerm; let σ := Tuple.sortDesc η
  have hsort : η ∘ ⇑σ = lam := compSortDesc_revPerm hlam
  have hdesc := Tuple.eq_sortDesc_iff.mp (rfl : σ = Tuple.sortDesc η)
  have hmono : Monotone η := fun _ _ hab ↦ hlam (Fin.rev_le_rev.mpr hab)
  change compLeg η (σ i, j + 1) = _; rw [compLeg_eq_card_compLegSet]
  refine Finset.card_bij (fun r _ ↦ σ.symm r) (fun r hr ↦ ?_)
    (fun _ _ _ _ hab ↦ σ.symm.injective hab) (fun t ht ↦ ⟨σ t, ?_, σ.symm_apply_apply t⟩)
  · simp only [compLegSet, mem_filter, mem_univ, true_and] at hr ⊢
    have hval_t : lam (σ.symm r) = η r := by simpa using (congrFun hsort (σ.symm r)).symm
    rcases hr with ⟨_, hjle, hlt⟩ | ⟨hrgt, hjlt, hle⟩
    · refine ⟨?_, by omega⟩; by_contra hti
      have hle' : η (σ i) ≤ η (σ (σ.symm r)) := hdesc.1 (not_lt.mp hti)
      rw [σ.apply_symm_apply] at hle'; omega
    · have heq_η : η r = η (σ i) := le_antisymm hle (hmono hrgt.le)
      refine ⟨?_, by omega⟩; by_contra hti
      have hle' := hdesc.2 (not_lt.mp hti) (by simpa [σ.apply_symm_apply] using heq_η)
      rw [σ.apply_symm_apply] at hle'; exact not_lt_of_ge hle' hrgt
  · simp only [compLegSet, mem_filter, mem_univ, true_and] at ht ⊢
    have hval_t : η (σ t) = lam t := congrFun hsort t
    have hval_i : η (σ i) = lam i := congrFun hsort i
    have hjt : j < lam t := ht.2; rcases (hlam ht.1.le).lt_or_eq with hlt | heq
    · refine Or.inl ⟨?_, by omega, by omega⟩
      by_contra hge; exact not_le_of_gt (by omega : η (σ t) < η (σ i)) (hmono (not_lt.mp hge))
    · exact Or.inr ⟨lt_of_le_of_ne (hdesc.2 ht.1.le (by rw [hval_t, hval_i, heq]))
        (σ.injective.ne ht.1.ne), by omega, by omega⟩

private lemma card_stab_eq_prod {M : ℕ} {v : Fin M → ℕ} (hv : Antitone v) :
    #{σ : Equiv.Perm (Fin M) | v ∘ ⇑σ = v} =
      ∏ i : Fin M, #{t : Fin M | i ≤ t ∧ v t = v i} := by
  induction M with
  | zero =>
    rw [show (univ.filter fun σ : Equiv.Perm (Fin 0) ↦ v ∘ ⇑σ = v) = univ by
      ext σ; simp [Subsingleton.elim (v ∘ ⇑σ) v], Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]; simp
  | succ M ih =>
    let S := univ.filter fun σ : Equiv.Perm (Fin (M + 1)) ↦ v ∘ ⇑σ = v
    let T0 := univ.filter fun t : Fin (M + 1) ↦ (0 : Fin (M + 1)) ≤ t ∧ v t = v 0
    let v' : Fin M → ℕ := v ∘ Fin.succ
    have hv' : Antitone v' := fun _ _ hab ↦ hv (Fin.succ_le_succ_iff.mpr hab)
    let S' := univ.filter fun τ : Equiv.Perm (Fin M) ↦ v' ∘ ⇑τ = v'
    have hmaps : ∀ σ ∈ S, σ 0 ∈ T0 := fun σ hσ ↦
      mem_filter.mpr ⟨mem_univ _, Fin.zero_le _, congrFun (mem_filter.mp hσ).2 0⟩
    have hfib : ∀ j ∈ T0, #{σ ∈ S | σ 0 = j} = S'.card := fun j hj ↦ by
      have hvj : v j = v 0 := (mem_filter.mp hj).2.2
      let sw : Equiv.Perm (Fin (M + 1)) := Equiv.swap 0 j
      have hv_sw : v ∘ ⇑sw = v := funext fun k ↦ by
        dsimp [sw]; by_cases hk0 : k = 0; · subst hk0; simp [hvj]
        by_cases hkj : k = j; · subst hkj; simp [hvj]
        simp [Equiv.swap_apply_of_ne_of_ne hk0 hkj]
      have hfst0 : ∀ p : Equiv.Perm (Fin (M + 1)), p 0 = 0 →
          (Equiv.Perm.decomposeFin p).1 = 0 := fun p hp0 ↦ by
        have h := congrArg (fun q : Equiv.Perm (Fin (M + 1)) ↦ q 0)
          (Equiv.Perm.decomposeFin.symm_apply_apply p)
        rwa [Equiv.Perm.decomposeFin_symm_apply_zero, hp0] at h
      refine Finset.card_bij (fun σ _ ↦ (Equiv.Perm.decomposeFin (sw * σ)).2)
        (fun σ hσ ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun τ hτ ↦ ?_)
      · obtain ⟨hS, hσ0⟩ := mem_filter.mp hσ
        have hsw0 : (Equiv.Perm.decomposeFin (sw * σ)).1 = 0 := hfst0 _ (by simp [sw, hσ0])
        simp only [S', mem_filter, mem_univ, true_and]; ext k
        have hk := congrArg (fun p : Equiv.Perm (Fin (M + 1)) ↦ p k.succ)
          (Equiv.Perm.decomposeFin.symm_apply_apply (sw * σ))
        rw [Equiv.Perm.decomposeFin_symm_apply_succ, hsw0, Equiv.swap_self, Equiv.refl_apply] at hk
        change v (((Equiv.Perm.decomposeFin (sw * σ)).2 k).succ) = v k.succ
        rw [hk]; exact (congrFun hv_sw (σ k.succ)).trans (congrFun (mem_filter.mp hS).2 k.succ)
      · exact mul_left_cancel (Equiv.Perm.decomposeFin.injective (Prod.ext
          ((hfst0 (sw * a) (by simp [sw, (mem_filter.mp ha).2])).trans
            (hfst0 (sw * b) (by simp [sw, (mem_filter.mp hb).2])).symm) hab))
      · simp only [S', mem_filter, mem_univ, true_and] at hτ
        let ρ : Equiv.Perm (Fin (M + 1)) := sw * Equiv.Perm.decomposeFin.symm (0, τ)
        refine ⟨ρ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · ext k; refine Fin.cases (by simp [ρ, sw, hvj]) (fun m ↦ ?_) k
          change v (sw ((Equiv.Perm.decomposeFin.symm (0, τ)) m.succ)) = v m.succ
          rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
          exact (congrFun hv_sw (τ m).succ).trans (congrFun hτ m)
        · simp [ρ, sw]
        · rw [show sw * ρ = Equiv.Perm.decomposeFin.symm (0, τ) by
            dsimp [ρ]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul],
            Equiv.Perm.decomposeFin.apply_symm_apply]
    change S.card = _
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul, ih hv', Fin.prod_univ_succ]; congr 1
    refine Finset.prod_congr rfl fun k _ ↦ Finset.card_bij (fun t _ ↦ t.succ)
      (fun t ht ↦ by simpa [Fin.succ_le_succ_iff, v'] using ht)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h) fun t ht ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at ht
    have ht_ne0 : t ≠ 0 := fun h ↦ by subst h; exact absurd ht.1 (by simp)
    obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero ht_ne0
    exact ⟨m, mem_filter.mpr ⟨mem_univ _, Fin.succ_le_succ_iff.mp ht.1, ht.2⟩, rfl⟩

private lemma symmJackEvalProd_eq_orbit_mul_rev {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {lam : Fin N → ℕ} (hlam : Antitone lam) :
    symmJackEvalProd N θ lam =
      ((compOrbit lam).card : ℝ) * nonsymmJackEvalProd N θ (lam ∘ ⇑Fin.revPerm) := by
  let η := lam ∘ ⇑Fin.revPerm; let σ := Tuple.sortDesc η
  have hsort : η ∘ ⇑σ = lam := compSortDesc_revPerm hlam
  let tailNum : Fin N → ℕ → ℝ := fun i j ↦
    (N : ℝ) * θ + ((j + 1 : ℕ) : ℝ) - θ * (i.val : ℝ)
  let tailDen : Fin N → ℕ → ℝ := fun i j ↦
    (compArm lam (i, j) : ℝ) + θ * (#{t : Fin N | i < t ∧ j < lam t} : ℝ) + θ
  let rowTail : Fin N → ℝ := fun i ↦
    if lam i = 0 then 1 else ∏ j ∈ Finset.range (lam i - 1), tailNum i j / tailDen i j
  let rowHead : Fin N → ℝ := fun i ↦ if lam i = 0 then 1 else
    ((N : ℝ) - (i.val : ℝ)) / ((#{t : Fin N | i ≤ t ∧ lam t = lam i} : ℝ))
  have hE_rows : nonsymmJackEvalProd N θ η = ∏ i : Fin N, rowTail i := by
    rw [nonsymmJackEvalProd_eq_prod_rows, ← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [compRowProd, rowTail]
    have hηi : η (σ i) = lam i := congrFun hsort i; rw [hηi, compColeg_sortDesc_eq_val η i]
    by_cases h0 : lam i = 0; · simp [h0]
    rw [ite_eq_right h0]; have hpos : 0 < lam i := Nat.pos_of_ne_zero h0
    have hm1 : lam i - 1 + 1 = lam i := Nat.sub_add_cancel hpos
    conv_lhs => rw [← hm1]
    set m := lam i - 1; set top : ℝ := ((m + 1 : ℕ) : ℝ) + θ * ((N - i.val : ℕ) : ℝ)
    have hnum : ∏ j ∈ Finset.range (m + 1), (((j : ℝ) + 1) + θ * ((N - i.val : ℕ) : ℝ)) =
        (∏ j ∈ Finset.range m, tailNum i j) * top := by
      rw [Finset.prod_range_succ]; congr 1
      · exact Finset.prod_congr rfl fun j _ ↦ by
          dsimp [tailNum]; rw [Nat.cast_sub i.isLt.le, Nat.cast_add, Nat.cast_one]; ring
      · dsimp [top]; rw [Nat.cast_add, Nat.cast_one]
    have hden : ∏ j ∈ Finset.range (m + 1),
          (((compArm η (σ i, j) : ℝ) + 1) + θ * ((compLeg η (σ i, j) : ℝ) + 1)) =
        top * ∏ j ∈ Finset.range m, tailDen i j := by
      rw [Finset.prod_range_succ', mul_comm]; congr 1
      · dsimp only [top]
        rw [(by exact_mod_cast (show compArm η (σ i, 0) + 1 = m + 1 by
            dsimp [compArm]; rw [hηi]) :
            (compArm η (σ i, 0) : ℝ) + 1 = ((m + 1 : ℕ) : ℝ)),
          (by exact_mod_cast compLeg_rev_sortDesc_zero hlam i hpos :
            ((compLeg η (σ i, 0) : ℝ) + 1) = ((N - i.val : ℕ) : ℝ))]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj; dsimp only [tailDen]
        rw [(by exact_mod_cast (show compArm η (σ i, j + 1) + 1 = compArm lam (i, j) by
            dsimp [compArm]; rw [hηi]; omega) :
            (compArm η (σ i, j + 1) : ℝ) + 1 = (compArm lam (i, j) : ℝ)),
          show compLeg η (σ i, j + 1) = #{t : Fin N | i < t ∧ j < lam t} from
            compLeg_rev_sortDesc_succ hlam i (by omega)]; ring
    have htop_ne : top ≠ 0 := by
      dsimp [top]; have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith [mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) (N - i.val))]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, hnum, hden,
      mul_comm top, mul_div_mul_right _ _ htop_ne]
  have hP_rows : symmJackEvalProd N θ lam =
      (∏ i : Fin N, rowHead i) * ∏ i : Fin N, rowTail i := by
    rw [symmJackEvalProd, prod_compCells_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [rowHead, rowTail]
    by_cases h0 : lam i = 0; · simp [h0]
    rw [ite_eq_right h0, ite_eq_right h0]
    have hm1 : lam i - 1 + 1 = lam i := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
    conv_lhs => rw [← hm1]
    set m := lam i - 1
    have hnum : ∏ j ∈ Finset.range (m + 1), ((N : ℝ) * θ + (j : ℝ) - θ * (i.val : ℝ)) =
        (θ * ((N : ℝ) - (i.val : ℝ))) * ∏ j ∈ Finset.range m, tailNum i j := by
      rw [Finset.prod_range_succ', mul_comm]; congr 1; simp; ring
    have hden : ∏ j ∈ Finset.range (m + 1), tailDen i j =
        (θ * (#{t : Fin N | i ≤ t ∧ lam t = lam i} : ℝ)) *
          ∏ j ∈ Finset.range m, tailDen i j := by
      rw [Finset.prod_range_succ, mul_comm]; congr 1; dsimp only [tailDen]
      have hl_end : #{t : Fin N | i < t ∧ m < lam t} + 1 =
          #{t : Fin N | i ≤ t ∧ lam t = lam i} := by
        rw [show univ.filter (fun t : Fin N ↦ i ≤ t ∧ lam t = lam i) =
            insert i (univ.filter fun t : Fin N ↦ i < t ∧ m < lam t) by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_insert]
          refine ⟨fun ⟨hle, heq⟩ ↦
            hle.eq_or_lt.imp Eq.symm fun hlt ↦ ⟨hlt, by omega⟩, ?_⟩
          rintro (rfl | ⟨hlt, _⟩)
          all_goals first | exact ⟨le_rfl, rfl⟩ |
            exact ⟨hlt.le, le_antisymm (hlam hlt.le) (by omega)⟩,
          Finset.card_insert_of_notMem (by simp)]
      rw [show compArm lam (i, m) = 0 by dsimp [compArm]; omega, Nat.cast_zero, zero_add,
        ← (by exact_mod_cast hl_end : ((#{t : Fin N | i < t ∧ m < lam t} : ℝ) + 1) =
              (#{t : Fin N | i ≤ t ∧ lam t = lam i} : ℝ))]; ring
    change (∏ j ∈ Finset.range (m + 1),
        ((N : ℝ) * θ + (j : ℝ) - θ * (i.val : ℝ)) / tailDen i j) = _
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, hnum, hden, mul_div_mul_comm,
      mul_div_mul_left _ _ hθ.ne']
  have horb_prod : ((compOrbit lam).card : ℝ) = ∏ i : Fin N, rowHead i := by
    let Stab0 := univ.filter fun σ : Equiv.Perm (Fin N) ↦ lam ∘ ⇑σ = lam
    have hnum_fac : ∏ i : Fin N, ((N : ℝ) - (i.val : ℝ)) = (N.factorial : ℝ) := by
      have hnat : ∀ K : ℕ, ∏ i : Fin K, (K - i.val) = K.factorial := fun K ↦ by
        induction K with
        | zero => simp
        | succ M ih =>
          rw [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero, Nat.factorial_succ, ← ih]
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.val_succ]; omega
      rw [← hnat N, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i _ ↦ (Nat.cast_sub i.isLt.le).symm
    have hzero_factors : ∏ i : Fin N,
          (((N : ℝ) - (i.val : ℝ)) / ((#{t : Fin N | i ≤ t ∧ lam t = lam i} : ℝ))) =
        ∏ i : Fin N, rowHead i := Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [rowHead]; by_cases h0 : lam i = 0
      · have hset : univ.filter (fun t : Fin N ↦ i ≤ t ∧ lam t = lam i) = Ici i := by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_Ici, h0]
          exact ⟨fun h ↦ h.1, fun hle ↦ ⟨hle, Nat.eq_zero_of_le_zero (h0 ▸ hlam hle)⟩⟩
        rw [ite_eq_left h0, hset, ← Finset.card_image_of_injective _ Fin.val_injective,
          show (Ici i).image Fin.val = Finset.Ico i.val N by
            ext a; simp only [mem_image, mem_Ici, Fin.le_def, Finset.mem_Ico]
            exact ⟨fun ⟨t, ht, hta⟩ ↦ ⟨hta ▸ ht, hta ▸ t.isLt⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨a, h2⟩, h1, rfl⟩⟩,
          Nat.card_Ico, Nat.cast_sub i.isLt.le]
        exact div_self (by linarith [show (i.val : ℝ) < (N : ℝ) by exact_mod_cast i.isLt])
      · rw [ite_eq_right h0]
    have hstab0_ne : (Stab0.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, by simp [Stab0]⟩).ne'
    rw [← hzero_factors, Finset.prod_div_distrib, hnum_fac,
      (by exact_mod_cast (card_stab_eq_prod hlam).symm :
        ∏ i : Fin N, (#{t : Fin N | i ≤ t ∧ lam t = lam i} : ℝ) = (Stab0.card : ℝ)),
      ← (by exact_mod_cast card_compOrbit_mul_card_stab lam 1 :
        ((compOrbit lam).card : ℝ) * (Stab0.card : ℝ) = (N.factorial : ℝ)),
      mul_div_cancel_right₀ _ hstab0_ne]
  rw [hP_rows, hE_rows, horb_prod]

/-- **Principal evaluation of symmetric Jack polynomials** (tuple-indexed): for any $N \in
\mathbb{N}$, $\theta > 0$, and antitone $\lambda : \mathrm{Fin}\, N \to \mathbb{N}$,
$P_\lambda(1^N; \theta) = \mathrm{symmJackEvalProd}\, N\, \theta\, \lambda$. -/
theorem eval_one_jackPoly_eq_prod {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam) =
      symmJackEvalProd N θ lam := by
  rw [eval_one_jackPoly_eq_orbit_card_mul hθ hlam, symmJackEvalProd_eq_orbit_mul_rev hθ hlam]

/-- **Principal evaluation of partition-indexed Jack polynomials** (`eqn:jack_evaluation`):
for all $N \in \mathbb{N}$, $\theta > 0$, and $\lambda \vdash n$,
$P_\lambda(1^N; \theta) = \prod_{s \in \lambda} (N\theta + s_2 - \theta s_1) /
(a_\lambda(s) + \theta l_\lambda(s) + \theta)$, holding even when $\ell(\lambda) > N$. -/
theorem eval_one_jackPolyPart_eq_prod (N : ℕ) {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPolyPart N θ lam) =
      ∏ s ∈ (YoungDiagram.ofPartition lam).cells,
        ((N : ℝ) * θ + (s.2 : ℝ) - θ * (s.1 : ℝ)) / jackLowerHook θ lam s := by
  by_cases hcard : lam.parts.card ≤ N
  · rw [jackPolyPart_of_le θ hcard, eval_one_jackPoly_eq_prod hθ (antitone_partTuple N lam)]
    dsimp only [symmJackEvalProd]
    refine Finset.prod_bij (fun s _ ↦ (s.1.val, s.2)) (fun s hs ↦ ?_)
      (fun _ _ _ _ hab ↦ Prod.ext (Fin.ext (Prod.mk.inj hab).1) (Prod.mk.inj hab).2)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition]
      exact mem_compCells_iff.mp hs
    · have hmem : s ∈ YoungDiagram.ofPartition lam := (YoungDiagram.mem_cells s).mp hs
      have hi : s.1 < N := lt_of_lt_of_le (by
        rw [← YoungDiagram.colLen_zero_ofPartition lam]
        exact YoungDiagram.lt_colLen_zero_of_mem hmem) hcard
      have hj := YoungDiagram.mem_iff_lt_rowLen.mp hmem; rw [YoungDiagram.rowLen_ofPartition] at hj
      exact ⟨(⟨s.1, hi⟩, s.2), mem_compCells_iff.mpr hj, rfl⟩
    · rw [jackLowerHook_eq_lowerHookLength, PaperLib.YoungDiagram.lowerHookLength_def,
        YoungDiagram.armLength_def, YoungDiagram.legLength_def, YoungDiagram.rowLen_ofPartition]
      push_cast
      have hmem_yd : (s.1.val, s.2) ∈ YoungDiagram.ofPartition lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition]
        exact mem_compCells_iff.mp hs
      have hcol_le : (YoungDiagram.ofPartition lam).colLen s.2 ≤ N :=
        ((YoungDiagram.ofPartition lam).colLen_anti 0 s.2 (Nat.zero_le s.2)).trans
          ((YoungDiagram.colLen_zero_ofPartition lam).trans_le hcard)
      have hs1_lt_col := YoungDiagram.mem_iff_lt_colLen.mp hmem_yd
      have hleg : (#{r : Fin N | s.1 < r ∧ s.2 < partTuple N lam r} : ℝ) =
          (((YoungDiagram.ofPartition lam).colLen s.2 - s.1.val - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by
          rw [← Finset.card_image_of_injective _ Fin.val_injective,
            show (univ.filter fun r : Fin N ↦ s.1 < r ∧ s.2 < partTuple N lam r).image Fin.val =
                Finset.Ico (s.1.val + 1) ((YoungDiagram.ofPartition lam).colLen s.2) by
              ext a; simp only [mem_image, mem_filter, mem_univ, true_and, Fin.lt_def,
                Finset.mem_Ico]; constructor
              · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; refine ⟨hr1, ?_⟩
                rwa [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
                  YoungDiagram.rowLen_ofPartition]
              · rintro ⟨ha1, ha2⟩
                refine ⟨⟨a, lt_of_lt_of_le ha2 hcol_le⟩, ⟨ha1, ?_⟩, rfl⟩
                have hmem_a := YoungDiagram.mem_iff_lt_colLen.mpr ha2
                rwa [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition] at hmem_a,
            Nat.card_Ico]; omega)
      rw [← hleg]; simp only [compArm, partTuple_def]; ring
  · rw [jackPolyPart_of_lt θ (not_le.mp hcard), map_zero, Finset.prod_div_distrib,
      ← jackContentProd_def, jackContentProd_eq_zero_of_lt θ (not_le.mp hcard), zero_div]

/-- Nonvanishing characterization: $P_\lambda(1^N; \theta) \ne 0 \iff \ell(\lambda) \le N$. -/
theorem eval_one_jackPolyPart_ne_zero_iff {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPolyPart N θ lam) ≠ 0 ↔
      lam.parts.card ≤ N := by
  refine ⟨fun hne ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt; rw [jackPolyPart_of_lt θ (not_le.mp hgt), map_zero] at hne; exact hne rfl
  · rw [eval_one_jackPolyPart_eq_prod N hθ lam, Finset.prod_div_distrib, ← jackContentProd_def]
    exact div_ne_zero (jackContentProd_pos hθ hle).ne'
      (Finset.prod_pos fun s _ ↦ jackLowerHook_pos hθ lam s).ne'

end PrincipalEvaluation

/-! ### 3. Exact Plancherel Specialization of Symmetric Jack Polynomials -/
namespace SymmetricFunction
section PlancherelSpecialization
open PaperLib.SymmetricFunction
private lemma aeval_const_of_isHomogeneous {N n : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous n) (c : ℝ) :
    aeval (fun _ : Fin N ↦ c) P = c ^ n * MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i : Fin N, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hd)
  rw [aeval_monomial, eval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum, hdeg, mul_comm]

private lemma tendsto_thomaSpec_uniform_pureAlpha {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t)
    (x : SymmetricFunction ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ thomaSpec θ
        (ThomaCone.pureAlpha (fun _ : Fin (m + 1) ↦ t / (((m + 1 : ℕ) : ℝ) * θ))
          (fun _ ↦ div_nonneg ht (mul_nonneg (Nat.cast_nonneg _) hθ.le))) x) Filter.atTop
      (nhds (thomaSpec θ (ThomaCone.plancherel (t / θ) (div_nonneg ht hθ.le)) x)) := by
  let ω : ℕ → ThomaCone := fun m ↦
    ThomaCone.pureAlpha (fun _ : Fin (m + 1) ↦ t / (((m + 1 : ℕ) : ℝ) * θ))
      (fun _ ↦ div_nonneg ht (mul_nonneg (Nat.cast_nonneg _) hθ.le))
  let ω0 : ThomaCone := ThomaCone.plancherel (t / θ) (div_nonneg ht hθ.le)
  have hpsum : ∀ r : ℕ, Filter.Tendsto (fun m : ℕ ↦
        thomaSpec θ (ω m) (DirectSum.of _ (r + 1) (stablePsum ℝ (Nat.succ_ne_zero r))))
      Filter.atTop
      (nhds (thomaSpec θ ω0
        (DirectSum.of _ (r + 1) (stablePsum ℝ (Nat.succ_ne_zero r))))) := fun r ↦ by
    cases r with
    | zero =>
      change Filter.Tendsto
        (fun m : ℕ ↦ thomaSpec θ (ω m) (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)))
        Filter.atTop (nhds (thomaSpec θ ω0 (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))))
      rw [thomaSpec_plancherel θ (div_nonneg ht hθ.le) one_ne_zero, ite_eq_left rfl]
      refine tendsto_const_nhds.congr fun m ↦ Eq.symm ?_
      rw [thomaSpec_of_stablePsum_one, ThomaCone.pureAlpha_delta, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), hθ.ne']
    | succ r' =>
      change Filter.Tendsto (fun m : ℕ ↦ thomaSpec θ (ω m)
          (DirectSum.of _ (r' + 2) (stablePsum ℝ (Nat.succ_ne_zero (r' + 1))))) Filter.atTop
        (nhds (thomaSpec θ ω0
          (DirectSum.of _ (r' + 2) (stablePsum ℝ (Nat.succ_ne_zero (r' + 1))))))
      rw [thomaSpec_plancherel θ (div_nonneg ht hθ.le) (Nat.succ_ne_zero (r' + 1)),
        ite_eq_right (by omega)]
      have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹)
          Filter.atTop (nhds 0) :=
        Filter.Tendsto.inv_tendsto_atTop
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      have hlim0 : Filter.Tendsto
          (fun m : ℕ ↦ (t / θ) ^ (r' + 2) * (((m + 1 : ℕ) : ℝ)⁻¹) ^ (r' + 1))
          Filter.atTop (nhds 0) := by
        simpa [zero_pow (Nat.succ_ne_zero r'), mul_zero] using
          (hinv.pow (r' + 1)).const_mul ((t / θ) ^ (r' + 2))
      refine hlim0.congr fun m ↦ Eq.symm ?_
      rw [thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_of,
        coe_stableSymmetricProj_stablePsum, psum, map_sum]
      simp only [map_pow, aeval_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, div_mul_eq_div_div_swap, div_pow, inv_pow,
        pow_succ ((m + 1 : ℕ) : ℝ) (r' + 1)]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), hθ.ne']
  obtain ⟨p, rfl⟩ := psumAlgHom_surjective ℝ x
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact tendsto_const_nhds
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p r ih => simp only [map_mul, psumAlgHom_X]; exact ih.mul (hpsum r)

/-- **Exact Plancherel specialization of symmetric Jack polynomials** (`eq:planch_1`):
for all $\theta > 0$, $t \ge 0$, and $\lambda \vdash n$,
$P_\lambda(\mathrm{Planch}(t/\theta); \theta) = \prod_{s \in \lambda} t /
(a_\lambda(s) + \theta l_\lambda(s) + \theta)$. -/
theorem thomaSpec_plancherel_stableJackP {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) {n : ℕ}
    (lam : n.Partition) :
    thomaSpec θ (ThomaCone.plancherel (t / θ) (div_nonneg ht hθ.le))
        (SymmetricFunction.stableJackP hθ lam) =
      ∏ s ∈ (YoungDiagram.ofPartition lam).cells, t / jackLowerHook θ lam s := by
  rw [SymmetricFunction.stableJackP_def]
  let c : ℕ → ℝ := fun m ↦ t / (((m + 1 : ℕ) : ℝ) * θ)
  let ω : ℕ → ThomaCone := fun m ↦ ThomaCone.pureAlpha (fun _ : Fin (m + 1) ↦ c m)
      (fun _ ↦ div_nonneg ht (mul_nonneg (Nat.cast_nonneg _) hθ.le))
  have hfin : ∀ m : ℕ, thomaSpec θ (ω m) (DirectSum.of _ n (TauCeti.stableJackP hθ lam)) =
      ∏ s ∈ (YoungDiagram.ofPartition lam).cells,
        (t + c m * ((s.2 : ℝ) - θ * (s.1 : ℝ))) / jackLowerHook θ lam s := fun m ↦ by
    have hhom : (jackPolyPart (m + 1) θ lam).IsHomogeneous n :=
      (mem_symmetricHomogeneousSubmodule.mp
        (jackPolyPart_mem_symmetricHomogeneousSubmodule hθ lam)).2
    rw [thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_of,
      coe_stableSymmetricProj_stableJackP, aeval_const_of_isHomogeneous hhom (c m),
      eval_one_jackPolyPart_eq_prod (m + 1) hθ lam,
      show c m ^ n = ∏ _s ∈ (YoungDiagram.ofPartition lam).cells, c m by
        rw [Finset.prod_const, show ((YoungDiagram.ofPartition lam).cells).card = n from
          YoungDiagram.card_ofPartition lam], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_; rw [← mul_div_assoc]; congr 1
    have hcm : c m * (((m + 1 : ℕ) : ℝ) * θ) = t :=
      div_mul_cancel₀ t (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hθ.ne')
    calc c m * (((m + 1 : ℕ) : ℝ) * θ + (s.2 : ℝ) - θ * (s.1 : ℝ))
        = c m * (((m + 1 : ℕ) : ℝ) * θ) + c m * ((s.2 : ℝ) - θ * (s.1 : ℝ)) := by ring
      _ = t + c m * ((s.2 : ℝ) - θ * (s.1 : ℝ)) := by rw [hcm]
  have hc_lim : Filter.Tendsto c Filter.atTop (nhds 0) := by
    have hden := Filter.Tendsto.atTop_mul_const hθ
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    refine Filter.Tendsto.congr (fun m ↦ (div_eq_mul_inv t _).symm) ?_
    simpa [mul_zero] using (Filter.Tendsto.inv_tendsto_atTop hden).const_mul t
  refine tendsto_nhds_unique (tendsto_thomaSpec_uniform_pureAlpha hθ ht _)
    ((tendsto_finsetProd _ fun s _ ↦ ?_).congr fun m ↦ (hfin m).symm)
  have hnum : Filter.Tendsto (fun m : ℕ ↦ t + c m * ((s.2 : ℝ) - θ * (s.1 : ℝ)))
      Filter.atTop (nhds t) := by
    simpa using tendsto_const_nhds.add (hc_lim.mul_const ((s.2 : ℝ) - θ * (s.1 : ℝ)))
  exact hnum.div_const (jackLowerHook θ lam s)

/-- Explicit `DirectSum.of` form of `thomaSpec_plancherel_stableJackP`. -/
theorem thomaSpec_plancherel_of_stableJackP {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) {n : ℕ}
    (lam : n.Partition) :
    thomaSpec θ (ThomaCone.plancherel (t / θ) (div_nonneg ht hθ.le))
        (DirectSum.of _ n (TauCeti.stableJackP hθ lam)) =
      ∏ s ∈ (YoungDiagram.ofPartition lam).cells, t / jackLowerHook θ lam s := by
  rw [← SymmetricFunction.stableJackP_def, thomaSpec_plancherel_stableJackP hθ ht lam]

/-- Strict positivity of $P_\lambda(\mathrm{Planch}(t/\theta); \theta)$ for $t > 0, \theta > 0$. -/
theorem thomaSpec_plancherel_stableJackP_pos {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) {n : ℕ}
    (lam : n.Partition) :
    0 < thomaSpec θ (ThomaCone.plancherel (t / θ) (div_nonneg ht.le hθ.le))
        (SymmetricFunction.stableJackP hθ lam) := by
  rw [thomaSpec_plancherel_stableJackP hθ ht.le lam]
  exact Finset.prod_pos fun s _ ↦ div_pos ht (jackLowerHook_pos hθ lam s)

end PlancherelSpecialization
end SymmetricFunction
end TauCeti
