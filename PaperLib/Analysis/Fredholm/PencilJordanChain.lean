module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.RowRank

/-!
# Jordan Chains of Symmetric-at-Zero Operator Pencils

This module develops the algebraic and Fredholm-alternative theory of Jordan chains for formal
operator pencils $M : \mathbb{N} \to \mathrm{End}_{\mathbb{R}}(E)$ (representing Taylor
coefficients $M_j = \frac{1}{j!} L^{(j)}(\lambda_*)$ of a smooth operator family $L(\lambda)$),
following the multiplicity and termination theory of Magnus (1976), Rabier (1989), and
L\'opez-G\'omez & Mora-Corral (2007):

1. **Jordan chains and obstructions** (`LinearMap.IsPencilJordanChain`,
   `LinearMap.pencilJordanObstruction`): characterization of length-$m$ Jordan chains via the
   convolution system $\sum_{j=0}^{r} M_j \xi_{r-j} = 0$ for $r < m$, explicit small-length
   expansions ($m = 0, 1, 4$), and equivalence of extending a length-$m$ chain by $\xi_m$ with
   solving $M_0 \xi_m = -\sum_{j=1}^{m} M_j \xi_{m-j}$.
2. **Chain-shift decomposition and obstruction gauge invariance**
   (`LinearMap.IsPencilJordanChain.exists_sub_eq_sum_smul`,
   `LinearMap.pencilJordanObstruction_sub_mem_range`,
   `LinearMap.pencilJordanObstruction_pairing_eq`,
   `LinearMap.pencilJordanObstruction_four_pairing_eq`): when
   $\ker M_0 = \mathbb{R} \xi_0$, any two length-$m$ Jordan chains starting at $\xi_0$ differ by
   a lower-triangular linear combination of earlier chain elements, so their length-$(m+1)$
   obstructions differ by an element of $\mathrm{ran}\, M_0$. When $M_0$ is symmetric with
   respect to a symmetric bilinear form $B$, the pairing $B(\xi_0, \cdot)$ of the obstruction is
   independent of the choice of chain.
3. **Fredholm-alternative termination and Taylor-map bridge**
   (`LinearMap.exists_extend_isPencilJordanChain_iff`,
   `LinearMap.isMaximalJordanChain_iff_pairing_ne_zero`,
   `LinearMap.isMaximalJordanChain_four_iff`, `LinearMap.pencilTaylorMap`): under the Fredholm
   range condition $\mathrm{ran}\, M_0 = \{y : B(\xi_0, y) = 0\}$, a length-$m$ chain starting at
   $\xi_0$ cannot be continued to length $m + 1$ (from any chain starting at $\xi_0$) if and only
   if $B(\xi_0, \mathrm{obs}_m(M, \xi)) \neq 0$, specialized to $m = 4$ and bridged to
   $M_j = \frac{1}{j!} L^{(j)}(\lambda_*)$ via `iteratedDeriv`.
4. **Concrete witnesses and symmetry sharpness**
   (`LinearMap.exists_finFour_maximalJordanChain_four`,
   `LinearMap.exists_pencilJordanObstruction_pairing_ne_of_not_symm`): a non-trivial
   $4 \times 4$ operator pencil over $\mathbb{R}^4$ terminating at maximal Jordan chain
   length $4$, and a $2 \times 2$ sharpness counterexample demonstrating that obstruction pairing
   invariance fails when $M_0$ is not symmetric with respect to $B$.

## Main declarations

* `LinearMap.IsPencilJordanChain`, `LinearMap.isPencilJordanChain_def`,
  `LinearMap.isPencilJordanChain_iff`, `LinearMap.isPencilJordanChain_zero`,
  `LinearMap.isPencilJordanChain_one_iff`, `LinearMap.isPencilJordanChain_succ_iff`,
  `LinearMap.isPencilJordanChain_four_iff`
* `LinearMap.pencilJordanObstruction`, `LinearMap.pencilJordanObstruction_def`,
  `LinearMap.pencilJordanObstruction_apply`, `LinearMap.pencilJordanObstruction_four`
* `LinearMap.IsPencilJordanChain.exists_sub_eq_sum_smul`,
  `LinearMap.pencilJordanObstruction_sub_mem_range`,
  `LinearMap.pencilJordanObstruction_pairing_eq`,
  `LinearMap.pencilJordanObstruction_four_pairing_eq`
* `LinearMap.exists_extend_isPencilJordanChain_iff`,
  `LinearMap.isMaximalJordanChain_iff_pairing_ne_zero`,
  `LinearMap.isMaximalJordanChain_four_iff`
* `LinearMap.pencilTaylorMap`, `LinearMap.pencilTaylorMap_def`,
  `LinearMap.pencilTaylorMap_apply`, `LinearMap.pencilTaylorMap_zero`,
  `LinearMap.pencilTaylorMap_one`, `LinearMap.pencilTaylorMap_two`,
  `LinearMap.pencilTaylorMap_three`, `LinearMap.pencilTaylorMap_four`,
  `LinearMap.pencilTaylorMap_poly_zero`
* `LinearMap.exists_finFour_maximalJordanChain_four`,
  `LinearMap.exists_pencilJordanObstruction_pairing_ne_of_not_symm`

## References

* Thomas J. Bridges, David J. B. Lloyd, Daniel J. Ratliff, Patrick Sprenger, *Heteroclinic
  connections between finite-amplitude periodic orbits emerging from a codimension two
  singularity*, arXiv:2602.05680 (2026) (source licensed under CC BY 4.0).
-/

open scoped ContDiff

public section

namespace LinearMap

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A sequence `ξ : ℕ → E` is a **Jordan chain of length `m`** for a formal operator pencil
`M : ℕ → E →ₗ[ℝ] E` if `∑ j ∈ Finset.range (r + 1), M j (ξ (r - j)) = 0` for all `r < m`. -/
def IsPencilJordanChain (M : ℕ → E →ₗ[ℝ] E) (m : ℕ) (ξ : ℕ → E) : Prop :=
  ∀ r < m, ∑ j ∈ Finset.range (r + 1), M j (ξ (r - j)) = 0

/-- Definitional unfolding of `LinearMap.IsPencilJordanChain`. -/
theorem isPencilJordanChain_def (M : ℕ → E →ₗ[ℝ] E) (m : ℕ) (ξ : ℕ → E) :
    IsPencilJordanChain M m ξ ↔
      ∀ r < m, ∑ j ∈ Finset.range (r + 1), M j (ξ (r - j)) = 0 :=
  Iff.rfl

/-- Characterization of `LinearMap.IsPencilJordanChain`. -/
@[simp]
theorem isPencilJordanChain_iff (M : ℕ → E →ₗ[ℝ] E) (m : ℕ) (ξ : ℕ → E) :
    IsPencilJordanChain M m ξ ↔
      ∀ r < m, ∑ j ∈ Finset.range (r + 1), M j (ξ (r - j)) = 0 :=
  Iff.rfl

/-- Every sequence is vacuously a Jordan chain of length `0`. -/
theorem isPencilJordanChain_zero (M : ℕ → E →ₗ[ℝ] E) (ξ : ℕ → E) :
    IsPencilJordanChain M 0 ξ :=
  fun _ hr ↦ absurd hr (Nat.not_lt_zero _)

/-- A sequence `ξ` is a Jordan chain of length `1` for `M` iff `M 0 (ξ 0) = 0`. -/
theorem isPencilJordanChain_one_iff (M : ℕ → E →ₗ[ℝ] E) (ξ : ℕ → E) :
    IsPencilJordanChain M 1 ξ ↔ M 0 (ξ 0) = 0 := by
  simp

/-- Any prefix of a Jordan chain of length `n` is a Jordan chain of length `m ≤ n`. -/
theorem IsPencilJordanChain.mono {M : ℕ → E →ₗ[ℝ] E} {m n : ℕ} {ξ : ℕ → E}
    (hmn : m ≤ n) (h : IsPencilJordanChain M n ξ) : IsPencilJordanChain M m ξ :=
  fun r hr ↦ h r (lt_of_lt_of_le hr hmn)

/-- `IsPencilJordanChain M m` depends only on values at indices `< m`. -/
theorem isPencilJordanChain_congr {M : ℕ → E →ₗ[ℝ] E} {m : ℕ} {ξ ξ' : ℕ → E}
    (h : ∀ r < m, ξ' r = ξ r) :
    IsPencilJordanChain M m ξ' ↔ IsPencilJordanChain M m ξ := by
  refine forall₂_congr fun r hr ↦ ?_
  have hsum : (∑ j ∈ Finset.range (r + 1), M j (ξ' (r - j))) =
      ∑ j ∈ Finset.range (r + 1), M j (ξ (r - j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h (r - j) (by omega)]
  rw [hsum]

/-- The **length-`(m + 1)` obstruction** to extending a Jordan chain `ξ` for `M`, namely
`- ∑ j ∈ Finset.Icc 1 m, M j (ξ (m - j))`. -/
def pencilJordanObstruction (M : ℕ → E →ₗ[ℝ] E) (m : ℕ) (ξ : ℕ → E) : E :=
  -∑ j ∈ Finset.Icc 1 m, M j (ξ (m - j))

/-- Unapplied definitional equality for `LinearMap.pencilJordanObstruction`. -/
theorem pencilJordanObstruction_def :
    (pencilJordanObstruction : (ℕ → E →ₗ[ℝ] E) → ℕ → (ℕ → E) → E) =
      fun M m ξ ↦ -∑ j ∈ Finset.Icc 1 m, M j (ξ (m - j)) := by
  rfl

/-- Applied formula for `LinearMap.pencilJordanObstruction`. -/
@[simp]
theorem pencilJordanObstruction_apply (M : ℕ → E →ₗ[ℝ] E) (m : ℕ) (ξ : ℕ → E) :
    pencilJordanObstruction M m ξ = -∑ j ∈ Finset.Icc 1 m, M j (ξ (m - j)) := by
  rfl

/-- The obstruction at length `0` is `0`. -/
theorem pencilJordanObstruction_zero (M : ℕ → E →ₗ[ℝ] E) (ξ : ℕ → E) :
    pencilJordanObstruction M 0 ξ = 0 := by
  simp

/-- `pencilJordanObstruction M m` depends only on values at indices `< m`. -/
theorem pencilJordanObstruction_congr {M : ℕ → E →ₗ[ℝ] E} {m : ℕ} {ξ ξ' : ℕ → E}
    (h : ∀ r < m, ξ' r = ξ r) :
    pencilJordanObstruction M m ξ' = pencilJordanObstruction M m ξ := by
  simp only [pencilJordanObstruction_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [h (m - j) (by omega)]

omit [Module ℝ E] in
private theorem sum_range_succ_eq_zero_add_Icc (f : ℕ → E) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 m, f j := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  rfl

/-- Explicit formula for the length-5 obstruction `pencilJordanObstruction M 4 ξ`. -/
theorem pencilJordanObstruction_four (M : ℕ → E →ₗ[ℝ] E) (ξ : ℕ → E) :
    pencilJordanObstruction M 4 ξ =
      -M 1 (ξ 3) - M 2 (ξ 2) - M 3 (ξ 1) - M 4 (ξ 0) := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [pencilJordanObstruction_apply, hIcc]
  simp [sub_eq_add_neg]
  abel

/-- Extending a Jordan chain from length `m` to length `m + 1` holds iff `ξ` is a length-`m`
chain and `M 0 (ξ m) = pencilJordanObstruction M m ξ`. -/
theorem isPencilJordanChain_succ_iff (M : ℕ → E →ₗ[ℝ] E) (m : ℕ) (ξ : ℕ → E) :
    IsPencilJordanChain M (m + 1) ξ ↔
      IsPencilJordanChain M m ξ ∧ M 0 (ξ m) = pencilJordanObstruction M m ξ := by
  rw [isPencilJordanChain_iff, isPencilJordanChain_iff, pencilJordanObstruction_apply]
  constructor
  · intro h
    refine ⟨fun r hr ↦ h r (Nat.lt_succ_of_lt hr), ?_⟩
    have hm := h m (Nat.lt_succ_self m)
    rw [sum_range_succ_eq_zero_add_Icc, Nat.sub_zero] at hm
    exact eq_neg_iff_add_eq_zero.mpr hm
  · rintro ⟨hm, heq⟩ r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact hm r hlt
    · rw [sum_range_succ_eq_zero_add_Icc, Nat.sub_zero]
      exact eq_neg_iff_add_eq_zero.mp heq

/-- Extending an existing length-`m` Jordan chain `ξ` to length `m + 1` is equivalent to solving
`M 0 (ξ m) = pencilJordanObstruction M m ξ`. -/
theorem isPencilJordanChain_succ_iff_of_isPencilJordanChain {M : ℕ → E →ₗ[ℝ] E} {m : ℕ}
    {ξ : ℕ → E} (h : IsPencilJordanChain M m ξ) :
    IsPencilJordanChain M (m + 1) ξ ↔ M 0 (ξ m) = pencilJordanObstruction M m ξ := by
  rw [isPencilJordanChain_succ_iff]
  exact and_iff_right h

/-- Explicit characterization of a length-4 Jordan chain `(ξ 0, ξ 1, ξ 2, ξ 3)`. -/
theorem isPencilJordanChain_four_iff (M : ℕ → E →ₗ[ℝ] E) (ξ : ℕ → E) :
    IsPencilJordanChain M 4 ξ ↔
      M 0 (ξ 0) = 0 ∧
      M 0 (ξ 1) = -M 1 (ξ 0) ∧
      M 0 (ξ 2) = -M 1 (ξ 1) - M 2 (ξ 0) ∧
      M 0 (ξ 3) = -M 1 (ξ 2) - M 2 (ξ 1) - M 3 (ξ 0) := by
  rw [isPencilJordanChain_iff]
  constructor
  · intro h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    have h3 := h 3 (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, show (1 - 1 : ℕ) = 0 by rfl, show (2 - 1 : ℕ) = 1 by rfl,
      show (3 - 1 : ℕ) = 2 by rfl] at h0 h1 h2 h3
    refine ⟨h0, eq_neg_iff_add_eq_zero.mpr h1, ?_, ?_⟩
    · rw [← sub_zero (M 0 (ξ 2)), ← h2]
      abel
    · rw [← sub_zero (M 0 (ξ 3)), ← h3]
      abel
  · rintro ⟨h0, h1, h2, h3⟩ r hr
    interval_cases r
    · simpa using h0
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, show (1 - 1 : ℕ) = 0 by rfl, h1]
      abel
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, show (2 - 1 : ℕ) = 1 by rfl, h2]
      abel
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, show (3 - 1 : ℕ) = 2 by rfl, h3]
      abel

end Definitions

section ChainShiftInvariance

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [Module ℝ E] in
private theorem sum_Icc_sum_Icc_sub_eq (m : ℕ) (f : ℕ → ℕ → E) :
    ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - j), f i j =
      ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Icc 1 (m - i), f i j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
    omega
  · intro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Sigma.ext h.2 (heq_of_eq h.1)
  · intro ⟨i, j⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hq
    refine ⟨⟨j, i⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    omega
  · intro ⟨j, i⟩ _
    rfl

private theorem chainShift_coeffs_aux {M : ℕ → E →ₗ[ℝ] E} {m : ℕ} {ξ ξ' : ℕ → E} {ξ₀ : E}
    (hker : LinearMap.ker (M 0) = Submodule.span ℝ {ξ₀})
    (hξ : IsPencilJordanChain M m ξ) (hξ' : IsPencilJordanChain M m ξ')
    (h0 : ξ 0 = ξ₀) (h0' : ξ' 0 = ξ₀) :
    ∀ n ≤ m, ∃ c : ℕ → ℝ, c 0 = 0 ∧
      ∀ r < n, ξ' r - ξ r = ∑ i ∈ Finset.Icc 1 r, c i • ξ (r - i) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ ↦ 0, rfl, fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hn
    obtain ⟨c, hc0, hIH⟩ := ih (Nat.le_of_succ_le hn)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨c, hc0, fun r hr ↦ ?_⟩
      have hr0 : r = 0 := Nat.lt_one_iff.mp hr
      subst hr0
      simp [h0, h0']
    · let w : E := ξ' n - ξ n - ∑ i ∈ Finset.Ico 1 n, c i • ξ (n - i)
      have hM0_w : M 0 w = 0 := by
        have hξn : M 0 (ξ n) = pencilJordanObstruction M n ξ :=
          (isPencilJordanChain_succ_iff M n ξ).mp (hξ.mono hn) |>.2
        have hξ'n : M 0 (ξ' n) = pencilJordanObstruction M n ξ' :=
          (isPencilJordanChain_succ_iff M n ξ').mp (hξ'.mono hn) |>.2
        have hdiff : M 0 (ξ' n - ξ n) =
            -∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (n - j),
              c i • M j (ξ (n - i - j)) := by
          rw [map_sub, hξ'n, hξn, pencilJordanObstruction_apply, pencilJordanObstruction_apply,
            show (-∑ j ∈ Finset.Icc 1 n, M j (ξ' (n - j))) -
                (-∑ j ∈ Finset.Icc 1 n, M j (ξ (n - j))) =
              -(∑ j ∈ Finset.Icc 1 n, M j (ξ' (n - j)) -
                ∑ j ∈ Finset.Icc 1 n, M j (ξ (n - j))) by abel,
            ← Finset.sum_sub_distrib, neg_inj]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [← map_sub, hIH (n - j) (by omega), map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, Nat.sub_right_comm]
        have htail : M 0 (∑ i ∈ Finset.Ico 1 n, c i • ξ (n - i)) =
            -∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Icc 1 (n - i),
              c i • M j (ξ (n - i - j)) := by
          rw [map_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          have hξ_sub : M 0 (ξ (n - i)) = pencilJordanObstruction M (n - i) ξ :=
            (isPencilJordanChain_succ_iff M (n - i) ξ).mp (hξ.mono (by omega)) |>.2
          rw [map_smul, hξ_sub, pencilJordanObstruction_apply, smul_neg, neg_inj, Finset.smul_sum]
        have hswap := sum_Icc_sum_Icc_sub_eq n (fun i j ↦ c i • M j (ξ (n - i - j)))
        dsimp only [w]
        rw [map_sub, hdiff, htail, hswap, sub_self]
      have hw_mem : w ∈ Submodule.span ℝ ({ξ₀} : Set E) := hker ▸ LinearMap.mem_ker.mpr hM0_w
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw_mem
      refine ⟨Function.update c n a, ?_, fun r hr ↦ ?_⟩
      · rw [Function.update_of_ne (Nat.ne_of_gt hn_pos).symm, hc0]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · rw [hIH r hlt]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [Function.update_of_ne (by omega)]
        · have hIcc : Finset.Icc 1 r = insert r (Finset.Ico 1 r) := by
            ext i
            simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
            omega
          have hr_not_mem : r ∉ Finset.Ico 1 r := by simp
          rw [hIcc, Finset.sum_insert hr_not_mem, Function.update_self, Nat.sub_self, h0, ha]
          have hsum_congr : ∑ i ∈ Finset.Ico 1 r, Function.update c r a i • ξ (r - i) =
              ∑ i ∈ Finset.Ico 1 r, c i • ξ (r - i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Ico] at hi
            rw [Function.update_of_ne (by omega)]
          rw [hsum_congr]
          dsimp only [w]
          abel

/-- **Chain-shift decomposition**: if `ξ` and `ξ'` are length-`m` Jordan chains for `M` starting
at `ξ₀` and `ker (M 0) = ℝ ∙ ξ₀`, then there exist scalars `c : ℕ → ℝ` with `c 0 = 0` such that
`ξ' r - ξ r = ∑ i ∈ Finset.Icc 1 r, c i • ξ (r - i)` for every `r < m`. -/
theorem IsPencilJordanChain.exists_sub_eq_sum_smul {M : ℕ → E →ₗ[ℝ] E} {m : ℕ}
    {ξ ξ' : ℕ → E} {ξ₀ : E}
    (hker : LinearMap.ker (M 0) = Submodule.span ℝ {ξ₀})
    (hξ : IsPencilJordanChain M m ξ) (hξ' : IsPencilJordanChain M m ξ')
    (h0 : ξ 0 = ξ₀) (h0' : ξ' 0 = ξ₀) :
    ∃ c : ℕ → ℝ, c 0 = 0 ∧
      ∀ r < m, ξ' r - ξ r = ∑ i ∈ Finset.Icc 1 r, c i • ξ (r - i) :=
  chainShift_coeffs_aux hker hξ hξ' h0 h0' m le_rfl

/-- Under `ker (M 0) = ℝ ∙ ξ₀`, the obstructions of any two length-`m` Jordan chains starting at
`ξ₀` differ by an element of `LinearMap.range (M 0)`. -/
theorem pencilJordanObstruction_sub_mem_range {M : ℕ → E →ₗ[ℝ] E} {m : ℕ}
    {ξ ξ' : ℕ → E} {ξ₀ : E}
    (hker : LinearMap.ker (M 0) = Submodule.span ℝ {ξ₀})
    (hξ : IsPencilJordanChain M m ξ) (hξ' : IsPencilJordanChain M m ξ')
    (h0 : ξ 0 = ξ₀) (h0' : ξ' 0 = ξ₀) :
    pencilJordanObstruction M m ξ' - pencilJordanObstruction M m ξ ∈
      LinearMap.range (M 0) := by
  obtain ⟨c, _, hc⟩ := hξ.exists_sub_eq_sum_smul hker hξ' h0 h0'
  refine ⟨∑ i ∈ Finset.Ico 1 m, c i • ξ (m - i), ?_⟩
  have h1 : M 0 (∑ i ∈ Finset.Ico 1 m, c i • ξ (m - i)) =
      -∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Icc 1 (m - i), c i • M j (ξ (m - i - j)) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hξ_sub : M 0 (ξ (m - i)) = pencilJordanObstruction M (m - i) ξ :=
      (isPencilJordanChain_succ_iff M (m - i) ξ).mp (hξ.mono (by omega)) |>.2
    rw [map_smul, hξ_sub, pencilJordanObstruction_apply, smul_neg, neg_inj, Finset.smul_sum]
  have h2 : pencilJordanObstruction M m ξ' - pencilJordanObstruction M m ξ =
      -∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - j), c i • M j (ξ (m - i - j)) := by
    rw [pencilJordanObstruction_apply, pencilJordanObstruction_apply,
      show (-∑ j ∈ Finset.Icc 1 m, M j (ξ' (m - j))) -
          (-∑ j ∈ Finset.Icc 1 m, M j (ξ (m - j))) =
        -(∑ j ∈ Finset.Icc 1 m, M j (ξ' (m - j)) -
          ∑ j ∈ Finset.Icc 1 m, M j (ξ (m - j))) by abel,
      ← Finset.sum_sub_distrib, neg_inj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [← map_sub, hc (m - j) (by omega), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Nat.sub_right_comm]
  rw [h1, h2, ← sum_Icc_sum_Icc_sub_eq]

/-- **Obstruction pairing gauge invariance**: if `B` is symmetric, `M 0` is symmetric with
respect to `B`, and `ker (M 0) = ℝ ∙ ξ₀`, then `B ξ₀ (pencilJordanObstruction M m ξ)` takes the
same value for every length-`m` Jordan chain `ξ` starting at `ξ₀`. -/
theorem pencilJordanObstruction_pairing_eq {M : ℕ → E →ₗ[ℝ] E}
    {B : LinearMap.BilinForm ℝ E} (hB_symm : B.IsSymm)
    (hM0_symm : ∀ x y : E, B (M 0 x) y = B x (M 0 y))
    {m : ℕ} {ξ ξ' : ℕ → E} {ξ₀ : E}
    (hker : LinearMap.ker (M 0) = Submodule.span ℝ {ξ₀})
    (hξ : IsPencilJordanChain M m ξ) (hξ' : IsPencilJordanChain M m ξ')
    (h0 : ξ 0 = ξ₀) (h0' : ξ' 0 = ξ₀) :
    B ξ₀ (pencilJordanObstruction M m ξ') = B ξ₀ (pencilJordanObstruction M m ξ) := by
  obtain ⟨z, hz⟩ := pencilJordanObstruction_sub_mem_range hker hξ hξ' h0 h0'
  have hM0_ξ₀ : M 0 ξ₀ = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self ξ₀)
  have hpair_zero :
      B ξ₀ (pencilJordanObstruction M m ξ' - pencilJordanObstruction M m ξ) = 0 := by
    rw [← hz, hB_symm.eq ξ₀ (M 0 z), hM0_symm z ξ₀, hM0_ξ₀, map_zero]
  rw [map_sub, sub_eq_zero] at hpair_zero
  exact hpair_zero

private def fourChainSeq (ξ₁ ξ₂ ξ₃ ξ₄ : E) : ℕ → E
  | 0 => ξ₁
  | 1 => ξ₂
  | 2 => ξ₃
  | 3 => ξ₄
  | _ => 0

private theorem isPencilJordanChain_fourChainSeq {M : ℕ → E →ₗ[ℝ] E} {ξ₁ ξ₂ ξ₃ ξ₄ : E}
    (h1 : M 0 ξ₁ = 0) (h2 : M 0 ξ₂ = -M 1 ξ₁)
    (h3 : M 0 ξ₃ = -M 1 ξ₂ - M 2 ξ₁) (h4 : M 0 ξ₄ = -M 1 ξ₃ - M 2 ξ₂ - M 3 ξ₁) :
    IsPencilJordanChain M 4 (fourChainSeq ξ₁ ξ₂ ξ₃ ξ₄) := by
  rw [isPencilJordanChain_four_iff]
  exact ⟨h1, h2, h3, h4⟩

private theorem pencilJordanObstruction_fourChainSeq (M : ℕ → E →ₗ[ℝ] E) (ξ₁ ξ₂ ξ₃ ξ₄ : E) :
    pencilJordanObstruction M 4 (fourChainSeq ξ₁ ξ₂ ξ₃ ξ₄) =
      -M 1 ξ₄ - M 2 ξ₃ - M 3 ξ₂ - M 4 ξ₁ := by
  rw [pencilJordanObstruction_four]
  rfl

/-- Explicit length-4 corollary of `pencilJordanObstruction_pairing_eq`: for any two length-4
Jordan chains `(ξ₁, ξ₂, ξ₃, ξ₄)` and `(ξ₁, ξ₂', ξ₃', ξ₄')` starting at `ξ₁`, the pairing of the
fifth-step obstruction with `ξ₁` is invariant. -/
theorem pencilJordanObstruction_four_pairing_eq {M : ℕ → E →ₗ[ℝ] E}
    {B : LinearMap.BilinForm ℝ E} (hB_symm : B.IsSymm)
    (hM0_symm : ∀ x y : E, B (M 0 x) y = B x (M 0 y))
    {ξ₁ ξ₂ ξ₃ ξ₄ ξ₂' ξ₃' ξ₄' : E}
    (hker : LinearMap.ker (M 0) = Submodule.span ℝ {ξ₁})
    (h2 : M 0 ξ₂ = -M 1 ξ₁) (h3 : M 0 ξ₃ = -M 1 ξ₂ - M 2 ξ₁)
    (h4 : M 0 ξ₄ = -M 1 ξ₃ - M 2 ξ₂ - M 3 ξ₁)
    (h2' : M 0 ξ₂' = -M 1 ξ₁) (h3' : M 0 ξ₃' = -M 1 ξ₂' - M 2 ξ₁)
    (h4' : M 0 ξ₄' = -M 1 ξ₃' - M 2 ξ₂' - M 3 ξ₁) :
    B ξ₁ (-M 1 ξ₄' - M 2 ξ₃' - M 3 ξ₂' - M 4 ξ₁) =
      B ξ₁ (-M 1 ξ₄ - M 2 ξ₃ - M 3 ξ₂ - M 4 ξ₁) := by
  have h1 : M 0 ξ₁ = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self ξ₁)
  have hc := isPencilJordanChain_fourChainSeq h1 h2 h3 h4
  have hc' := isPencilJordanChain_fourChainSeq h1 h2' h3' h4'
  have hinv := pencilJordanObstruction_pairing_eq hB_symm hM0_symm hker hc hc' rfl rfl
  simpa only [pencilJordanObstruction_fourChainSeq] using hinv

end ChainShiftInvariance

section FredholmTermination

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Under the Fredholm range condition `∀ y, y ∈ range (M 0) ↔ B ξ₀ y = 0`, a length-`m` Jordan
chain `ξ` can be extended by one element `ξ m` to length `m + 1` iff
`B ξ₀ (pencilJordanObstruction M m ξ) = 0`. -/
theorem exists_extend_isPencilJordanChain_iff {M : ℕ → E →ₗ[ℝ] E}
    {B : LinearMap.BilinForm ℝ E} {ξ₀ : E}
    (hfred : ∀ y : E, y ∈ LinearMap.range (M 0) ↔ B ξ₀ y = 0)
    {m : ℕ} {ξ : ℕ → E} (hξ : IsPencilJordanChain M m ξ) :
    (∃ v : E, IsPencilJordanChain M (m + 1) (Function.update ξ m v)) ↔
      B ξ₀ (pencilJordanObstruction M m ξ) = 0 := by
  rw [← hfred (pencilJordanObstruction M m ξ), LinearMap.mem_range]
  refine exists_congr fun v ↦ ?_
  have hcongr_le : ∀ r < m, Function.update ξ m v r = ξ r := fun r hr ↦ by
    rw [Function.update_of_ne (Nat.ne_of_lt hr)]
  have hchain_m : IsPencilJordanChain M m (Function.update ξ m v) :=
    (isPencilJordanChain_congr hcongr_le).mpr hξ
  rw [isPencilJordanChain_succ_iff_of_isPencilJordanChain hchain_m,
    pencilJordanObstruction_congr hcongr_le, Function.update_self]

/-- **Maximal-length termination criterion**: under `B.IsSymm`, symmetry of `M 0` wrt `B`,
`ker (M 0) = ℝ ∙ ξ₀`, and Fredholm range `range (M 0) = {y | B ξ₀ y = 0}`, if `ξ` is a
length-`m` Jordan chain starting at `ξ₀`, then no length-`(m + 1)` Jordan chain `ξ'` starting at
`ξ₀` exists iff `B ξ₀ (pencilJordanObstruction M m ξ) ≠ 0`. -/
theorem isMaximalJordanChain_iff_pairing_ne_zero {M : ℕ → E →ₗ[ℝ] E}
    {B : LinearMap.BilinForm ℝ E} (hB_symm : B.IsSymm)
    (hM0_symm : ∀ x y : E, B (M 0 x) y = B x (M 0 y))
    {ξ₀ : E} (hker : LinearMap.ker (M 0) = Submodule.span ℝ {ξ₀})
    (hfred : ∀ y : E, y ∈ LinearMap.range (M 0) ↔ B ξ₀ y = 0)
    {m : ℕ} {ξ : ℕ → E} (hξ : IsPencilJordanChain M m ξ) (h0 : ξ 0 = ξ₀) :
    (¬ ∃ ξ' : ℕ → E, ξ' 0 = ξ₀ ∧ IsPencilJordanChain M (m + 1) ξ') ↔
      B ξ₀ (pencilJordanObstruction M m ξ) ≠ 0 := by
  rw [not_iff_not]
  constructor
  · rintro ⟨ξ', h0', hξ'⟩
    have hm_le : IsPencilJordanChain M m ξ' := hξ'.mono (Nat.le_succ m)
    have hM0_ξ' : M 0 (ξ' m) = pencilJordanObstruction M m ξ' :=
      (isPencilJordanChain_succ_iff M m ξ').mp hξ' |>.2
    have hobs_mem : pencilJordanObstruction M m ξ' ∈ LinearMap.range (M 0) :=
      ⟨ξ' m, hM0_ξ'⟩
    have hpair' : B ξ₀ (pencilJordanObstruction M m ξ') = 0 := (hfred _).mp hobs_mem
    have hinv := pencilJordanObstruction_pairing_eq hB_symm hM0_symm hker hξ hm_le h0 h0'
    exact hinv.symm.trans hpair'
  · intro hpair
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hM0_ξ₀ : M 0 ξ₀ = 0 :=
        LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self ξ₀)
      refine ⟨fun _ ↦ ξ₀, rfl, ?_⟩
      exact (isPencilJordanChain_one_iff M _).mpr hM0_ξ₀
    · obtain ⟨v, hv⟩ := (exists_extend_isPencilJordanChain_iff hfred hξ).mpr hpair
      refine ⟨Function.update ξ m v, ?_, hv⟩
      rw [Function.update_of_ne (Nat.ne_of_gt hm_pos).symm, h0]

/-- Explicit length-4 maximal-chain termination criterion for `(ξ₁, ξ₂, ξ₃, ξ₄)`. -/
theorem isMaximalJordanChain_four_iff {M : ℕ → E →ₗ[ℝ] E}
    {B : LinearMap.BilinForm ℝ E} (hB_symm : B.IsSymm)
    (hM0_symm : ∀ x y : E, B (M 0 x) y = B x (M 0 y))
    {ξ₁ ξ₂ ξ₃ ξ₄ : E}
    (hker : LinearMap.ker (M 0) = Submodule.span ℝ {ξ₁})
    (hfred : ∀ y : E, y ∈ LinearMap.range (M 0) ↔ B ξ₁ y = 0)
    (h2 : M 0 ξ₂ = -M 1 ξ₁) (h3 : M 0 ξ₃ = -M 1 ξ₂ - M 2 ξ₁)
    (h4 : M 0 ξ₄ = -M 1 ξ₃ - M 2 ξ₂ - M 3 ξ₁) :
    (¬ ∃ ξ : ℕ → E, ξ 0 = ξ₁ ∧ IsPencilJordanChain M 5 ξ) ↔
      B ξ₁ (-M 1 ξ₄ - M 2 ξ₃ - M 3 ξ₂ - M 4 ξ₁) ≠ 0 := by
  have h1 : M 0 ξ₁ = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self ξ₁)
  have hc := isPencilJordanChain_fourChainSeq h1 h2 h3 h4
  have hterm := isMaximalJordanChain_iff_pairing_ne_zero hB_symm hM0_symm hker hfred hc rfl
  simpa only [pencilJordanObstruction_fourChainSeq] using hterm

end FredholmTermination

section SmoothPencilTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor-coefficient linear map `((j ! : ℝ)⁻¹ • iteratedDeriv j L lam).toLinearMap` of a
smooth operator family `L : ℝ → E →L[ℝ] E` at parameter `lam : ℝ`. -/
noncomputable def pencilTaylorMap (L : ℝ → E →L[ℝ] E) (lam : ℝ) (j : ℕ) : E →ₗ[ℝ] E :=
  ((j.factorial : ℝ)⁻¹ • iteratedDeriv j L lam).toLinearMap

/-- Definitional expansion of `LinearMap.pencilTaylorMap`. -/
theorem pencilTaylorMap_def (L : ℝ → E →L[ℝ] E) (lam : ℝ) (j : ℕ) :
    pencilTaylorMap L lam j = ((j.factorial : ℝ)⁻¹ • iteratedDeriv j L lam).toLinearMap := by
  rfl

/-- Application formula for `LinearMap.pencilTaylorMap`. -/
@[simp]
theorem pencilTaylorMap_apply (L : ℝ → E →L[ℝ] E) (lam : ℝ) (j : ℕ) (x : E) :
    pencilTaylorMap L lam j x = (j.factorial : ℝ)⁻¹ • iteratedDeriv j L lam x := by
  rfl

/-- Zeroth Taylor-coefficient map `pencilTaylorMap L lam 0 = (L lam).toLinearMap`. -/
theorem pencilTaylorMap_zero (L : ℝ → E →L[ℝ] E) (lam : ℝ) :
    pencilTaylorMap L lam 0 = (L lam).toLinearMap := by
  simp [pencilTaylorMap_def]

/-- First Taylor-coefficient map `pencilTaylorMap L lam 1 = (deriv L lam).toLinearMap`. -/
theorem pencilTaylorMap_one (L : ℝ → E →L[ℝ] E) (lam : ℝ) :
    pencilTaylorMap L lam 1 = (deriv L lam).toLinearMap := by
  simp [pencilTaylorMap_def]

/-- Second Taylor-coefficient map `pencilTaylorMap L lam 2`. -/
theorem pencilTaylorMap_two (L : ℝ → E →L[ℝ] E) (lam : ℝ) :
    pencilTaylorMap L lam 2 = ((2 : ℝ)⁻¹ • iteratedDeriv 2 L lam).toLinearMap := by
  rw [pencilTaylorMap_def, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]

/-- Third Taylor-coefficient map `pencilTaylorMap L lam 3`. -/
theorem pencilTaylorMap_three (L : ℝ → E →L[ℝ] E) (lam : ℝ) :
    pencilTaylorMap L lam 3 = ((6 : ℝ)⁻¹ • iteratedDeriv 3 L lam).toLinearMap := by
  rw [pencilTaylorMap_def, show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat]

/-- Fourth Taylor-coefficient map `pencilTaylorMap L lam 4`. -/
theorem pencilTaylorMap_four (L : ℝ → E →L[ℝ] E) (lam : ℝ) :
    pencilTaylorMap L lam 4 = ((24 : ℝ)⁻¹ • iteratedDeriv 4 L lam).toLinearMap := by
  rw [pencilTaylorMap_def, show (4 : ℕ).factorial = 24 by decide, Nat.cast_ofNat]

/-- For a polynomial operator family `L lam = ∑ k ∈ Finset.range (d + 1), lam ^ k • A k`, the
Taylor-coefficient pencil at `0` recovers `(A j).toLinearMap` for `j ≤ d` and `0` for `j > d`. -/
theorem pencilTaylorMap_poly_zero (A : ℕ → E →L[ℝ] E) (d j : ℕ) :
    pencilTaylorMap (fun lam ↦ ∑ k ∈ Finset.range (d + 1), lam ^ k • A k) 0 j =
      if j ≤ d then (A j).toLinearMap else 0 := by
  rw [pencilTaylorMap_def]
  have hsmooth : ∀ k ∈ Finset.range (d + 1),
      ContDiffAt ℝ j (fun lam : ℝ ↦ lam ^ k • A k) 0 := fun k _ ↦
    ((contDiff_id.pow k).smul contDiff_const).contDiffAt
  have hsum : iteratedDeriv j (fun lam : ℝ ↦ ∑ k ∈ Finset.range (d + 1), lam ^ k • A k) 0 =
      ∑ k ∈ Finset.range (d + 1), iteratedDeriv j (fun lam : ℝ ↦ lam ^ k • A k) 0 :=
    iteratedDeriv_fun_sum hsmooth
  have hterm : ∀ k ∈ Finset.range (d + 1),
      iteratedDeriv j (fun lam : ℝ ↦ lam ^ k • A k) 0 =
        if j = k then (k.factorial : ℝ) • A k else 0 := by
    intro k _
    have hpow : ContDiffAt ℝ j (fun lam : ℝ ↦ lam ^ k) 0 := (contDiff_id.pow k).contDiffAt
    rw [iteratedDeriv_smul_const hpow, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  rw [hsum, Finset.sum_congr rfl hterm]
  have hsum_ite :
      (∑ k ∈ Finset.range (d + 1), if j = k then (k.factorial : ℝ) • A k else 0) =
        if j ≤ d then (j.factorial : ℝ) • A j else 0 := by
    have hcongr :
        (∑ k ∈ Finset.range (d + 1), if j = k then (k.factorial : ℝ) • A k else 0) =
          ∑ k ∈ Finset.range (d + 1), if k = j then (j.factorial : ℝ) • A j else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : k = j
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    rw [hcongr]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  rw [hsum_ite]
  split_ifs with hjd
  · have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [smul_smul, inv_mul_cancel₀ hfac, one_smul]
  · simp

end SmoothPencilTaylor

section Witnesses

private noncomputable def stdDotBilin (n : ℕ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ (Fin n → ℝ))

private theorem stdDotBilin_isSymm (n : ℕ) : (stdDotBilin n).IsSymm :=
  TauCeti.isSymm_dotProductBilin

private noncomputable def finFourWitnessPencilFun (j : ℕ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match j with
  | 0 => fun i ↦ if i = 0 then 0 else x i
  | 1 => ![0, -x 0, -x 1, -x 2]
  | 2 => ![x 2, 0, 0, 0]
  | 3 => ![x 1, 0, 0, 0]
  | 4 => ![x 0, 0, 0, 0]
  | _ => 0

private noncomputable def finFourWitnessPencil (j : ℕ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := finFourWitnessPencilFun j
  map_add' x y := by
    rcases j with _ | _ | _ | _ | _ | j <;>
      · ext i; fin_cases i <;> simp [finFourWitnessPencilFun] <;> ring
  map_smul' c x := by
    rcases j with _ | _ | _ | _ | _ | j <;>
      · ext i; fin_cases i <;> simp [finFourWitnessPencilFun]

private noncomputable def finTwoNonSymmFun (j : ℕ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  match j with
  | 0 => ![x 1, 0]
  | 1 => -x
  | _ => 0

private noncomputable def finTwoNonSymmPencil (j : ℕ) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := finTwoNonSymmFun j
  map_add' x y := by
    rcases j with _ | _ | j <;>
      · ext i; fin_cases i <;> simp [finTwoNonSymmFun] <;> ring
  map_smul' c x := by
    rcases j with _ | _ | j <;>
      · ext i; fin_cases i <;> simp [finTwoNonSymmFun]

/-- **Non-trivial concrete `Fin 4 → ℝ` operator pencil witness**: there exist a symmetric bilinear
form `B`, a formal pencil `M` on `Fin 4 → ℝ` with `M 1, M 2, M 3, M 4 ≠ 0`, `M 0` symmetric wrt
`B`, one-dimensional kernel `ℝ ∙ ξ₀` (`ξ₀ ≠ 0`), Fredholm range `B ξ₀ y = 0`, and a length-4
Jordan chain `ξ` starting at `ξ₀` whose length-5 obstruction satisfies
`B ξ₀ (pencilJordanObstruction M 4 ξ) ≠ 0`, so no length-5 Jordan chain starting at `ξ₀`
exists. -/
theorem exists_finFour_maximalJordanChain_four :
    ∃ (B : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
      (M : ℕ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      (ξ₀ : Fin 4 → ℝ) (ξ : ℕ → (Fin 4 → ℝ)),
      B.IsSymm ∧
      (∀ x y : Fin 4 → ℝ, B (M 0 x) y = B x (M 0 y)) ∧
      LinearMap.ker (M 0) = Submodule.span ℝ {ξ₀} ∧
      ξ₀ ≠ 0 ∧
      (∀ y : Fin 4 → ℝ, y ∈ LinearMap.range (M 0) ↔ B ξ₀ y = 0) ∧
      M 1 ≠ 0 ∧ M 2 ≠ 0 ∧ M 3 ≠ 0 ∧ M 4 ≠ 0 ∧
      IsPencilJordanChain M 4 ξ ∧
      ξ 0 = ξ₀ ∧
      B ξ₀ (pencilJordanObstruction M 4 ξ) ≠ 0 ∧
      ¬ ∃ ξ' : ℕ → (Fin 4 → ℝ), ξ' 0 = ξ₀ ∧ IsPencilJordanChain M 5 ξ' := by
  let B : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := stdDotBilin 4
  let M : ℕ → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := finFourWitnessPencil
  let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let e1 : Fin 4 → ℝ := ![0, 1, 0, 0]
  let e2 : Fin 4 → ℝ := ![0, 0, 1, 0]
  let e3 : Fin 4 → ℝ := ![0, 0, 0, 1]
  let ξ : ℕ → Fin 4 → ℝ := fourChainSeq e0 e1 e2 e3
  have hB_symm : B.IsSymm := stdDotBilin_isSymm 4
  have hB_eval : ∀ x y : Fin 4 → ℝ,
      B x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := fun x y ↦ by
    simp [B, stdDotBilin, dotProduct, Fin.sum_univ_four, add_assoc]
  have hM0_symm : ∀ x y : Fin 4 → ℝ, B (M 0 x) y = B x (M 0 y) := by
    intro x y
    simp [hB_eval, M, finFourWitnessPencil, finFourWitnessPencilFun]
  have hker : LinearMap.ker (M 0) = Submodule.span ℝ {e0} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x 0, ?_⟩
      ext i
      have hi := congrFun hx i
      fin_cases i
      · simp [e0]
      · simpa [M, finFourWitnessPencil, finFourWitnessPencilFun, e0] using hi.symm
      · simpa [M, finFourWitnessPencil, finFourWitnessPencilFun, e0] using hi.symm
      · simpa [M, finFourWitnessPencil, finFourWitnessPencilFun, e0] using hi.symm
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i <;> simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e0]
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [e0] at h0
  have hfred : ∀ y : Fin 4 → ℝ, y ∈ LinearMap.range (M 0) ↔ B e0 y = 0 := by
    intro y
    have hBe0 : B e0 y = y 0 := by
      simp [hB_eval, e0]
    rw [hBe0, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      simp [M, finFourWitnessPencil, finFourWitnessPencilFun]
    · intro hy0
      refine ⟨y, ?_⟩
      ext i
      fin_cases i <;> simp [M, finFourWitnessPencil, finFourWitnessPencilFun, hy0]
  have hM1_ne : M 1 ≠ 0 := fun h ↦ by
    have hval := congrFun (LinearMap.congr_fun h e0) 1
    simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e0] at hval
  have hM2_ne : M 2 ≠ 0 := fun h ↦ by
    have hval := congrFun (LinearMap.congr_fun h e2) 0
    simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e2] at hval
  have hM3_ne : M 3 ≠ 0 := fun h ↦ by
    have hval := congrFun (LinearMap.congr_fun h e1) 0
    simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e1] at hval
  have hM4_ne : M 4 ≠ 0 := fun h ↦ by
    have hval := congrFun (LinearMap.congr_fun h e0) 0
    simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e0] at hval
  have h1 : M 0 e0 = 0 := by
    ext i; fin_cases i <;> simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e0]
  have h2 : M 0 e1 = -M 1 e0 := by
    ext i; fin_cases i <;> simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e0, e1]
  have h3 : M 0 e2 = -M 1 e1 - M 2 e0 := by
    ext i; fin_cases i <;> simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e0, e1, e2]
  have h4 : M 0 e3 = -M 1 e2 - M 2 e1 - M 3 e0 := by
    ext i; fin_cases i <;>
      simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e0, e1, e2, e3]
  have hchain : IsPencilJordanChain M 4 ξ := isPencilJordanChain_fourChainSeq h1 h2 h3 h4
  have hobs_val : B e0 (pencilJordanObstruction M 4 ξ) = -3 := by
    have hobs_eq : pencilJordanObstruction M 4 ξ = -3 • e0 := by
      rw [show ξ = fourChainSeq e0 e1 e2 e3 from rfl, pencilJordanObstruction_fourChainSeq]
      ext i
      fin_cases i <;> simp [M, finFourWitnessPencil, finFourWitnessPencilFun, e0, e1, e2, e3]
      norm_num
    rw [hobs_eq, hB_eval]
    simp [e0]
  have hobs_ne : B e0 (pencilJordanObstruction M 4 ξ) ≠ 0 := by
    rw [hobs_val]
    norm_num
  have hno_five : ¬ ∃ ξ' : ℕ → (Fin 4 → ℝ), ξ' 0 = e0 ∧ IsPencilJordanChain M 5 ξ' :=
    (isMaximalJordanChain_iff_pairing_ne_zero hB_symm hM0_symm hker hfred hchain rfl).mpr
      hobs_ne
  exact ⟨B, M, e0, ξ, hB_symm, hM0_symm, hker, he0_ne, hfred, hM1_ne, hM2_ne, hM3_ne, hM4_ne,
    hchain, rfl, hobs_ne, hno_five⟩

/-- **Sharpness counterexample for symmetry of `M 0`**: when `M 0` fails symmetry with respect
to `B`, even with `B.IsSymm` and `ker (M 0) = ℝ ∙ ξ₀` (`ξ₀ ≠ 0`), the obstruction pairing
`B ξ₀ (pencilJordanObstruction M 2 ξ')` can depend on the choice of `ξ' 1`. -/
theorem exists_pencilJordanObstruction_pairing_ne_of_not_symm :
    ∃ (B : LinearMap.BilinForm ℝ (Fin 2 → ℝ))
      (M : ℕ → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (ξ₀ : Fin 2 → ℝ) (ξ ξ' : ℕ → (Fin 2 → ℝ)),
      B.IsSymm ∧
      LinearMap.ker (M 0) = Submodule.span ℝ {ξ₀} ∧
      ξ₀ ≠ 0 ∧
      (¬ ∀ x y : Fin 2 → ℝ, B (M 0 x) y = B x (M 0 y)) ∧
      IsPencilJordanChain M 2 ξ ∧
      IsPencilJordanChain M 2 ξ' ∧
      ξ 0 = ξ₀ ∧
      ξ' 0 = ξ₀ ∧
      B ξ₀ (pencilJordanObstruction M 2 ξ') ≠ B ξ₀ (pencilJordanObstruction M 2 ξ) := by
  let B : LinearMap.BilinForm ℝ (Fin 2 → ℝ) := stdDotBilin 2
  let M : ℕ → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := finTwoNonSymmPencil
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let ξ : ℕ → Fin 2 → ℝ := fun n ↦ match n with | 0 => e0 | _ => e1
  let ξ' : ℕ → Fin 2 → ℝ := fun n ↦ match n with | 0 => e0 | _ => e0 + e1
  have hB_symm : B.IsSymm := stdDotBilin_isSymm 2
  have hB_eval : ∀ x y : Fin 2 → ℝ, B x y = x 0 * y 0 + x 1 * y 1 := fun x y ↦ by
    simp [B, stdDotBilin, dotProduct, Fin.sum_univ_two]
  have hker : LinearMap.ker (M 0) = Submodule.span ℝ {e0} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x 0, ?_⟩
      ext i
      have hx0 := congrFun hx 0
      simp [M, finTwoNonSymmPencil, finTwoNonSymmFun] at hx0
      fin_cases i
      · simp [e0]
      · simp [e0, hx0]
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i <;> simp [M, finTwoNonSymmPencil, finTwoNonSymmFun, e0]
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [e0] at h0
  have hnot_symm : ¬ ∀ x y : Fin 2 → ℝ, B (M 0 x) y = B x (M 0 y) := by
    intro hsymm
    have h := hsymm e1 e0
    simp [hB_eval, M, finTwoNonSymmPencil, finTwoNonSymmFun, e0, e1] at h
  have hchain : IsPencilJordanChain M 2 ξ := by
    rw [isPencilJordanChain_succ_iff, isPencilJordanChain_one_iff]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [M, finTwoNonSymmPencil, finTwoNonSymmFun, ξ, e0]
    · rw [pencilJordanObstruction_apply, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
      ext i; fin_cases i <;> simp [M, finTwoNonSymmPencil, finTwoNonSymmFun, ξ, e0, e1]
  have hchain' : IsPencilJordanChain M 2 ξ' := by
    rw [isPencilJordanChain_succ_iff, isPencilJordanChain_one_iff]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [M, finTwoNonSymmPencil, finTwoNonSymmFun, ξ', e0]
    · rw [pencilJordanObstruction_apply, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
      ext i; fin_cases i <;> simp [M, finTwoNonSymmPencil, finTwoNonSymmFun, ξ', e0, e1]
  have hpair : B e0 (pencilJordanObstruction M 2 ξ) = 0 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [pencilJordanObstruction_apply, hIcc]
    simp [hB_eval, M, finTwoNonSymmPencil, finTwoNonSymmFun, ξ, e0, e1]
  have hpair' : B e0 (pencilJordanObstruction M 2 ξ') = 1 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [pencilJordanObstruction_apply, hIcc]
    simp [hB_eval, M, finTwoNonSymmPencil, finTwoNonSymmFun, ξ', e0, e1]
  have hne : B e0 (pencilJordanObstruction M 2 ξ') ≠ B e0 (pencilJordanObstruction M 2 ξ) := by
    rw [hpair', hpair]
    norm_num
  exact ⟨B, M, e0, ξ, ξ', hB_symm, hker, he0_ne, hnot_symm, hchain, hchain', rfl, rfl, hne⟩

end Witnesses

end LinearMap

end
