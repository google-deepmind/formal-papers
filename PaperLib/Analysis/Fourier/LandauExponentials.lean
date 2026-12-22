module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.Fourier.EntireBlockZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Landau's Sparse Complete System of Exponentials on Multi-Interval Domains

This module formalizes H. J. Landau's 1964 theorem (*A sparse regular sequence of exponentials
closed on large sets*, Bull. Amer. Math. Soc. 70 (1964), 566–569) under standard Lean axioms.

Given any $\varepsilon > 0$, we construct an explicit real sequence
$\{\lambda_n\}_{n \in \mathbb{N}}$ with $|\lambda_n - n| < \varepsilon$ (specifically
$\lambda_n = n + \theta_r$ for $n \in S_r$, where $\{S_r\}_{r \in \mathbb{N}}$ partitions
$\mathbb{N}$ into sets containing super-exponentially long integer blocks and
$\{\theta_r\}_{r \in \mathbb{N}}$ are distinct modulo $1$ in $(0, \varepsilon)$) such that for
every finite $K \in \mathbb{N}$, every $0 < h < 1/2$, and every cutoff $N \in \mathbb{N}$, the tail
exponential system $\{e^{2\pi i \lambda_n t}\}_{n > N}$ spans a dense $\mathbb{C}$-linear subspace
of $C(\Omega_{h, K}, \mathbb{C})$, where
$\Omega_{h, K} = \bigcup_{|k| \le K} [k + h, k + 1 - h]$.

The proof decomposes a continuous linear functional $\Lambda \in C(\Omega_{h, K}, \mathbb{C})^*$
across the $2K + 1$ clopen interval components $I_k = [k + h, k + 1 - h]$, forms shifted entire
combinations $\Psi_r(z) = \sum_{|k| \le K} e^{2\pi i \theta_r (k + 1/2)} \Phi_k(z + \theta_r)$ of
exponential type $\pi(1 - 2h) < \pi$ vanishing at all integers $n > N$ in the blocks of $S_r$,
applies `Complex.entire_eq_zero_of_expType_lt_pi_of_block_zeros` to deduce $\Psi_r \equiv 0$,
decouples the interval transforms $\Phi_k$ by Vandermonde invertibility across $r = 0, \dots, 2K$,
and concludes $\Lambda = 0$ via the complex Stone–Weierstrass theorem on each interval $I_k$.

## Main declarations

* `Fourier.landauDomain`: the compact multi-interval domain
  $\Omega_{h, K} = \bigcup_{k \in \mathbb{Z}, |k| \le K} [k + h, k + 1 - h]$.
* `Fourier.isCompact_landauDomain`: compactness of `landauDomain h K`.
* `Fourier.landauExp`: the continuous exponential function $t \mapsto e^{2\pi i \lambda t}$ on
  `landauDomain h K`.
* `Fourier.landauBlockStart`, `Fourier.landauBlockIndex`, `Fourier.landauPartition`,
  `Fourier.landauShift`, `Fourier.landauSeq`: explicit super-exponential block partition and
  perturbed frequency sequence $\lambda_n = n + \theta_r$ with $|\lambda_n - n| < \varepsilon$.
* `Fourier.abs_landauSeq_sub_lt`: uniform perturbation bound $|\lambda_n - n| < \varepsilon$.
* `Fourier.landau_annihilator_eq_zero`: every $\Lambda \in C(\Omega_{h, K}, \mathbb{C})^*$
  annihilating $\{e^{2\pi i \lambda_n t}\}_{n > N}$ vanishes identically.
* `Fourier.landau_complete_continuousMap`: completeness (density of the $\mathbb{C}$-linear span)
  of $\{e^{2\pi i \lambda_n t}\}_{n > N}$ in $C(\Omega_{h, K}, \mathbb{C})$.
* `Fourier.exists_landau_complete_exponentials`: Landau's 1964 theorem (existential form).
* `Fourier.landauDomain_nonempty_witness`,
  `Fourier.not_complete_integer_exponentials_two_intervals`: intended-domain non-vacuity and
  sharpness witness showing unperturbed integer frequencies $\{e^{2\pi i n t}\}_{n \in \mathbb{N}}$
  fail to be complete on $\Omega_{1/4, 1}$.

## References

* Nir Lev, *Completeness of uniformly discrete translates in $L^p(\mathbb{R})$*,
  arXiv:2401.15588 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ComplexConjugate Topology

namespace Fourier

/-! ### Section 1: Multi-Interval Landau Domains and Continuous Exponentials -/

/-- The finite union of closed intervals
`Ω_{h, K} = ⋃_{k ∈ ℤ, |k| ≤ K} [k + h, k + 1 - h] ⊆ ℝ`. -/
def landauDomain (h : ℝ) (K : ℕ) : Set ℝ :=
  ⋃ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Set.Icc ((k : ℝ) + h) ((k : ℝ) + 1 - h)

/-- Definitional unfolding of `Fourier.landauDomain`. -/
theorem landauDomain_def (h : ℝ) (K : ℕ) :
    landauDomain h K =
      ⋃ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Set.Icc ((k : ℝ) + h) ((k : ℝ) + 1 - h) := by
  rfl

@[simp, grind =]
theorem mem_landauDomain_iff {h : ℝ} {K : ℕ} {t : ℝ} :
    t ∈ landauDomain h K ↔
      ∃ k : ℤ, -(K : ℤ) ≤ k ∧ k ≤ (K : ℤ) ∧ (k : ℝ) + h ≤ t ∧ t ≤ (k : ℝ) + 1 - h := by
  rw [landauDomain_def]
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_Icc, exists_prop]
  exact exists_congr fun _ ↦ by tauto

/-- `landauDomain h K` is a compact subset of `ℝ`. -/
theorem isCompact_landauDomain (h : ℝ) (K : ℕ) : IsCompact (landauDomain h K) := by
  rw [landauDomain_def]
  exact (Finset.Icc (-(K : ℤ)) (K : ℤ)).finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc

/-- Compactness instance on `landauDomain h K`. -/
instance instCompactSpaceLandauDomain (h : ℝ) (K : ℕ) : CompactSpace (landauDomain h K) :=
  isCompact_iff_compactSpace.mp (isCompact_landauDomain h K)

/-- `landauDomain h K` is closed in `ℝ`. -/
theorem isClosed_landauDomain (h : ℝ) (K : ℕ) : IsClosed (landauDomain h K) :=
  (isCompact_landauDomain h K).isClosed

/-- Monotonicity of `landauDomain` in the gap parameter `h`: smaller `h` yields a larger domain. -/
theorem landauDomain_mono_left {h₁ h₂ : ℝ} (h : h₁ ≤ h₂) (K : ℕ) :
    landauDomain h₂ K ⊆ landauDomain h₁ K := by
  intro t ht
  rw [mem_landauDomain_iff] at ht ⊢
  obtain ⟨k, hk1, hk2, ht1, ht2⟩ := ht
  exact ⟨k, hk1, hk2, by linarith, by linarith⟩

/-- Monotonicity of `landauDomain` in the range `K`. -/
theorem landauDomain_mono_right (h : ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    landauDomain h K₁ ⊆ landauDomain h K₂ := by
  intro t ht
  rw [mem_landauDomain_iff] at ht ⊢
  obtain ⟨k, hk1, hk2, ht1, ht2⟩ := ht
  have hK' : (K₁ : ℤ) ≤ (K₂ : ℤ) := by exact_mod_cast hK
  exact ⟨k, by linarith, by linarith, ht1, ht2⟩

/-- The interval components `[k + h, k + 1 - h]` of `landauDomain h K` are pairwise disjoint
when `0 < h`. -/
theorem pairwiseDisjoint_landauInterval {h : ℝ} (hh : 0 < h) :
    Pairwise fun k₁ k₂ : ℤ ↦
      Disjoint (Set.Icc ((k₁ : ℝ) + h) ((k₁ : ℝ) + 1 - h))
        (Set.Icc ((k₂ : ℝ) + h) ((k₂ : ℝ) + 1 - h)) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [ht₁.2, ht₂.1]
  · have hstep : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith [ht₂.2, ht₁.1]

/-- The continuous exponential function `t ↦ exp (2 * π * I * lam * t)` on `landauDomain h K`. -/
def landauExp (h : ℝ) (K : ℕ) (lam : ℝ) : C(landauDomain h K, ℂ) :=
  ⟨fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (t.val : ℂ)),
    by fun_prop⟩

/-- Definitional unfolding of `Fourier.landauExp`. -/
theorem landauExp_def (h : ℝ) (K : ℕ) (lam : ℝ) :
    ⇑(landauExp h K lam) =
      fun t : landauDomain h K ↦
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (t.val : ℂ)) := by
  rfl

@[simp, grind =]
theorem landauExp_apply (h : ℝ) (K : ℕ) (lam : ℝ) (t : landauDomain h K) :
    landauExp h K lam t = Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (t.val : ℂ)) := by
  rfl

/-! ### Section 2: Explicit Super-Exponential Block Partition and Landau Sequence -/

/-- Super-exponentially growing block endpoints `L_0 = 2`, `L_{m+1} = L_m ^ (m + 2)`. -/
def landauBlockStart : ℕ → ℕ
  | 0 => 2
  | m + 1 => (landauBlockStart m) ^ (m + 2)

@[simp]
theorem landauBlockStart_zero : landauBlockStart 0 = 2 := by
  rfl

@[simp]
theorem landauBlockStart_succ (m : ℕ) :
    landauBlockStart (m + 1) = (landauBlockStart m) ^ (m + 2) := by
  rfl

/-- Every block endpoint is at least `2`. -/
theorem two_le_landauBlockStart (m : ℕ) : 2 ≤ landauBlockStart m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [landauBlockStart_succ]
    calc 2 ≤ landauBlockStart m := ih
      _ = landauBlockStart m ^ 1 := (pow_one _).symm
      _ ≤ landauBlockStart m ^ (m + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)

/-- `landauBlockStart` is strictly increasing. -/
theorem strictMono_landauBlockStart : StrictMono landauBlockStart :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [landauBlockStart_succ]
    have h2 := two_le_landauBlockStart m
    calc landauBlockStart m = landauBlockStart m ^ 1 := (pow_one _).symm
      _ < landauBlockStart m ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)

/-- Every `m : ℕ` satisfies `m + 2 ≤ landauBlockStart m`. -/
theorem add_two_le_landauBlockStart (m : ℕ) : m + 2 ≤ landauBlockStart m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have hlt : landauBlockStart m < landauBlockStart (m + 1) :=
      strictMono_landauBlockStart (by omega)
    omega

/-- For every `n : ℕ`, there exists a block endpoint strictly exceeding `n`. -/
theorem exists_lt_landauBlockStart (n : ℕ) : ∃ m : ℕ, n < landauBlockStart (m + 1) :=
  ⟨n, lt_of_lt_of_le (by omega) (add_two_le_landauBlockStart (n + 1))⟩

/-- The least block index `m` such that `n < landauBlockStart (m + 1)`
(giving `m` when `landauBlockStart m ≤ n < landauBlockStart (m + 1)`, and `0` for `n < 2`). -/
def landauBlockIndex (n : ℕ) : ℕ :=
  Nat.find (exists_lt_landauBlockStart n)

/-- If `landauBlockStart m ≤ n` and `n < landauBlockStart (m + 1)`, then
`landauBlockIndex n = m`. -/
theorem landauBlockIndex_eq_of_mem {m n : ℕ}
    (hlo : landauBlockStart m ≤ n) (hhi : n < landauBlockStart (m + 1)) :
    landauBlockIndex n = m := by
  rw [landauBlockIndex]
  apply le_antisymm
  · exact Nat.find_min' (exists_lt_landauBlockStart n) hhi
  · by_contra hlt
    push Not at hlt
    have hk := Nat.find_spec (exists_lt_landauBlockStart n)
    have hle : landauBlockStart (Nat.find (exists_lt_landauBlockStart n) + 1) ≤
        landauBlockStart m :=
      strictMono_landauBlockStart.monotone (by omega)
    omega

/-- Partition index assigning each `n : ℕ` to a part `r : ℕ` using a Cantor-pairing unpairing
of `landauBlockIndex n`, so every part `r : ℕ` owns infinitely many super-exponential blocks. -/
def landauPartition (n : ℕ) : ℕ :=
  (Nat.unpair (landauBlockIndex n)).1

/-- For every `r : ℕ` and `M : ℕ`, there exists a block index `m ≥ M` such that every
`n ∈ [landauBlockStart m, landauBlockStart (m + 1))` belongs to part `r`. -/
theorem exists_block_landauPartition (r M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧
      ∀ n : ℕ, landauBlockStart m ≤ n → n < landauBlockStart (m + 1) →
        landauPartition n = r := by
  let m := Nat.pair r M
  have hM : M ≤ m := Nat.right_le_pair r M
  refine ⟨m, hM, fun n hlo hhi ↦ ?_⟩
  rw [landauPartition, landauBlockIndex_eq_of_mem hlo hhi, Nat.unpair_pair]

/-- Distinct shifts in `(0, min (ε, 1))`, ensuring `|θ_r| < ε` and `θ_r` pairwise distinct
modulo `1`. -/
def landauShift (ε : ℝ) (r : ℕ) : ℝ :=
  min ε 1 / (r + 2 : ℝ)

/-- Definitional unfolding of `Fourier.landauShift`. -/
theorem landauShift_def (ε : ℝ) (r : ℕ) :
    landauShift ε r = min ε 1 / (r + 2 : ℝ) := by
  rfl

/-- For `ε > 0`, `0 < landauShift ε r < min ε 1` and in particular `|landauShift ε r| < ε` and
`landauShift ε r < 1`. -/
theorem landauShift_bounds {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    0 < landauShift ε r ∧ landauShift ε r < ε ∧ landauShift ε r < 1 := by
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hr2 : (2 : ℝ) ≤ (r + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 r
  have hr_pos : (0 : ℝ) < (r + 2 : ℝ) := by linarith
  have hlt_min : min ε 1 / (r + 2 : ℝ) < min ε 1 := by
    rw [div_lt_iff₀ hr_pos]
    nlinarith
  exact ⟨div_pos hmin_pos hr_pos, lt_of_lt_of_le hlt_min (min_le_left _ _),
    lt_of_lt_of_le hlt_min (min_le_right _ _)⟩

/-- For `ε > 0`, the phases `exp (2 * π * I * landauShift ε r)` are pairwise distinct. -/
theorem exp_landauShift_injective {ε : ℝ} (hε : 0 < ε) :
    Function.Injective
      fun r : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (landauShift ε r : ℂ)) := by
  intro r₁ r₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hreal : (landauShift ε r₁ : ℂ) - (landauShift ε r₂ : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc 2 * Real.pi * Complex.I * ((landauShift ε r₁ : ℂ) - (landauShift ε r₂ : ℂ))
        = 2 * Real.pi * Complex.I * (landauShift ε r₁ : ℂ) -
            2 * Real.pi * Complex.I * (landauShift ε r₂ : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [hk]; ring
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hdiff : landauShift ε r₁ - landauShift ε r₂ = (k : ℝ) := by
    have := congrArg Complex.re hreal
    simpa using this
  have hb₁ := landauShift_bounds hε r₁
  have hb₂ := landauShift_bounds hε r₂
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by linarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk_le : k ≤ 0 := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
    have hk_ge : 0 ≤ k := Int.lt_iff_add_one_le.mp (by exact_mod_cast hgt1)
    omega
  rw [hk0, Int.cast_zero, sub_eq_zero] at hdiff
  rw [landauShift_def, landauShift_def] at hdiff
  have hmin_ne : min ε 1 ≠ 0 := (lt_min hε zero_lt_one).ne'
  have hr1 : (r₁ + 2 : ℝ) ≠ 0 := by positivity
  have hr2 : (r₂ + 2 : ℝ) ≠ 0 := by positivity
  have hcast : (r₁ : ℝ) + 2 = (r₂ : ℝ) + 2 := by
    have h1 := (div_eq_div_iff hr1 hr2).mp hdiff
    exact mul_left_cancel₀ hmin_ne h1.symm
  exact_mod_cast add_right_cancel hcast

/-- Landau's explicit perturbed integer sequence `λ_n = n + θ_{S(n)}`. -/
def landauSeq (ε : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) + landauShift ε (landauPartition n)

/-- Definitional unfolding of `Fourier.landauSeq`. -/
theorem landauSeq_def (ε : ℝ) (n : ℕ) :
    landauSeq ε n = (n : ℝ) + landauShift ε (landauPartition n) := by
  rfl

/-- Every term of `landauSeq ε` satisfies `|landauSeq ε n - n| < ε` when `ε > 0`. -/
theorem abs_landauSeq_sub_lt {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    |landauSeq ε n - (n : ℝ)| < ε := by
  rw [landauSeq_def, add_sub_cancel_left]
  have hb := landauShift_bounds hε (landauPartition n)
  rw [abs_of_pos hb.1]
  exact hb.2.1

/-! ### Section 3: Clopen Interval Decomposition and Completeness of Landau Exponentials -/

private abbrev landauInterval (h : ℝ) (k : ℤ) : Set ℝ :=
  Set.Icc ((k : ℝ) + h) ((k : ℝ) + 1 - h)

private def landauIdx (K : ℕ) (j : Fin (2 * K + 1)) : ℤ :=
  -(K : ℤ) + (j.val : ℤ)

private lemma landauIdx_mem_bounds (K : ℕ) (j : Fin (2 * K + 1)) :
    -(K : ℤ) ≤ landauIdx K j ∧ landauIdx K j ≤ (K : ℤ) := by
  dsimp [landauIdx]
  omega

private lemma landauIdx_injective (K : ℕ) : Function.Injective (landauIdx K) := by
  intro j₁ j₂ heq
  dsimp [landauIdx] at heq
  exact Fin.ext (by omega)

private lemma exists_landauIdx_of_mem_landauDomain {h : ℝ} {K : ℕ} (t : landauDomain h K) :
    ∃ j : Fin (2 * K + 1), t.val ∈ landauInterval h (landauIdx K j) := by
  obtain ⟨k, hk1, hk2, ht1, ht2⟩ := mem_landauDomain_iff.mp t.property
  let m : ℕ := (k + (K : ℤ)).toNat
  have hm : m < 2 * K + 1 := by omega
  refine ⟨⟨m, hm⟩, ?_⟩
  have hkm : landauIdx K ⟨m, hm⟩ = k := by
    dsimp [landauIdx, m]
    omega
  rw [hkm]
  exact ⟨ht1, ht2⟩

private def clampInterval {h : ℝ} (hh1 : h < 1 / 2) (k : ℤ) (x : ℝ) : landauInterval h k :=
  ⟨min ((k : ℝ) + 1 - h) (max ((k : ℝ) + h) x),
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩⟩

private lemma clampInterval_eq_of_mem {h : ℝ} (hh1 : h < 1 / 2) {k : ℤ} {x : ℝ}
    (hx : x ∈ landauInterval h k) :
    clampInterval hh1 k x = ⟨x, hx⟩ := by
  apply Subtype.ext
  dsimp [clampInterval]
  rw [max_eq_right hx.1, min_eq_right hx.2]

private def bumpInterval (h : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  min 1 (max 0 ((1 / 2 - |x - ((k : ℝ) + 1 / 2)|) / h))

private lemma bumpInterval_bounds (h : ℝ) (k : ℤ) (x : ℝ) :
    0 ≤ bumpInterval h k x ∧ bumpInterval h k x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma bumpInterval_eq_one_of_mem {h : ℝ} (hh0 : 0 < h) {k : ℤ} {x : ℝ}
    (hx : x ∈ landauInterval h k) :
    bumpInterval h k x = 1 := by
  dsimp [bumpInterval]
  have habs : |x - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 - h :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hge1 : 1 ≤ (1 / 2 - |x - ((k : ℝ) + 1 / 2)|) / h :=
    (one_le_div hh0).mpr (by linarith)
  rw [max_eq_right (by linarith), min_eq_left hge1]

private lemma bumpInterval_eq_zero_of_mem_other {h : ℝ} (hh0 : 0 < h) {k j : ℤ} (hne : k ≠ j)
    {x : ℝ} (hx : x ∈ landauInterval h j) :
    bumpInterval h k x = 0 := by
  dsimp [bumpInterval]
  have habs_gt : 1 / 2 < |x - ((k : ℝ) + 1 / 2)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hpos : 1 / 2 < x - ((k : ℝ) + 1 / 2) := by linarith [hx.1]
      exact lt_of_lt_of_le hpos (le_abs_self _)
    · have hstep : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hneg : 1 / 2 < -(x - ((k : ℝ) + 1 / 2)) := by linarith [hx.2]
      exact lt_of_lt_of_le hneg (neg_le_abs _)
  have hle0 : (1 / 2 - |x - ((k : ℝ) + 1 / 2)|) / h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hh0.le
  rw [max_eq_left hle0, min_eq_right zero_le_one]

private def landauExtendMap {h : ℝ} (hh1 : h < 1 / 2) (K : ℕ) (k : ℤ)
    (g : C(landauInterval h k, ℂ)) : C(landauDomain h K, ℂ) where
  toFun t := (bumpInterval h k t.val : ℂ) * g (clampInterval hh1 k t.val)
  continuous_toFun := by
    have hclamp : Continuous fun t : landauDomain h K ↦ clampInterval hh1 k t.val :=
      Continuous.subtype_mk (by fun_prop) _
    have hbump : Continuous fun t : landauDomain h K ↦ (bumpInterval h k t.val : ℂ) := by
      dsimp [bumpInterval]
      fun_prop
    exact hbump.mul (g.continuous.comp hclamp)

private def landauExtendCLM {h : ℝ} (hh1 : h < 1 / 2) (K : ℕ) (k : ℤ) :
    C(landauInterval h k, ℂ) →L[ℂ] C(landauDomain h K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := landauExtendMap hh1 K k
      map_add' := fun g₁ g₂ ↦ by
        ext t
        simp [landauExtendMap, mul_add]
      map_smul' := fun c g ↦ by
        ext t
        simp [landauExtendMap, mul_left_comm] }
    1
    (fun g ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun t ↦ ?_
      change ‖(bumpInterval h k t.val : ℂ) * g (clampInterval hh1 k t.val)‖ ≤ ‖g‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bumpInterval_bounds h k t.val).1]
      calc bumpInterval h k t.val * ‖g (clampInterval hh1 k t.val)‖
          ≤ 1 * ‖g‖ :=
            mul_le_mul (bumpInterval_bounds h k t.val).2
              (ContinuousMap.norm_coe_le_norm g _) (norm_nonneg _) zero_le_one
        _ = ‖g‖ := one_mul _)

private def landauRestrict (h : ℝ) (K : ℕ) (j : Fin (2 * K + 1))
    (F : C(landauDomain h K, ℂ)) : C(landauInterval h (landauIdx K j), ℂ) where
  toFun s := F ⟨s.val, mem_landauDomain_iff.mpr
    ⟨landauIdx K j, (landauIdx_mem_bounds K j).1,
        (landauIdx_mem_bounds K j).2, s.property.1, s.property.2⟩⟩
  continuous_toFun := F.continuous.comp (Continuous.subtype_mk continuous_subtypeVal _)

private lemma sum_landauExtendCLM_restrict {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 2) (K : ℕ)
    (F : C(landauDomain h K, ℂ)) :
    ∑ j : Fin (2 * K + 1),
      landauExtendCLM hh1 K (landauIdx K j) (landauRestrict h K j F) = F := by
  ext t
  rw [FunLike.coe_sum, Finset.sum_apply]
  obtain ⟨j₀, hj₀⟩ := exists_landauIdx_of_mem_landauDomain t
  rw [Finset.sum_eq_single j₀]
  · change (bumpInterval h (landauIdx K j₀) t.val : ℂ) *
        landauRestrict h K j₀ F (clampInterval hh1 (landauIdx K j₀) t.val) = F t
    rw [bumpInterval_eq_one_of_mem hh0 hj₀, clampInterval_eq_of_mem hh1 hj₀]
    simp [landauRestrict]
  · intro j _ hjne
    change (bumpInterval h (landauIdx K j) t.val : ℂ) *
        landauRestrict h K j F (clampInterval hh1 (landauIdx K j) t.val) = 0
    have hkne : landauIdx K j ≠ landauIdx K j₀ := (landauIdx_injective K).ne hjne
    rw [bumpInterval_eq_zero_of_mem_other hh0 hkne hj₀]
    simp
  · intro hj₀_mem
    exact (hj₀_mem (Finset.mem_univ j₀)).elim

private def midCoord (h : ℝ) (k : ℤ) : C(landauInterval h k, ℂ) :=
  ⟨fun s ↦ 2 * Real.pi * Complex.I * ((s.val - ((k : ℝ) + 1 / 2) : ℝ) : ℂ), by fun_prop⟩

private local instance instCompleteSpaceContinuousMapInterval (h : ℝ) (k : ℤ) :
    CompleteSpace C(landauInterval h k, ℂ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (landauInterval h k) ℂ).completeSpace

private def expMid (h : ℝ) (k : ℤ) (w : ℂ) : C(landauInterval h k, ℂ) :=
  NormedSpace.exp (w • midCoord h k)

private lemma expMid_apply (h : ℝ) (k : ℤ) (w : ℂ) (s : landauInterval h k) :
    expMid h k w s =
      Complex.exp (2 * Real.pi * Complex.I * w * ((s.val - ((k : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  let ev : C(landauInterval h k, ℂ) →+* ℂ :=
    { toFun := fun f ↦ f s
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hev : Continuous ev := continuous_eval_const s
  have hmap := NormedSpace.map_exp ev hev (w • midCoord h k)
  change ev (NormedSpace.exp (w • midCoord h k)) = _
  rw [hmap, ← Complex.exp_eq_exp_ℂ]
  congr 1
  change w * (2 * Real.pi * Complex.I * ((s.val - ((k : ℝ) + 1 / 2) : ℝ) : ℂ)) = _
  ring

private lemma differentiable_expMid (h : ℝ) (k : ℤ) :
    Differentiable ℂ (expMid h k) :=
  differentiable_exp_smul_const (𝕂 := ℂ) (midCoord h k)

private lemma norm_expMid_le (h : ℝ) (k : ℤ) (w : ℂ) :
    ‖expMid h k w‖ ≤ Real.exp (Real.pi * (1 - 2 * h) * |w.im|) := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun s ↦ ?_
  rw [expMid_apply, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  set u : ℝ := s.val - ((k : ℝ) + 1 / 2)
  have hu_le : |u| ≤ (1 - 2 * h) / 2 := by
    rw [abs_le]
    exact ⟨by dsimp [u]; linarith [s.property.1], by dsimp [u]; linarith [s.property.2]⟩
  have hre : (2 * Real.pi * Complex.I * w * (u : ℂ)).re = -(2 * Real.pi * w.im * u) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc -(2 * Real.pi * w.im * u)
      ≤ |-(2 * Real.pi * w.im * u)| := le_abs_self _
    _ = 2 * Real.pi * |w.im| * |u| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ 2 * Real.pi * |w.im| * ((1 - 2 * h) / 2) := by
        gcongr
    _ = Real.pi * (1 - 2 * h) * |w.im| := by ring

private lemma phase_mul_expMid_nat_eq (h : ℝ) (K : ℕ) (j : Fin (2 * K + 1)) (n : ℕ) (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
        (((landauIdx K j : ℝ) + 1 / 2 : ℝ) : ℂ)) •
      expMid h (landauIdx K j) ((n : ℂ) + (θ : ℂ)) =
    ((-1 : ℂ) ^ n) • landauRestrict h K j (landauExp h K ((n : ℝ) + θ)) := by
  ext s
  simp only [smul_apply, smul_eq_mul, expMid_apply, landauRestrict,
    ContinuousMap.coe_mk, landauExp_apply]
  have hexp :
      2 * Real.pi * Complex.I * (θ : ℂ) * (((landauIdx K j : ℝ) + 1 / 2 : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * ((n : ℂ) + (θ : ℂ)) *
          ((s.val - ((landauIdx K j : ℝ) + 1 / 2) : ℝ) : ℂ) =
      (n : ℂ) * (Real.pi * Complex.I) +
        ((-(landauIdx K j + 1) * (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * (((n : ℝ) + θ : ℝ) : ℂ) * (s.val : ℂ) := by
    push_cast
    ring
  rw [← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

private lemma expMid_zero (h : ℝ) (k : ℤ) :
    expMid h k 0 = 1 := by
  ext s
  rw [expMid_apply]
  simp

private lemma expMid_add (h : ℝ) (k : ℤ) (w₁ w₂ : ℂ) :
    expMid h k (w₁ + w₂) = expMid h k w₁ * expMid h k w₂ := by
  ext s
  simp only [mul_apply, expMid_apply, ← Complex.exp_add]
  congr 1
  ring

private lemma star_expMid_int (h : ℝ) (k : ℤ) (m : ℤ) :
    star (expMid h k (m : ℂ)) = expMid h k ((-m : ℤ) : ℂ) := by
  ext s
  change starRingEnd ℂ (expMid h k (m : ℂ) s) = expMid h k ((-m : ℤ) : ℂ) s
  rw [expMid_apply, expMid_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  push_cast
  ring

private def expMidIntSpan (h : ℝ) (k : ℤ) : Submodule ℂ C(landauInterval h k, ℂ) :=
  Submodule.span ℂ (Set.range fun m : ℤ ↦ expMid h k (m : ℂ))

private def expMidStarSubalgebra (h : ℝ) (k : ℤ) :
    StarSubalgebra ℂ C(landauInterval h k, ℂ) where
  carrier := expMidIntSpan h k
  add_mem' ha hb := (expMidIntSpan h k).add_mem ha hb
  zero_mem' := (expMidIntSpan h k).zero_mem
  mul_mem' {a b} ha hb := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨m₁, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨m₂, rfl⟩
        have hmul : expMid h k (m₁ : ℂ) * expMid h k (m₂ : ℂ) =
            expMid h k ((m₁ + m₂ : ℤ) : ℂ) := by
          rw [Int.cast_add, expMid_add]
        rw [hmul]
        exact Submodule.subset_span ⟨m₁ + m₂, rfl⟩
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact (expMidIntSpan h k).add_mem hx hy
      · intro c x _ hx
        rw [mul_smul_comm]
        exact (expMidIntSpan h k).smul_mem c hx
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact (expMidIntSpan h k).add_mem hx hy
    · intro c x _ hx
      rw [smul_mul_assoc]
      exact (expMidIntSpan h k).smul_mem c hx
  algebraMap_mem' r := by
    have hr : algebraMap ℂ C(landauInterval h k, ℂ) r = r • expMid h k ((0 : ℤ) : ℂ) := by
      rw [Int.cast_zero, expMid_zero, Algebra.algebraMap_eq_smul_one]
    rw [hr]
    exact (expMidIntSpan h k).smul_mem r (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {a} ha := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨m, rfl⟩
      rw [star_expMid_int]
      exact Submodule.subset_span ⟨-m, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [star_add]
      exact (expMidIntSpan h k).add_mem hx hy
    · intro c x _ hx
      rw [star_smul]
      exact (expMidIntSpan h k).smul_mem (star c) hx

private lemma expMidStarSubalgebra_separatesPoints {h : ℝ} (hh0 : 0 < h) (k : ℤ) :
    (expMidStarSubalgebra h k).SeparatesPoints := by
  intro s₁ s₂ hsne
  refine ⟨expMid h k ((1 : ℤ) : ℂ), ?_, ?_⟩
  · exact ⟨expMid h k ((1 : ℤ) : ℂ), Submodule.subset_span ⟨1, rfl⟩, rfl⟩
  · intro heq
    change expMid h k ((1 : ℤ) : ℂ) s₁ = expMid h k ((1 : ℤ) : ℂ) s₂ at heq
    rw [expMid_apply, expMid_apply, Int.cast_one, mul_one,
      Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨m, hm⟩ := heq
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hsub_c : ((s₁.val - s₂.val : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc 2 * Real.pi * Complex.I * ((s₁.val - s₂.val : ℝ) : ℂ)
          = 2 * Real.pi * Complex.I * ((s₁.val - ((k : ℝ) + 1 / 2) : ℝ) : ℂ) -
              2 * Real.pi * Complex.I * ((s₂.val - ((k : ℝ) + 1 / 2) : ℝ) : ℂ) := by
              push_cast; ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [hm]; ring
        _ = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
    have hsub : s₁.val - s₂.val = (m : ℝ) := by
      have := congrArg Complex.re hsub_c
      simpa using this
    have hm0 : m = 0 := by
      have hlt1 : (m : ℝ) < 1 := by linarith [s₁.property.2, s₂.property.1]
      have hgt1 : (-1 : ℝ) < (m : ℝ) := by linarith [s₁.property.1, s₂.property.2]
      have hm_le : m ≤ 0 := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
      have hm_ge : 0 ≤ m := Int.lt_iff_add_one_le.mp (by exact_mod_cast hgt1)
      omega
    rw [hm0, Int.cast_zero, sub_eq_zero] at hsub
    exact hsne (Subtype.ext hsub)

private lemma dual_interval_eq_zero_of_expMid {h : ℝ} (hh0 : 0 < h) (k : ℤ)
    (L : StrongDual ℂ C(landauInterval h k, ℂ))
    (hL : ∀ w : ℂ, L (expMid h k w) = 0) :
    L = 0 := by
  have htop : (expMidStarSubalgebra h k).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (expMidStarSubalgebra h k) (expMidStarSubalgebra_separatesPoints hh0 k)
  have hker_span : ∀ g ∈ expMidIntSpan h k, L g = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨m, rfl⟩
      exact hL (m : ℂ)
    · exact map_zero L
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  have hclosed : IsClosed {g : C(landauInterval h k, ℂ) | L g = 0} :=
    isClosed_eq L.continuous continuous_const
  have hcl : closure (expMidStarSubalgebra h k : Set C(landauInterval h k, ℂ)) ⊆
      {g : C(landauInterval h k, ℂ) | L g = 0} :=
    closure_minimal (fun g hg ↦ hker_span g hg) hclosed
  ext g
  rw [zero_apply]
  have hg_mem : g ∈ (expMidStarSubalgebra h k).topologicalClosure := by
    rw [htop]
    trivial
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hg_mem
  exact hcl hg_mem

private lemma tendsto_log_div_landauBlockStart_pair (r N : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        Real.log (landauBlockStart (Nat.pair r (m + N + 1)) : ℝ) /
          Real.log (landauBlockStart (Nat.pair r (m + N + 1) + 1) : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · have hA2 : (2 : ℝ) ≤ (landauBlockStart (Nat.pair r (m + N + 1)) : ℝ) := by
      exact_mod_cast two_le_landauBlockStart (Nat.pair r (m + N + 1))
    have hB2 : (2 : ℝ) ≤ (landauBlockStart (Nat.pair r (m + N + 1) + 1) : ℝ) := by
      exact_mod_cast two_le_landauBlockStart (Nat.pair r (m + N + 1) + 1)
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  · set p : ℕ := Nat.pair r (m + N + 1)
    have hp_ge : m + N + 1 ≤ p := Nat.right_le_pair r (m + N + 1)
    have hA2 : (2 : ℝ) ≤ (landauBlockStart p : ℝ) := by
      exact_mod_cast two_le_landauBlockStart p
    have hlog_pos : 0 < Real.log (landauBlockStart p : ℝ) := Real.log_pos (by linarith)
    rw [landauBlockStart_succ, Nat.cast_pow, Real.log_pow,
      mul_comm ((p + 2 : ℕ) : ℝ), div_mul_eq_div_div, div_self hlog_pos.ne']
    gcongr
    have hp_cast : (m : ℝ) + 1 ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ p + 2)
    linarith

/-- Every continuous linear functional `Λ` on `C(landauDomain h K, ℂ)` that annihilates the
tail Landau exponentials `{exp (2 π i λ_n t)}_{n > N}` vanishes identically. -/
theorem landau_annihilator_eq_zero {ε h : ℝ} (hε : 0 < ε) (hh0 : 0 < h) (hh1 : h < 1 / 2)
    (K N : ℕ) (Λ : StrongDual ℂ C(landauDomain h K, ℂ))
    (hΛ : ∀ n : ℕ, N < n → Λ (landauExp h K (landauSeq ε n)) = 0) :
    Λ = 0 := by
  let L : (j : Fin (2 * K + 1)) → StrongDual ℂ C(landauInterval h (landauIdx K j), ℂ) :=
    fun j ↦ Λ.comp (landauExtendCLM hh1 K (landauIdx K j))
  let Φ : Fin (2 * K + 1) → ℂ → ℂ :=
    fun j w ↦ L j (expMid h (landauIdx K j) w)
  let phase : ℕ → Fin (2 * K + 1) → ℂ :=
    fun r j ↦ Complex.exp (2 * Real.pi * Complex.I * (landauShift ε r : ℂ) *
      (((landauIdx K j : ℝ) + 1 / 2 : ℝ) : ℂ))
  let Ψ : ℕ → ℂ → ℂ :=
    fun r z ↦ ∑ j : Fin (2 * K + 1), phase r j * Φ j (z + (landauShift ε r : ℂ))
  have hΨ_zero : ∀ r : ℕ, Ψ r = 0 := by
    intro r
    let A : ℕ → ℕ := fun m ↦ landauBlockStart (Nat.pair r (m + N + 1))
    let B : ℕ → ℕ := fun m ↦ landauBlockStart (Nat.pair r (m + N + 1) + 1)
    have hdiff : Differentiable ℂ (Ψ r) := by
      refine Differentiable.fun_sum fun j _ ↦ Differentiable.const_mul ?_ (phase r j)
      exact (L j).differentiable.comp
        ((differentiable_expMid h (landauIdx K j)).comp (differentiable_id.add_const _))
    have hσ0 : 0 ≤ Real.pi * (1 - 2 * h) := by nlinarith [Real.pi_pos]
    have hσpi : Real.pi * (1 - 2 * h) < Real.pi := by nlinarith [Real.pi_pos]
    let C : ℝ := ∑ j : Fin (2 * K + 1), ‖L j‖
    have hbound : ∀ z : ℂ, ‖Ψ r z‖ ≤ C * Real.exp (Real.pi * (1 - 2 * h) * |z.im|) := by
      intro z
      calc ‖Ψ r z‖
          ≤ ∑ j : Fin (2 * K + 1),
              ‖phase r j * Φ j (z + (landauShift ε r : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (2 * K + 1),
              ‖L j‖ * Real.exp (Real.pi * (1 - 2 * h) * |z.im|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            have hphase_norm : ‖phase r j‖ = 1 := by
              dsimp [phase]
              have heq : 2 * Real.pi * Complex.I * (landauShift ε r : ℂ) *
                  (((landauIdx K j : ℝ) + 1 / 2 : ℝ) : ℂ) =
                  ((2 * Real.pi * landauShift ε r *
                    ((landauIdx K j : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [heq, Complex.norm_exp_ofReal_mul_I]
            rw [hphase_norm, one_mul]
            have him : (z + (landauShift ε r : ℂ)).im = z.im := by simp
            calc ‖L j (expMid h (landauIdx K j) (z + (landauShift ε r : ℂ)))‖
                ≤ ‖L j‖ * ‖expMid h (landauIdx K j) (z + (landauShift ε r : ℂ))‖ :=
                  (L j).le_opNorm _
              _ ≤ ‖L j‖ *
                    Real.exp (Real.pi * (1 - 2 * h) * |(z + (landauShift ε r : ℂ)).im|) := by
                  gcongr
                  exact norm_expMid_le h (landauIdx K j) _
              _ = ‖L j‖ * Real.exp (Real.pi * (1 - 2 * h) * |z.im|) := by rw [him]
        _ = C * Real.exp (Real.pi * (1 - 2 * h) * |z.im|) := by
            rw [← Finset.sum_mul]
    have hAB : ∀ m : ℕ, A m < B m := fun m ↦
      strictMono_landauBlockStart (by omega)
    have hA_top : Tendsto A atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun m hm ↦ ?_⟩
      have hp : m + N + 1 ≤ Nat.pair r (m + N + 1) := Nat.right_le_pair r (m + N + 1)
      have h2 := add_two_le_landauBlockStart (Nat.pair r (m + N + 1))
      dsimp [A]
      omega
    have hblock_zero : ∀ m : ℕ, ∀ n : ℕ, A m ≤ n → n < B m → Ψ r (n : ℂ) = 0 := by
      intro m n hlo hhi
      have hpart : landauPartition n = r := by
        rw [landauPartition, landauBlockIndex_eq_of_mem hlo hhi, Nat.unpair_pair]
      have hnN : N < n := by
        have hp : m + N + 1 ≤ Nat.pair r (m + N + 1) := Nat.right_le_pair r (m + N + 1)
        have h2 := add_two_le_landauBlockStart (Nat.pair r (m + N + 1))
        dsimp [A] at hlo
        omega
      have hseq : landauSeq ε n = (n : ℝ) + landauShift ε r := by
        rw [landauSeq_def, hpart]
      have hterm : ∀ j : Fin (2 * K + 1),
          phase r j * Φ j ((n : ℂ) + (landauShift ε r : ℂ)) =
            ((-1 : ℂ) ^ n) *
              Λ (landauExtendCLM hh1 K (landauIdx K j)
                (landauRestrict h K j (landauExp h K (landauSeq ε n)))) := by
        intro j
        change phase r j * L j (expMid h (landauIdx K j) ((n : ℂ) + (landauShift ε r : ℂ))) =
          ((-1 : ℂ) ^ n) * L j (landauRestrict h K j (landauExp h K (landauSeq ε n)))
        rw [← smul_eq_mul, ← (L j).map_smul, phase_mul_expMid_nat_eq, (L j).map_smul,
          smul_eq_mul, hseq]
      dsimp [Ψ]
      simp_rw [hterm, ← Finset.mul_sum, ← map_sum,
        sum_landauExtendCLM_restrict hh0 hh1 K (landauExp h K (landauSeq ε n)),
        hΛ n hnN, mul_zero]
    exact Complex.entire_eq_zero_of_expType_lt_pi_of_block_zeros hdiff hσ0 hσpi hbound
      hAB hA_top (tendsto_log_div_landauBlockStart_pair r N) hblock_zero
  have hΦ_zero : ∀ (w : ℂ) (j : Fin (2 * K + 1)), Φ j w = 0 := by
    intro w
    let f : Fin (2 * K + 1) → ℂ :=
      fun i ↦ Complex.exp (2 * Real.pi * Complex.I * (landauShift ε i.val : ℂ))
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
      Fin.ext (exp_landauShift_injective hε heq)
    have hsum_zero :
        ∀ i : Fin (2 * K + 1), ∑ j : Fin (2 * K + 1), f i ^ (j : ℕ) * Φ j w = 0 := by
      intro i
      have hΨ_eval : Ψ i.val (w - (landauShift ε i.val : ℂ)) = 0 := by
        rw [hΨ_zero i.val]
        rfl
      dsimp [Ψ] at hΨ_eval
      simp only [sub_add_cancel] at hΨ_eval
      let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (landauShift ε i.val : ℂ) *
        ((-(K : ℝ) + 1 / 2 : ℝ) : ℂ))
      have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
      have hfactor : ∀ j : Fin (2 * K + 1), phase i.val j = c * f i ^ (j : ℕ) := by
        intro j
        dsimp [phase, c, f]
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 1
        have hj : (landauIdx K j : ℝ) = -(K : ℝ) + (j.val : ℝ) := by
          dsimp [landauIdx]
          push_cast
          ring
        rw [hj]
        push_cast
        ring
      simp_rw [hfactor, mul_assoc, ← Finset.mul_sum] at hΨ_eval
      exact (mul_eq_zero.mp hΨ_eval).resolve_left hc_ne
    have hv := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf_inj hsum_zero
    exact fun j ↦ congrFun hv j
  have hL_zero : ∀ j : Fin (2 * K + 1), L j = 0 := fun j ↦
    dual_interval_eq_zero_of_expMid hh0 (landauIdx K j) (L j) (fun w ↦ hΦ_zero w j)
  ext F
  rw [zero_apply, ← sum_landauExtendCLM_restrict hh0 hh1 K F, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change L j (landauRestrict h K j F) = 0
  rw [hL_zero j, zero_apply]

/-- Completeness of Landau's perturbed exponential tail `{exp (2 π i λ_n t)}_{n > N}` in
`C(landauDomain h K, ℂ)` for every `ε > 0`, `0 < h < 1 / 2`, and `K, N ∈ ℕ`. -/
theorem landau_complete_continuousMap {ε h : ℝ} (hε : 0 < ε) (hh0 : 0 < h) (hh1 : h < 1 / 2)
    (K N : ℕ) :
    Dense (Submodule.span ℂ
      (Set.range fun n : {n : ℕ // N < n} ↦ landauExp h K (landauSeq ε n.val)) :
      Set C(landauDomain h K, ℂ)) := by
  let W : Submodule ℂ C(landauDomain h K, ℂ) :=
    Submodule.span ℂ (Set.range fun n : {n : ℕ // N < n} ↦ landauExp h K (landauSeq ε n.val))
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun f ↦ ?_
  by_contra hf
  have hconv : Convex ℝ (closure (W : Set C(landauDomain h K, ℂ))) := by
    rw [← W.topologicalClosure_coe]
    exact (W.topologicalClosure.restrictScalars ℝ).convex
  obtain ⟨Λ, u, hΛ_lt, hu_lt⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv isClosed_closure hf
  have hu_pos : 0 < u := by
    simpa using hΛ_lt 0 (subset_closure W.zero_mem)
  have hΛ_zero_on_tail : ∀ n : ℕ, N < n → Λ (landauExp h K (landauSeq ε n)) = 0 := by
    intro n hn
    let g := landauExp h K (landauSeq ε n)
    have hg : g ∈ W := Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    by_contra hne
    let c : ℂ := (u : ℂ) * (Λ g)⁻¹
    have hcg : c • g ∈ closure (W : Set C(landauDomain h K, ℂ)) :=
      subset_closure (W.smul_mem c hg)
    have hlt := hΛ_lt (c • g) hcg
    have heval : Λ (c • g) = (u : ℂ) := by
      rw [map_smul, smul_eq_mul]
      dsimp [c]
      exact inv_mul_cancel_right₀ hne (u : ℂ)
    simp [heval] at hlt
  have hΛ0 := landau_annihilator_eq_zero hε hh0 hh1 K N Λ hΛ_zero_on_tail
  rw [hΛ0, zero_apply, map_zero] at hu_lt
  linarith

/-- Landau's 1964 theorem: for every `ε > 0`, there exists a real frequency sequence `lam : ℕ → ℝ`
satisfying `|lam n - n| < ε` for all `n : ℕ` whose tails `{exp (2 π i (lam n) t)}_{n > N}` span a
dense subspace of `C(landauDomain h K, ℂ)` for every `0 < h < 1 / 2` and `K, N ∈ ℕ`. -/
theorem exists_landau_complete_exponentials {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℕ → ℝ, (∀ n : ℕ, |lam n - (n : ℝ)| < ε) ∧
      ∀ {h : ℝ}, 0 < h → h < 1 / 2 → ∀ K N : ℕ,
        Dense (Submodule.span ℂ
          (Set.range fun n : {n : ℕ // N < n} ↦ landauExp h K (lam n.val)) :
          Set C(landauDomain h K, ℂ)) :=
  ⟨landauSeq ε, abs_landauSeq_sub_lt hε,
    fun hh0 hh1 K N ↦ landau_complete_continuousMap hε hh0 hh1 K N⟩

/-! ### Section 4: Intended-Domain Non-Vacuity and Unperturbed Sharpness Witnesses -/

/-- Intended-domain witness showing `landauDomain (1 / 4) 1` is nonempty (`1 / 2 ∈ Ω_{1/4, 1}`). -/
theorem landauDomain_nonempty_witness :
    (1 / 2 : ℝ) ∈ landauDomain (1 / 4) 1 := by
  rw [mem_landauDomain_iff]
  exact ⟨0, by omega, by omega, by norm_num, by norm_num⟩

/-- Sharpness witness: without perturbation (`ε = 0`), the integer exponential system
`{exp (2 π i n t)}_{n ∈ ℕ}` is `1`-periodic and therefore fails to be dense in
`C(landauDomain (1 / 4) 1, ℂ)`. -/
theorem not_complete_integer_exponentials_two_intervals :
    ¬ Dense (Submodule.span ℂ
      (Set.range fun n : ℕ ↦ landauExp (1 / 4) 1 (n : ℝ)) :
      Set C(landauDomain (1 / 4) 1, ℂ)) := by
  intro hdense
  have hx₀_mem : (1 / 2 : ℝ) ∈ landauDomain (1 / 4) 1 := landauDomain_nonempty_witness
  have hx₁_mem : (-1 / 2 : ℝ) ∈ landauDomain (1 / 4) 1 := by
    rw [mem_landauDomain_iff]
    exact ⟨-1, by omega, by omega, by norm_num, by norm_num⟩
  let x₀ : landauDomain (1 / 4) 1 := ⟨1 / 2, hx₀_mem⟩
  let x₁ : landauDomain (1 / 4) 1 := ⟨-1 / 2, hx₁_mem⟩
  let S := Submodule.span ℂ (Set.range fun n : ℕ ↦ landauExp (1 / 4) 1 (n : ℝ))
  have hper_span : ∀ g ∈ S, g x₀ = g x₁ := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨n, rfl⟩
      rw [landauExp_apply, landauExp_apply]
      have hshift :
          2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) * (x₀.val : ℂ) =
            2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) * (x₁.val : ℂ) +
              ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        change 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) +
            ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
        push_cast
        ring
      rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rfl
    · intro u v _ _ hu hv
      simp [hu, hv]
    · intro c u _ hu
      simp [hu]
  have hclosed : IsClosed {g : C(landauDomain (1 / 4) 1, ℂ) | g x₀ = g x₁} :=
    isClosed_eq (continuous_eval_const x₀) (continuous_eval_const x₁)
  have hcl : closure (S : Set C(landauDomain (1 / 4) 1, ℂ)) ⊆
      {g : C(landauDomain (1 / 4) 1, ℂ) | g x₀ = g x₁} :=
    closure_minimal (fun g hg ↦ hper_span g hg) hclosed
  let f : C(landauDomain (1 / 4) 1, ℂ) := ⟨fun t ↦ (t.val : ℂ), by fun_prop⟩
  have hf_eq : f x₀ = f x₁ := hcl (hdense f)
  have hf_re : (f x₀).re = (f x₁).re := congrArg Complex.re hf_eq
  change (1 / 2 : ℝ) = (-1 / 2 : ℝ) at hf_re
  norm_num at hf_re

end Fourier
