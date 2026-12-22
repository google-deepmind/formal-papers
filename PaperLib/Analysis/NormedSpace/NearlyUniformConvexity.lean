module

public import PaperLib.Analysis.NormedSpace.KadecKlee
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Nearly Uniform Convexity and the Uniform Kadec–Klee Property

This module develops sequence separation (`NormedSpace.seqSep`), the uniform Kadec–Klee property
(`NormedSpace.HasUniformKadecKlee`), nearly uniform convexity
(`NormedSpace.IsNearlyUniformlyConvex`), and `k`-nearly uniform convexity
(`NormedSpace.IsKNearlyUniformlyConvex`), Huff's full characterization of nearly uniformly convex
Banach spaces as reflexive spaces with the uniform Kadec–Klee property, the convexity hierarchy
`UniformConvexSpace → IsKNearlyUniformlyConvex → IsNearlyUniformlyConvex → HasUniformKadecKlee →
HasKadecKlee`, power-sum inequalities, and separating positive/negative witnesses.

## Main declarations

* `NormedSpace.seqSep`, `NormedSpace.IsEpsSeparated`, `NormedSpace.IsEpsSeparatedLe`: pairwise
  infimum separation of a sequence and its strict/non-strict `ε`-separation predicates.
* `NormedSpace.totallyBounded_range_or_exists_strictMono_isEpsSeparated`,
  `NormedSpace.seqSep_eq_zero_of_totallyBounded_range`: dichotomy between totally bounded range
  and `ε`-separated subsequences.
* `NormedSpace.hasKadecKlee_iff_sphere`: unit-sphere equivalence for `NormedSpace.HasKadecKlee`
  over `RCLike` scalars.
* `NormedSpace.HasUniformKadecKlee`, `NormedSpace.HasUniformKadecKlee.toHasKadecKlee`: the uniform
  Kadec–Klee property and its implication to `NormedSpace.HasKadecKlee`.
* `NormedSpace.IsNearlyUniformlyConvex`, `NormedSpace.IsKNearlyUniformlyConvex`,
  `NormedSpace.IsKNearlyUniformlyConvexUnrestricted`: Huff's nearly uniform convexity and
  Kutzarova's `k`-nearly uniform convexity (ordered and unrestricted).
* `UniformConvexSpace.exists_forall_sphere_norm_add_lt_two_sub`,
  `UniformConvexSpace.toIsKNearlyUniformlyConvex`, `UniformConvexSpace.toIsNearlyUniformlyConvex`,
  `NormedSpace.IsKNearlyUniformlyConvex.succ`,
  `NormedSpace.IsKNearlyUniformlyConvex.toIsNearlyUniformlyConvex`,
  `NormedSpace.IsNearlyUniformlyConvex.toHasUniformKadecKlee`: the convexity implication hierarchy.
* `NormedSpace.IsNearlyUniformlyConvex.nonempty_iInter_of_antitone_isClosed_convex_isBounded`,
  `NormedSpace.IsNearlyUniformlyConvex.surjective_inclusionInDoubleDual`,
  `NormedSpace.isNearlyUniformlyConvex_of_surjective_inclusionInDoubleDual_of_hasUniformKadecKlee`,
  `NormedSpace.isNearlyUniformlyConvex_iff_reflexive_and_hasUniformKadecKlee`: Huff's Cantor-type
  intersection theorem, reflexivity of NUC Banach spaces, and the full characterization
  `(NUC) ↔ reflexive ∧ (UKK)`.
* `NormedSpace.isNearlyUniformlyConvex_real`, `NormedSpace.hasUniformKadecKlee_real`,
  `NormedSpace.not_hasUniformKadecKlee_lp_two_prod_real`,
  `NormedSpace.not_isNearlyUniformlyConvex_lp_two_prod_real`,
  `NormedSpace.not_isKNearlyUniformlyConvex_lp_two_prod_real`: positive and negative witnesses.
* `Real.add_rpow_lt_one_of_pos_of_add_eq_one`,
  `Real.abs_add_rpow_le_two_rpow_sub_one_mul_add`,
  `NormedSpace.exists_abs_norm_add_rpow_sub_norm_rpow_lt`,
  `NormedSpace.exists_abs_norm_add_rpow_sub_norm_rpow_lt_of_rpow_le`: power-sum convexity bounds
  and uniform continuity of `‖·‖ ^ p` on bounded sets.
-/

public section

open Bornology Filter Function Metric Set
open scoped Topology

namespace NormedSpace

section SeqSep

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Pairwise infimum separation of a sequence `x : ℕ → E`:
`sep(x) = inf {‖x n - x m‖ : n ≠ m}`. -/
noncomputable def seqSep (x : ℕ → E) : ℝ :=
  sInf ((fun p : ℕ × ℕ ↦ ‖x p.1 - x p.2‖) '' {p : ℕ × ℕ | p.1 ≠ p.2})

/-- Defining infimum formula for `NormedSpace.seqSep`. -/
theorem seqSep_def (x : ℕ → E) :
    seqSep x = sInf ((fun p : ℕ × ℕ ↦ ‖x p.1 - x p.2‖) '' {p : ℕ × ℕ | p.1 ≠ p.2}) :=
  (rfl)

/-- A sequence `x : ℕ → E` is strictly `ε`-separated if `ε < seqSep x`. -/
def IsEpsSeparated (ε : ℝ) (x : ℕ → E) : Prop :=
  ε < seqSep x

/-- Defining characterization of `NormedSpace.IsEpsSeparated`. -/
@[simp, grind =]
theorem isEpsSeparated_iff {ε : ℝ} {x : ℕ → E} :
    IsEpsSeparated ε x ↔ ε < seqSep x :=
  Iff.rfl

/-- A sequence `x : ℕ → E` is non-strictly `ε`-separated if `ε ≤ ‖x n - x m‖` for all
`n ≠ m`. -/
def IsEpsSeparatedLe (ε : ℝ) (x : ℕ → E) : Prop :=
  ∀ ⦃n m : ℕ⦄, n ≠ m → ε ≤ ‖x n - x m‖

/-- Defining characterization of `NormedSpace.IsEpsSeparatedLe`. -/
@[grind =]
theorem isEpsSeparatedLe_iff {ε : ℝ} {x : ℕ → E} :
    IsEpsSeparatedLe ε x ↔ ∀ ⦃n m : ℕ⦄, n ≠ m → ε ≤ ‖x n - x m‖ :=
  Iff.rfl

/-- The set of off-diagonal pairwise distances of a sequence `ℕ → E` is nonempty. -/
theorem seqSep_image_nonempty (x : ℕ → E) :
    ((fun p : ℕ × ℕ ↦ ‖x p.1 - x p.2‖) '' {p : ℕ × ℕ | p.1 ≠ p.2}).Nonempty :=
  ⟨‖x 0 - x 1‖, ⟨(0, 1), zero_ne_one, rfl⟩⟩

/-- The set of off-diagonal pairwise distances of a sequence `ℕ → E` is bounded below by `0`. -/
theorem seqSep_image_bddBelow (x : ℕ → E) :
    BddBelow ((fun p : ℕ × ℕ ↦ ‖x p.1 - x p.2‖) '' {p : ℕ × ℕ | p.1 ≠ p.2}) :=
  ⟨0, by rintro _ ⟨p, -, rfl⟩; exact norm_nonneg _⟩

/-- The separation `seqSep x` is nonnegative. -/
theorem seqSep_nonneg (x : ℕ → E) : 0 ≤ seqSep x :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- For any distinct indices `n ≠ m`, `seqSep x ≤ ‖x n - x m‖`. -/
theorem seqSep_le_norm_sub {x : ℕ → E} {n m : ℕ} (hnm : n ≠ m) :
    seqSep x ≤ ‖x n - x m‖ :=
  csInf_le (seqSep_image_bddBelow x) ⟨(n, m), hnm, rfl⟩

/-- Lower bound characterization of `seqSep x`. -/
theorem le_seqSep_iff {ε : ℝ} {x : ℕ → E} :
    ε ≤ seqSep x ↔ ∀ ⦃n m : ℕ⦄, n ≠ m → ε ≤ ‖x n - x m‖ := by
  rw [seqSep_def, le_csInf_iff (seqSep_image_bddBelow x) (seqSep_image_nonempty x)]
  exact ⟨fun h n m hnm ↦ h _ ⟨(n, m), hnm, rfl⟩, fun h _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ h hp⟩

/-- Equivalence between `IsEpsSeparatedLe ε x` and `ε ≤ seqSep x`. -/
theorem isEpsSeparatedLe_iff_le_seqSep {ε : ℝ} {x : ℕ → E} :
    IsEpsSeparatedLe ε x ↔ ε ≤ seqSep x :=
  isEpsSeparatedLe_iff.trans le_seqSep_iff.symm

/-- Strict `ε`-separation implies non-strict `ε`-separation. -/
theorem IsEpsSeparated.isEpsSeparatedLe {ε : ℝ} {x : ℕ → E} (hx : IsEpsSeparated ε x) :
    IsEpsSeparatedLe ε x :=
  isEpsSeparatedLe_iff_le_seqSep.2 (isEpsSeparated_iff.1 hx).le

/-- Every pair of distinct terms in a strictly `ε`-separated sequence has distance `> ε`. -/
theorem IsEpsSeparated.lt_norm_sub {ε : ℝ} {x : ℕ → E} (hx : IsEpsSeparated ε x)
    {n m : ℕ} (hnm : n ≠ m) : ε < ‖x n - x m‖ :=
  (isEpsSeparated_iff.1 hx).trans_le (seqSep_le_norm_sub hnm)

/-- Passing to an injective reindexing cannot decrease `seqSep`. -/
theorem seqSep_le_seqSep_comp_of_injective {x : ℕ → E} {φ : ℕ → ℕ}
    (hφ : Function.Injective φ) : seqSep x ≤ seqSep (x ∘ φ) :=
  le_seqSep_iff.2 fun _ _ hnm ↦ seqSep_le_norm_sub (hφ.ne hnm)

/-- Strict `ε`-separation is inherited by any strictly monotone subsequence. -/
theorem IsEpsSeparated.comp_of_strictMono {ε : ℝ} {x : ℕ → E} (hx : IsEpsSeparated ε x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsEpsSeparated ε (x ∘ φ) :=
  isEpsSeparated_iff.2
    ((isEpsSeparated_iff.1 hx).trans_le (seqSep_le_seqSep_comp_of_injective hφ.injective))

/-- Strict `ε`-separation is preserved by shifting the starting index. -/
theorem IsEpsSeparated.shift {ε : ℝ} {x : ℕ → E} (hx : IsEpsSeparated ε x) (k : ℕ) :
    IsEpsSeparated ε (fun n ↦ x (n + k)) :=
  hx.comp_of_strictMono (fun _ _ hab ↦ Nat.add_lt_add_right hab k)

/-- **Separation–total-boundedness dichotomy**: every sequence in a seminormed group either has
totally bounded range or admits a strictly monotone `ε`-separated subsequence for some `ε > 0`. -/
theorem totallyBounded_range_or_exists_strictMono_isEpsSeparated (x : ℕ → E) :
    TotallyBounded (Set.range x) ∨
      ∃ ε > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsEpsSeparated ε (x ∘ φ) := by
  by_cases htb : TotallyBounded (Set.range x)
  · exact Or.inl htb
  · right
    rw [Metric.totallyBounded_iff] at htb
    push Not at htb
    obtain ⟨δ, hδ, hnot⟩ := htb
    have hstep (N : ℕ) : ∃ m : ℕ, N ≤ m ∧ ∀ k < N, δ ≤ ‖x m - x k‖ := by
      have hfin : (x '' {k : ℕ | k < N}).Finite := (Set.finite_lt_nat N).image x
      obtain ⟨z, ⟨m, rfl⟩, hm⟩ := not_subset.1 (hnot (x '' {k : ℕ | k < N}) hfin)
      simp only [mem_iUnion, exists_prop, not_exists, not_and] at hm
      have hm' : ∀ k < N, δ ≤ ‖x m - x k‖ := fun k hk ↦ by
        simpa [mem_ball, dist_eq_norm, not_lt] using hm (x k) ⟨k, hk, rfl⟩
      have hNm : N ≤ m := by
        by_contra! hmN
        have := hm' m hmN
        rw [sub_self, norm_zero] at this
        linarith
      exact ⟨m, hNm, hm'⟩
    let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hstep (prev + 1)))
    have hφ_succ (n : ℕ) : φ n + 1 ≤ φ (n + 1) ∧ ∀ k < φ n + 1, δ ≤ ‖x (φ (n + 1)) - x k‖ :=
      Classical.choose_spec (hstep (φ n + 1))
    have hφ : StrictMono φ :=
      strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hφ_succ n).1
    have hsep_pair {i j : ℕ} (hij : i < j) : δ ≤ ‖x (φ i) - x (φ j)‖ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
      rw [norm_sub_rev]
      exact (hφ_succ k).2 (φ i) (Nat.lt_succ_of_le (hφ.monotone (Nat.lt_succ_iff.1 hij)))
    refine ⟨δ / 2, half_pos hδ, φ, hφ, isEpsSeparated_iff.2 ?_⟩
    refine lt_of_lt_of_le (half_lt_self hδ) (le_seqSep_iff.2 fun i j hij ↦ ?_)
    rcases hij.lt_or_gt with hlt | hgt
    · exact hsep_pair hlt
    · rw [norm_sub_rev]; exact hsep_pair hgt

/-- A sequence with totally bounded range has separation `0`. -/
theorem seqSep_eq_zero_of_totallyBounded_range {x : ℕ → E}
    (htb : TotallyBounded (Set.range x)) : seqSep x = 0 := by
  refine le_antisymm ?_ (seqSep_nonneg x)
  by_contra! hpos
  obtain ⟨t, htfin, hcov⟩ := (Metric.totallyBounded_iff.1 htb) (seqSep x / 2) (half_pos hpos)
  classical
  let s : Finset E := htfin.toFinset
  have hchoice (n : ℕ) : ∃ y ∈ s, dist (x n) y < seqSep x / 2 := by
    have hx := hcov (mem_range_self n)
    simp only [mem_iUnion, mem_ball, exists_prop] at hx
    obtain ⟨y, hyt, hy⟩ := hx
    exact ⟨y, htfin.mem_toFinset.2 hyt, hy⟩
  choose f hf_mem hf_dist using hchoice
  have hcard : s.card < (Finset.univ : Finset (Fin (s.card + 1))).card := by simp
  obtain ⟨i, -, j, -, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun (i : Fin (s.card + 1)) _ ↦ hf_mem i)
  have htri : ‖x i - x j‖ ≤ dist (x i) (f i) + dist (x j) (f j) := by
    rw [← dist_eq_norm, heq]
    exact dist_triangle_right (x i) (x j) (f j)
  have hlt : ‖x i - x j‖ < seqSep x := by linarith [hf_dist i, hf_dist j]
  exact hlt.not_ge (seqSep_le_norm_sub (Fin.val_injective.ne hij))

/-- Positive separation witness: the natural-number sequence in `ℝ` has separation `1`. -/
theorem seqSep_natCast_real : seqSep (fun n : ℕ ↦ (n : ℝ)) = 1 := by
  refine le_antisymm ?_ (le_seqSep_iff.2 fun n m hnm ↦ ?_)
  · simpa using seqSep_le_norm_sub (x := fun n : ℕ ↦ (n : ℝ)) zero_ne_one
  · rw [Real.norm_eq_abs]
    rcases hnm.lt_or_gt with hlt | hgt
    · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith

/-- Zero separation witness: every constant sequence has separation `0`. -/
theorem seqSep_const (c : E) : seqSep (fun _ : ℕ ↦ c) = 0 := by
  refine le_antisymm ?_ (seqSep_nonneg _)
  simpa using seqSep_le_norm_sub (x := fun _ : ℕ ↦ c) zero_ne_one

end SeqSep

section KadecKleeSphere

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Unit-sphere equivalence for Kadec–Klee**: a normed space over `ℝ` or `ℂ` has the
Kadec–Klee property if and only if every sequence on the unit sphere converging weakly to a unit
vector converges to it in norm. -/
theorem hasKadecKlee_iff_sphere :
    HasKadecKlee 𝕜 E ↔
      ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, ‖u n‖ = 1) → ‖x‖ = 1 →
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
        Tendsto u atTop (𝓝 x) := by
  constructor
  · intro _ u x hu hx hweak
    refine HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hweak ?_
    simpa only [hu, hx] using tendsto_const_nhds
  · intro hsphere
    rw [hasKadecKlee_iff]
    intro u x hweak hnorm
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [norm_zero] at hnorm
      exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      set w : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hev_pos : ∀ᶠ n in atTop, 0 < ‖u n‖ := hnorm.eventually (Ioi_mem_nhds hx_pos)
      classical
      let v : ℕ → E := fun n ↦ if 0 < ‖u n‖ then ((‖u n‖⁻¹ : ℝ) : 𝕜) • u n else w
      have hv_norm (n : ℕ) : ‖v n‖ = 1 := by
        dsimp only [v]; split_ifs with hn
        · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hn.le),
            inv_mul_cancel₀ hn.ne']
        · exact hw_norm
      have hv_eq : v =ᶠ[atTop] fun n ↦ ((‖u n‖⁻¹ : ℝ) : 𝕜) • u n :=
        hev_pos.mono fun n hn ↦ ite_eq_left hn
      have hinv_tendsto : Tendsto (fun n ↦ ((‖u n‖⁻¹ : ℝ) : 𝕜)) atTop (𝓝 ((‖x‖⁻¹ : ℝ) : 𝕜)) :=
        (RCLike.continuous_ofReal.tendsto ‖x‖⁻¹).comp (hnorm.inv₀ hx_pos.ne')
      have hv_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (v n)) atTop (𝓝 (toWeakSpace 𝕜 E w)) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
        intro g
        have hg_smul : Tendsto (fun n ↦ g (((‖u n‖⁻¹ : ℝ) : 𝕜) • u n)) atTop (𝓝 (g w)) := by
          simpa only [map_smul, smul_eq_mul, w] using
            hinv_tendsto.mul (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak g)
        exact hg_smul.congr' (hv_eq.symm.mono fun n hn ↦ congrArg g hn)
      have hsmul_tendsto : Tendsto (fun n ↦ (‖u n‖ : 𝕜) • v n) atTop (𝓝 ((‖x‖ : 𝕜) • w)) :=
        ((RCLike.continuous_ofReal.tendsto ‖x‖).comp hnorm).smul (hsphere hv_norm hw_norm hv_weak)
      have hw_back : (‖x‖ : 𝕜) • w = x := by
        simp only [w, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hx_pos.ne',
          RCLike.ofReal_one, one_smul]
      rw [hw_back] at hsmul_tendsto
      refine hsmul_tendsto.congr' (hev_pos.mono fun n hn ↦ ?_)
      simp only [v, ite_eq_left hn, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hn.ne',
        RCLike.ofReal_one, one_smul]

end KadecKleeSphere

/-- A seminormed space `E` over a nontrivially normed field `𝕜` has the *uniform Kadec–Klee
property* `(UKK)` if for every `ε > 0` there exists `δ > 0` such that the weak limit `x` of any
normalized `ε`-separated sequence satisfies `‖x‖ < 1 - δ`. -/
class HasUniformKadecKlee (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop where
  /-- Weak limits of normalized `ε`-separated sequences stay uniformly inside the open unit
  ball. -/
  forall_norm_lt_one_sub :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, ‖u n‖ = 1) → IsEpsSeparated ε u →
          Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
          ‖x‖ < 1 - δ

section UniformKadecKlee

variable {𝕜 E : Type*}

/-- Defining characterization of `NormedSpace.HasUniformKadecKlee`. -/
@[grind =]
theorem hasUniformKadecKlee_iff [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    HasUniformKadecKlee 𝕜 E ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, ‖u n‖ = 1) → IsEpsSeparated ε u →
            Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
            ‖x‖ < 1 - δ :=
  ⟨fun h ↦ h.forall_norm_lt_one_sub, fun h ↦ ⟨h⟩⟩

/-- **Closed-ball strengthening of the uniform Kadec–Klee property**: over `RCLike` scalars,
every weak limit of an `ε`-separated sequence in the closed unit ball satisfies `‖x‖ < 1 - δ`
for a uniform `δ > 0`. -/
theorem HasUniformKadecKlee.exists_forall_closedBall_norm_lt_one_sub
    [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [HasUniformKadecKlee 𝕜 E]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, ‖u n‖ ≤ 1) → IsEpsSeparated ε u →
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
        ‖x‖ < 1 - δ := by
  obtain ⟨δ₀, hδ₀, hukk⟩ :=
    HasUniformKadecKlee.forall_norm_lt_one_sub (𝕜 := 𝕜) (E := E) (half_pos hε)
  set δ' := min (1 / 4) (min (ε / 4) (δ₀ / 2))
  have hδ' : 0 < δ' := lt_min (by norm_num) (lt_min (by positivity) (half_pos hδ₀))
  have hδ'_quarter : δ' ≤ 1 / 4 := min_le_left _ _
  have hδ'_eps : δ' ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_delta : δ' ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ' / 2, half_pos hδ', fun u x hu hsep hweak ↦ ?_⟩
  obtain ⟨r, hr, φ, hφ, hnorm⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun n ↦ ‖u n‖) fun n ↦ ⟨norm_nonneg _, hu n⟩
  rcases le_or_gt r (1 - δ') with hrle | hrlt
  · have hwlsc := norm_le_liminf_of_tendsto_weak (hweak.comp hφ.tendsto_atTop)
    have hlim : liminf (fun n ↦ ‖u (φ n)‖) atTop = r := hnorm.liminf_eq
    linarith
  · have hr_pos : 0 < r := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hnorm.eventually (Ioi_mem_nhds hrlt))
    let ψ : ℕ → ℕ := fun n ↦ φ (n + N)
    have hψ : StrictMono ψ := hφ.comp (fun _ _ hab ↦ Nat.add_lt_add_right hab N)
    have hψ_norm (n : ℕ) : 1 - δ' < ‖u (ψ n)‖ := hN (n + N) (Nat.le_add_left N n)
    have hψ_pos (n : ℕ) : 0 < ‖u (ψ n)‖ := by linarith [hψ_norm n]
    let v : ℕ → E := fun n ↦ ((‖u (ψ n)‖⁻¹ : ℝ) : 𝕜) • u (ψ n)
    have hv_norm (n : ℕ) : ‖v n‖ = 1 := by
      simp only [v, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (hψ_pos n).le),
        inv_mul_cancel₀ (hψ_pos n).ne']
    have hv_dist (n : ℕ) : ‖v n - u (ψ n)‖ < δ' := by
      have hsub : v n - u (ψ n) = ((‖u (ψ n)‖⁻¹ - 1 : ℝ) : 𝕜) • u (ψ n) := by
        simp only [v, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
      have hinv : 1 ≤ ‖u (ψ n)‖⁻¹ := (one_le_inv₀ (hψ_pos n)).2 (hu (ψ n))
      rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.2 hinv), sub_mul,
        inv_mul_cancel₀ (hψ_pos n).ne', one_mul]
      linarith [hψ_norm n]
    have hv_sep : IsEpsSeparated (ε / 2) v := by
      rw [isEpsSeparated_iff]
      have hsub_le : seqSep u - 2 * δ' ≤ seqSep v := by
        refine le_seqSep_iff.2 fun n m hnm ↦ ?_
        have htri : ‖u (ψ n) - u (ψ m)‖ ≤ ‖u (ψ n) - v n‖ + ‖v n - v m‖ + ‖v m - u (ψ m)‖ := by
          have heq : u (ψ n) - u (ψ m) = (u (ψ n) - v n) + (v n - v m) + (v m - u (ψ m)) := by
            abel
          rw [heq]; exact norm_add₃_le
        have h1 := seqSep_le_norm_sub (x := u) (hψ.injective.ne hnm)
        rw [norm_sub_rev (u (ψ n)) (v n)] at htri
        linarith [hv_dist n, hv_dist m]
      linarith [isEpsSeparated_iff.1 hsep]
    have hinv_tendsto : Tendsto (fun n ↦ ((‖u (ψ n)‖⁻¹ : ℝ) : 𝕜)) atTop (𝓝 ((r⁻¹ : ℝ) : 𝕜)) :=
      (RCLike.continuous_ofReal.tendsto r⁻¹).comp
        ((hnorm.comp (tendsto_add_atTop_nat N)).inv₀ hr_pos.ne')
    have hv_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (v n)) atTop
        (𝓝 (toWeakSpace 𝕜 E (((r⁻¹ : ℝ) : 𝕜) • x))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro g
      simpa only [v, map_smul, smul_eq_mul] using hinv_tendsto.mul
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 (hweak.comp hψ.tendsto_atTop) g)
    have hlt := hukk hv_norm hv_sep hv_weak
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hr_pos.le)] at hlt
    have hx_lt : ‖x‖ < r * (1 - δ₀) := (inv_mul_lt_iff₀ hr_pos).1 hlt
    have hr_nonneg : 0 ≤ 1 - δ₀ := by
      have : 0 ≤ r⁻¹ * ‖x‖ := mul_nonneg (inv_nonneg.2 hr_pos.le) (norm_nonneg x)
      linarith [hlt]
    have hx_le : r * (1 - δ₀) ≤ 1 - δ₀ := mul_le_of_le_one_left hr_nonneg hr.2
    linarith

/-- Every space with the uniform Kadec–Klee property over `RCLike` scalars has the Kadec–Klee
property. -/
instance (priority := 100) HasUniformKadecKlee.toHasKadecKlee
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasUniformKadecKlee 𝕜 E] :
    HasKadecKlee 𝕜 E := by
  rw [hasKadecKlee_iff_sphere]
  intro u x hu hx hweak
  rw [Metric.tendsto_atTop]
  by_contra! hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex (N : ℕ) : ∃ n ≥ N, ε ≤ dist (u n) x := hfreq N
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    (fun _ prev ↦ Classical.choose (hex (prev + 1)))
  have hφ_succ (n : ℕ) : φ n + 1 ≤ φ (n + 1) ∧ ε ≤ dist (u (φ (n + 1))) x :=
    Classical.choose_spec (hex (φ n + 1))
  have hφ : StrictMono φ :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hφ_succ n).1
  have hφ_dist (n : ℕ) : ε ≤ ‖u (φ n) - x‖ := by
    cases n with
    | zero => simpa only [φ, Nat.rec_zero, dist_eq_norm] using (Classical.choose_spec (hex 0)).2
    | succ k => simpa only [dist_eq_norm] using (hφ_succ k).2
  let v : ℕ → E := u ∘ φ
  have hv_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (v n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) :=
    hweak.comp hφ.tendsto_atTop
  rcases totallyBounded_range_or_exists_strictMono_isEpsSeparated v with
    htb | ⟨δ, hδ, ψ, hψ, hsep⟩
  · let ι : E → UniformSpace.Completion E := ((↑) : E → UniformSpace.Completion E)
    have hcomp : IsCompact (closure (ι '' Set.range v)) :=
      isCompact_iff_totallyBounded_isComplete.2
        ⟨(htb.image (UniformSpace.Completion.uniformContinuous_coe E)).closure,
          isClosed_closure.isComplete⟩
    obtain ⟨y, _, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq (fun n ↦ subset_closure ⟨v n, ⟨n, rfl⟩, rfl⟩)
    have hcauchy : CauchySeq (v ∘ ψ) := by
      rw [Metric.cauchySeq_iff]
      intro η hη
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq η hη
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      simpa only [Function.comp_apply, ι, UniformSpace.Completion.dist_eq] using hN m hm n hn
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcauchy (ε / 2) (half_pos hε)
    have hweak_diff : Tendsto (fun m ↦ toWeakSpace 𝕜 E (v (ψ m) - v (ψ N))) atTop
        (𝓝 (toWeakSpace 𝕜 E (x - v (ψ N)))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have hf :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 (hv_weak.comp hψ.tendsto_atTop) f
      simpa only [map_sub] using hf.sub tendsto_const_nhds
    have hev : ∀ᶠ m in atTop, ‖v (ψ m) - v (ψ N)‖ ≤ ε / 2 :=
      eventually_atTop.2 ⟨N, fun m hm ↦ by
        simpa only [Function.comp_apply, dist_eq_norm] using (hN m hm N le_rfl).le⟩
    have hlim_le : liminf (fun m ↦ ‖v (ψ m) - v (ψ N)‖) atTop ≤ ε / 2 :=
      liminf_le_of_frequently_le hev.frequently (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
    have hbad : ‖v (ψ N) - x‖ ≤ ε / 2 := by
      rw [norm_sub_rev]
      exact (norm_le_liminf_of_tendsto_weak hweak_diff).trans hlim_le
    have hεN : ε ≤ ‖v (ψ N) - x‖ := hφ_dist (ψ N)
    linarith
  · obtain ⟨η, hη, hukk⟩ := HasUniformKadecKlee.forall_norm_lt_one_sub (𝕜 := 𝕜) (E := E) hδ
    have hlt := hukk (fun n ↦ hu (φ (ψ n))) hsep (hv_weak.comp hψ.tendsto_atTop)
    linarith [hx]

end UniformKadecKlee

end NormedSpace

private theorem Isometry.seqSep_comp {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} (hf : Isometry f) (x : ℕ → E) :
    NormedSpace.seqSep (f ∘ x) = NormedSpace.seqSep x := by
  refine le_antisymm ?_ ?_
  · refine NormedSpace.le_seqSep_iff.2 fun n m hnm ↦ ?_
    have h := NormedSpace.seqSep_le_norm_sub (x := f ∘ x) hnm
    simpa only [Function.comp_apply, ← dist_eq_norm, hf.dist_eq] using h
  · refine NormedSpace.le_seqSep_iff.2 fun n m hnm ↦ ?_
    have h := NormedSpace.seqSep_le_norm_sub (x := x) hnm
    rwa [← dist_eq_norm, ← hf.dist_eq, dist_eq_norm] at h

private theorem hasUniformKadecKlee_of_linearIsometry {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (f : E →ₗᵢ[𝕜] F) [NormedSpace.HasUniformKadecKlee 𝕜 F] :
    NormedSpace.HasUniformKadecKlee 𝕜 E where
  forall_norm_lt_one_sub ε hε := by
    obtain ⟨δ, hδ, h⟩ := NormedSpace.HasUniformKadecKlee.forall_norm_lt_one_sub (𝕜 := 𝕜) (E := F) hε
    refine ⟨δ, hδ, fun u x hu hsep hweak ↦ ?_⟩
    have hfweak : Tendsto (fun n ↦ toWeakSpace 𝕜 F (f (u n))) atTop
        (𝓝 (toWeakSpace 𝕜 F (f x))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
      intro g
      exact hweak (g.comp f.toContinuousLinearMap)
    have hfsep : NormedSpace.IsEpsSeparated ε (f ∘ u) := by
      simpa only [NormedSpace.isEpsSeparated_iff, f.isometry.seqSep_comp] using hsep
    have hlt := h (fun n ↦ (f.norm_map (u n)).trans (hu n)) hfsep hfweak
    simpa only [f.norm_map] using hlt

namespace Submodule

/-- Every submodule of a space with the uniform Kadec–Klee property inherits the uniform
Kadec–Klee property. -/
instance hasUniformKadecKlee {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace.HasUniformKadecKlee 𝕜 E] (M : Submodule 𝕜 E) :
    NormedSpace.HasUniformKadecKlee 𝕜 M :=
  hasUniformKadecKlee_of_linearIsometry M.subtypeₗᵢ

end Submodule

namespace LinearIsometryEquiv

/-- The uniform Kadec–Klee property is invariant under `𝕜`-linear isometric equivalence. -/
theorem hasUniformKadecKlee_iff {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.HasUniformKadecKlee 𝕜 E ↔ NormedSpace.HasUniformKadecKlee 𝕜 F :=
  ⟨fun _ ↦ hasUniformKadecKlee_of_linearIsometry e.symm.toLinearIsometry,
    fun _ ↦ hasUniformKadecKlee_of_linearIsometry e.toLinearIsometry⟩

end LinearIsometryEquiv

namespace NormedSpace

section NearlyUniformConvexity

/-- A real seminormed space `E` is *nearly uniformly convex* `(NUC)` if for every `ε > 0` there
exists `δ > 0` such that the convex hull of every `ε`-separated sequence in the closed unit ball
meets `closedBall 0 (1 - δ)`. -/
class IsNearlyUniformlyConvex (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  /-- Every `ε`-separated sequence in the closed unit ball has a convex combination in
  `closedBall 0 (1 - δ)`. -/
  exists_convexHull_inter_closedBall_nonempty :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃u : ℕ → E⦄, (∀ n, ‖u n‖ ≤ 1) → IsEpsSeparated ε u →
          (convexHull ℝ (Set.range u) ∩ closedBall (0 : E) (1 - δ)).Nonempty

/-- A real seminormed space `E` is *`k`-nearly uniformly convex* `(k-NUC)` if for every `ε > 0`
there exists `δ > 0` such that every `ε`-separated sequence in the closed unit ball admits `k`
strictly increasing indices whose average has norm strictly less than `1 - δ`. -/
class IsKNearlyUniformlyConvex (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) : Prop where
  /-- Every `ε`-separated sequence in the closed unit ball has a strictly increasing `k`-tuple
  whose average has norm `< 1 - δ`. -/
  exists_strictMono_norm_inv_smul_sum_lt :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃u : ℕ → E⦄, (∀ n, ‖u n‖ ≤ 1) → IsEpsSeparated ε u →
          ∃ idx : Fin k → ℕ, StrictMono idx ∧ ‖(k : ℝ)⁻¹ • ∑ i, u (idx i)‖ < 1 - δ

/-- Unrestricted form of `k`-nearly uniform convexity without requiring `StrictMono` on the index
tuple. -/
class IsKNearlyUniformlyConvexUnrestricted (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) : Prop where
  /-- Every `ε`-separated sequence in the closed unit ball has a `k`-tuple of indices whose average
  has norm `< 1 - δ`. -/
  exists_norm_inv_smul_sum_lt :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃u : ℕ → E⦄, (∀ n, ‖u n‖ ≤ 1) → IsEpsSeparated ε u →
          ∃ idx : Fin k → ℕ, ‖(k : ℝ)⁻¹ • ∑ i, u (idx i)‖ < 1 - δ

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Defining characterization of `NormedSpace.IsNearlyUniformlyConvex`. -/
@[grind =]
theorem isNearlyUniformlyConvex_iff :
    IsNearlyUniformlyConvex E ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ ⦃u : ℕ → E⦄, (∀ n, ‖u n‖ ≤ 1) → IsEpsSeparated ε u →
            (convexHull ℝ (Set.range u) ∩ closedBall (0 : E) (1 - δ)).Nonempty :=
  ⟨fun h ↦ h.exists_convexHull_inter_closedBall_nonempty, fun h ↦ ⟨h⟩⟩

/-- Defining characterization of `NormedSpace.IsKNearlyUniformlyConvex`. -/
@[grind =]
theorem isKNearlyUniformlyConvex_iff {k : ℕ} :
    IsKNearlyUniformlyConvex E k ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ ⦃u : ℕ → E⦄, (∀ n, ‖u n‖ ≤ 1) → IsEpsSeparated ε u →
            ∃ idx : Fin k → ℕ, StrictMono idx ∧ ‖(k : ℝ)⁻¹ • ∑ i, u (idx i)‖ < 1 - δ :=
  ⟨fun h ↦ h.exists_strictMono_norm_inv_smul_sum_lt, fun h ↦ ⟨h⟩⟩

/-- Defining characterization of `NormedSpace.IsKNearlyUniformlyConvexUnrestricted`. -/
@[grind =]
theorem isKNearlyUniformlyConvexUnrestricted_iff {k : ℕ} :
    IsKNearlyUniformlyConvexUnrestricted E k ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ ⦃u : ℕ → E⦄, (∀ n, ‖u n‖ ≤ 1) → IsEpsSeparated ε u →
            ∃ idx : Fin k → ℕ, ‖(k : ℝ)⁻¹ • ∑ i, u (idx i)‖ < 1 - δ :=
  ⟨fun h ↦ h.exists_norm_inv_smul_sum_lt, fun h ↦ ⟨h⟩⟩

/-- Dropping strict monotonicity turns `IsKNearlyUniformlyConvex` into
`IsKNearlyUniformlyConvexUnrestricted`. -/
theorem IsKNearlyUniformlyConvex.toUnrestricted {k : ℕ} [IsKNearlyUniformlyConvex E k] :
    IsKNearlyUniformlyConvexUnrestricted E k := by
  refine ⟨fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ :=
    IsKNearlyUniformlyConvex.exists_strictMono_norm_inv_smul_sum_lt (E := E) (k := k) hε
  exact ⟨δ, hδ, fun u hu hsep ↦ let ⟨idx, _, hlt⟩ := h hu hsep; ⟨idx, hlt⟩⟩

/-- For `1 ≤ k`, unrestricted `k`-nearly uniform convexity implies nearly uniform convexity. -/
theorem IsKNearlyUniformlyConvexUnrestricted.toIsNearlyUniformlyConvex {k : ℕ} (hk : 1 ≤ k)
    [IsKNearlyUniformlyConvexUnrestricted E k] : IsNearlyUniformlyConvex E := by
  refine ⟨fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ :=
    IsKNearlyUniformlyConvexUnrestricted.exists_norm_inv_smul_sum_lt (E := E) (k := k) hε
  refine ⟨δ, hδ, fun u hu hsep ↦ ?_⟩
  obtain ⟨idx, hlt⟩ := h hu hsep
  refine ⟨(k : ℝ)⁻¹ • ∑ i : Fin k, u (idx i), ?_, mem_closedBall_zero_iff.2 hlt.le⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.smul_sum]
  refine (convex_convexHull ℝ (Set.range u)).sum_mem (fun _ _ ↦ by positivity) (by simp [hk0])
    (fun i _ ↦ subset_convexHull ℝ (Set.range u) (mem_range_self _))

/-- For `1 ≤ k`, `k`-nearly uniform convexity implies nearly uniform convexity. -/
theorem IsKNearlyUniformlyConvex.toIsNearlyUniformlyConvex {k : ℕ} (hk : 1 ≤ k)
    [IsKNearlyUniformlyConvex E k] : IsNearlyUniformlyConvex E :=
  have : IsKNearlyUniformlyConvexUnrestricted E k := IsKNearlyUniformlyConvex.toUnrestricted
  IsKNearlyUniformlyConvexUnrestricted.toIsNearlyUniformlyConvex hk

/-- For `1 ≤ k`, `k`-nearly uniform convexity implies `(k + 1)`-nearly uniform convexity. -/
theorem IsKNearlyUniformlyConvex.succ {k : ℕ} (hk : 1 ≤ k) [IsKNearlyUniformlyConvex E k] :
    IsKNearlyUniformlyConvex E (k + 1) := by
  refine ⟨fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ :=
    IsKNearlyUniformlyConvex.exists_strictMono_norm_inv_smul_sum_lt (E := E) (k := k) hε
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨(k : ℝ) / ((k : ℝ) + 1) * δ, by positivity, fun u hu hsep ↦ ?_⟩
  obtain ⟨idx, hidx, hlt⟩ := h hu hsep
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  let m : ℕ := idx lastIdx + 1
  let idx' : Fin (k + 1) → ℕ := Fin.snoc idx m
  have hidx' : StrictMono idx' := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi | hi
    · let j : Fin k := ⟨i.val + 1, hi⟩
      have hij : i < j := Fin.mk_lt_mk.2 (Nat.lt_succ_self _)
      have hisucc : i.succ = Fin.castSucc j := Fin.ext rfl
      rw [hisucc]
      simpa only [idx', Fin.snoc_castSucc] using hidx hij
    · have hilast : i = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
      have hisucc : i.succ = Fin.last k := Fin.ext hi
      rw [hisucc, hilast]
      simp [idx', m]
  refine ⟨idx', hidx', ?_⟩
  have hsum_eq : ∑ i : Fin (k + 1), u (idx' i) = (∑ i : Fin k, u (idx i)) + u m := by
    rw [Fin.sum_univ_castSucc]; simp [idx']
  have hS_lt : ‖∑ i : Fin k, u (idx i)‖ < (k : ℝ) * (1 - δ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk_pos.le), inv_mul_lt_iff₀ hk_pos] at hlt
    linarith
  have hS1_lt : ‖∑ i : Fin (k + 1), u (idx' i)‖ < ((k : ℝ) + 1) - (k : ℝ) * δ := by
    rw [hsum_eq]
    have htri := norm_add_le (∑ i : Fin k, u (idx i)) (u m)
    linarith [hu m]
  rw [Nat.cast_add, Nat.cast_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk1_pos.le),
    inv_mul_lt_iff₀ hk1_pos]
  calc
    ‖∑ i : Fin (k + 1), u (idx' i)‖ < ((k : ℝ) + 1) - (k : ℝ) * δ := hS1_lt
    _ = ((k : ℝ) + 1) * (1 - (k : ℝ) / ((k : ℝ) + 1) * δ) := by field_simp [hk1_pos.ne']

/-- Every nearly uniformly convex space with compatible `RCLike` scalar structure has the
uniform Kadec–Klee property over `𝕜`. -/
theorem IsNearlyUniformlyConvex.hasUniformKadecKlee {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] [IsNearlyUniformlyConvex E] : HasUniformKadecKlee 𝕜 E := by
  refine ⟨fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hnuc⟩ :=
    IsNearlyUniformlyConvex.exists_convexHull_inter_closedBall_nonempty (E := E) hε
  refine ⟨δ / 2, half_pos hδ, fun u x hu hsep hweak ↦ ?_⟩
  have hy_exists (N : ℕ) :
      ∃ y ∈ convexHull ℝ (Set.range (fun n ↦ u (n + N))), ‖y‖ ≤ 1 - δ := by
    obtain ⟨y, hyconv, hyball⟩ := hnuc (fun n ↦ (hu (n + N)).le) (hsep.shift N)
    exact ⟨y, hyconv, mem_closedBall_zero_iff.1 hyball⟩
  choose y hy_conv hy_norm using hy_exists
  have hy_weak : Tendsto (fun N ↦ toWeakSpace 𝕜 E (y N)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak f) η hη
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hconv : Convex ℝ {z : E | dist (f z) (f x) < η} := by
      have heq : {z : E | dist (f z) (f x) < η} =
          (f.toLinearMap.restrictScalars ℝ) ⁻¹' ball (f x) η := by
        ext z; simp
      rw [heq]
      exact (convex_ball (f x) η).linear_preimage (f.toLinearMap.restrictScalars ℝ)
    have hsub : Set.range (fun n ↦ u (n + N)) ⊆ {z : E | dist (f z) (f x) < η} := by
      rintro _ ⟨n, rfl⟩
      exact hN₀ (n + N) (by omega)
    exact convexHull_min hsub hconv (hy_conv N)
  have hwlsc : ‖x‖ ≤ liminf (fun N ↦ ‖y N‖) atTop := norm_le_liminf_of_tendsto_weak hy_weak
  have hlim_le : liminf (fun N ↦ ‖y N‖) atTop ≤ 1 - δ :=
    liminf_le_of_frequently_le (Frequently.of_forall hy_norm)
      (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
  linarith

/-- Every nearly uniformly convex real seminormed space has the real uniform Kadec–Klee
property. -/
instance (priority := 100) IsNearlyUniformlyConvex.toHasUniformKadecKlee
    [IsNearlyUniformlyConvex E] : HasUniformKadecKlee ℝ E :=
  IsNearlyUniformlyConvex.hasUniformKadecKlee

end NearlyUniformConvexity

end NormedSpace

namespace UniformConvexSpace

/-- Strict unit-sphere midpoint inequality for uniformly convex seminormed spaces. -/
theorem exists_forall_sphere_norm_add_lt_two_sub
    (F : Type*) [SeminormedAddCommGroup F] [UniformConvexSpace F] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃x : F⦄, ‖x‖ = 1 → ∀ ⦃y : F⦄, ‖y‖ = 1 → ε ≤ ‖x - y‖ → ‖x + y‖ < 2 - δ := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_sphere_dist_add_le_two_sub F hε
  exact ⟨δ / 2, half_pos hδ, fun x hx y hy hxy ↦ (h hx hy hxy).trans_lt (by linarith)⟩

section NearlyUniformConvexity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every uniformly convex real seminormed space is `k`-nearly uniformly convex for all `k ≥ 2`. -/
theorem toIsKNearlyUniformlyConvex
    [UniformConvexSpace E] {k : ℕ} (hk : 2 ≤ k) : NormedSpace.IsKNearlyUniformlyConvex E k := by
  have h2 : NormedSpace.IsKNearlyUniformlyConvex E 2 := by
    refine ⟨fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
    refine ⟨δ / 4, by positivity, fun u hu hsep ↦ ⟨Fin.val, Fin.val_strictMono, ?_⟩⟩
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_two, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have h01 := h (hu 0) (hu 1) (hsep.lt_norm_sub zero_ne_one).le
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => exact h2
  | succ n ih => exact @NormedSpace.IsKNearlyUniformlyConvex.succ E _ _ (n + 2) (by omega) ih

/-- Every uniformly convex real seminormed space is nearly uniformly convex. -/
instance (priority := 100) toIsNearlyUniformlyConvex
    [UniformConvexSpace E] : NormedSpace.IsNearlyUniformlyConvex E :=
  have : NormedSpace.IsKNearlyUniformlyConvex E 2 := toIsKNearlyUniformlyConvex le_rfl
  NormedSpace.IsKNearlyUniformlyConvex.toIsNearlyUniformlyConvex (k := 2) (by omega)

end NearlyUniformConvexity

end UniformConvexSpace

namespace NormedSpace

section HuffCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Huff's intersection theorem**: in a nearly uniformly convex Banach space, every decreasing
sequence of nonempty closed bounded convex sets has nonempty intersection. -/
theorem IsNearlyUniformlyConvex.nonempty_iInter_of_antitone_isClosed_convex_isBounded
    [CompleteSpace E] [IsNearlyUniformlyConvex E] {F : ℕ → Set E}
    (hanti : Antitone F) (hclosed : ∀ n, IsClosed (F n)) (hconv : ∀ n, Convex ℝ (F n))
    (hne : ∀ n, (F n).Nonempty) (hbdd : IsBounded (F 0)) :
    (⋂ n, F n).Nonempty := by
  let r : ℕ → ℝ := fun n ↦ sInf (norm '' F n)
  have hr_ne (n : ℕ) : (norm '' F n).Nonempty := (hne n).image norm
  have hr_bdd (n : ℕ) : BddBelow (norm '' F n) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩
  have hr_nonneg (n : ℕ) : 0 ≤ r n := Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hr_mono : Monotone r := fun m n hmn ↦
    csInf_le_csInf (hr_bdd m) (hr_ne n) (image_mono (hanti hmn))
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hr_bddAbove : BddAbove (Set.range r) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨y, hy⟩ := hne n
    exact (csInf_le (hr_bdd n) ⟨y, hy, rfl⟩).trans (hM y (hanti (Nat.zero_le n) hy))
  let R : ℝ := iSup r
  have hR_nonneg : 0 ≤ R := (hr_nonneg 0).trans (le_ciSup hr_bddAbove 0)
  have hr_tendsto : Tendsto r atTop (𝓝 R) := tendsto_atTop_ciSup hr_mono hr_bddAbove
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · refine ⟨0, mem_iInter.2 fun n ↦ ?_⟩
    have hrn0 : r n = 0 := le_antisymm ((le_ciSup hr_bddAbove n).trans hR0.symm.le) (hr_nonneg n)
    rw [← (hclosed n).closure_eq, Metric.mem_closure_iff]
    intro η hη
    have hlt : sInf (norm '' F n) < η := by change r n < η; rw [hrn0]; exact hη
    obtain ⟨_, ⟨y, hy, rfl⟩, hyη⟩ := (csInf_lt_iff (hr_bdd n) (hr_ne n)).1 hlt
    exact ⟨y, hy, by simpa [dist_eq_norm] using hyη⟩
  · have hx_exists (n : ℕ) : ∃ y ∈ F n, ‖y‖ < R + 1 / ((n : ℝ) + 1) := by
      have hlt : r n < R + 1 / ((n : ℝ) + 1) :=
        lt_of_le_of_lt (le_ciSup hr_bddAbove n) (lt_add_of_pos_right R (by positivity))
      obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := (csInf_lt_iff (hr_bdd n) (hr_ne n)).1 hlt
      exact ⟨y, hy, hy_lt⟩
    choose x hx_mem hx_norm using hx_exists
    have htb : TotallyBounded (Set.range x) := by
      by_contra hnot
      rcases totallyBounded_range_or_exists_strictMono_isEpsSeparated x with
        htb | ⟨ε, hε, φ, hφ, hsep⟩
      · exact hnot htb
      · let ε' : ℝ := ε / (R + 1)
        obtain ⟨δ, hδ, hnuc⟩ :=
          IsNearlyUniformlyConvex.exists_convexHull_inter_closedBall_nonempty (E := E)
            (ε := ε') (by positivity)
        obtain ⟨η, hη_pos, hη_le, hη_lt⟩ :
            ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (1 - δ) * (R + η) < R := by
          by_cases h1δ : 1 - δ ≤ 0
          · exact ⟨1, one_pos, le_rfl,
              (mul_nonpos_of_nonpos_of_nonneg h1δ (by linarith)).trans_lt hR_pos⟩
          · have hpos : 0 < 1 - δ := not_le.1 h1δ
            refine ⟨min 1 (δ * R / (2 * (1 - δ))), lt_min one_pos (by positivity),
              min_le_left _ _, ?_⟩
            have hmul : (1 - δ) * (R + min 1 (δ * R / (2 * (1 - δ)))) ≤
                (1 - δ) * (R + δ * R / (2 * (1 - δ))) := by gcongr; exact min_le_right _ _
            have heq : (1 - δ) * (R + δ * R / (2 * (1 - δ))) = R - δ * R / 2 := by
              field_simp [hpos.ne']; ring
            linarith [show 0 < δ * R / 2 by positivity]
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hr_tendsto.eventually (Ioi_mem_nhds hη_lt))
        obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hη_pos
        let N : ℕ := max N₁ N₂
        have hRη_pos : 0 < R + η := by linarith
        let y : ℕ → E := fun k ↦ (R + η)⁻¹ • x (φ (N + k))
        have hy_norm (k : ℕ) : ‖y k‖ ≤ 1 := by
          have hNk : N₂ ≤ φ (N + k) :=
            (le_max_right N₁ N₂).trans ((Nat.le_add_right N k).trans (hφ.id_le (N + k)))
          have hfrac : 1 / ((φ (N + k) : ℝ) + 1) < η :=
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.succ_le_succ hNk)).trans_lt hN₂
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hRη_pos.le),
            inv_mul_le_iff₀ hRη_pos, mul_one]
          exact (hx_norm (φ (N + k))).le.trans (by linarith)
        have hy_sep : IsEpsSeparated ε' y := by
          rw [isEpsSeparated_iff]
          have hscale : (R + η)⁻¹ * seqSep (x ∘ φ) ≤ seqSep y := by
            refine le_seqSep_iff.2 fun k m hkm ↦ ?_
            have hsub : y k - y m = (R + η)⁻¹ • (x (φ (N + k)) - x (φ (N + m))) := by
              simp only [y, smul_sub]
            rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hRη_pos.le)]
            exact mul_le_mul_of_nonneg_left (seqSep_le_norm_sub (x := x ∘ φ) (by omega))
              (inv_nonneg.2 hRη_pos.le)
          have hlt1 : ε' < (R + 1)⁻¹ * seqSep (x ∘ φ) := by
            dsimp only [ε']
            rw [div_eq_inv_mul]
            exact mul_lt_mul_of_pos_left (isEpsSeparated_iff.1 hsep) (inv_pos.2 (by linarith))
          exact (hlt1.trans_le (mul_le_mul_of_nonneg_right
            (inv_anti₀ hRη_pos (by linarith)) (seqSep_nonneg _))).trans_le hscale
        obtain ⟨w, hw_conv, hw_ball⟩ := hnuc hy_norm hy_sep
        have hconvex_pre : Convex ℝ {v : E | (R + η) • v ∈ F N} := by
          intro a ha b hb s t hs ht hst
          change (R + η) • (s • a + t • b) ∈ F N
          rw [show (R + η) • (s • a + t • b) = s • ((R + η) • a) + t • ((R + η) • b) by
            rw [smul_add, smul_comm (R + η) s, smul_comm (R + η) t]]
          exact hconv N ha hb hs ht hst
        have hsub : Set.range y ⊆ {v : E | (R + η) • v ∈ F N} := by
          rintro _ ⟨k, rfl⟩
          change (R + η) • ((R + η)⁻¹ • x (φ (N + k))) ∈ F N
          rw [smul_smul, mul_inv_cancel₀ hRη_pos.ne', one_smul]
          exact hanti ((Nat.le_add_right N k).trans (hφ.id_le (N + k))) (hx_mem _)
        have hz_mem : (R + η) • w ∈ F N := convexHull_min hsub hconvex_pre hw_conv
        have hz_norm : ‖(R + η) • w‖ < r N := by
          rw [norm_smul, Real.norm_of_nonneg hRη_pos.le]
          have hmul : (R + η) * ‖w‖ ≤ (R + η) * (1 - δ) :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw_ball) hRη_pos.le
          linarith [hN₁ N (le_max_left N₁ N₂)]
        exact hz_norm.not_ge (csInf_le (hr_bdd N) ⟨(R + η) • w, hz_mem, rfl⟩)
    have hcomp : IsCompact (closure (Set.range x)) :=
      isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩
    obtain ⟨p, _, ψ, hψ, hp⟩ := hcomp.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
    refine ⟨p, mem_iInter.2 fun m ↦ (hclosed m).mem_of_tendsto hp ?_⟩
    exact eventually_atTop.2 ⟨m, fun k hk ↦ hanti (hk.trans (hψ.id_le k)) (hx_mem (ψ k))⟩

/-- **Reflexivity of NUC Banach spaces**: every nearly uniformly convex real Banach space is
reflexive. -/
theorem IsNearlyUniformlyConvex.surjective_inclusionInDoubleDual
    [CompleteSpace E] [IsNearlyUniformlyConvex E] :
    Surjective (inclusionInDoubleDual ℝ E) := by
  by_contra hnot
  obtain ⟨θ, x, f, hθ, hx, hf, hdiag, hzero⟩ :=
    TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual hnot
  let F : ℕ → Set E := fun n ↦ closedConvexHull ℝ (Set.range (fun m ↦ x (n + m)))
  have hanti : Antitone F := by
    intro m n hmn
    refine closedConvexHull_min (Set.Subset.trans ?_ subset_closedConvexHull)
      convex_closedConvexHull isClosed_closedConvexHull
    rintro _ ⟨k, rfl⟩
    exact ⟨(n - m) + k, congrArg x (by omega)⟩
  have hne (n : ℕ) : (F n).Nonempty := ⟨x n, subset_closedConvexHull ⟨0, by simp⟩⟩
  have hbdd : IsBounded (F 0) :=
    isBounded_closedBall.subset (closedConvexHull_min
      (by rintro _ ⟨m, rfl⟩; exact mem_closedBall_zero_iff.2 (hx (0 + m)))
      (convex_closedBall 0 1) isClosed_closedBall)
  obtain ⟨y, hy⟩ := IsNearlyUniformlyConvex.nonempty_iInter_of_antitone_isClosed_convex_isBounded
    hanti (fun _ ↦ isClosed_closedConvexHull) (fun _ ↦ convex_closedConvexHull) hne hbdd
  rw [mem_iInter] at hy
  have hfy (i : ℕ) : f i y = θ := by
    refine closedConvexHull_min ?_ ?_ (isClosed_eq (f i).continuous continuous_const) (hy i)
    · rintro _ ⟨m, rfl⟩; exact hdiag i (i + m) (Nat.le_add_right i m)
    · intro a ha b hb s t _ _ hst
      change f i (s • a + t • b) = θ
      rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul, ← add_mul, hst, one_mul]
  let M : Set E := {z : E | Tendsto (fun i ↦ f i z) atTop (𝓝 0)}
  have hM_closed : IsClosed M := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    rw [mem_compl_iff, mem_ofPred_eq, Metric.tendsto_atTop] at hz
    push Not at hz
    obtain ⟨ε, hε, hfreq⟩ := hz
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z (half_pos hε)) fun w hw hwM ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hwM (ε / 2) (half_pos hε)
    obtain ⟨i, hiN, hi⟩ := hfreq N
    have htri : |f i z| ≤ |f i (z - w)| + |f i w| := by
      have heq : f i z = f i (z - w) + f i w := by rw [map_sub, sub_add_cancel]
      rw [heq]; exact abs_add_le _ _
    have hzw : |f i (z - w)| ≤ dist z w := by
      simpa only [Real.norm_eq_abs, ← dist_eq_norm] using
        ((f i).le_opNorm (z - w)).trans (mul_le_of_le_one_left (norm_nonneg _) (hf i))
    have h1 : ε ≤ |f i z| := by simpa [Real.dist_eq] using hi
    have h2 : |f i w| < ε / 2 := by simpa [Real.dist_eq] using hN i hiN
    have hzw_lt : dist z w < ε / 2 := mem_ball.1 (mem_ball_comm.1 hw)
    linarith
  have hM_conv : Convex ℝ M := by
    intro a ha b hb s t _ _ _
    change Tendsto (fun i ↦ f i (s • a + t • b)) atTop (𝓝 0)
    have heq : (fun i ↦ f i (s • a + t • b)) = fun i ↦ s * f i a + t * f i b := by
      ext i; simp [map_add, map_smul, smul_eq_mul]
    rw [heq]
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul ha).add (tendsto_const_nhds.mul hb)
  have hF0_sub : F 0 ⊆ M := by
    refine closedConvexHull_min ?_ hM_conv hM_closed
    rintro _ ⟨m, rfl⟩
    change Tendsto (fun i ↦ f i (x (0 + m))) atTop (𝓝 0)
    exact tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨m + 1, fun i hi ↦ (hzero i (0 + m) (by omega)).symm⟩)
  have hy0 : Tendsto (fun i ↦ f i y) atTop (𝓝 0) := hF0_sub (hy 0)
  have hyθ : Tendsto (fun i ↦ f i y) atTop (𝓝 θ) := by simpa only [hfy] using tendsto_const_nhds
  exact hθ.ne' (tendsto_nhds_unique hyθ hy0)

/-- **Converse of Huff's theorem**: every reflexive real normed space with the uniform Kadec–Klee
property is nearly uniformly convex. -/
theorem isNearlyUniformlyConvex_of_surjective_inclusionInDoubleDual_of_hasUniformKadecKlee
    (hrefl : Surjective (inclusionInDoubleDual ℝ E)) (hukk : HasUniformKadecKlee ℝ E) :
    IsNearlyUniformlyConvex E := by
  refine ⟨fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ :=
    HasUniformKadecKlee.exists_forall_closedBall_norm_lt_one_sub (𝕜 := ℝ) (E := E) hε
  refine ⟨δ, hδ, fun u hu hsep ↦ ?_⟩
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 1)
  obtain ⟨_, ⟨x, _, rfl⟩, φ, hφ, hweak⟩ :=
    hseq (fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hu n)))
  have hx_lt : ‖x‖ < 1 - δ := h (fun n ↦ hu (φ n)) (hsep.comp_of_strictMono hφ) hweak
  obtain ⟨s, w, hw, hwsum, hy_lt⟩ :=
    TauCeti.exists_sum_smul_mem_of_tendsto_weak hweak 0
      (Metric.ball_mem_nhds x (sub_pos.2 hx_lt))
  rw [Metric.mem_ball, dist_eq_norm] at hy_lt
  refine ⟨∑ i ∈ s, w i • u (φ (0 + i)), ?_, ?_⟩
  · exact (convex_convexHull ℝ (Set.range u)).sum_mem hw hwsum
      fun i _ ↦ subset_convexHull ℝ (Set.range u) (mem_range_self _)
  · rw [mem_closedBall_zero_iff]
    have htri : ‖∑ i ∈ s, w i • u (φ (0 + i))‖ ≤
        ‖(∑ i ∈ s, w i • u (φ (0 + i))) - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((∑ i ∈ s, w i • u (φ (0 + i))) - x) x
    linarith

/-- **Huff's characterization theorem**: a real Banach space is nearly uniformly convex if and only
if it is reflexive and has the uniform Kadec–Klee property. -/
theorem isNearlyUniformlyConvex_iff_reflexive_and_hasUniformKadecKlee [CompleteSpace E] :
    IsNearlyUniformlyConvex E ↔
      Surjective (inclusionInDoubleDual ℝ E) ∧ HasUniformKadecKlee ℝ E :=
  ⟨fun _ ↦ ⟨IsNearlyUniformlyConvex.surjective_inclusionInDoubleDual,
      IsNearlyUniformlyConvex.toHasUniformKadecKlee⟩,
    fun ⟨hr, hu⟩ ↦
      isNearlyUniformlyConvex_of_surjective_inclusionInDoubleDual_of_hasUniformKadecKlee hr hu⟩

end HuffCharacterization

end NormedSpace

private theorem isNearlyUniformlyConvex_of_linearIsometry {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) [NormedSpace.IsNearlyUniformlyConvex F] :
    NormedSpace.IsNearlyUniformlyConvex E where
  exists_convexHull_inter_closedBall_nonempty ε hε := by
    obtain ⟨δ, hδ, h⟩ :=
      NormedSpace.IsNearlyUniformlyConvex.exists_convexHull_inter_closedBall_nonempty (E := F) hε
    refine ⟨δ, hδ, fun u hu hsep ↦ ?_⟩
    have hfsep : NormedSpace.IsEpsSeparated ε (f ∘ u) := by
      simpa only [NormedSpace.isEpsSeparated_iff, f.isometry.seqSep_comp] using hsep
    obtain ⟨z, hzconv, hzball⟩ := h (fun n ↦ (f.norm_map (u n)).trans_le (hu n)) hfsep
    have himage : convexHull ℝ (Set.range (f ∘ u)) ⊆ f '' convexHull ℝ (Set.range u) := by
      refine convexHull_min ?_ ((convex_convexHull ℝ (Set.range u)).linear_image f.toLinearMap)
      rintro _ ⟨n, rfl⟩
      exact ⟨u n, subset_convexHull ℝ (Set.range u) (mem_range_self n), rfl⟩
    obtain ⟨w, hwconv, rfl⟩ := himage hzconv
    refine ⟨w, hwconv, mem_closedBall_zero_iff.2 ?_⟩
    simpa only [f.norm_map, mem_closedBall_zero_iff] using hzball

private theorem isKNearlyUniformlyConvex_of_linearIsometry {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) (k : ℕ) [NormedSpace.IsKNearlyUniformlyConvex F k] :
    NormedSpace.IsKNearlyUniformlyConvex E k where
  exists_strictMono_norm_inv_smul_sum_lt ε hε := by
    obtain ⟨δ, hδ, h⟩ :=
      NormedSpace.IsKNearlyUniformlyConvex.exists_strictMono_norm_inv_smul_sum_lt (E := F)
        (k := k) hε
    refine ⟨δ, hδ, fun u hu hsep ↦ ?_⟩
    have hfsep : NormedSpace.IsEpsSeparated ε (f ∘ u) := by
      simpa only [NormedSpace.isEpsSeparated_iff, f.isometry.seqSep_comp] using hsep
    obtain ⟨idx, hidx, hlt⟩ := h (fun n ↦ (f.norm_map (u n)).trans_le (hu n)) hfsep
    refine ⟨idx, hidx, ?_⟩
    simpa only [← map_sum, ← map_smul, f.norm_map] using hlt

namespace Submodule

variable {R E : Type*} [SMul ℝ R] [Ring R] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Module R E] [IsScalarTower ℝ R E]

/-- Every submodule of a nearly uniformly convex space inherits near uniform convexity. -/
instance isNearlyUniformlyConvex [NormedSpace.IsNearlyUniformlyConvex E] (s : Submodule R E) :
    NormedSpace.IsNearlyUniformlyConvex s :=
  isNearlyUniformlyConvex_of_linearIsometry (s.restrictScalars ℝ).subtypeₗᵢ

/-- Every submodule of a `k`-nearly uniformly convex space inherits `k`-near uniform convexity. -/
instance isKNearlyUniformlyConvex (k : ℕ) [NormedSpace.IsKNearlyUniformlyConvex E k]
    (s : Submodule R E) : NormedSpace.IsKNearlyUniformlyConvex s k :=
  isKNearlyUniformlyConvex_of_linearIsometry (s.restrictScalars ℝ).subtypeₗᵢ k

end Submodule

namespace LinearIsometryEquiv

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near uniform convexity is invariant under real-linear isometric equivalence. -/
theorem isNearlyUniformlyConvex_iff (e : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.IsNearlyUniformlyConvex E ↔ NormedSpace.IsNearlyUniformlyConvex F :=
  ⟨fun _ ↦ isNearlyUniformlyConvex_of_linearIsometry e.symm.toLinearIsometry,
    fun _ ↦ isNearlyUniformlyConvex_of_linearIsometry e.toLinearIsometry⟩

/-- `k`-near uniform convexity is invariant under real-linear isometric equivalence. -/
theorem isKNearlyUniformlyConvex_iff (e : E ≃ₗᵢ[ℝ] F) (k : ℕ) :
    NormedSpace.IsKNearlyUniformlyConvex E k ↔ NormedSpace.IsKNearlyUniformlyConvex F k :=
  ⟨fun _ ↦ isKNearlyUniformlyConvex_of_linearIsometry e.symm.toLinearIsometry k,
    fun _ ↦ isKNearlyUniformlyConvex_of_linearIsometry e.toLinearIsometry k⟩

end LinearIsometryEquiv

namespace NormedSpace

section Witnesses

/-- Every proper real seminormed space is `k`-nearly uniformly convex for every `k : ℕ`. -/
theorem isKNearlyUniformlyConvex_of_properSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (k : ℕ) : IsKNearlyUniformlyConvex E k := by
  refine ⟨fun ε hε ↦ ⟨1 / 2, one_half_pos, fun u hu hsep ↦ ?_⟩⟩
  have htb : TotallyBounded (Set.range u) :=
    (isCompact_closedBall (0 : E) 1).totallyBounded.subset
      (Set.range_subset_iff.2 fun n ↦ mem_closedBall_zero_iff.2 (hu n))
  have hzero : seqSep u = 0 := seqSep_eq_zero_of_totallyBounded_range htb
  rw [isEpsSeparated_iff, hzero] at hsep
  linarith

/-- Every proper real seminormed space is nearly uniformly convex. -/
theorem isNearlyUniformlyConvex_of_properSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] : IsNearlyUniformlyConvex E :=
  have : IsKNearlyUniformlyConvex E 1 := isKNearlyUniformlyConvex_of_properSpace 1
  IsKNearlyUniformlyConvex.toIsNearlyUniformlyConvex le_rfl

/-- Every proper seminormed space has the uniform Kadec–Klee property. -/
theorem hasUniformKadecKlee_of_properSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] :
    HasUniformKadecKlee 𝕜 E := by
  refine ⟨fun ε hε ↦ ⟨1 / 2, one_half_pos, fun u _ hu hsep _ ↦ ?_⟩⟩
  have htb : TotallyBounded (Set.range u) :=
    (isCompact_closedBall (0 : E) 1).totallyBounded.subset
      (Set.range_subset_iff.2 fun n ↦ mem_closedBall_zero_iff.2 (hu n).le)
  have hzero : seqSep u = 0 := seqSep_eq_zero_of_totallyBounded_range htb
  rw [isEpsSeparated_iff, hzero] at hsep
  linarith

/-- Positive witness: `ℝ` is nearly uniformly convex. -/
theorem isNearlyUniformlyConvex_real : IsNearlyUniformlyConvex ℝ :=
  isNearlyUniformlyConvex_of_properSpace

/-- Positive witness: `ℝ` has the uniform Kadec–Klee property over `ℝ`. -/
theorem hasUniformKadecKlee_real : HasUniformKadecKlee ℝ ℝ :=
  hasUniformKadecKlee_of_properSpace

/-- Negative witness: `ℓ²(ℕ; ℝ) × ℝ` with the supremum norm does not have the uniform
Kadec–Klee property. -/
theorem not_hasUniformKadecKlee_lp_two_prod_real :
    ¬ HasUniformKadecKlee ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) :=
  fun _ ↦ not_hasKadecKlee_lp_two_prod_real inferInstance

/-- Negative witness: `ℓ²(ℕ; ℝ) × ℝ` with the supremum norm is not nearly uniformly convex. -/
theorem not_isNearlyUniformlyConvex_lp_two_prod_real :
    ¬ IsNearlyUniformlyConvex (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) :=
  fun _ ↦ not_hasUniformKadecKlee_lp_two_prod_real inferInstance

/-- Negative witness: `ℓ²(ℕ; ℝ) × ℝ` with the supremum norm is not `k`-nearly uniformly convex
for any `k ≥ 1`. -/
theorem not_isKNearlyUniformlyConvex_lp_two_prod_real {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsKNearlyUniformlyConvex (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) k :=
  fun _ ↦ not_isNearlyUniformlyConvex_lp_two_prod_real
    (IsKNearlyUniformlyConvex.toIsNearlyUniformlyConvex hk)

end Witnesses

end NormedSpace

namespace Real

/-- For `1 < p`, strictly positive `a, b` summing to `1` satisfy `a ^ p + b ^ p < 1`. -/
theorem add_rpow_lt_one_of_pos_of_add_eq_one {p a b : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) : a ^ p + b ^ p < 1 := by
  have hap : a ^ p < a := Real.rpow_lt_self_of_lt_one ha (by linarith) hp
  have hbp : b ^ p < b := Real.rpow_lt_self_of_lt_one hb (by linarith) hp
  linarith

/-- For `1 ≤ p`, `|a + b| ^ p ≤ 2 ^ (p - 1) * (|a| ^ p + |b| ^ p)`. -/
theorem abs_add_rpow_le_two_rpow_sub_one_mul_add {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ 2 ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have htri : |a + b| ^ p ≤ (|a| + |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by positivity)
  let na : NNReal := ⟨|a|, abs_nonneg a⟩
  let nb : NNReal := ⟨|b|, abs_nonneg b⟩
  have hnn : (|a| + |b|) ^ p ≤ 2 ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow na nb hp
  exact htri.trans hnn

end Real

namespace NormedSpace

section NormPowerUniformContinuity

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Uniform continuity of `‖·‖ ^ p` on bounded subsets of a seminormed group for `0 < p`. -/
theorem exists_abs_norm_add_rpow_sub_norm_rpow_lt {p : ℝ} (hp : 0 < p) (L : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃x y : E⦄, ‖x‖ ≤ L → ‖y‖ ≤ δ → |‖x + y‖ ^ p - ‖x‖ ^ p| < ε := by
  let M : ℝ := max L 0 + 1
  have hunif : UniformContinuousOn (fun t : ℝ ↦ t ^ p) (Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Real.continuous_rpow_const hp.le).continuousOn
  obtain ⟨η, hη, hη_bound⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
  refine ⟨min 1 (η / 2), lt_min one_pos (half_pos hη), fun x y hx hy ↦ ?_⟩
  have hx_mem : ‖x‖ ∈ Icc 0 M := ⟨norm_nonneg x, hx.trans ((le_max_left L 0).trans (by linarith))⟩
  have hy_le1 : ‖y‖ ≤ 1 := hy.trans (min_le_left _ _)
  have hxy_mem : ‖x + y‖ ∈ Icc 0 M :=
    ⟨norm_nonneg _, (norm_add_le x y).trans (by linarith [le_max_left L 0])⟩
  have hdist : dist ‖x + y‖ ‖x‖ < η := by
    have hle : |‖x + y‖ - ‖x‖| ≤ ‖y‖ := by
      simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x + y) x
    have hy_eta : ‖y‖ ≤ η / 2 := hy.trans (min_le_right _ _)
    rw [Real.dist_eq]
    linarith
  simpa only [Real.dist_eq] using hη_bound ‖x + y‖ hxy_mem ‖x‖ hx_mem hdist

/-- Uniform continuity of `‖·‖ ^ p` on bounded subsets phrased in terms of `‖x‖ ^ p ≤ L` and
`‖y‖ ^ p ≤ δ`. -/
theorem exists_abs_norm_add_rpow_sub_norm_rpow_lt_of_rpow_le {p : ℝ} (hp : 0 < p) (L : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃x y : E⦄, ‖x‖ ^ p ≤ L → ‖y‖ ^ p ≤ δ → |‖x + y‖ ^ p - ‖x‖ ^ p| < ε := by
  let L' : ℝ := (max L 0) ^ (1 / p)
  obtain ⟨δ₀, hδ₀, h⟩ := exists_abs_norm_add_rpow_sub_norm_rpow_lt (E := E) hp L' hε
  refine ⟨δ₀ ^ p, Real.rpow_pos_of_pos hδ₀ p, fun x y hx hy ↦ ?_⟩
  have hx' : ‖x‖ ≤ L' := by
    have h1 : (‖x‖ ^ p) ^ (1 / p) ≤ (max L 0) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg x) p) (hx.trans (le_max_left L 0))
        (by positivity)
    dsimp only [L']
    rw [one_div] at h1 ⊢
    rwa [Real.rpow_rpow_inv (norm_nonneg x) hp.ne'] at h1
  have hy' : ‖y‖ ≤ δ₀ := (Real.rpow_le_rpow_iff (norm_nonneg y) hδ₀.le hp).1 hy
  exact h hx' hy'

end NormPowerUniformContinuity

end NormedSpace
