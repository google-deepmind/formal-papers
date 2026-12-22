module

public import PaperLib.Dynamics.LatticeDensity.BanachDensity
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Subadditive

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# One-Dimensional Interval Upper Banach Density and Fekete Convergence

One-dimensional interval upper Banach density on `ℕ` (`Dynamics.upperBanachDensityNat`) and on `ℤ`
(`Dynamics.upperBanachDensityInt`) via Fekete subadditivity of maximal half-open interval counts,
together with exact bridges to upper natural density (`Dynamics.upperNaturalDensity`) and
multidimensional symmetric cube-window upper Banach density (`Dynamics.upperBanachDensityZN`) in
dimension $1$, zero-density criteria for sequences with superlinear gaps and polynomials in
`Polynomial ℕ` of degree at least $2$, and concrete separation witnesses.

Every totalized Mathlib operation is explicitly guarded:
- `sSup` on `ℕ` is paired with explicit `Set.Nonempty` and `BddAbove` witnesses (attained via
  `Nat.sSup_mem`);
- `sInf` on `ℝ` is taken over `Set.Ici 1` so denominators satisfy `1 ≤ n` (`0 < (n : ℝ)`), paired
  with explicit `Set.Nonempty` and `BddBelow` witnesses;
- polynomial degree hypotheses are stated via `(2 : WithBot ℕ) ≤ P.degree` rather than totalized
  `natDegree`.

## Main declarations

- `Dynamics.natIntervalCount`, `Dynamics.natIntervalCount_def`, `Dynamics.natIntervalCount_zero`,
  `Dynamics.natIntervalCount_le`, `Dynamics.natIntervalCount_mono`,
  `Dynamics.natIntervalCount_eq_ncard`, `Dynamics.natIntervalCount_add`: decidability-free
  half-open interval counts $|S \cap [k, k + n)|$ on $\mathbb{N}$.
- `Dynamics.maxNatIntervalCount`, `Dynamics.posMaxNatIntervalCount`,
  `Dynamics.bddAbove_range_natIntervalCount`, `Dynamics.natIntervalCount_le_maxNatIntervalCount`,
  `Dynamics.maxNatIntervalCount_zero`, `Dynamics.maxNatIntervalCount_le`,
  `Dynamics.exists_natIntervalCount_eq_maxNatIntervalCount`,
  `Dynamics.maxNatIntervalCount_add_le`, `Dynamics.subadditive_maxNatIntervalCount`,
  `Dynamics.posMaxNatIntervalCount_le_maxNatIntervalCount`,
  `Dynamics.maxNatIntervalCount_le_posMaxNatIntervalCount_add_one`: maximal interval counts,
  discrete attainment, and Fekete subadditivity on $\mathbb{N}$.
- `Dynamics.upperBanachDensityNat`, `Dynamics.upperBanachDensityNat_def`,
  `Dynamics.upperBanachDensityNat_le_div`, `Dynamics.tendsto_maxNatIntervalCount_div`,
  `Dynamics.tendsto_posMaxNatIntervalCount_div`, `Dynamics.upperBanachDensityNat_nonneg`,
  `Dynamics.upperBanachDensityNat_le_one`, `Dynamics.upperBanachDensityNat_mono`,
  `Dynamics.upperBanachDensityNat_empty`, `Dynamics.upperBanachDensityNat_univ`,
  `Dynamics.upperBanachDensityNat_of_finite`, `Dynamics.upperBanachDensityNat_union_le`,
  `Dynamics.upperNaturalDensity_le_upperBanachDensityNat`,
  `Dynamics.upperBanachDensityNat_eq_zero_iff`,
  `Dynamics.exists_natIntervalCount_ge_mul_upperBanachDensityNat`: 1D upper Banach density on
  $\mathbb{N}$, Fekete limit convergence, comparison with $\overline{d}(S)$, and window
  characterizations.
- `Dynamics.intIntervalCount`, `Dynamics.maxIntIntervalCount`, `Dynamics.upperBanachDensityInt`,
  `Dynamics.exists_intIntervalCount_eq_maxIntIntervalCount`,
  `Dynamics.maxIntIntervalCount_add_le`, `Dynamics.subadditive_maxIntIntervalCount`,
  `Dynamics.tendsto_maxIntIntervalCount_div`, `Dynamics.upperBanachDensityInt_vadd`,
  `Dynamics.upperBanachDensityInt_neg`, `Dynamics.upperBanachDensityInt_eq_zero_iff`,
  `Dynamics.exists_intIntervalCount_ge_mul_upperBanachDensityInt`,
  `Dynamics.maxIntIntervalCount_natCast_image`, `Dynamics.upperBanachDensityInt_natCast_image`,
  `Dynamics.upperBanachDensityZN_one_eq_upperBanachDensityInt`,
  `Dynamics.upperBanachDensityZN_piSet_one`: two-sided interval upper Banach density on
  $\mathbb{Z}$ and exact bridges to $\mathbb{N}$ and $\mathbb{Z}^1$.
- `Dynamics.upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop`,
  `Dynamics.upperBanachDensityNat_image_eq_zero_of_tendsto_sub_atTop`,
  `Dynamics.strictMono_eval_of_two_le_degree`,
  `Dynamics.tendsto_eval_succ_sub_atTop_of_two_le_degree`,
  `Dynamics.upperBanachDensityNat_range_eval_eq_zero_of_two_le_degree`,
  `Dynamics.upperBanachDensityNat_image_eval_eq_zero_of_two_le_degree`,
  `Dynamics.upperBanachDensityNat_even`, `Dynamics.upperBanachDensityNat_range_sq`,
  `Dynamics.exists_upperNaturalDensity_zero_and_upperBanachDensityNat_one`: superlinear-gap and
  polynomial zero-density theorems together with concrete separation witnesses.

## References

* Ronnie Pavlov, *Minimal zero entropy subshifts can be unrestricted along any sparse set*,
  arXiv:2308.08013 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

namespace Dynamics

/-! ### Half-Open Interval Counts on `ℕ` -/

section NatIntervalCount

/-- The number of elements of $S \subseteq \mathbb{N}$ in the half-open discrete interval
$[k, k + n) = \{k, k + 1, \dots, k + n - 1\}$, defined without decidability assumptions in the
signature. -/
noncomputable def natIntervalCount (S : Set ℕ) (k n : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico k (k + n)).filter (· ∈ S)).card

lemma natIntervalCount_def (S : Set ℕ) (k n : ℕ) [DecidablePred (· ∈ S)] :
    natIntervalCount S k n = ((Finset.Ico k (k + n)).filter (· ∈ S)).card := by
  classical
  simp only [natIntervalCount]; congr 1; ext m; simp

@[simp, grind =]
lemma natIntervalCount_zero (S : Set ℕ) (k : ℕ) : natIntervalCount S k 0 = 0 := by
  classical
  rw [natIntervalCount_def]; simp

@[simp, grind =]
lemma natIntervalCount_empty (k n : ℕ) : natIntervalCount ∅ k n = 0 := by
  classical
  rw [natIntervalCount_def]; simp

@[simp, grind =]
lemma natIntervalCount_univ (k n : ℕ) : natIntervalCount Set.univ k n = n := by
  classical
  rw [natIntervalCount_def, Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _), Nat.card_Ico]
  omega

/-- The count of $S \subseteq \mathbb{N}$ inside $[k, k + n)$ never exceeds the window length
$n$. -/
theorem natIntervalCount_le (S : Set ℕ) (k n : ℕ) : natIntervalCount S k n ≤ n := by
  classical
  rw [natIntervalCount_def]
  exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)

/-- Monotonicity of `natIntervalCount` under set inclusion $S \subseteq T$. -/
theorem natIntervalCount_mono {S T : Set ℕ} (h : S ⊆ T) (k n : ℕ) :
    natIntervalCount S k n ≤ natIntervalCount T k n := by
  classical
  rw [natIntervalCount_def, natIntervalCount_def]
  exact Finset.card_le_card fun _ hm ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, h (Finset.mem_filter.mp hm).2⟩

/-- `natIntervalCount S k n` agrees with the set-theoretic cardinality
`(S ∩ Set.Ico k (k + n)).ncard`. -/
theorem natIntervalCount_eq_ncard (S : Set ℕ) (k n : ℕ) :
    natIntervalCount S k n = (S ∩ Set.Ico k (k + n)).ncard := by
  classical
  rw [natIntervalCount_def]
  have hset : S ∩ Set.Ico k (k + n) =
      (((Finset.Ico k (k + n)).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext m
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

@[simp]
lemma natIntervalCount_zero_left (S : Set ℕ) (n : ℕ) :
    natIntervalCount S 0 n = prefixCard S n := by
  have hset : S ∩ Set.Ico 0 (0 + n) = S ∩ Set.Iio n := by
    ext m; simp
  rw [natIntervalCount_eq_ncard, prefixCard_def, hset]

/-- Concatenation additivity of interval counts on $\mathbb{N}$: splitting $[k, k + m + n)$ into
$[k, k + m)$ and $[k + m, k + m + n)$ sums the counts. -/
theorem natIntervalCount_add (S : Set ℕ) (k m n : ℕ) :
    natIntervalCount S k (m + n) = natIntervalCount S k m + natIntervalCount S (k + m) n := by
  classical
  rw [natIntervalCount_def, natIntervalCount_def, natIntervalCount_def, ← Nat.add_assoc,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right k m) (Nat.le_add_right (k + m) n),
    Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive k (k + m) (k + m + n)))]

lemma natIntervalCount_union_le (S T : Set ℕ) (k n : ℕ) :
    natIntervalCount (S ∪ T) k n ≤ natIntervalCount S k n + natIntervalCount T k n := by
  rw [natIntervalCount_eq_ncard, natIntervalCount_eq_ncard, natIntervalCount_eq_ncard,
    Set.union_inter_distrib_right]
  exact Set.ncard_union_le _ _

end NatIntervalCount

/-! ### Maximal Interval Counts and Fekete Subadditivity on `ℕ` -/

section MaxNatIntervalCount

/-- The maximal number of elements of $S \subseteq \mathbb{N}$ in any half-open interval of length
$n$: $\sup_{k \in \mathbb{N}} |S \cap [k, k + n)|$. -/
noncomputable def maxNatIntervalCount (S : Set ℕ) (n : ℕ) : ℕ :=
  sSup (Set.range fun k : ℕ ↦ natIntervalCount S k n)

lemma maxNatIntervalCount_def (S : Set ℕ) (n : ℕ) :
    maxNatIntervalCount S n = sSup (Set.range fun k : ℕ ↦ natIntervalCount S k n) :=
  rfl

/-- The maximal number of elements of $S \subseteq \mathbb{N}$ in any positive-start half-open
interval of length $n$: $\sup_{k \ge 1} |S \cap [k, k + n)|$. -/
noncomputable def posMaxNatIntervalCount (S : Set ℕ) (n : ℕ) : ℕ :=
  sSup ((fun k : ℕ ↦ natIntervalCount S k n) '' Set.Ici 1)

lemma posMaxNatIntervalCount_def (S : Set ℕ) (n : ℕ) :
    posMaxNatIntervalCount S n = sSup ((fun k : ℕ ↦ natIntervalCount S k n) '' Set.Ici 1) :=
  rfl

/-- The family of interval counts `k ↦ natIntervalCount S k n` is bounded above by `n`. -/
theorem bddAbove_range_natIntervalCount (S : Set ℕ) (n : ℕ) :
    BddAbove (Set.range fun k : ℕ ↦ natIntervalCount S k n) :=
  ⟨n, by rintro _ ⟨k, rfl⟩; exact natIntervalCount_le S k n⟩

lemma bddAbove_image_Ici_natIntervalCount (S : Set ℕ) (n : ℕ) :
    BddAbove ((fun k : ℕ ↦ natIntervalCount S k n) '' Set.Ici 1) :=
  (bddAbove_range_natIntervalCount S n).mono (Set.image_subset_range _ _)

/-- Every shifted interval count of length $n$ is at most `maxNatIntervalCount S n`. -/
theorem natIntervalCount_le_maxNatIntervalCount (S : Set ℕ) (k n : ℕ) :
    natIntervalCount S k n ≤ maxNatIntervalCount S n :=
  le_csSup (bddAbove_range_natIntervalCount S n) ⟨k, rfl⟩

lemma natIntervalCount_le_posMaxNatIntervalCount {S : Set ℕ} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    natIntervalCount S k n ≤ posMaxNatIntervalCount S n :=
  le_csSup (bddAbove_image_Ici_natIntervalCount S n) ⟨k, hk, rfl⟩

/-- `maxNatIntervalCount S n` never exceeds the interval length $n$. -/
theorem maxNatIntervalCount_le (S : Set ℕ) (n : ℕ) : maxNatIntervalCount S n ≤ n :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact natIntervalCount_le S k n)

@[simp, grind =]
lemma maxNatIntervalCount_zero (S : Set ℕ) : maxNatIntervalCount S 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxNatIntervalCount_le S 0)

@[simp, grind =]
lemma maxNatIntervalCount_empty (n : ℕ) : maxNatIntervalCount ∅ n = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; simp)

@[simp, grind =]
lemma maxNatIntervalCount_univ (n : ℕ) : maxNatIntervalCount Set.univ n = n :=
  le_antisymm (maxNatIntervalCount_le Set.univ n)
    (by simpa using natIntervalCount_le_maxNatIntervalCount Set.univ 0 n)

lemma maxNatIntervalCount_mono {S T : Set ℕ} (h : S ⊆ T) (n : ℕ) :
    maxNatIntervalCount S n ≤ maxNatIntervalCount T n :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨k, rfl⟩
    exact (natIntervalCount_mono h k n).trans (natIntervalCount_le_maxNatIntervalCount T k n))

/-- Because `ℕ` is discrete and interval counts of length $n$ lie in $\{0, \dots, n\}$, the
supremum `maxNatIntervalCount S n` is attained at some starting point $k \in \mathbb{N}$. -/
theorem exists_natIntervalCount_eq_maxNatIntervalCount (S : Set ℕ) (n : ℕ) :
    ∃ k : ℕ, natIntervalCount S k n = maxNatIntervalCount S n :=
  Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_natIntervalCount S n)

/-- Subadditivity of maximal interval counts on $\mathbb{N}$:
$M_S(m + n) \le M_S(m) + M_S(n)$. -/
theorem maxNatIntervalCount_add_le (S : Set ℕ) (m n : ℕ) :
    maxNatIntervalCount S (m + n) ≤ maxNatIntervalCount S m + maxNatIntervalCount S n := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [natIntervalCount_add]
  exact Nat.add_le_add (natIntervalCount_le_maxNatIntervalCount S k m)
    (natIntervalCount_le_maxNatIntervalCount S (k + m) n)

/-- Real-valued Fekete subadditivity of `n ↦ (maxNatIntervalCount S n : ℝ)`. -/
theorem subadditive_maxNatIntervalCount (S : Set ℕ) :
    Subadditive (fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ)) := fun m n ↦ by
  dsimp only
  exact_mod_cast maxNatIntervalCount_add_le S m n

lemma maxNatIntervalCount_union_le (S T : Set ℕ) (n : ℕ) :
    maxNatIntervalCount (S ∪ T) n ≤ maxNatIntervalCount S n + maxNatIntervalCount T n := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  exact (natIntervalCount_union_le S T k n).trans
    (Nat.add_le_add (natIntervalCount_le_maxNatIntervalCount S k n)
      (natIntervalCount_le_maxNatIntervalCount T k n))

/-- Restricting starting points to $k \ge 1$ gives at most the unrestricted maximum
`maxNatIntervalCount S n`. -/
theorem posMaxNatIntervalCount_le_maxNatIntervalCount (S : Set ℕ) (n : ℕ) :
    posMaxNatIntervalCount S n ≤ maxNatIntervalCount S n :=
  csSup_le_csSup (bddAbove_range_natIntervalCount S n)
    (Set.nonempty_Ici.image _) (Set.image_subset_range _ _)

@[simp, grind =]
lemma posMaxNatIntervalCount_zero (S : Set ℕ) : posMaxNatIntervalCount S 0 = 0 :=
  Nat.eq_zero_of_le_zero
    ((posMaxNatIntervalCount_le_maxNatIntervalCount S 0).trans (maxNatIntervalCount_le S 0))

private lemma natIntervalCount_zero_le_one_add_one (S : Set ℕ) (n : ℕ) :
    natIntervalCount S 0 n ≤ natIntervalCount S 1 n + 1 := by
  have hsub : S ∩ Set.Ico 0 (0 + n) ⊆ (S ∩ Set.Ico 1 (1 + n)) ∪ {0} := fun m ⟨hmS, _, hmn⟩ ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact Or.inr rfl
    · exact Or.inl ⟨hmS, Nat.pos_of_ne_zero hm0, by omega⟩
  calc natIntervalCount S 0 n = (S ∩ Set.Ico 0 (0 + n)).ncard := natIntervalCount_eq_ncard S 0 n
    _ ≤ ((S ∩ Set.Ico 1 (1 + n)) ∪ {0}).ncard :=
        Set.ncard_le_ncard hsub
          (((Set.finite_Ico 1 (1 + n)).subset Set.inter_subset_right).union
            (Set.finite_singleton 0))
    _ ≤ (S ∩ Set.Ico 1 (1 + n)).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = natIntervalCount S 1 n + 1 := by
        rw [← natIntervalCount_eq_ncard, Set.ncard_singleton]

/-- Including $k = 0$ changes the maximal interval count of length $n$ by at most $1$:
`maxNatIntervalCount S n ≤ posMaxNatIntervalCount S n + 1`. -/
theorem maxNatIntervalCount_le_posMaxNatIntervalCount_add_one (S : Set ℕ) (n : ℕ) :
    maxNatIntervalCount S n ≤ posMaxNatIntervalCount S n + 1 := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (natIntervalCount_zero_le_one_add_one S n).trans
      (Nat.add_le_add_right (natIntervalCount_le_posMaxNatIntervalCount le_rfl n) 1)
  · exact (natIntervalCount_le_posMaxNatIntervalCount (Nat.pos_of_ne_zero hk0) n).trans
      (Nat.le_add_right _ 1)

end MaxNatIntervalCount

/-! ### One-Dimensional Upper Banach Density on `ℕ` -/

section UpperBanachDensityNat

/-- The one-dimensional upper Banach density of $S \subseteq \mathbb{N}$:
$$d_{\mathbb{N}}^*(S) = \inf_{n \ge 1} \frac{\max_{k \in \mathbb{N}} |S \cap [k, k + n)|}{n}.$$ -/
noncomputable def upperBanachDensityNat (S : Set ℕ) : ℝ :=
  sInf ((fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ)) '' Set.Ici 1)

lemma upperBanachDensityNat_def (S : Set ℕ) :
    upperBanachDensityNat S =
      sInf ((fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ)) '' Set.Ici 1) :=
  rfl

private lemma bddBelow_range_maxNatIntervalCount_div (S : Set ℕ) :
    BddBelow (Set.range fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

private lemma bddBelow_image_Ici_maxNatIntervalCount_div (S : Set ℕ) :
    BddBelow ((fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ)) '' Set.Ici 1) :=
  (bddBelow_range_maxNatIntervalCount_div S).mono (Set.image_subset_range _ _)

/-- For every positive window length $n \ge 1$, `upperBanachDensityNat S` is bounded above by the
maximal density `(maxNatIntervalCount S n : ℝ) / n`. -/
theorem upperBanachDensityNat_le_div (S : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    upperBanachDensityNat S ≤ (maxNatIntervalCount S n : ℝ) / (n : ℝ) :=
  csInf_le (bddBelow_image_Ici_maxNatIntervalCount_div S) ⟨n, hn, rfl⟩

/-- Fekete convergence for maximal interval ratios on $\mathbb{N}$:
$\lim_{n \to \infty} (\max_{k \in \mathbb{N}} |S \cap [k, k + n)|) / n = d_{\mathbb{N}}^*(S)$. -/
theorem tendsto_maxNatIntervalCount_div (S : Set ℕ) :
    Tendsto (fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ)) atTop
      (𝓝 (upperBanachDensityNat S)) := by
  have hsub := subadditive_maxNatIntervalCount S
  have hbdd := bddBelow_range_maxNatIntervalCount_div S
  have hlim := hsub.tendsto_lim hbdd
  have heq : hsub.lim = upperBanachDensityNat S := by
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨n, hn, rfl⟩
      exact hsub.lim_le_div hbdd (Nat.pos_iff_ne_zero.mp hn)
    · exact ge_of_tendsto hlim
        ((eventually_ge_atTop 1).mono fun n hn ↦ upperBanachDensityNat_le_div S hn)
  rwa [heq] at hlim

/-- Positive-start Fekete convergence on $\mathbb{N}$:
$\lim_{n \to \infty} (\sup_{k \ge 1} |S \cap [k, k + n)|) / n = d_{\mathbb{N}}^*(S)$. -/
theorem tendsto_posMaxNatIntervalCount_div (S : Set ℕ) :
    Tendsto (fun n : ℕ ↦ (posMaxNatIntervalCount S n : ℝ) / (n : ℝ)) atTop
      (𝓝 (upperBanachDensityNat S)) := by
  have hlow : Tendsto
      (fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ) - 1 / (n : ℝ))
      atTop (𝓝 (upperBanachDensityNat S)) := by
    simpa only [sub_zero] using
      (tendsto_maxNatIntervalCount_div S).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (tendsto_maxNatIntervalCount_div S)
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h1 : (maxNatIntervalCount S n : ℝ) ≤ (posMaxNatIntervalCount S n : ℝ) + 1 := by
      exact_mod_cast maxNatIntervalCount_le_posMaxNatIntervalCount_add_one S n
    linarith
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (posMaxNatIntervalCount_le_maxNatIntervalCount S n)) (Nat.cast_nonneg n)

/-- `upperBanachDensityNat S` is nonnegative for every $S \subseteq \mathbb{N}$. -/
theorem upperBanachDensityNat_nonneg (S : Set ℕ) : 0 ≤ upperBanachDensityNat S := by
  refine le_csInf (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, _, rfl⟩
  positivity

/-- `upperBanachDensityNat S` is at most $1$ for every $S \subseteq \mathbb{N}$. -/
theorem upperBanachDensityNat_le_one (S : Set ℕ) : upperBanachDensityNat S ≤ 1 := by
  refine (upperBanachDensityNat_le_div S le_rfl).trans ?_
  rw [Nat.cast_one, div_one]
  exact_mod_cast maxNatIntervalCount_le S 1

/-- Monotonicity of `upperBanachDensityNat` under set inclusion $S \subseteq T$. -/
theorem upperBanachDensityNat_mono {S T : Set ℕ} (h : S ⊆ T) :
    upperBanachDensityNat S ≤ upperBanachDensityNat T :=
  le_of_tendsto_of_tendsto (tendsto_maxNatIntervalCount_div S) (tendsto_maxNatIntervalCount_div T)
    (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxNatIntervalCount_mono h n))
        (Nat.cast_nonneg n))

/-- The empty subset of $\mathbb{N}$ has upper Banach density $0$. -/
@[simp, grind =]
theorem upperBanachDensityNat_empty : upperBanachDensityNat ∅ = 0 :=
  le_antisymm (by simpa using upperBanachDensityNat_le_div ∅ le_rfl)
    (upperBanachDensityNat_nonneg ∅)

/-- The full set $\mathbb{N}$ has upper Banach density $1$. -/
@[simp, grind =]
theorem upperBanachDensityNat_univ : upperBanachDensityNat Set.univ = 1 := by
  have hev : (fun n : ℕ ↦ (maxNatIntervalCount Set.univ n : ℝ) / (n : ℝ)) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only
    rw [maxNatIntervalCount_univ, div_self hpos.ne']
  exact tendsto_nhds_unique (tendsto_maxNatIntervalCount_div Set.univ)
    (tendsto_const_nhds.congr' hev.symm)

/-- Every finite subset of $\mathbb{N}$ has upper Banach density $0$. -/
theorem upperBanachDensityNat_of_finite {S : Set ℕ} (hS : S.Finite) :
    upperBanachDensityNat S = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (S.ncard : ℝ))
    have hle : maxNatIntervalCount S n ≤ S.ncard := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [natIntervalCount_eq_ncard]
      exact Set.ncard_le_ncard Set.inter_subset_left hS
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n)
  exact tendsto_nhds_unique (tendsto_maxNatIntervalCount_div S) hlim

/-- Finite-union subadditivity for `upperBanachDensityNat`:
$d_{\mathbb{N}}^*(S \cup T) \le d_{\mathbb{N}}^*(S) + d_{\mathbb{N}}^*(T)$. -/
theorem upperBanachDensityNat_union_le (S T : Set ℕ) :
    upperBanachDensityNat (S ∪ T) ≤ upperBanachDensityNat S + upperBanachDensityNat T := by
  refine le_of_tendsto_of_tendsto (tendsto_maxNatIntervalCount_div (S ∪ T))
    ((tendsto_maxNatIntervalCount_div S).add (tendsto_maxNatIntervalCount_div T))
    (Eventually.of_forall fun n ↦ ?_)
  change (maxNatIntervalCount (S ∪ T) n : ℝ) / (n : ℝ) ≤
    (maxNatIntervalCount S n : ℝ) / (n : ℝ) + (maxNatIntervalCount T n : ℝ) / (n : ℝ)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast maxNatIntervalCount_union_le S T n)
    (Nat.cast_nonneg n)

/-- Upper natural density never exceeds upper Banach density on $\mathbb{N}$:
$\overline{d}(S) \le d_{\mathbb{N}}^*(S)$. -/
theorem upperNaturalDensity_le_upperBanachDensityNat (S : Set ℕ) :
    upperNaturalDensity S ≤ upperBanachDensityNat S := by
  rw [upperNaturalDensity_eq_limsup_prefixCard]
  have hlim := tendsto_maxNatIntervalCount_div S
  calc Filter.limsup (fun n : ℕ ↦ (prefixCard S n : ℝ) / (n : ℝ)) atTop
      ≤ Filter.limsup (fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ)) atTop := by
        refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
          (isCoboundedUnder_prefixCard_div S) hlim.isBoundedUnder_le
        rw [← natIntervalCount_zero_left]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (natIntervalCount_le_maxNatIntervalCount S 0 n)) (Nat.cast_nonneg n)
    _ = upperBanachDensityNat S := hlim.limsup_eq

/-- Uniform window characterization of zero upper Banach density on $\mathbb{N}$:
$d_{\mathbb{N}}^*(S) = 0$ if and only if for every $\varepsilon > 0$, all sufficiently long
intervals have density strictly less than $\varepsilon$ uniformly over all starting points $k$. -/
theorem upperBanachDensityNat_eq_zero_iff {S : Set ℕ} :
    upperBanachDensityNat S = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
        (natIntervalCount S k n : ℝ) / (n : ℝ) < ε := by
  constructor
  · intro h0 ε hε
    have hev := (tendsto_maxNatIntervalCount_div S).eventually (h0.symm ▸ gt_mem_nhds hε)
    refine hev.mono fun n hn k ↦ ?_
    exact (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (natIntervalCount_le_maxNatIntervalCount S k n))
      (Nat.cast_nonneg n)).trans_lt hn
  · intro hall
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperBanachDensityNat_nonneg S)
    rw [zero_add]
    obtain ⟨n, hn1, hnk⟩ := ((eventually_ge_atTop 1).and (hall ε hε)).exists
    obtain ⟨k, hk⟩ := exists_natIntervalCount_eq_maxNatIntervalCount S n
    calc upperBanachDensityNat S
        ≤ (maxNatIntervalCount S n : ℝ) / (n : ℝ) := upperBanachDensityNat_le_div S hn1
      _ = (natIntervalCount S k n : ℝ) / (n : ℝ) := by rw [hk]
      _ ≤ ε := (hnk k).le

/-- Heavy-window attainment on $\mathbb{N}$: for every positive window length $n \ge 1$, there
exists a starting point $k \in \mathbb{N}$ with
$d_{\mathbb{N}}^*(S) \cdot n \le |S \cap [k, k + n)|$. -/
theorem exists_natIntervalCount_ge_mul_upperBanachDensityNat {S : Set ℕ} {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, upperBanachDensityNat S * (n : ℝ) ≤ (natIntervalCount S k n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_natIntervalCount_eq_maxNatIntervalCount S n
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨k, ?_⟩
  rw [hk]
  exact (le_div_iff₀ hpos).mp (upperBanachDensityNat_le_div S hn)

end UpperBanachDensityNat

/-! ### Two-Sided Interval Upper Banach Density on `ℤ` and Exact Bridges -/

section UpperBanachDensityInt

/-- The number of elements of $S \subseteq \mathbb{Z}$ in the half-open integer interval
$[a, a + n) = \{a, a + 1, \dots, a + n - 1\}$, defined without decidability assumptions in the
signature. -/
noncomputable def intIntervalCount (S : Set ℤ) (a : ℤ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico a (a + (n : ℤ))).filter (· ∈ S)).card

lemma intIntervalCount_def (S : Set ℤ) (a : ℤ) (n : ℕ) [DecidablePred (· ∈ S)] :
    intIntervalCount S a n = ((Finset.Ico a (a + (n : ℤ))).filter (· ∈ S)).card := by
  classical
  simp only [intIntervalCount]; congr 1; ext z; simp

@[simp, grind =]
lemma intIntervalCount_zero (S : Set ℤ) (a : ℤ) : intIntervalCount S a 0 = 0 := by
  classical
  rw [intIntervalCount_def]; simp

@[simp, grind =]
lemma intIntervalCount_empty (a : ℤ) (n : ℕ) : intIntervalCount ∅ a n = 0 := by
  classical
  rw [intIntervalCount_def]; simp

@[simp, grind =]
lemma intIntervalCount_univ (a : ℤ) (n : ℕ) : intIntervalCount Set.univ a n = n := by
  classical
  rw [intIntervalCount_def, Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _), Int.card_Ico]
  omega

/-- The count of $S \subseteq \mathbb{Z}$ inside $[a, a + n)$ never exceeds the window length
$n$. -/
theorem intIntervalCount_le (S : Set ℤ) (a : ℤ) (n : ℕ) : intIntervalCount S a n ≤ n := by
  classical
  rw [intIntervalCount_def]
  exact (Finset.card_filter_le _ _).trans (by rw [Int.card_Ico]; omega)

lemma intIntervalCount_mono {S T : Set ℤ} (h : S ⊆ T) (a : ℤ) (n : ℕ) :
    intIntervalCount S a n ≤ intIntervalCount T a n := by
  classical
  rw [intIntervalCount_def, intIntervalCount_def]
  exact Finset.card_le_card fun _ hz ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h (Finset.mem_filter.mp hz).2⟩

/-- `intIntervalCount S a n` agrees with `(S ∩ Set.Ico a (a + n)).ncard`. -/
theorem intIntervalCount_eq_ncard (S : Set ℤ) (a : ℤ) (n : ℕ) :
    intIntervalCount S a n = (S ∩ Set.Ico a (a + (n : ℤ))).ncard := by
  classical
  rw [intIntervalCount_def]
  have hset : S ∩ Set.Ico a (a + (n : ℤ)) =
      (((Finset.Ico a (a + (n : ℤ))).filter (· ∈ S) : Finset ℤ) : Set ℤ) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ico, Finset.coe_filter, Finset.mem_Ico,
      Set.mem_ofPred_eq]
    tauto
  rw [hset, Set.ncard_coe_finset]

/-- Concatenation additivity of interval counts on $\mathbb{Z}$: splitting $[a, a + m + n)$ into
$[a, a + m)$ and $[a + m, a + m + n)$ sums the counts. -/
theorem intIntervalCount_add (S : Set ℤ) (a : ℤ) (m n : ℕ) :
    intIntervalCount S a (m + n) =
      intIntervalCount S a m + intIntervalCount S (a + (m : ℤ)) n := by
  classical
  rw [intIntervalCount_def, intIntervalCount_def, intIntervalCount_def]
  have hcast : a + ((m + n : ℕ) : ℤ) = a + (m : ℤ) + (n : ℤ) := by push_cast; ring
  have hle1 : a ≤ a + (m : ℤ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hle2 : a + (m : ℤ) ≤ a + (m : ℤ) + (n : ℤ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  rw [hcast, ← Finset.Ico_union_Ico_eq_Ico hle1 hle2, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive a (a + (m : ℤ)) (a + (m : ℤ) + (n : ℤ))))]

lemma intIntervalCount_vadd (S : Set ℤ) (b a : ℤ) (n : ℕ) :
    intIntervalCount (b +ᵥ S) a n = intIntervalCount S (a - b) n := by
  classical
  rw [intIntervalCount_def, intIntervalCount_def]
  refine Finset.card_bij (fun x _ ↦ x - b) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hx
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by convert hx.2 using 1; ring⟩
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_Ico] at hy
    refine ⟨y + b, ?_, add_sub_cancel_right y b⟩
    rw [Finset.mem_filter, Finset.mem_Ico, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨⟨by omega, by omega⟩, by convert hy.2 using 1; ring⟩

lemma intIntervalCount_neg (S : Set ℤ) (a : ℤ) (n : ℕ) :
    intIntervalCount (-S) a n = intIntervalCount S (1 - a - (n : ℤ)) n := by
  classical
  rw [intIntervalCount_def, intIntervalCount_def]
  refine Finset.card_bij (fun x _ ↦ -x) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico, Set.mem_neg] at hx
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hx.2⟩
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_Ico] at hy
    refine ⟨-y, ?_, neg_neg y⟩
    rw [Finset.mem_filter, Finset.mem_Ico, Set.mem_neg, neg_neg]
    exact ⟨⟨by omega, by omega⟩, hy.2⟩

/-- The maximal number of elements of $S \subseteq \mathbb{Z}$ in any half-open integer interval of
length $n$: $\sup_{a \in \mathbb{Z}} |S \cap [a, a + n)|$. -/
noncomputable def maxIntIntervalCount (S : Set ℤ) (n : ℕ) : ℕ :=
  sSup (Set.range fun a : ℤ ↦ intIntervalCount S a n)

lemma maxIntIntervalCount_def (S : Set ℤ) (n : ℕ) :
    maxIntIntervalCount S n = sSup (Set.range fun a : ℤ ↦ intIntervalCount S a n) :=
  rfl

lemma bddAbove_range_intIntervalCount (S : Set ℤ) (n : ℕ) :
    BddAbove (Set.range fun a : ℤ ↦ intIntervalCount S a n) :=
  ⟨n, by rintro _ ⟨a, rfl⟩; exact intIntervalCount_le S a n⟩

lemma intIntervalCount_le_maxIntIntervalCount (S : Set ℤ) (a : ℤ) (n : ℕ) :
    intIntervalCount S a n ≤ maxIntIntervalCount S n :=
  le_csSup (bddAbove_range_intIntervalCount S n) ⟨a, rfl⟩

lemma maxIntIntervalCount_le (S : Set ℤ) (n : ℕ) : maxIntIntervalCount S n ≤ n :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨a, rfl⟩; exact intIntervalCount_le S a n)

@[simp, grind =]
lemma maxIntIntervalCount_zero (S : Set ℤ) : maxIntIntervalCount S 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxIntIntervalCount_le S 0)

@[simp, grind =]
lemma maxIntIntervalCount_empty (n : ℕ) : maxIntIntervalCount ∅ n = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨a, rfl⟩; simp)

@[simp, grind =]
lemma maxIntIntervalCount_univ (n : ℕ) : maxIntIntervalCount Set.univ n = n :=
  le_antisymm (maxIntIntervalCount_le Set.univ n)
    (by simpa using intIntervalCount_le_maxIntIntervalCount Set.univ 0 n)

lemma maxIntIntervalCount_mono {S T : Set ℤ} (h : S ⊆ T) (n : ℕ) :
    maxIntIntervalCount S n ≤ maxIntIntervalCount T n :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨a, rfl⟩
    exact (intIntervalCount_mono h a n).trans (intIntervalCount_le_maxIntIntervalCount T a n))

/-- Discrete attainment on $\mathbb{Z}$: for every $S \subseteq \mathbb{Z}$ and $n \in \mathbb{N}$,
`maxIntIntervalCount S n` is attained at some integer start $a \in \mathbb{Z}$. -/
theorem exists_intIntervalCount_eq_maxIntIntervalCount (S : Set ℤ) (n : ℕ) :
    ∃ a : ℤ, intIntervalCount S a n = maxIntIntervalCount S n :=
  Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_intIntervalCount S n)

/-- Subadditivity of maximal interval counts on $\mathbb{Z}$:
$M_S^{\mathbb{Z}}(m + n) \le M_S^{\mathbb{Z}}(m) + M_S^{\mathbb{Z}}(n)$. -/
theorem maxIntIntervalCount_add_le (S : Set ℤ) (m n : ℕ) :
    maxIntIntervalCount S (m + n) ≤ maxIntIntervalCount S m + maxIntIntervalCount S n := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [intIntervalCount_add]
  exact Nat.add_le_add (intIntervalCount_le_maxIntIntervalCount S a m)
    (intIntervalCount_le_maxIntIntervalCount S (a + (m : ℤ)) n)

/-- Real-valued Fekete subadditivity of `n ↦ (maxIntIntervalCount S n : ℝ)`. -/
theorem subadditive_maxIntIntervalCount (S : Set ℤ) :
    Subadditive (fun n : ℕ ↦ (maxIntIntervalCount S n : ℝ)) := fun m n ↦ by
  dsimp only
  exact_mod_cast maxIntIntervalCount_add_le S m n

@[simp]
lemma maxIntIntervalCount_vadd (S : Set ℤ) (b : ℤ) (n : ℕ) :
    maxIntIntervalCount (b +ᵥ S) n = maxIntIntervalCount S n := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    dsimp only
    rw [intIntervalCount_vadd]
    exact intIntervalCount_le_maxIntIntervalCount S (a - b) n
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    dsimp only
    have heq : intIntervalCount S a n = intIntervalCount (b +ᵥ S) (a + b) n := by
      rw [intIntervalCount_vadd, add_sub_cancel_right]
    rw [heq]
    exact intIntervalCount_le_maxIntIntervalCount (b +ᵥ S) (a + b) n

@[simp]
lemma maxIntIntervalCount_neg (S : Set ℤ) (n : ℕ) :
    maxIntIntervalCount (-S) n = maxIntIntervalCount S n := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    dsimp only
    rw [intIntervalCount_neg]
    exact intIntervalCount_le_maxIntIntervalCount S (1 - a - (n : ℤ)) n
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    dsimp only
    have heq : intIntervalCount S a n = intIntervalCount (-S) (1 - a - (n : ℤ)) n := by
      rw [intIntervalCount_neg]
      congr 1; ring
    rw [heq]
    exact intIntervalCount_le_maxIntIntervalCount (-S) (1 - a - (n : ℤ)) n

/-- The two-sided one-dimensional upper Banach density of $S \subseteq \mathbb{Z}$:
$$d_{\mathbb{Z}}^*(S) = \inf_{n \ge 1} \frac{\max_{a \in \mathbb{Z}} |S \cap [a, a + n)|}{n}.$$ -/
noncomputable def upperBanachDensityInt (S : Set ℤ) : ℝ :=
  sInf ((fun n : ℕ ↦ (maxIntIntervalCount S n : ℝ) / (n : ℝ)) '' Set.Ici 1)

lemma upperBanachDensityInt_def (S : Set ℤ) :
    upperBanachDensityInt S =
      sInf ((fun n : ℕ ↦ (maxIntIntervalCount S n : ℝ) / (n : ℝ)) '' Set.Ici 1) :=
  rfl

private lemma bddBelow_range_maxIntIntervalCount_div (S : Set ℤ) :
    BddBelow (Set.range fun n : ℕ ↦ (maxIntIntervalCount S n : ℝ) / (n : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

private lemma bddBelow_image_Ici_maxIntIntervalCount_div (S : Set ℤ) :
    BddBelow ((fun n : ℕ ↦ (maxIntIntervalCount S n : ℝ) / (n : ℝ)) '' Set.Ici 1) :=
  (bddBelow_range_maxIntIntervalCount_div S).mono (Set.image_subset_range _ _)

/-- For every positive window length $n \ge 1$, `upperBanachDensityInt S` is bounded above by
`(maxIntIntervalCount S n : ℝ) / n`. -/
theorem upperBanachDensityInt_le_div (S : Set ℤ) {n : ℕ} (hn : 1 ≤ n) :
    upperBanachDensityInt S ≤ (maxIntIntervalCount S n : ℝ) / (n : ℝ) :=
  csInf_le (bddBelow_image_Ici_maxIntIntervalCount_div S) ⟨n, hn, rfl⟩

/-- Fekete convergence for maximal interval ratios on $\mathbb{Z}$:
$\lim_{n \to \infty} (\max_{a \in \mathbb{Z}} |S \cap [a, a + n)|) / n = d_{\mathbb{Z}}^*(S)$. -/
theorem tendsto_maxIntIntervalCount_div (S : Set ℤ) :
    Tendsto (fun n : ℕ ↦ (maxIntIntervalCount S n : ℝ) / (n : ℝ)) atTop
      (𝓝 (upperBanachDensityInt S)) := by
  have hsub := subadditive_maxIntIntervalCount S
  have hbdd := bddBelow_range_maxIntIntervalCount_div S
  have hlim := hsub.tendsto_lim hbdd
  have heq : hsub.lim = upperBanachDensityInt S := by
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨n, hn, rfl⟩
      exact hsub.lim_le_div hbdd (Nat.pos_iff_ne_zero.mp hn)
    · exact ge_of_tendsto hlim
        ((eventually_ge_atTop 1).mono fun n hn ↦ upperBanachDensityInt_le_div S hn)
  rwa [heq] at hlim

/-- `upperBanachDensityInt S` is nonnegative for every $S \subseteq \mathbb{Z}$. -/
theorem upperBanachDensityInt_nonneg (S : Set ℤ) : 0 ≤ upperBanachDensityInt S := by
  refine le_csInf (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, _, rfl⟩
  positivity

/-- `upperBanachDensityInt S` is at most $1$ for every $S \subseteq \mathbb{Z}$. -/
theorem upperBanachDensityInt_le_one (S : Set ℤ) : upperBanachDensityInt S ≤ 1 := by
  refine (upperBanachDensityInt_le_div S le_rfl).trans ?_
  rw [Nat.cast_one, div_one]
  exact_mod_cast maxIntIntervalCount_le S 1

/-- Monotonicity of `upperBanachDensityInt` under set inclusion $S \subseteq T$. -/
theorem upperBanachDensityInt_mono {S T : Set ℤ} (h : S ⊆ T) :
    upperBanachDensityInt S ≤ upperBanachDensityInt T :=
  le_of_tendsto_of_tendsto (tendsto_maxIntIntervalCount_div S) (tendsto_maxIntIntervalCount_div T)
    (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxIntIntervalCount_mono h n))
        (Nat.cast_nonneg n))

/-- The empty subset of $\mathbb{Z}$ has upper Banach density $0$. -/
@[simp, grind =]
theorem upperBanachDensityInt_empty : upperBanachDensityInt ∅ = 0 :=
  le_antisymm (by simpa using upperBanachDensityInt_le_div ∅ le_rfl)
    (upperBanachDensityInt_nonneg ∅)

/-- The full integer lattice $\mathbb{Z}$ has upper Banach density $1$. -/
@[simp, grind =]
theorem upperBanachDensityInt_univ : upperBanachDensityInt Set.univ = 1 := by
  have hev : (fun n : ℕ ↦ (maxIntIntervalCount Set.univ n : ℝ) / (n : ℝ)) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only
    rw [maxIntIntervalCount_univ, div_self hpos.ne']
  exact tendsto_nhds_unique (tendsto_maxIntIntervalCount_div Set.univ)
    (tendsto_const_nhds.congr' hev.symm)

/-- Every finite subset of $\mathbb{Z}$ has upper Banach density $0$. -/
theorem upperBanachDensityInt_of_finite {S : Set ℤ} (hS : S.Finite) :
    upperBanachDensityInt S = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ (maxIntIntervalCount S n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (S.ncard : ℝ))
    have hle : maxIntIntervalCount S n ≤ S.ncard := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨a, rfl⟩
      dsimp only
      rw [intIntervalCount_eq_ncard]
      exact Set.ncard_le_ncard Set.inter_subset_left hS
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n)
  exact tendsto_nhds_unique (tendsto_maxIntIntervalCount_div S) hlim

/-- Translation invariance of `upperBanachDensityInt` on $\mathbb{Z}$:
$d_{\mathbb{Z}}^*(b + S) = d_{\mathbb{Z}}^*(S)$ for all $b \in \mathbb{Z}$. -/
@[simp]
theorem upperBanachDensityInt_vadd (S : Set ℤ) (b : ℤ) :
    upperBanachDensityInt (b +ᵥ S) = upperBanachDensityInt S := by
  simp only [upperBanachDensityInt_def, maxIntIntervalCount_vadd]

/-- Reflection invariance of `upperBanachDensityInt` on $\mathbb{Z}$:
$d_{\mathbb{Z}}^*(-S) = d_{\mathbb{Z}}^*(S)$. -/
@[simp]
theorem upperBanachDensityInt_neg (S : Set ℤ) :
    upperBanachDensityInt (-S) = upperBanachDensityInt S := by
  simp only [upperBanachDensityInt_def, maxIntIntervalCount_neg]

/-- Uniform window characterization of zero upper Banach density on $\mathbb{Z}$:
$d_{\mathbb{Z}}^*(S) = 0$ if and only if for every $\varepsilon > 0$, all sufficiently long
integer intervals have density strictly less than $\varepsilon$ uniformly over all
$a \in \mathbb{Z}$. -/
theorem upperBanachDensityInt_eq_zero_iff {S : Set ℤ} :
    upperBanachDensityInt S = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
        (intIntervalCount S a n : ℝ) / (n : ℝ) < ε := by
  constructor
  · intro h0 ε hε
    have hev := (tendsto_maxIntIntervalCount_div S).eventually (h0.symm ▸ gt_mem_nhds hε)
    refine hev.mono fun n hn a ↦ ?_
    exact (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (intIntervalCount_le_maxIntIntervalCount S a n))
      (Nat.cast_nonneg n)).trans_lt hn
  · intro hall
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperBanachDensityInt_nonneg S)
    rw [zero_add]
    obtain ⟨n, hn1, hna⟩ := ((eventually_ge_atTop 1).and (hall ε hε)).exists
    obtain ⟨a, ha⟩ := exists_intIntervalCount_eq_maxIntIntervalCount S n
    calc upperBanachDensityInt S
        ≤ (maxIntIntervalCount S n : ℝ) / (n : ℝ) := upperBanachDensityInt_le_div S hn1
      _ = (intIntervalCount S a n : ℝ) / (n : ℝ) := by rw [ha]
      _ ≤ ε := (hna a).le

/-- Heavy-window attainment on $\mathbb{Z}$: for every positive window length $n \ge 1$, there
exists an integer start $a \in \mathbb{Z}$ with
$d_{\mathbb{Z}}^*(S) \cdot n \le |S \cap [a, a + n)|$. -/
theorem exists_intIntervalCount_ge_mul_upperBanachDensityInt {S : Set ℤ} {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℤ, upperBanachDensityInt S * (n : ℝ) ≤ (intIntervalCount S a n : ℝ) := by
  obtain ⟨a, ha⟩ := exists_intIntervalCount_eq_maxIntIntervalCount S n
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨a, ?_⟩
  rw [ha]
  exact (le_div_iff₀ hpos).mp (upperBanachDensityInt_le_div S hn)

private lemma intIntervalCount_natCast_image_natCast (S : Set ℕ) (k n : ℕ) :
    intIntervalCount ((Nat.cast : ℕ → ℤ) '' S) (k : ℤ) n = natIntervalCount S k n := by
  classical
  rw [intIntervalCount_def, natIntervalCount_def]
  refine Finset.card_bij (fun z _ ↦ Int.toNat z) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, Finset.mem_Ico] at hz
    obtain ⟨m, hmS, rfl⟩ := hz.2
    rw [Finset.mem_filter, Finset.mem_Ico, Int.toNat_natCast]
    exact ⟨⟨by omega, by omega⟩, hmS⟩
  · intro z₁ hz₁ z₂ hz₂ h
    rw [Finset.mem_filter, Finset.mem_Ico] at hz₁ hz₂
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    refine ⟨(m : ℤ), ?_, Int.toNat_natCast m⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ⟨m, hm.2, rfl⟩⟩

/-- Embedding $S \subseteq \mathbb{N}$ into $\mathbb{Z}$ via `Nat.cast` preserves the maximal
interval count of every length $n \in \mathbb{N}$: shifts starting below $0$ capture only a subset
of $[0, n)$. -/
theorem maxIntIntervalCount_natCast_image (S : Set ℕ) (n : ℕ) :
    maxIntIntervalCount ((Nat.cast : ℕ → ℤ) '' S) n = maxNatIntervalCount S n := by
  let Sℤ : Set ℤ := (Nat.cast : ℕ → ℤ) '' S
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    dsimp only
    rcases le_or_gt 0 a with ha | ha
    · lift a to ℕ using ha
      rw [intIntervalCount_natCast_image_natCast]
      exact natIntervalCount_le_maxNatIntervalCount S a n
    · have hsub : Sℤ ∩ Set.Ico a (a + (n : ℤ)) ⊆ Sℤ ∩ Set.Ico 0 (0 + (n : ℤ)) := by
        rintro z ⟨⟨m, hmS, rfl⟩, _, hzn⟩
        exact ⟨⟨m, hmS, rfl⟩, Nat.cast_nonneg m, by omega⟩
      have hle : intIntervalCount Sℤ a n ≤ intIntervalCount Sℤ (0 : ℕ) n := by
        rw [intIntervalCount_eq_ncard, intIntervalCount_eq_ncard, Nat.cast_zero]
        exact Set.ncard_le_ncard hsub
          ((Set.finite_Ico (0 : ℤ) (0 + (n : ℤ))).subset Set.inter_subset_right)
      exact hle.trans
        ((intIntervalCount_natCast_image_natCast S 0 n).le.trans
          (natIntervalCount_le_maxNatIntervalCount S 0 n))
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← intIntervalCount_natCast_image_natCast S k n]
    exact intIntervalCount_le_maxIntIntervalCount Sℤ (k : ℤ) n

/-- Embedding $S \subseteq \mathbb{N}$ into $\mathbb{Z}$ preserves upper Banach density:
$d_{\mathbb{Z}}^*(\iota(S)) = d_{\mathbb{N}}^*(S)$. -/
@[simp]
theorem upperBanachDensityInt_natCast_image (S : Set ℕ) :
    upperBanachDensityInt ((Nat.cast : ℕ → ℤ) '' S) = upperBanachDensityNat S := by
  simp only [upperBanachDensityInt_def, upperBanachDensityNat_def,
    maxIntIntervalCount_natCast_image]

private lemma cubeDensity_fin_one_eq_intIntervalCount_div (S : Set ℤ) (n : ℕ) (a : Fin 1 → ℤ) :
    cubeDensity {v : Fin 1 → ℤ | v 0 ∈ S} n a =
      (intIntervalCount S (a 0 - (n : ℤ)) (2 * n + 1) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
  classical
  rw [cubeDensity_def, card_cubeWindow, pow_one, intIntervalCount_def]
  congr 1; norm_cast
  refine Finset.card_bij (fun v _ ↦ v 0 + a 0) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter, mem_cubeWindow_iff] at hv
    have hv0 := hv.1 0
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hv.2⟩
  · intro v₁ _ v₂ _ h
    ext i
    rw [Fin.eq_zero i]
    omega
  · intro z hz
    rw [Finset.mem_filter, Finset.mem_Ico] at hz
    refine ⟨fun _ ↦ z - a 0, ?_, sub_add_cancel z (a 0)⟩
    rw [Finset.mem_filter, mem_cubeWindow_iff]
    refine ⟨fun _ ↦ ⟨by omega, by omega⟩, ?_⟩
    simpa [sub_add_cancel] using hz.2

/-- Exact bridge between $1$-dimensional symmetric cube-window upper Banach density on
$\mathbb{Z}^1$ and two-sided interval upper Banach density on $\mathbb{Z}$. -/
theorem upperBanachDensityZN_one_eq_upperBanachDensityInt (S : Set ℤ) :
    upperBanachDensityZN {v : Fin 1 → ℤ | v 0 ∈ S} = upperBanachDensityInt S := by
  let E : Set (Fin 1 → ℤ) := {v : Fin 1 → ℤ | v 0 ∈ S}
  have hodd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [id_eq]; omega) tendsto_id
  have hlim_odd : Tendsto
      (fun n : ℕ ↦ (maxIntIntervalCount S (2 * n + 1) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
      atTop (𝓝 (upperBanachDensityInt S)) :=
    (tendsto_maxIntIntervalCount_div S).comp hodd
  refine le_antisymm ?_ ?_
  · refine (upperBanachDensityZN_le_iff E).mpr fun a ↦ ?_
    rw [seqUpperDensity_def]
    calc Filter.limsup (fun n ↦ cubeDensity E n (a n)) atTop
        ≤ Filter.limsup
            (fun n : ℕ ↦ (maxIntIntervalCount S (2 * n + 1) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
            atTop := by
          refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
            (isCoboundedUnder_cubeDensity E a) hlim_odd.isBoundedUnder_le
          rw [cubeDensity_fin_one_eq_intIntervalCount_div]
          exact div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (intIntervalCount_le_maxIntIntervalCount S _ (2 * n + 1)))
            (by positivity)
      _ = upperBanachDensityInt S := hlim_odd.limsup_eq
  · choose b hb using fun n : ℕ ↦ exists_intIntervalCount_eq_maxIntIntervalCount S (2 * n + 1)
    let a : ℕ → Fin 1 → ℤ := fun n _ ↦ b n + (n : ℤ)
    have hpoint : (fun n ↦ cubeDensity E n (a n)) =
        fun n : ℕ ↦ (maxIntIntervalCount S (2 * n + 1) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      ext n
      rw [cubeDensity_fin_one_eq_intIntervalCount_div]
      dsimp only [a]
      rw [add_sub_cancel_right, hb n]
    calc upperBanachDensityInt S
        = Filter.limsup
            (fun n : ℕ ↦ (maxIntIntervalCount S (2 * n + 1) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
            atTop := hlim_odd.limsup_eq.symm
      _ = seqUpperDensity E a := by rw [seqUpperDensity_def, hpoint]
      _ ≤ upperBanachDensityZN E := seqUpperDensity_le_upperBanachDensityZN E a

/-- On $1$-dimensional Cartesian wrappers `piSet 1 S`, `upperBanachDensityZN` coincides with
`upperBanachDensityInt S`. -/
@[simp]
theorem upperBanachDensityZN_piSet_one (S : Set ℤ) :
    upperBanachDensityZN (piSet 1 S) = upperBanachDensityInt S := by
  have heq : piSet 1 S = {v : Fin 1 → ℤ | v 0 ∈ S} := by
    ext v
    simp [Fin.forall_fin_one]
  rw [heq, upperBanachDensityZN_one_eq_upperBanachDensityInt]

end UpperBanachDensityInt

/-! ### Superlinear Gaps, Polynomials of Degree `≥ 2`, and Separation Witnesses -/

section SparseSequencesAndWitnesses

/-- If $p : \mathbb{N} \to \mathbb{N}$ is eventually strictly increasing and its consecutive gaps
$p(n + 1) - p(n)$ tend to $+\infty$, then the range $p(\mathbb{N})$ has upper Banach density $0$. -/
theorem upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop {p : ℕ → ℕ}
    (hmono : ∃ M : ℕ, StrictMonoOn p (Set.Ici M))
    (hgap : Tendsto (fun n : ℕ ↦ p (n + 1) - p n) atTop atTop) :
    upperBanachDensityNat (Set.range p) = 0 := by
  obtain ⟨M₀, hM₀⟩ := hmono
  have hbound : ∀ G : ℕ, 1 ≤ G → upperBanachDensityNat (Set.range p) ≤ 1 / (G : ℝ) := by
    intro G hG
    obtain ⟨M₁, hM₁⟩ := tendsto_atTop_atTop.mp hgap G
    let M : ℕ := max M₀ M₁
    have hM_mono : StrictMonoOn p (Set.Ici M) :=
      hM₀.mono fun _ hx ↦ (le_max_left M₀ M₁).trans hx
    have hstep : ∀ {m₁ m₂ : ℕ}, M ≤ m₁ → m₁ < m₂ → p m₁ + G ≤ p m₂ := by
      intro m₁ m₂ hm₁ hlt
      have hsucc_lt : p m₁ < p (m₁ + 1) :=
        hM_mono hm₁ (hm₁.trans (Nat.le_succ m₁)) (Nat.lt_succ_self m₁)
      have hgap_m₁ : G ≤ p (m₁ + 1) - p m₁ := hM₁ m₁ ((le_max_right M₀ M₁).trans hm₁)
      have hle_succ : p m₁ + G ≤ p (m₁ + 1) := by omega
      exact hle_succ.trans
        (hM_mono.monotoneOn (hm₁.trans (Nat.le_succ m₁)) (hm₁.trans hlt.le) hlt)
    have hsplit : Set.range p = p '' Set.Iio M ∪ p '' Set.Ici M := by
      rw [← Set.image_union, Set.Iio_union_Ici, Set.image_univ]
    have hfin : (p '' Set.Iio M).Finite := (Set.finite_Iio M).image p
    have hsub1 : ∀ k : ℕ, natIntervalCount (p '' Set.Ici M) k G ≤ 1 := fun k ↦ by
      rw [natIntervalCount_eq_ncard]
      refine (Set.ncard_le_one_iff
        ((Set.finite_Ico k (k + G)).subset Set.inter_subset_right)).mpr ?_
      rintro _ _ ⟨⟨m₁, hm₁, rfl⟩, hk₁⟩ ⟨⟨m₂, hm₂, rfl⟩, hk₂⟩
      rw [Set.mem_Ici] at hm₁ hm₂
      rw [Set.mem_Ico] at hk₁ hk₂
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exfalso; have := hstep hm₁ hlt; omega
      · rfl
      · exfalso; have := hstep hm₂ hgt; omega
    have hmax1 : maxNatIntervalCount (p '' Set.Ici M) G ≤ 1 :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hsub1 k)
    calc upperBanachDensityNat (Set.range p)
        = upperBanachDensityNat (p '' Set.Iio M ∪ p '' Set.Ici M) := by rw [hsplit]
      _ ≤ upperBanachDensityNat (p '' Set.Iio M) + upperBanachDensityNat (p '' Set.Ici M) :=
          upperBanachDensityNat_union_le _ _
      _ = upperBanachDensityNat (p '' Set.Ici M) := by
          rw [upperBanachDensityNat_of_finite hfin, zero_add]
      _ ≤ (maxNatIntervalCount (p '' Set.Ici M) G : ℝ) / (G : ℝ) :=
          upperBanachDensityNat_le_div _ hG
      _ ≤ 1 / (G : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hmax1) (Nat.cast_nonneg G)
  refine le_antisymm ?_ (upperBanachDensityNat_nonneg _)
  exact ge_of_tendsto (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    ((eventually_ge_atTop 1).mono hbound)

/-- Image corollary: if $p : \mathbb{N} \to \mathbb{N}$ is eventually strictly increasing with
$p(n + 1) - p(n) \to +\infty$, then $p(E)$ has upper Banach density $0$ for every
$E \subseteq \mathbb{N}$. -/
theorem upperBanachDensityNat_image_eq_zero_of_tendsto_sub_atTop {p : ℕ → ℕ}
    (hmono : ∃ M : ℕ, StrictMonoOn p (Set.Ici M))
    (hgap : Tendsto (fun n : ℕ ↦ p (n + 1) - p n) atTop atTop) (E : Set ℕ) :
    upperBanachDensityNat (p '' E) = 0 :=
  le_antisymm
    ((upperBanachDensityNat_mono (Set.image_subset_range p E)).trans_eq
      (upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop hmono hgap))
    (upperBanachDensityNat_nonneg _)

private lemma exists_mem_support_two_le_of_two_le_degree {P : Polynomial ℕ}
    (hdeg : (2 : WithBot ℕ) ≤ P.degree) : ∃ d ∈ P.support, 2 ≤ d := by
  by_contra! hlt
  have hmax : P.degree ≤ (1 : WithBot ℕ) := by
    rw [Polynomial.degree]
    refine Finset.max_le fun d hd ↦ ?_
    exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (hlt d hd))
  exact not_le_of_gt (lt_of_le_of_lt hmax (by decide : (1 : WithBot ℕ) < 2)) hdeg

private lemma pow_add_self_le_succ_pow {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    n ^ d + n ≤ (n + 1) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => nlinarith
  | succ k _ ih =>
    calc n ^ (k + 1) + n
        ≤ (n ^ k + n) * (n + 1) := by
          have hexp : (n ^ k + n) * (n + 1) = n ^ (k + 1) + n + (n ^ k + n * n) := by
            rw [pow_succ]; ring
          omega
      _ ≤ (n + 1) ^ k * (n + 1) := Nat.mul_le_mul_right (n + 1) ih
      _ = (n + 1) ^ (k + 1) := (pow_succ (n + 1) k).symm

/-- Every polynomial $P \in \mathbb{N}[X]$ of degree at least $2$ induces a strictly increasing
evaluation map `n ↦ P.eval n` on $\mathbb{N}$. -/
theorem strictMono_eval_of_two_le_degree {P : Polynomial ℕ}
    (hdeg : (2 : WithBot ℕ) ≤ P.degree) : StrictMono (fun n : ℕ ↦ P.eval n) := by
  obtain ⟨d, hd_mem, hd2⟩ := exists_mem_support_two_le_of_two_le_degree hdeg
  have hc_pos : 0 < P.coeff d := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hd_mem)
  intro a b hab
  dsimp only
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_lt_sum
    (fun i _ ↦ Nat.mul_le_mul_left (P.coeff i) (Nat.pow_le_pow_left hab.le i))
    ⟨d, hd_mem, Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hab (by omega)) hc_pos⟩

/-- For every polynomial $P \in \mathbb{N}[X]$ of degree at least $2$, the consecutive forward
differences `P.eval (n + 1) - P.eval n` tend to $+\infty$ as $n \to \infty$. -/
theorem tendsto_eval_succ_sub_atTop_of_two_le_degree {P : Polynomial ℕ}
    (hdeg : (2 : WithBot ℕ) ≤ P.degree) :
    Tendsto (fun n : ℕ ↦ P.eval (n + 1) - P.eval n) atTop atTop := by
  obtain ⟨d, hd_mem, hd2⟩ := exists_mem_support_two_le_of_two_le_degree hdeg
  have hc_ge : 1 ≤ P.coeff d := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hd_mem)
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
  have hle_eval : P.eval n + n ≤ P.eval (n + 1) := by
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    change (∑ i ∈ P.support, P.coeff i * n ^ i) + n ≤ ∑ i ∈ P.support, P.coeff i * (n + 1) ^ i
    rw [← Finset.add_sum_erase _ _ hd_mem,
      ← Finset.add_sum_erase _ (fun i ↦ P.coeff i * (n + 1) ^ i) hd_mem]
    have hd_step : P.coeff d * n ^ d + n ≤ P.coeff d * (n + 1) ^ d := by
      calc P.coeff d * n ^ d + n
          ≤ P.coeff d * n ^ d + P.coeff d * n :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left n hc_ge) _
        _ = P.coeff d * (n ^ d + n) := (Nat.mul_add _ _ _).symm
        _ ≤ P.coeff d * (n + 1) ^ d := Nat.mul_le_mul_left _ (pow_add_self_le_succ_pow hd2 n)
    have hrest : ∑ i ∈ P.support.erase d, P.coeff i * n ^ i ≤
        ∑ i ∈ P.support.erase d, P.coeff i * (n + 1) ^ i :=
      Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul_left (P.coeff i) (Nat.pow_le_pow_left (Nat.le_succ n) i)
    omega
  dsimp only [id_eq]
  omega

/-- For every polynomial $P \in \mathbb{N}[X]$ of degree at least $2$, the value set
$\{P(n) \mid n \in \mathbb{N}\}$ has upper Banach density $0$. -/
theorem upperBanachDensityNat_range_eval_eq_zero_of_two_le_degree {P : Polynomial ℕ}
    (hdeg : (2 : WithBot ℕ) ≤ P.degree) :
    upperBanachDensityNat (Set.range fun n : ℕ ↦ P.eval n) = 0 :=
  upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop
    ⟨0, (strictMono_eval_of_two_le_degree hdeg).strictMonoOn _⟩
    (tendsto_eval_succ_sub_atTop_of_two_le_degree hdeg)

/-- For every polynomial $P \in \mathbb{N}[X]$ of degree at least $2$ and every
$E \subseteq \mathbb{N}$, the image $\{P(n) \mid n \in E\}$ has upper Banach density $0$. -/
theorem upperBanachDensityNat_image_eval_eq_zero_of_two_le_degree {P : Polynomial ℕ}
    (hdeg : (2 : WithBot ℕ) ≤ P.degree) (E : Set ℕ) :
    upperBanachDensityNat ((fun n : ℕ ↦ P.eval n) '' E) = 0 :=
  upperBanachDensityNat_image_eq_zero_of_tendsto_sub_atTop
    ⟨0, (strictMono_eval_of_two_le_degree hdeg).strictMonoOn _⟩
    (tendsto_eval_succ_sub_atTop_of_two_le_degree hdeg) E

private lemma natIntervalCount_even_two (a : ℕ) :
    natIntervalCount {n : ℕ | Even n} a 2 = 1 := by
  classical
  rw [natIntervalCount_def]
  have hpair : Finset.Ico a (a + 2) = {a, a + 1} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hpair, Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : Even a
  · have hna : ¬ Even (a + 1) := by
      obtain ⟨k, rfl⟩ := ha
      rintro ⟨m, hm⟩
      omega
    simp [ha, hna]
  · have ha1 : Even (a + 1) := by
      rw [Nat.not_even_iff_odd] at ha
      obtain ⟨k, rfl⟩ := ha
      exact ⟨k + 1, by omega⟩
    simp [ha, ha1]

private lemma natIntervalCount_even_two_mul (k m : ℕ) :
    natIntervalCount {n : ℕ | Even n} k (2 * m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, natIntervalCount_add, ih, natIntervalCount_even_two]

/-- The set of even natural numbers $2\mathbb{N}$ has upper Banach density $1 / 2$. -/
theorem upperBanachDensityNat_even :
    upperBanachDensityNat {n : ℕ | Even n} = 1 / 2 := by
  have hmax : ∀ m : ℕ, maxNatIntervalCount {n : ℕ | Even n} (2 * m) = m := fun m ↦ by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [natIntervalCount_even_two_mul]
    · have h1 := natIntervalCount_le_maxNatIntervalCount {n : ℕ | Even n} 1 (2 * m)
      rwa [natIntervalCount_even_two_mul] at h1
  have hsubseq : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp only [id_eq]; omega) tendsto_id
  have hlim1 : Tendsto
      (fun m : ℕ ↦ (maxNatIntervalCount {n : ℕ | Even n} (2 * (m + 1)) : ℝ) /
        ((2 * (m + 1) : ℕ) : ℝ))
      atTop (𝓝 (upperBanachDensityNat {n : ℕ | Even n})) :=
    (tendsto_maxNatIntervalCount_div {n : ℕ | Even n}).comp hsubseq
  have hconst : (fun m : ℕ ↦ (maxNatIntervalCount {n : ℕ | Even n} (2 * (m + 1)) : ℝ) /
      ((2 * (m + 1) : ℕ) : ℝ)) = fun _ ↦ (1 / 2 : ℝ) := by
    ext m
    rw [hmax (m + 1)]
    have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [hconst] at hlim1
  exact tendsto_nhds_unique hlim1 tendsto_const_nhds

/-- The set of squares $\{n^2 \mid n \in \mathbb{N}\}$ has upper Banach density $0$. -/
theorem upperBanachDensityNat_range_sq :
    upperBanachDensityNat (Set.range fun n : ℕ ↦ n ^ 2) = 0 := by
  have hdeg : (2 : WithBot ℕ) ≤ (Polynomial.X ^ 2 : Polynomial ℕ).degree := by
    rw [Polynomial.degree_X_pow]
    rfl
  have hrng : (Set.range fun n : ℕ ↦ n ^ 2) =
      Set.range fun n : ℕ ↦ (Polynomial.X ^ 2 : Polynomial ℕ).eval n := by
    ext y; simp
  rw [hrng]
  exact upperBanachDensityNat_range_eval_eq_zero_of_two_le_degree hdeg

private lemma add_one_sq_le_four_mul_two_pow (k : ℕ) : (k + 1) ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have hstep : (k + 2 + 1 + 1) ^ 2 ≤ 2 * (k + 2 + 1) ^ 2 := by
        have hexp : 2 * (k + 2 + 1) ^ 2 = (k + 2 + 1 + 1) ^ 2 + (k * k + 4 * k + 2) := by ring
        omega
      calc (k + 2 + 1 + 1) ^ 2 ≤ 2 * (k + 2 + 1) ^ 2 := hstep
        _ ≤ 2 * (4 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (k + 2 + 1) := by rw [pow_succ]; ring

/-- Strict separation between `upperNaturalDensity` and `upperBanachDensityNat`: the sparse block
set $\bigcup_{m \in \mathbb{N}} [4^m, 4^m + m)$ has upper natural density $0$ and upper Banach
density $1$. -/
theorem exists_upperNaturalDensity_zero_and_upperBanachDensityNat_one :
    ∃ S : Set ℕ, upperNaturalDensity S = 0 ∧ upperBanachDensityNat S = 1 := by
  let S : Set ℕ := ⋃ m : ℕ, Set.Ico (4 ^ m) (4 ^ m + m)
  refine ⟨S, ?_, ?_⟩
  · have hbound : ∀ M : ℕ, 1 ≤ M → upperNaturalDensity S ≤ 4 / (M : ℝ) := by
      intro M hM
      refine upperNaturalDensity_le_of_eventually_le_const ?_
      refine (eventually_ge_atTop (4 ^ M)).mono fun N hN ↦ ?_
      have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
      let K : ℕ := Nat.log 4 N
      have hMK : M ≤ K := Nat.le_log_of_pow_le (by decide : 1 < 4) hN
      have h4K_le : 4 ^ K ≤ N := Nat.pow_log_le_self 4 hN_pos.ne'
      have hN_lt : N < 4 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) N
      have hsub : S ∩ Set.Iio N ⊆
          (⋃ m ∈ Finset.range (K + 1), Set.Ico (4 ^ m) (4 ^ m + m)) ∩ Set.Iio N := by
        rintro x ⟨hxS, hxN⟩
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxS
        have hm_pow : 4 ^ m < 4 ^ (K + 1) := lt_of_le_of_lt hm.1 (lt_trans hxN hN_lt)
        have hm_lt : m < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp hm_pow
        exact ⟨Set.mem_biUnion (Finset.mem_range.mpr hm_lt) hm, hxN⟩
      have hcard_le : prefixCard S N ≤ 4 * 2 ^ K := by
        calc prefixCard S N
            ≤ prefixCard (⋃ m ∈ Finset.range (K + 1), Set.Ico (4 ^ m) (4 ^ m + m)) N :=
              Set.ncard_le_ncard hsub (Set.finite_Iio N |>.subset Set.inter_subset_right)
          _ ≤ ∑ m ∈ Finset.range (K + 1), prefixCard (Set.Ico (4 ^ m) (4 ^ m + m)) N :=
              prefixCard_biUnion_le _ _ N
          _ ≤ ∑ _m ∈ Finset.range (K + 1), (K + 1) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              rw [Finset.mem_range] at hm
              have hle_m : prefixCard (Set.Ico (4 ^ m) (4 ^ m + m)) N ≤ m := by
                rw [prefixCard_def]
                calc (Set.Ico (4 ^ m) (4 ^ m + m) ∩ Set.Iio N).ncard
                    ≤ (Set.Ico (4 ^ m) (4 ^ m + m)).ncard :=
                      Set.ncard_le_ncard Set.inter_subset_left (Set.finite_Ico _ _)
                  _ = m := by
                      rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
                      omega
              exact hle_m.trans hm.le
          _ = (K + 1) ^ 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, sq]
          _ ≤ 4 * 2 ^ K := add_one_sq_le_four_mul_two_pow K
      have h4K_eq : (4 ^ K : ℕ) = 2 ^ K * 2 ^ K := by
        rw [← Nat.mul_pow]
      have h2K_pos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
      have hKM_le : (M : ℝ) ≤ (2 ^ K : ℝ) := by
        exact_mod_cast hMK.trans (Nat.lt_two_pow_self (n := K)).le
      calc (prefixCard S N : ℝ) / (N : ℝ)
          ≤ ((4 * 2 ^ K : ℕ) : ℝ) / ((4 ^ K : ℕ) : ℝ) :=
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg N)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (Nat.cast_le.mpr h4K_le))
        _ = 4 / (2 ^ K : ℝ) := by
            rw [h4K_eq]
            push_cast
            field_simp
        _ ≤ 4 / (M : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hM) hKM_le
    refine le_antisymm ?_ (upperNaturalDensity_nonneg S)
    exact ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
      ((eventually_ge_atTop 1).mono hbound)
  · have hmax : ∀ m : ℕ, maxNatIntervalCount S m = m := fun m ↦ by
      refine le_antisymm (maxNatIntervalCount_le S m) ?_
      have hsub : Set.Ico (4 ^ m) (4 ^ m + m) ⊆ S :=
        Set.subset_iUnion (fun m : ℕ ↦ Set.Ico (4 ^ m) (4 ^ m + m)) m
      calc m = natIntervalCount (Set.Ico (4 ^ m) (4 ^ m + m)) (4 ^ m) m := by
              rw [natIntervalCount_eq_ncard, Set.inter_self, ← Finset.coe_Ico,
                Set.ncard_coe_finset, Nat.card_Ico]
              omega
        _ ≤ natIntervalCount S (4 ^ m) m := natIntervalCount_mono hsub (4 ^ m) m
        _ ≤ maxNatIntervalCount S m := natIntervalCount_le_maxNatIntervalCount S (4 ^ m) m
    have hev : (fun m : ℕ ↦ (maxNatIntervalCount S m : ℝ) / (m : ℝ)) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ) := by
      refine (eventually_ge_atTop 1).mono fun m hm ↦ ?_
      have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      dsimp only
      rw [hmax m, div_self hpos.ne']
    exact tendsto_nhds_unique (tendsto_maxNatIntervalCount_div S)
      (tendsto_const_nhds.congr' hev.symm)

end SparseSequencesAndWitnesses

end Dynamics
