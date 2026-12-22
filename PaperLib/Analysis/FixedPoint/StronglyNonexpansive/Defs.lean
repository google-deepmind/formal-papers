module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive

/-!
# Strongly Nonexpansive Operators and Averaged Operator Compositions

This module develops Condition $(S)$, strongly nonexpansive operators, relaxation and quadratic
characterizations of firmly nonexpansive and averaged operators, composition closure and common
fixed-point preservation for finite families of averaged and relaxed firmly nonexpansive operators,
and asymptotic regularity in real inner product spaces.

## Main definitions

- `PaperLib.StronglyNonexpansive.SatisfiesConditionS`: Condition $(S)$ for self-maps on seminormed
  additive commutative groups.
- `PaperLib.StronglyNonexpansive.IsStronglyNonexpansive`: strongly nonexpansive ($1$-Lipschitz
  with Condition $(S)$) operators.
- `PaperLib.StronglyNonexpansive.finComp`: finite ordered composition of operators indexed by
  `Fin n`.

## Main results

- `PaperLib.StronglyNonexpansive.satisfiesConditionS_def`,
  `PaperLib.StronglyNonexpansive.satisfiesConditionS_iff`,
  `PaperLib.StronglyNonexpansive.isStronglyNonexpansive_def`,
  `PaperLib.StronglyNonexpansive.isStronglyNonexpansive_iff`,
  `PaperLib.StronglyNonexpansive.IsStronglyNonexpansive.lipschitzWith_one`,
  `PaperLib.StronglyNonexpansive.IsStronglyNonexpansive.satisfiesConditionS`,
  `PaperLib.StronglyNonexpansive.isStronglyNonexpansive_id`,
  `PaperLib.StronglyNonexpansive.IsStronglyNonexpansive.comp_shift`,
  `PaperLib.StronglyNonexpansive.IsStronglyNonexpansive.isAsymptoticallyRegularOn`: basic API,
  translation invariance, and asymptotic regularity whenever a fixed point exists.
- `PaperLib.StronglyNonexpansive.isFirmlyNonexpansive_tfae_relaxation`,
  `PaperLib.StronglyNonexpansive.isAveraged_half_mul_iff`,
  `PaperLib.StronglyNonexpansive.isAveraged_iff_norm_sub_sq_add_div_le`: relaxation and quadratic
  characterizations of firmly nonexpansive and $\alpha$-averaged operators.
- `PaperLib.StronglyNonexpansive.IsAveraged.comp`,
  `PaperLib.StronglyNonexpansive.IsAveraged.fixedPoints_comp`,
  `PaperLib.StronglyNonexpansive.finComp_zero`, `PaperLib.StronglyNonexpansive.finComp_succ_last`,
  `PaperLib.StronglyNonexpansive.isAveraged_finComp`,
  `PaperLib.StronglyNonexpansive.fixedPoints_finComp`,
  `PaperLib.StronglyNonexpansive.isRelaxedFNE_finComp`,
  `PaperLib.StronglyNonexpansive.fixedPoints_finComp_of_relaxedFNE`: closure of averaged and
  $\lambda$-relaxed firmly nonexpansive maps under finite composition and exact common fixed-point
  characterization.
- `PaperLib.StronglyNonexpansive.IsAveraged.isStronglyNonexpansive`,
  `PaperLib.StronglyNonexpansive.isStronglyNonexpansive_krasnoselskiiAvg_of_isFirmlyNonexpansive`:
  every averaged or $\lambda$-relaxed firmly nonexpansive ($\lambda \in (0, 2)$) operator is
  strongly nonexpansive.
- `PaperLib.StronglyNonexpansive.isStronglyNonexpansive_half_smul_id`,
  `PaperLib.StronglyNonexpansive.not_satisfiesConditionS_neg_id`,
  `PaperLib.StronglyNonexpansive.not_isStronglyNonexpansive_neg_id`,
  `PaperLib.StronglyNonexpansive.exists_nontrivial_isStronglyNonexpansive`,
  `PaperLib.StronglyNonexpansive.exists_nontrivial_lipschitzWith_one_not_isStronglyNonexpansive`:
  nontrivial witnesses separating nonexpansive operators from strongly nonexpansive operators.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, Cham, 2017. DOI: 10.1007/978-3-319-48311-5.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  1990. DOI: 10.1017/cbo9780511526152.
- P. L. Combettes, *Solving monotone inclusions via compositions of nonexpansive averaged
  operators*, Optimization, 2004. DOI: 10.1080/02331930412331327157.
- P. L. Combettes and I. Yamada, *Compositions and convex combinations of averaged nonexpansive
  operators*, Journal of Mathematical Analysis and Applications, 2014.
  DOI: 10.1016/j.jmaa.2014.11.044.
- S. Reich and I. Shafrir, *The asymptotic behavior of firmly nonexpansive mappings*, Proceedings
  of the American Mathematical Society 101 (1987), no. 2, 246–250.
  DOI: 10.1090/s0002-9939-1987-0902536-7.
- D. Ariza-Ruiz, G. López-Acedo, and A. Nicolae, *The Asymptotic Behavior of the Composition of
  Firmly Nonexpansive Mappings*, Journal of Optimization Theory and Applications 167 (2015),
  no. 2, 409–429. DOI: 10.1007/s10957-015-0710-3.
* Kay Barshad, Aviv Gibali, Simeon Reich, *Unrestricted Douglas-Rachford algorithms for solving
  convex feasibility problems in Hilbert space*, arXiv:2204.00275 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.StronglyNonexpansive

open Filter Topology Bornology
open scoped InnerProductSpace

/-! ### Condition (S) and Strongly Nonexpansive Operators -/

section ConditionS

variable {E : Type*} [SeminormedAddCommGroup E]

/-- An operator $T : E \to E$ satisfies *Condition $(S)$* if for every pair of sequences
$(x_n), (y_n)$ in $E$ with bounded differences $(x_n - y_n)$ and $\|x_n - y_n\| - \|T x_n - T y_n\|
\to 0$, one has $(x_n - y_n) - (T x_n - T y_n) \to 0$. -/
@[expose] def SatisfiesConditionS (T : E → E) : Prop :=
  ∀ x y : ℕ → E,
    IsBounded (Set.range fun n ↦ x n - y n) →
    Tendsto (fun n ↦ ‖x n - y n‖ - ‖T (x n) - T (y n)‖) atTop (𝓝 0) →
    Tendsto (fun n ↦ (x n - y n) - (T (x n) - T (y n))) atTop (𝓝 0)

/-- Definitional equality for `SatisfiesConditionS`. -/
theorem satisfiesConditionS_def (T : E → E) :
    SatisfiesConditionS T =
      (∀ x y : ℕ → E,
        IsBounded (Set.range fun n ↦ x n - y n) →
        Tendsto (fun n ↦ ‖x n - y n‖ - ‖T (x n) - T (y n)‖) atTop (𝓝 0) →
        Tendsto (fun n ↦ (x n - y n) - (T (x n) - T (y n))) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `SatisfiesConditionS`. -/
@[grind =]
theorem satisfiesConditionS_iff {T : E → E} :
    SatisfiesConditionS T ↔
      ∀ x y : ℕ → E,
        IsBounded (Set.range fun n ↦ x n - y n) →
        Tendsto (fun n ↦ ‖x n - y n‖ - ‖T (x n) - T (y n)‖) atTop (𝓝 0) →
        Tendsto (fun n ↦ (x n - y n) - (T (x n) - T (y n))) atTop (𝓝 0) :=
  Iff.rfl

/-- An operator $T : E \to E$ is *strongly nonexpansive* if it is $1$-Lipschitz (nonexpansive)
and satisfies Condition $(S)$. -/
@[expose] def IsStronglyNonexpansive (T : E → E) : Prop :=
  LipschitzWith 1 T ∧ SatisfiesConditionS T

/-- Definitional equality for `IsStronglyNonexpansive`. -/
theorem isStronglyNonexpansive_def (T : E → E) :
    IsStronglyNonexpansive T = (LipschitzWith 1 T ∧ SatisfiesConditionS T) :=
  rfl

/-- Characterization of `IsStronglyNonexpansive`. -/
@[grind =]
theorem isStronglyNonexpansive_iff {T : E → E} :
    IsStronglyNonexpansive T ↔ LipschitzWith 1 T ∧ SatisfiesConditionS T :=
  Iff.rfl

/-- Every strongly nonexpansive operator is $1$-Lipschitz (nonexpansive). -/
theorem IsStronglyNonexpansive.lipschitzWith_one {T : E → E} (hT : IsStronglyNonexpansive T) :
    LipschitzWith 1 T :=
  hT.1

/-- Every strongly nonexpansive operator satisfies Condition $(S)$. -/
theorem IsStronglyNonexpansive.satisfiesConditionS {T : E → E} (hT : IsStronglyNonexpansive T) :
    SatisfiesConditionS T :=
  hT.2

/-- The identity operator satisfies Condition $(S)$. -/
theorem satisfiesConditionS_id : SatisfiesConditionS (id : E → E) := by
  intro x y _ _
  simp only [id_eq, sub_self]
  exact tendsto_const_nhds

/-- The identity operator is strongly nonexpansive. -/
theorem isStronglyNonexpansive_id : IsStronglyNonexpansive (id : E → E) :=
  ⟨LipschitzWith.id, satisfiesConditionS_id⟩

/-- Translation conjugation preserves `LipschitzWith 1`. -/
theorem lipschitzWith_one_comp_shift {T : E → E} (hT : LipschitzWith 1 T) (z : E) :
    LipschitzWith 1 (fun y ↦ T (y + z) - z) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : (T (u + z) - z) - (T (v + z) - z) = T (u + z) - T (v + z) := by abel
  have hadd : (u + z) - (v + z) = u - v := by abel
  rw [hsub]
  simpa only [dist_eq_norm, hadd, NNReal.coe_one, one_mul] using hT.dist_le_mul (u + z) (v + z)

/-- Translation conjugation preserves Condition $(S)$. -/
theorem satisfiesConditionS_comp_shift {T : E → E} (hT : SatisfiesConditionS T) (z : E) :
    SatisfiesConditionS (fun y ↦ T (y + z) - z) := by
  intro x y hbdd hdiff
  have hdiff' :
      Tendsto (fun n ↦ ‖(x n + z) - (y n + z)‖ - ‖T (x n + z) - T (y n + z)‖) atTop (𝓝 0) := by
    refine hdiff.congr fun n ↦ ?_
    have h1 : (x n + z) - (y n + z) = x n - y n := by abel
    have h2 : (T (x n + z) - z) - (T (y n + z) - z) = T (x n + z) - T (y n + z) := by abel
    rw [h1, h2]
  have hbdd' : IsBounded (Set.range fun n ↦ (x n + z) - (y n + z)) := by
    refine hbdd.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n, (add_sub_add_right_eq_sub _ _ _).symm⟩
  have hcs := hT (fun n ↦ x n + z) (fun n ↦ y n + z) hbdd' hdiff'
  refine hcs.congr fun n ↦ ?_
  dsimp only
  abel

/-- Translation conjugation preserves strong nonexpansiveness. -/
theorem IsStronglyNonexpansive.comp_shift {T : E → E} (hT : IsStronglyNonexpansive T) (z : E) :
    IsStronglyNonexpansive (fun y ↦ T (y + z) - z) :=
  ⟨lipschitzWith_one_comp_shift hT.lipschitzWith_one z,
    satisfiesConditionS_comp_shift hT.satisfiesConditionS z⟩

/-- Finite ordered composition $T_{n-1} \circ \dots \circ T_0$ of operators indexed by `Fin n`. -/
@[expose] def finComp {X : Type*} : ∀ n : ℕ, (Fin n → X → X) → X → X
  | 0, _ => id
  | n + 1, T => T (Fin.last n) ∘ finComp n (fun i ↦ T i.castSucc)

/-- Empty composition is the identity map. -/
@[simp, grind =]
theorem finComp_zero {X : Type*} (T : Fin 0 → X → X) : finComp 0 T = id := rfl

/-- Recursive step for `finComp` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem finComp_succ_last {X : Type*} (n : ℕ) (T : Fin (n + 1) → X → X) :
    finComp (n + 1) T = T (Fin.last n) ∘ finComp n (fun i ↦ T i.castSucc) := rfl

/-- Pointwise evaluation of `finComp` on `Fin 1`. -/
@[simp]
theorem finComp_one {X : Type*} (T : Fin 1 → X → X) (x : X) :
    finComp 1 T x = T 0 x := rfl

/-- Common fixed points of a finite family are fixed by `finComp`. -/
theorem iInter_fixedPoints_subset_fixedPoints_finComp {X : Type*} (n : ℕ) (T : Fin n → X → X) :
    (⋂ i : Fin n, Function.fixedPoints (T i)) ⊆ Function.fixedPoints (finComp n T) := by
  induction n with
  | zero =>
    intro x _
    rfl
  | succ n ih =>
    intro x hx
    rw [Set.mem_iInter] at hx
    have hx_prev : x ∈ ⋂ i : Fin n, Function.fixedPoints (T i.castSucc) :=
      Set.mem_iInter.mpr fun i ↦ hx i.castSucc
    have hprev := ih (fun i ↦ T i.castSucc) hx_prev
    change T (Fin.last n) (finComp n (fun i ↦ T i.castSucc) x) = x
    rw [hprev.eq, (hx (Fin.last n)).eq]

/-- Finite composition of $1$-Lipschitz operators is $1$-Lipschitz. -/
theorem lipschitzWith_one_finComp (n : ℕ) (T : Fin n → E → E)
    (hT : ∀ i : Fin n, LipschitzWith 1 (T i)) :
    LipschitzWith 1 (finComp n T) := by
  induction n with
  | zero =>
    simpa using LipschitzWith.id
  | succ n ih =>
    have ih' := ih (fun i ↦ T i.castSucc) (fun i ↦ hT i.castSucc)
    simpa only [finComp_succ_last, mul_one] using (hT (Fin.last n)).comp ih'

end ConditionS

section AsymptoticRegularity

variable {E : Type*} [NormedAddCommGroup E]

/-- A strongly nonexpansive operator with a fixed point is asymptotically regular on `Set.univ`. -/
theorem IsStronglyNonexpansive.isAsymptoticallyRegularOn {T : E → E}
    (hT : IsStronglyNonexpansive T) (hfix : (Function.fixedPoints T).Nonempty) :
    IsAsymptoticallyRegularOn Set.univ T := by
  obtain ⟨z, hz⟩ := hfix
  intro x _
  let a : ℕ → ℝ := fun n ↦ ‖T^[n] x - z‖
  have hanti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [a]
    rw [Function.iterate_succ_apply']
    have hd := hT.lipschitzWith_one.dist_le_mul (T^[n] x) z
    rw [hz.eq, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hd
    exact hd
  have hbdd_a : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have htend_a : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf hanti hbdd_a
  have hdiff : Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using htend_a.sub (htend_a.comp (tendsto_add_atTop_nat 1))
  have hdiff' : Tendsto (fun n ↦ ‖T^[n] x - z‖ - ‖T (T^[n] x) - T z‖) atTop (𝓝 0) := by
    refine hdiff.congr fun n ↦ ?_
    simp only [a, Function.iterate_succ_apply', hz.eq]
  have hbdd_diff : IsBounded (Set.range fun n ↦ T^[n] x - z) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖x - z‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hanti (Nat.zero_le n)
  have hres := hT.satisfiesConditionS (fun n ↦ T^[n] x) (fun _ ↦ z) hbdd_diff hdiff'
  have hres' : Tendsto (fun n ↦ T^[n] x - T^[n + 1] x) atTop (𝓝 0) := by
    refine hres.congr fun n ↦ ?_
    rw [hz.eq, Function.iterate_succ_apply']
    abel
  simpa only [norm_sub_rev] using (tendsto_zero_iff_norm_tendsto_zero.mp hres')

private lemma norm_le_of_sq_le_sq_inner {u v : E} (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] at habs

end AsymptoticRegularity

/-! ### Relaxation, Quadratic, and Composition Theory for Averaged Operators -/

section AveragedAndFirmlyNonexpansive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Three-way characterization of firmly nonexpansive operators**: for $T : E \to E$ on a real
inner product space, firm nonexpansiveness, $1$-Lipschitz continuity of all $\lambda$-relaxations
$T_\lambda$ for $\lambda \in [0, 2]$, and representation $T = \frac{1}{2}(\mathrm{Id} + N)$ with
a $1$-Lipschitz operator $N$ are equivalent. -/
theorem isFirmlyNonexpansive_tfae_relaxation (T : E → E) :
    List.TFAE [
      IsFirmlyNonexpansive T,
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, LipschitzWith 1 (krasnoselskiiAvg lam T),
      ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 / 2 : ℝ) • (x + N x)
    ] := by
  have h12 : IsFirmlyNonexpansive T →
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, LipschitzWith 1 (krasnoselskiiAvg lam T) := by
    intro hT lam hlam
    have hN : LipschitzWith 1 (fun x ↦ (2 : ℝ) • T x - x) :=
      isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp hT
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, krasnoselskiiAvg_sub_krasnoselskiiAvg]
    have hrepr : (1 - lam) • (x - y) + lam • (T x - T y) =
        (1 - lam / 2) • (x - y) + (lam / 2) • (((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)) := by
      have hsub : ((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y) = (2 : ℝ) • (T x - T y) - (x - y) := by
        rw [smul_sub]; abel
      rw [hsub]
      module
    rw [hrepr]
    have ht0 : 0 ≤ lam / 2 := by linarith [hlam.1]
    have ht1 : lam / 2 ≤ 1 := by linarith [hlam.2]
    have hNxy : ‖((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using hN.dist_le_mul x y
    calc ‖(1 - lam / 2) • (x - y) + (lam / 2) • (((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y))‖
        ≤ ‖(1 - lam / 2) • (x - y)‖ +
            ‖(lam / 2) • (((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y))‖ := norm_add_le _ _
      _ = (1 - lam / 2) * ‖x - y‖ +
            (lam / 2) * ‖((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith),
            norm_smul, Real.norm_of_nonneg ht0]
      _ ≤ (1 - lam / 2) * ‖x - y‖ + (lam / 2) * ‖x - y‖ := by gcongr
      _ = ‖x - y‖ := by ring
  have h23 : (∀ lam ∈ Set.Icc (0 : ℝ) 2, LipschitzWith 1 (krasnoselskiiAvg lam T)) →
      ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 / 2 : ℝ) • (x + N x) := by
    intro h
    refine ⟨krasnoselskiiAvg 2 T, h 2 (by norm_num), fun x ↦ ?_⟩
    rw [krasnoselskiiAvg_apply]
    module
  have h31 : (∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 / 2 : ℝ) • (x + N x)) →
      IsFirmlyNonexpansive T := by
    rintro ⟨N, hN, hTN⟩
    rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
    have heq : (fun x ↦ (2 : ℝ) • T x - x) = N := by
      ext x
      rw [hTN x]
      module
    rwa [heq]
  exact List.tfae_of_forall (b := IsFirmlyNonexpansive T) fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun h ↦ h31 (h23 h), h12⟩
    · exact ⟨h31, fun h ↦ h23 (h12 h)⟩

/-- For $\lambda \in (0, 2)$, an operator $T : E \to E$ is $(\lambda / 2)$-averaged if and only
if $T$ is a $\lambda$-relaxation of a firmly nonexpansive operator. -/
theorem isAveraged_half_mul_iff {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) (T : E → E) :
    IsAveraged (lam / 2) T ↔ ∃ U : E → E, IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U := by
  rw [isAveraged_iff]
  constructor
  · rintro ⟨-, N, hN, hTN⟩
    let U : E → E := fun x ↦ (1 / 2 : ℝ) • (x + N x)
    have hU : IsFirmlyNonexpansive U := by
      rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
      have heq : (fun x ↦ (2 : ℝ) • U x - x) = N := by
        ext x
        dsimp only [U]
        module
      rwa [heq]
    refine ⟨U, hU, ?_⟩
    ext x
    rw [hTN x, krasnoselskiiAvg_apply]
    dsimp only [U]
    module
  · rintro ⟨U, hU, rfl⟩
    have hN : LipschitzWith 1 (fun x ↦ (2 : ℝ) • U x - x) :=
      isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp hU
    refine ⟨⟨by linarith [hlam.1], by linarith [hlam.2]⟩, _, hN, fun x ↦ ?_⟩
    rw [krasnoselskiiAvg_apply]
    module

/-- Quadratic characterization of $\alpha$-averaged operators for $\alpha \in (0, 1)$:
$T$ is $\alpha$-averaged if and only if
$\|T x - T y\|^2 + \frac{1 - \alpha}{\alpha} \|(x - T x) - (y - T y)\|^2 \le \|x - y\|^2$
for all $x, y \in E$. -/
theorem isAveraged_iff_norm_sub_sq_add_div_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (T : E → E) :
    IsAveraged α T ↔
      ∀ x y : E, ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  refine ⟨fun hT ↦ hT.norm_sub_sq_add_div_le, fun hq ↦ ?_⟩
  rw [isAveraged_iff]
  let N : E → E := fun x ↦ (1 - α⁻¹) • x + α⁻¹ • T x
  have hα0 : α ≠ 0 := hα.1.ne'
  refine ⟨hα, N, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine norm_le_of_sq_le_sq_inner ?_
    let u : E := x - y
    let d : E := (x - T x) - (y - T y)
    have hTd : T x - T y = u - d := by dsimp [u, d]; abel
    have hNd : N x - N y = u - α⁻¹ • d := by
      dsimp [N, u, d]
      rw [sub_smul, one_smul, sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
      abel
    have h1 : ‖T x - T y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, d⟫_ℝ + ‖d‖ ^ 2 := by
      rw [hTd, norm_sub_sq_real]
    have h2 : ‖N x - N y‖ ^ 2 = ‖u‖ ^ 2 - 2 * α⁻¹ * ⟪u, d⟫_ℝ + α⁻¹ ^ 2 * ‖d‖ ^ 2 := by
      rw [hNd, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hα.1.le), mul_pow]
      ring
    have hid : α * (‖N x - N y‖ ^ 2 - ‖x - y‖ ^ 2) =
        ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 - ‖x - y‖ ^ 2 := by
      change α * (‖N x - N y‖ ^ 2 - ‖u‖ ^ 2) = ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖d‖ ^ 2 - ‖u‖ ^ 2
      rw [h1, h2]
      field_simp [hα0]
      ring
    have hle0 : α * (‖N x - N y‖ ^ 2 - ‖x - y‖ ^ 2) ≤ 0 := by
      rw [hid]
      linarith [hq x y]
    have hdiff0 : ‖N x - N y‖ ^ 2 - ‖x - y‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle0 hα.1
    linarith
  · dsimp [N]
    rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ hα0]
    module

/-- Composition of two averaged operators is averaged: if $T_1$ is $\alpha_1$-averaged and $T_2$
is $\alpha_2$-averaged, then $T_2 \circ T_1$ is $\alpha$-averaged with
$\alpha = \frac{\alpha_1 + \alpha_2 - 2\alpha_1 \alpha_2}{1 - \alpha_1 \alpha_2} \in (0, 1)$. -/
theorem IsAveraged.comp {α₁ α₂ : ℝ} {T₁ T₂ : E → E}
    (hT₂ : IsAveraged α₂ T₂) (hT₁ : IsAveraged α₁ T₁) :
    IsAveraged ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) (T₂ ∘ T₁) := by
  have hα₁ := hT₁.1
  have hα₂ := hT₂.1
  set c₁ : ℝ := (1 - α₁) / α₁
  set c₂ : ℝ := (1 - α₂) / α₂
  have hc₁ : 0 < c₁ := div_pos (sub_pos.mpr hα₁.2) hα₁.1
  have hc₂ : 0 < c₂ := div_pos (sub_pos.mpr hα₂.2) hα₂.1
  set c : ℝ := c₁ * c₂ / (c₁ + c₂)
  have hden1 : 1 - α₁ * α₂ > 0 := by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2]
  have hnum_pos : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2]
  have hnum_lt : α₁ + α₂ - 2 * α₁ * α₂ < 1 - α₁ * α₂ := by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2]
  set α : ℝ := (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hnum_pos hden1, (div_lt_one hden1).mpr hnum_lt⟩
  have hratio : (1 - α) / α = c := by
    dsimp only [α, c, c₁, c₂]
    field_simp [hα₁.1.ne', hα₂.1.ne', hden1.ne', hnum_pos.ne']
    ring
  rw [isAveraged_iff_norm_sub_sq_add_div_le hα]
  intro x y
  rw [hratio]
  set u : E := T₁ x - T₁ y
  set d₁ : E := (x - T₁ x) - (y - T₁ y)
  set v : E := T₂ (T₁ x) - T₂ (T₁ y)
  set d₂ : E := (T₁ x - T₂ (T₁ x)) - (T₁ y - T₂ (T₁ y))
  have hd_sum : d₁ + d₂ = (x - (T₂ ∘ T₁) x) - (y - (T₂ ∘ T₁) y) := by
    dsimp [d₁, d₂]
    abel
  have hq₁ : ‖u‖ ^ 2 + c₁ * ‖d₁‖ ^ 2 ≤ ‖x - y‖ ^ 2 := hT₁.norm_sub_sq_add_div_le x y
  have hq₂ : ‖v‖ ^ 2 + c₂ * ‖d₂‖ ^ 2 ≤ ‖u‖ ^ 2 := hT₂.norm_sub_sq_add_div_le (T₁ x) (T₁ y)
  have hcs : c * ‖d₁ + d₂‖ ^ 2 ≤ c₁ * ‖d₁‖ ^ 2 + c₂ * ‖d₂‖ ^ 2 := by
    have hdiff_sq : 0 ≤ ‖c₁ • d₁ - c₂ • d₂‖ ^ 2 := sq_nonneg _
    have hexp : ‖c₁ • d₁ - c₂ • d₂‖ ^ 2 =
        c₁ ^ 2 * ‖d₁‖ ^ 2 - 2 * c₁ * c₂ * ⟪d₁, d₂⟫_ℝ + c₂ ^ 2 * ‖d₂‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hc₁.le,
        Real.norm_of_nonneg hc₂.le, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hsum_sq : ‖d₁ + d₂‖ ^ 2 = ‖d₁‖ ^ 2 + 2 * ⟪d₁, d₂⟫_ℝ + ‖d₂‖ ^ 2 := norm_add_sq_real d₁ d₂
    have halg : (c₁ + c₂) * (c₁ * ‖d₁‖ ^ 2 + c₂ * ‖d₂‖ ^ 2) - c₁ * c₂ * ‖d₁ + d₂‖ ^ 2 =
        ‖c₁ • d₁ - c₂ • d₂‖ ^ 2 := by
      rw [hexp, hsum_sq]
      ring
    have hc12 : 0 < c₁ + c₂ := add_pos hc₁ hc₂
    dsimp only [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc12]
    linarith
  rw [← hd_sum]
  change ‖v‖ ^ 2 + c * ‖d₁ + d₂‖ ^ 2 ≤ ‖x - y‖ ^ 2
  linarith

/-- If $T_1, T_2$ are averaged and share a fixed point, then $\mathrm{Fix}(T_2 \circ T_1) =
\mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2)$. -/
theorem IsAveraged.fixedPoints_comp {α₁ α₂ : ℝ} {T₁ T₂ : E → E}
    (hT₂ : IsAveraged α₂ T₂) (hT₁ : IsAveraged α₁ T₁)
    (hne : (Function.fixedPoints T₁ ∩ Function.fixedPoints T₂).Nonempty) :
    Function.fixedPoints (T₂ ∘ T₁) = Function.fixedPoints T₁ ∩ Function.fixedPoints T₂ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  · obtain ⟨z, hz₁, hz₂⟩ := hne
    have hq₁ := hT₁.norm_sub_sq_add_div_le x z
    have hq₂ := hT₂.norm_sub_sq_add_div_le (T₁ x) z
    have hfix_comp : T₂ (T₁ x) = x := hx
    rw [hz₁.eq, sub_self, sub_zero] at hq₁
    rw [hz₂.eq, sub_self, sub_zero, hfix_comp] at hq₂
    have hc₁ : 0 < (1 - α₁) / α₁ := div_pos (sub_pos.mpr hT₁.1.2) hT₁.1.1
    have hc₂ : 0 ≤ (1 - α₂) / α₂ := div_nonneg (sub_nonneg.mpr hT₂.1.2.le) hT₂.1.1.le
    have hc₂_nonneg : 0 ≤ (1 - α₂) / α₂ * ‖T₁ x - x‖ ^ 2 := mul_nonneg hc₂ (sq_nonneg _)
    have hc₁_le : (1 - α₁) / α₁ * ‖x - T₁ x‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖x - T₁ x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hc₁_le hc₁
    have hT₁x : T₁ x = x :=
      (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x - T₁ x)]))).symm
    have hT₂x : T₂ x = x := by
      change T₂ (T₁ x) = x at hfix_comp
      rwa [hT₁x] at hfix_comp
    exact ⟨hT₁x, hT₂x⟩
  · change T₂ (T₁ x) = x
    rw [hx₁.eq, hx₂.eq]

/-- Finite composition of $n \ge 1$ averaged operators is $\alpha$-averaged for some
$\alpha \in (0, 1)$. -/
theorem isAveraged_finComp {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) (T : Fin n → E → E)
    (hT : ∀ i : Fin n, IsAveraged (α i) (T i)) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, IsAveraged a (finComp n T) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨α 0, (hT 0).1, ?_⟩
      have heq : finComp 1 T = T 0 := by ext x; simp
      rw [heq]
      exact hT 0
    | succ m =>
      obtain ⟨_, _, hprev⟩ := ih (Nat.succ_pos m)
        (fun i ↦ α i.castSucc) (fun i ↦ T i.castSucc) (fun i ↦ hT i.castSucc)
      have hcomp := IsAveraged.comp (hT (Fin.last (m + 1))) hprev
      exact ⟨_, hcomp.1, hcomp⟩

/-- If $n \ge 1$, each $T_i$ is $\alpha_i$-averaged, and $\bigcap_{i} \mathrm{Fix}(T_i) \ne
\emptyset$, then $\mathrm{Fix}(T_{n-1} \circ \dots \circ T_0) = \bigcap_{i} \mathrm{Fix}(T_i)$. -/
theorem fixedPoints_finComp {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) (T : Fin n → E → E)
    (hT : ∀ i : Fin n, IsAveraged (α i) (T i))
    (hne : (⋂ i : Fin n, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (finComp n T) = ⋂ i : Fin n, Function.fixedPoints (T i) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    cases n with
    | zero =>
      ext x
      simp only [finComp_succ_last, finComp_zero, Function.comp_id, Set.mem_iInter]
      exact ⟨fun hx i ↦ Fin.fin_one_eq_zero i ▸ hx, fun hx ↦ hx 0⟩
    | succ m =>
      have hne_prev : (⋂ i : Fin (m + 1), Function.fixedPoints (T i.castSucc)).Nonempty := by
        obtain ⟨z, hz⟩ := hne
        exact ⟨z, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hz i.castSucc⟩
      have hih := ih (Nat.succ_pos m) (fun i ↦ α i.castSucc) (fun i ↦ T i.castSucc)
        (fun i ↦ hT i.castSucc) hne_prev
      obtain ⟨a, _, hprev_avg⟩ :=
        isAveraged_finComp (Nat.succ_pos m) (fun i ↦ α i.castSucc) (fun i ↦ T i.castSucc)
          fun i ↦ hT i.castSucc
      have hne_pair :
          (Function.fixedPoints (finComp (m + 1) (fun i ↦ T i.castSucc)) ∩
            Function.fixedPoints (T (Fin.last (m + 1)))).Nonempty := by
        obtain ⟨z, hz⟩ := hne
        rw [Set.mem_iInter] at hz
        exact ⟨z, iInter_fixedPoints_subset_fixedPoints_finComp _ _
          (Set.mem_iInter.mpr fun i ↦ hz i.castSucc), hz (Fin.last (m + 1))⟩
      rw [finComp_succ_last,
        IsAveraged.fixedPoints_comp (hT (Fin.last (m + 1))) hprev_avg hne_pair, hih]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      refine ⟨fun ⟨hx1, hx2⟩ i ↦ ?_, fun hx ↦ ⟨fun i ↦ hx i.castSucc, hx (Fin.last (m + 1))⟩⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact hx2
      · exact hx1 j

/-- Finite composition of $n \ge 1$ operators that are $\lambda_i$-relaxed firmly nonexpansive
($\lambda_i \in (0, 2)$) is $\lambda$-relaxed firmly nonexpansive for some $\lambda \in (0, 2)$. -/
theorem isRelaxedFNE_finComp {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (hlam : ∀ i : Fin n, lam i ∈ Set.Ioo (0 : ℝ) 2) (T : Fin n → E → E)
    (hT : ∀ i : Fin n, ∃ U : E → E, IsFirmlyNonexpansive U ∧ T i = krasnoselskiiAvg (lam i) U) :
    ∃ l ∈ Set.Ioo (0 : ℝ) 2, ∃ U : E → E,
      IsFirmlyNonexpansive U ∧ finComp n T = krasnoselskiiAvg l U := by
  have havg : ∀ i : Fin n, IsAveraged (lam i / 2) (T i) := fun i ↦
    (isAveraged_half_mul_iff (hlam i) (T i)).mpr (hT i)
  obtain ⟨a, ha, hcomp_avg⟩ := isAveraged_finComp hn (fun i ↦ lam i / 2) T havg
  have h2a : 2 * a ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have heq : 2 * a / 2 = a := by ring
  obtain ⟨U, hU, hfin⟩ :=
    (isAveraged_half_mul_iff h2a (finComp n T)).mp (by simpa [heq] using hcomp_avg)
  exact ⟨2 * a, h2a, U, hU, hfin⟩

/-- If $n \ge 1$, each $T_i$ is $\lambda_i$-relaxed firmly nonexpansive ($\lambda_i \in (0, 2)$),
and $\bigcap_i \mathrm{Fix}(T_i) \ne \emptyset$, then $\mathrm{Fix}(T_{n-1} \circ \dots \circ T_0) =
\bigcap_i \mathrm{Fix}(T_i)$. -/
theorem fixedPoints_finComp_of_relaxedFNE {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (hlam : ∀ i : Fin n, lam i ∈ Set.Ioo (0 : ℝ) 2) (T : Fin n → E → E)
    (hT : ∀ i : Fin n, ∃ U : E → E, IsFirmlyNonexpansive U ∧ T i = krasnoselskiiAvg (lam i) U)
    (hne : (⋂ i : Fin n, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (finComp n T) = ⋂ i : Fin n, Function.fixedPoints (T i) :=
  fixedPoints_finComp hn (fun i ↦ lam i / 2) T
    (fun i ↦ (isAveraged_half_mul_iff (hlam i) (T i)).mpr (hT i)) hne

/-- Every $\alpha$-averaged operator on a real inner product space is strongly nonexpansive. -/
theorem IsAveraged.isStronglyNonexpansive {α : ℝ} {T : E → E} (hT : IsAveraged α T) :
    IsStronglyNonexpansive T := by
  refine ⟨hT.lipschitzWith_one, fun x y hbdd hdiff ↦ ?_⟩
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (norm_nonneg (x 0 - y 0)).trans (hM _ (Set.mem_range_self 0))
  set c : ℝ := (1 - α) / α
  have hc : 0 < c := div_pos (sub_pos.mpr hT.1.2) hT.1.1
  have hbound : ∀ n : ℕ, c * ‖(x n - y n) - (T (x n) - T (y n))‖ ^ 2 ≤
      2 * M * ‖‖x n - y n‖ - ‖T (x n) - T (y n)‖‖ := fun n ↦ by
    have hq := hT.norm_sub_sq_add_div_le (x n) (y n)
    have hsub : (x n - T (x n)) - (y n - T (y n)) = (x n - y n) - (T (x n) - T (y n)) := by abel
    have hxn : ‖x n - y n‖ ≤ M := hM _ (Set.mem_range_self n)
    have hTxn : ‖T (x n) - T (y n)‖ ≤ ‖x n - y n‖ := by
      simpa [dist_eq_norm] using hT.lipschitzWith_one.dist_le_mul (x n) (y n)
    have hsum : ‖x n - y n‖ + ‖T (x n) - T (y n)‖ ≤ 2 * M := by linarith
    have hdiff_le : ‖x n - y n‖ - ‖T (x n) - T (y n)‖ ≤ ‖‖x n - y n‖ - ‖T (x n) - T (y n)‖‖ :=
      le_abs_self _
    have hprod : (‖x n - y n‖ + ‖T (x n) - T (y n)‖) * (‖x n - y n‖ - ‖T (x n) - T (y n)‖) ≤
        2 * M * ‖‖x n - y n‖ - ‖T (x n) - T (y n)‖‖ :=
      mul_le_mul hsum hdiff_le (sub_nonneg.mpr hTxn) (by positivity)
    rw [← hsub]
    calc c * ‖(x n - T (x n)) - (y n - T (y n))‖ ^ 2
        ≤ ‖x n - y n‖ ^ 2 - ‖T (x n) - T (y n)‖ ^ 2 := by linarith
      _ = (‖x n - y n‖ + ‖T (x n) - T (y n)‖) * (‖x n - y n‖ - ‖T (x n) - T (y n)‖) := by ring
      _ ≤ 2 * M * ‖‖x n - y n‖ - ‖T (x n) - T (y n)‖‖ := hprod
  have hnorm_diff : Tendsto (fun n ↦ ‖‖x n - y n‖ - ‖T (x n) - T (y n)‖‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hdiff
  have hrhs : Tendsto (fun n ↦ 2 * M * ‖‖x n - y n‖ - ‖T (x n) - T (y n)‖‖) atTop (𝓝 0) := by
    simpa using hnorm_diff.const_mul (2 * M)
  have hcsq : Tendsto (fun n ↦ c * ‖(x n - y n) - (T (x n) - T (y n))‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ mul_nonneg hc.le (sq_nonneg _)) hbound hrhs
  have hsq : Tendsto (fun n ↦ ‖(x n - y n) - (T (x n) - T (y n))‖ ^ 2) atTop (𝓝 0) := by
    have hmul := hcsq.const_mul c⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [inv_mul_cancel_left₀ hc.ne']
  have hnorm : Tendsto (fun n ↦ ‖(x n - y n) - (T (x n) - T (y n))‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hs
    exact hs.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Every $\lambda$-relaxation ($\lambda \in (0, 2)$) of a firmly nonexpansive operator is
strongly nonexpansive. -/
theorem isStronglyNonexpansive_krasnoselskiiAvg_of_isFirmlyNonexpansive {T : E → E}
    (hT : IsFirmlyNonexpansive T) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) :
    IsStronglyNonexpansive (krasnoselskiiAvg lam T) :=
  IsAveraged.isStronglyNonexpansive
    ((isAveraged_half_mul_iff hlam (krasnoselskiiAvg lam T)).mpr ⟨T, hT, rfl⟩)

end AveragedAndFirmlyNonexpansive

/-! ### Nontrivial Separation Witnesses -/

section SeparationWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The half-identity scaling $x \mapsto \frac{1}{2} x$ is strongly nonexpansive on any real inner
product space. -/
theorem isStronglyNonexpansive_half_smul_id :
    IsStronglyNonexpansive (fun x : E ↦ (1 / 2 : ℝ) • x) :=
  IsAveraged.isStronglyNonexpansive
    (isFirmlyNonexpansive_iff_isAveraged_one_half.mp isFirmlyNonexpansive_half_smul_id)

/-- On any nontrivial real inner product space, the reflection $x \mapsto -x$ fails Condition
$(S)$. -/
theorem not_satisfiesConditionS_neg_id [Nontrivial E] :
    ¬ SatisfiesConditionS (fun x : E ↦ -x) := by
  intro hs
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hbdd : IsBounded (Set.range fun _ : ℕ ↦ v - (0 : E)) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨‖v‖, by rintro _ ⟨_, rfl⟩; simp⟩
  have hdiff : Tendsto (fun _ : ℕ ↦ ‖v - (0 : E)‖ - ‖-v - -(0 : E)‖) atTop (𝓝 0) := by
    simp only [sub_zero, neg_zero, norm_neg, sub_self]
    exact tendsto_const_nhds
  have htend := hs (fun _ ↦ v) (fun _ ↦ 0) hbdd hdiff
  simp only [sub_zero, neg_zero, sub_neg_eq_add] at htend
  have hzero : v + v = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul, hzero]
  exact hv ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- On any nontrivial real inner product space, the reflection $x \mapsto -x$ is not strongly
nonexpansive. -/
theorem not_isStronglyNonexpansive_neg_id [Nontrivial E] :
    ¬ IsStronglyNonexpansive (fun x : E ↦ -x) :=
  fun h ↦ not_satisfiesConditionS_neg_id h.satisfiesConditionS

/-- Every nontrivial real inner product space admits a strongly nonexpansive operator distinct from
both $0$ and $\mathrm{Id}$. -/
theorem exists_nontrivial_isStronglyNonexpansive [Nontrivial E] :
    ∃ T : E → E, IsStronglyNonexpansive T ∧ T ≠ 0 ∧ T ≠ id := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ (1 / 2 : ℝ) • x, isStronglyNonexpansive_half_smul_id, ?_, ?_⟩
  · intro h0
    have hv0 : (1 / 2 : ℝ) • v = 0 := congrFun h0 v
    exact hv ((smul_eq_zero.mp hv0).resolve_left (by norm_num))
  · intro hid
    have hvid : (1 / 2 : ℝ) • v = v := congrFun hid v
    have hsub : ((1 / 2 : ℝ) - 1) • v = 0 := by rw [sub_smul, one_smul, hvid, sub_self]
    exact hv ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

/-- Every nontrivial real inner product space admits a nonexpansive ($1$-Lipschitz) operator that is
not strongly nonexpansive. -/
theorem exists_nontrivial_lipschitzWith_one_not_isStronglyNonexpansive [Nontrivial E] :
    ∃ T : E → E, LipschitzWith 1 T ∧ ¬ IsStronglyNonexpansive T :=
  ⟨fun x ↦ -x, lipschitzWith_one_neg_id, not_isStronglyNonexpansive_neg_id⟩

end SeparationWitnesses

end PaperLib.StronglyNonexpansive
