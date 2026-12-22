module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lower Asymptotic Density, Progression Unions, and Dirichlet Sieve Density

Develops `ProbabilityTheory.lowerAsymptoticDensity`, bridges to `HasAsymptoticDensity`,
`Dynamics.upperNaturalDensity`, and closed-interval ratios `|(Set.Iic l ∩ S)| / l`, the Chinese
Remainder Theorem product density formula for finite unions of arithmetic progressions, divergence
of prime reciprocals in invertible residue classes modulo `q`, and density-1 sieve theorems.

## Main declarations

* Lower/upper density & bridges: `lowerAsymptoticDensity`, `lowerAsymptoticDensity_def`,
  `isBoundedUnder_{le,ge}_natInitialDensity`, `isCoboundedUnder_{le,ge}_natInitialDensity`,
  `upperNaturalDensity_eq_limsup_natInitialDensity`,
  `lowerAsymptoticDensity_{nonneg,le_one,mono,empty,univ,le_upperNaturalDensity,congr_symmDiff}`,
  `lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity`,
  `upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity`,
  `hasAsymptoticDensity_iff_lower_eq_upper`, `exists_hasAsymptoticDensity_iff_lower_eq_upper`,
  `hasAsymptoticDensity_{one_of_lower_eq_one,one_iff_lower_eq_one,zero_of_upper_eq_zero,
  zero_iff_upper_eq_zero,one_of_forall_lt,congr_symmDiff}`,
  `HasAsymptoticDensity.{lowerAsymptoticDensity_eq,upperNaturalDensity_eq,
  le_lowerAsymptoticDensity_of_subset,congr_symmDiff}`,
  `exists_lowerAsymptoticDensity_lt_upperNaturalDensity`.
* Closed-interval `[0, l]` bridges: `natInitialDensity_succ_eq_Iic_div`,
  `lowerAsymptoticDensity_eq_liminf_Iic_div`, `upperNaturalDensity_eq_limsup_Iic_div`,
  `hasAsymptoticDensity_iff_tendsto_Iic_div`.
* Progressions & CRT unions: `finite_symmDiff_range_mul_add_mod`,
  `hasAsymptoticDensity_range_mul_add`, `disjoint_range_mul_add_iff_natCast_ne`,
  `pairwise_disjoint_range_mul_add_iff_injective`, `pairwiseDisjoint_range_mul_add_iff_injOn`,
  `hasAsymptoticDensity_setOf_{natCast_mem,forall_natCast_mem,exists_natCast_mem}`,
  `exists_hasAsymptoticDensity_biUnion_range_mul_add`,
  `hasAsymptoticDensity_biUnion_range_mul_add_setAsymptoticDensity`,
  `setAsymptoticDensity_biUnion_range_mul_add_le_lower`,
  `hasAsymptoticDensity_biUnion_range_mul_add`,
  `hasAsymptoticDensity_biUnion_range_mul_add_of_pairwiseDisjoint`,
  `hasAsymptoticDensity_biUnion_range_mul_add_single`.
* Products, primes in AP, sieves & witnesses: `tendsto_prod_one_sub_nhds_zero_of_not_summable`,
  `exists_finset_prod_one_sub_lt_of_not_summable`,
  `not_summable_one_div_prime_{natCast_eq,ge_natCast_eq,modEq}`,
  `hasAsymptoticDensity_one_of_pairwise_coprime_{ranges,finset_residues,single_range}`,
  `hasAsymptoticDensity_one_of_forall_large_prime_{natCast_eq,modEq}`,
  `hasAsymptoticDensity_union_range_two_three`, `distinct_range_two_add_two_and_four`,
  `union_range_two_add_two_four_subset_pos`,
  `hasAsymptoticDensity_union_range_two_add_two_four`,
  `not_hasAsymptoticDensity_union_range_two_add_two_four_one`.

## References

* Melvyn B. Nathanson, *Curious convergent series of integers with missing digits*,
  arXiv:2006.13345 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Set
open scoped Topology symmDiff

/-! ### Part 1: Lower asymptotic density and bridges to `Dynamics.upperNaturalDensity` -/

section LowerDensity

/-- Lower asymptotic natural density $\underline{d}(S) = \liminf_{n \to \infty} D_S(n)$. -/
noncomputable def lowerAsymptoticDensity (S : Set ℕ) : ℝ :=
  Filter.liminf (natInitialDensity S) Filter.atTop

lemma lowerAsymptoticDensity_def (S : Set ℕ) :
    lowerAsymptoticDensity S = Filter.liminf (natInitialDensity S) Filter.atTop := rfl

/-- Upper-boundedness guard for `Filter.limsup` of `natInitialDensity S` on `ℝ`. -/
theorem isBoundedUnder_le_natInitialDensity (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (natInitialDensity S) :=
  Filter.isBoundedUnder_of ⟨1, natInitialDensity_le_one S⟩

/-- Coboundedness guard for `Filter.limsup` of `natInitialDensity S` on `ℝ`. -/
theorem isCoboundedUnder_le_natInitialDensity (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (natInitialDensity S) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (natInitialDensity_nonneg S)

/-- Lower-boundedness guard for `Filter.liminf` of `natInitialDensity S` on `ℝ`. -/
theorem isBoundedUnder_ge_natInitialDensity (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (natInitialDensity S) :=
  Filter.isBoundedUnder_of ⟨0, natInitialDensity_nonneg S⟩

/-- Coboundedness guard for `Filter.liminf` of `natInitialDensity S` on `ℝ`. -/
theorem isCoboundedUnder_ge_natInitialDensity (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (natInitialDensity S) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (natInitialDensity_le_one S)

/-- `Dynamics.upperNaturalDensity S` equals `Filter.limsup (natInitialDensity S) atTop`. -/
theorem upperNaturalDensity_eq_limsup_natInitialDensity (S : Set ℕ) :
    Dynamics.upperNaturalDensity S = Filter.limsup (natInitialDensity S) Filter.atTop := by
  rw [Dynamics.upperNaturalDensity_eq_limsup_prefixCard]
  congr 1; funext n
  rw [natInitialDensity_def, PaperLib.ProbabilityTheory.natInitialCount_eq_prefixCard]

/-- Lower asymptotic natural density is nonnegative: $0 \le \underline{d}(S)$. -/
theorem lowerAsymptoticDensity_nonneg (S : Set ℕ) : 0 ≤ lowerAsymptoticDensity S :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_natInitialDensity S)
    (Eventually.of_forall (natInitialDensity_nonneg S))

/-- Lower asymptotic natural density is at most $1$: $\underline{d}(S) \le 1$. -/
theorem lowerAsymptoticDensity_le_one (S : Set ℕ) : lowerAsymptoticDensity S ≤ 1 :=
  Filter.liminf_le_of_frequently_le (Frequently.of_forall (natInitialDensity_le_one S))
    (isBoundedUnder_ge_natInitialDensity S)

/-- Monotonicity of lower asymptotic density under set inclusion. -/
theorem lowerAsymptoticDensity_mono {S T : Set ℕ} (h : S ⊆ T) :
    lowerAsymptoticDensity S ≤ lowerAsymptoticDensity T :=
  Filter.liminf_le_liminf (Eventually.of_forall (natInitialDensity_mono_set h))
    (isBoundedUnder_ge_natInitialDensity S) (isCoboundedUnder_ge_natInitialDensity T)

/-- For every subset $S \subseteq \mathbb{N}$, $\underline{d}(S) \le \overline{d}(S)$. -/
theorem lowerAsymptoticDensity_le_upperNaturalDensity (S : Set ℕ) :
    lowerAsymptoticDensity S ≤ Dynamics.upperNaturalDensity S := by
  rw [lowerAsymptoticDensity_def, upperNaturalDensity_eq_limsup_natInitialDensity]
  exact Filter.liminf_le_limsup (isBoundedUnder_le_natInitialDensity S)
    (isBoundedUnder_ge_natInitialDensity S)

@[simp, grind =]
theorem lowerAsymptoticDensity_empty : lowerAsymptoticDensity ∅ = 0 :=
  (hasAsymptoticDensity_iff.mp hasAsymptoticDensity_empty).liminf_eq

@[simp, grind =]
theorem lowerAsymptoticDensity_univ : lowerAsymptoticDensity Set.univ = 1 :=
  (hasAsymptoticDensity_iff.mp hasAsymptoticDensity_univ).liminf_eq

private lemma eventually_natInitialDensity_compl (S : Set ℕ) :
    natInitialDensity Sᶜ =ᶠ[atTop] fun n ↦ 1 - natInitialDensity S n := by
  filter_upwards [eventually_ne_atTop 0] with n hn using natInitialDensity_compl hn

private lemma antitone_one_sub : Antitone (fun x : ℝ ↦ 1 - x) := fun _ _ h ↦ sub_le_sub_left h 1

/-- Complement duality: $\underline{d}(S^c) = 1 - \overline{d}(S)$. -/
theorem lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity (S : Set ℕ) :
    lowerAsymptoticDensity Sᶜ = 1 - Dynamics.upperNaturalDensity S := by
  rw [lowerAsymptoticDensity_def, upperNaturalDensity_eq_limsup_natInitialDensity,
    Filter.liminf_congr (eventually_natInitialDensity_compl S)]
  exact (antitone_one_sub.map_limsSup_of_continuousAt (F := Filter.map (natInitialDensity S) atTop)
    (continuous_sub_left (1 : ℝ)).continuousAt (isBoundedUnder_le_natInitialDensity S)
    (isCoboundedUnder_le_natInitialDensity S)).symm

/-- Complement duality: $\overline{d}(S^c) = 1 - \underline{d}(S)$. -/
theorem upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity (S : Set ℕ) :
    Dynamics.upperNaturalDensity Sᶜ = 1 - lowerAsymptoticDensity S := by
  rw [lowerAsymptoticDensity_def, upperNaturalDensity_eq_limsup_natInitialDensity,
    Filter.limsup_congr (eventually_natInitialDensity_compl S)]
  exact (antitone_one_sub.map_limsInf_of_continuousAt (F := Filter.map (natInitialDensity S) atTop)
    (continuous_sub_left (1 : ℝ)).continuousAt (isCoboundedUnder_ge_natInitialDensity S)
    (isBoundedUnder_ge_natInitialDensity S)).symm

/-- If $S$ has asymptotic natural density $d$, then $\underline{d}(S) = d$. -/
theorem HasAsymptoticDensity.lowerAsymptoticDensity_eq {S : Set ℕ} {d : ℝ}
    (h : HasAsymptoticDensity S d) : lowerAsymptoticDensity S = d :=
  (hasAsymptoticDensity_iff.mp h).liminf_eq

/-- If $S$ has asymptotic natural density $d$, then $\overline{d}(S) = d$. -/
theorem HasAsymptoticDensity.upperNaturalDensity_eq {S : Set ℕ} {d : ℝ}
    (h : HasAsymptoticDensity S d) : Dynamics.upperNaturalDensity S = d := by
  rw [upperNaturalDensity_eq_limsup_natInitialDensity]
  exact (hasAsymptoticDensity_iff.mp h).limsup_eq

/-- $S$ has asymptotic density $d$ iff $\underline{d}(S) = d$ and $\overline{d}(S) = d$. -/
theorem hasAsymptoticDensity_iff_lower_eq_upper {S : Set ℕ} {d : ℝ} :
    HasAsymptoticDensity S d ↔
      lowerAsymptoticDensity S = d ∧ Dynamics.upperNaturalDensity S = d := by
  refine ⟨fun h ↦ ⟨h.lowerAsymptoticDensity_eq, h.upperNaturalDensity_eq⟩, fun ⟨hl, hu⟩ ↦ ?_⟩
  rw [hasAsymptoticDensity_iff]; rw [lowerAsymptoticDensity_def] at hl
  rw [upperNaturalDensity_eq_limsup_natInitialDensity] at hu
  exact tendsto_of_le_liminf_of_limsup_le hl.symm.le hu.le
    (isBoundedUnder_le_natInitialDensity S) (isBoundedUnder_ge_natInitialDensity S)

/-- $S$ admits an asymptotic density iff $\underline{d}(S) = \overline{d}(S)$. -/
theorem exists_hasAsymptoticDensity_iff_lower_eq_upper (S : Set ℕ) :
    (∃ d : ℝ, HasAsymptoticDensity S d) ↔
      lowerAsymptoticDensity S = Dynamics.upperNaturalDensity S :=
  ⟨fun ⟨_, hd⟩ ↦ by rw [hd.lowerAsymptoticDensity_eq, hd.upperNaturalDensity_eq],
    fun heq ↦ ⟨lowerAsymptoticDensity S,
      hasAsymptoticDensity_iff_lower_eq_upper.mpr ⟨rfl, heq.symm⟩⟩⟩

/-- If $\underline{d}(S) = 1$, then $S$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_one_of_lower_eq_one {S : Set ℕ}
    (h : lowerAsymptoticDensity S = 1) : HasAsymptoticDensity S 1 :=
  hasAsymptoticDensity_iff_lower_eq_upper.mpr ⟨h, le_antisymm
    (Dynamics.upperNaturalDensity_le_one S) (h ▸ lowerAsymptoticDensity_le_upperNaturalDensity S)⟩

theorem hasAsymptoticDensity_one_iff_lower_eq_one (S : Set ℕ) :
    HasAsymptoticDensity S 1 ↔ lowerAsymptoticDensity S = 1 :=
  ⟨HasAsymptoticDensity.lowerAsymptoticDensity_eq, hasAsymptoticDensity_one_of_lower_eq_one⟩

/-- If $\overline{d}(S) = 0$, then $S$ has asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_zero_of_upper_eq_zero {S : Set ℕ}
    (h : Dynamics.upperNaturalDensity S = 0) : HasAsymptoticDensity S 0 :=
  hasAsymptoticDensity_iff_lower_eq_upper.mpr ⟨le_antisymm
    ((lowerAsymptoticDensity_le_upperNaturalDensity S).trans_eq h)
    (lowerAsymptoticDensity_nonneg S), h⟩

theorem hasAsymptoticDensity_zero_iff_upper_eq_zero (S : Set ℕ) :
    HasAsymptoticDensity S 0 ↔ Dynamics.upperNaturalDensity S = 0 :=
  ⟨HasAsymptoticDensity.upperNaturalDensity_eq, hasAsymptoticDensity_zero_of_upper_eq_zero⟩

/-- If $U \subseteq S$ has asymptotic natural density $d$, then $d \le \underline{d}(S)$. -/
theorem HasAsymptoticDensity.le_lowerAsymptoticDensity_of_subset {U S : Set ℕ} {d : ℝ}
    (hU : HasAsymptoticDensity U d) (hsub : U ⊆ S) : d ≤ lowerAsymptoticDensity S :=
  hU.lowerAsymptoticDensity_eq ▸ lowerAsymptoticDensity_mono hsub

/-- If $S$ contains subsets of asymptotic density arbitrarily close to $1$, then $d(S) = 1$. -/
theorem hasAsymptoticDensity_one_of_forall_lt {S : Set ℕ}
    (h : ∀ ε > 0, ∃ U ⊆ S, ∃ d : ℝ, HasAsymptoticDensity U d ∧ 1 - ε < d) :
    HasAsymptoticDensity S 1 := by
  refine hasAsymptoticDensity_one_of_lower_eq_one
    (le_antisymm (lowerAsymptoticDensity_le_one S) ?_)
  by_contra! hlt
  obtain ⟨U, hUS, d, hUd, hgt⟩ := h (1 - lowerAsymptoticDensity S) (sub_pos.mpr hlt)
  linarith [hUd.le_lowerAsymptoticDensity_of_subset hUS]

private lemma symmDiff_compl_eq (S T : Set ℕ) : Sᶜ ∆ Tᶜ = S ∆ T := by
  ext x; simp [Set.symmDiff_def]

/-- Lower asymptotic density is invariant under finite symmetric differences. -/
theorem lowerAsymptoticDensity_congr_symmDiff {S T : Set ℕ} (hfin : (S ∆ T).Finite) :
    lowerAsymptoticDensity S = lowerAsymptoticDensity T := by
  have hfin' : (Sᶜ ∆ Tᶜ).Finite := (symmDiff_compl_eq S T).symm ▸ hfin
  have heq : Sᶜ ∪ (Tᶜ \ Sᶜ) = Tᶜ ∪ (Sᶜ \ Tᶜ) := by ext x; simp; tauto
  have h1 : Dynamics.upperNaturalDensity Sᶜ = Dynamics.upperNaturalDensity Tᶜ := by
    rw [← Dynamics.upperNaturalDensity_union_finite Sᶜ (hfin'.subset Set.subset_union_right),
      heq, Dynamics.upperNaturalDensity_union_finite Tᶜ (hfin'.subset Set.subset_union_left)]
  linarith [upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity S,
    upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity T]

/-- Symmetric-difference invariance of `HasAsymptoticDensity` under finite perturbations. -/
theorem HasAsymptoticDensity.congr_symmDiff {S T : Set ℕ} {d : ℝ} (hS : HasAsymptoticDensity S d)
    (hfin : (S ∆ T).Finite) : HasAsymptoticDensity T d := by
  have hcompl := lowerAsymptoticDensity_congr_symmDiff ((symmDiff_compl_eq S T).symm ▸ hfin)
  refine hasAsymptoticDensity_iff_lower_eq_upper.mpr
    ⟨by rw [← lowerAsymptoticDensity_congr_symmDiff hfin, hS.lowerAsymptoticDensity_eq], ?_⟩
  linarith [lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity S,
    lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity T, hS.upperNaturalDensity_eq]

theorem hasAsymptoticDensity_congr_symmDiff {S T : Set ℕ} {d : ℝ} (hfin : (S ∆ T).Finite) :
    HasAsymptoticDensity S d ↔ HasAsymptoticDensity T d :=
  ⟨fun h ↦ h.congr_symmDiff hfin, fun h ↦ h.congr_symmDiff (by rwa [symmDiff_comm])⟩

/-- Strict separation witness: there exists $B \subseteq \mathbb{N}$ with
$\underline{d}(B) < \overline{d}(B)$. -/
theorem exists_lowerAsymptoticDensity_lt_upperNaturalDensity :
    ∃ B : Set ℕ, lowerAsymptoticDensity B < Dynamics.upperNaturalDensity B := by
  obtain ⟨B, hno, _⟩ := exists_not_exists_hasAsymptoticDensity
  exact ⟨B, lt_of_le_of_ne (lowerAsymptoticDensity_le_upperNaturalDensity B)
    fun heq ↦ hno ((exists_hasAsymptoticDensity_iff_lower_eq_upper B).mpr heq)⟩

end LowerDensity

/-! ### Part 2: Closed-interval `[0, l]` density bridges -/

section ClosedIntervalBridge

private lemma natInitialDensity_le_Iic_div (S : Set ℕ) (l : ℕ) :
    natInitialDensity S l ≤ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ) := by
  rw [natInitialDensity_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg l)
  rw [PaperLib.ProbabilityTheory.natInitialCount_eq_prefixCard, Dynamics.prefixCard_def]
  exact Set.ncard_le_ncard (fun k ⟨hkS, hkl⟩ ↦ ⟨Nat.le_of_lt hkl, hkS⟩)
    ((Set.finite_Iic l).subset Set.inter_subset_left)

private lemma ncard_Iic_le_natInitialCount_add_one (S : Set ℕ) (l : ℕ) :
    (Set.Iic l ∩ S).ncard ≤ natInitialCount S l + 1 := by
  have hsub : Set.Iic l ∩ S ⊆ (S ∩ Set.Iio l) ∪ {l} := fun k ⟨hkl, hkS⟩ ↦
    (eq_or_lt_of_le (Set.mem_Iic.mp hkl)).elim Or.inr (fun hlt ↦ Or.inl ⟨hkS, hlt⟩)
  have hle := (Set.ncard_le_ncard hsub (((Set.finite_Iio l).subset Set.inter_subset_right).union
    (Set.finite_singleton l))).trans (Set.ncard_union_le _ _)
  rwa [← Dynamics.prefixCard_def, ← PaperLib.ProbabilityTheory.natInitialCount_eq_prefixCard,
    Set.ncard_singleton] at hle

private lemma Iic_div_le_two (S : Set ℕ) (l : ℕ) :
    ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ) ≤ 2 := by
  rcases eq_or_ne l 0 with rfl | hl; · simp
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl))]
  have h1 : ((Set.Iic l ∩ S).ncard : ℝ) ≤ (l : ℝ) + 1 := by
    exact_mod_cast (ncard_Iic_le_natInitialCount_add_one S l).trans
      (Nat.add_le_add_right (natInitialCount_le S l) 1)
  have h2 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
  linarith

private lemma tendsto_Iic_div_sub_natInitialDensity (S : Set ℕ) :
    Tendsto (fun l : ℕ ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ) - natInitialDensity S l)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun l ↦ sub_nonneg.mpr (natInitialDensity_le_Iic_div S l))
    (fun l ↦ ?_) tendsto_one_div_atTop_nhds_zero_nat
  rw [natInitialDensity_def, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg l)
  have : ((Set.Iic l ∩ S).ncard : ℝ) ≤ (natInitialCount S l : ℝ) + 1 := by
    exact_mod_cast ncard_Iic_le_natInitialCount_add_one S l
  linarith

/-- At $l + 1$, `natInitialDensity S (l + 1)` equals `|(Set.Iic l ∩ S)| / (l + 1)`. -/
theorem natInitialDensity_succ_eq_Iic_div (S : Set ℕ) (l : ℕ) :
    natInitialDensity S (l + 1) = ((Set.Iic l ∩ S).ncard : ℝ) / ((l + 1 : ℕ) : ℝ) := by
  have hset : S ∩ Set.Iio (l + 1) = Set.Iic l ∩ S := by ext k; simp [and_comm]
  rw [natInitialDensity_def, PaperLib.ProbabilityTheory.natInitialCount_eq_prefixCard,
    Dynamics.prefixCard_def, hset]

/-- Closed-interval bridge:
$\underline{d}(S) = \liminf_{\ell \to \infty} |\{0, \dots, \ell\} \cap S| / \ell$. -/
theorem lowerAsymptoticDensity_eq_liminf_Iic_div (S : Set ℕ) :
    lowerAsymptoticDensity S =
      Filter.liminf (fun l : ℕ ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ)) Filter.atTop := by
  let g : ℕ → ℝ := fun l ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ)
  have he : Tendsto (fun l ↦ g l - natInitialDensity S l) atTop (𝓝 0) :=
    tendsto_Iic_div_sub_natInitialDensity S
  rw [lowerAsymptoticDensity_def]
  refine le_antisymm (liminf_le_liminf (Eventually.of_forall (natInitialDensity_le_Iic_div S))
    (isBoundedUnder_ge_natInitialDensity S)
    (Filter.isCoboundedUnder_ge_of_le atTop (Iic_div_le_two S))) ?_
  have hle := liminf_add_le he.isBoundedUnder_ge he.isBoundedUnder_le
    (isBoundedUnder_ge_natInitialDensity S) (isCoboundedUnder_ge_natInitialDensity S)
  rw [he.limsup_eq, zero_add] at hle
  rwa [show (fun l ↦ g l - natInitialDensity S l) + natInitialDensity S = g by
    funext l; simp] at hle

/-- Closed-interval bridge:
$\overline{d}(S) = \limsup_{\ell \to \infty} |\{0, \dots, \ell\} \cap S| / \ell$. -/
theorem upperNaturalDensity_eq_limsup_Iic_div (S : Set ℕ) :
    Dynamics.upperNaturalDensity S =
      Filter.limsup (fun l : ℕ ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ)) Filter.atTop := by
  let g : ℕ → ℝ := fun l ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ)
  have he : Tendsto (fun l ↦ g l - natInitialDensity S l) atTop (𝓝 0) :=
    tendsto_Iic_div_sub_natInitialDensity S
  rw [upperNaturalDensity_eq_limsup_natInitialDensity]
  refine le_antisymm (limsup_le_limsup (Eventually.of_forall (natInitialDensity_le_Iic_div S))
    (isCoboundedUnder_le_natInitialDensity S) (Filter.isBoundedUnder_of ⟨2, Iic_div_le_two S⟩)) ?_
  have hle := limsup_add_le (isBoundedUnder_ge_natInitialDensity S)
    (isBoundedUnder_le_natInitialDensity S) he.isCoboundedUnder_le he.isBoundedUnder_le
  rw [he.limsup_eq, add_zero] at hle
  rwa [show natInitialDensity S + (fun l ↦ g l - natInitialDensity S l) = g by
    funext l; simp] at hle

/-- $S$ has asymptotic density $d$ iff $|\{0, \dots, \ell\} \cap S| / \ell \to d$. -/
theorem hasAsymptoticDensity_iff_tendsto_Iic_div {S : Set ℕ} {d : ℝ} :
    HasAsymptoticDensity S d ↔
      Filter.Tendsto (fun l : ℕ ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ)) Filter.atTop (𝓝 d) := by
  have hdiff := tendsto_Iic_div_sub_natInitialDensity S
  rw [hasAsymptoticDensity_iff]
  exact ⟨fun hS ↦ by simpa only [add_sub_cancel, add_zero] using hS.add hdiff,
    fun hIic ↦ by simpa only [sub_sub_cancel, sub_zero] using hIic.sub hdiff⟩

end ClosedIntervalBridge

/-! ### Part 3: Arithmetic progressions and disjointness -/

section ArithmeticProgressions

/-- For every $a, b \in \mathbb{N}$, the symmetric difference of $\{a t + b \mid t \in \mathbb{N}\}$
and $\{n \in \mathbb{N} \mid n \bmod a = b \bmod a\}$ is finite (contained in $[0, b)$). -/
theorem finite_symmDiff_range_mul_add_mod (a b : ℕ) :
    ((Set.range fun t : ℕ ↦ a * t + b) ∆ {n : ℕ | n % a = b % a}).Finite := by
  refine (Set.finite_Iio b).subset fun n hn ↦ ?_
  rcases hn with ⟨⟨t, rfl⟩, hnot⟩ | ⟨hmod, hnot⟩
  · exfalso; exact hnot (by simp [Set.mem_ofPred_eq, Nat.add_mod, Nat.mul_mod_right])
  · rw [Set.mem_ofPred_eq] at hmod
    rw [Set.mem_Iio]; by_contra! hle
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    exact hnot ⟨t, by dsimp; omega⟩

/-- For $a \ne 0$ and $b \in \mathbb{N}$, $\{a t + b \mid t \in \mathbb{N}\}$ has
asymptotic natural density $1 / a$. -/
theorem hasAsymptoticDensity_range_mul_add {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    HasAsymptoticDensity (Set.range fun t : ℕ ↦ a * t + b) (1 / (a : ℝ)) :=
  (hasAsymptoticDensity_congr_symmDiff (finite_symmDiff_range_mul_add_mod a b)).mpr
    (hasAsymptoticDensity_mod ha b)

/-- For $a \ne 0$, $\{a t + b_1\}$ and $\{a t + b_2\}$ are disjoint iff
$(b_1 : \mathbb{Z}/a\mathbb{Z}) \ne (b_2 : \mathbb{Z}/a\mathbb{Z})$. -/
theorem disjoint_range_mul_add_iff_natCast_ne {a : ℕ} (ha : a ≠ 0) (b₁ b₂ : ℕ) :
    Disjoint (Set.range fun t : ℕ ↦ a * t + b₁) (Set.range fun t : ℕ ↦ a * t + b₂) ↔
      (b₁ : ZMod a) ≠ (b₂ : ZMod a) := by
  have : NeZero a := ⟨ha⟩
  rw [Set.disjoint_left]
  refine ⟨fun h heq ↦ ?_, fun hne m ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ?_⟩
  · have hmod : b₁ ≡ b₂ [MOD a] := (ZMod.natCast_eq_natCast_iff b₁ b₂ a).mp heq
    rcases le_total b₁ b₂ with hle | hle
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
      exact @h b₂ ⟨k, by dsimp; omega⟩ ⟨0, by simp⟩
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
      exact @h b₁ ⟨0, by simp⟩ ⟨k, by dsimp; omega⟩
  · subst ht₁; apply hne
    simpa [ZMod.natCast_self] using congrArg (Nat.cast (R := ZMod a)) ht₂.symm

/-- For $a \ne 0$, $\{a t + b_j\}$ is pairwise disjoint iff
$j \mapsto (b_j : \mathbb{Z}/a\mathbb{Z})$ is injective. -/
theorem pairwise_disjoint_range_mul_add_iff_injective {κ : Type*} {a : ℕ} (ha : a ≠ 0)
    (b : κ → ℕ) :
    (Pairwise fun j₁ j₂ ↦
      Disjoint (Set.range fun t : ℕ ↦ a * t + b j₁) (Set.range fun t : ℕ ↦ a * t + b j₂)) ↔
      Function.Injective (fun j : κ ↦ (b j : ZMod a)) :=
  ⟨fun h j₁ j₂ heq ↦ by
    by_contra hj
    exact ((disjoint_range_mul_add_iff_natCast_ne ha (b j₁) (b j₂)).mp (h hj)) heq,
   fun hinj j₁ j₂ hj ↦ (disjoint_range_mul_add_iff_natCast_ne ha (b j₁) (b j₂)).mpr (hinj.ne hj)⟩

/-- Subset-restricted variant: $\{a k + b_j\}$ ($j \in t$) are pairwise disjoint iff
$j \mapsto (b_j : \mathbb{Z}/a\mathbb{Z})$ is injective on $t$. -/
theorem pairwiseDisjoint_range_mul_add_iff_injOn {κ : Type*} {a : ℕ} (ha : a ≠ 0) (t : Set κ)
    (b : κ → ℕ) :
    t.PairwiseDisjoint (fun j ↦ Set.range fun k : ℕ ↦ a * k + b j) ↔
      Set.InjOn (fun j ↦ (b j : ZMod a)) t :=
  ⟨fun h j₁ hj₁ j₂ hj₂ heq ↦ by
    by_contra hj
    exact ((disjoint_range_mul_add_iff_natCast_ne ha (b j₁) (b j₂)).mp (h hj₁ hj₂ hj)) heq,
   fun hinj j₁ hj₁ j₂ hj₂ hj ↦ (disjoint_range_mul_add_iff_natCast_ne ha (b j₁) (b j₂)).mpr
    fun heq ↦ hj (hinj hj₁ hj₂ heq)⟩

end ArithmeticProgressions

/-! ### Part 4: Periodic sets, finite unions, and CRT product density formulas -/

section CRTDensity

/-- For $M \ne 0$ and $R \subseteq \mathbb{Z}/M\mathbb{Z}$,
$\{n \in \mathbb{N} \mid (n : \mathbb{Z}/M\mathbb{Z}) \in R\}$ has density $|R| / M$. -/
theorem hasAsymptoticDensity_setOf_natCast_mem {M : ℕ} (hM : M ≠ 0) (R : Finset (ZMod M)) :
    HasAsymptoticDensity {n : ℕ | (n : ZMod M) ∈ R} ((R.card : ℝ) / (M : ℝ)) := by
  have : NeZero M := ⟨hM⟩
  have hmem_iff : ∀ (n : ℕ) (r : ZMod M), (n : ZMod M) = r ↔ n % M = r.val % M := fun n r ↦ by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt r)]
    refine ⟨fun h ↦ by rw [← h, ZMod.val_natCast], fun h ↦ ?_⟩
    simpa [ZMod.natCast_mod, ZMod.natCast_zmod_val] using congrArg (Nat.cast (R := ZMod M)) h
  have heq : {n : ℕ | (n : ZMod M) ∈ R} = ⋃ r ∈ R, {n : ℕ | n % M = r.val % M} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun hn ↦ ⟨(n : ZMod M), hn, (hmem_iff n _).mp rfl⟩,
      fun ⟨r, hr, hmod⟩ ↦ ((hmem_iff n r).mpr hmod) ▸ hr⟩
  have hdisj : (R : Set (ZMod M)).PairwiseDisjoint (fun r ↦ {n : ℕ | n % M = r.val % M}) := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun n hn₁ hn₂ ↦ hne (((hmem_iff n r₁).mpr hn₁).symm.trans ((hmem_iff n r₂).mpr hn₂))
  rw [heq]
  simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using
    hasAsymptoticDensity_biUnion_disjoint R hdisj fun r _ ↦ hasAsymptoticDensity_mod hM r.val

private lemma zmod_inter_mul {m n : ℕ} (hcop : Nat.Coprime m n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n)) :
    ∃ C : Finset (ZMod (m * n)), C.card = A.card * B.card ∧
      {k : ℕ | (k : ZMod m) ∈ A ∧ (k : ZMod n) ∈ B} = {k : ℕ | (k : ZMod (m * n)) ∈ C} := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  refine ⟨(A ×ˢ B).map e.symm.toEquiv.toEmbedding, by simp, ?_⟩
  ext k
  simp only [Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply,
    RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  refine ⟨fun h ↦ ⟨((k : ZMod m), (k : ZMod n)), h, e.injective (by
    rw [RingEquiv.apply_symm_apply, map_natCast]; rfl)⟩, fun ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ ↦ ?_⟩
  have he : ((k : ZMod m), (k : ZMod n)) = (x, y) := by
    calc ((k : ZMod m), (k : ZMod n)) = e (k : ZMod (m * n)) := by rw [map_natCast]; rfl
      _ = (x, y) := by rw [← hxy, RingEquiv.apply_symm_apply]
  rcases Prod.mk.inj he with ⟨hx', hy'⟩
  exact ⟨hx' ▸ hx, hy' ▸ hy⟩

private lemma exists_finset_zmod_inter_card {ι : Type*} (s : Finset ι) {a : ι → ℕ}
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (a i) (a j))
    (A : ∀ i, Finset (ZMod (a i))) {M : ℕ} (hM : M = ∏ i ∈ s, a i) :
    ∃ C : Finset (ZMod M), C.card = ∏ i ∈ s, (A i).card ∧
      {n : ℕ | ∀ i ∈ s, (n : ZMod (a i)) ∈ A i} = {n : ℕ | (n : ZMod M) ∈ C} := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    rw [Finset.prod_empty] at hM; subst hM
    refine ⟨Finset.univ, by simp, ?_⟩
    ext n; simp only [Set.mem_ofPred_eq]
    exact ⟨fun _ ↦ Finset.mem_univ _, fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert i s hi ih =>
    obtain ⟨Cs, hCs_card, hCs_eq⟩ :=
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)) (hcop.mono (Finset.subset_insert i s)) rfl
    have hcop_iM : Nat.Coprime (a i) (∏ j ∈ s, a j) :=
      Nat.Coprime.prod_right fun j hj ↦ hcop (Finset.mem_insert_self i s)
        (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.prod_insert hi] at hM; subst hM
    obtain ⟨C, hC_card, hC_eq⟩ := zmod_inter_mul hcop_iM (A i) Cs
    refine ⟨C, by rw [hC_card, hCs_card, Finset.prod_insert hi], ?_⟩
    rw [← hC_eq]; ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ Set.ext_iff.mp hCs_eq n

/-- **CRT Intersection Density Formula**: for pairwise coprime $a_i \ne 0$ ($i \in s$) and
$A_i \subseteq \mathbb{Z}/a_i\mathbb{Z}$, $\{n \mid \forall i \in s,\, n \in A_i\}$ has
asymptotic density $\prod_{i \in s} |A_i| / a_i$. -/
theorem hasAsymptoticDensity_setOf_forall_natCast_mem {ι : Type*} (s : Finset ι) {a : ι → ℕ}
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (a i) (a j))
    (A : ∀ i, Finset (ZMod (a i))) :
    HasAsymptoticDensity {n : ℕ | ∀ i ∈ s, (n : ZMod (a i)) ∈ A i}
      (∏ i ∈ s, ((A i).card : ℝ) / (a i : ℝ)) := by
  obtain ⟨C, hC_card, hC_eq⟩ := exists_finset_zmod_inter_card s ha hcop A rfl
  rw [hC_eq]
  simpa only [hC_card, Nat.cast_prod, Finset.prod_div_distrib] using
    hasAsymptoticDensity_setOf_natCast_mem (Finset.prod_ne_zero_iff.mpr ha) C

/-- **CRT Union Density Formula (residue sets)**: for pairwise coprime $a_i \ne 0$ ($i \in s$) and
$R_i \subseteq \mathbb{Z}/a_i\mathbb{Z}$, $\{n \mid \exists i \in s,\, n \in R_i\}$ has asymptotic
density $1 - \prod_{i \in s} (1 - |R_i| / a_i)$. -/
theorem hasAsymptoticDensity_setOf_exists_natCast_mem {ι : Type*} (s : Finset ι) {a : ι → ℕ}
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (a i) (a j))
    (R : ∀ i, Finset (ZMod (a i))) :
    HasAsymptoticDensity {n : ℕ | ∃ i ∈ s, (n : ZMod (a i)) ∈ R i}
      (1 - ∏ i ∈ s, (1 - ((R i).card : ℝ) / (a i : ℝ))) := by
  classical
  let A : ∀ i, Finset (ZMod (a i)) := fun i ↦
    if h : a i ≠ 0 then have : NeZero (a i) := ⟨h⟩; (R i)ᶜ else ∅
  have hset_compl : ({n : ℕ | ∀ i ∈ s, (n : ZMod (a i)) ∈ A i} : Set ℕ)ᶜ =
      {n : ℕ | ∃ i ∈ s, (n : ZMod (a i)) ∈ R i} := by
    ext n; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
    refine exists_congr fun i ↦ ?_
    by_cases hi : i ∈ s
    · have hai := ha i hi; have : NeZero (a i) := ⟨hai⟩; simp [A, hi, hai]
    · simp [hi]
  have hprod : ∏ i ∈ s, ((A i).card : ℝ) / (a i : ℝ) =
      ∏ i ∈ s, (1 - ((R i).card : ℝ) / (a i : ℝ)) := Finset.prod_congr rfl fun i hi ↦ by
    have hai := ha i hi; have : NeZero (a i) := ⟨hai⟩
    have hcard : (A i).card = a i - (R i).card := by simp [A, hai, Finset.card_compl, ZMod.card]
    have hle : (R i).card ≤ a i := by simpa [ZMod.card] using Finset.card_le_univ (R i)
    rw [hcard, Nat.cast_sub hle, sub_div, div_self (Nat.cast_ne_zero.mpr hai)]
  have hdens := (hasAsymptoticDensity_setOf_forall_natCast_mem s ha hcop A).compl
  rwa [hset_compl, hprod] at hdens

private lemma finite_symmDiff_biUnion_range_mul_add {ι κ : Type*} (s : Finset ι)
    (t : ι → Finset κ) (a : ι → ℕ) (b : ι → κ → ℕ) :
    ((⋃ i ∈ s, ⋃ j ∈ t i, Set.range fun k : ℕ ↦ a i * k + b i j) ∆
      {n : ℕ | ∃ i ∈ s, ∃ j ∈ t i, (n : ZMod (a i)) = (b i j : ZMod (a i))}).Finite := by
  refine (s.finite_toSet.biUnion fun i _ ↦ (t i).finite_toSet.biUnion fun j _ ↦
    finite_symmDiff_range_mul_add_mod (a i) (b i j)).subset fun n hn ↦ ?_
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
  rcases hn with ⟨hnU, hnot⟩ | ⟨⟨i, hi, j, hj, hcast⟩, hnot⟩
  · simp only [Set.mem_iUnion, exists_prop] at hnU
    rcases hnU with ⟨i, hi, j, hj, hmem⟩
    exact ⟨i, hi, j, hj, Or.inl ⟨hmem, fun hmod ↦ hnot
      ⟨i, hi, j, hj, (ZMod.natCast_eq_natCast_iff n (b i j) (a i)).mpr hmod⟩⟩⟩
  · exact ⟨i, hi, j, hj, Or.inr ⟨(ZMod.natCast_eq_natCast_iff n (b i j) (a i)).mp hcast,
      fun hmem ↦ hnot (Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨j, hj, hmem⟩⟩)⟩⟩

/-- Every finite union of arithmetic progressions with nonzero moduli $a_i \ne 0$ admits an exact
asymptotic natural density (without coprimality or disjointness hypotheses). -/
theorem exists_hasAsymptoticDensity_biUnion_range_mul_add {ι κ : Type*} (s : Finset ι)
    (t : ι → Finset κ) {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) (b : ι → κ → ℕ) :
    ∃ d : ℝ, HasAsymptoticDensity
      (⋃ i ∈ s, ⋃ j ∈ t i, Set.range fun k : ℕ ↦ a i * k + b i j) d := by
  classical
  let M : ℕ := ∏ i ∈ s, a i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr ha
  have : NeZero M := ⟨hM⟩
  let R : Finset (ZMod M) := Finset.univ.filter fun x ↦
    ∃ i, ∃ hi : i ∈ s, ∃ j ∈ t i,
      ZMod.castHom (Finset.dvd_prod_of_mem a hi) (ZMod (a i)) x = (b i j : ZMod (a i))
  have hset : {n : ℕ | ∃ i ∈ s, ∃ j ∈ t i, (n : ZMod (a i)) = (b i j : ZMod (a i))} =
      {n : ℕ | (n : ZMod M) ∈ R} := by
    ext n; simp only [Set.mem_ofPred_eq, R, Finset.mem_filter, Finset.mem_univ, true_and,
      map_natCast, exists_prop]
  exact ⟨(R.card : ℝ) / (M : ℝ),
    (hasAsymptoticDensity_congr_symmDiff (hset ▸
      finite_symmDiff_biUnion_range_mul_add s t a b)).mpr
      (hasAsymptoticDensity_setOf_natCast_mem hM R)⟩

/-- Any finite union $U$ of arithmetic progressions ($a_i \ne 0$) has asymptotic natural density
equal to `setAsymptoticDensity U`. -/
theorem hasAsymptoticDensity_biUnion_range_mul_add_setAsymptoticDensity {ι κ : Type*}
    (s : Finset ι) (t : ι → Finset κ) {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) (b : ι → κ → ℕ) :
    HasAsymptoticDensity (⋃ i ∈ s, ⋃ j ∈ t i, Set.range fun k : ℕ ↦ a i * k + b i j)
      (setAsymptoticDensity (⋃ i ∈ s, ⋃ j ∈ t i, Set.range fun k : ℕ ↦ a i * k + b i j)) := by
  obtain ⟨d, hd⟩ := exists_hasAsymptoticDensity_biUnion_range_mul_add s t ha b
  rwa [hd.setAsymptoticDensity_eq]

/-- If $U = \bigcup_{i \in s} \bigcup_{j \in t_i} \{a_i k + b_{i,j}\} \subseteq S$ ($a_i \ne 0$),
then `setAsymptoticDensity U ≤ lowerAsymptoticDensity S`. -/
theorem setAsymptoticDensity_biUnion_range_mul_add_le_lower {ι κ : Type*} (s : Finset ι)
    (t : ι → Finset κ) {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) (b : ι → κ → ℕ) {S : Set ℕ}
    (hsub : (⋃ i ∈ s, ⋃ j ∈ t i, Set.range fun k : ℕ ↦ a i * k + b i j) ⊆ S) :
    setAsymptoticDensity (⋃ i ∈ s, ⋃ j ∈ t i, Set.range fun k : ℕ ↦ a i * k + b i j) ≤
      lowerAsymptoticDensity S :=
  (hasAsymptoticDensity_biUnion_range_mul_add_setAsymptoticDensity s t ha
    b).le_lowerAsymptoticDensity_of_subset hsub

/-- **CRT Progression Union Density Formula**: for pairwise coprime nonzero moduli $a_i \ne 0$
($i \in s$) and shifts $b_{i,j}$ whose residues mod $a_i$ are injective on $t_i$, the union
$\bigcup_{i \in s} \bigcup_{j \in t_i} \{a_i k + b_{i,j}\}$ has density
$1 - \prod_{i \in s} (1 - |t_i| / a_i)$. -/
theorem hasAsymptoticDensity_biUnion_range_mul_add {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ)
    {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (a i) (a j))
    (b : ι → κ → ℕ) (hinj : ∀ i ∈ s, Set.InjOn (fun j ↦ (b i j : ZMod (a i))) (t i)) :
    HasAsymptoticDensity (⋃ i ∈ s, ⋃ j ∈ t i, Set.range fun k : ℕ ↦ a i * k + b i j)
      (1 - ∏ i ∈ s, (1 - ((t i).card : ℝ) / (a i : ℝ))) := by
  classical
  let R : ∀ i, Finset (ZMod (a i)) := fun i ↦ (t i).image (fun j ↦ (b i j : ZMod (a i)))
  have hset : {n : ℕ | ∃ i ∈ s, ∃ j ∈ t i, (n : ZMod (a i)) = (b i j : ZMod (a i))} =
      {n : ℕ | ∃ i ∈ s, (n : ZMod (a i)) ∈ R i} := by ext n; simp [R, eq_comm]
  have hdens := (hasAsymptoticDensity_congr_symmDiff (hset ▸
    finite_symmDiff_biUnion_range_mul_add s t a b)).mpr
    (hasAsymptoticDensity_setOf_exists_natCast_mem s ha hcop R)
  rwa [Finset.prod_congr rfl fun i hi ↦ by rw [Finset.card_image_of_injOn (hinj i hi)]] at hdens

/-- Pairwise-disjoint variant of `hasAsymptoticDensity_biUnion_range_mul_add`. -/
theorem hasAsymptoticDensity_biUnion_range_mul_add_of_pairwiseDisjoint {ι κ : Type*}
    (s : Finset ι) (t : ι → Finset κ) {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (a i) (a j)) (b : ι → κ → ℕ)
    (hdisj : ∀ i ∈ s,
      (t i : Set κ).PairwiseDisjoint fun j ↦ Set.range fun k : ℕ ↦ a i * k + b i j) :
    HasAsymptoticDensity (⋃ i ∈ s, ⋃ j ∈ t i, Set.range fun k : ℕ ↦ a i * k + b i j)
      (1 - ∏ i ∈ s, (1 - ((t i).card : ℝ) / (a i : ℝ))) :=
  hasAsymptoticDensity_biUnion_range_mul_add s t ha hcop b fun i hi ↦
    (pairwiseDisjoint_range_mul_add_iff_injOn (ha i hi) (t i : Set κ) (b i)).mp (hdisj i hi)

/-- Single-residue ($r_i = 1$) CRT union density formula: for pairwise coprime $a_i \ne 0$,
$\bigcup_{i \in s} \{a_i k + b_i\}$ has density $1 - \prod_{i \in s} (1 - 1 / a_i)$. -/
theorem hasAsymptoticDensity_biUnion_range_mul_add_single {ι : Type*} (s : Finset ι) {a : ι → ℕ}
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (a i) (a j)) (b : ι → ℕ) :
    HasAsymptoticDensity (⋃ i ∈ s, Set.range fun k : ℕ ↦ a i * k + b i)
      (1 - ∏ i ∈ s, (1 - 1 / (a i : ℝ))) := by
  have h := hasAsymptoticDensity_biUnion_range_mul_add s (fun _ ↦ ({()} : Finset Unit)) ha hcop
    (fun i _ ↦ b i) (fun _ _ u₁ _ u₂ _ _ ↦ Subsingleton.elim u₁ u₂)
  simpa [Set.iUnion_const] using h

end CRTDensity

/-! ### Part 5: Divergent reciprocal products and Dirichlet prime-in-AP divergence -/

section DivergentProducts

/-- If $u : \mathbb{N} \to [0, 1]$ is not summable, then $\prod_{i < N} (1 - u_i) \to 0$. -/
theorem tendsto_prod_one_sub_nhds_zero_of_not_summable {u : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hu1 : ∀ n, u n ≤ 1) (hdiv : ¬ Summable u) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N, (1 - u i)) Filter.atTop (𝓝 0) := by
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg hu0).mp hdiv
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(∑ i ∈ Finset.range N, u i))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum)
  refine squeeze_zero (fun N ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hu1 i)) (fun N ↦ ?_)
    hexp
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hu1 i))
    fun i _ ↦ Real.one_sub_le_exp_neg (u i)

/-- If $f : \alpha \to [0, 1]$ is not summable, then for every $\varepsilon > 0$ there is a finite
$s \subseteq \alpha$ with $\prod_{x \in s} (1 - f(x)) < \varepsilon$. -/
theorem exists_finset_prod_one_sub_lt_of_not_summable {α : Type*} {f : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hdiv : ¬ Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset α, ∏ x ∈ s, (1 - f x) < ε := by
  have hunbdd : ∃ s : Finset α, -Real.log ε < ∑ x ∈ s, f x := by
    by_contra! hle; exact hdiv (summable_of_sum_le hf0 hle)
  obtain ⟨s, hs⟩ := hunbdd
  refine ⟨s, ?_⟩
  calc ∏ x ∈ s, (1 - f x)
      ≤ ∏ x ∈ s, Real.exp (-f x) :=
        Finset.prod_le_prod₀ (fun x _ ↦ sub_nonneg.mpr (hf1 x))
          fun x _ ↦ Real.one_sub_le_exp_neg (f x)
    _ = Real.exp (-(∑ x ∈ s, f x)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < Real.exp (Real.log ε) := Real.exp_strictMono (by linarith)
    _ = ε := Real.exp_log hε

end DivergentProducts

section DirichletPrimesInAP

open ArithmeticFunction vonMangoldt

private lemma summable_residueClass_rpow {q : ℕ} (a : ZMod q) {x : ℝ} (hx : 1 < x) :
    Summable fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ x :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt (mod_cast hx)

private lemma summable_residueClass_prime_rpow {q : ℕ} (a : ZMod q) {x : ℝ} (hx : 1 < x) :
    Summable fun n : ℕ ↦ (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x :=
  (summable_residueClass_rpow a hx).of_nonneg_of_le
    (fun n ↦ by split_ifs <;> [exact div_nonneg (residueClass_nonneg a n) (by positivity); simp])
    (fun n ↦ div_le_div_of_nonneg_right
      (by split_ifs <;> [exact le_rfl; exact residueClass_nonneg a n]) (by positivity))

private lemma rpow_term_bound_of_prime {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      ((2 : ℝ)⁻¹ ^ (k + 1)) * (Real.log p / (p : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ k)) ≤
        (1 : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let x : ℕ → ℝ := fun k ↦ 1 + (2 : ℝ)⁻¹ ^ k
  have hstep : ∀ k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1)) * (Real.log p / (p : ℝ) ^ (x k)) ≤
      (p : ℝ) ^ (-x (k + 1)) - (p : ℝ) ^ (-x k) := fun k ↦ by
    have hdiff : x k - x (k + 1) = (2 : ℝ)⁻¹ ^ (k + 1) := by dsimp [x]; rw [pow_succ]; ring
    have hexp : 1 + (x k - x (k + 1)) * Real.log p ≤ (p : ℝ) ^ (x k - x (k + 1)) := by
      rw [Real.rpow_def_of_pos hp_pos]
      linarith [Real.add_one_le_exp (Real.log p * (x k - x (k + 1))),
        mul_comm (Real.log p) (x k - x (k + 1))]
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.rpow_pos_of_pos hp_pos (-x k)).le
    have hprod : (p : ℝ) ^ (x k - x (k + 1)) * (p : ℝ) ^ (-x k) = (p : ℝ) ^ (-x (k + 1)) := by
      rw [← Real.rpow_add hp_pos]; congr 1; ring
    rw [hprod, add_mul, one_mul, hdiff] at hmul
    rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← mul_assoc]; linarith
  have hexp_le : -x K ≤ -1 := by
    have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ K := by positivity
    dsimp only [x]; linarith
  calc ∑ k ∈ Finset.range K, ((2 : ℝ)⁻¹ ^ (k + 1)) * (Real.log p / (p : ℝ) ^ (x k))
      ≤ ∑ k ∈ Finset.range K, ((p : ℝ) ^ (-x (k + 1)) - (p : ℝ) ^ (-x k)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (p : ℝ) ^ (-x K) - (p : ℝ) ^ (-x 0) := Finset.sum_range_sub (fun k ↦ (p : ℝ) ^ (-x k)) K
    _ ≤ (p : ℝ) ^ (-x K) := sub_le_self _ (Real.rpow_nonneg hp_pos.le _)
    _ ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hexp_le
    _ = (1 : ℝ) / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]

private lemma residueClass_prime_tsum_lower_bound {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    ∃ B : ℝ, ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 →
      (q.totient : ℝ)⁻¹ / (x - 1) - B ≤
        ∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x := by
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  let M : ℝ := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  refine ⟨C + M, fun {x} hx ↦ ?_⟩
  have hsum_np :
      Summable fun n : ℕ ↦ (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x :=
    (summable_residueClass_rpow a hx.1).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> [simp; exact div_nonneg (residueClass_nonneg a n) (by positivity)])
      (fun n ↦ div_le_div_of_nonneg_right
        (by split_ifs <;> [exact residueClass_nonneg a n; exact le_rfl]) (by positivity))
  have hsplit : (∑' n : ℕ, residueClass a n / (n : ℝ) ^ x) =
      (∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x) +
        (∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x) := by
    rw [← (summable_residueClass_prime_rpow a hx.1).tsum_add hsum_np]
    exact tsum_congr fun n ↦ by split_ifs <;> ring
  have hnp_le : (∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x) ≤ M := by
    refine hsum_np.tsum_le_tsum (fun n ↦ ?_) (summable_residueClass_non_primes_div a)
    rcases eq_or_ne n 0 with rfl | hn; · simp
    refine div_le_div_of_nonneg_left
      (by split_ifs <;> [exact le_rfl; exact residueClass_nonneg a n])
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) ?_
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) hx.1.le
  linarith [hC hx]

/-- **Dirichlet Prime-in-AP Reciprocal Divergence**: for $q \ne 0$ and invertible
$a \in (\mathbb{Z}/q\mathbb{Z})^\times$, $\sum_{p \equiv a \pmod{q}} 1 / p$ diverges. -/
theorem not_summable_one_div_prime_natCast_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun p : {p : ℕ // p.Prime ∧ (p : ZMod q) = a} ↦ (1 : ℝ) / (p : ℝ)) := by
  intro hsum_sub
  let P : Set ℕ := {p : ℕ | p.Prime ∧ (p : ZMod q) = a}
  have hsum_ind : Summable (P.indicator fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    summable_subtype_iff_indicator.mp hsum_sub
  let Sval : ℝ := ∑' n : ℕ, P.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) n
  obtain ⟨B, hB⟩ := residueClass_prime_tsum_lower_bound ha
  let x : ℕ → ℝ := fun k ↦ 1 + (2 : ℝ)⁻¹ ^ k
  let w : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1)
  let f : ℕ → ℕ → ℝ := fun k n ↦
    w k * ((if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (x k))
  have hx_mem : ∀ k : ℕ, x k ∈ Set.Ioc 1 2 := fun k ↦
    ⟨by dsimp [x]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity],
     by dsimp [x]; linarith [pow_le_one₀ (n := k) (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)]⟩
  have hf_sum : ∀ k : ℕ, Summable (f k) := fun k ↦
    (summable_residueClass_prime_rpow a (hx_mem k).1).mul_left (w k)
  have hbound : ∀ K : ℕ, (K : ℝ) * ((q.totient : ℝ)⁻¹ / 2) - max B 0 ≤ Sval := fun K ↦ by
    have hw_sum : ∑ k ∈ Finset.range K, w k ≤ 1 := by
      have heq : ∑ k ∈ Finset.range K, w k =
          ∑ k ∈ Finset.range K, ((2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ (k + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; rw [pow_succ]; ring
      rw [heq, Finset.sum_range_sub' (fun k ↦ (2 : ℝ)⁻¹ ^ k) K, pow_zero]
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ K by positivity]
    have hterm : ∀ k : ℕ, (q.totient : ℝ)⁻¹ / 2 - w k * B ≤ ∑' n : ℕ, f k n := fun k ↦ by
      have hstep :=
        mul_le_mul_of_nonneg_left (hB (hx_mem k)) (show 0 ≤ w k by dsimp [w]; positivity)
      have hmul_val : w k * ((q.totient : ℝ)⁻¹ / (x k - 1) - B) =
          (q.totient : ℝ)⁻¹ / 2 - w k * B := by
        have hpow : (2 : ℝ)⁻¹ ^ k ≠ 0 := by positivity
        dsimp [w, x]; rw [add_sub_cancel_left, pow_succ, mul_sub]; field_simp [hpow]
      rwa [hmul_val, ← tsum_mul_left] at hstep
    have hsum_step := Finset.sum_le_sum (s := Finset.range K) fun k _ ↦ hterm k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul] at hsum_step
    have hB_le : (∑ k ∈ Finset.range K, w k) * B ≤ max B 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left B 0)
        (Finset.sum_nonneg fun k _ ↦ by dsimp [w]; positivity)).trans
        ((mul_le_mul_of_nonneg_right hw_sum (le_max_right B 0)).trans_eq (one_mul _))
    have hpt : ∀ n : ℕ, ∑ k ∈ Finset.range K, f k n ≤
        P.indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n := fun n ↦ by
      by_cases hn : n ∈ P
      · rw [Set.indicator_of_mem hn]
        obtain ⟨hnp, hna⟩ := hn
        have hmem : n ∈ {m : ℕ | (m : ZMod q) = a} := hna
        rw [Finset.sum_congr rfl fun k _ ↦ show f k n =
            ((2 : ℝ)⁻¹ ^ (k + 1)) * (Real.log n / (n : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ k)) by
          dsimp only [f, w, x]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hnp h, residueClass,
            Set.indicator_of_mem hmem, vonMangoldt_apply_prime hnp]]
        exact rpow_term_bound_of_prime hnp K
      · rw [Set.indicator_of_notMem hn, Finset.sum_eq_zero]
        intro k _; dsimp only [f]
        by_cases hnp : n.Prime
        · have hna : n ∉ {m : ℕ | (m : ZMod q) = a} := fun h ↦ hn ⟨hnp, h⟩
          simp [hnp, residueClass, Set.indicator_of_notMem hna]
        · simp [hnp]
    have hlow : (K : ℝ) * ((q.totient : ℝ)⁻¹ / 2) - max B 0 ≤
        ∑ k ∈ Finset.range K, ∑' n : ℕ, f k n := by linarith
    exact hlow.trans ((Summable.tsum_finsetSum fun k _ ↦ hf_sum k).symm ▸
      (summable_sum fun k _ ↦ hf_sum k).tsum_le_tsum hpt hsum_ind)
  have hc_pos : 0 < (q.totient : ℝ)⁻¹ / 2 := by
    have := Nat.totient_pos.mpr (NeZero.pos q); positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((Sval + max B 0) / ((q.totient : ℝ)⁻¹ / 2))
  linarith [hbound K, (div_lt_iff₀ hc_pos).mp hK]

/-- Tail version: deleting primes below $N$ leaves $\sum_{p \ge N,\, p \equiv a \pmod{q}} 1/p$
divergent. -/
theorem not_summable_one_div_prime_ge_natCast_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (N : ℕ) :
    ¬ Summable (fun p : {p : ℕ // N ≤ p ∧ p.Prime ∧ (p : ZMod q) = a} ↦ (1 : ℝ) / (p : ℝ)) := by
  intro hsum
  apply not_summable_one_div_prime_natCast_eq ha
  let P_all : Set ℕ := {p : ℕ | p.Prime ∧ (p : ZMod q) = a}
  let P_ge : Set ℕ := {p : ℕ | N ≤ p ∧ p.Prime ∧ (p : ZMod q) = a}
  let P_lt : Set ℕ := {p : ℕ | p < N ∧ p.Prime ∧ (p : ZMod q) = a}
  have h_lt : Summable (P_lt.indicator fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    summable_of_hasFiniteSupport
      (((Set.finite_Iio N).subset (t := P_lt) fun _ hp ↦ hp.1).subset Set.support_indicator_subset)
  have hdisj : Disjoint P_ge P_lt :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h2.1 (not_lt_of_ge h1.1)
  have hunion : P_ge ∪ P_lt = P_all := by
    ext n; simp only [Set.mem_union, Set.mem_ofPred_eq, P_ge, P_lt, P_all]
    exact ⟨fun h ↦ h.elim (fun h ↦ h.2) (fun h ↦ h.2),
      fun h ↦ (lt_or_ge n N).elim (fun hlt ↦ Or.inr ⟨hlt, h⟩) (fun hge ↦ Or.inl ⟨hge, h⟩)⟩
  refine (summable_subtype_iff_indicator (s := P_all) (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))).mpr ?_
  rw [← hunion, Set.indicator_union_of_disjoint hdisj]
  exact (summable_subtype_iff_indicator.mp hsum).add h_lt

/-- Modular-arithmetic form: if $q \ne 0$ and $\gcd(r, q) = 1$, then
$\sum_{p \equiv r \pmod{q}} 1 / p$ diverges. -/
theorem not_summable_one_div_prime_modEq {q r : ℕ} (hq : q ≠ 0) (hcop : Nat.Coprime r q) :
    ¬ Summable (fun p : {p : ℕ // p.Prime ∧ p ≡ r [MOD q]} ↦ (1 : ℝ) / (p : ℝ)) := by
  have : NeZero q := ⟨hq⟩
  intro hsum
  apply not_summable_one_div_prime_natCast_eq ((ZMod.isUnit_iff_coprime r q).mpr hcop)
  exact ((Equiv.subtypeEquivRight fun p ↦ and_congr_right fun _ ↦
    ZMod.natCast_eq_natCast_iff p r q).summable_iff (f := fun p ↦ (1 : ℝ) / (p.val : ℝ))).mpr hsum

end DirichletPrimesInAP

/-! ### Part 6: High-level density-1 sieve theorems -/

section DensityOneSieve

/-- **Multi-residue CRT Density-1 Sieve**: for pairwise coprime $m_x \ne 0$, if $S$ contains
progressions $\{m_x k + b_{x, j}\}$ ($j \in t_x$) with distinct residues mod $m_x$ and
$\sum_x |t_x| / m_x = \infty$, then $S$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_one_of_pairwise_coprime_ranges {α κ : Type*} {m : α → ℕ}
    (hm : ∀ x, m x ≠ 0) (hcop : Pairwise fun x y ↦ Nat.Coprime (m x) (m y))
    (t : α → Finset κ) (b : α → κ → ℕ)
    (hinj : ∀ x, Set.InjOn (fun j ↦ (b x j : ZMod (m x))) (t x))
    (hdiv : ¬ Summable fun x : α ↦ ((t x).card : ℝ) / (m x : ℝ))
    {S : Set ℕ} (hsub : ∀ x, ∀ j ∈ t x, Set.range (fun k : ℕ ↦ m x * k + b x j) ⊆ S) :
    HasAsymptoticDensity S 1 := by
  classical
  refine hasAsymptoticDensity_one_of_forall_lt fun ε hε ↦ ?_
  have hf1 : ∀ x : α, ((t x).card : ℝ) / (m x : ℝ) ≤ 1 := fun x ↦ by
    have : NeZero (m x) := ⟨hm x⟩
    have hcard_le : (t x).card ≤ m x := by
      rw [← Finset.card_image_of_injOn (hinj x)]
      simpa [ZMod.card] using Finset.card_le_univ ((t x).image fun j ↦ (b x j : ZMod (m x)))
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)
  obtain ⟨s, hs⟩ := exists_finset_prod_one_sub_lt_of_not_summable
    (fun x ↦ by positivity) hf1 hdiv hε
  refine ⟨⋃ x ∈ s, ⋃ j ∈ t x, Set.range (fun k : ℕ ↦ m x * k + b x j),
    Set.iUnion₂_subset fun x _ ↦ Set.iUnion₂_subset fun j hj ↦ hsub x j hj,
    1 - ∏ x ∈ s, (1 - ((t x).card : ℝ) / (m x : ℝ)),
    hasAsymptoticDensity_biUnion_range_mul_add s t (fun x _ ↦ hm x)
      (fun x _ y _ hxy ↦ hcop hxy) b (fun x _ ↦ hinj x), by linarith⟩

/-- **Cardinality-indexed Multi-residue Density-1 Sieve**: for pairwise coprime $m_x \ne 0$ and
$r_x \in \mathbb{N}$ with $\sum_x r_x / m_x = \infty$, if $S$ contains $r_x$ incongruent
progressions mod $m_x$ for each $x$, then $S$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_one_of_pairwise_coprime_finset_residues {α : Type*} {m : α → ℕ}
    (hm : ∀ x, m x ≠ 0) (hcop : Pairwise fun x y ↦ Nat.Coprime (m x) (m y)) (r : α → ℕ)
    (hdiv : ¬ Summable fun x : α ↦ (r x : ℝ) / (m x : ℝ)) {S : Set ℕ}
    (hcov : ∀ x, ∃ t : Finset ℕ, t.card = r x ∧
      Set.InjOn (fun b : ℕ ↦ (b : ZMod (m x))) (t : Set ℕ) ∧
      ∀ b ∈ t, Set.range (fun k : ℕ ↦ m x * k + b) ⊆ S) :
    HasAsymptoticDensity S 1 := by
  choose t hcard hinj hsub using hcov
  exact hasAsymptoticDensity_one_of_pairwise_coprime_ranges hm hcop t (fun _ b ↦ b) hinj
    (by simpa only [hcard] using hdiv) hsub

/-- **Single-residue Pairwise-Coprime Density-1 Sieve**: if $(m_x)$ are pairwise coprime nonzero
moduli with $\sum_x 1 / m_x = \infty$ and each $m_x$ admits a progression in $S$, then
$S$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_one_of_pairwise_coprime_single_range {α : Type*} {m : α → ℕ}
    (hm : ∀ x, m x ≠ 0) (hcop : Pairwise fun x y ↦ Nat.Coprime (m x) (m y))
    (hdiv : ¬ Summable fun x : α ↦ (1 : ℝ) / (m x : ℝ)) {S : Set ℕ}
    (hcov : ∀ x, ∃ b : ℕ, Set.range (fun k : ℕ ↦ m x * k + b) ⊆ S) :
    HasAsymptoticDensity S 1 := by
  choose b hb using hcov
  exact hasAsymptoticDensity_one_of_pairwise_coprime_ranges hm hcop
    (fun _ ↦ ({()} : Finset Unit)) (fun x _ ↦ b x)
    (fun _ u₁ _ u₂ _ _ ↦ Subsingleton.elim u₁ u₂) (by simpa using hdiv) (fun x _ _ ↦ hb x)

/-- **Dirichlet Prime-AP Density-1 Sieve (`ZMod` form)**: if $q \ne 0$, $a$ is a unit in
$\mathbb{Z}/q\mathbb{Z}$, and all sufficiently large primes $p$ with $(p : \mathbb{Z}/q\mathbb{Z})
= a$ admit a shift $b_p$ with $\{p k + b_p\} \subseteq S$, then $S$ has asymptotic density $1$. -/
theorem hasAsymptoticDensity_one_of_forall_large_prime_natCast_eq {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) {S : Set ℕ}
    (hS : ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → (p : ZMod q) = a →
      ∃ b : ℕ, Set.range (fun k : ℕ ↦ p * k + b) ⊆ S) :
    HasAsymptoticDensity S 1 := by
  obtain ⟨N, hN⟩ := hS
  exact hasAsymptoticDensity_one_of_pairwise_coprime_single_range
    (α := {p : ℕ // N ≤ p ∧ p.Prime ∧ (p : ZMod q) = a}) (m := fun p ↦ p.val)
    (fun p ↦ p.property.2.1.ne_zero)
    (fun p₁ p₂ hne ↦ (Nat.coprime_primes p₁.property.2.1 p₂.property.2.1).mpr fun h ↦ hne
        (Subtype.ext h))
    (not_summable_one_div_prime_ge_natCast_eq ha N)
        (fun p ↦ hN p.val p.property.1 p.property.2.1 p.property.2.2)

/-- **Dirichlet Prime-AP Density-1 Sieve (`ModEq` form)**: if $q \ne 0$, $\gcd(\beta, q) = 1$, and
all sufficiently large primes $p \equiv \beta \pmod{q}$ admit $\{p k + b_p\} \subseteq S$, then
$S$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_one_of_forall_large_prime_modEq {q β : ℕ} (hq : q ≠ 0)
    (hcop : Nat.Coprime β q) {S : Set ℕ}
    (hS : ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → p ≡ β [MOD q] →
      ∃ b : ℕ, Set.range (fun k : ℕ ↦ p * k + b) ⊆ S) :
    HasAsymptoticDensity S 1 := by
  have : NeZero q := ⟨hq⟩
  obtain ⟨N, hN⟩ := hS
  exact hasAsymptoticDensity_one_of_forall_large_prime_natCast_eq
    ((ZMod.isUnit_iff_coprime β q).mpr hcop)
    ⟨N, fun p hpN hpp hcast ↦ hN p hpN hpp ((ZMod.natCast_eq_natCast_iff p β q).mp hcast)⟩

end DensityOneSieve

/-! ### Part 7: Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: $\{2 t \mid t \in \mathbb{N}\} \cup \{3 t \mid t \in \mathbb{N}\}$ has
asymptotic natural density $1 - (1 - 1/2)(1 - 1/3) = 2 / 3$. -/
theorem hasAsymptoticDensity_union_range_two_three :
    HasAsymptoticDensity
      ((Set.range fun t : ℕ ↦ 2 * t) ∪ (Set.range fun t : ℕ ↦ 3 * t)) (2 / 3) := by
  have hcop : (({2, 3} : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
    intro i hi j hj hij
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | exact absurd rfl hij | decide
  have h := hasAsymptoticDensity_biUnion_range_mul_add_single ({2, 3} : Finset ℕ) (a := fun i ↦ i)
    (by decide) hcop (fun _ ↦ 0)
  have hset : (⋃ i ∈ ({2, 3} : Finset ℕ), Set.range fun k : ℕ ↦ i * k + 0) =
      (Set.range fun t : ℕ ↦ 2 * t) ∪ (Set.range fun t : ℕ ↦ 3 * t) := by
    ext n; simp [add_zero]
  have hval : (1 : ℝ) - ∏ i ∈ ({2, 3} : Finset ℕ), (1 - 1 / (i : ℝ)) = 2 / 3 := by
    rw [Finset.prod_pair (by decide)]; norm_num
  rwa [hset, hval] at h

/-- The progressions $\{2 t + 2 \mid t \in \mathbb{N}\}$ and $\{2 t + 4 \mid t \in \mathbb{N}\}$
are distinct subsets of $\mathbb{N}$. -/
theorem distinct_range_two_add_two_and_four :
    (Set.range fun t : ℕ ↦ 2 * t + 2) ≠ (Set.range fun t : ℕ ↦ 2 * t + 4) := fun heq ↦ by
  have h2 : 2 ∈ Set.range fun t : ℕ ↦ 2 * t + 2 := ⟨0, rfl⟩
  rw [heq] at h2; rcases h2 with ⟨t, ht⟩; dsimp only at ht; omega

/-- Both $\{2 t + 2 \mid t \in \mathbb{N}\}$ and $\{2 t + 4 \mid t \in \mathbb{N}\}$ lie inside
$\{n \in \mathbb{N} \mid 0 < n\}$. -/
theorem union_range_two_add_two_four_subset_pos :
    ((Set.range fun t : ℕ ↦ 2 * t + 2) ∪ (Set.range fun t : ℕ ↦ 2 * t + 4)) ⊆
      {n : ℕ | 0 < n} := by
  rintro n (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> simp only [Set.mem_ofPred_eq] <;> omega

/-- The union $\{2 t + 2 \mid t \in \mathbb{N}\} \cup \{2 t + 4 \mid t \in \mathbb{N}\}$ has
asymptotic natural density $1 / 2$. -/
theorem hasAsymptoticDensity_union_range_two_add_two_four :
    HasAsymptoticDensity
      ((Set.range fun t : ℕ ↦ 2 * t + 2) ∪ (Set.range fun t : ℕ ↦ 2 * t + 4)) (1 / 2) := by
  have hunion : (Set.range fun t : ℕ ↦ 2 * t + 2) ∪ (Set.range fun t : ℕ ↦ 2 * t + 4) =
      Set.range fun t : ℕ ↦ 2 * t + 2 := by
    ext n; simp only [Set.mem_union, Set.mem_range]
    exact ⟨fun h ↦ h.elim id fun ⟨t, ht⟩ ↦ ⟨t + 1, by omega⟩, Or.inl⟩
  rw [hunion]; simpa using hasAsymptoticDensity_range_mul_add (by decide : 2 ≠ 0) 2

/-- Sharpness witness: although $\{2 t + 2\}$ and $\{2 t + 4\}$ are distinct progressions of modulus
$2$ inside $\{n \mid 0 < n\}$, their union has density $1 / 2 \ne 1$. -/
theorem not_hasAsymptoticDensity_union_range_two_add_two_four_one :
    ¬ HasAsymptoticDensity
      ((Set.range fun t : ℕ ↦ 2 * t + 2) ∪ (Set.range fun t : ℕ ↦ 2 * t + 4)) 1 := fun h1 ↦ by
  have h := h1.unique hasAsymptoticDensity_union_range_two_add_two_four; norm_num at h

end Witnesses

end ProbabilityTheory
