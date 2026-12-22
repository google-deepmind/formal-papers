module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import PaperLib.Dynamics.Ergodic.UnrestrictedErdosProgression
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lower Natural Density and Unrestricted Sumsets in Dense Subsets of the Naturals

Lower natural density (`Dynamics.lowerNaturalDensity`) on `Set ℕ`, the double-dilation preimage
lower bound `2 * d̲(A) - 1 ≤ d̲({n | 2 * n ∈ A})`, unconditional base cases and sharpness
counterexamples, and proofs under standard Lean axioms of the Kousek-Radić theorems (2025) on
infinite unrestricted sumsets `B + B + t` (`t ∈ {0, 1}` above lower density `1 / 2`) and `B + B`
(above lower density `3 / 4`).

## Main definitions

- `Dynamics.lowerNaturalDensity`

## Main results

- `Dynamics.lowerNaturalDensity_def`,
  `Dynamics.isBoundedUnder_ge_prefixCardIcc_div`,
  `Dynamics.isCoboundedUnder_ge_prefixCardIcc_div`,
  `Dynamics.lowerNaturalDensity_nonneg`, `Dynamics.lowerNaturalDensity_le_upperNaturalDensity`,
  `Dynamics.lowerNaturalDensity_le_one`, `Dynamics.lowerNaturalDensity_empty`,
  `Dynamics.lowerNaturalDensity_univ`, `Dynamics.lowerNaturalDensity_mono`,
  `Dynamics.lowerNaturalDensity_diff_zero`.
- `Dynamics.two_mul_lowerNaturalDensity_sub_one_le_preimage_two_mul`: double-dilation lower bound
  `2 * lowerNaturalDensity A - 1 ≤ lowerNaturalDensity {n : ℕ | 2 * n ∈ A}`.
- `Nat.exists_infinite_add_subset_multiples`: infinite unrestricted sumsets in
  `{n : ℕ | m ∣ n}` for every `m ≥ 1`.
- `Nat.lowerNaturalDensity_setOf_odd`, `Nat.not_exists_infinite_add_subset_odd`: parity sharpness
  at lower density `1 / 2` for unshifted `B + B ⊆ A`.
- `Nat.lowerNaturalDensity_range_four_pow`,
  `Nat.not_exists_infinite_add_shift_subset_range_four_pow`: lacunary zero-density sharpness
  refuting `B + B + t ⊆ A` for all shifts `t : ℕ`.
- `Nat.kousek_radic_unrestricted_sumset_shift_of_one_half_lt`: Kousek-Radić (2025) shifted
  unrestricted sumset theorem above lower density `1 / 2`.
- `Nat.kousek_radic_unrestricted_sumset_of_three_quarters_lt`: Kousek-Radić (2025) unshifted
  unrestricted sumset theorem above lower density `3 / 4` via double-dilation preimages.

## References

- Ioannis Kousek and Tristán Radić, *Infinite unrestricted sumsets of the form B + B in sets with
  large density*, Bulletin of the London Mathematical Society **57** (2025), no. 1, 48–68,
  Theorems 1.2 and 1.3.
* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

public section

namespace Dynamics

section LowerNaturalDensity

/-- The lower natural density
$\underline{d}(A) = \liminf_{N \to \infty} |A \cap \{1, \dots, N\}| / N$ of a subset
$A \subseteq \mathbb{N}$. -/
@[expose] noncomputable def lowerNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop

/-- Unfolding equation expressing `lowerNaturalDensity A` as the `Filter.liminf` of
`(prefixCardIcc A N : ℝ) / (N : ℝ)` along `Filter.atTop`. -/
lemma lowerNaturalDensity_def (A : Set ℕ) :
    lowerNaturalDensity A =
      Filter.liminf (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop :=
  rfl

/-- Explicit lower-boundedness guard for `Filter.liminf` of `(prefixCardIcc A N : ℝ) / (N : ℝ)` on
conditionally complete `ℝ`. -/
theorem isBoundedUnder_ge_prefixCardIcc_div (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, prefixCardIcc_div_nonneg A⟩

/-- Explicit coboundedness guard for `Filter.liminf` of `(prefixCardIcc A N : ℝ) / (N : ℝ)` on
conditionally complete `ℝ`. -/
theorem isCoboundedUnder_ge_prefixCardIcc_div (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (prefixCardIcc_div_le_one A)

/-- Lower natural density is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem lowerNaturalDensity_nonneg (A : Set ℕ) : 0 ≤ lowerNaturalDensity A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCardIcc_div A)
    (Filter.Eventually.of_forall (prefixCardIcc_div_nonneg A))

/-- Lower natural density never exceeds upper natural density. -/
theorem lowerNaturalDensity_le_upperNaturalDensity (A : Set ℕ) :
    lowerNaturalDensity A ≤ upperNaturalDensity A :=
  Filter.liminf_le_limsup (isBoundedUnder_prefixCardIcc_div A)
    (isBoundedUnder_ge_prefixCardIcc_div A)

/-- Lower natural density is at most $1$ for every $A \subseteq \mathbb{N}$. -/
theorem lowerNaturalDensity_le_one (A : Set ℕ) : lowerNaturalDensity A ≤ 1 :=
  (lowerNaturalDensity_le_upperNaturalDensity A).trans (upperNaturalDensity_le_one A)

/-- The empty set has lower natural density $0$. -/
@[simp]
theorem lowerNaturalDensity_empty : lowerNaturalDensity ∅ = 0 := by
  simp [lowerNaturalDensity_def]

/-- The full set $\mathbb{N}$ has lower natural density $1$. -/
@[simp]
theorem lowerNaturalDensity_univ : lowerNaturalDensity Set.univ = 1 := by
  rw [lowerNaturalDensity_def]
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (prefixCardIcc Set.univ N : ℝ) / (N : ℝ) = 1 := by
    refine (Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [prefixCardIcc_univ, div_self hpos.ne']
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- Monotonicity of lower natural density under set inclusion. -/
theorem lowerNaturalDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    lowerNaturalDensity A ≤ lowerNaturalDensity B := by
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ ?_)
    (isBoundedUnder_ge_prefixCardIcc_div A) (isCoboundedUnder_ge_prefixCardIcc_div B)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (prefixCardIcc_mono h N)) (Nat.cast_nonneg N)

/-- Removing $0$ from $A \subseteq \mathbb{N}$ leaves `lowerNaturalDensity` unchanged because
`prefixCardIcc` counts elements only in $\{1, \dots, N\}$. -/
theorem lowerNaturalDensity_diff_zero (A : Set ℕ) :
    lowerNaturalDensity (A \ {0}) = lowerNaturalDensity A := by
  have heq : ∀ N : ℕ, prefixCardIcc (A \ {0}) N = prefixCardIcc A N := fun N ↦ by
    rw [prefixCardIcc_def, prefixCardIcc_def]
    congr 1
    ext k
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hkA, _⟩, hk1, hkN⟩
      exact ⟨hkA, hk1, hkN⟩
    · rintro ⟨hkA, hk1, hkN⟩
      exact ⟨⟨hkA, by omega⟩, hk1, hkN⟩
  simp_rw [lowerNaturalDensity_def, heq]

private lemma prefixCardIcc_two_mul_le (A : Set ℕ) (N : ℕ) :
    prefixCardIcc A (2 * N) ≤ prefixCardIcc {n : ℕ | 2 * n ∈ A} N + N := by
  let Seven : Set ℕ := {m ∈ A ∩ Set.Icc 1 (2 * N) | Even m}
  let Sodd : Set ℕ := {m ∈ Set.Icc 1 (2 * N) | Odd m}
  have hfin_Icc : (Set.Icc 1 (2 * N)).Finite := Set.finite_Icc 1 (2 * N)
  have hsub : A ∩ Set.Icc 1 (2 * N) ⊆ Seven ∪ Sodd := fun m ⟨hmA, hmIcc⟩ ↦ by
    rcases Nat.even_or_odd m with hev | hodd
    · exact Or.inl ⟨⟨hmA, hmIcc⟩, hev⟩
    · exact Or.inr ⟨hmIcc, hodd⟩
  have heven_le : Seven.ncard ≤ prefixCardIcc {n : ℕ | 2 * n ∈ A} N := by
    rw [prefixCardIcc_def]
    refine Set.ncard_le_ncard_of_injOn (· / 2) ?_ ?_
      ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
    · rintro m ⟨⟨hmA, hm1, hm2N⟩, r, rfl⟩
      have hdiv : (r + r) / 2 = r := by omega
      refine ⟨?_, ?_⟩
      · change 2 * ((r + r) / 2) ∈ A
        rw [hdiv, two_mul]
        exact hmA
      · rw [Set.mem_Icc, hdiv]
        omega
    · rintro m₁ ⟨_, r₁, rfl⟩ m₂ ⟨_, r₂, rfl⟩ hdiv
      dsimp only at hdiv
      omega
  have hodd_le : Sodd.ncard ≤ N := by
    calc Sodd.ncard ≤ (Set.Iio N).ncard := by
          refine Set.ncard_le_ncard_of_injOn (· / 2) ?_ ?_ (Set.finite_Iio N)
          · rintro m ⟨⟨_, hm2N⟩, r, rfl⟩
            rw [Set.mem_Iio]
            omega
          · rintro m₁ ⟨_, r₁, rfl⟩ m₂ ⟨_, r₂, rfl⟩ hdiv
            dsimp only at hdiv
            omega
      _ = prefixCard Set.univ N := by rw [prefixCard_def, Set.univ_inter]
      _ = N := prefixCard_univ N
  calc prefixCardIcc A (2 * N) = (A ∩ Set.Icc 1 (2 * N)).ncard := rfl
    _ ≤ (Seven ∪ Sodd).ncard :=
        Set.ncard_le_ncard hsub
          ((hfin_Icc.subset fun m (h : m ∈ Seven) ↦ h.1.2).union
            (hfin_Icc.subset fun m (h : m ∈ Sodd) ↦ h.1))
    _ ≤ Seven.ncard + Sodd.ncard := Set.ncard_union_le Seven Sodd
    _ ≤ prefixCardIcc {n : ℕ | 2 * n ∈ A} N + N := Nat.add_le_add heven_le hodd_le

/-- **Double-dilation lower bound**: for every subset $A \subseteq \mathbb{N}$, the lower natural
density of the dilation preimage $\{n \in \mathbb{N} \mid 2 n \in A\}$ satisfies
$2 \underline{d}(A) - 1 \le \underline{d}(\{n \in \mathbb{N} \mid 2 n \in A\})$. -/
theorem two_mul_lowerNaturalDensity_sub_one_le_preimage_two_mul (A : Set ℕ) :
    2 * lowerNaturalDensity A - 1 ≤ lowerNaturalDensity {n : ℕ | 2 * n ∈ A} := by
  let E : Set ℕ := {n : ℕ | 2 * n ∈ A}
  have hstep : ∀ N : ℕ, 1 ≤ N →
      2 * ((prefixCardIcc A (2 * N) : ℝ) / ((2 * N : ℕ) : ℝ)) - 1 ≤
        (prefixCardIcc E N : ℝ) / (N : ℝ) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hcomb : (prefixCardIcc A (2 * N) : ℝ) ≤ (prefixCardIcc E N : ℝ) + (N : ℝ) := by
      exact_mod_cast prefixCardIcc_two_mul_le A N
    have hdiv : (prefixCardIcc A (2 * N) : ℝ) / (N : ℝ) ≤
        (prefixCardIcc E N : ℝ) / (N : ℝ) + 1 := by
      calc (prefixCardIcc A (2 * N) : ℝ) / (N : ℝ)
          ≤ ((prefixCardIcc E N : ℝ) + (N : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hcomb hN_pos.le
        _ = (prefixCardIcc E N : ℝ) / (N : ℝ) + 1 := by rw [add_div, div_self hN_pos.ne']
    have htwo : 2 * ((prefixCardIcc A (2 * N) : ℝ) / ((2 * N : ℕ) : ℝ)) =
        (prefixCardIcc A (2 * N) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc,
        mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    linarith
  by_contra hlt
  have hlt_E : lowerNaturalDensity E < 2 * lowerNaturalDensity A - 1 := not_le.mp hlt
  let r : ℝ := ((lowerNaturalDensity E + 1) / 2 + lowerNaturalDensity A) / 2
  have hr_def : r = ((lowerNaturalDensity E + 1) / 2 + lowerNaturalDensity A) / 2 := rfl
  have hr_lt : r < Filter.liminf (fun M : ℕ ↦ (prefixCardIcc A M : ℝ) / (M : ℝ)) Filter.atTop := by
    rw [← lowerNaturalDensity_def]
    linarith [hr_def, hlt_E]
  have hev_lt : ∀ᶠ M : ℕ in Filter.atTop, r < (prefixCardIcc A M : ℝ) / (M : ℝ) :=
    Filter.eventually_lt_of_lt_liminf hr_lt (isBoundedUnder_ge_prefixCardIcc_div A)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_lt
  have hev_le : ∀ᶠ N : ℕ in Filter.atTop,
      2 * r - 1 ≤ (prefixCardIcc E N : ℝ) / (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨max M₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_right M₀ 1).trans hN
    have h2N : M₀ ≤ 2 * N := by
      have hM : M₀ ≤ N := (le_max_left M₀ 1).trans hN
      omega
    have hlt_2N := hM₀ (2 * N) h2N
    linarith [hstep N hN1]
  have hd_ge : 2 * r - 1 ≤ lowerNaturalDensity E :=
    Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCardIcc_div E) hev_le
  linarith [hr_def, hlt_E, hd_ge]

end LowerNaturalDensity

end Dynamics

namespace Nat

section BaseCasesAndSharpness

/-- **Unconditional multiples base case**: for every integer $m \ge 1$, the set
$\{n \in \mathbb{N} \mid m \mid n\}$ contains the unshifted unrestricted sumset $B + B$ of an
infinite subset $B \subseteq \{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem exists_infinite_add_subset_multiples {m : ℕ} (hm : 1 ≤ m) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ ∈ {n : ℕ | m ∣ n} := by
  refine ⟨Set.range (fun k : ℕ ↦ m * (k + 1)), ?_, ?_, ?_⟩
  · refine Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_
    have hk : k₁ + 1 = k₂ + 1 := Nat.eq_of_mul_eq_mul_left hm h
    omega
  · rintro _ ⟨k, rfl⟩
    exact Nat.mul_le_mul hm (Nat.succ_pos k)
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
    exact ⟨k₁ + 1 + (k₂ + 1), by ring⟩

private lemma prefixCardIcc_setOf_odd (N : ℕ) :
    Dynamics.prefixCardIcc {n : ℕ | Odd n} N = (N + 1) / 2 := by
  have heq : {n : ℕ | Odd n} ∩ Set.Icc 1 N =
      (fun k : ℕ ↦ 2 * k + 1) '' Set.Iio ((N + 1) / 2) := by
    ext m
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨⟨k, rfl⟩, _, hmN⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, by omega, by omega⟩
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun k₁ k₂ h ↦ by
    dsimp only at h
    omega
  rw [Dynamics.prefixCardIcc_def, heq, Set.ncard_image_of_injective _ hinj,
    ← Set.univ_inter (Set.Iio ((N + 1) / 2)), ← Dynamics.prefixCard_def, Dynamics.prefixCard_univ]

/-- The set of odd natural numbers has lower natural density equal to $1 / 2$. -/
theorem lowerNaturalDensity_setOf_odd :
    Dynamics.lowerNaturalDensity {n : ℕ | Odd n} = 1 / 2 := by
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ (Dynamics.prefixCardIcc {n : ℕ | Odd n} N : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    have herr : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / 2 + ((1 : ℝ) / 2) / (N : ℝ))
        Filter.atTop (nhds ((1 : ℝ) / 2)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat ((1 : ℝ) / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [prefixCardIcc_setOf_odd, div_le_div_iff₀ zero_lt_two hN_pos]
      have hnat : N ≤ ((N + 1) / 2) * 2 := by omega
      have hreal : (N : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) * 2 := by exact_mod_cast hnat
      linarith
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [prefixCardIcc_setOf_odd]
      have hnat : 2 * ((N + 1) / 2) ≤ N + 1 := by omega
      have hreal : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hnat
      calc (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ)
          ≤ (((N : ℝ) + 1) / 2) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hN_pos.le
        _ = (1 : ℝ) / 2 + ((1 : ℝ) / 2) / (N : ℝ) := by
            field_simp [hN_pos.ne']
  exact htend.liminf_eq

/-- **Parity sharpness at density $1 / 2$**: no infinite subset $B \subseteq \mathbb{N}$ satisfies
$B + B \subseteq \{n \in \mathbb{N} \mid \mathrm{Odd}(n)\}$, showing that unshifted $B + B$ fails
at lower density $1 / 2$ and that the shift $t \in \{0, 1\}$ is indispensable near $1 / 2$. -/
theorem not_exists_infinite_add_subset_odd :
    ¬ ∃ B : Set ℕ, B.Infinite ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ ∈ {n : ℕ | Odd n} := by
  rintro ⟨B, hBinf, hsum⟩
  obtain ⟨b, hb⟩ := hBinf.nonempty
  obtain ⟨k, hk⟩ := hsum b hb b hb
  omega

/-- The lacunary set $\{4^k \mid k \in \mathbb{N}\}$ of powers of $4$ has lower natural density
$0$. -/
theorem lowerNaturalDensity_range_four_pow :
    Dynamics.lowerNaturalDensity (Set.range (fun k : ℕ ↦ 4 ^ k)) = 0 := by
  let A : Set ℕ := Set.range (fun k : ℕ ↦ 4 ^ k)
  refine le_antisymm ?_ (Dynamics.lowerNaturalDensity_nonneg A)
  have hcount : ∀ m : ℕ, Dynamics.prefixCardIcc A (4 ^ m) ≤ m + 1 := fun m ↦ by
    have hsub : A ∩ Set.Icc 1 (4 ^ m) ⊆ (fun k : ℕ ↦ 4 ^ k) '' Set.Iic m := by
      rintro _ ⟨⟨k, rfl⟩, _, hk_le⟩
      refine ⟨k, ?_, rfl⟩
      rw [Set.mem_Iic]
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 4)).mp hk_le
    calc Dynamics.prefixCardIcc A (4 ^ m)
        ≤ ((fun k : ℕ ↦ 4 ^ k) '' Set.Iic m).ncard :=
          Set.ncard_le_ncard hsub ((Set.finite_Iic m).image _)
      _ ≤ (Set.Iic m).ncard := Set.ncard_image_le (Set.finite_Iic m)
      _ = m + 1 := by
          have hiic : Set.Iic m = Set.Iio (m + 1) := by ext x; simp
          rw [hiic, ← Set.univ_inter (Set.Iio (m + 1)), ← Dynamics.prefixCard_def,
            Dynamics.prefixCard_univ]
  have h2pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      calc m + 1 + 1 ≤ 2 ^ m + 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by ring
  by_contra hpos
  push Not at hpos
  have hhalf_lt : Dynamics.lowerNaturalDensity A / 2 <
      Filter.liminf (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop := by
    rw [← Dynamics.lowerNaturalDensity_def]
    exact half_lt_self hpos
  have hev := Filter.eventually_lt_of_lt_liminf hhalf_lt
    (Dynamics.isBoundedUnder_ge_prefixCardIcc_div A)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N₀ : ℝ) (2 / Dynamics.lowerNaturalDensity A))
  have hmN₀ : N₀ ≤ 4 ^ m := by
    have h1 : (N₀ : ℝ) < m := (le_max_left _ _).trans_lt hm
    have h2 : N₀ ≤ m := by exact_mod_cast h1.le
    exact h2.trans (by have := h2pow m; calc m ≤ 2 ^ m := by omega
      _ ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m)
  have hlt := hN₀ (4 ^ m) hmN₀
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have h4_pos : (0 : ℝ) < (4 ^ m : ℕ) := by positivity
  have hprod : ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ ((4 ^ m : ℕ) : ℝ) := by
    have hnat : (m + 1) * (m + 1) ≤ 4 ^ m :=
      (Nat.mul_le_mul (h2pow m) (h2pow m)).trans_eq (by rw [← mul_pow]; rfl)
    exact_mod_cast hnat
  have hbound : (Dynamics.prefixCardIcc A (4 ^ m) : ℝ) / ((4 ^ m : ℕ) : ℝ) ≤
      1 / ((m : ℝ) + 1) := by
    have hc : (Dynamics.prefixCardIcc A (4 ^ m) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcount m
    refine (div_le_div_of_nonneg_right hc h4_pos.le).trans ?_
    rw [div_le_div_iff₀ h4_pos hm_pos]
    linarith
  have hd_gt : 2 / Dynamics.lowerNaturalDensity A < (m : ℝ) + 1 :=
    ((le_max_right _ _).trans_lt hm).trans (by linarith)
  have hsmall : 1 / ((m : ℝ) + 1) < Dynamics.lowerNaturalDensity A / 2 := by
    rw [div_lt_div_iff₀ hm_pos zero_lt_two]
    linarith [(div_lt_iff₀ hpos).mp hd_gt]
  linarith

/-- **Zero-density sharpness for arbitrary shifts**: for the lacunary set
$A = \{4^k \mid k \in \mathbb{N}\}$ of lower natural density $0$, there do not exist an infinite
subset $B \subseteq \mathbb{N}$ and a shift $t \in \mathbb{N}$ satisfying $B + B + t \subseteq A$.
-/
theorem not_exists_infinite_add_shift_subset_range_four_pow :
    ¬ ∃ B : Set ℕ, B.Infinite ∧
      ∃ t : ℕ, ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ + t ∈ Set.range (fun k : ℕ ↦ 4 ^ k) := by
  rintro ⟨B, hBinf, t, hsum⟩
  obtain ⟨b₀, hb₀⟩ := hBinf.nonempty
  obtain ⟨b, hbB, hbnb⟩ := (hBinf.sdiff (Set.finite_Iic b₀)).nonempty
  have hb_gt : b₀ < b := not_le.mp hbnb
  obtain ⟨a, ha⟩ := hsum b₀ hb₀ b hbB
  obtain ⟨c, hc⟩ := hsum b hbB b hbB
  dsimp only at ha hc
  have hlt_pow : 4 ^ a < 4 ^ c := by omega
  have hac : a + 1 ≤ c :=
    Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp hlt_pow)
  have hpow_le : 4 ^ (a + 1) ≤ 4 ^ c := Nat.pow_le_pow_right (by norm_num) hac
  rw [pow_succ, ha, hc] at hpow_le
  omega

end BaseCasesAndSharpness

section KousekRadicTheorems

/-- **Kousek-Radić Shifted Unrestricted Sumset Theorem** (Kousek and Radić 2025,
*Bull. Lond. Math. Soc.* 57, no. 1, 48-68, Theorem 1.3): every subset $A \subseteq \mathbb{N}$ with
lower natural density strictly greater than $1 / 2$ contains $B + B + t$ for some infinite subset
$B \subseteq \{n \in \mathbb{N} \mid 1 \le n\}$ and some shift $t \in \{0, 1\}$. -/
theorem kousek_radic_unrestricted_sumset_shift_of_one_half_lt {A : Set ℕ}
    (hA : (1 : ℝ) / 2 < Dynamics.lowerNaturalDensity A) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧
      ∃ t : ℕ, t ≤ 1 ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ + t ∈ A :=
  PaperLib.MeasureTheory.exists_infinite_unrestricted_add_shift_of_lowerNaturalDensity_gt_half hA

/-- **Kousek-Radić Unshifted Unrestricted Sumset Theorem** (Kousek and Radić 2025,
*Bull. Lond. Math. Soc.* 57, no. 1, 48-68, Theorem 1.2): every subset $A \subseteq \mathbb{N}$ with
lower natural density strictly greater than $3 / 4$ contains $B + B$ for some infinite subset
$B \subseteq \{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem kousek_radic_unrestricted_sumset_of_three_quarters_lt {A : Set ℕ}
    (hA : (3 : ℝ) / 4 < Dynamics.lowerNaturalDensity A) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ ∈ A := by
  have hpre : (1 : ℝ) / 2 < Dynamics.lowerNaturalDensity {n : ℕ | 2 * n ∈ A} := by
    have hdil := Dynamics.two_mul_lowerNaturalDensity_sub_one_le_preimage_two_mul A
    linarith
  obtain ⟨B₀, hB₀_inf, hB₀_pos, t, ht, hsum⟩ :=
    kousek_radic_unrestricted_sumset_shift_of_one_half_lt hpre
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · refine ⟨(fun b ↦ 2 * b) '' B₀, hB₀_inf.image fun b₁ _ b₂ _ h ↦ by omega, ?_, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      dsimp only
      have := hB₀_pos b hb
      omega
    · rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
      have hmem : 2 * (b₁ + b₂ + 0) ∈ A := hsum b₁ hb₁ b₂ hb₂
      rwa [show 2 * b₁ + 2 * b₂ = 2 * (b₁ + b₂ + 0) by ring]
  · refine ⟨(fun b ↦ 2 * b + 1) '' B₀, hB₀_inf.image fun b₁ _ b₂ _ h ↦ by omega, ?_, ?_⟩
    · rintro _ ⟨b, _, rfl⟩
      dsimp only
      omega
    · rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
      have hmem : 2 * (b₁ + b₂ + 1) ∈ A := hsum b₁ hb₁ b₂ hb₂
      rwa [show (2 * b₁ + 1) + (2 * b₂ + 1) = 2 * (b₁ + b₂ + 1) by ring]

end KousekRadicTheorems

end Nat
