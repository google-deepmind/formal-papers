module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Symmetric Upper Density and Intersective Sets of Integers

This module develops the symmetric integer-interval upper density (`Int.symmUpperDensity`) and
intersective subsets of $\mathbb{Z}$ (`Int.IsIntersective`), providing boundedness guards, lattice
density evaluations, monotonicity and zero-removal equivalences, and divisibility necessity for
intersective sets.

## Main declarations

* `Int.symmUpperDensity`, `Int.symmUpperDensity_def`: symmetric integer-interval upper density
  $\overline{d}(T) = \limsup_{N \to \infty} |T \cap [-N, N]| / (2N + 1)$.
* `Int.isBoundedUnder_le_symmUpperDensity`, `Int.isBoundedUnder_ge_symmUpperDensity`,
  `Int.isCoboundedUnder_le_symmUpperDensity`, `Int.isCoboundedUnder_ge_symmUpperDensity`:
  explicit `Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` guards for `Filter.limsup` on
  `ℝ`.
* `Int.symmUpperDensity_nonneg`, `Int.symmUpperDensity_le_one`, `Int.symmUpperDensity_mono`,
  `Int.symmUpperDensity_mul_range`: bounds, monotonicity, and exact density $1/m$ for $m\mathbb{Z}$
  ($m \ge 1$).
* `Int.IsIntersective`, `Int.isIntersective_iff`, `Int.IsIntersective.mono`,
  `Int.isIntersective_insert_zero_iff`, `Int.isIntersective_diff_singleton_zero_iff`,
  `Int.not_isIntersective_singleton_zero`, `Int.IsIntersective.exists_dvd`: intersective sets of
  integers, basic permanence, non-vacuity, and existence of nonzero multiples of every $m \ge 1$.

## References

* Bhawesh Mishra, *Minimally Intersective Polynomials with Arbitrarily Many Quadratic Factors*,
  arXiv:2102.09129 (2021) (source licensed under CC BY 4.0).
-/

namespace Int

private lemma card_Icc_neg_natCast (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc, show (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

private lemma symmIntervalRatio_nonneg (T : Set ℤ) [DecidablePred (· ∈ T)] (N : ℕ) :
    0 ≤ (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma symmIntervalRatio_le_one (T : Set ℤ) [DecidablePred (· ∈ T)] (N : ℕ) :
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ≤ 1 := by
  rw [div_le_one (Nat.cast_pos.mpr (by omega))]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_Icc_neg_natCast N)

public section

/-- Symmetric integer-interval upper density
$\overline{d}(T) = \limsup_{N \to \infty} \frac{|T \cap [-N, N]|}{2 N + 1}$ of $T \subseteq
\mathbb{Z}$. -/
@[expose] noncomputable def symmUpperDensity (T : Set ℤ) : ℝ :=
  Filter.limsup
    (fun N : ℕ ↦
      ((@Finset.filter ℤ (· ∈ T) (Classical.decPred _)
        (Finset.Icc (-(N : ℤ)) (N : ℤ))).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
    Filter.atTop

/-- Definitional unfolding of `Int.symmUpperDensity` using any decidable membership predicate. -/
theorem symmUpperDensity_def (T : Set ℤ) [DecidablePred (· ∈ T)] :
    symmUpperDensity T =
      Filter.limsup (fun N : ℕ ↦
        (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
        Filter.atTop := by
  rw [symmUpperDensity]; congr 1; ext N; rw [Finset.filter_congr_decidable]

/-- Upper boundedness guard for the symmetric density ratios of $T \subseteq \mathbb{Z}$. -/
theorem isBoundedUnder_le_symmUpperDensity (T : Set ℤ) [DecidablePred (· ∈ T)] :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
      (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (symmIntervalRatio_le_one T))⟩

/-- Lower boundedness guard for the symmetric density ratios of $T \subseteq \mathbb{Z}$. -/
theorem isBoundedUnder_ge_symmUpperDensity (T : Set ℤ) [DecidablePred (· ∈ T)] :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun N : ℕ ↦
      (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (symmIntervalRatio_nonneg T))⟩

/-- Upper coboundedness guard for the symmetric density ratios of $T \subseteq \mathbb{Z}$. -/
theorem isCoboundedUnder_le_symmUpperDensity (T : Set ℤ) [DecidablePred (· ∈ T)] :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
      (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) :=
  (isBoundedUnder_ge_symmUpperDensity T).isCobounded_le

/-- Lower coboundedness guard for the symmetric density ratios of $T \subseteq \mathbb{Z}$. -/
theorem isCoboundedUnder_ge_symmUpperDensity (T : Set ℤ) [DecidablePred (· ∈ T)] :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun N : ℕ ↦
      (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) :=
  (isBoundedUnder_le_symmUpperDensity T).isCobounded_ge

/-- The symmetric upper density of any subset $T \subseteq \mathbb{Z}$ is nonnegative. -/
theorem symmUpperDensity_nonneg (T : Set ℤ) : 0 ≤ symmUpperDensity T := by
  classical
  rw [symmUpperDensity_def]
  exact Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall (symmIntervalRatio_nonneg T))
    (isBoundedUnder_le_symmUpperDensity T)

/-- The symmetric upper density of any subset $T \subseteq \mathbb{Z}$ is at most $1$. -/
theorem symmUpperDensity_le_one (T : Set ℤ) : symmUpperDensity T ≤ 1 := by
  classical
  rw [symmUpperDensity_def]
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_symmUpperDensity T)
    (Filter.Eventually.of_forall (symmIntervalRatio_le_one T))

/-- Monotonicity of `Int.symmUpperDensity` under set inclusion. -/
theorem symmUpperDensity_mono {T₁ T₂ : Set ℤ} (h : T₁ ⊆ T₂) :
    symmUpperDensity T₁ ≤ symmUpperDensity T₂ := by
  classical
  rw [symmUpperDensity_def, symmUpperDensity_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun N ↦ ?_)
    (isCoboundedUnder_le_symmUpperDensity T₁) (isBoundedUnder_le_symmUpperDensity T₂)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩))
    (Nat.cast_nonneg _)

/-- The empty set has symmetric upper density $0$. -/
@[simp]
theorem symmUpperDensity_empty : symmUpperDensity ∅ = 0 := by
  classical
  rw [symmUpperDensity_def]
  have h0 : (fun N : ℕ ↦
      (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ (∅ : Set ℤ))).card : ℝ) /
        ((2 * N + 1 : ℕ) : ℝ)) = fun _ ↦ 0 := by ext N; simp
  rw [h0, Filter.limsup_const]

/-- The full set $\mathbb{Z}$ has symmetric upper density $1$. -/
@[simp]
theorem symmUpperDensity_univ : symmUpperDensity Set.univ = 1 := by
  classical
  rw [symmUpperDensity_def]
  have h1 : (fun N : ℕ ↦
      (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ (Set.univ : Set ℤ))).card : ℝ) /
        ((2 * N + 1 : ℕ) : ℝ)) = fun _ ↦ 1 := funext fun N ↦ by
    simp only [Set.mem_univ, Finset.filter_true, card_Icc_neg_natCast]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  rw [h1, Filter.limsup_const]

/-- For every integer $m \ge 1$, the lattice $m\mathbb{Z} = \{m k : k \in \mathbb{Z}\}$ has
symmetric upper density $1 / m$. -/
theorem symmUpperDensity_mul_range {m : ℤ} (hm : 1 ≤ m) :
    symmUpperDensity (Set.range fun k : ℤ ↦ m * k) = 1 / (m : ℝ) := by
  classical
  rw [symmUpperDensity_def]
  set q : ℕ := m.natAbs
  have hqm : (q : ℤ) = m := Int.natAbs_of_nonneg (by omega)
  have hq1 : 1 ≤ q := by omega
  have hm0 : 0 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcard : ∀ N : ℕ,
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (· ∈ Set.range fun k : ℤ ↦ m * k)).card = 2 * (N / q) + 1 := fun N ↦ by
    have hbij : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
          (· ∈ Set.range fun k : ℤ ↦ m * k)) =
        (Finset.Icc (-((N / q : ℕ) : ℤ)) ((N / q : ℕ) : ℤ)).image (fun k ↦ m * k) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, k, rfl⟩
        have hdiv : (N : ℤ) = m * ((N / q : ℕ) : ℤ) + ((N % q : ℕ) : ℤ) := by
          rw [← hqm]; exact_mod_cast (Nat.div_add_mod N q).symm
        have hrem : ((N % q : ℕ) : ℤ) < m := by rw [← hqm]; exact_mod_cast Nat.mod_lt N hq1
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩ <;> by_contra! hlt
        · have hk : k ≤ -((N / q : ℕ) : ℤ) - 1 := by omega
          have := Int.mul_le_mul_of_nonneg_left hk hm0; linarith
        · have hk : ((N / q : ℕ) : ℤ) + 1 ≤ k := by omega
          have := Int.mul_le_mul_of_nonneg_left hk hm0; linarith
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        have hle : m * ((N / q : ℕ) : ℤ) ≤ (N : ℤ) := by
          rw [← hqm]; exact_mod_cast Nat.mul_div_le N q
        refine ⟨⟨?_, ?_⟩, k, rfl⟩ <;>
          nlinarith [Int.mul_le_mul_of_nonneg_left hk1 hm0, Int.mul_le_mul_of_nonneg_left hk2 hm0]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ mul_left_cancel₀ (by omega) h),
      card_Icc_neg_natCast]
  have hden : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) + 1 / (N : ℝ)) Filter.atTop (nhds 2) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  have hhalf : (2 / (m : ℝ)) / 2 = 1 / (m : ℝ) := by field_simp
  have hlo : Filter.Tendsto (fun N : ℕ ↦ (2 / (m : ℝ) - 1 / (N : ℝ)) / (2 + 1 / (N : ℝ)))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
    have hnum : Filter.Tendsto (fun N : ℕ ↦ 2 / (m : ℝ) - 1 / (N : ℝ))
        Filter.atTop (nhds (2 / (m : ℝ))) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := 2 / (m : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    exact hhalf ▸ hnum.div hden (by norm_num)
  have hhi : Filter.Tendsto (fun N : ℕ ↦ (2 / (m : ℝ) + 1 / (N : ℝ)) / (2 + 1 / (N : ℝ)))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
    have hnum : Filter.Tendsto (fun N : ℕ ↦ 2 / (m : ℝ) + 1 / (N : ℝ))
        Filter.atTop (nhds (2 / (m : ℝ))) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := 2 / (m : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    exact hhalf ▸ hnum.div hden (by norm_num)
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_).limsup_eq
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [hcard N]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlt : (N : ℝ) < (m : ℝ) * (((N / q : ℕ) : ℝ) + 1) := by
      have h' : (N : ℝ) < (q : ℝ) * (((N / q : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ N hq1
      rwa [show (q : ℝ) = (m : ℝ) by exact_mod_cast hqm] at h'
    rw [show (((2 * (N / q) + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) =
        ((2 * ((N / q : ℕ) : ℝ) + 1) / (N : ℝ)) / (2 + 1 / (N : ℝ)) by push_cast; field_simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hNpos]
    have hdiv2 : (2 / (m : ℝ) - 1 / (N : ℝ)) * (N : ℝ) = 2 * ((N : ℝ) / (m : ℝ)) - 1 := by
      field_simp
    have hdiv3 : (N : ℝ) / (m : ℝ) - 1 < ((N / q : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_pos]; linarith
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [hcard N]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdiv' : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, ← show (q : ℝ) = (m : ℝ) by exact_mod_cast hqm, mul_comm]
      exact_mod_cast Nat.mul_div_le N q
    rw [show (((2 * (N / q) + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) =
        ((2 * ((N / q : ℕ) : ℝ) + 1) / (N : ℝ)) / (2 + 1 / (N : ℝ)) by push_cast; field_simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hNpos]
    have hdiv2 : (2 / (m : ℝ) + 1 / (N : ℝ)) * (N : ℝ) = 2 * ((N : ℝ) / (m : ℝ)) + 1 := by
      field_simp
    linarith

/-- A subset $S \subseteq \mathbb{Z}$ is *intersective* if for every $T \subseteq \mathbb{Z}$
with positive symmetric upper density $\overline{d}(T) > 0$, $(S \cap (T - T)) \not\subseteq \{0\}$,
i.e., $S$ contains a nonzero difference $t_1 - t_2$ ($t_1, t_2 \in T$). -/
@[expose] def IsIntersective (S : Set ℤ) : Prop :=
  ∀ T : Set ℤ, 0 < symmUpperDensity T → ¬ ((S ∩ Set.image2 (· - ·) T T) ⊆ ({0} : Set ℤ))

/-- Definitional unfolding of `Int.IsIntersective`. -/
theorem isIntersective_def (S : Set ℤ) :
    IsIntersective S =
      (∀ T : Set ℤ, 0 < symmUpperDensity T → ¬ ((S ∩ Set.image2 (· - ·) T T) ⊆ ({0} : Set ℤ))) :=
  rfl

/-- Elementwise characterization of `Int.IsIntersective`. -/
@[simp]
theorem isIntersective_iff {S : Set ℤ} :
    IsIntersective S ↔
      ∀ T : Set ℤ, 0 < symmUpperDensity T → ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ - t₂ ∈ S ∧ t₁ ≠ t₂ := by
  refine forall₂_congr fun T _ ↦ ?_
  rw [Set.not_subset]
  constructor
  · rintro ⟨d, ⟨hdS, t₁, ht₁, t₂, ht₂, rfl⟩, hd0⟩
    exact ⟨t₁, ht₁, t₂, ht₂, hdS, sub_ne_zero.mp (by simpa using hd0)⟩
  · rintro ⟨t₁, ht₁, t₂, ht₂, hS, hne⟩
    exact ⟨t₁ - t₂, ⟨hS, t₁, ht₁, t₂, ht₂, rfl⟩, by simp [sub_ne_zero.mpr hne]⟩

/-- Intersectivity is monotone under set inclusion. -/
theorem IsIntersective.mono {S₁ S₂ : Set ℤ} (hsub : S₁ ⊆ S₂) (h : IsIntersective S₁) :
    IsIntersective S₂ := by
  rw [isIntersective_iff] at h ⊢
  intro T hT; obtain ⟨t₁, ht₁, t₂, ht₂, hmem, hne⟩ := h T hT
  exact ⟨t₁, ht₁, t₂, ht₂, hsub hmem, hne⟩

/-- Inserting $0$ into $S \subseteq \mathbb{Z}$ does not change intersectivity. -/
theorem isIntersective_insert_zero_iff {S : Set ℤ} :
    IsIntersective (insert 0 S) ↔ IsIntersective S := by
  simp only [isIntersective_iff, Set.mem_insert_iff]
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · obtain ⟨t₁, ht₁, t₂, ht₂, h0 | hS, hne⟩ := h T hT
    · exact absurd (sub_eq_zero.mp h0) hne
    · exact ⟨t₁, ht₁, t₂, ht₂, hS, hne⟩
  · obtain ⟨t₁, ht₁, t₂, ht₂, hS, hne⟩ := h T hT; exact ⟨t₁, ht₁, t₂, ht₂, Or.inr hS, hne⟩

/-- Removing $0$ from $S \subseteq \mathbb{Z}$ does not change intersectivity. -/
theorem isIntersective_diff_singleton_zero_iff {S : Set ℤ} :
    IsIntersective (S \ {0}) ↔ IsIntersective S := by
  refine ⟨IsIntersective.mono Set.sdiff_subset, fun h ↦ ?_⟩
  rw [← isIntersective_insert_zero_iff]
  refine h.mono fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0; · exact Or.inl rfl
  · exact Or.inr ⟨hx, by simpa using hx0⟩

/-- The empty set is not intersective. -/
theorem not_isIntersective_empty : ¬ IsIntersective ∅ := fun h ↦
  let ⟨_, _, _, _, hmem, _⟩ := (isIntersective_iff.mp h) Set.univ (by simp); hmem

/-- The singleton $\{0\}$ is not intersective. -/
theorem not_isIntersective_singleton_zero : ¬ IsIntersective ({0} : Set ℤ) := by
  rw [show ({0} : Set ℤ) = insert 0 ∅ by simp, isIntersective_insert_zero_iff]
  exact not_isIntersective_empty

/-- The full set $\mathbb{Z}$ is intersective. -/
theorem isIntersective_univ : IsIntersective Set.univ := by
  rw [isIntersective_iff]; intro T hT; by_contra! hsub
  have hsub1 : T.Subsingleton := fun x hx y hy ↦ by
    by_contra hne; exact hne (hsub x hx y hy trivial)
  have hle : symmUpperDensity T ≤ 0 := by
    classical
    rw [symmUpperDensity_def]
    have hcard : ∀ N : ℕ, ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card ≤ 1 := fun N ↦
      Finset.card_le_one.mpr fun a ha b hb ↦
        hsub1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    rw [← hlim.limsup_eq]
    refine Filter.limsup_le_limsup ?_ (isCoboundedUnder_le_symmUpperDensity T)
      hlim.isBoundedUnder_le
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h2Npos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ)
        ≤ 1 / ((2 * N + 1 : ℕ) : ℝ) := by gcongr; exact_mod_cast hcard N
      _ ≤ 1 / (N : ℝ) := by gcongr; exact_mod_cast (by omega : N ≤ 2 * N + 1)
  linarith

/-- Every intersective set $S \subseteq \mathbb{Z}$ contains a nonzero multiple of every integer
$m \ge 1$. -/
theorem IsIntersective.exists_dvd {S : Set ℤ} (hS : IsIntersective S) {m : ℤ} (hm : 1 ≤ m) :
    ∃ s ∈ S, s ≠ 0 ∧ m ∣ s := by
  have hpos : 0 < symmUpperDensity (Set.range fun k : ℤ ↦ m * k) := by
    rw [symmUpperDensity_mul_range hm]; positivity
  obtain ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, hmem, hne⟩ := (isIntersective_iff.mp hS) _ hpos
  exact ⟨m * k₁ - m * k₂, hmem, sub_ne_zero.mpr hne, ⟨k₁ - k₂, by ring⟩⟩

end

end Int
