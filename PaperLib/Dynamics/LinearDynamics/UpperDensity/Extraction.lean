module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shift Invariance, Diagonal Level-Set Extraction, and Density Witnesses

This module builds on `PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic` to establish
translation invariance of upper natural density, finite-shift intersection closure of density-`1`
sets, interval-block density criteria, diagonal block extraction of density-`1` sets along which a
real sequence converges to `0` or `+∞`, and intermediate/extremal `[Nontrivial]` density witnesses.

## Main declarations

- `Dynamics.upperNaturalDensity_preimage_add`,
  `Dynamics.upperNaturalDensity_biInter_preimage_add_eq_one`: translation invariance and finite
  shift intersections of density-`1` sets.
- `Dynamics.upperNaturalDensity_of_contains_intervals`,
  `Dynamics.upperNaturalDensity_eq_one_of_eventually_inf_principal`,
  `Dynamics.exists_upperNaturalDensity_one_tendsto_zero_of_forall`,
  `Dynamics.exists_upperNaturalDensity_one_tendsto_atTop_of_forall`: interval-block criteria and
  diagonal extraction of density-`1` sets.
- `Dynamics.upperNaturalDensity_even`, `Dynamics.exists_upperNaturalDensity_eq_one`,
  `Dynamics.exists_upperNaturalDensity_ne_one`: intermediate and extremal `[Nontrivial]` density
  witnesses.

## References

* Luke Hetzel, Ronnie Pavlov, *Periodic structure and Schrodinger operators for codings of
  circle rotations*, arXiv:2609.00301 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section ShiftInvariance

private lemma prefixCard_le_prefixCard_preimage_add_add (A : Set ℕ) (m n : ℕ) :
    prefixCard A n ≤ prefixCard ((· + m) ⁻¹' A) n + m := by
  classical
  rw [prefixCard_eq_card_filter, prefixCard_eq_card_filter]
  have hsub : (Finset.range n).filter (· ∈ A) ⊆
      (((Finset.range n).filter (· ∈ (· + m) ⁻¹' A)).image (· + m)) ∪ Finset.range m := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    by_cases hkm : k < m
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr hkm)
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k - m, ?_, by omega⟩)
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hmem : k ∈ A := hk.2
      rwa [Set.mem_preimage, Nat.sub_add_cancel (by omega)]
  calc ((Finset.range n).filter (· ∈ A)).card
      ≤ ((((Finset.range n).filter (· ∈ (· + m) ⁻¹' A)).image (· + m)) ∪ Finset.range m).card :=
        Finset.card_le_card hsub
    _ ≤ (((Finset.range n).filter (· ∈ (· + m) ⁻¹' A)).image (· + m)).card +
          (Finset.range m).card := Finset.card_union_le _ _
    _ ≤ ((Finset.range n).filter (· ∈ (· + m) ⁻¹' A)).card + m := by
        rw [Finset.card_range]
        exact Nat.add_le_add_right Finset.card_image_le m

private lemma prefixCard_preimage_add_le_prefixCard_add (A : Set ℕ) (m n : ℕ) :
    prefixCard ((· + m) ⁻¹' A) n ≤ prefixCard A n + m := by
  classical
  rw [prefixCard_eq_card_filter, prefixCard_eq_card_filter]
  have hsub : (((Finset.range n).filter (· ∈ (· + m) ⁻¹' A)).image (· + m)) ⊆
      (Finset.range n).filter (· ∈ A) ∪ Finset.Ico n (n + m) := by
    rintro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_filter, Finset.mem_range] at hk
    by_cases hkn : k + m < n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hk.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  calc ((Finset.range n).filter (· ∈ (· + m) ⁻¹' A)).card
      = (((Finset.range n).filter (· ∈ (· + m) ⁻¹' A)).image (· + m)).card :=
        (Finset.card_image_of_injective _ (add_left_injective m)).symm
    _ ≤ ((Finset.range n).filter (· ∈ A) ∪ Finset.Ico n (n + m)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range n).filter (· ∈ A)).card + (Finset.Ico n (n + m)).card :=
        Finset.card_union_le _ _
    _ = ((Finset.range n).filter (· ∈ A)).card + m := by
        rw [Nat.card_Ico, Nat.add_sub_cancel_left]

private lemma upperNaturalDensity_le_of_prefixCard_le_add {A B : Set ℕ} {m : ℕ}
    (h : ∀ n : ℕ, prefixCard B n ≤ prefixCard A n + m) :
    upperNaturalDensity B ≤ upperNaturalDensity A := by
  have herr : Filter.Tendsto (fun n : ℕ ↦ (m : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
  have hle := le_upperNaturalDensity_of_eventually_le (A := A) (B := B) (c := 1) herr
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [one_mul, ← sub_div, div_le_div_iff_of_pos_right hn_pos]
      have hnat : (prefixCard B n : ℝ) ≤ (prefixCard A n : ℝ) + (m : ℝ) := by exact_mod_cast h n
      linarith⟩)
  linarith

/-- Translating a subset $A \subseteq \mathbb{N}$ by $m \in \mathbb{N}$ leaves its upper natural
density invariant: $\overline{d}(\{n \in \mathbb{N} \mid n + m \in A\}) = \overline{d}(A)$. -/
theorem upperNaturalDensity_preimage_add (A : Set ℕ) (m : ℕ) :
    upperNaturalDensity ((· + m) ⁻¹' A) = upperNaturalDensity A :=
  le_antisymm
    (upperNaturalDensity_le_of_prefixCard_le_add (prefixCard_preimage_add_le_prefixCard_add A m))
    (upperNaturalDensity_le_of_prefixCard_le_add (prefixCard_le_prefixCard_preimage_add_add A m))

/-- If $A \subseteq \mathbb{N}$ has upper natural density $1$, then for any finite set
$s \subseteq \mathbb{N}$ of shifts, the finite intersection
$\bigcap_{j \in s} \{n \in \mathbb{N} \mid n + j \in A\}$ also has upper natural density $1$. -/
theorem upperNaturalDensity_biInter_preimage_add_eq_one {A : Set ℕ}
    (hA : upperNaturalDensity A = 1) (s : Finset ℕ) :
    upperNaturalDensity (⋂ j ∈ s, (· + j) ⁻¹' A) = 1 := by
  refine le_antisymm (upperNaturalDensity_le_one _) ?_
  let B : Set ℕ := ⋂ j ∈ s, (· + j) ⁻¹' A
  have hbad_single : ∀ j n : ℕ,
      prefixCard ((· + j) ⁻¹' A)ᶜ n ≤ (n - prefixCard A n) + j := fun j n ↦ by
    have hcompl := prefixCard_add_prefixCard_compl ((· + j) ⁻¹' A) n
    have hshift := prefixCard_le_prefixCard_preimage_add_add A j n
    omega
  have hB_bound : ∀ n : ℕ,
      n ≤ prefixCard B n + s.card * (n - prefixCard A n) + ∑ j ∈ s, j := fun n ↦ by
    have hcomplB := prefixCard_add_prefixCard_compl B n
    have hB_compl_eq : Bᶜ = ⋃ j ∈ s, ((· + j) ⁻¹' A)ᶜ := by
      simp [B, Set.compl_iInter]
    have hcard_le : prefixCard Bᶜ n ≤ s.card * (n - prefixCard A n) + ∑ j ∈ s, j := by
      calc prefixCard Bᶜ n
          = prefixCard (⋃ j ∈ s, ((· + j) ⁻¹' A)ᶜ) n := by rw [hB_compl_eq]
        _ ≤ ∑ j ∈ s, prefixCard ((· + j) ⁻¹' A)ᶜ n := prefixCard_biUnion_le s _ n
        _ ≤ ∑ j ∈ s, ((n - prefixCard A n) + j) :=
            Finset.sum_le_sum fun j _ ↦ hbad_single j n
        _ = s.card * (n - prefixCard A n) + ∑ j ∈ s, j := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    omega
  obtain ⟨seq, hmono, hpos, hlim⟩ := exists_strictMono_pos_tendsto_upperNaturalDensity A
  rw [hA] at hlim
  let err : ℕ → ℝ := fun k ↦
    (s.card : ℝ) * (1 - (prefixCard A (seq k) : ℝ) / (seq k : ℝ)) +
      ((∑ j ∈ s, j : ℕ) : ℝ) / (seq k : ℝ)
  have herr : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k ↦ 1 - (prefixCard A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds 0) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
      rwa [sub_self] at hsub
    have h2 : Filter.Tendsto (fun k ↦ ((∑ j ∈ s, j : ℕ) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ((∑ j ∈ s, j : ℕ) : ℝ)).comp hmono.tendsto_atTop
    have hsum := (h1.const_mul (s.card : ℝ)).add h2
    rwa [mul_zero, add_zero] at hsum
  have huniv : Filter.Tendsto (fun k ↦ (prefixCard Set.univ (seq k) : ℝ) / (seq k : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk : (0 : ℝ) < seq k := Nat.cast_pos.mpr (hpos k)
    simp [prefixCard_univ, div_self hk.ne']
  have hle : ∀ᶠ k in Filter.atTop,
      1 * ((prefixCard Set.univ (seq k) : ℝ) / (seq k : ℝ)) - err k ≤
        (prefixCard B (seq k) : ℝ) / (seq k : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hk : (0 : ℝ) < seq k := Nat.cast_pos.mpr (hpos k)
    have hple : prefixCard A (seq k) ≤ seq k := prefixCard_le A (seq k)
    have hnat : (seq k : ℝ) ≤ (prefixCard B (seq k) : ℝ) +
        (s.card : ℝ) * ((seq k : ℝ) - (prefixCard A (seq k) : ℝ)) +
        ((∑ j ∈ s, j : ℕ) : ℝ) := by
      have hb_real : (seq k : ℝ) ≤
          ((prefixCard B (seq k) + s.card * (seq k - prefixCard A (seq k)) +
            ∑ j ∈ s, j : ℕ) : ℝ) := Nat.cast_le.mpr (hB_bound (seq k))
      rwa [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hple] at hb_real
    rw [prefixCard_univ, div_self hk.ne', one_mul]
    dsimp only [err]
    have hmul : (s.card : ℝ) * (1 - (prefixCard A (seq k) : ℝ) / (seq k : ℝ)) =
        ((s.card : ℝ) * ((seq k : ℝ) - (prefixCard A (seq k) : ℝ))) / (seq k : ℝ) := by
      field_simp [hk.ne']
    rw [hmul, ← add_div, le_div_iff₀ hk]
    have hdiv_cancel : (1 - (((s.card : ℝ) * ((seq k : ℝ) - (prefixCard A (seq k) : ℝ)) +
          ((∑ j ∈ s, j : ℕ) : ℝ)) / (seq k : ℝ))) * (seq k : ℝ) =
        (seq k : ℝ) - (s.card : ℝ) * ((seq k : ℝ) - (prefixCard A (seq k) : ℝ)) -
          ((∑ j ∈ s, j : ℕ) : ℝ) := by
      field_simp [hk.ne']
      ring
    linarith
  have hres := le_upperNaturalDensity_of_tendsto_subseq_eventually
    hmono.tendsto_atTop huniv herr hle
  linarith

end ShiftInvariance

section IntervalBlocksAndDiagonalExtraction

private lemma upperNaturalDensity_eq_one_of_subseq_Icc {A : Set ℕ} {b : ℕ → ℕ} {err : ℕ → ℝ}
    (hb_pos : ∀ k, 0 < b k)
    (hb_tendsto : Filter.Tendsto b Filter.atTop Filter.atTop)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hle : ∀ k, 1 - err k ≤ (prefixCardIcc A (b k) : ℝ) / (b k : ℝ)) :
    upperNaturalDensity A = 1 := by
  refine le_antisymm (upperNaturalDensity_le_one A) ?_
  have huniv : Filter.Tendsto (fun k ↦ (prefixCardIcc Set.univ (b k) : ℝ) / (b k : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    have hb : (0 : ℝ) < b k := Nat.cast_pos.mpr (hb_pos k)
    simp [prefixCardIcc_univ, div_self hb.ne']
  have hle' : ∀ᶠ k in Filter.atTop,
      1 * ((prefixCardIcc Set.univ (b k) : ℝ) / (b k : ℝ)) - err k ≤
        (prefixCardIcc A (b k) : ℝ) / (b k : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hb : (0 : ℝ) < b k := Nat.cast_pos.mpr (hb_pos k)
    rw [prefixCardIcc_univ, div_self hb.ne', one_mul]
    exact hle k
  have hres := le_upperNaturalDensity_of_tendsto_subseq_eventually_Icc hb_tendsto huniv herr hle'
  linarith

/-- If $A \subseteq \mathbb{N}$ contains intervals $(a_k, b_k] \cap \mathbb{N}$ with $b_k > 0$,
$b_k \to \infty$, and $a_k / b_k \to 0$, then $\overline{d}(A) = 1$. -/
theorem upperNaturalDensity_of_contains_intervals {A : Set ℕ} {a b : ℕ → ℕ}
    (hb_pos : ∀ k, 0 < b k)
    (hb_tendsto : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun k ↦ (a k : ℝ) / (b k : ℝ)) Filter.atTop (nhds 0))
    (hsub : ∀ k, Set.Ioc (a k) (b k) ⊆ A) :
    upperNaturalDensity A = 1 := by
  refine upperNaturalDensity_eq_one_of_subseq_Icc hb_pos hb_tendsto hratio fun k ↦ ?_
  have h1 : b k - a k ≤ prefixCardIcc A (b k) := by
    calc b k - a k = (Set.Ioc (a k) (b k)).ncard := by
          rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]
      _ ≤ (A ∩ Set.Icc 1 (b k)).ncard :=
          Set.ncard_le_ncard (fun n hn ↦ ⟨hsub k hn, Nat.one_le_of_lt hn.1, hn.2⟩)
            ((Set.finite_Icc 1 (b k)).subset Set.inter_subset_right)
      _ = prefixCardIcc A (b k) := (prefixCardIcc_def A (b k)).symm
  have hb : (0 : ℝ) < b k := Nat.cast_pos.mpr (hb_pos k)
  rw [← div_self hb.ne', ← sub_div, div_le_div_iff_of_pos_right hb]
  have hnat : b k ≤ prefixCardIcc A (b k) + a k := by omega
  have hreal : (b k : ℝ) ≤ (prefixCardIcc A (b k) : ℝ) + (a k : ℝ) := by exact_mod_cast hnat
  linarith

/-- If $S \subseteq \mathbb{N}$ has upper natural density $1$ and $E$ eventually contains $S$ along
`Filter.atTop ⊓ Filter.principal S`, then $E$ also has upper natural density $1$. -/
theorem upperNaturalDensity_eq_one_of_eventually_inf_principal {S E : Set ℕ}
    (hdS : upperNaturalDensity S = 1) (hev : ∀ᶠ n in Filter.atTop ⊓ Filter.principal S, n ∈ E) :
    upperNaturalDensity E = 1 := by
  refine le_antisymm (upperNaturalDensity_le_one E) ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp hev)
  calc 1 = upperNaturalDensity S := hdS.symm
    _ = upperNaturalDensity (S \ Set.Iio N) :=
        (upperNaturalDensity_diff_finite S (Set.finite_Iio N)).symm
    _ ≤ upperNaturalDensity E :=
        upperNaturalDensity_mono fun n ⟨hnS, hnN⟩ ↦ hN n (not_lt.mp hnN) hnS

/-- Diagonal extraction to $0$: if $u_n \ge 0$ for all $n \in \mathbb{N}$ and
$\overline{d}(\{n \in \mathbb{N} \mid u_n < \tau\}) = 1$ for every $\tau > 0$, then there exists
$A \subseteq \mathbb{N}$ with $\overline{d}(A) = 1$ such that $\lim_{n \to \infty, n \in A} u_n =
0$. -/
theorem exists_upperNaturalDensity_one_tendsto_zero_of_forall {u : ℕ → ℝ}
    (hu0 : ∀ n, 0 ≤ u n)
    (hdens : ∀ τ > 0, upperNaturalDensity {n : ℕ | u n < τ} = 1) :
    ∃ A : Set ℕ, upperNaturalDensity A = 1 ∧
      Filter.Tendsto u (Filter.atTop ⊓ Filter.principal A) (nhds 0) := by
  have hex : ∀ k m : ℕ, ∃ N : ℕ, m < N ∧ (k + 1) * m ≤ N ∧
      1 - 1 / ((k : ℝ) + 1) ≤
        (prefixCardIcc {n : ℕ | u n < 1 / ((k : ℝ) + 1)} N : ℝ) / (N : ℝ) := fun k m ↦ by
    have hτ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨seq, hmono, _, hlim⟩ :=
      exists_strictMono_pos_tendsto_upperNaturalDensity_Icc {n : ℕ | u n < 1 / ((k : ℝ) + 1)}
    rw [hdens _ hτ] at hlim
    have hev1 := hlim.eventually (lt_mem_nhds (by linarith : 1 - (1 / ((k : ℝ) + 1)) / 2 < 1))
    have hev2 := hmono.tendsto_atTop.eventually (Filter.eventually_gt_atTop (max m ((k + 1) * m)))
    obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
    exact ⟨seq j, lt_of_le_of_lt (le_max_left _ _) hj2,
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) hj2), by linarith⟩
  let Nseq : ℕ → ℕ := fun k ↦
    Nat.rec (motive := fun _ ↦ ℕ) (Classical.choose (hex 0 0))
      (fun j prev ↦ Classical.choose (hex (j + 1) prev)) k
  have hN_zero : 0 < Nseq 0 := (Classical.choose_spec (hex 0 0)).1
  have hN_succ : ∀ j : ℕ,
      Nseq j < Nseq (j + 1) ∧ (j + 2) * Nseq j ≤ Nseq (j + 1) ∧
        1 - 1 / (((j + 1 : ℕ) : ℝ) + 1) ≤
          ((prefixCardIcc {n : ℕ | u n < 1 / (((j + 1 : ℕ) : ℝ) + 1)} (Nseq (j + 1)) : ℕ) : ℝ) /
            Nat.cast (Nseq (j + 1)) :=
    fun j ↦ Classical.choose_spec (hex (j + 1) (Nseq j))
  have hN_strict : StrictMono Nseq := strictMono_nat_of_lt_succ fun j ↦ (hN_succ j).1
  have hN_pos : ∀ k : ℕ, 0 < Nseq k := fun k ↦
    lt_of_lt_of_le hN_zero (hN_strict.monotone (Nat.zero_le k))
  let A : Set ℕ :=
    (Set.Icc 1 (Nseq 0) ∩ {n : ℕ | u n < 1}) ∪
      ⋃ j : ℕ, Set.Ioc (Nseq j) (Nseq (j + 1)) ∩ {n : ℕ | u n < 1 / ((j : ℝ) + 2)}
  have hdenom : ∀ j : ℕ, (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := fun j ↦ by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hA_card : ∀ j : ℕ,
      prefixCardIcc {n : ℕ | u n < 1 / ((j : ℝ) + 2)} (Nseq (j + 1)) ≤
        prefixCardIcc A (Nseq (j + 1)) + Nseq j := fun j ↦ by
    let S₁ := ({n : ℕ | u n < 1 / ((j : ℝ) + 2)} ∩ Set.Icc 1 (Nseq (j + 1))) \
      Set.Icc 1 (Nseq j)
    let S₂ := Set.Icc 1 (Nseq j)
    have hfinA : (A ∩ Set.Icc 1 (Nseq (j + 1))).Finite :=
      (Set.finite_Icc 1 (Nseq (j + 1))).subset Set.inter_subset_right
    have hfin1 : S₁.Finite :=
      (Set.finite_Icc 1 (Nseq (j + 1))).subset fun _ h ↦ h.1.2
    have hfin2 : S₂.Finite := Set.finite_Icc 1 (Nseq j)
    have hsub1 : S₁ ⊆ A ∩ Set.Icc 1 (Nseq (j + 1)) := by
      intro n ⟨⟨hun, hn1, hnk⟩, hnot⟩
      refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨?_, hnk⟩, hun⟩), hn1, hnk⟩
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt1 | hgt
      · omega
      · exact hgt
    have hsub_union : {n : ℕ | u n < 1 / ((j : ℝ) + 2)} ∩ Set.Icc 1 (Nseq (j + 1)) ⊆
        S₁ ∪ S₂ := fun n hn ↦
      (Classical.em (n ∈ S₂)).elim (Set.mem_union_right _) fun hmem ↦
        Set.mem_union_left _ ⟨hn, hmem⟩
    calc prefixCardIcc {n : ℕ | u n < 1 / ((j : ℝ) + 2)} (Nseq (j + 1))
        = ({n : ℕ | u n < 1 / ((j : ℝ) + 2)} ∩ Set.Icc 1 (Nseq (j + 1))).ncard :=
          prefixCardIcc_def _ _
      _ ≤ (S₁ ∪ S₂).ncard := Set.ncard_le_ncard hsub_union (hfin1.union hfin2)
      _ ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
      _ ≤ (A ∩ Set.Icc 1 (Nseq (j + 1))).ncard + S₂.ncard :=
          Nat.add_le_add_right (Set.ncard_le_ncard hsub1 hfinA) _
      _ = prefixCardIcc A (Nseq (j + 1)) + Nseq j := by
          rw [← prefixCardIcc_def]
          have hS2 : S₂.ncard = Nseq j := by
            dsimp only [S₂]
            rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
            omega
          rw [hS2]
  have hdA : upperNaturalDensity A = 1 := by
    have herr : Filter.Tendsto (fun j : ℕ ↦ 2 / ((j : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h1.const_mul 2
    refine upperNaturalDensity_eq_one_of_subseq_Icc (fun j ↦ hN_pos (j + 1))
      (hN_strict.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1)) herr fun j ↦ ?_
    have hpos : (0 : ℝ) < Nseq (j + 1) := Nat.cast_pos.mpr (hN_pos (j + 1))
    have hcard_real : (prefixCardIcc {n : ℕ | u n < 1 / ((j : ℝ) + 2)} (Nseq (j + 1)) : ℝ) ≤
        (prefixCardIcc A (Nseq (j + 1)) : ℝ) + Nat.cast (Nseq j) := by
      simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr (hA_card j)
    have hratio1 : Nat.cast (Nseq j) / Nat.cast (Nseq (j + 1)) ≤ 1 / ((j : ℝ) + 2) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      have hmul : (((j + 2) * Nseq j : ℕ) : ℝ) ≤ Nat.cast (Nseq (j + 1)) :=
        Nat.cast_le.mpr (hN_succ j).2.1
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hmul
      linarith
    have hratio2 := (hN_succ j).2.2
    rw [hdenom j] at hratio2
    have hdiv : (prefixCardIcc {n : ℕ | u n < 1 / ((j : ℝ) + 2)} (Nseq (j + 1)) : ℝ) /
          Nat.cast (Nseq (j + 1)) ≤
        (prefixCardIcc A (Nseq (j + 1)) : ℝ) / Nat.cast (Nseq (j + 1)) +
          Nat.cast (Nseq j) / Nat.cast (Nseq (j + 1)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hcard_real hpos.le
    have htwo : 1 - 1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 2) = 1 - 2 / ((j : ℝ) + 2) := by ring
    linarith
  refine ⟨A, hdA, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨Nseq K + 1, fun n hn hmemA ↦ ?_⟩
  rcases hmemA with ⟨⟨_, hn0⟩, _⟩ | hmemU
  · exfalso
    have hleK : Nseq 0 ≤ Nseq K := hN_strict.monotone (Nat.zero_le K)
    omega
  · obtain ⟨j, ⟨_, hlej⟩, huj⟩ := Set.mem_iUnion.mp hmemU
    have hKj : K ≤ j := by
      by_contra hlt
      have hj1K : j + 1 ≤ K := by omega
      have hle_j : Nseq (j + 1) ≤ Nseq K := hN_strict.monotone hj1K
      omega
    have hbound : 1 / ((j : ℝ) + 2) < ε := by
      have h1 : 1 / ε < (j : ℝ) + 2 := by
        have hKj_real : (K : ℝ) ≤ j := Nat.cast_le.mpr hKj
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 n)]
    exact lt_trans huj hbound

/-- Diagonal extraction to $+\infty$: if $\overline{d}(\{n \in \mathbb{N} \mid M \le u_n\}) = 1$
for every $M \in \mathbb{R}$, then there exists $B \subseteq \mathbb{N}$ with $\overline{d}(B) = 1$
such that $\lim_{n \to \infty, n \in B} u_n = +\infty$. -/
theorem exists_upperNaturalDensity_one_tendsto_atTop_of_forall {u : ℕ → ℝ}
    (hdens : ∀ M : ℝ, upperNaturalDensity {n : ℕ | M ≤ u n} = 1) :
    ∃ B : Set ℕ, upperNaturalDensity B = 1 ∧
      Filter.Tendsto u (Filter.atTop ⊓ Filter.principal B) Filter.atTop := by
  let v : ℕ → ℝ := fun n ↦ 1 / (max (u n) 0 + 1)
  have hv0 : ∀ n, 0 ≤ v n := fun n ↦ by
    have : 0 ≤ max (u n) 0 := le_max_right _ _
    positivity
  have hvdens : ∀ τ > 0, upperNaturalDensity {n : ℕ | v n < τ} = 1 := fun τ hτ ↦ by
    refine le_antisymm (upperNaturalDensity_le_one _) ?_
    rw [← hdens (1 / τ)]
    refine upperNaturalDensity_mono fun n (hn : 1 / τ ≤ u n) ↦ ?_
    rw [Set.mem_ofPred_eq]
    dsimp only [v]
    have hmax : 1 / τ < max (u n) 0 + 1 := by
      have hle : u n ≤ max (u n) 0 := le_max_left _ _
      linarith
    have hpos : 0 < max (u n) 0 + 1 := by
      have : 0 ≤ max (u n) 0 := le_max_right _ _
      linarith
    rw [div_lt_iff₀ hpos]
    have hmul := (div_lt_iff₀ hτ).mp hmax
    linarith
  obtain ⟨B, hdB, hlimB⟩ := exists_upperNaturalDensity_one_tendsto_zero_of_forall hv0 hvdens
  refine ⟨B, hdB, Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  let τ : ℝ := 1 / (max M 0 + 2)
  have hτ : 0 < τ := by
    have : 0 ≤ max M 0 := le_max_right _ _
    positivity
  have hev := (Metric.tendsto_nhds.mp hlimB) τ hτ
  rw [Filter.eventually_inf_principal] at hev ⊢
  filter_upwards [hev] with n hn hmemB
  have hlt : v n < τ := by
    have hd := hn hmemB
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hv0 n)] at hd
  have hpos_u : 0 < max (u n) 0 + 1 := by
    have : 0 ≤ max (u n) 0 := le_max_right _ _
    linarith
  have hpos_M : 0 < max M 0 + 2 := by
    have : 0 ≤ max M 0 := le_max_right _ _
    linarith
  have hgt : max M 0 + 2 < max (u n) 0 + 1 := (one_div_lt_one_div hpos_u hpos_M).mp hlt
  have hmax_pos : 0 < max (u n) 0 := by
    have : 0 ≤ max M 0 := le_max_right _ _
    linarith
  have hu_eq : max (u n) 0 = u n := by
    by_contra hne
    have hle : u n ≤ 0 := le_of_not_gt fun hgt0 ↦ hne (max_eq_left hgt0.le)
    rw [max_eq_right hle] at hmax_pos
    exact lt_irrefl 0 hmax_pos
  rw [hu_eq] at hgt
  have hM_le : M ≤ max M 0 := le_max_left _ _
  linarith

end IntervalBlocksAndDiagonalExtraction

section NontrivialWitnesses

private lemma prefixCardIcc_even (N : ℕ) :
    prefixCardIcc {n : ℕ | Even n} N = N / 2 := by
  have himg : {n : ℕ | Even n} ∩ Set.Icc 1 N = (fun m : ℕ ↦ 2 * m) '' Set.Icc 1 (N / 2) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, even_iff_exists_two_mul, Set.mem_Icc,
      Set.mem_image]
    constructor
    · rintro ⟨⟨m, rfl⟩, hn1, hnN⟩
      exact ⟨m, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      exact ⟨⟨m, rfl⟩, by omega, by omega⟩
  rw [prefixCardIcc_def, himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ by omega),
    ← Set.univ_inter (Set.Icc 1 (N / 2)), ← prefixCardIcc_def, prefixCardIcc_univ]

/-- Intermediate `[Nontrivial]` witness: the set of even natural numbers has upper natural density
$1 / 2$. -/
theorem upperNaturalDensity_even : upperNaturalDensity {n : ℕ | Even n} = 1 / 2 := by
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ (prefixCardIcc {n : ℕ | Even n} N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hev1 : ∀ᶠ N : ℕ in Filter.atTop, 1 / (N : ℝ) < ε :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
    filter_upwards [Filter.eventually_ge_atTop 1, hev1] with N hN hNε
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h1 : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
    have h2 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    rw [prefixCardIcc_even, Real.dist_eq]
    have hupper : ((N / 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2 ≤ 0 := by
      have hle : ((N / 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]
        linarith
      linarith
    have hlower : -(1 / (N : ℝ)) ≤ ((N / 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2 := by
      have hge : (1 : ℝ) / 2 ≤ (((N / 2 : ℕ) : ℝ) + 1) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hpos]
        linarith
      rw [add_div] at hge
      linarith
    exact abs_lt.mpr ⟨lt_of_lt_of_le (neg_lt_neg hNε) hlower, lt_of_le_of_lt hupper hε⟩
  rw [upperNaturalDensity_def]
  exact hlim.limsup_eq

/-- Positive `[Nontrivial]` witness for infinite subsets of $\mathbb{N}$ of upper natural density
$1$. -/
theorem exists_upperNaturalDensity_eq_one :
    ∃ A : Set ℕ, A.Infinite ∧ upperNaturalDensity A = 1 :=
  ⟨Set.univ, Set.infinite_univ, upperNaturalDensity_univ⟩

/-- Negative `[Nontrivial]` witness: there exists an infinite subset of $\mathbb{N}$ whose upper
natural density is not equal to $1$. -/
theorem exists_upperNaturalDensity_ne_one :
    ∃ A : Set ℕ, A.Infinite ∧ upperNaturalDensity A ≠ 1 := by
  refine ⟨{n : ℕ | Even n}, ?_, ?_⟩
  · intro hfin
    have h0 := upperNaturalDensity_eq_zero_of_finite hfin
    rw [upperNaturalDensity_even] at h0
    norm_num at h0
  · rw [upperNaturalDensity_even]
    norm_num

end NontrivialWitnesses

end Dynamics
