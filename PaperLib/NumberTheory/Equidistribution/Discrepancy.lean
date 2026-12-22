module

public import PaperLib.NumberTheory.Equidistribution.WeylCriterion

import Mathlib.NumberTheory.Real.Irrational

/-!
# Quantitative Discrepancy, Complex Observables, and Strict Separation Modulo One

This module completes the metric, discrepancy, harmonic, and separation theory of equidistribution
and well-distribution modulo one for sequences $s : \mathbb{N} \to \mathbb{R}$:

- Closed-form floor and fractional-part formulas for `Real.distInt`, exact chord-length sine
  identities for `CircleMethod.stdExp`, and the integer kernel `CircleMethod.stdExp_eq_one_iff`.
- Sharp unit discrepancy bounds on $[0, 1]$, quantitative shift Lipschitz bounds, eventual
  modulo-one congruence invariance, vanishing of singleton frequencies, and half-open $[a, b)$ and
  open $(a, b)$ interval characterizations.
- Complex $1$-periodic observable characterizations and five-way `List.TFAE` bundles for Weyl's
  criterion and Petersen's uniform criterion.
- Unconditional separation of equidistribution from well-distribution modulo one via the sparse
  dyadic block sequence `Real.dyadicSeparationSeq`.

## Main declarations

- `Real.distInt_eq_abs_sub_floor_add_half`, `Real.distInt_eq_min_fract`,
  `CircleMethod.norm_stdExp_sub_one_eq_two_mul_abs_sin`,
  `CircleMethod.norm_stdExp_sub_one_eq_two_mul_sin_distInt`, `CircleMethod.stdExp_eq_one_iff`.
- `Real.abs_discrepancy_fract_Icc_shift_sub_le`,
  `Real.IsEquidistributedModOne.tendsto_card_fract_eq_zero`,
  `Real.IsWellDistributedModOne.tendsto_iSup_card_fract_eq_zero`,
  `Real.isEquidistributedModOne_iff_Ico`, `Real.isEquidistributedModOne_iff_Ioo`,
  `Real.isWellDistributedModOne_iff_Ico`, `Real.isWellDistributedModOne_iff_Ioo`.
- `Real.isEquidistributedModOne_iff_forall_periodic_complex`,
  `Real.isWellDistributedModOne_iff_forall_periodic_complex`,
  `Real.tfae_isEquidistributedModOne`, `Real.tfae_isWellDistributedModOne`.
- `Real.dyadicBlock`, `Real.dyadicBlockSet`, `Real.dyadicSeparationSeq`,
  `Real.exists_isEquidistributedModOne_and_not_isWellDistributedModOne`.

## References

* Manuel Hauke, Agamemnon Zafeiropoulos, *Weak Poissonian Correlations*, arXiv:2112.11813 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### Closed-form floor and fractional-part identities for `Real.distInt` -/

/-- Nearest-integer attainment formula $\|\theta\| = |\theta - \lfloor \theta + 1/2 \rfloor|$. -/
theorem distInt_eq_abs_sub_floor_add_half (θ : ℝ) : distInt θ = |θ - ⌊θ + 1 / 2⌋| := by
  rw [distInt_def, round_eq]

/-- Fractional-part formula $\|\theta\| = \min(\{\theta\}, 1 - \{\theta\})$. -/
theorem distInt_eq_min_fract (θ : ℝ) : distInt θ = min (Int.fract θ) (1 - Int.fract θ) := by
  rw [distInt_def, abs_sub_round_eq_min]

end Real

namespace CircleMethod

/-! ### Exact chord-length sine identities and integer kernel of `CircleMethod.stdExp` -/

/-- Chord-length identity $|e(\theta) - 1| = 2|\sin(\pi\theta)|$ on the unit circle. -/
theorem norm_stdExp_sub_one_eq_two_mul_abs_sin (θ : ℝ) :
    ‖stdExp θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hexp : stdExp θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
    rw [stdExp_def]; push_cast; ring_nf
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * θ) / 2 = Real.pi * θ by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]

/-- Chord-length identity $|e(\theta) - 1| = 2\sin(\pi\|\theta\|)$ in terms of `Real.distInt`. -/
theorem norm_stdExp_sub_one_eq_two_mul_sin_distInt (θ : ℝ) :
    ‖stdExp θ - 1‖ = 2 * Real.sin (Real.pi * Real.distInt θ) := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq θ
  set δ : ℝ := θ - m
  have hδ_half : |δ| ≤ 1 / 2 := hm ▸ Real.distInt_le_half θ
  rw [← stdExp_sub_intCast θ m, norm_stdExp_sub_one_eq_two_mul_abs_sin, hm]; congr 1
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |δ|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · rw [abs_of_nonneg hδ0] at hsin_nonneg ⊢; exact abs_of_nonneg hsin_nonneg
  · have hneg : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (-δ)) := by
      rw [← Real.sin_neg]; ring_nf
    rw [abs_of_neg hδ0] at hsin_nonneg ⊢; rw [hneg, abs_neg, abs_of_nonneg hsin_nonneg]

/-- The character $e(\theta) = \exp(2\pi i \theta)$ equals $1$ if and only if $\theta$ is an
integer. -/
theorem stdExp_eq_one_iff {θ : ℝ} : stdExp θ = 1 ↔ ∃ k : ℤ, θ = k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ stdExp_intCast k⟩
  have h4 := four_mul_distInt_le_norm_stdExp_sub_one θ
  rw [h, sub_self, norm_zero] at h4
  exact Real.distInt_eq_zero_iff.mp (le_antisymm (by linarith) (Real.distInt_nonneg θ))

end CircleMethod

namespace Real

/-! ### Sharp unit bounds, shift Lipschitz stability, and eventual congruence -/

/-- When $0 \le a \le b \le 1$, the interval discrepancy on $\{1, \dots, N\}$ is at most $1$ for
every $N \in \mathbb{N}$ (including $N = 0$). -/
theorem abs_div_card_filter_fract_Icc_sub_le_one (s : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (N : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) - (b - a)| ≤ 1 := by
  have h0 := div_card_filter_fract_Icc_nonneg s a b N
  have h1 := div_card_filter_fract_Icc_le_one s a b N
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- When $0 \le a \le b \le 1$, the supremum over all shifts $m \in \mathbb{N}$ of the interval
discrepancy on $\{1, \dots, N\}$ is at most $1$. -/
theorem iSup_abs_div_card_filter_fract_sub_le_one (s : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (N : ℕ) :
    (⨆ m : ℕ, |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ) - (b - a)|) ≤
      1 :=
  ciSup_le fun m ↦ abs_div_card_filter_fract_Icc_sub_le_one (fun n ↦ s (n + m)) ha hab hb N

private lemma abs_card_filter_Icc_shift_one_sub_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦ P (n + 1)).card : ℝ) -
      (((Finset.Icc 1 N).filter P).card : ℝ)| ≤ 1 := by
  set c := ((Finset.Icc 1 (N + 1)).filter P).card
  have h0_le : ((Finset.Icc 1 N).filter P).card ≤ c := Finset.card_le_card fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  have hc_0 : c ≤ ((Finset.Icc 1 N).filter P).card + 1 := by
    refine (Finset.card_le_card
      (t := insert (N + 1) ((Finset.Icc 1 N).filter P)) fun n hn ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    rcases eq_or_ne n (N + 1) with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  let S₁ := (Finset.Icc 1 N).filter fun n ↦ P (n + 1)
  have himg_card : (S₁.image (· + 1)).card = S₁.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_right_cancel h
  have h1_le : S₁.card ≤ c := by
    rw [← himg_card]; refine Finset.card_le_card fun j hj ↦ ?_
    rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have hc_1 : c ≤ S₁.card + 1 := by
    rw [← himg_card]
    refine (Finset.card_le_card (t := insert 1 (S₁.image (· + 1))) fun j hj ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter, Finset.mem_Icc] at hj; rw [Finset.mem_insert, Finset.mem_image]
    rcases eq_or_ne j 1 with rfl | hj1
    · exact Or.inl rfl
    · refine Or.inr ⟨j - 1, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.sub_add_cancel hj.1.1]
      exact ⟨⟨by omega, by omega⟩, hj.2⟩
  have h0R : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ (c : ℝ) := by exact_mod_cast h0_le
  have hc0R : (c : ℝ) ≤ (((Finset.Icc 1 N).filter P).card : ℝ) + 1 := by exact_mod_cast hc_0
  have h1R : (S₁.card : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1_le
  have hc1R : (c : ℝ) ≤ (S₁.card : ℝ) + 1 := by exact_mod_cast hc_1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_card_filter_Icc_shift_sub_le (P : ℕ → Prop) [DecidablePred P] (N m k : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦ P (n + (m + k))).card : ℝ) -
      (((Finset.Icc 1 N).filter fun n ↦ P (n + m)).card : ℝ)| ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := abs_card_filter_Icc_shift_one_sub_le (fun n ↦ P (n + (m + k))) N
    simp_rw [show ∀ n : ℕ, n + 1 + (m + k) = n + (m + (k + 1)) by omega] at hstep
    have htri := abs_sub_le
      (((Finset.Icc 1 N).filter fun n ↦ P (n + (m + (k + 1)))).card : ℝ)
      (((Finset.Icc 1 N).filter fun n ↦ P (n + (m + k))).card : ℝ)
      (((Finset.Icc 1 N).filter fun n ↦ P (n + m)).card : ℝ)
    push_cast; linarith

/-- Quantitative shift Lipschitz bound on empirical fractional-part proportions: shifting the
window by $k \in \mathbb{N}$ changes the proportion on $\{1, \dots, N\}$ by at most $k / N$. -/
theorem abs_div_card_filter_fract_Icc_shift_sub_le (s : ℕ → ℝ) (a b : ℝ) (N m k : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + (m + k))) ∧ Int.fract (s (n + (m + k))) ≤ b).card : ℝ) / (N : ℝ) -
      (((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ)| ≤
      (k : ℝ) / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← sub_div, abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right
    (abs_card_filter_Icc_shift_sub_le
      (fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b) N m k) hNpos.le

/-- Quantitative shift Lipschitz bound $|D_N(s; a, b; m + k) - D_N(s; a, b; m)| \le k / N$ on
shifted interval discrepancies. -/
theorem abs_discrepancy_fract_Icc_shift_sub_le (s : ℕ → ℝ) (a b : ℝ) (N m k : ℕ) :
    |(|(((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s (n + (m + k))) ∧ Int.fract (s (n + (m + k))) ≤ b).card : ℝ) /
        (N : ℝ) - (b - a)| -
      |(((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
        (N : ℝ) - (b - a)|)| ≤ (k : ℝ) / (N : ℝ) := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_; rw [sub_sub_sub_cancel_right]
  exact abs_div_card_filter_fract_Icc_shift_sub_le s a b N m k

/-- Eventual agreement of fractional parts transfers equidistribution modulo $1$. -/
theorem IsEquidistributedModOne.congr_eventually {s t : ℕ → ℝ} (hs : IsEquidistributedModOne s)
    (h : ∀ᶠ n in Filter.atTop, Int.fract (s n) = Int.fract (t n)) :
    IsEquidistributedModOne t := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp h
  exact IsEquidistributedModOne.of_shift
    ((hs.shift k).congr fun n ↦ hk (n + k) (Nat.le_add_left k n))

/-- Equidistribution modulo $1$ is invariant under eventual agreement of fractional parts. -/
theorem isEquidistributedModOne_congr_eventually {s t : ℕ → ℝ}
    (h : ∀ᶠ n in Filter.atTop, Int.fract (s n) = Int.fract (t n)) :
    IsEquidistributedModOne s ↔ IsEquidistributedModOne t :=
  ⟨fun hs ↦ hs.congr_eventually h, fun ht ↦ ht.congr_eventually (h.mono fun _ hn ↦ hn.symm)⟩

/-- Eventual agreement of fractional parts transfers well-distribution modulo $1$. -/
theorem IsWellDistributedModOne.congr_eventually {s t : ℕ → ℝ} (hs : IsWellDistributedModOne s)
    (h : ∀ᶠ n in Filter.atTop, Int.fract (s n) = Int.fract (t n)) :
    IsWellDistributedModOne t := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp h
  exact IsWellDistributedModOne.of_shift
    ((hs.shift k).congr fun n ↦ hk (n + k) (Nat.le_add_left k n))

/-- Well-distribution modulo $1$ is invariant under eventual agreement of fractional parts. -/
theorem isWellDistributedModOne_congr_eventually {s t : ℕ → ℝ}
    (h : ∀ᶠ n in Filter.atTop, Int.fract (s n) = Int.fract (t n)) :
    IsWellDistributedModOne s ↔ IsWellDistributedModOne t :=
  ⟨fun hs ↦ hs.congr_eventually h, fun ht ↦ ht.congr_eventually (h.mono fun _ hn ↦ hn.symm)⟩

/-! ### Vanishing of singleton frequencies and half-open / open interval criteria -/

private noncomputable abbrev propIcc (s : ℕ → ℝ) (a b : ℝ) (N m : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter fun n ↦
    a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ)

private noncomputable abbrev propIco (s : ℕ → ℝ) (a b : ℝ) (N m : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter fun n ↦
    a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) < b).card : ℝ) / (N : ℝ)

private noncomputable abbrev propIoo (s : ℕ → ℝ) (a b : ℝ) (N m : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter fun n ↦
    a < Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) < b).card : ℝ) / (N : ℝ)

private noncomputable abbrev propEq (s : ℕ → ℝ) (c : ℝ) (N m : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s (n + m)) = c).card : ℝ) / (N : ℝ)

private lemma div_card_filter_Icc_le_one (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  rw [div_le_one (Nat.cast_pos.mpr hN)]
  exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))

private lemma abs_div_card_filter_Icc_sub_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) (L : ℝ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) - L| ≤ 1 + |L| := by
  have h0 : 0 ≤ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 := div_card_filter_Icc_le_one P N
  refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg h0]; linarith

/-- For fixed $s$, $c$, and $N$, the shifted singleton frequencies are bounded above by $1$. -/
theorem bddAbove_range_div_card_filter_fract_eq (s : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s (n + m)) = c).card : ℝ) / (N : ℝ)) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact div_card_filter_Icc_le_one _ N⟩

/-- For fixed $s$, $a$, $b$, and $N$, the shifted half-open $[a, b)$ discrepancies are bounded
above in $\mathbb{R}$. -/
theorem bddAbove_range_abs_div_card_filter_fract_Ico_sub (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      |(((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) < b).card : ℝ) / (N : ℝ) - (b - a)|) :=
  ⟨1 + |b - a|, by rintro _ ⟨m, rfl⟩; exact abs_div_card_filter_Icc_sub_le _ N (b - a)⟩

/-- For fixed $s$, $a$, $b$, and $N$, the shifted open $(a, b)$ discrepancies are bounded above in
$\mathbb{R}$. -/
theorem bddAbove_range_abs_div_card_filter_fract_Ioo_sub (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      |(((Finset.Icc 1 N).filter fun n ↦
          a < Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) < b).card : ℝ) / (N : ℝ) - (b - a)|) :=
  ⟨1 + |b - a|, by rintro _ ⟨m, rfl⟩; exact abs_div_card_filter_Icc_sub_le _ N (b - a)⟩

private lemma propIcc_eq_propIco_add_propEq (s : ℕ → ℝ) {a b : ℝ} (hab : a < b) (N m : ℕ) :
    propIcc s a b N m = propIco s a b N m + propEq s b N m := by
  dsimp only [propIcc, propIco, propEq]; rw [← add_div, ← Nat.cast_add]; congr 2
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2.ne h2)]
  congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_union]
  exact ⟨fun ⟨hn, hlo, hhi⟩ ↦ (lt_or_eq_of_le hhi).imp (⟨hn, hlo, ·⟩) (⟨hn, ·⟩),
    fun h ↦ h.elim (fun ⟨hn, hlo, hlt⟩ ↦ ⟨hn, hlo, hlt.le⟩)
      fun ⟨hn, heq⟩ ↦ ⟨hn, heq ▸ hab.le, heq.le⟩⟩

private lemma propIco_eq_propIoo_add_propEq (s : ℕ → ℝ) {a b : ℝ} (hab : a < b) (N m : ℕ) :
    propIco s a b N m = propIoo s a b N m + propEq s a N m := by
  dsimp only [propIco, propIoo, propEq]; rw [← add_div, ← Nat.cast_add]; congr 2
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.1.ne' h2)]
  congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_union]
  exact ⟨fun ⟨hn, hlo, hhi⟩ ↦ (lt_or_eq_of_le hlo).imp (⟨hn, ·, hhi⟩) (⟨hn, ·.symm⟩),
    fun h ↦ h.elim (fun ⟨hn, hlt, hhi⟩ ↦ ⟨hn, hlt.le, hhi⟩)
      fun ⟨hn, heq⟩ ↦ ⟨hn, heq.symm.le, heq ▸ hab⟩⟩

private lemma abs_sub_le_of_eq_add {x y e L : ℝ} (he : 0 ≤ e) (h : x = y + e) :
    |x - L| ≤ |y - L| + e ∧ |y - L| ≤ |x - L| + e := by
  refine ⟨?_, ?_⟩
  · rw [show x - L = (y - L) + e by linarith]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg he])
  · rw [show y - L = (x - L) - e by linarith]; exact (abs_sub _ _).trans (by rw [abs_of_nonneg he])

private lemma tendsto_iSup_of_le_add {ι : Type*} [Nonempty ι] {F G E : ℕ → ι → ℝ} {C₁ C₂ : ℝ}
    (hG_ub : ∀ N i, G N i ≤ C₁) (hE_ub : ∀ N i, E N i ≤ C₂) (hF0 : ∀ N i, 0 ≤ F N i)
    (hG : Filter.Tendsto (fun N ↦ ⨆ i : ι, G N i) Filter.atTop (nhds 0))
    (hE : Filter.Tendsto (fun N ↦ ⨆ i : ι, E N i) Filter.atTop (nhds 0))
    (hle : ∀ N i, F N i ≤ G N i + E N i) :
    Filter.Tendsto (fun N ↦ ⨆ i : ι, F N i) Filter.atTop (nhds 0) := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hGbdd (N : ℕ) : BddAbove (Set.range (G N)) := ⟨C₁, by rintro _ ⟨i, rfl⟩; exact hG_ub N i⟩
  have hEbdd (N : ℕ) : BddAbove (Set.range (E N)) := ⟨C₂, by rintro _ ⟨i, rfl⟩; exact hE_ub N i⟩
  have hFbdd (N : ℕ) : BddAbove (Set.range (F N)) :=
    ⟨C₁ + C₂, by rintro _ ⟨i, rfl⟩; exact (hle N i).trans (add_le_add (hG_ub N i) (hE_ub N i))⟩
  have hsum : Filter.Tendsto (fun N ↦ (⨆ i : ι, G N i) + ⨆ i : ι, E N i)
      Filter.atTop (nhds 0) := by simpa only [add_zero] using hG.add hE
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun N ↦ (hF0 N i₀).trans (le_ciSup (hFbdd N) i₀))
    fun N ↦ ciSup_le fun i ↦ (hle N i).trans
      (add_le_add (le_ciSup (hGbdd N) i) (le_ciSup (hEbdd N) i))

private lemma propEq_eq_zero_of_not_Ico (s : ℕ → ℝ) {c : ℝ} (hc : ¬ (0 ≤ c ∧ c < 1)) (N m : ℕ) :
    propEq s c N m = 0 := by
  have hempty : ((Finset.Icc 1 N).filter fun n ↦ Int.fract (s (n + m)) = c) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro n _ hceq
    exact hc ⟨hceq ▸ Int.fract_nonneg _, hceq ▸ Int.fract_lt_one _⟩
  simp [propEq, hempty]

private lemma tendsto_iSup_propEq_zero_of_shrinking {ι : Type*} [Nonempty ι] {s : ℕ → ℝ}
    {σ : ι → ℕ} (P : ℝ → ℝ → ℕ → ℕ → ℝ) {c : ℝ}
    (hP_ub : ∀ a b N m, |P a b N m - (b - a)| ≤ 1 + |b - a|)
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, b - a ≤ ε / 2 ∧
      (∀ N m, propEq s c N m ≤ P a b N m) ∧
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |P a b N (σ i) - (b - a)|) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, propEq s c N (σ i)) Filter.atTop (nhds 0) := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨a, b, hba, hge, hlim⟩ := hcover ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hbdd_eq : BddAbove (Set.range fun i : ι ↦ propEq s c N (σ i)) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact div_card_filter_Icc_le_one _ N⟩
  have hbdd_P : BddAbove (Set.range fun i : ι ↦ |P a b N (σ i) - (b - a)|) :=
    ⟨1 + |b - a|, by rintro _ ⟨i, rfl⟩; exact hP_ub a b N (σ i)⟩
  have h0 : 0 ≤ ⨆ i : ι, propEq s c N (σ i) :=
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (le_ciSup hbdd_eq i₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have hle : (⨆ i : ι, propEq s c N (σ i)) ≤
      (b - a) + ⨆ i : ι, |P a b N (σ i) - (b - a)| := ciSup_le fun i ↦ by
    linarith [hge N (σ i), le_ciSup hbdd_P i, le_abs_self (P a b N (σ i) - (b - a))]
  have hN₀' := hN₀ N hN; rw [Real.dist_eq, sub_zero] at hN₀'
  linarith [le_abs_self (⨆ i : ι, |P a b N (σ i) - (b - a)|)]

private lemma tendsto_iSup_propEq_zero_of_right_interval {ι : Type*} [Nonempty ι] (s : ℕ → ℝ)
    {σ : ι → ℕ} (P : ℝ → ℝ → ℕ → ℕ → ℝ)
    (hP_ub : ∀ a b N m, |P a b N m - (b - a)| ≤ 1 + |b - a|)
    (hP_ge : ∀ c η N m, 0 < η → propEq s c N m ≤ P c (c + η) N m)
    (hP_lim : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |P a b N (σ i) - (b - a)|) Filter.atTop (nhds 0))
    (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, propEq s c N (σ i)) Filter.atTop (nhds 0) := by
  by_cases hc : 0 ≤ c ∧ c < 1
  · refine tendsto_iSup_propEq_zero_of_shrinking P hP_ub fun ε hε ↦ ?_
    set η := min (ε / 2) (1 - c)
    have hη_pos : 0 < η := lt_min (half_pos hε) (sub_pos.mpr hc.2)
    refine ⟨c, c + η, by linarith [min_le_left (ε / 2) (1 - c)],
      fun N m ↦ hP_ge c η N m hη_pos,
      hP_lim c (c + η) hc.1 (by linarith) (by linarith [min_le_right (ε / 2) (1 - c)])⟩
  · simp_rw [propEq_eq_zero_of_not_Ico s hc, ciSup_const]; exact tendsto_const_nhds

private lemma tendsto_iSup_propEq_zero_of_Icc {ι : Type*} [Nonempty ι] {s : ℕ → ℝ} {σ : ι → ℕ}
    (hIcc : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |propIcc s a b N (σ i) - (b - a)|)
        Filter.atTop (nhds 0)) (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, propEq s c N (σ i)) Filter.atTop (nhds 0) :=
  tendsto_iSup_propEq_zero_of_right_interval s (propIcc s)
    (fun _ _ N _ ↦ abs_div_card_filter_Icc_sub_le _ N _)
    (fun c η N m hη ↦ by
      dsimp only [propEq, propIcc]; gcongr with n _; intro hceq; exact ⟨hceq.symm.le, by linarith⟩)
    hIcc c

private lemma tendsto_iSup_propEq_zero_of_Ioo {ι : Type*} [Nonempty ι] {s : ℕ → ℝ} {σ : ι → ℕ}
    (hIoo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |propIoo s a b N (σ i) - (b - a)|)
        Filter.atTop (nhds 0)) (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, propEq s c N (σ i)) Filter.atTop (nhds 0) := by
  by_cases hc : 0 ≤ c ∧ c < 1
  · rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
    · refine (hIoo 0 1 le_rfl zero_lt_one le_rfl).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      refine iSup_congr fun i ↦ ?_
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hsum : propIoo s 0 1 N (σ i) + propEq s 0 N (σ i) = 1 := by
        rw [← propIco_eq_propIoo_add_propEq s zero_lt_one N (σ i)]; dsimp only [propIco]
        have hself : ((Finset.Icc 1 N).filter fun n ↦
            0 ≤ Int.fract (s (n + σ i)) ∧ Int.fract (s (n + σ i)) < 1) = Finset.Icc 1 N :=
          Finset.filter_eq_self.mpr fun _ _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        rw [hself, Nat.card_Icc, show N + 1 - 1 = N by omega, div_self hNpos.ne']
      have h0 : 0 ≤ propEq s 0 N (σ i) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [show propIoo s 0 1 N (σ i) - (1 - 0) = -propEq s 0 N (σ i) by linarith,
        abs_neg, abs_of_nonneg h0]
    · refine tendsto_iSup_propEq_zero_of_shrinking (propIoo s)
        (fun _ _ N _ ↦ abs_div_card_filter_Icc_sub_le _ N _) fun ε hε ↦ ?_
      set η := min (ε / 4) (min c (1 - c))
      have hη_pos : 0 < η := lt_min (by positivity) (lt_min hc_pos (sub_pos.mpr hc.2))
      have hlo : 0 ≤ c - η := by
        linarith [(min_le_right (ε / 4) (min c (1 - c))).trans (min_le_left c (1 - c))]
      have hhi : c + η ≤ 1 := by
        linarith [(min_le_right (ε / 4) (min c (1 - c))).trans (min_le_right c (1 - c))]
      refine ⟨c - η, c + η, by linarith [min_le_left (ε / 4) (min c (1 - c))],
        fun N m ↦ ?_, hIoo (c - η) (c + η) hlo (by linarith) hhi⟩
      dsimp only [propEq, propIoo]; gcongr with n _; intro hceq; exact ⟨by linarith, by linarith⟩
  · simp_rw [propEq_eq_zero_of_not_Ico s hc, ciSup_const]; exact tendsto_const_nhds

private lemma shift_Icc_iff_Ico {ι : Type*} [Nonempty ι] (s : ℕ → ℝ) (σ : ι → ℕ) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |propIcc s a b N (σ i) - (b - a)|)
        Filter.atTop (nhds 0)) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |propIco s a b N (σ i) - (b - a)|)
        Filter.atTop (nhds 0)) := by
  refine ⟨fun hIcc a b ha hab hb ↦ ?_, fun hIco a b ha hab hb ↦ ?_⟩
  · exact tendsto_iSup_of_le_add
      (fun N _ ↦ abs_div_card_filter_Icc_sub_le _ N (b - a))
      (fun N _ ↦ div_card_filter_Icc_le_one _ N) (fun _ _ ↦ abs_nonneg _)
      (hIcc a b ha hab hb) (tendsto_iSup_propEq_zero_of_Icc hIcc b) fun N i ↦
        (abs_sub_le_of_eq_add (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (propIcc_eq_propIco_add_propEq s hab N (σ i))).2
  · have heq0 := tendsto_iSup_propEq_zero_of_right_interval s (propIco s)
      (fun _ _ N _ ↦ abs_div_card_filter_Icc_sub_le _ N _)
      (fun c η N m hη ↦ by
        dsimp only [propEq, propIco]; gcongr with n _; intro hceq
        exact ⟨hceq.symm.le, by linarith⟩) hIco b
    exact tendsto_iSup_of_le_add
      (fun N _ ↦ abs_div_card_filter_Icc_sub_le _ N (b - a))
      (fun N _ ↦ div_card_filter_Icc_le_one _ N) (fun _ _ ↦ abs_nonneg _)
      (hIco a b ha hab hb) heq0 fun N i ↦
        (abs_sub_le_of_eq_add (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (propIcc_eq_propIco_add_propEq s hab N (σ i))).1

private lemma shift_Icc_iff_Ioo {ι : Type*} [Nonempty ι] (s : ℕ → ℝ) (σ : ι → ℕ) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |propIcc s a b N (σ i) - (b - a)|)
        Filter.atTop (nhds 0)) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |propIoo s a b N (σ i) - (b - a)|)
        Filter.atTop (nhds 0)) := by
  refine ⟨fun hIcc a b ha hab hb ↦ ?_,
    fun hIoo ↦ (shift_Icc_iff_Ico s σ).mpr fun a b ha hab hb ↦ ?_⟩
  · exact tendsto_iSup_of_le_add
      (fun N _ ↦ abs_div_card_filter_Icc_sub_le _ N (b - a))
      (fun N _ ↦ div_card_filter_Icc_le_one _ N) (fun _ _ ↦ abs_nonneg _)
      ((shift_Icc_iff_Ico s σ).mp hIcc a b ha hab hb)
      (tendsto_iSup_propEq_zero_of_Icc hIcc a) fun N i ↦
        (abs_sub_le_of_eq_add (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (propIco_eq_propIoo_add_propEq s hab N (σ i))).2
  · exact tendsto_iSup_of_le_add
      (fun N _ ↦ abs_div_card_filter_Icc_sub_le _ N (b - a))
      (fun N _ ↦ div_card_filter_Icc_le_one _ N) (fun _ _ ↦ abs_nonneg _)
      (hIoo a b ha hab hb) (tendsto_iSup_propEq_zero_of_Ioo hIoo a) fun N i ↦
        (abs_sub_le_of_eq_add (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (propIco_eq_propIoo_add_propEq s hab N (σ i))).1

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$, then every singleton $c \in
\mathbb{R}$ has asymptotic fractional-part frequency zero. -/
theorem IsEquidistributedModOne.tendsto_card_fract_eq_zero {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) (c : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) = c).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have h0 := tendsto_iSup_propEq_zero_of_Icc (ι := Unit) (σ := fun _ ↦ 0) (fun a b ha hab hb ↦ by
    dsimp only [propIcc]
    simpa only [Nat.add_zero, ciSup_const, ← Real.norm_eq_abs, ← tendsto_iff_norm_sub_tendsto_zero]
      using (isEquidistributedModOne_iff s).mp hs a b ha hab hb) c
  dsimp only [propEq] at h0; simpa only [Nat.add_zero, ciSup_const] using h0

/-- If $s : \mathbb{N} \to \mathbb{R}$ is well-distributed modulo $1$, then the supremum over
shifts $m \in \mathbb{N}$ of the empirical frequency of $\{s_{n+m}\} = c$ tends to $0$ for every
$c \in \mathbb{R}$. -/
theorem IsWellDistributedModOne.tendsto_iSup_card_fract_eq_zero {s : ℕ → ℝ}
    (hs : IsWellDistributedModOne s) (c : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ⨆ m : ℕ, (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s (n + m)) = c).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_iSup_propEq_zero_of_Icc (σ := id) ((isWellDistributedModOne_iff s).mp hs) c

private lemma tendsto_unit_iSup_abs_iff (f : ℕ → ℝ) (L : ℝ) :
    Filter.Tendsto f Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun N : ℕ ↦ ⨆ _ : Unit, |f N - L|) Filter.atTop (nhds 0) := by
  simp_rw [ciSup_const, ← Real.norm_eq_abs, ← tendsto_iff_norm_sub_tendsto_zero]

/-- Half-open interval $[a, b)$ characterization of equidistribution modulo $1$. -/
theorem isEquidistributedModOne_iff_Ico (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) < b).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (b - a)) := by
  rw [isEquidistributedModOne_iff]
  have heq := shift_Icc_iff_Ico (ι := Unit) s (fun _ ↦ 0)
  dsimp only [propIcc, propIco] at heq; simp_rw [Nat.add_zero, ← tendsto_unit_iSup_abs_iff] at heq
  exact heq

/-- Open interval $(a, b)$ characterization of equidistribution modulo $1$. -/
theorem isEquidistributedModOne_iff_Ioo (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          a < Int.fract (s n) ∧ Int.fract (s n) < b).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (b - a)) := by
  rw [isEquidistributedModOne_iff]
  have heq := shift_Icc_iff_Ioo (ι := Unit) s (fun _ ↦ 0)
  dsimp only [propIcc, propIoo] at heq; simp_rw [Nat.add_zero, ← tendsto_unit_iSup_abs_iff] at heq
  exact heq

/-- Half-open interval $[a, b)$ characterization of well-distribution modulo $1$. -/
theorem isWellDistributedModOne_iff_Ico (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
        |(((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) < b).card : ℝ) /
          (N : ℝ) - (b - a)|) Filter.atTop (nhds 0) :=
  (isWellDistributedModOne_iff s).trans (shift_Icc_iff_Ico s id)

/-- Open interval $(a, b)$ characterization of well-distribution modulo $1$. -/
theorem isWellDistributedModOne_iff_Ioo (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
        |(((Finset.Icc 1 N).filter fun n ↦
            a < Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) < b).card : ℝ) /
          (N : ℝ) - (b - a)|) Filter.atTop (nhds 0) :=
  (isWellDistributedModOne_iff s).trans (shift_Icc_iff_Ioo s id)

/-! ### Complex $1$-periodic observable criteria and five-way `List.TFAE` bundles -/

private noncomputable def liftPeriodicComplex (g : ℝ → ℂ) (hg : Continuous g)
    (hper : Function.Periodic g 1) : C(UnitAddCircle, ℂ) :=
  ⟨hper.lift, continuous_coinduced_dom.mpr hg⟩

@[simp]
private lemma liftPeriodicComplex_coe (g : ℝ → ℂ) (hg : Continuous g)
    (hper : Function.Periodic g 1) (x : ℝ) :
    liftPeriodicComplex g hg hper (x : UnitAddCircle) = g x := rfl

private lemma integral_unitAddCircle_eq_intervalIntegral (F : C(UnitAddCircle, ℂ)) :
    (∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle) =
      ∫ x in (0 : ℝ)..1, F (x : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]

/-- For any continuous $1$-periodic function $g : \mathbb{R} \to \mathbb{C}$, the family of shifted
empirical-average errors on $\{1, \dots, N\}$ is bounded above in $\mathbb{R}$. -/
theorem bddAbove_range_norm_periodic_complex_avg_sub (s : ℕ → ℝ) {g : ℝ → ℂ}
    (hg : Continuous g) (hper : Function.Periodic g 1) (N : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, g (s (n + m))) - ∫ x in (0 : ℝ)..1, g x‖) := by
  set F := liftPeriodicComplex g hg hper
  refine ⟨2 * ‖F‖, ?_⟩; rintro _ ⟨m, rfl⟩
  have h1 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (s (n + m))‖ ≤ ‖F‖ := by
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (Nat.cast_pos.mpr hN)]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun n _ ↦ F.norm_coe_le_norm (s (n + m))).trans_eq (by simp))
  have h2 : ‖∫ x in (0 : ℝ)..1, g x‖ ≤ ‖F‖ := by
    rw [show (∫ x in (0 : ℝ)..1, g x) = ∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle from
      (integral_unitAddCircle_eq_intervalIntegral F).symm]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (MeasureTheory.integrable_const _)
        (Filter.Eventually.of_forall fun t ↦ F.norm_coe_le_norm t)).trans_eq (by simp))
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (two_mul ‖F‖).symm)

/-- Complex $1$-periodic observable characterization of equidistribution modulo $1$. -/
theorem isEquidistributedModOne_iff_forall_periodic_complex (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔ ∀ g : ℝ → ℂ, Continuous g → Function.Periodic g 1 →
      Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (s n))
        Filter.atTop (nhds (∫ x in (0 : ℝ)..1, g x)) := by
  rw [isEquidistributedModOne_iff_forall_continuousMap]
  refine ⟨fun hF g hg hper ↦ ?_, fun hg F ↦ ?_⟩
  · simpa only [liftPeriodicComplex_coe,
      integral_unitAddCircle_eq_intervalIntegral (liftPeriodicComplex g hg hper)] using
      hF (liftPeriodicComplex g hg hper)
  · rw [integral_unitAddCircle_eq_intervalIntegral F]
    exact hg _ (F.continuous.comp continuous_quotient_mk')
      fun x ↦ congrArg F (AddCircle.coe_add_period 1 x)

/-- Complex $1$-periodic observable characterization of well-distribution modulo $1$. -/
theorem isWellDistributedModOne_iff_forall_periodic_complex (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔ ∀ g : ℝ → ℂ, Continuous g → Function.Periodic g 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
        ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, g (s (n + m))) - ∫ x in (0 : ℝ)..1, g x‖)
        Filter.atTop (nhds 0) := by
  rw [isWellDistributedModOne_iff_forall_continuousMap]
  refine ⟨fun hF g hg hper ↦ ?_, fun hg F ↦ ?_⟩
  · refine (hF (liftPeriodicComplex g hg hper)).congr fun N ↦ iSup_congr fun m ↦ ?_
    rw [integral_unitAddCircle_eq_intervalIntegral (liftPeriodicComplex g hg hper)]; rfl
  · refine (hg _ (F.continuous.comp continuous_quotient_mk')
      fun x ↦ congrArg F (AddCircle.coe_add_period 1 x)).congr fun N ↦ iSup_congr fun m ↦ ?_
    rw [integral_unitAddCircle_eq_intervalIntegral F]; rfl

private lemma tfae_five_of_iff {P₁ P₂ P₃ P₄ P₅ : Prop}
    (h₂ : P₁ ↔ P₂) (h₃ : P₁ ↔ P₃) (h₄ : P₁ ↔ P₄) (h₅ : P₁ ↔ P₅) :
    [P₁, P₂, P₃, P₄, P₅].TFAE := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl | rfl) <;> tauto

/-- Five-way equivalence of Weyl's criterion for equidistribution modulo $1$: interval
equidistribution, real continuous $1$-periodic observables, complex continuous observables on
`UnitAddCircle`, all nonzero integer harmonics, and all positive integer harmonics. -/
theorem tfae_isEquidistributedModOne (s : ℕ → ℝ) :
    [IsEquidistributedModOne s,
      ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
        Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s n))
          Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)),
      ∀ F : C(UnitAddCircle, ℂ),
        Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (s n))
          Filter.atTop (nhds (∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle)),
      ∀ h : ℤ, h ≠ 0 → Filter.Tendsto
        (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n))
        Filter.atTop (nhds 0),
      ∀ h : ℕ, 1 ≤ h → Filter.Tendsto
        (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n))
        Filter.atTop (nhds 0)].TFAE :=
  tfae_five_of_iff (isEquidistributedModOne_iff_forall_periodic s)
    (isEquidistributedModOne_iff_forall_continuousMap s)
    (isEquidistributedModOne_iff_tendsto_stdExp_int s)
    (isEquidistributedModOne_iff_tendsto_stdExp s)

/-- Five-way equivalence of Petersen's criterion for well-distribution modulo $1$: uniform shifted
interval discrepancy vanishing, uniform real continuous $1$-periodic observables, uniform complex
continuous observables on `UnitAddCircle`, all nonzero integer harmonics, and all positive integer
harmonics. -/
theorem tfae_isWellDistributedModOne (s : ℕ → ℝ) :
    [IsWellDistributedModOne s,
      ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
        Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
          |(N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (s (n + m))) - ∫ x in (0 : ℝ)..1, f x|)
          Filter.atTop (nhds 0),
      ∀ F : C(UnitAddCircle, ℂ),
        Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
          ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, F (s (n + m))) -
            ∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle‖) Filter.atTop (nhds 0),
      ∀ h : ℤ, h ≠ 0 → Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖)
        Filter.atTop (nhds 0),
      ∀ h : ℕ, 1 ≤ h → Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖)
        Filter.atTop (nhds 0)].TFAE :=
  tfae_five_of_iff (isWellDistributedModOne_iff_forall_periodic s)
    (isWellDistributedModOne_iff_forall_continuousMap s)
    (isWellDistributedModOne_iff_tendsto_iSup_stdExp_int s)
    (isWellDistributedModOne_iff_tendsto_iSup_stdExp s)

/-! ### Unconditional separation of equidistribution from well-distribution -/

/-- The $k$-th dyadic block $B_k = \{2^k + 1, \dots, 2^k + k\} \subset \mathbb{N}$ of length $k$. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Icc (2 ^ k + 1) (2 ^ k + k)

/-- Definitional equality for `Real.dyadicBlock`. -/
theorem dyadicBlock_def (k : ℕ) : dyadicBlock k = Finset.Icc (2 ^ k + 1) (2 ^ k + k) := rfl

@[simp, grind =]
theorem mem_dyadicBlock_iff {k n : ℕ} :
    n ∈ dyadicBlock k ↔ 2 ^ k + 1 ≤ n ∧ n ≤ 2 ^ k + k := Finset.mem_Icc

@[simp, grind =]
theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = k := by
  rw [dyadicBlock_def, Nat.card_Icc]; omega

private lemma disjoint_dyadicBlock_of_lt {i j : ℕ} (hlt : i < j) :
    Disjoint (dyadicBlock i) (dyadicBlock j) := by
  rw [Finset.disjoint_left]; intro n hni hnj; rw [mem_dyadicBlock_iff] at hni hnj
  have hi : i < 2 ^ i := Nat.lt_two_pow_self
  have hij_pow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hlt
  rw [Nat.pow_succ] at hij_pow; omega

/-- The dyadic blocks $(B_k)_{k \ge 1}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicBlock : Set.PairwiseDisjoint (Set.Ici 1) dyadicBlock := by
  refine (show Set.PairwiseDisjoint Set.univ dyadicBlock from ?_).subset (Set.subset_univ _)
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_dyadicBlock_of_lt hlt
  · exact (disjoint_dyadicBlock_of_lt hgt).symm

/-- Union $B = \bigcup_{k \ge 1} B_k \subseteq \mathbb{N}$ of all positive-index dyadic blocks. -/
def dyadicBlockSet : Set ℕ := ⋃ k ∈ Set.Ici 1, (dyadicBlock k : Set ℕ)

/-- Definitional equality for `Real.dyadicBlockSet`. -/
theorem dyadicBlockSet_def : dyadicBlockSet = ⋃ k ∈ Set.Ici 1, (dyadicBlock k : Set ℕ) := rfl

@[simp, grind =]
theorem mem_dyadicBlockSet_iff {n : ℕ} :
    n ∈ dyadicBlockSet ↔ ∃ k, 1 ≤ k ∧ 2 ^ k + 1 ≤ n ∧ n ≤ 2 ^ k + k := by
  simp only [dyadicBlockSet_def, Set.mem_iUnion, Set.mem_Ici, Finset.mem_coe, mem_dyadicBlock_iff,
    exists_prop]

/-- Bounded-search characterization of membership in `Real.dyadicBlockSet`. -/
theorem mem_dyadicBlockSet_iff_exists_mem_Icc {n : ℕ} :
    n ∈ dyadicBlockSet ↔ ∃ k ∈ Finset.Icc 1 n, n ∈ dyadicBlock k := by
  rw [mem_dyadicBlockSet_iff]
  refine ⟨fun ⟨k, hk1, hlo, hhi⟩ ↦ ⟨k, Finset.mem_Icc.mpr ⟨hk1, ?_⟩,
      mem_dyadicBlock_iff.mpr ⟨hlo, hhi⟩⟩, fun ⟨k, hk, hnk⟩ ↦ ?_⟩
  · have hk_pow : k < 2 ^ k := Nat.lt_two_pow_self; omega
  · rw [mem_dyadicBlock_iff] at hnk; exact ⟨k, (Finset.mem_Icc.mp hk).1, hnk.1, hnk.2⟩

/-- Computable decidability of membership in `Real.dyadicBlockSet`. -/
instance instDecidableMemDyadicBlockSet (n : ℕ) : Decidable (n ∈ dyadicBlockSet) :=
  decidable_of_iff (∃ k ∈ Finset.Icc 1 n, n ∈ dyadicBlock k)
    mem_dyadicBlockSet_iff_exists_mem_Icc.symm

/-- Sequence $s : \mathbb{N} \to \mathbb{R}$ separating equidistribution from well-distribution
modulo $1$: equal to $0$ on `Real.dyadicBlockSet` and to $n\sqrt{2}$ on its complement. -/
noncomputable def dyadicSeparationSeq (n : ℕ) : ℝ :=
  if ∃ k ∈ Finset.Icc 1 n, n ∈ dyadicBlock k then 0 else (n : ℝ) * √2

/-- Definitional equality for `Real.dyadicSeparationSeq`. -/
theorem dyadicSeparationSeq_def (n : ℕ) :
    dyadicSeparationSeq n =
      if ∃ k ∈ Finset.Icc 1 n, n ∈ dyadicBlock k then 0 else (n : ℝ) * √2 := rfl

@[simp, grind =]
theorem dyadicSeparationSeq_of_mem {n : ℕ} (hn : n ∈ dyadicBlockSet) :
    dyadicSeparationSeq n = 0 := by
  rw [dyadicSeparationSeq_def]; split_ifs with h
  · rfl
  · exact absurd (mem_dyadicBlockSet_iff_exists_mem_Icc.mp hn) h

@[simp, grind =]
theorem dyadicSeparationSeq_of_notMem {n : ℕ} (hn : n ∉ dyadicBlockSet) :
    dyadicSeparationSeq n = (n : ℝ) * √2 := by
  rw [dyadicSeparationSeq_def]; split_ifs with h
  · exact absurd (mem_dyadicBlockSet_iff_exists_mem_Icc.mpr h) hn
  · rfl

private lemma cube_le_sixteen_mul_two_pow (k : ℕ) : k ^ 3 ≤ 16 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge k 4 with hk4 | hk4
    · interval_cases k <;> norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk4
      calc (4 + m + 1) ^ 3
        _ = 125 + 75 * m + 15 * m ^ 2 + 1 * m ^ 3 := by ring
        _ ≤ 128 + 96 * m + 24 * m ^ 2 + 2 * m ^ 3 := by gcongr <;> norm_num
        _ = 2 * (4 + m) ^ 3 := by ring
        _ ≤ 2 * (16 * 2 ^ (4 + m)) := Nat.mul_le_mul_left 2 ih
        _ = 16 * 2 ^ (4 + m + 1) := by rw [Nat.pow_succ]; ring

/-- The union `Real.dyadicBlockSet` of dyadic blocks has asymptotic natural density zero. -/
theorem tendsto_card_dyadicBlockSet_div_zero :
    Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (· ∈ dyadicBlockSet)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt (16 / ε)
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    subst h0; linarith [hB, div_pos (by norm_num : (0 : ℝ) < 16) hε]
  refine ⟨max 2 (2 ^ B), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_left hN
  have hNB : 2 ^ B ≤ N := le_of_max_le_right hN
  set K := Nat.log 2 N
  have hBK : B ≤ K := Nat.le_log_of_pow_le Nat.one_lt_two hNB
  have hK1 : 1 ≤ K := hB1.trans hBK
  have hpowK : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hltK : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two N
  have hcard_le : ((Finset.Icc 1 N).filter (· ∈ dyadicBlockSet)).card ≤ K ^ 2 := by
    have hsub : (Finset.Icc 1 N).filter (· ∈ dyadicBlockSet) ⊆
        (Finset.Icc 1 K).biUnion dyadicBlock := by
      intro n hn; rw [Finset.mem_filter, Finset.mem_Icc, mem_dyadicBlockSet_iff] at hn
      rcases hn with ⟨⟨_, hnN⟩, k, hk1, hlo, hhi⟩
      have hkK : k < K + 1 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (by omega)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩,
        mem_dyadicBlock_iff.mpr ⟨hlo, hhi⟩⟩
    calc ((Finset.Icc 1 N).filter (· ∈ dyadicBlockSet)).card
      _ ≤ ((Finset.Icc 1 K).biUnion dyadicBlock).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (dyadicBlock k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Icc 1 K, k := by simp
      _ ≤ (Finset.Icc 1 K).card • K :=
          Finset.sum_le_card_nsmul _ _ K fun k hk ↦ (Finset.mem_Icc.mp hk).2
      _ = K ^ 2 := by rw [Nat.card_Icc, show K + 1 - 1 = K by omega, smul_eq_mul, sq]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
  have hK_cubed : (K : ℝ) * ((K ^ 2 : ℕ) : ℝ) ≤ 16 * (N : ℝ) := by
    have hcR : ((K ^ 3 : ℕ) : ℝ) ≤ 16 * (N : ℝ) := by
      exact_mod_cast (cube_le_sixteen_mul_two_pow K).trans (by omega)
    push_cast at hcR ⊢; linarith [show (K : ℝ) * (K : ℝ) ^ 2 = (K : ℝ) ^ 3 by ring]
  have hdiv_le : (((Finset.Icc 1 N).filter (· ∈ dyadicBlockSet)).card : ℝ) / (N : ℝ) ≤
      16 / (K : ℝ) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hNpos.le).trans
      ((div_le_div_iff₀ hNpos hKpos).mpr (by linarith))
  have hKB_le : 16 / (K : ℝ) ≤ 16 / (B : ℝ) := by gcongr
  have hBeps : 16 / (B : ℝ) < ε :=
    (div_lt_iff₀ hBpos).mpr (((div_lt_iff₀ hε).mp hB).trans_eq (mul_comm _ _))
  linarith

private lemma sum_Icc_stdExp_mul_eq_sum_Ioc (N : ℕ) (β : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β) =
      ∑ k ∈ Finset.Ioc (0 : ℤ) (N : ℤ), CircleMethod.stdExp ((k : ℝ) * β) := by
  refine Finset.sum_bij (fun n _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; exact ⟨by omega, by omega⟩
  · intro _ _ _ _ h; exact Int.ofNat.inj h
  · intro k hk; rw [Finset.mem_Ioc] at hk
    exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  · intro n _; rw [Int.cast_natCast]

private lemma isEquidistributedModOne_mul_sqrt_two :
    IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * √2) := by
  rw [isEquidistributedModOne_iff_tendsto_stdExp]; intro h hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set β : ℝ := (h : ℝ) * √2
  have hβ_irr : Irrational β := irrational_sqrt_two.natCast_mul (by omega)
  have hdist_ne : distInt β ≠ 0 := fun h0 ↦ by
    obtain ⟨m, hm⟩ := distInt_eq_zero_iff.mp h0; exact hβ_irr ⟨m, by exact_mod_cast hm.symm⟩
  have hdist_pos : 0 < distInt β := lt_of_le_of_ne (distInt_nonneg β) (Ne.symm hdist_ne)
  have hrhs : Filter.Tendsto (fun N : ℕ ↦ (distInt β)⁻¹ / (N : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_atTop_nhds_zero_nat.const_mul (distInt β)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  simp_rw [show ∀ n : ℕ, (h : ℝ) * ((n : ℝ) * √2) = (n : ℝ) * β by intro n; dsimp [β]; ring]
  rw [sum_Icc_stdExp_mul_eq_sum_Ioc]
  exact (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Nat.cast_nonneg N) β).trans
    (expSumCap_le_inv_distInt hdist_pos)

/-- The sequence `Real.dyadicSeparationSeq` is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_dyadicSeparationSeq :
    IsEquidistributedModOne dyadicSeparationSeq := by
  refine isEquidistributedModOne_mul_sqrt_two.congr_zero_density ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_card_dyadicBlockSet_div_zero
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun N ↦ ?_
  gcongr with n _; intro hneq; by_contra hnot
  exact hneq (by rw [dyadicSeparationSeq_of_notMem hnot])

/-- The sequence `Real.dyadicSeparationSeq` is not well-distributed modulo $1$. -/
theorem not_isWellDistributedModOne_dyadicSeparationSeq :
    ¬ IsWellDistributedModOne dyadicSeparationSeq := by
  intro hs
  have hlim := (isWellDistributedModOne_iff dyadicSeparationSeq).mp hs
    (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 4) (by norm_num)
  set N := max N₀ 1
  have hN1 : 1 ≤ N := le_of_max_le_right (le_refl N)
  have hlt := hN₀ N (le_of_max_le_left (le_refl N))
  rw [Real.dist_eq, sub_zero] at hlt
  have hempty : ((Finset.Icc 1 N).filter fun n ↦
      (1 / 4 : ℝ) ≤ Int.fract (dyadicSeparationSeq (n + 2 ^ N)) ∧
        Int.fract (dyadicSeparationSeq (n + 2 ^ N)) ≤ 3 / 4) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro n hn; rw [Finset.mem_Icc] at hn
    have hmem : n + 2 ^ N ∈ dyadicBlockSet :=
      mem_dyadicBlockSet_iff.mpr ⟨N, hN1, by omega, by omega⟩
    rw [dyadicSeparationSeq_of_mem hmem, Int.fract_zero]; norm_num
  have hge := abs_div_card_filter_fract_sub_le_iSup dyadicSeparationSeq (1 / 4) (3 / 4) N (2 ^ N)
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div] at hge
  have hhalf : |(0 : ℝ) - (3 / 4 - 1 / 4)| = 1 / 2 := by norm_num
  rw [hhalf] at hge
  linarith [le_abs_self
    (⨆ k : ℕ, |(((Finset.Icc 1 N).filter fun n ↦
        (1 / 4 : ℝ) ≤ Int.fract (dyadicSeparationSeq (n + k)) ∧
          Int.fract (dyadicSeparationSeq (n + k)) ≤ 3 / 4).card : ℝ) /
      (N : ℝ) - (3 / 4 - 1 / 4)|)]

/-- Strict separation of equidistribution from well-distribution modulo $1$: there exists a real
sequence that is equidistributed modulo $1$ yet not well-distributed modulo $1$. -/
theorem exists_isEquidistributedModOne_and_not_isWellDistributedModOne :
    ∃ s : ℕ → ℝ, IsEquidistributedModOne s ∧ ¬ IsWellDistributedModOne s :=
  ⟨dyadicSeparationSeq, isEquidistributedModOne_dyadicSeparationSeq,
    not_isWellDistributedModOne_dyadicSeparationSeq⟩

end Real
