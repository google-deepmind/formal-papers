module

public import PaperLib.Dynamics.Torus.KroneckerApprox

import Mathlib.Analysis.Real.Cardinality

/-!
# Continuous-Multiplier Simultaneous Kronecker Approximation

This module develops continuous positive real-multiplier simultaneous Kronecker Diophantine
approximation for $\mathbb{Q}$-linearly independent families $s : \iota \to \mathbb{R}$ over a
finite index type $\iota$, together with Mondal's open-interval partition lemma into $Q$ equal
subintervals of $(0, 1)$ modulo $1$.

By uncountability of $(0, \infty)$ against the countability of rational linear combinations,
every $\mathbb{Q}$-linearly independent family $s : \iota \to \mathbb{R}$ admits a positive
scaling $t > 0$ such that $\{1\} \cup \{t s_j \mid j \in \iota\}$ remains $\mathbb{Q}$-linearly
independent. Applying integer-multiplier Kronecker approximation to $t s$ with multiplier $q \ge 1$
then produces $r = q t > 0$ simultaneously approximating any real target modulo $\mathbb{Z}^\iota$,
yielding density of $\{r s \bmod \mathbb{Z}^\iota \mid r > 0\}$ in `UnitAddTorus ι` and Mondal's
partition lemma.

## Main declarations

- `UnitAddTorus.exists_pos_linearIndependent_option_smul`,
  `UnitAddTorus.exists_pos_linearIndependent_cons_smul`
- `UnitAddTorus.exists_pos_abs_mul_sub_sub_lt`,
  `UnitAddTorus.denseRange_pos_smul_torusMk`,
  `UnitAddTorus.exists_pos_dist_torusMk_lt`
- `UnitAddTorus.exists_pos_mem_Ioo_div_mod_one`,
  `UnitAddTorus.exists_pos_mem_Ioo_div_mod_one_finset`,
  `UnitAddTorus.exists_pos_mem_Ioo_div_mod_one_set`
- `UnitAddTorus.linearIndependent_vecCons_one_sqrt_two`,
  `UnitAddTorus.exists_pos_abs_mul_vecCons_one_sqrt_two_sub_sub_lt`,
  `UnitAddTorus.exists_pos_mem_Ioo_div_mod_one_vecCons_one_sqrt_two`
- `UnitAddTorus.not_linearIndependent_vecCons_zero`,
  `UnitAddTorus.not_exists_pos_abs_mul_vecCons_zero_sub_half_lt`,
  `UnitAddTorus.not_exists_pos_mem_Ioo_div_mod_one_vecCons_zero`,
  `UnitAddTorus.not_linearIndependent_vecCons_one_two`,
  `UnitAddTorus.not_exists_pos_abs_mul_vecCons_one_two_sub_lt`,
  `UnitAddTorus.not_exists_pos_mem_Ioo_div_mod_one_vecCons_one_two`

## References

* K. D. Anderson, *Dynamics of a Rotated Orthogonal Gravitational Wedge Billiard*,
  arXiv:2206.04997 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace UnitAddTorus

section ContinuousScaling

/-- Given a `ℚ`-linearly independent family `s : ι → ℝ` over a finite index type `ι`, there exists
`t > 0` such that `Option.elim' (1 : ℝ) (fun j ↦ t * s j)` is `ℚ`-linearly independent. -/
theorem exists_pos_linearIndependent_option_smul {ι : Type*} [Finite ι] {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) :
    ∃ t : ℝ, 0 < t ∧ LinearIndependent ℚ (Option.elim' (1 : ℝ) (fun j ↦ t * s j)) := by
  classical
  cases nonempty_fintype ι
  let badRatio : ℚ × (ι → ℚ) → ℝ :=
    fun p ↦ -(p.1 : ℝ) / ∑ j : ι, (p.2 j : ℝ) * s j
  have hIoi : ¬ (Set.Ioi (0 : ℝ)).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioi_real, not_le]
    exact Cardinal.aleph0_lt_continuum
  have hnot_sub : ¬ Set.Ioi (0 : ℝ) ⊆ Set.range badRatio :=
    fun hsub ↦ hIoi ((Set.countable_range badRatio).mono hsub)
  obtain ⟨t, ht_pos, ht_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨t, ht_pos, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g none : ℝ) + t * ∑ j : ι, (g (some j) : ℝ) * s j = 0 := by
    rw [Fintype.sum_option] at hg
    simp only [Option.elim'_none, Option.elim'_some, Rat.smul_def, mul_one] at hg
    have hmul : ∑ j : ι, (g (some j) : ℝ) * (t * s j) =
        t * ∑ j : ι, (g (some j) : ℝ) * s j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  let c : ι → ℚ := fun j ↦ g (some j)
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hS_ne : ∑ j : ι, (c j : ℝ) * s j ≠ 0 := by
      intro hS0
      have hc0 := (Fintype.linearIndependent_iff.mp hs) c (by
        simpa only [Rat.smul_def] using hS0)
      exact hc_ne (funext hc0)
    apply ht_not
    refine ⟨(g none, c), ?_⟩
    dsimp [badRatio]
    have hsum' : (g none : ℝ) + t * ∑ j : ι, (c j : ℝ) * s j = 0 := hsum
    rw [div_eq_iff hS_ne]
    linarith
  have hc_some : ∀ j : ι, g (some j) = 0 := fun j ↦ congr_fun hc_zero j
  have hnone : g none = 0 := by
    have h0 : (g none : ℝ) = 0 := by
      have hsum' := hsum
      simp only [hc_some, Rat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
        add_zero] at hsum'
      exact hsum'
    exact_mod_cast h0
  intro x
  cases x with
  | none => exact hnone
  | some j => exact hc_some j

/-- `Fin k` specialization of `exists_pos_linearIndependent_option_smul`: if `s : Fin k → ℝ` is
`ℚ`-linearly independent, then there exists `t > 0` such that `Fin.cons (1 : ℝ) (fun j ↦ t * s j)`
is `ℚ`-linearly independent. -/
theorem exists_pos_linearIndependent_cons_smul {k : ℕ} {s : Fin k → ℝ}
    (hs : LinearIndependent ℚ s) :
    ∃ t : ℝ, 0 < t ∧ LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j ↦ t * s j)) := by
  obtain ⟨t, ht_pos, ht_li⟩ := exists_pos_linearIndependent_option_smul hs
  refine ⟨t, ht_pos, ?_⟩
  have hcomp : Fin.cons (1 : ℝ) (fun j ↦ t * s j) ∘ (finSuccEquiv k).symm =
      Option.elim' (1 : ℝ) (fun j ↦ t * s j) := by
    ext x
    cases x <;> simp
  rw [← hcomp] at ht_li
  exact (linearIndependent_equiv (finSuccEquiv k).symm).mp ht_li

end ContinuousScaling

section ContinuousKroneckerApprox

/-- **Continuous-multiplier simultaneous Kronecker approximation**: if `s : ι → ℝ` is
`ℚ`-linearly independent over a finite index type `ι`, then for every target `α : ι → ℝ` and
`ε > 0`, there exist `r > 0` and `p : ι → ℤ` such that `|r * s j - p j - α j| < ε` for all
`j : ι`. -/
theorem exists_pos_abs_mul_sub_sub_lt {ι : Type*} [Finite ι] {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) (α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (p : ι → ℤ), 0 < r ∧ ∀ j : ι, |r * s j - (p j : ℝ) - α j| < ε := by
  cases nonempty_fintype ι
  obtain ⟨t, ht_pos, ht_li⟩ := exists_pos_linearIndependent_option_smul hs
  obtain ⟨q, p, hq_ge, hqp⟩ := exists_nat_ge_abs_mul_sub_sub_lt_of_isNonResonantModZ
    (isNonResonantModZ_of_linearIndependent_option ht_li) 1 α hε
  refine ⟨(q : ℝ) * t, p, mul_pos (Nat.cast_pos.mpr hq_ge) ht_pos, fun j ↦ ?_⟩
  simpa only [mul_assoc] using hqp j

/-- **Continuous-multiplier torus density**: if `s : ι → ℝ` is `ℚ`-linearly independent over a
finite index type `ι`, then the positive-ray projection `{torusMk (r • s) | r > 0}` is dense in
`UnitAddTorus ι`. -/
theorem denseRange_pos_smul_torusMk {ι : Type*} [Finite ι] {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) :
    DenseRange (fun r : Set.Ioi (0 : ℝ) ↦ torusMk ((r : ℝ) • s)) := by
  classical
  cases nonempty_fintype ι
  rw [denseRange_iff_closure_range]
  ext z
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨α, rfl⟩ := surjective_torusMk z
  obtain ⟨r, p, hr_pos, hrp⟩ := exists_pos_abs_mul_sub_sub_lt hs α hε
  refine ⟨⟨r, hr_pos⟩, ?_⟩
  rw [dist_comm, dist_pi_lt_iff hε]
  intro j
  have hpj : torusMk ((r : ℝ) • s) j = ((r * s j - (p j : ℝ) : ℝ) : UnitAddCircle) := by
    have hsub : torusMk (fun i ↦ r * s i - (p i : ℝ)) = torusMk ((r : ℝ) • s) := by
      rw [show (fun i ↦ r * s i - (p i : ℝ)) = (r • s) - (fun i ↦ (p i : ℝ)) from rfl,
        torusMk_sub, torusMk_intCast, sub_zero]
    rw [← hsub, torusMk_apply]
  rw [hpj, torusMk_apply, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  have hle : ‖(((r * s j - (p j : ℝ)) - α j : ℝ) : UnitAddCircle)‖ ≤
      |r * s j - (p j : ℝ) - α j| :=
    (QuotientAddGroup.norm_mk_le_norm).trans_eq (Real.norm_eq_abs _)
  exact lt_of_le_of_lt hle (hrp j)

/-- Metric distance form of continuous-multiplier torus density on `UnitAddTorus ι`: for every
`z : UnitAddTorus ι` and `ε > 0`, there exists `r > 0` with `dist (torusMk (r • s)) z < ε`. -/
theorem exists_pos_dist_torusMk_lt {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) (z : UnitAddTorus ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ dist (torusMk (r • s)) z < ε := by
  obtain ⟨⟨r, hr⟩, hdist⟩ :=
    Metric.denseRange_iff.mp (denseRange_pos_smul_torusMk hs) z ε hε
  rw [dist_comm] at hdist
  exact ⟨r, hr, hdist⟩

end ContinuousKroneckerApprox

section OpenIntervalPartition

/-- **Mondal's open-interval partition lemma (indexed form)**: given a `ℚ`-linearly independent
family `s : ι → ℝ` over a finite index type `ι`, `0 < Q`, and an assignment `q : ι → Fin Q`,
there exists `r > 0` such that for every `j : ι`, there exists `p : ℤ` with
`r * s j - p ∈ Set.Ioo ((q j : ℝ) / Q) (((q j : ℝ) + 1) / Q)`. -/
theorem exists_pos_mem_Ioo_div_mod_one {ι : Type*} [Finite ι] {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) {Q : ℕ} (hQ : 0 < Q) (q : ι → Fin Q) :
    ∃ r : ℝ, 0 < r ∧
      ∀ j : ι, ∃ p : ℤ, r * s j - (p : ℝ) ∈ Set.Ioo ((q j : ℝ) / Q) (((q j : ℝ) + 1) / Q) := by
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let α : ι → ℝ := fun j ↦ ((q j : ℝ) + 1 / 2) / (Q : ℝ)
  have hε : (0 : ℝ) < 1 / (2 * (Q : ℝ)) := by positivity
  obtain ⟨r, p, hr_pos, hrp⟩ := exists_pos_abs_mul_sub_sub_lt hs α hε
  refine ⟨r, hr_pos, fun j ↦ ⟨p j, ?_⟩⟩
  obtain ⟨hlo, hhi⟩ := abs_sub_lt_iff.mp (hrp j)
  constructor
  · have hsub : α j - 1 / (2 * (Q : ℝ)) = (q j : ℝ) / (Q : ℝ) := by
      dsimp [α]
      field_simp [hQR.ne']
      ring
    linarith
  · have hadd : α j + 1 / (2 * (Q : ℝ)) = ((q j : ℝ) + 1) / (Q : ℝ) := by
      dsimp [α]
      field_simp [hQR.ne']
      ring
    linarith

/-- **Mondal's open-interval partition lemma (`Finset` partition form)**: if `S : Finset ℝ` is
`ℚ`-linearly independent and partitioned into `Q > 0` pairwise disjoint finsets `P q`, then there
exists `r > 0` such that for every `q : Fin Q` and `x ∈ P q`, there exists `p : ℤ` with
`r * x - p ∈ Set.Ioo ((q : ℝ) / Q) (((q : ℝ) + 1) / Q)`. -/
theorem exists_pos_mem_Ioo_div_mod_one_finset {S : Finset ℝ}
    (hS : LinearIndependent ℚ ((↑) : S → ℝ)) {Q : ℕ} (hQ : 0 < Q)
    {P : Fin Q → Finset ℝ} (hcover : Finset.univ.biUnion P = S)
    (hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (P q₁) (P q₂)) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : Fin Q, ∀ x ∈ P q,
      ∃ p : ℤ, r * x - (p : ℝ) ∈ Set.Ioo ((q : ℝ) / Q) (((q : ℝ) + 1) / Q) := by
  classical
  have hmem : ∀ x : S, ∃ q : Fin Q, (x : ℝ) ∈ P q := fun x ↦ by
    have hx : (x : ℝ) ∈ Finset.univ.biUnion P := hcover ▸ x.property
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hx
  let qFn : S → Fin Q := fun x ↦ Classical.choose (hmem x)
  have hqFn : ∀ x : S, (x : ℝ) ∈ P (qFn x) := fun x ↦ Classical.choose_spec (hmem x)
  obtain ⟨r, hr_pos, hr⟩ := exists_pos_mem_Ioo_div_mod_one hS hQ qFn
  refine ⟨r, hr_pos, fun q x hx ↦ ?_⟩
  have hxS : x ∈ S := by
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hx⟩
  have hq_eq : qFn ⟨x, hxS⟩ = q := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (hqFn ⟨x, hxS⟩) hx
  simpa only [hq_eq] using hr ⟨x, hxS⟩

/-- **Mondal's open-interval partition lemma (finite `Set` partition form)**: if `S : Set ℝ` is
finite, `ℚ`-linearly independent, and partitioned into `Q > 0` pairwise disjoint subsets `P q`, then
there exists `r > 0` such that for every `q : Fin Q` and `x ∈ P q`, there exists `p : ℤ` with
`r * x - p ∈ Set.Ioo ((q : ℝ) / Q) (((q : ℝ) + 1) / Q)`. -/
theorem exists_pos_mem_Ioo_div_mod_one_set {S : Set ℝ} (hS_fin : S.Finite)
    (hS : LinearIndependent ℚ ((↑) : S → ℝ)) {Q : ℕ} (hQ : 0 < Q)
    {P : Fin Q → Set ℝ} (hcover : (⋃ q : Fin Q, P q) = S)
    (hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (P q₁) (P q₂)) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : Fin Q, ∀ x ∈ P q,
      ∃ p : ℤ, r * x - (p : ℝ) ∈ Set.Ioo ((q : ℝ) / Q) (((q : ℝ) + 1) / Q) := by
  classical
  have : Finite S := hS_fin
  have hmem : ∀ x : S, ∃ q : Fin Q, (x : ℝ) ∈ P q := fun x ↦ by
    have hx : (x : ℝ) ∈ ⋃ q : Fin Q, P q := hcover ▸ x.property
    simpa only [Set.mem_iUnion] using hx
  let qFn : S → Fin Q := fun x ↦ Classical.choose (hmem x)
  have hqFn : ∀ x : S, (x : ℝ) ∈ P (qFn x) := fun x ↦ Classical.choose_spec (hmem x)
  obtain ⟨r, hr_pos, hr⟩ := exists_pos_mem_Ioo_div_mod_one hS hQ qFn
  refine ⟨r, hr_pos, fun q x hx ↦ ?_⟩
  have hxS : x ∈ S := by
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨q, hx⟩
  have hq_eq : qFn ⟨x, hxS⟩ = q := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hqFn ⟨x, hxS⟩) hx
  simpa only [hq_eq] using hr ⟨x, hxS⟩

end OpenIntervalPartition

section Witnesses

private lemma half_le_abs_int_add_half (k : ℤ) : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
  have h1 : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs (by omega)
  have h1R : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by exact_mod_cast h1
  have h2 : |(2 * (k : ℝ) + 1)| = 2 * |(k : ℝ) + 1 / 2| := by
    rw [show (2 * (k : ℝ) + 1) = 2 * ((k : ℝ) + 1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Positive `ℚ`-linear independence witness: the vector `![1, √2] : Fin 2 → ℝ` is `ℚ`-linearly
independent. -/
theorem linearIndependent_vecCons_one_sqrt_two :
    LinearIndependent ℚ (![1, √2] : Fin 2 → ℝ) := by
  have heq : (![1, √2] : Fin 2 → ℝ) = Fin.cons (1 : ℝ) (fun _ : Fin 1 ↦ √2) := by
    ext i
    fin_cases i <;> rfl
  rw [heq]
  exact linearIndependent_cons_one_sqrt_two_fin_one

/-- Positive non-vacuity witness for continuous-multiplier Kronecker approximation at
`s = ![1, √2]`. -/
theorem exists_pos_abs_mul_vecCons_one_sqrt_two_sub_sub_lt (α : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (p : Fin 2 → ℤ), 0 < r ∧
      ∀ j : Fin 2, |r * (![1, √2] : Fin 2 → ℝ) j - (p j : ℝ) - α j| < ε :=
  exists_pos_abs_mul_sub_sub_lt linearIndependent_vecCons_one_sqrt_two α hε

/-- Positive non-vacuity witness for Mondal's open-interval partition lemma at `s = ![1, √2]`. -/
theorem exists_pos_mem_Ioo_div_mod_one_vecCons_one_sqrt_two {Q : ℕ} (hQ : 0 < Q)
    (q : Fin 2 → Fin Q) :
    ∃ r : ℝ, 0 < r ∧
      ∀ j : Fin 2, ∃ p : ℤ,
        r * (![1, √2] : Fin 2 → ℝ) j - (p : ℝ) ∈ Set.Ioo ((q j : ℝ) / Q) (((q j : ℝ) + 1) / Q) :=
  exists_pos_mem_Ioo_div_mod_one linearIndependent_vecCons_one_sqrt_two hQ q

/-- Negative linear-independence witness: `![0] : Fin 1 → ℝ` is not `ℚ`-linearly independent. -/
theorem not_linearIndependent_vecCons_zero : ¬ LinearIndependent ℚ (![0] : Fin 1 → ℝ) := by
  intro hli
  have h0 : (1 : ℚ) • (![0] : Fin 1 → ℝ) 0 = 0 := by simp
  have hne := (Fintype.linearIndependent_iff.mp hli) (fun _ ↦ 1) (by simp) 0
  exact one_ne_zero hne

/-- Sharpness witness (`s = ![0]`): continuous-multiplier Kronecker approximation fails for
`s = ![0]`, target `α = ![1 / 2]`, and tolerance `ε = 1 / 4`. -/
theorem not_exists_pos_abs_mul_vecCons_zero_sub_half_lt :
    ¬ ∃ (r : ℝ) (p : Fin 1 → ℤ), 0 < r ∧
      ∀ j : Fin 1, |r * (![0] : Fin 1 → ℝ) j - (p j : ℝ) - (1 / 2 : ℝ)| < 1 / 4 := by
  rintro ⟨r, p, -, hrp⟩
  have h0 : |((-p 0 : ℤ) : ℝ) - 1 / 2| < 1 / 4 := by
    have htmp := hrp 0
    simp only [Matrix.cons_val_zero, mul_zero, zero_sub] at htmp
    simpa using htmp
  have hge : (1 / 2 : ℝ) ≤ |((-p 0 : ℤ) : ℝ) - 1 / 2| := by
    rw [Int.cast_neg, show -(p 0 : ℝ) - 1 / 2 = -((p 0 : ℝ) + 1 / 2) by ring, abs_neg]
    exact half_le_abs_int_add_half (p 0)
  linarith

/-- Sharpness witness (`s = ![0]`): Mondal's open-interval partition lemma fails for `s = ![0]`,
`Q = 2`, and `q = ![0]`. -/
theorem not_exists_pos_mem_Ioo_div_mod_one_vecCons_zero :
    ¬ ∃ r : ℝ, 0 < r ∧
      ∀ j : Fin 1, ∃ p : ℤ,
        r * (![0] : Fin 1 → ℝ) j - (p : ℝ) ∈ Set.Ioo ((0 : ℝ) / 2) (((0 : ℝ) + 1) / 2) := by
  rintro ⟨r, -, hr⟩
  obtain ⟨p, hp_lo, hp_hi⟩ := hr 0
  simp only [Matrix.cons_val_zero, mul_zero, zero_sub, zero_div, zero_add] at hp_lo hp_hi
  have hp_lt : p < 0 := by
    have : (p : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hp_gt : -1 < p := by
    have : ((-1 : ℤ) : ℝ) < (p : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Negative linear-independence witness: `![1, 2] : Fin 2 → ℝ` is not `ℚ`-linearly independent. -/
theorem not_linearIndependent_vecCons_one_two :
    ¬ LinearIndependent ℚ (![1, 2] : Fin 2 → ℝ) := by
  intro hli
  have hc := (Fintype.linearIndependent_iff.mp hli) ![2, -1] (by
    rw [Fin.sum_univ_two]
    simp [Rat.smul_def]) 0
  norm_num at hc

/-- Sharpness witness (`s = ![1, 2]`): continuous-multiplier Kronecker approximation fails for
`s = ![1, 2]`, target `α = ![0, 1 / 2]`, and tolerance `ε = 1 / 8`. -/
theorem not_exists_pos_abs_mul_vecCons_one_two_sub_lt :
    ¬ ∃ (r : ℝ) (p : Fin 2 → ℤ), 0 < r ∧
      ∀ j : Fin 2, |r * (![1, 2] : Fin 2 → ℝ) j - (p j : ℝ) - (![0, 1 / 2] : Fin 2 → ℝ) j| <
        1 / 8 := by
  rintro ⟨r, p, -, hrp⟩
  have h0 : |r - (p 0 : ℝ)| < 1 / 8 := by simpa using hrp 0
  have h1 : |r * 2 - (p 1 : ℝ) - 1 / 2| < 1 / 8 := by simpa using hrp 1
  have hsub : |((p 1 - 2 * p 0 : ℤ) : ℝ) + 1 / 2| < 3 / 8 := by
    calc |((p 1 - 2 * p 0 : ℤ) : ℝ) + 1 / 2|
        = |2 * (r - (p 0 : ℝ)) - (r * 2 - (p 1 : ℝ) - 1 / 2)| := by
            push_cast
            ring_nf
      _ ≤ |2 * (r - (p 0 : ℝ))| + |r * 2 - (p 1 : ℝ) - 1 / 2| := abs_sub _ _
      _ = 2 * |r - (p 0 : ℝ)| + |r * 2 - (p 1 : ℝ) - 1 / 2| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ < 2 * (1 / 8) + 1 / 8 := by linarith
      _ = 3 / 8 := by norm_num
  linarith [half_le_abs_int_add_half (p 1 - 2 * p 0)]

/-- Sharpness witness (`s = ![1, 2]`): Mondal's open-interval partition lemma fails for
`s = ![1, 2]`, `Q = 3`, and `q = ![0, 2]`. -/
theorem not_exists_pos_mem_Ioo_div_mod_one_vecCons_one_two :
    ¬ ∃ r : ℝ, 0 < r ∧
      ∀ j : Fin 2, ∃ p : ℤ,
        r * (![1, 2] : Fin 2 → ℝ) j - (p : ℝ) ∈
          Set.Ioo (((![0, 2] : Fin 2 → Fin 3) j : ℝ) / 3)
            ((((![0, 2] : Fin 2 → Fin 3) j : ℝ) + 1) / 3) := by
  rintro ⟨r, -, hr⟩
  obtain ⟨p₀, hp0_lo, hp0_hi⟩ := hr 0
  obtain ⟨p₁, hp1_lo, hp1_hi⟩ := hr 1
  simp only [Matrix.cons_val_zero, mul_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    CharP.cast_eq_zero, zero_div, zero_add] at hp0_lo hp0_hi
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] at hp1_lo hp1_hi
  norm_num at hp1_lo hp1_hi
  have hp_gt : (-1 : ℤ) < p₁ - 2 * p₀ := by
    have : ((-1 : ℤ) : ℝ) < ((p₁ - 2 * p₀ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hp_lt : p₁ - 2 * p₀ < (0 : ℤ) := by
    have : ((p₁ - 2 * p₀ : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega

end Witnesses

end UnitAddTorus
