/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Topological.SetValued.Chaos

/-!
# Three-Branch Sawtooth Exactness and Continuous Devaney-Chaotic Separation on $[0, 1]$

Under standard Lean axioms, this module constructs the canonical interval counterexample separating
Devaney chaos and transitivity of a continuous surjective set-valued map
$F : [0, 1] \to \mathcal{P}([0, 1])$ from positive topological transitivity and positive Devaney
chaos of its generalized inverse limit $\sigma : \varprojlim F \to \varprojlim F$:

1. **Three-branch sawtooth map (`Dynamics.sawtoothThree`, `Dynamics.sawtoothThreeIcc`)**:
   piecewise-linear continuous surjection $f : [0, 1] \to [0, 1]$ given by $3 x$ on $[0, 1/3]$,
   $2 - 3 x$ on $[1/3, 2/3]$, and $3 x - 2$ on $[2/3, 1]$, satisfying $f(1/2) = 1/2$, ternary
   iterate formula $f^{[n]}((k + t)/3^n) \in \{t, 1 - t\}$, topological exactness, and positive
   Devaney chaos on $[0, 1]$.
2. **Continuous second branch (`Dynamics.sawtoothThreePerturb`,
   `Dynamics.sawtoothThreePerturbIcc`)**: piecewise-linear continuous map $g : [0, 1] \to [0, 1]$
   equal to $1/2$ on $[0, 1/20]$, interpolating linearly from $1/2$ to $3/10$ on $[1/20, 1/10]$,
   and agreeing with $f$ on $[1/10, 1]$.
3. **Hemicontinuous surjective set-valued map (`SetValuedMap.sawtoothPairIcc`)**:
   $F(x) = \{f(x), g(x)\}$ on $[0, 1]$ is both upper and lower hemicontinuous with nonempty
   closed values, satisfies $F([0, 1]) = [0, 1]$, and is Devaney chaotic on $[0, 1]$, whereas
   $\sigma : \varprojlim F \to \varprojlim F$ is not positively topologically transitive (hence not
   positively Devaney chaotic) because any thread entering
   $\{y_0 \in (1/3, 2/3),\, y_1 \in [0, 1/20)\}$ at time $n \ge 1$ has $x_n = 1/2$ and is forced
   backward through $F(1/2) = \{1/2\}$ to $x_0 = 1/2 \notin [0, 1/4)$.

## Main definitions

- `Dynamics.sawtoothThree`, `Dynamics.sawtoothThreeIcc`: three-branch sawtooth map on `ℝ` and on
  `Set.Icc (0 : ℝ) 1`.
- `Dynamics.sawtoothThreePerturb`, `Dynamics.sawtoothThreePerturbIcc`: continuous companion branch
  on `ℝ` and `Set.Icc (0 : ℝ) 1`.
- `SetValuedMap.sawtoothPairIcc`: hemicontinuous surjective two-valued map $F(x) = \{f(x), g(x)\}$
  on `Set.Icc (0 : ℝ) 1`.

## Main results

- `Dynamics.exists_sawtoothThreeIcc_iterate_image_eq_univ`,
  `Dynamics.isPositivelyTransitive_sawtoothThreeIcc`,
  `Dynamics.dense_periodicPts_sawtoothThreeIcc`,
  `Dynamics.isPositivelyDevaneyChaotic_sawtoothThreeIcc`: topological exactness and positive
  Devaney chaos of `Dynamics.sawtoothThreeIcc`.
- `SetValuedMap.upperHemicontinuous_sawtoothPairIcc`,
  `SetValuedMap.lowerHemicontinuous_sawtoothPairIcc`,
  `SetValuedMap.isTransitive_sawtoothPairIcc`, `SetValuedMap.dense_periodicPts_sawtoothPairIcc`,
  `SetValuedMap.isDevaneyChaotic_sawtoothPairIcc`: continuity, surjectivity, and Devaney chaos of
  `SetValuedMap.sawtoothPairIcc`.
- `SetValuedMap.not_isPositivelyTransitive_shift_sawtoothPairIcc`,
  `SetValuedMap.not_isPositivelyDevaneyChaotic_shift_sawtoothPairIcc`,
  `SetValuedMap.exists_continuous_isDevaneyChaotic_not_isPositivelyTransitive_shift`: separation of
  base Devaney chaos from shift transitivity and shift Devaney chaos.

## Implementation notes

- All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), matching the informal specification.
- Namespaces `Dynamics` and `SetValuedMap` are preserved intact for downstream compatibility.

## References

* Yingcui Zhao, Lidong Wang, Nan Wang, *Devaney Chaos on a Set-valued Map and Its Inverse
  Limit*, arXiv:2210.13719 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace Dynamics

/-! ### Three-branch sawtooth map on `ℝ` and `[0, 1]` -/

/-- The three-branch continuous sawtooth map $f : \mathbb{R} \to \mathbb{R}$ defined by
$\max(\min(3 x, 2 - 3 x), 3 x - 2)$, which equals $3 x$ on $[0, 1/3]$, $2 - 3 x$ on $[1/3, 2/3]$,
and $3 x - 2$ on $[2/3, 1]$. -/
@[expose] noncomputable def sawtoothThree (x : ℝ) : ℝ :=
  max (min (3 * x) (2 - 3 * x)) (3 * x - 2)

/-- Definitional unfolding of `Dynamics.sawtoothThree`. -/
lemma sawtoothThree_def :
    sawtoothThree = fun x : ℝ ↦ max (min (3 * x) (2 - 3 * x)) (3 * x - 2) :=
  rfl

/-- Pointwise evaluation of `Dynamics.sawtoothThree`. -/
@[simp, grind =]
lemma sawtoothThree_apply (x : ℝ) :
    sawtoothThree x = max (min (3 * x) (2 - 3 * x)) (3 * x - 2) :=
  rfl

/-- `Dynamics.sawtoothThree` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_sawtoothThree : Continuous sawtoothThree := by
  rw [sawtoothThree_def]
  fun_prop

/-- Left-branch formula: `sawtoothThree x = 3 * x` for `x ≤ 1 / 3`. -/
lemma sawtoothThree_of_le_third {x : ℝ} (hx : x ≤ 1 / 3) :
    sawtoothThree x = 3 * x := by
  rw [sawtoothThree_apply, min_eq_left (by linarith), max_eq_left (by linarith)]

/-- Middle-branch formula: `sawtoothThree x = 2 - 3 * x` for `1 / 3 ≤ x ≤ 2 / 3`. -/
lemma sawtoothThree_of_third_le_of_le_two_thirds {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    sawtoothThree x = 2 - 3 * x := by
  rw [sawtoothThree_apply, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Right-branch formula: `sawtoothThree x = 3 * x - 2` for `2 / 3 ≤ x`. -/
lemma sawtoothThree_of_two_thirds_le {x : ℝ} (hx : 2 / 3 ≤ x) :
    sawtoothThree x = 3 * x - 2 := by
  rw [sawtoothThree_apply, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Odd-symmetry identity: `sawtoothThree (1 - x) = 1 - sawtoothThree x` for all `x : ℝ`. -/
lemma sawtoothThree_one_sub (x : ℝ) :
    sawtoothThree (1 - x) = 1 - sawtoothThree x := by
  rcases le_total x (1 / 3) with h1 | h1
  · rw [sawtoothThree_of_le_third h1, sawtoothThree_of_two_thirds_le (by linarith)]
    ring
  · rcases le_total x (2 / 3) with h2 | h2
    · rw [sawtoothThree_of_third_le_of_le_two_thirds h1 h2,
        sawtoothThree_of_third_le_of_le_two_thirds (by linarith) (by linarith)]
      ring
    · rw [sawtoothThree_of_two_thirds_le h2, sawtoothThree_of_le_third (by linarith)]
      ring

/-- Special value of `Dynamics.sawtoothThree` at `0`. -/
lemma sawtoothThree_zero : sawtoothThree 0 = 0 := by norm_num [sawtoothThree_apply]

/-- Special value of `Dynamics.sawtoothThree` at `1 / 2`. -/
lemma sawtoothThree_half : sawtoothThree (1 / 2) = 1 / 2 := by
  norm_num [sawtoothThree_apply]

/-- Special value of `Dynamics.sawtoothThree` at `1`. -/
lemma sawtoothThree_one : sawtoothThree 1 = 1 := by norm_num [sawtoothThree_apply]

/-- `Dynamics.sawtoothThree` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_sawtoothThree_Icc : MapsTo sawtoothThree (Icc 0 1) (Icc 0 1) := by
  rintro x ⟨hx0, hx1⟩
  rcases le_total x (1 / 3) with h1 | h1
  · rw [sawtoothThree_of_le_third h1]
    exact ⟨by linarith, by linarith⟩
  · rcases le_total x (2 / 3) with h2 | h2
    · rw [sawtoothThree_of_third_le_of_le_two_thirds h1 h2]
      exact ⟨by linarith, by linarith⟩
    · rw [sawtoothThree_of_two_thirds_le h2]
      exact ⟨by linarith, by linarith⟩

/-- Restriction of `Dynamics.sawtoothThree` to the unit interval `Set.Icc (0 : ℝ) 1`. -/
@[expose] noncomputable def sawtoothThreeIcc : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  mapsTo_sawtoothThree_Icc.restrict sawtoothThree (Icc 0 1) (Icc 0 1)

/-- Definitional unfolding of `Dynamics.sawtoothThreeIcc`. -/
lemma sawtoothThreeIcc_def :
    sawtoothThreeIcc = mapsTo_sawtoothThree_Icc.restrict sawtoothThree (Icc 0 1) (Icc 0 1) :=
  rfl

/-- Coercion evaluation for `Dynamics.sawtoothThreeIcc`. -/
@[simp, grind =]
lemma coe_sawtoothThreeIcc (x : Icc (0 : ℝ) 1) :
    (sawtoothThreeIcc x : ℝ) = sawtoothThree x :=
  rfl

/-- Coercion of iterates of `Dynamics.sawtoothThreeIcc`. -/
@[simp]
lemma coe_sawtoothThreeIcc_iterate (n : ℕ) (x : Icc (0 : ℝ) 1) :
    ((sawtoothThreeIcc^[n] x : Icc (0 : ℝ) 1) : ℝ) = sawtoothThree^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- `Dynamics.sawtoothThreeIcc` is continuous on `Set.Icc (0 : ℝ) 1`. -/
@[continuity, fun_prop]
theorem continuous_sawtoothThreeIcc : Continuous sawtoothThreeIcc :=
  Continuous.subtype_mk (continuous_sawtoothThree.comp continuous_subtypeVal) _

/-- Surjectivity of `Dynamics.sawtoothThreeIcc` on `Set.Icc (0 : ℝ) 1`. -/
theorem surjective_sawtoothThreeIcc : Function.Surjective sawtoothThreeIcc := fun y ↦ by
  refine ⟨⟨y.val / 3, by linarith [y.property.1], by linarith [y.property.2]⟩, ?_⟩
  ext
  simp only [coe_sawtoothThreeIcc]
  rw [sawtoothThree_of_le_third (by linarith [y.property.2])]
  ring

/-- **Ternary sawtooth iterate formula**: for every `n : ℕ`, `k < 3 ^ n`, and `t ∈ [0, 1]`,
`sawtoothThree^[n] ((k + t) / 3 ^ n)` equals `t` when `k` is even and `1 - t` when `k` is odd. -/
theorem sawtoothThree_iterate_ternary {n k : ℕ} {t : ℝ} (hk : k < 3 ^ n)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    sawtoothThree^[n] (((k : ℝ) + t) / (3 : ℝ) ^ n) = if Even k then t else 1 - t := by
  induction n generalizing k t with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | succ n ih =>
    -- Step 1: Decompose `k = 3 * q + r` and reduce via the `(n, q)` induction hypothesis.
    let q : ℕ := k / 3
    let r : ℕ := k % 3
    let s : ℝ := ((r : ℝ) + t) / 3
    have hk_eq : k = 3 * q + r := (Nat.div_add_mod k 3).symm
    have hq_lt : q < 3 ^ n := by
      have : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
      omega
    have hr_lt : r < 3 := Nat.mod_lt k (by decide)
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      have hr_le : (r : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hr_lt
      have hr_nonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      exact ⟨by dsimp [s]; linarith [ht.1, hr_nonneg], by dsimp [s]; linarith [ht.2, hr_le]⟩
    have harg : ((k : ℝ) + t) / (3 : ℝ) ^ (n + 1) = ((q : ℝ) + s) / (3 : ℝ) ^ n := by
      rw [show (k : ℝ) = 3 * (q : ℝ) + (r : ℝ) by exact_mod_cast hk_eq]
      dsimp [s]
      rw [pow_succ]
      field_simp
      ring
    rw [Function.iterate_succ', Function.comp_apply, harg, ih hq_lt hs_mem]
    -- Step 2: Evaluate one sawtooth step at `s` and combine parities of `q` and `r`.
    have hstep_s : sawtoothThree s = if Even r then t else 1 - t := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
      · simp only [s, hr0, Nat.cast_zero, zero_add, Even.zero, ↓reduceIte]
        rw [sawtoothThree_of_le_third (by linarith [ht.2])]
        ring
      · simp only [s, hr1, Nat.cast_one, Nat.not_even_one, ↓reduceIte]
        rw [sawtoothThree_of_third_le_of_le_two_thirds (by linarith [ht.1]) (by linarith [ht.2])]
        ring
      · have he2 : Even (2 : ℕ) := ⟨1, rfl⟩
        simp only [s, hr2, Nat.cast_ofNat, he2, ↓reduceIte]
        rw [sawtoothThree_of_two_thirds_le (by linarith [ht.1])]
        ring
    have hpar : Even k ↔ (Even q ↔ Even r) := by
      have hne3 : ¬ Even (3 : ℕ) := by decide
      rw [hk_eq, Nat.even_add, Nat.even_mul]
      simp [hne3]
    by_cases hqe : Even q
    · simp only [hqe, ↓reduceIte, hstep_s]
      by_cases hre : Even r
      · have hke : Even k := hpar.mpr ⟨fun _ ↦ hre, fun _ ↦ hqe⟩
        simp [hre, hke]
      · have hkne : ¬ Even k := fun hk' ↦ hre ((hpar.mp hk').mp hqe)
        simp [hre, hkne]
    · simp only [hqe, ↓reduceIte, sawtoothThree_one_sub s, hstep_s]
      by_cases hre : Even r
      · have hkne : ¬ Even k := fun hk' ↦ hqe ((hpar.mp hk').mpr hre)
        simp [hre, hkne]
      · have hke : Even k := hpar.mpr ⟨fun h ↦ absurd h hqe, fun h ↦ absurd h hre⟩
        simp [hre, hke]

private lemma exists_ternary_scale_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 / (3 : ℝ) ^ n < ε := by
  obtain ⟨N, hN_gt⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 3)
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hpow_gt : 2 / ε < (3 : ℝ) ^ max N 1 :=
    hN_gt.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left N 1))
  rw [div_lt_iff₀ (by positivity)]
  have hmul := mul_lt_mul_of_pos_right hpow_gt hε
  rw [div_mul_cancel₀ 2 hε.ne'] at hmul
  linarith

private lemma abs_sub_min_floor_le_one_ternary {q : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hq0 : 0 ≤ q) (hqM : q ≤ (M : ℝ)) : |q - ((min (M - 1) ⌊q⌋₊ : ℕ) : ℝ)| ≤ 1 := by
  rcases le_or_gt ⌊q⌋₊ (M - 1) with hfl | hfl
  · rw [min_eq_right hfl, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hq0))]
    linarith [Nat.lt_floor_add_one q]
  · rw [min_eq_left hfl.le]
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
    have hge : (M : ℝ) - 1 ≤ q := hM1 ▸ (Nat.cast_le.mpr hfl.le).trans (Nat.floor_le hq0)
    rw [hM1, abs_of_nonneg (by linarith)]
    linarith

private lemma ternary_cell_subset_ball {x₀ : Icc (0 : ℝ) 1} {n : ℕ} {ε : ℝ}
    (h2_div : 2 / (3 : ℝ) ^ n < ε) :
    let k : ℕ := min (3 ^ n - 1) ⌊x₀.val * (3 : ℝ) ^ n⌋₊
    ∀ y : Icc (0 : ℝ) 1,
      y.val ∈ Icc ((k : ℝ) / (3 : ℝ) ^ n) (((k : ℝ) + 1) / (3 : ℝ) ^ n) →
      y ∈ Metric.ball x₀ ε := by
  intro k y hy
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hM : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hk_diff := abs_sub_min_floor_le_one_ternary hM (mul_nonneg x₀.property.1 hpow_pos.le)
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; nlinarith [x₀.property.2])
  have h1 := (abs_le.mp hk_diff).1
  have h2 := (abs_le.mp hk_diff).2
  have h3 := (div_le_iff₀ hpow_pos).mp hy.1
  have h4 := (le_div_iff₀ hpow_pos).mp hy.2
  have hdiff_mul : |(y.val - x₀.val) * (3 : ℝ) ^ n| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hpow_pos] at hdiff_mul
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  exact ((le_div_iff₀ hpow_pos).mpr hdiff_mul).trans_lt h2_div

private lemma exists_ternary_cell_subset {U : Set (Icc (0 : ℝ) 1)}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ n k : ℕ, 1 ≤ n ∧ k < 3 ^ n ∧
      ∀ y : Icc (0 : ℝ) 1,
        y.val ∈ Icc ((k : ℝ) / (3 : ℝ) ^ n) (((k : ℝ) + 1) / (3 : ℝ) ^ n) → y ∈ U := by
  obtain ⟨x₀, hx₀U⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀U
  obtain ⟨n, hn, h2_div⟩ := exists_ternary_scale_lt hε
  let k : ℕ := min (3 ^ n - 1) ⌊x₀.val * (3 : ℝ) ^ n⌋₊
  have hk_lt : k < 3 ^ n := by
    have hM : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    dsimp [k]
    omega
  exact ⟨n, k, hn, hk_lt, fun y hy ↦ hball (ternary_cell_subset_ball h2_div y hy)⟩

/-- **Topological exactness of `Dynamics.sawtoothThreeIcc`**: every nonempty open subset `U` of
`Set.Icc (0 : ℝ) 1` maps onto `Set.univ` under `sawtoothThreeIcc^[n]` for some `n ≥ 1`. -/
theorem exists_sawtoothThreeIcc_iterate_image_eq_univ {U : Set (Icc (0 : ℝ) 1)}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ n : ℕ, 1 ≤ n ∧ sawtoothThreeIcc^[n] '' U = Set.univ := by
  obtain ⟨n, k, hn, hk_lt, hcell⟩ := exists_ternary_cell_subset hUo hUne
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  refine ⟨n, hn, Set.eq_univ_of_forall fun z ↦ ?_⟩
  let t : ℝ := if Even k then z.val else 1 - z.val
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := by
    dsimp [t]
    split_ifs <;> exact ⟨by linarith [z.property.1, z.property.2], by linarith [z.property.1,
        z.property.2]⟩
  let y_val : ℝ := ((k : ℝ) + t) / (3 : ℝ) ^ n
  have hy_Icc : y_val ∈ Icc (0 : ℝ) 1 := by
    have hk_le : (k : ℝ) + 1 ≤ (3 : ℝ) ^ n := by exact_mod_cast hk_lt
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨div_nonneg (add_nonneg hk_nn ht_mem.1) hpow_pos.le,
      (div_le_one hpow_pos).mpr (by linarith [ht_mem.2, hk_le])⟩
  let y : Icc (0 : ℝ) 1 := ⟨y_val, hy_Icc⟩
  have hy_cell : y.val ∈ Icc ((k : ℝ) / (3 : ℝ) ^ n) (((k : ℝ) + 1) / (3 : ℝ) ^ n) :=
    ⟨div_le_div_of_nonneg_right (by linarith [ht_mem.1]) hpow_pos.le,
      div_le_div_of_nonneg_right (by linarith [ht_mem.2]) hpow_pos.le⟩
  refine ⟨y, hcell y hy_cell, ?_⟩
  ext
  rw [coe_sawtoothThreeIcc_iterate]
  dsimp [y, y_val]
  rw [sawtoothThree_iterate_ternary hk_lt ht_mem]
  dsimp [t]
  split_ifs <;> ring

/-- `Dynamics.sawtoothThreeIcc` is positively topologically transitive on `[0, 1]`. -/
theorem isPositivelyTransitive_sawtoothThreeIcc :
    IsPositivelyTransitive sawtoothThreeIcc := by
  intro U V hUo hUne _ hVne
  obtain ⟨n, hn, huniv⟩ := exists_sawtoothThreeIcc_iterate_image_eq_univ hUo hUne
  refine ⟨n, hn, ?_⟩
  rw [huniv, Set.univ_inter]
  exact hVne

/-- Periodic points of `Dynamics.sawtoothThreeIcc` are dense in `[0, 1]`. -/
theorem dense_periodicPts_sawtoothThreeIcc :
    Dense (Function.periodicPts sawtoothThreeIcc) := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨n, k, hn, hk_lt, hcell⟩ := exists_ternary_cell_subset hUo hUne
  have hpow_ge3 : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide) hn : 3 ^ 1 ≤ 3 ^ n)
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ n := by linarith
  have hk_le : (k : ℝ) + 1 ≤ (3 : ℝ) ^ n := by exact_mod_cast hk_lt
  by_cases hke : Even k
  · let p_val : ℝ := (k : ℝ) / ((3 : ℝ) ^ n - 1)
    have hsub_pos : (0 : ℝ) < (3 : ℝ) ^ n - 1 := by linarith
    have hp_Icc : p_val ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hsub_pos.le, (div_le_one hsub_pos).mpr (by linarith)⟩
    let p : Icc (0 : ℝ) 1 := ⟨p_val, hp_Icc⟩
    have hp_cell : p.val ∈ Icc ((k : ℝ) / (3 : ℝ) ^ n) (((k : ℝ) + 1) / (3 : ℝ) ^ n) := by
      refine ⟨div_le_div_of_nonneg_left (Nat.cast_nonneg k) hsub_pos (by linarith), ?_⟩
      rw [div_le_div_iff₀ hsub_pos hpow_pos]
      nlinarith
    refine ⟨p, hcell p hp_cell, Function.mem_periodicPts.mpr ⟨n, hn, ?_⟩⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    ext
    rw [coe_sawtoothThreeIcc_iterate]
    have harg : p.val = ((k : ℝ) + p_val) / (3 : ℝ) ^ n := by
      dsimp [p, p_val]
      field_simp
      ring
    conv_lhs => rw [harg]
    rw [sawtoothThree_iterate_ternary hk_lt hp_Icc, ite_eq_left_iff.mpr (fun h ↦ absurd hke h)]
  · let p_val : ℝ := ((k : ℝ) + 1) / ((3 : ℝ) ^ n + 1)
    have hadd_pos : (0 : ℝ) < (3 : ℝ) ^ n + 1 := by linarith
    have hp_Icc : p_val ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by positivity) hadd_pos.le, (div_le_one hadd_pos).mpr (by linarith)⟩
    let t : ℝ := 1 - p_val
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp_Icc.2], by linarith [hp_Icc.1]⟩
    let p : Icc (0 : ℝ) 1 := ⟨p_val, hp_Icc⟩
    have hp_cell : p.val ∈ Icc ((k : ℝ) / (3 : ℝ) ^ n) (((k : ℝ) + 1) / (3 : ℝ) ^ n) := by
      refine ⟨?_, div_le_div_of_nonneg_left (by positivity) hpow_pos (by linarith)⟩
      rw [div_le_div_iff₀ hpow_pos hadd_pos]
      nlinarith
    refine ⟨p, hcell p hp_cell, Function.mem_periodicPts.mpr ⟨n, hn, ?_⟩⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    ext
    rw [coe_sawtoothThreeIcc_iterate]
    have harg : p.val = ((k : ℝ) + t) / (3 : ℝ) ^ n := by
      dsimp [p, t, p_val]
      field_simp
      ring
    conv_lhs => rw [harg]
    rw [sawtoothThree_iterate_ternary hk_lt ht_Icc,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hke)]
    dsimp [t, p]
    ring

private instance instInfiniteIccZeroOne : Infinite (Icc (0 : ℝ) 1) :=
  ((Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono Set.Ioo_subset_Icc_self).to_subtype

/-- `Dynamics.sawtoothThreeIcc` is positively Devaney chaotic on `Set.Icc (0 : ℝ) 1`. -/
theorem isPositivelyDevaneyChaotic_sawtoothThreeIcc :
    IsPositivelyDevaneyChaotic sawtoothThreeIcc :=
  ⟨isPositivelyTransitive_sawtoothThreeIcc, dense_periodicPts_sawtoothThreeIcc,
    isSensitive_of_isPositivelyTransitive continuous_sawtoothThreeIcc
      isPositivelyTransitive_sawtoothThreeIcc dense_periodicPts_sawtoothThreeIcc⟩

/-! ### Continuous companion branch `sawtoothThreePerturb` -/

/-- Continuous companion map $g : \mathbb{R} \to \mathbb{R}$ equal to $1/2$ on $(-\infty, 1/20]$,
interpolating linearly from $1/2$ to $3/10$ on $[1/20, 1/10]$, and agreeing with
`Dynamics.sawtoothThree` on $[1/10, \infty)$. -/
@[expose] noncomputable def sawtoothThreePerturb (x : ℝ) : ℝ :=
  if x ≤ 1 / 10 then min (1 / 2) (7 / 10 - 4 * x) else sawtoothThree x

/-- Definitional unfolding of `Dynamics.sawtoothThreePerturb`. -/
lemma sawtoothThreePerturb_def :
    sawtoothThreePerturb = fun x : ℝ ↦
      if x ≤ 1 / 10 then min (1 / 2) (7 / 10 - 4 * x) else sawtoothThree x :=
  rfl

/-- Pointwise evaluation of `Dynamics.sawtoothThreePerturb`. -/
@[simp, grind =]
lemma sawtoothThreePerturb_apply (x : ℝ) :
    sawtoothThreePerturb x =
      if x ≤ 1 / 10 then min (1 / 2) (7 / 10 - 4 * x) else sawtoothThree x :=
  rfl

/-- On `(-\infty, 1/20]`, `sawtoothThreePerturb x = 1 / 2`. -/
lemma sawtoothThreePerturb_of_le_twentieth {x : ℝ} (hx : x ≤ 1 / 20) :
    sawtoothThreePerturb x = 1 / 2 := by
  have hx10 : x ≤ 1 / 10 := by linarith
  rw [sawtoothThreePerturb_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx10 h),
    min_eq_left (by linarith)]

/-- On `[1/10, \infty)`, `sawtoothThreePerturb x = sawtoothThree x`. -/
lemma sawtoothThreePerturb_of_tenth_le {x : ℝ} (hx : 1 / 10 ≤ x) :
    sawtoothThreePerturb x = sawtoothThree x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [sawtoothThreePerturb_apply, sawtoothThree_of_le_third (by norm_num)]
    norm_num
  · rw [sawtoothThreePerturb_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)]

/-- `Dynamics.sawtoothThreePerturb` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_sawtoothThreePerturb : Continuous sawtoothThreePerturb := by
  rw [sawtoothThreePerturb_def]
  refine Continuous.if_le ?_ continuous_sawtoothThree continuous_id continuous_const fun x hx ↦ ?_
  · fun_prop
  · have hx' : x = 1 / 10 := hx
    rw [hx', sawtoothThree_of_le_third (by norm_num)]
    norm_num

/-- `Dynamics.sawtoothThreePerturb` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_sawtoothThreePerturb_Icc : MapsTo sawtoothThreePerturb (Icc 0 1) (Icc 0 1) := by
  rintro x ⟨hx0, hx1⟩
  by_cases hx10 : x ≤ 1 / 10
  · rw [sawtoothThreePerturb_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx10 h)]
    rcases le_total (1 / 2 : ℝ) (7 / 10 - 4 * x) with hmin | hmin
    · rw [min_eq_left hmin]
      norm_num
    · rw [min_eq_right hmin]
      exact ⟨by linarith, by linarith⟩
  · rw [sawtoothThreePerturb_of_tenth_le (le_of_not_ge hx10)]
    exact mapsTo_sawtoothThree_Icc ⟨hx0, hx1⟩

/-- Restriction of `Dynamics.sawtoothThreePerturb` to `Set.Icc (0 : ℝ) 1`. -/
@[expose] noncomputable def sawtoothThreePerturbIcc : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  mapsTo_sawtoothThreePerturb_Icc.restrict sawtoothThreePerturb (Icc 0 1) (Icc 0 1)

/-- Definitional unfolding of `Dynamics.sawtoothThreePerturbIcc`. -/
lemma sawtoothThreePerturbIcc_def :
    sawtoothThreePerturbIcc =
      mapsTo_sawtoothThreePerturb_Icc.restrict sawtoothThreePerturb (Icc 0 1) (Icc 0 1) :=
  rfl

/-- Coercion evaluation for `Dynamics.sawtoothThreePerturbIcc`. -/
@[simp, grind =]
lemma coe_sawtoothThreePerturbIcc (x : Icc (0 : ℝ) 1) :
    (sawtoothThreePerturbIcc x : ℝ) = sawtoothThreePerturb x :=
  rfl

/-- `Dynamics.sawtoothThreePerturbIcc` is continuous on `Set.Icc (0 : ℝ) 1`. -/
@[continuity, fun_prop]
theorem continuous_sawtoothThreePerturbIcc : Continuous sawtoothThreePerturbIcc :=
  Continuous.subtype_mk (continuous_sawtoothThreePerturb.comp continuous_subtypeVal) _

end Dynamics

/-! ### Hemicontinuous surjective set-valued separation example on `[0, 1]` -/

namespace SetValuedMap

/-- The hemicontinuous surjective two-valued map $F(x) = \{f(x), g(x)\}$ on `Set.Icc (0 : ℝ) 1`,
where `f = Dynamics.sawtoothThreeIcc` and `g = Dynamics.sawtoothThreePerturbIcc`. -/
@[expose] noncomputable def sawtoothPairIcc (x : Icc (0 : ℝ) 1) : Set (Icc (0 : ℝ) 1) :=
  {Dynamics.sawtoothThreeIcc x, Dynamics.sawtoothThreePerturbIcc x}

/-- Definitional unfolding of `SetValuedMap.sawtoothPairIcc`. -/
lemma sawtoothPairIcc_def :
    sawtoothPairIcc = fun x : Icc (0 : ℝ) 1 ↦
      {Dynamics.sawtoothThreeIcc x, Dynamics.sawtoothThreePerturbIcc x} :=
  rfl

/-- Pointwise evaluation of `SetValuedMap.sawtoothPairIcc`. -/
@[simp, grind =]
lemma sawtoothPairIcc_apply (x : Icc (0 : ℝ) 1) :
    sawtoothPairIcc x = {Dynamics.sawtoothThreeIcc x, Dynamics.sawtoothThreePerturbIcc x} :=
  rfl

/-- Every fiber of `SetValuedMap.sawtoothPairIcc` is nonempty. -/
theorem nonempty_sawtoothPairIcc (x : Icc (0 : ℝ) 1) : (sawtoothPairIcc x).Nonempty :=
  ⟨Dynamics.sawtoothThreeIcc x, Or.inl rfl⟩

/-- Every fiber of `SetValuedMap.sawtoothPairIcc` is closed. -/
theorem isClosed_sawtoothPairIcc (x : Icc (0 : ℝ) 1) : IsClosed (sawtoothPairIcc x) :=
  ((Set.finite_singleton _).insert _).isClosed

/-- `SetValuedMap.sawtoothPairIcc` is surjective onto `Set.Icc (0 : ℝ) 1`. -/
theorem image_sawtoothPairIcc_univ :
    SetValuedMap.image sawtoothPairIcc Set.univ = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Dynamics.surjective_sawtoothThreeIcc y
  exact SetValuedMap.mem_image_iff.mpr ⟨x, Set.mem_univ x, Or.inl rfl⟩

/-- `SetValuedMap.sawtoothPairIcc` is upper hemicontinuous everywhere. -/
theorem upperHemicontinuous_sawtoothPairIcc :
    UpperHemicontinuous sawtoothPairIcc := by
  rw [sawtoothPairIcc_def]
  exact upperHemicontinuous_pair Dynamics.continuous_sawtoothThreeIcc
    Dynamics.continuous_sawtoothThreePerturbIcc

/-- `SetValuedMap.sawtoothPairIcc` is lower hemicontinuous everywhere. -/
theorem lowerHemicontinuous_sawtoothPairIcc :
    LowerHemicontinuous sawtoothPairIcc := by
  rw [sawtoothPairIcc_def]
  exact lowerHemicontinuous_pair Dynamics.continuous_sawtoothThreeIcc
    Dynamics.continuous_sawtoothThreePerturbIcc

/-- `SetValuedMap.sawtoothPairIcc` is transitive on `[0, 1]`. -/
theorem isTransitive_sawtoothPairIcc : IsTransitive sawtoothPairIcc := by
  intro U V hUo hUne hVo hVne
  obtain ⟨n, hn, z, ⟨x₀, hx₀, hzx⟩, hzV⟩ :=
    Dynamics.isPositivelyTransitive_sawtoothThreeIcc U V hUo hUne hVo hVne
  refine ⟨n, hn, x₀, hx₀, fun k ↦ Dynamics.sawtoothThreeIcc^[k] x₀,
    ⟨rfl, fun i ↦ ?_⟩, ?_⟩
  · dsimp only
    rw [Function.iterate_succ_apply']
    exact Or.inl rfl
  · dsimp only
    rwa [hzx]

/-- Periodic points of `SetValuedMap.sawtoothPairIcc` are dense in `[0, 1]`. -/
theorem dense_periodicPts_sawtoothPairIcc : Dense (periodicPts sawtoothPairIcc) := by
  refine Dynamics.dense_periodicPts_sawtoothThreeIcc.mono fun x hx ↦ ?_
  obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hx
  refine mem_periodicPts_iff.mpr ⟨fun i ↦ Dynamics.sawtoothThreeIcc^[i] x, rfl, m, hm,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    rw [Function.iterate_succ_apply']
    exact Or.inl rfl
  · dsimp only
    rw [Function.iterate_add_apply, hfp.eq]

/-- `SetValuedMap.sawtoothPairIcc` is Devaney chaotic on `Set.Icc (0 : ℝ) 1`. -/
theorem isDevaneyChaotic_sawtoothPairIcc : IsDevaneyChaotic sawtoothPairIcc :=
  ⟨isTransitive_sawtoothPairIcc, dense_periodicPts_sawtoothPairIcc,
    isSensitive_of_lowerHemicontinuous nonempty_sawtoothPairIcc
      lowerHemicontinuous_sawtoothPairIcc isTransitive_sawtoothPairIcc
      dense_periodicPts_sawtoothPairIcc⟩

private lemma sawtoothPairIcc_half :
    sawtoothPairIcc ⟨1 / 2, by norm_num, by norm_num⟩ =
      {⟨1 / 2, by norm_num, by norm_num⟩} := by
  ext y
  simp only [sawtoothPairIcc_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : Dynamics.sawtoothThreeIcc ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext
    change Dynamics.sawtoothThree (1 / 2) = 1 / 2
    exact Dynamics.sawtoothThree_half
  have h2 : Dynamics.sawtoothThreePerturbIcc ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext
    change Dynamics.sawtoothThreePerturb (1 / 2) = 1 / 2
    rw [Dynamics.sawtoothThreePerturb_of_tenth_le (by norm_num), Dynamics.sawtoothThree_half]
  rw [h1, h2, or_self]

/-- **Failure of inverse-limit transitivity for `SetValuedMap.sawtoothPairIcc`**:
`SetValuedMap.shift sawtoothPairIcc` is not positively topologically transitive on
`SetValuedMap.InverseLimit sawtoothPairIcc`. -/
theorem not_isPositivelyTransitive_shift_sawtoothPairIcc :
    ¬ Dynamics.IsPositivelyTransitive (shift sawtoothPairIcc) := by
  intro htr
  -- Step 1: Construct nonempty open cylinders `Ucyl` (`x 0 < 1/4`) and
  -- `Vcyl` (`x 0 ∈ (1/3, 2/3)` and `x 1 < 1/20`).
  let U₀ : Set (Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Iio (1 / 4 : ℝ)
  let V₀ : Set (Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)
  let V₁ : Set (Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Iio (1 / 20 : ℝ)
  have hU₀_open : IsOpen U₀ := isOpen_Iio.preimage continuous_subtypeVal
  have hV₀_open : IsOpen V₀ := isOpen_Ioo.preimage continuous_subtypeVal
  have hV₁_open : IsOpen V₁ := isOpen_Iio.preimage continuous_subtypeVal
  let Ucyl : Set (InverseLimit sawtoothPairIcc) :=
    InverseLimit.proj (F := sawtoothPairIcc) 0 ⁻¹' U₀
  let Vcyl : Set (InverseLimit sawtoothPairIcc) :=
    (InverseLimit.proj (F := sawtoothPairIcc) 0 ⁻¹' V₀) ∩
      (InverseLimit.proj (F := sawtoothPairIcc) 1 ⁻¹' V₁)
  have hUcyl_open : IsOpen Ucyl := hU₀_open.preimage (InverseLimit.continuous_proj _ 0)
  have hVcyl_open : IsOpen Vcyl :=
    (hV₀_open.preimage (InverseLimit.continuous_proj _ 0)).inter
      (hV₁_open.preimage (InverseLimit.continuous_proj _ 1))
  let zeroPt : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let halfPt : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hzero_mem : zeroPt ∈ sawtoothPairIcc zeroPt := by
    refine Or.inl ?_
    ext
    change (0 : ℝ) = Dynamics.sawtoothThree 0
    exact Dynamics.sawtoothThree_zero.symm
  have hhalf_zero : halfPt ∈ sawtoothPairIcc zeroPt := by
    refine Or.inr ?_
    ext
    change (1 / 2 : ℝ) = Dynamics.sawtoothThreePerturb 0
    exact (Dynamics.sawtoothThreePerturb_of_le_twentieth (by norm_num)).symm
  let xU : InverseLimit sawtoothPairIcc := ⟨fun _ ↦ zeroPt, fun _ ↦ hzero_mem⟩
  have hUcyl_ne : Ucyl.Nonempty := ⟨xU, by norm_num [Ucyl, U₀, xU, zeroPt]⟩
  let vseq : ℕ → Icc (0 : ℝ) 1 := fun i ↦ if i = 0 then halfPt else zeroPt
  have hv_coh : ∀ i : ℕ, vseq i ∈ sawtoothPairIcc (vseq (i + 1)) := fun i ↦ by
    rcases i with _ | i
    · simpa [vseq] using hhalf_zero
    · simpa [vseq] using hzero_mem
  have hVcyl_ne : Vcyl.Nonempty :=
    ⟨⟨vseq, hv_coh⟩, by norm_num [Vcyl, V₀, V₁, vseq, halfPt, zeroPt]⟩
  -- Step 2: Any thread `x ∈ Ucyl` hitting `Vcyl` at time `n` satisfies `x n = halfPt`.
  obtain ⟨n, _, y, ⟨x, hxU, hxy⟩, hyV⟩ :=
    htr Ucyl Vcyl hUcyl_open hUcyl_ne hVcyl_open hVcyl_ne
  have hxn_V₀ : (x n).val ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) := by
    have hy0 : (y 0).val ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) := hyV.1
    rwa [← hxy, shift_iterate_apply, zero_add] at hy0
  have hxn1_V₁ : (x (n + 1)).val < 1 / 20 := by
    have hy1 : (y 1).val < 1 / 20 := hyV.2
    rwa [← hxy, shift_iterate_apply, Nat.add_comm 1 n] at hy1
  have hxn_half : x n = halfPt := by
    have hmem : x n ∈ sawtoothPairIcc (x (n + 1)) := x.coherent n
    rcases hmem with hf_eq | hg_eq
    · exfalso
      have hval : (x n).val = Dynamics.sawtoothThree (x (n + 1)).val := by
        simpa using congrArg Subtype.val hf_eq
      rw [Dynamics.sawtoothThree_of_le_third (by linarith)] at hval
      linarith [hxn_V₀.1]
    · have hval : (x n).val = Dynamics.sawtoothThreePerturb (x (n + 1)).val := by
        have hg' : x n = Dynamics.sawtoothThreePerturbIcc (x (n + 1)) :=
          Set.mem_singleton_iff.mp hg_eq
        simpa using congrArg Subtype.val hg'
      rw [Dynamics.sawtoothThreePerturb_of_le_twentieth hxn1_V₁.le] at hval
      ext
      exact hval
  -- Step 3: Propagate `x (n - k) = halfPt` backward via `F (1/2) = {1/2}`
  -- to contradict `x 0 < 1/4`.
  have hback_half : ∀ k : ℕ, x (n - k) = halfPt := fun k ↦ by
    induction k with
    | zero => simpa using hxn_half
    | succ k ih =>
      by_cases hkn : k < n
      · have hstep := x.coherent (n - (k + 1))
        have hidx : n - (k + 1) + 1 = n - k := by omega
        rw [hidx, ih, sawtoothPairIcc_half, Set.mem_singleton_iff] at hstep
        exact hstep
      · have hsub0 : n - (k + 1) = 0 := by omega
        have hsub0' : n - k = 0 := by omega
        rwa [hsub0, ← hsub0']
  have hx0_half : x 0 = halfPt := by simpa using hback_half n
  have hx0_lt : (x 0).val < 1 / 4 := hxU
  rw [hx0_half] at hx0_lt
  norm_num [halfPt] at hx0_lt

/-- `SetValuedMap.shift sawtoothPairIcc` is not positively Devaney chaotic on
`SetValuedMap.InverseLimit sawtoothPairIcc`. -/
theorem not_isPositivelyDevaneyChaotic_shift_sawtoothPairIcc :
    ¬ Dynamics.IsPositivelyDevaneyChaotic (shift sawtoothPairIcc) :=
  fun h ↦ not_isPositivelyTransitive_shift_sawtoothPairIcc h.isPositivelyTransitive

/-- Existence on `Set.Icc (0 : ℝ) 1` of a hemicontinuous (both upper and lower), nonempty
closed-valued, surjective, Devaney chaotic set-valued map whose generalized inverse limit is neither
positively topologically transitive nor positively Devaney chaotic under the shift. -/
theorem exists_continuous_isDevaneyChaotic_not_isPositivelyTransitive_shift :
    ∃ F : Icc (0 : ℝ) 1 → Set (Icc (0 : ℝ) 1),
      (∀ x, (F x).Nonempty) ∧
      (∀ x, IsClosed (F x)) ∧
      UpperHemicontinuous F ∧
      LowerHemicontinuous F ∧
      SetValuedMap.image F Set.univ = Set.univ ∧
      IsDevaneyChaotic F ∧
      ¬ Dynamics.IsPositivelyTransitive (shift F) ∧
      ¬ Dynamics.IsPositivelyDevaneyChaotic (shift F) :=
  ⟨sawtoothPairIcc, nonempty_sawtoothPairIcc, isClosed_sawtoothPairIcc,
    upperHemicontinuous_sawtoothPairIcc, lowerHemicontinuous_sawtoothPairIcc,
    image_sawtoothPairIcc_univ, isDevaneyChaotic_sawtoothPairIcc,
    not_isPositivelyTransitive_shift_sawtoothPairIcc,
    not_isPositivelyDevaneyChaotic_shift_sawtoothPairIcc⟩

end SetValuedMap
