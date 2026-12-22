module

public import PaperLib.NumberTheory.Discrepancy.Sequence

/-!
# Hammersley Point Sets and $O_d((\log N)^{d-1}/N)$ Star Discrepancy

Finite $d$-dimensional Hammersley low-discrepancy point sets `hammersleyPoints d N` in $[0, 1)^d$
and their $O_d((\log N)^{d-1})$ unnormalized (equivalently $O_d((\log N)^{d-1} / N)$ normalized)
star and extreme $L_\infty$ discrepancy upper bounds for all dimensions $d \in \mathbb{N}$ and all
$N \ge 2$, deduced via a general Roth--Halton prefix-lifting inequality from Halton sequence bounds.

## Main declarations

* `NumberTheory.Discrepancy.hammersleyPoints`: $d$-dimensional $N$-point Hammersley point set in
  $[0, 1)^d$, with `hammersleyPoints_def`, `hammersleyPoints_zero`,
  `hammersleyPoints_succ_castSucc`, `hammersleyPoints_succ_last`, `hammersleyPoints_one_apply`, and
  `hammersleyPoints_mem_unitCube`.
* `NumberTheory.Discrepancy.linfStarDiscrepancy_snoc_div_le`: general Roth--Halton prefix-lifting
  inequality showing that appending $k / M$ increases unnormalized star discrepancy by at most $1$
  above the prefix maximum over $1 \le a \le M$.
* `NumberTheory.Discrepancy.linfStarDiscrepancy_hammersleyPoints_one_le`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_hammersleyPoints_one_eq`,
  `NumberTheory.Discrepancy.exists_linfStarDiscrepancy_hammersleyPoints_le`,
  `NumberTheory.Discrepancy.exists_linfStarDiscrepancy_div_hammersleyPoints_le`,
  `NumberTheory.Discrepancy.exists_linfExtremeDiscrepancy_hammersleyPoints_le`,
  `NumberTheory.Discrepancy.exists_linfExtremeDiscrepancy_div_hammersleyPoints_le`:
  dimension-$1$ sharpness and $d$-dimensional Hammersley discrepancy bounds.
* `NumberTheory.Discrepancy.hammersleyPoints_one_two_val`,
  `NumberTheory.Discrepancy.hammersleyPoints_two_two_val`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_hammersleyPoints_one_two_le`,
  `NumberTheory.Discrepancy.not_linfStarDiscrepancy_hammersleyPoints_zero_points_gt_zero`,
  `NumberTheory.Discrepancy.not_linfStarDiscrepancy_hammersleyPoints_one_one_lt_one`,
  `NumberTheory.Discrepancy.one_half_le_linfStarDiscrepancy_hammersleyPoints_two_one`,
  `NumberTheory.Discrepancy.not_linfStarDiscrepancy_hammersleyPoints_two_one_le_mul_log`:
  concrete positive, negative, and boundary witnesses.

## References

* Josef Dick, *Optimal Polynomial Tractability Exponents for the Inverse Star Discrepancy*,
  arXiv:2607.23571 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory

namespace NumberTheory.Discrepancy

/-! ### 1. Hammersley Point Sets and Coordinate API -/

/-- The $d$-dimensional $N$-point Hammersley point set in $[0, 1)^d$: the unique point in
dimension $0$, and $(H_{d'}(k + 1), k / N)$ for $0 \le k < N$ in dimension $d = d' + 1$. -/
noncomputable def hammersleyPoints (d N : ℕ) : Fin N → Fin d → ℝ :=
  match d with
  | 0 => fun _ ↦ Fin.elim0
  | d' + 1 => fun k ↦ Fin.snoc (haltonSeq d' (k.val + 1)) ((k.val : ℝ) / (N : ℝ))

theorem hammersleyPoints_def (d N : ℕ) :
    hammersleyPoints d N =
      match d with
      | 0 => fun _ ↦ Fin.elim0
      | d' + 1 => fun k ↦ Fin.snoc (haltonSeq d' (k.val + 1)) ((k.val : ℝ) / (N : ℝ)) := rfl

private theorem hammersleyPoints_succ_eq (d' N : ℕ) :
    hammersleyPoints (d' + 1) N =
      fun k ↦ Fin.snoc (haltonSeq d' (k.val + 1)) ((k.val : ℝ) / (N : ℝ)) := rfl

@[simp, grind =] theorem hammersleyPoints_zero (N : ℕ) (k : Fin N) :
    hammersleyPoints 0 N k = Fin.elim0 := rfl

@[simp, grind =] theorem hammersleyPoints_succ_castSucc (d' N : ℕ) (k : Fin N) (i : Fin d') :
    hammersleyPoints (d' + 1) N k i.castSucc = haltonSeq d' (k.val + 1) i := by
  simp [hammersleyPoints_succ_eq]

@[simp, grind =] theorem hammersleyPoints_succ_last (d' N : ℕ) (k : Fin N) :
    hammersleyPoints (d' + 1) N k (Fin.last d') = (k.val : ℝ) / (N : ℝ) := by
  simp [hammersleyPoints_succ_eq]

/-- Coordinate evaluation of the $1$-dimensional Hammersley point set:
$\mathcal{H}_{1, N}(k)_i = k / N$. -/
theorem hammersleyPoints_one_apply (N : ℕ) (k : Fin N) (i : Fin 1) :
    hammersleyPoints 1 N k i = (k.val : ℝ) / (N : ℝ) := by
  rw [Subsingleton.elim i (Fin.last 0), hammersleyPoints_succ_last]

/-- Every point of `hammersleyPoints d N` lies in the half-open unit cube $[0, 1)^d$. -/
theorem hammersleyPoints_mem_unitCube (d N : ℕ) (k : Fin N) :
    hammersleyPoints d N k ∈ unitCube d := by
  cases d with
  | zero => exact mem_unitCube.mpr fun i ↦ i.elim0
  | succ d' =>
    refine mem_unitCube.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hammersleyPoints_succ_last]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) k.isLt
      exact ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
        (div_lt_one hNpos).mpr (by exact_mod_cast k.isLt)⟩
    · rw [hammersleyPoints_succ_castSucc]
      exact mem_unitCube.mp (haltonSeq_mem_unitCube d' (k.val + 1)) j

/-! ### 2. Degenerate Cases and Roth--Halton Prefix Lifting -/

/-- In dimension $0$, the unnormalized $L_\infty$ star discrepancy of any point configuration is
$0$. -/
theorem linfStarDiscrepancy_zero_dim {N : ℕ} (P : Fin N → Fin 0 → ℝ) :
    linfStarDiscrepancy P = 0 := by
  refine le_antisymm ?_ (linfStarDiscrepancy_nonneg P)
  rw [linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  dsimp only
  have huniv : axisBox (0 : Fin 0 → ℝ) t = Set.univ := by
    ext z; simp [mem_axisBox]
  have hvol : volume.real (axisBox (0 : Fin 0 → ℝ) t) = 1 := by
    rw [volume_real_axisBox_zero fun i ↦ i.elim0]; simp
  rw [localDiscrepancy_def, hvol, huniv, pointCount_univ, mul_one, sub_self, abs_zero]

/-- The unnormalized $L_\infty$ star discrepancy of any $0$-point configuration is $0$. -/
theorem linfStarDiscrepancy_zero_points {d : ℕ} (P : Fin 0 → Fin d → ℝ) :
    linfStarDiscrepancy P = 0 :=
  le_antisymm ((linfStarDiscrepancy_le_card P).trans_eq Nat.cast_zero)
    (linfStarDiscrepancy_nonneg P)

/-- General Roth--Halton prefix-lifting inequality: given a sequence $\omega : \mathbb{N} \to
\mathbb{R}^{d'}$, $M \ge 1$, and a uniform star-discrepancy bound $C$ on the prefixes
`seqPrefix ω a` for $1 \le a \le M$, appending the regular coordinate $k / M$ produces an
$M$-point configuration in $\mathbb{R}^{d' + 1}$ with unnormalized star discrepancy at most
$C + 1$. -/
theorem linfStarDiscrepancy_snoc_div_le {d' M : ℕ} (ω : ℕ → Fin d' → ℝ) (hM : 1 ≤ M) {C : ℝ}
    (hC : ∀ a : ℕ, 1 ≤ a → a ≤ M → linfStarDiscrepancy (seqPrefix ω a) ≤ C) :
    linfStarDiscrepancy (fun k : Fin M ↦ Fin.snoc (ω (k.val + 1)) ((k.val : ℝ) / (M : ℝ))) ≤
      C + 1 := by
  classical
  let P : Fin M → Fin (d' + 1) → ℝ :=
    fun k ↦ Fin.snoc (ω (k.val + 1)) ((k.val : ℝ) / (M : ℝ))
  have hC0 : 0 ≤ C := (linfStarDiscrepancy_nonneg _).trans (hC 1 le_rfl hM)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  let t' : Fin d' → ℝ := fun i ↦ t i.castSucc
  let u : ℝ := t (Fin.last d')
  have ht' : t' ∈ Set.Icc (0 : Fin d' → ℝ) 1 := ⟨fun i ↦ ht.1 i.castSucc, fun i ↦ ht.2 i.castSucc⟩
  have hu0 : 0 ≤ u := ht.1 (Fin.last d')
  have hu1 : u ≤ 1 := ht.2 (Fin.last d')
  let a : ℕ := min M ⌈(M : ℝ) * u⌉₊
  have ha_le_M : a ≤ M := min_le_left _ _
  have hceil_le_M : ⌈(M : ℝ) * u⌉₊ ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have ha_eq : a = ⌈(M : ℝ) * u⌉₊ := min_eq_right hceil_le_M
  have hlast (k : Fin M) : (k.val : ℝ) / (M : ℝ) ∈ Set.Ico 0 u ↔ k.val < a := by
    rw [Set.mem_Ico, ha_eq, Nat.lt_ceil, div_lt_iff₀ hMpos, mul_comm u (M : ℝ)]
    exact and_iff_right (div_nonneg (Nat.cast_nonneg _) hMpos.le)
  have hmem_iff (k : Fin M) : P k ∈ axisBox 0 t ↔ ω (k.val + 1) ∈ axisBox 0 t' ∧ k.val < a := by
    rw [mem_axisBox, mem_axisBox, Fin.forall_fin_succ']
    exact and_congr (forall_congr' fun i ↦ by simp [P, t']) (by simpa [P] using hlast k)
  have hcnt : pointCount P (axisBox 0 t) = pointCount (seqPrefix ω a) (axisBox 0 t') := by
    rw [pointCount_eq_card_filter, pointCount_seqPrefix_eq_card_Icc]
    refine Finset.card_bij (fun (k : Fin M) _ ↦ k.val + 1) ?_
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hω, hka⟩ := (hmem_iff k).mp hk.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hω⟩
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _).mpr ?_⟩,
        by simp; omega⟩
      refine ⟨?_, by dsimp only; omega⟩
      simpa [show (⟨j - 1, by omega⟩ : Fin M).val + 1 = j by simp; omega] using hj.2
  have hvol : volume.real (axisBox 0 t) = volume.real (axisBox 0 t') * u := by
    rw [volume_real_axisBox_zero (fun j ↦ ht.1 j), volume_real_axisBox_zero (fun i ↦ ht'.1 i),
      Fin.prod_univ_castSucc]
  have hloc : localDiscrepancy P (axisBox 0 t) =
      localDiscrepancy (seqPrefix ω a) (axisBox 0 t') +
        ((a : ℝ) - (M : ℝ) * u) * volume.real (axisBox 0 t') := by
    rw [localDiscrepancy_def, localDiscrepancy_def, hcnt, hvol]
    ring
  have hterm1 : |localDiscrepancy (seqPrefix ω a) (axisBox 0 t')| ≤ C := by
    by_cases ha0 : a = 0
    · rw [ha0, localDiscrepancy_def, pointCount_eq_card_filter]
      simp [hC0]
    · exact (abs_localDiscrepancy_le_linfStarDiscrepancy _ ht').trans
        (hC a (Nat.pos_of_ne_zero ha0) ha_le_M)
  have hterm2 : |((a : ℝ) - (M : ℝ) * u) * volume.real (axisBox 0 t')| ≤ 1 := by
    have hdiff_nonneg : 0 ≤ (a : ℝ) - (M : ℝ) * u := by
      rw [ha_eq]
      exact sub_nonneg.mpr (Nat.le_ceil _)
    have hdiff_le : (a : ℝ) - (M : ℝ) * u ≤ 1 := by
      rw [ha_eq]
      exact sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one (mul_nonneg hMpos.le hu0)).le
    have hvol0 : 0 ≤ volume.real (axisBox 0 t') := measureReal_nonneg
    have hvol1 : volume.real (axisBox 0 t') ≤ 1 := by
      rw [volume_real_axisBox_zero (fun i ↦ ht'.1 i)]
      exact Finset.prod_le_one₀ (fun i _ ↦ ht'.1 i) (fun i _ ↦ ht'.2 i)
    rw [abs_mul, abs_of_nonneg hdiff_nonneg, abs_of_nonneg hvol0]
    nlinarith
  change |localDiscrepancy P (axisBox 0 t)| ≤ C + 1
  rw [hloc]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-! ### 3. Hammersley Star and Extreme Discrepancy Bounds -/

/-- In dimension $1$, the unnormalized $L_\infty$ star discrepancy of `hammersleyPoints 1 N` is
at most $1$ for every $N \ge 1$. -/
theorem linfStarDiscrepancy_hammersleyPoints_one_le (N : ℕ) (hN : 1 ≤ N) :
    linfStarDiscrepancy (hammersleyPoints 1 N) ≤ 1 := by
  have hlift := linfStarDiscrepancy_snoc_div_le (haltonSeq 0) hN (C := 0)
    (fun a _ _ ↦ (linfStarDiscrepancy_zero_dim (seqPrefix (haltonSeq 0) a)).le)
  simpa [hammersleyPoints_succ_eq] using hlift

/-- In dimension $1$, the unnormalized $L_\infty$ star discrepancy of `hammersleyPoints 1 N` is
exactly $1$ for every $N \ge 1$. -/
theorem linfStarDiscrepancy_hammersleyPoints_one_eq (N : ℕ) (hN : 1 ≤ N) :
    linfStarDiscrepancy (hammersleyPoints 1 N) = 1 := by
  classical
  refine le_antisymm (linfStarDiscrepancy_hammersleyPoints_one_le N hN) ?_
  by_contra hlt
  push Not at hlt
  set L := linfStarDiscrepancy (hammersleyPoints 1 N)
  have hL0 : 0 ≤ L := linfStarDiscrepancy_nonneg _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let u : ℝ := (1 - L) / (2 * (N : ℝ))
  have hu_pos : 0 < u := div_pos (sub_pos.mpr hlt) (by positivity)
  have hu_le : u ≤ 1 := by
    have hNu : (N : ℝ) * u = (1 - L) / 2 := by
      dsimp only [u]; field_simp [hNpos.ne']
    nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  let t : Fin 1 → ℝ := fun _ ↦ u
  have ht : t ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ hu_pos.le, fun _ ↦ hu_le⟩
  have hmem0 : hammersleyPoints 1 N ⟨0, hN⟩ ∈ axisBox 0 t := by
    rw [mem_axisBox]
    intro i
    rw [hammersleyPoints_one_apply, Nat.cast_zero, zero_div]
    exact ⟨le_rfl, hu_pos⟩
  have hcnt_pos : 0 < pointCount (hammersleyPoints 1 N) (axisBox 0 t) := by
    rw [pointCount_eq_card_filter, Finset.card_pos]
    exact ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem0⟩⟩
  have hcnt1 : (1 : ℝ) ≤ (pointCount (hammersleyPoints 1 N) (axisBox 0 t) : ℝ) := by
    exact_mod_cast hcnt_pos
  have hvol : volume.real (axisBox 0 t) = u := by
    rw [volume_real_axisBox_zero (fun _ ↦ hu_pos.le)]; simp
  have hloc_ge : (1 + L) / 2 ≤ localDiscrepancy (hammersleyPoints 1 N) (axisBox 0 t) := by
    rw [localDiscrepancy_def, hvol, show (N : ℝ) * u = (1 - L) / 2 by
      dsimp only [u]; field_simp [hNpos.ne']]
    linarith
  have hle_L := (le_abs_self _).trans
    (abs_localDiscrepancy_le_linfStarDiscrepancy (hammersleyPoints 1 N) ht)
  linarith

/-- Hammersley unnormalized $L_\infty$ star discrepancy bound: in every dimension
$d \in \mathbb{N}$, there exists $C > 0$ depending only on $d$ such that
$D_N^*(\mathcal{H}_{d, N}) \le C (\log N)^{d - 1}$ for all $N \ge 2$. -/
theorem exists_linfStarDiscrepancy_hammersleyPoints_le (d : ℕ) :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      linfStarDiscrepancy (hammersleyPoints d N) ≤ C * (Real.log (N : ℝ)) ^ (d - 1) := by
  cases d with
  | zero =>
    refine ⟨1, one_pos, fun N _ ↦ ?_⟩
    rw [linfStarDiscrepancy_zero_dim]
    positivity
  | succ d' =>
    cases d' with
    | zero =>
      refine ⟨1, one_pos, fun N hN ↦ ?_⟩
      simpa using linfStarDiscrepancy_hammersleyPoints_one_le N (by omega)
    | succ d'' =>
      let m := d'' + 1
      obtain ⟨C₀, hC₀, hhalton⟩ := exists_seqStarDiscrepancy_haltonSeq_le m
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      let C₁ : ℝ := C₀ + 1 / (Real.log 2) ^ m
      refine ⟨C₁ + 1 / (Real.log 2) ^ m, by positivity, fun N hN ↦ ?_⟩
      have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast hN)
      have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := hlog2_pos.le.trans hlog2_le
      have hpow_ge : 1 ≤ (1 / (Real.log 2) ^ m) * (Real.log (N : ℝ)) ^ m := by
        have h1 : 1 ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
        have hp : 1 ≤ (Real.log (N : ℝ) / Real.log 2) ^ m := one_le_pow₀ h1
        rw [div_pow, div_eq_mul_inv, mul_comm] at hp
        simpa [one_div] using hp
      have hC_prefix : ∀ a : ℕ, 1 ≤ a → a ≤ N →
          linfStarDiscrepancy (seqPrefix (haltonSeq m) a) ≤ C₁ * (Real.log (N : ℝ)) ^ m := by
        intro a ha1 haN
        rcases eq_or_lt_of_le ha1 with rfl | ha2
        · have h1 : linfStarDiscrepancy (seqPrefix (haltonSeq m) 1) ≤ 1 := by
            simpa using linfStarDiscrepancy_le_card (seqPrefix (haltonSeq m) 1)
          have hC₀_term : 0 ≤ C₀ * (Real.log (N : ℝ)) ^ m := by positivity
          dsimp only [C₁]
          nlinarith
        · have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
          have hhs := hhalton a ha2
          rw [seqStarDiscrepancy_def] at hhs
          have hlinf_a : linfStarDiscrepancy (seqPrefix (haltonSeq m) a) ≤
              C₀ * (Real.log (a : ℝ)) ^ m := by
            have hmul := mul_le_mul_of_nonneg_right hhs hapos.le
            rwa [div_mul_cancel₀ _ hapos.ne', div_mul_cancel₀ _ hapos.ne'] at hmul
          have ha_log_nonneg : 0 ≤ Real.log (a : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
          have ha_log_le : Real.log (a : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log hapos (by exact_mod_cast haN)
          have hpow_le : (Real.log (a : ℝ)) ^ m ≤ (Real.log (N : ℝ)) ^ m :=
            pow_le_pow_left₀ ha_log_nonneg ha_log_le m
          have hnonneg_pow : 0 ≤ (1 / (Real.log 2) ^ m) * (Real.log (N : ℝ)) ^ m := by positivity
          dsimp only [C₁]
          nlinarith
      have hlift := linfStarDiscrepancy_snoc_div_le (haltonSeq m) (by omega : 1 ≤ N) hC_prefix
      rw [show (m + 1 - 1 : ℕ) = m by omega, hammersleyPoints_succ_eq]
      nlinarith

/-- Hammersley normalized $L_\infty$ star discrepancy bound: in every dimension $d \in \mathbb{N}$,
there exists $C > 0$ depending only on $d$ such that
$D_N^*(\mathcal{H}_{d, N}) / N \le C (\log N)^{d - 1} / N$ for all $N \ge 2$. -/
theorem exists_linfStarDiscrepancy_div_hammersleyPoints_le (d : ℕ) :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      linfStarDiscrepancy (hammersleyPoints d N) / (N : ℝ) ≤
        C * (Real.log (N : ℝ)) ^ (d - 1) / (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_linfStarDiscrepancy_hammersleyPoints_le d
  exact ⟨C, hC, fun N hN ↦ div_le_div_of_nonneg_right (hbound N hN) (Nat.cast_nonneg N)⟩

/-- Hammersley unnormalized $L_\infty$ extreme discrepancy bound: in every dimension
$d \in \mathbb{N}$, there exists $C > 0$ depending only on $d$ such that
$D_N(\mathcal{H}_{d, N}) \le C (\log N)^{d - 1}$ for all $N \ge 2$. -/
theorem exists_linfExtremeDiscrepancy_hammersleyPoints_le (d : ℕ) :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      linfExtremeDiscrepancy (hammersleyPoints d N) ≤ C * (Real.log (N : ℝ)) ^ (d - 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_linfStarDiscrepancy_hammersleyPoints_le d
  refine ⟨(2 : ℝ) ^ d * C, by positivity, fun N hN ↦ ?_⟩
  rw [mul_assoc]
  exact (linfExtremeDiscrepancy_le_two_pow_mul_star _).trans
    (mul_le_mul_of_nonneg_left (hbound N hN) (by positivity))

/-- Hammersley normalized $L_\infty$ extreme discrepancy bound: in every dimension
$d \in \mathbb{N}$, there exists $C > 0$ depending only on $d$ such that
$D_N(\mathcal{H}_{d, N}) / N \le C (\log N)^{d - 1} / N$ for all $N \ge 2$. -/
theorem exists_linfExtremeDiscrepancy_div_hammersleyPoints_le (d : ℕ) :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      linfExtremeDiscrepancy (hammersleyPoints d N) / (N : ℝ) ≤
        C * (Real.log (N : ℝ)) ^ (d - 1) / (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_linfExtremeDiscrepancy_hammersleyPoints_le d
  exact ⟨C, hC, fun N hN ↦ div_le_div_of_nonneg_right (hbound N hN) (Nat.cast_nonneg N)⟩

/-! ### 4. Concrete Positive, Negative, and Boundary Witnesses -/

private lemma nth_prime_zero_eq_two : Nat.nth Nat.Prime 0 = 2 := by
  rw [Nat.nth_zero]
  exact le_antisymm (Nat.sInf_le Nat.prime_two) (le_csInf ⟨2, Nat.prime_two⟩ fun _ hp ↦ hp.two_le)

/-- Positive witness: explicit coordinates of `hammersleyPoints 1 2` are $0$ and $1/2$. -/
theorem hammersleyPoints_one_two_val :
    hammersleyPoints 1 2 0 0 = 0 ∧ hammersleyPoints 1 2 1 0 = 1 / 2 := by
  simp [hammersleyPoints_one_apply]

/-- Positive witness: explicit coordinates of the $2$-dimensional Hammersley set
`hammersleyPoints 2 2` are $(1/2, 0)$ and $(1/4, 1/2)$. -/
theorem hammersleyPoints_two_two_val :
    hammersleyPoints 2 2 0 0 = 1 / 2 ∧ hammersleyPoints 2 2 0 1 = 0 ∧
      hammersleyPoints 2 2 1 0 = 1 / 4 ∧ hammersleyPoints 2 2 1 1 = 1 / 2 := by
  have hri1 : radicalInverse 2 1 = 1 / 2 := by
    rw [radicalInverse_rec one_lt_two]
    simp [radicalInverse_zero]
  have hri2 : radicalInverse 2 2 = 1 / 4 := by
    rw [radicalInverse_rec one_lt_two]
    norm_num [hri1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change hammersleyPoints 2 2 0 (Fin.castSucc 0) = 1 / 2
    rw [hammersleyPoints_succ_castSucc, haltonSeq_apply, Fin.val_zero, nth_prime_zero_eq_two]
    simpa using hri1
  · change hammersleyPoints 2 2 0 (Fin.last 1) = 0
    rw [hammersleyPoints_succ_last]
    norm_num
  · change hammersleyPoints 2 2 1 (Fin.castSucc 0) = 1 / 4
    rw [hammersleyPoints_succ_castSucc, haltonSeq_apply, Fin.val_zero, nth_prime_zero_eq_two]
    simpa using hri2
  · change hammersleyPoints 2 2 1 (Fin.last 1) = 1 / 2
    rw [hammersleyPoints_succ_last]
    norm_num

/-- Positive witness: the $2$-point $1$-dimensional Hammersley configuration has unnormalized star
discrepancy at most $1$. -/
theorem linfStarDiscrepancy_hammersleyPoints_one_two_le :
    linfStarDiscrepancy (hammersleyPoints 1 2) ≤ 1 :=
  linfStarDiscrepancy_hammersleyPoints_one_le 2 (by omega)

/-- Edge/negative witness: with $N = 0$ points, the star discrepancy of `hammersleyPoints d 0` is
$0$ and cannot be strictly positive. -/
theorem not_linfStarDiscrepancy_hammersleyPoints_zero_points_gt_zero (d : ℕ) :
    ¬ 0 < linfStarDiscrepancy (hammersleyPoints d 0) := by
  rw [linfStarDiscrepancy_zero_points]
  exact lt_irrefl 0

/-- Edge/negative witness: in dimension $d = 0$, the star discrepancy of `hammersleyPoints 0 N` is
$0$ and cannot be strictly positive. -/
theorem not_linfStarDiscrepancy_hammersleyPoints_zero_dim_gt_zero (N : ℕ) :
    ¬ 0 < linfStarDiscrepancy (hammersleyPoints 0 N) := by
  rw [linfStarDiscrepancy_zero_dim]
  exact lt_irrefl 0

/-- Sharpness witness at $d = 1, N = 1$: the lifting bound $+1$ is attained, so
`linfStarDiscrepancy (hammersleyPoints 1 1) < 1` is false. -/
theorem not_linfStarDiscrepancy_hammersleyPoints_one_one_lt_one :
    ¬ linfStarDiscrepancy (hammersleyPoints 1 1) < 1 := by
  rw [linfStarDiscrepancy_hammersleyPoints_one_eq 1 le_rfl]
  exact lt_irrefl 1

/-- Lower-bound witness at $d = 2, N = 1$: `hammersleyPoints 2 1` has unnormalized star
discrepancy at least $1 / 2$. -/
theorem one_half_le_linfStarDiscrepancy_hammersleyPoints_two_one :
    (1 / 2 : ℝ) ≤ linfStarDiscrepancy (hammersleyPoints 2 1) := by
  classical
  let t : Fin 2 → ℝ := ![1, 1 / 2]
  have ht : t ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num [t]
  have hp0 : hammersleyPoints 2 1 0 0 = 1 / 2 := by
    change hammersleyPoints 2 1 0 (Fin.castSucc 0) = 1 / 2
    rw [hammersleyPoints_succ_castSucc, haltonSeq_apply, Fin.val_zero, nth_prime_zero_eq_two,
      zero_add, radicalInverse_rec one_lt_two]
    simp [radicalInverse_zero]
  have hp1 : hammersleyPoints 2 1 0 1 = 0 := by
    change hammersleyPoints 2 1 0 (Fin.last 1) = 0
    rw [hammersleyPoints_succ_last]
    norm_num
  have hmem : hammersleyPoints 2 1 0 ∈ axisBox 0 t := by
    rw [mem_axisBox]
    intro i
    fin_cases i
    · change 0 ≤ hammersleyPoints 2 1 0 0 ∧ hammersleyPoints 2 1 0 0 < t 0
      rw [hp0]; norm_num [t]
    · change 0 ≤ hammersleyPoints 2 1 0 1 ∧ hammersleyPoints 2 1 0 1 < t 1
      rw [hp1]; norm_num [t]
  have hcnt : pointCount (hammersleyPoints 2 1) (axisBox 0 t) = 1 := by
    rw [pointCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun k : Fin 1 ↦ hammersleyPoints 2 1 k ∈ axisBox 0 t) =
        Finset.univ := by
      ext k
      rw [Finset.mem_filter, Subsingleton.elim k 0]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hmem⟩⟩
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hvol : volume.real (axisBox 0 t) = 1 / 2 := by
    rw [volume_real_axisBox_zero (fun i ↦ ht.1 i), Fin.prod_univ_two]
    norm_num [t]
  have hloc : localDiscrepancy (hammersleyPoints 2 1) (axisBox 0 t) = 1 / 2 := by
    rw [localDiscrepancy_def, hcnt, hvol]
    norm_num
  have hle := abs_localDiscrepancy_le_linfStarDiscrepancy (hammersleyPoints 2 1) ht
  rw [hloc, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
  exact hle

/-- Negative witness showing the necessity of $N \ge 2$ in
`exists_linfStarDiscrepancy_hammersleyPoints_le`: at $d = 2, N = 1$, no constant $C \in \mathbb{R}$
satisfies $D_1^*(\mathcal{H}_{2, 1}) \le C (\log 1)^{2 - 1}$. -/
theorem not_linfStarDiscrepancy_hammersleyPoints_two_one_le_mul_log :
    ¬ ∃ C : ℝ, linfStarDiscrepancy (hammersleyPoints 2 1) ≤ C * (Real.log (1 : ℝ)) ^ (2 - 1) := by
  rintro ⟨C, hle⟩
  rw [show (2 - 1 : ℕ) = 1 from rfl, Real.log_one, pow_one, mul_zero] at hle
  linarith [one_half_le_linfStarDiscrepancy_hammersleyPoints_two_one]

end NumberTheory.Discrepancy
