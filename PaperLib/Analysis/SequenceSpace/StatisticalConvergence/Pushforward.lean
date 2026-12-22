module

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.TupleDensity

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Zero-Based Tuple Density Equivalence and Subsequence Pushforward

Defines zero-based $l$-dimensional box and strictly increasing tuple densities, proves $l = 0$
evaluations, $O(1/n)$ discrepancy bounds, and equivalence with `HasTupleDensity` and
`HasIncreasingDensity`, and establishes positive-density subsequence pushforward/pullback laws,
all proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.zeroBoxFinset`, `PaperLib.ProbabilityTheory.zeroTupleCount`,
  `PaperLib.ProbabilityTheory.zeroTupleDensity`,
  `PaperLib.ProbabilityTheory.HasZeroTupleDensity`: zero-based $l$-dimensional coordinate boxes
  $[0, n)^l$, tuple counts, empirical densities, and zero-based asymptotic box density.
* `PaperLib.ProbabilityTheory.zeroIncFinset`, `PaperLib.ProbabilityTheory.zeroIncCount`,
  `PaperLib.ProbabilityTheory.zeroIncDensity`,
  `PaperLib.ProbabilityTheory.HasZeroIncreasingDensity`: zero-based strictly increasing $l$-tuples
  in $[0, n)^l$, counts, factorial-normalized empirical density, and ordered asymptotic density.

## Main results

* `PaperLib.ProbabilityTheory.tupleCount_zero_dim`,
  `PaperLib.ProbabilityTheory.zeroTupleCount_zero_dim`,
  `PaperLib.ProbabilityTheory.tupleDensity_zero_dim`,
  `PaperLib.ProbabilityTheory.zeroTupleDensity_zero_dim`,
  `PaperLib.ProbabilityTheory.abs_tupleDensity_sub_zeroTupleDensity_le`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_iff_hasZeroTupleDensity`,
  `PaperLib.ProbabilityTheory.abs_incDensity_sub_zeroIncDensity_le`,
  `PaperLib.ProbabilityTheory.hasIncreasingDensity_iff_hasZeroIncreasingDensity`: dimension-$0$
  evaluations, quantitative $O(1/n)$ discrepancy bounds, and equivalence with one-based
  `HasTupleDensity` and `HasIncreasingDensity`.
* `PaperLib.ProbabilityTheory.HasTupleDensity.comp_strictMono_iff`,
  `PaperLib.ProbabilityTheory.HasIncreasingDensity.comp_strictMono_iff`,
  `PaperLib.ProbabilityTheory.HasIncreasingDensity.mono_one`,
  `PaperLib.ProbabilityTheory.HasIncreasingDensity.of_comp_strictMono_of_density_one`:
  positive-density subsequence pushforward/pullback equivalences and density-$1$ monotonicity and
  pushforward laws.

## References

* R. C. Buck, *Generalized asymptotic density*, Amer. J. Math. **75** (1953), no. 2, 335–346,
  `doi:10.2307/2372456`.
* H. I. Miller, *A measure theoretical subsequence characterization of statistical convergence*,
  Trans. Amer. Math. Soc. **347** (1995), no. 5, 1811–1819,
  `doi:10.1090/s0002-9947-1995-1260176-6`.
* F. Móricz, *Statistical convergence of multiple sequences*, Arch. Math. **81** (2003), no. 1,
  82–89, `doi:10.1007/s00013-003-0506-9`.
* Rasoul Abazari, *Statistical convergence in g-metric spaces*, arXiv:2103.05527 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open Filter Set
open _root_.ProbabilityTheory
open scoped Topology

/-! ### Zero-based box and strictly increasing tuple densities -/

/-- The zero-based $l$-dimensional coordinate box $[0, n)^l$ in `Fin l → ℕ`. -/
@[expose] def zeroBoxFinset (l n : ℕ) : Finset (Fin l → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range n

lemma zeroBoxFinset_def (l n : ℕ) :
    zeroBoxFinset l n = Fintype.piFinset fun _ ↦ Finset.range n := rfl

@[simp, grind =]
lemma mem_zeroBoxFinset {l n : ℕ} {v : Fin l → ℕ} :
    v ∈ zeroBoxFinset l n ↔ ∀ j : Fin l, v j < n := by simp [zeroBoxFinset_def]

@[simp]
theorem card_zeroBoxFinset (l n : ℕ) : (zeroBoxFinset l n).card = n ^ l := by
  rw [zeroBoxFinset_def, Fintype.card_piFinset]; simp

/-- Count of elements of $A \subseteq \mathbb{N}^l$ in the zero-based box $[0, n)^l$. -/
@[expose] noncomputable def zeroTupleCount (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℕ := by
  classical exact ((zeroBoxFinset l n).filter (· ∈ A)).card

lemma zeroTupleCount_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    zeroTupleCount l A n = by classical exact ((zeroBoxFinset l n).filter (· ∈ A)).card := rfl

lemma zeroTupleCount_eq_card_filter (l : ℕ) (A : Set (Fin l → ℕ)) [DecidablePred (· ∈ A)]
    (n : ℕ) : zeroTupleCount l A n = ((zeroBoxFinset l n).filter (· ∈ A)).card := by
  rw [zeroTupleCount_def]; exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

@[simp, grind =]
lemma zeroTupleCount_empty (l n : ℕ) : zeroTupleCount l ∅ n = 0 := by
  classical
  rw [zeroTupleCount_eq_card_filter]; simp

@[simp, grind =]
lemma zeroTupleCount_univ (l n : ℕ) : zeroTupleCount l Set.univ n = n ^ l := by
  classical
  rw [zeroTupleCount_eq_card_filter]; simp

/-- Empirical zero-based $l$-dimensional box density $\lvert A \cap [0, n)^l \rvert / n^l$. -/
@[expose] noncomputable def zeroTupleDensity (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℝ :=
  (zeroTupleCount l A n : ℝ) / ((n : ℝ) ^ l)

lemma zeroTupleDensity_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    zeroTupleDensity l A n = (zeroTupleCount l A n : ℝ) / ((n : ℝ) ^ l) := rfl

@[simp, grind =]
lemma zeroTupleDensity_empty (l n : ℕ) : zeroTupleDensity l ∅ n = 0 := by
  simp [zeroTupleDensity_def]

/-- Every empirical zero-based $l$-dimensional box density is nonnegative. -/
theorem zeroTupleDensity_nonneg (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    0 ≤ zeroTupleDensity l A n := div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- Every empirical zero-based $l$-dimensional box density is at most $1$. -/
theorem zeroTupleDensity_le_one (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    zeroTupleDensity l A n ≤ 1 := by
  classical
  rcases eq_or_ne ((n : ℝ) ^ l) 0 with hzero | hne
  · simp [zeroTupleDensity_def, hzero]
  · rw [zeroTupleDensity_def, div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hne)),
      zeroTupleCount_eq_card_filter]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_zeroBoxFinset l n)

/-- Zero-based $l$-dimensional asymptotic natural density of $A \subseteq \mathbb{N}^l$. -/
@[expose] def HasZeroTupleDensity (l : ℕ) (A : Set (Fin l → ℕ)) (d : ℝ) : Prop :=
  Filter.Tendsto (zeroTupleDensity l A) Filter.atTop (𝓝 d)

@[simp, grind =]
lemma hasZeroTupleDensity_iff {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ} :
    HasZeroTupleDensity l A d ↔ Filter.Tendsto (zeroTupleDensity l A) Filter.atTop (𝓝 d) := Iff.rfl

/-- The finset of strictly increasing $l$-tuples in $[0, n)^l$. -/
@[expose] def zeroIncFinset (l n : ℕ) : Finset (Fin l → ℕ) := (zeroBoxFinset l n).filter StrictMono

lemma zeroIncFinset_def (l n : ℕ) :
    zeroIncFinset l n = (zeroBoxFinset l n).filter StrictMono := rfl

@[simp, grind =]
lemma mem_zeroIncFinset {l n : ℕ} {v : Fin l → ℕ} :
    v ∈ zeroIncFinset l n ↔ (∀ j : Fin l, v j < n) ∧ StrictMono v := by simp [zeroIncFinset_def]

@[simp]
theorem card_zeroIncFinset (l n : ℕ) : (zeroIncFinset l n).card = n.choose l := by
  rw [← card_incFinset l n]
  refine Finset.card_bij' (fun v _ j ↦ v j + 1) (fun w _ j ↦ w j - 1) ?_ ?_ ?_ ?_
  · intro v hv; rw [mem_zeroIncFinset] at hv
    exact mem_incFinset.mpr ⟨fun j ↦ ⟨Nat.le_add_left 1 _, hv.1 j⟩,
      fun _ _ hab ↦ Nat.add_lt_add_right (hv.2 hab) 1⟩
  · intro w hw; rw [mem_incFinset] at hw
    exact mem_zeroIncFinset.mpr ⟨fun j ↦ by have := hw.1 j; omega,
      fun a b hab ↦ by dsimp only; have := hw.1 a; have := hw.2 hab; omega⟩
  · intro _ _; ext; simp
  · intro w hw; rw [mem_incFinset] at hw; ext j; have := (hw.1 j).1; dsimp only; omega

/-- Count of elements of $A \subseteq \mathbb{N}^l$ among strictly increasing $l$-tuples in
$[0, n)^l$. -/
@[expose] noncomputable def zeroIncCount (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℕ := by
  classical exact ((zeroIncFinset l n).filter (· ∈ A)).card

lemma zeroIncCount_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    zeroIncCount l A n = by classical exact ((zeroIncFinset l n).filter (· ∈ A)).card := rfl

lemma zeroIncCount_eq_card_filter (l : ℕ) (A : Set (Fin l → ℕ)) [DecidablePred (· ∈ A)]
    (n : ℕ) : zeroIncCount l A n = ((zeroIncFinset l n).filter (· ∈ A)).card := by
  rw [zeroIncCount_def]; exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

@[simp, grind =]
lemma zeroIncCount_empty (l n : ℕ) : zeroIncCount l ∅ n = 0 := by
  classical
  rw [zeroIncCount_eq_card_filter]; simp

@[simp, grind =]
lemma zeroIncCount_univ (l n : ℕ) : zeroIncCount l Set.univ n = n.choose l := by
  classical
  rw [zeroIncCount_eq_card_filter]; simp

/-- Empirical zero-based factorial-normalized increasing density
$(l! / n^l) \cdot \mathrm{zeroIncCount}_l(A, n)$. -/
@[expose] noncomputable def zeroIncDensity (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℝ :=
  (l.factorial : ℝ) / ((n : ℝ) ^ l) * (zeroIncCount l A n : ℝ)

lemma zeroIncDensity_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    zeroIncDensity l A n = (l.factorial : ℝ) / ((n : ℝ) ^ l) * (zeroIncCount l A n : ℝ) := rfl

@[simp, grind =]
lemma zeroIncDensity_empty (l n : ℕ) : zeroIncDensity l ∅ n = 0 := by simp [zeroIncDensity_def]

/-- Every empirical zero-based increasing density is nonnegative. -/
theorem zeroIncDensity_nonneg (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    0 ≤ zeroIncDensity l A n :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)

/-- Zero-based asymptotic natural density measured over strictly increasing $l$-tuples in
$[0, n)^l$. -/
@[expose] def HasZeroIncreasingDensity (l : ℕ) (A : Set (Fin l → ℕ)) (d : ℝ) : Prop :=
  Filter.Tendsto (zeroIncDensity l A) Filter.atTop (𝓝 d)

@[simp, grind =]
lemma hasZeroIncreasingDensity_iff {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ} :
    HasZeroIncreasingDensity l A d ↔ Filter.Tendsto (zeroIncDensity l A) Filter.atTop (𝓝 d) :=
  Iff.rfl

/-! ### Zero-based versus one-based density equivalences -/

/-- Exact evaluation of `PaperLib.ProbabilityTheory.tupleCount` in dimension $l = 0$. -/
lemma tupleCount_zero_dim (A : Set (Fin 0 → ℕ)) [Decidable ((fun _ : Fin 0 ↦ 0) ∈ A)] (n : ℕ) :
    tupleCount 0 A n = if (fun _ : Fin 0 ↦ 0) ∈ A then 1 else 0 := by
  classical
  rw [tupleCount_eq_card_filter, show boxFinset 0 n = {(fun _ : Fin 0 ↦ 0)} from
    Finset.ext fun v ↦ by simp [Subsingleton.elim v (fun _ : Fin 0 ↦ 0)], Finset.filter_singleton]
  by_cases h : (fun _ : Fin 0 ↦ 0) ∈ A <;> simp [h]

/-- Exact evaluation of `PaperLib.ProbabilityTheory.zeroTupleCount` in dimension $l = 0$. -/
lemma zeroTupleCount_zero_dim (A : Set (Fin 0 → ℕ)) [Decidable ((fun _ : Fin 0 ↦ 0) ∈ A)]
    (n : ℕ) : zeroTupleCount 0 A n = if (fun _ : Fin 0 ↦ 0) ∈ A then 1 else 0 := by
  classical
  rw [zeroTupleCount_eq_card_filter, show zeroBoxFinset 0 n = {(fun _ : Fin 0 ↦ 0)} from
    Finset.ext fun v ↦ by simp [Subsingleton.elim v (fun _ : Fin 0 ↦ 0)], Finset.filter_singleton]
  by_cases h : (fun _ : Fin 0 ↦ 0) ∈ A <;> simp [h]

/-- Exact evaluation of `PaperLib.ProbabilityTheory.tupleDensity` in dimension $l = 0$. -/
lemma tupleDensity_zero_dim (A : Set (Fin 0 → ℕ)) [Decidable ((fun _ : Fin 0 ↦ 0) ∈ A)]
    (n : ℕ) : tupleDensity 0 A n = if (fun _ : Fin 0 ↦ 0) ∈ A then 1 else 0 := by
  rw [tupleDensity_def, tupleCount_zero_dim]; split_ifs <;> simp

/-- Exact evaluation of `PaperLib.ProbabilityTheory.zeroTupleDensity` in dimension $l = 0$. -/
lemma zeroTupleDensity_zero_dim (A : Set (Fin 0 → ℕ)) [Decidable ((fun _ : Fin 0 ↦ 0) ∈ A)]
    (n : ℕ) : zeroTupleDensity 0 A n = if (fun _ : Fin 0 ↦ 0) ∈ A then 1 else 0 := by
  rw [zeroTupleDensity_def, zeroTupleCount_zero_dim]; split_ifs <;> simp

private lemma abs_card_filter_sub_le {α : Type*} [DecidableEq α] (s t : Finset α) (P : α → Prop)
    [DecidablePred P] (B : ℕ) (hst : (s \ t).card ≤ B) (hts : (t \ s).card ≤ B) :
    |((s.filter P).card : ℝ) - ((t.filter P).card : ℝ)| ≤ (B : ℝ) := by
  have aux : ∀ a b : Finset α, (a \ b).card ≤ B → (a.filter P).card ≤ (b.filter P).card + B :=
    fun a b hab ↦ ((Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto).trans
      (Finset.card_union_le _ _)).trans (Nat.add_le_add_left hab _)
  have h1 : ((t.filter P).card : ℝ) ≤ ((s.filter P).card : ℝ) + B := by exact_mod_cast aux t s hts
  have h2 : ((s.filter P).card : ℝ) ≤ ((t.filter P).card : ℝ) + B := by exact_mod_cast aux s t hst
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma card_sdiff_piFinset_le (k : ℕ) (s t : Finset ℕ) (a : ℕ)
    (ha : ∀ x ∈ s, x ∉ t → x = a) :
    ((Fintype.piFinset fun _ : Fin (k + 1) ↦ s) \
      (Fintype.piFinset fun _ : Fin (k + 1) ↦ t)).card ≤ (k + 1) * s.card ^ k := by
  classical
  let img := ((Finset.univ : Finset (Fin (k + 1))).product
    (Fintype.piFinset fun _ : Fin k ↦ s)).image
    fun p : Fin (k + 1) × (Fin k → ℕ) ↦ (p.1.insertNth (α := fun _ ↦ ℕ) a p.2 : Fin (k + 1) → ℕ)
  have hsub : (Fintype.piFinset fun _ : Fin (k + 1) ↦ s) \
      (Fintype.piFinset fun _ : Fin (k + 1) ↦ t) ⊆ img := fun v hv ↦ by
    obtain ⟨hvs, hvt⟩ := Finset.mem_sdiff.mp hv; rw [Fintype.mem_piFinset] at hvs hvt
    obtain ⟨j, hj⟩ := not_forall.mp hvt
    refine Finset.mem_image.mpr ⟨(j, fun i ↦ v (j.succAbove i)),
      Finset.mem_product.mpr ⟨Finset.mem_univ j, Fintype.mem_piFinset.mpr fun i ↦ hvs _⟩,
      funext (Fin.succAboveCases j (by rw [Fin.insertNth_apply_same, ha (v j) (hvs j) hj])
        (fun i ↦ by rw [Fin.insertNth_apply_succAbove]))⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp [Fintype.card_piFinset]))

/-- Quantitative $O(1/n)$ discrepancy bound between one-based `tupleDensity` and zero-based
`zeroTupleDensity`. -/
theorem abs_tupleDensity_sub_zeroTupleDensity_le (l : ℕ) (A : Set (Fin l → ℕ)) {n : ℕ}
    (hn : 1 ≤ n) :
    |tupleDensity l A n - zeroTupleDensity l A n| ≤ 2 * (l : ℝ) / (n : ℝ) := by
  classical
  cases l with
  | zero => rw [tupleDensity_zero_dim, zeroTupleDensity_zero_dim]; simp
  | succ k =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
    rw [tupleDensity_def, zeroTupleDensity_def, ← sub_div, abs_div, abs_of_pos hpow_pos,
      tupleCount_eq_card_filter, zeroTupleCount_eq_card_filter]
    have hcard := abs_card_filter_sub_le (boxFinset (k + 1) n) (zeroBoxFinset (k + 1) n)
      (· ∈ A) ((k + 1) * n ^ k)
      (by simpa [boxFinset_def, zeroBoxFinset_def, Nat.card_Icc] using
        card_sdiff_piFinset_le k (Finset.Icc 1 n) (Finset.range n) n fun x hx1 hx2 ↦ by
          { rw [Finset.mem_Icc] at hx1; rw [Finset.mem_range] at hx2; omega })
      (by simpa [boxFinset_def, zeroBoxFinset_def] using
        card_sdiff_piFinset_le k (Finset.range n) (Finset.Icc 1 n) 0 fun x hx1 hx2 ↦ by
          { rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega })
    refine (div_le_div_of_nonneg_right hcard hpow_pos.le).trans ?_
    push_cast
    rw [show ((k : ℝ) + 1) * (n : ℝ) ^ k / (n : ℝ) ^ (k + 1) = ((k : ℝ) + 1) / (n : ℝ) by
      rw [pow_succ]; field_simp, mul_div_assoc]
    linarith [show (0 : ℝ) ≤ ((k : ℝ) + 1) / (n : ℝ) by positivity]

private lemma tendsto_iff_of_abs_sub_le_div {f g : ℕ → ℝ} {C d : ℝ}
    (hb : ∀ {n : ℕ}, 1 ≤ n → |f n - g n| ≤ C / (n : ℝ)) :
    Filter.Tendsto f Filter.atTop (𝓝 d) ↔ Filter.Tendsto g Filter.atTop (𝓝 d) := by
  have herr := tendsto_const_div_atTop_nhds_zero_nat C
  have hdiff : Filter.Tendsto (fun n : ℕ ↦ f n - g n) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_ge_atTop 1, herr.eventually (gt_mem_nhds hε)] with n hn hlt
    rw [Real.dist_eq, sub_zero]; exact (hb hn).trans_lt hlt
  exact ⟨fun h ↦ by simpa only [sub_zero, sub_sub_cancel] using h.sub hdiff,
    fun h ↦ by simpa only [add_zero, add_sub_cancel] using h.add hdiff⟩

/-- Full equivalence between one-based `HasTupleDensity` and zero-based `HasZeroTupleDensity`. -/
theorem hasTupleDensity_iff_hasZeroTupleDensity {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ} :
    HasTupleDensity l A d ↔ HasZeroTupleDensity l A d :=
  tendsto_iff_of_abs_sub_le_div (abs_tupleDensity_sub_zeroTupleDensity_le l A)

private lemma card_sdiff_incFinset_le (k n : ℕ) :
    (incFinset (k + 1) n \ zeroIncFinset (k + 1) n).card ≤ n.choose k := by
  classical
  rw [← card_incFinset k n]
  refine Finset.card_le_card_of_injOn (fun v i ↦ v i.castSucc) (fun v hv ↦ by
    obtain ⟨h1, _⟩ := Finset.mem_sdiff.mp hv; rw [mem_incFinset] at h1
    exact Finset.mem_coe.mpr (mem_incFinset.mpr ⟨fun i ↦ h1.1 _, h1.2.comp fun _ _ h ↦ h⟩))
    fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have hvlast : ∀ v ∈ incFinset (k + 1) n \ zeroIncFinset (k + 1) n, v (Fin.last k) = n := by
        intro v hv; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hv; rw [mem_incFinset] at h1
        obtain ⟨j, _⟩ := not_forall.mp fun h ↦ h2 (mem_zeroIncFinset.mpr ⟨h, h1.2⟩)
        have := h1.2.monotone (Fin.le_last j); have := (h1.1 (Fin.last k)).2; omega
      ext m; rcases Fin.eq_castSucc_or_eq_last m with ⟨i, rfl⟩ | rfl
      · exact congrFun heq i
      · rw [hvlast v₁ hv₁, hvlast v₂ hv₂]

private lemma card_sdiff_zeroIncFinset_le (k n : ℕ) :
    (zeroIncFinset (k + 1) n \ incFinset (k + 1) n).card ≤ n.choose k := by
  classical
  rw [← card_zeroIncFinset k n]
  refine Finset.card_le_card_of_injOn (fun v i ↦ v i.succ) (fun v hv ↦ by
    obtain ⟨h1, _⟩ := Finset.mem_sdiff.mp hv; rw [mem_zeroIncFinset] at h1
    exact Finset.mem_coe.mpr (mem_zeroIncFinset.mpr
      ⟨fun i ↦ h1.1 _, h1.2.comp fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h⟩))
    fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have hv0 : ∀ v ∈ zeroIncFinset (k + 1) n \ incFinset (k + 1) n, v 0 = 0 := by
        intro v hv; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hv; rw [mem_zeroIncFinset] at h1
        obtain ⟨j, _⟩ := not_forall.mp fun h ↦ h2 (mem_incFinset.mpr ⟨h, h1.2⟩)
        have := h1.1 j; have := h1.2.monotone (Fin.zero_le j); omega
      ext m; rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨i, rfl⟩
      · rw [hv0 v₁ hv₁, hv0 v₂ hv₂]
      · exact congrFun heq i

/-- Quantitative $O(1/n)$ discrepancy bound between one-based `incDensity` and zero-based
`zeroIncDensity`. -/
theorem abs_incDensity_sub_zeroIncDensity_le (l : ℕ) (A : Set (Fin l → ℕ)) {n : ℕ} (hn : 1 ≤ n) :
    |incDensity l A n - zeroIncDensity l A n| ≤ (l : ℝ) / (n : ℝ) := by
  classical
  cases l with
  | zero =>
    rw [incDensity_def, zeroIncDensity_def, incCount_eq_card_filter, zeroIncCount_eq_card_filter,
      show incFinset 0 n = zeroIncFinset 0 n from Finset.ext fun _ ↦ by simp]; simp
  | succ k =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
    rw [incDensity_def, zeroIncDensity_def, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpow_pos.le),
      incCount_eq_card_filter, zeroIncCount_eq_card_filter]
    have hcard := abs_card_filter_sub_le (incFinset (k + 1) n) (zeroIncFinset (k + 1) n)
      (· ∈ A) (n.choose k) (card_sdiff_incFinset_le k n) (card_sdiff_zeroIncFinset_le k n)
    have hnat : (k + 1).factorial * n.choose k ≤ (k + 1) * n ^ k := by
      rw [Nat.factorial_succ, mul_assoc]; refine Nat.mul_le_mul_left (k + 1) ?_
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
    refine (mul_le_mul_of_nonneg_left hcard (div_nonneg (Nat.cast_nonneg _) hpow_pos.le)).trans ?_
    rw [div_mul_eq_mul_div, ← Nat.cast_mul, div_le_div_iff₀ hpow_pos hn_pos, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hn_pos.le

/-- Full equivalence between one-based `HasIncreasingDensity` and zero-based
`HasZeroIncreasingDensity`. -/
theorem hasIncreasingDensity_iff_hasZeroIncreasingDensity {l : ℕ} {A : Set (Fin l → ℕ)}
    {d : ℝ} : HasIncreasingDensity l A d ↔ HasZeroIncreasingDensity l A d :=
  tendsto_iff_of_abs_sub_le_div (abs_incDensity_sub_zeroIncDensity_le l A)

/-! ### General positive-density subsequence pushforward and pullback equivalences -/

private lemma strictMono_apply_lt_iff_lt_natInitialCount {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (k n : ℕ) : φ k < n ↔ k < natInitialCount (Set.range φ) n := by
  classical
  rw [natInitialCount_eq_card_filter]
  refine ⟨fun hkn ↦ ?_, fun hk ↦ ?_⟩
  · have := Finset.card_le_card (s := (Finset.range (k + 1)).image φ)
      (t := (Finset.range n).filter (· ∈ Set.range φ)) fun y hy ↦ by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((hφ.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans_lt hkn), ⟨m, rfl⟩⟩
    rw [Finset.card_image_of_injective _ hφ.injective, Finset.card_range] at this; omega
  · by_contra! hle
    have := Finset.card_le_card (s := (Finset.range n).filter (· ∈ Set.range φ))
      (t := (Finset.range k).image φ) fun y hy ↦ by
        obtain ⟨hy_lt, m, rfl⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr
          (hφ.lt_iff_lt.mp ((Finset.mem_range.mp hy_lt).trans_le hle)), rfl⟩
    rw [Finset.card_image_of_injective _ hφ.injective, Finset.card_range] at this; omega

private lemma card_filter_inter_pi_range_eq {l : ℕ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (s t : Finset (Fin l → ℕ)) (hst : ∀ u : Fin l → ℕ, u ∈ s ↔ (fun j ↦ φ (u j)) ∈ t)
    (P : (Fin l → ℕ) → Prop)
    [DecidablePred (· ∈ {v : Fin l → ℕ | P v} ∩ Set.pi Set.univ fun _ : Fin l ↦ Set.range φ)]
    [DecidablePred (· ∈ {u : Fin l → ℕ | P (fun j ↦ φ (u j))})] :
    (t.filter (· ∈ {v : Fin l → ℕ | P v} ∩ Set.pi Set.univ fun _ : Fin l ↦ Set.range φ)).card =
      (s.filter (· ∈ {u : Fin l → ℕ | P (fun j ↦ φ (u j))})).card := by
  symm
  refine Finset.card_bij (fun u _ j ↦ φ (u j)) (fun u hu ↦ Finset.mem_filter.mpr
    ⟨(hst u).mp (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, fun j _ ↦ ⟨u j, rfl⟩⟩)
    (fun _ _ _ _ heq ↦ funext fun j ↦ hφ.injective (congrFun heq j)) (fun v hv ↦ ?_)
  obtain ⟨hvt, hvP, hv_rng⟩ := Finset.mem_filter.mp hv
  choose u hu using fun j ↦ hv_rng j (Set.mem_univ j)
  exact ⟨u, Finset.mem_filter.mpr ⟨(hst u).mpr (by simpa only [funext hu] using hvt),
    by simpa only [Set.mem_ofPred_eq, funext hu] using hvP⟩, funext hu⟩

private lemma zeroTupleCount_inter_pi_range_eq (l : ℕ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (P : (Fin l → ℕ) → Prop) (n : ℕ) :
    zeroTupleCount l ({v : Fin l → ℕ | P v} ∩ Set.pi Set.univ fun _ : Fin l ↦ Set.range φ) n =
      zeroTupleCount l {u : Fin l → ℕ | P (fun j ↦ φ (u j))} (natInitialCount (Set.range φ) n) := by
  classical
  rw [zeroTupleCount_eq_card_filter, zeroTupleCount_eq_card_filter]
  exact card_filter_inter_pi_range_eq hφ _ _ (fun u ↦ by
    simp only [mem_zeroBoxFinset, strictMono_apply_lt_iff_lt_natInitialCount hφ]) P

private lemma zeroIncCount_inter_pi_range_eq (l : ℕ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (P : (Fin l → ℕ) → Prop) (n : ℕ) :
    zeroIncCount l ({v : Fin l → ℕ | P v} ∩ Set.pi Set.univ fun _ : Fin l ↦ Set.range φ) n =
      zeroIncCount l {u : Fin l → ℕ | P (fun j ↦ φ (u j))} (natInitialCount (Set.range φ) n) := by
  classical
  rw [zeroIncCount_eq_card_filter, zeroIncCount_eq_card_filter]
  exact card_filter_inter_pi_range_eq hφ _ _ (fun u ↦ by
    simp only [mem_zeroIncFinset, strictMono_apply_lt_iff_lt_natInitialCount hφ]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ hφ.comp h, fun h _ _ hab ↦ hφ.lt_iff_lt.mp (h hab)⟩) P

private lemma tendsto_iff_tendsto_mul_natInitialDensity_pow {l : ℕ} {R : Set ℕ} {d α : ℝ}
    (hd : 0 < d) (hRd : HasAsymptoticDensity R d) {f g : ℕ → ℝ}
    (hrel : ∀ n : ℕ, 1 ≤ natInitialCount R n → (natInitialCount R n : ℝ) ≠ 0 → (n : ℝ) ≠ 0 →
      g n = f (natInitialCount R n) * (natInitialDensity R n) ^ l) :
    Filter.Tendsto f Filter.atTop (𝓝 α) ↔ Filter.Tendsto g Filter.atTop (𝓝 (d ^ l * α)) := by
  have hK := hRd.tendsto_natInitialCount_atTop_of_pos hd
  have hpow := (hasAsymptoticDensity_iff.mp hRd).pow l
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · have hmul := (hf.comp hK).mul hpow; rw [mul_comm] at hmul; refine hmul.congr' ?_
    filter_upwards [hK.eventually_ge_atTop 1] with n hn
    have hle := natInitialCount_le R n
    exact (hrel n hn (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))).symm
  · have hstep : ∀ m M : ℕ, m ≤ natInitialCount R M → ∃ n ≤ M, natInitialCount R n = m := by
      intro m M hM; induction M with
      | zero => exact ⟨0, le_rfl, by simp [natInitialCount_zero] at hM ⊢; omega⟩
      | succ M ih =>
        rcases eq_or_lt_of_le hM with heq | _
        · exact ⟨M + 1, le_rfl, heq.symm⟩
        · have hle : natInitialCount R (M + 1) ≤ natInitialCount R M + 1 := by
            rw [natInitialCount_def, Finset.sum_range_succ, ← natInitialCount_def]
            by_cases hmem : M ∈ R <;> simp [hmem]
          obtain ⟨n, hnM, hn⟩ := ih (by omega); exact ⟨n, hnM.trans (Nat.le_succ M), hn⟩
    have hsurj : ∀ m : ℕ, ∃ n : ℕ, natInitialCount R n = m := fun m ↦
      let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hK m
      let ⟨n, _, hn⟩ := hstep m N (hN N le_rfl); ⟨n, hn⟩
    let seq : ℕ → ℕ := fun m ↦ (hsurj m).choose
    have hseq_eq : ∀ m : ℕ, natInitialCount R (seq m) = m := fun m ↦ (hsurj m).choose_spec
    have hseq_atTop : Filter.Tendsto seq Filter.atTop Filter.atTop := tendsto_atTop_mono
      (fun m ↦ by have := natInitialCount_le R (seq m); rw [hseq_eq m] at this; exact this)
      tendsto_id
    have hdiv := (hg.comp hseq_atTop).div (hpow.comp hseq_atTop) (pow_ne_zero l hd.ne')
    rw [mul_div_cancel_left₀ α (pow_ne_zero l hd.ne')] at hdiv; refine hdiv.congr' ?_
    have hpos_ev := ((hasAsymptoticDensity_iff.mp hRd).comp hseq_atTop).eventually (lt_mem_nhds hd)
    filter_upwards [eventually_ge_atTop 1, hpos_ev] with m hm hdens_pos
    dsimp only [Pi.div_apply, Function.comp_def] at hdens_pos ⊢
    have hle := natInitialCount_le R (seq m)
    rw [hrel (seq m) (by rw [hseq_eq m]; exact hm) (Nat.cast_ne_zero.mpr (by rw [hseq_eq m]; omega))
      (Nat.cast_ne_zero.mpr (by rw [hseq_eq m] at hle; omega)),
      hseq_eq m, mul_div_cancel_right₀ _ (pow_ne_zero l hdens_pos.ne')]

/-- Positive-density subsequence pushforward/pullback equivalence for `HasTupleDensity`. -/
theorem HasTupleDensity.comp_strictMono_iff {l : ℕ} {φ : ℕ → ℕ} (hφ : StrictMono φ) {d : ℝ}
    (hd : 0 < d) (hφd : HasAsymptoticDensity (Set.range φ) d) {P : (Fin l → ℕ) → Prop}
    {α : ℝ} :
    HasTupleDensity l {u : Fin l → ℕ | P (fun j ↦ φ (u j))} α ↔
      HasTupleDensity l
        ({v : Fin l → ℕ | P v} ∩ Set.pi Set.univ fun _ : Fin l ↦ Set.range φ) (d ^ l * α) := by
  rw [hasTupleDensity_iff_hasZeroTupleDensity, hasTupleDensity_iff_hasZeroTupleDensity,
    hasZeroTupleDensity_iff, hasZeroTupleDensity_iff]
  refine tendsto_iff_tendsto_mul_natInitialDensity_pow hd hφd fun n _ hK_ne hn_ne ↦ ?_
  rw [zeroTupleDensity_def, zeroTupleDensity_def, natInitialDensity_def,
    zeroTupleCount_inter_pi_range_eq l hφ P n, div_pow]; field_simp

/-- Positive-density subsequence pushforward/pullback equivalence for `HasIncreasingDensity`. -/
theorem HasIncreasingDensity.comp_strictMono_iff {l : ℕ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {d : ℝ} (hd : 0 < d) (hφd : HasAsymptoticDensity (Set.range φ) d)
    {P : (Fin l → ℕ) → Prop} {α : ℝ} :
    HasIncreasingDensity l {u : Fin l → ℕ | P (fun j ↦ φ (u j))} α ↔
      HasIncreasingDensity l
        ({v : Fin l → ℕ | P v} ∩ Set.pi Set.univ fun _ : Fin l ↦ Set.range φ) (d ^ l * α) := by
  rw [hasIncreasingDensity_iff_hasZeroIncreasingDensity,
    hasIncreasingDensity_iff_hasZeroIncreasingDensity,
    hasZeroIncreasingDensity_iff, hasZeroIncreasingDensity_iff]
  refine tendsto_iff_tendsto_mul_natInitialDensity_pow hd hφd fun n _ hK_ne hn_ne ↦ ?_
  rw [zeroIncDensity_def, zeroIncDensity_def, natInitialDensity_def,
    zeroIncCount_inter_pi_range_eq l hφ P n, div_pow]; field_simp

/-- Monotonicity of increasing $l$-dimensional density one under set inclusion. -/
theorem HasIncreasingDensity.mono_one {l : ℕ} {A B : Set (Fin l → ℕ)} (hsub : A ⊆ B)
    (hA : HasIncreasingDensity l A 1) : HasIncreasingDensity l B 1 := by
  have hmono : ∀ {X Y : Set (Fin l → ℕ)}, X ⊆ Y → ∀ n, incDensity l X n ≤ incDensity l Y n :=
    fun hXY n ↦ by
      rw [incDensity_def, incDensity_def]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (incCount_mono_set hXY n)) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hA (hasIncreasingDensity_univ l)
    (hmono hsub) (hmono (Set.subset_univ B))

/-- Subsequence pushforward for increasing $l$-dimensional density one along a strictly monotone
subsequence of asymptotic density $1$. -/
theorem HasIncreasingDensity.of_comp_strictMono_of_density_one {l : ℕ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hφd : HasAsymptoticDensity (Set.range φ) 1)
    {P : (Fin l → ℕ) → Prop}
    (hP : HasIncreasingDensity l {u : Fin l → ℕ | P (fun j ↦ φ (u j))} 1) :
    HasIncreasingDensity l {v : Fin l → ℕ | P v} 1 := by
  have h := (HasIncreasingDensity.comp_strictMono_iff hφ zero_lt_one hφd).mp hP
  simp only [one_pow, one_mul] at h
  exact h.mono_one Set.inter_subset_left

end PaperLib.ProbabilityTheory
