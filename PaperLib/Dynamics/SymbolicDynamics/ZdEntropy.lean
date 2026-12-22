module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import PaperLib.Dynamics.ThermodynamicFormalism.PartitionEntropy
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Discrete

/-!
# Multidimensional Symbolic Entropy on `ℤ^d`

This module develops the box-based topological entropy and measure-theoretic entropy for
`ℤ^d`-subshifts `SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ)` over a finite discrete
alphabet `A`.

## Main declarations

* `SymbolicDynamics.FullShift.ergBox`, `SymbolicDynamics.FullShift.statBox` — the boxes
  `[0, n - 1]^d ∩ ℤ^d` and `[-n, n]^d ∩ ℤ^d`.
* `SymbolicDynamics.FullShift.zdBoxPatterns`, `SymbolicDynamics.FullShift.zdLanguageCard`,
  `SymbolicDynamics.FullShift.zdTopEntropy` — finite box languages and topological entropy
  `h_top(X₀)`.
* `SymbolicDynamics.FullShift.tendsto_boxSubadditive_div` — multidimensional box Fekete limit
  theorem for translation-invariant subadditive set functions on `Finset (Fin d → ℤ)`.
* `SymbolicDynamics.FullShift.zdTopEntropy_lt_log_card_of_ne_top` — every proper nonempty
  `ℤ^d`-subshift has topological entropy strictly less than `log |A|`.
* `SymbolicDynamics.FullShift.boxCylinder`, `SymbolicDynamics.FullShift.boxPartition`,
  `SymbolicDynamics.FullShift.IsZdShiftInvariant`, `SymbolicDynamics.FullShift.zdMeasureEntropy`
  — cylinder partitions, `ℤ^d`-shift invariance, and measure-theoretic entropy `h(μ)`.
* `SymbolicDynamics.FullShift.zdMeasureEntropy_convex_comb` — affinity of `zdMeasureEntropy`.
* `SymbolicDynamics.FullShift.zdUniformMeasure`,
  `SymbolicDynamics.FullShift.eq_zdUniformMeasure_of_zdMeasureEntropy_eq_log_card` — uniform
  Bernoulli product measure and uniqueness of the measure of maximal entropy on the full shift.

## References

* J. -R. Chazottes, T. Kucherenko, A. Quas, *Freezing Phase Transitions for Lattice Systems and
  Higher-Dimensional Subshifts*, arXiv:2504.20881 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace SymbolicDynamics.FullShift

/-! ### 1. Boxes in `ℤ^d` -/

section Boxes

/-- The ergodic-theory box `[0, n - 1]^d ∩ ℤ^d` of side length `n` in `ℤ^d`. -/
def ergBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) n

/-- Definitional unfolding of `ergBox`. -/
lemma ergBox_def (d n : ℕ) :
    ergBox d n = Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) n := by rfl

/-- Membership characterization for `ergBox`. -/
@[simp]
lemma mem_ergBox {d n : ℕ} {v : Fin d → ℤ} :
    v ∈ ergBox d n ↔ ∀ i : Fin d, 0 ≤ v i ∧ v i < n := by
  simp [ergBox_def, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Cardinality of `ergBox d n` is `n ^ d`. -/
@[simp]
lemma card_ergBox (d n : ℕ) : (ergBox d n).card = n ^ d := by
  rw [ergBox_def, Fintype.card_piFinset]
  simp [Int.card_Ico]

/-- `ergBox d 0` is empty when `0 < d`. -/
lemma ergBox_zero {d : ℕ} (hd : 0 < d) : ergBox d 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have h := (mem_ergBox.mp hv) ⟨0, hd⟩
  omega

/-- `ergBox d n` is nonempty when `0 < n`. -/
lemma ergBox_nonempty {d n : ℕ} (hn : 0 < n) : (ergBox d n).Nonempty :=
  ⟨0, mem_ergBox.mpr fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hn⟩⟩

/-- Monotonicity of `ergBox d n` in `n`. -/
lemma ergBox_mono {d m n : ℕ} (hmn : m ≤ n) : ergBox d m ⊆ ergBox d n := by
  intro v hv
  rw [mem_ergBox] at hv ⊢
  intro i
  exact ⟨(hv i).1, lt_of_lt_of_le (hv i).2 (Int.ofNat_le.mpr hmn)⟩

/-- `0` belongs to `ergBox d n` whenever `0 < n`. -/
lemma zero_mem_ergBox {d n : ℕ} (hn : 0 < n) : (0 : Fin d → ℤ) ∈ ergBox d n :=
  mem_ergBox.mpr fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hn⟩

/-- The symmetric statistical-physics box `[-n, n]^d ∩ ℤ^d` in `ℤ^d`. -/
def statBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) n

/-- Definitional unfolding of `statBox`. -/
lemma statBox_def (d n : ℕ) :
    statBox d n = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) n := by rfl

/-- Membership characterization for `statBox`. -/
@[simp]
lemma mem_statBox {d n : ℕ} {v : Fin d → ℤ} :
    v ∈ statBox d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ v i ∧ v i ≤ n := by
  simp [statBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Cardinality of `statBox d n` is `(2 * n + 1) ^ d`. -/
@[simp]
lemma card_statBox (d n : ℕ) : (statBox d n).card = (2 * n + 1) ^ d := by
  rw [statBox_def, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hcard]

/-- `0` belongs to `statBox d n` for all `n`. -/
lemma zero_mem_statBox (d n : ℕ) : (0 : Fin d → ℤ) ∈ statBox d n :=
  mem_statBox.mpr fun _ ↦ by simp

/-- Monotonicity of `statBox d n` in `n`. -/
lemma statBox_mono {d m n : ℕ} (hmn : m ≤ n) : statBox d m ⊆ statBox d n := by
  intro v hv
  rw [mem_statBox] at hv ⊢
  intro i
  have := hv i
  omega

/-- Membership in `statBox d n` expressed using absolute values. -/
lemma mem_statBox_iff_abs_le {d n : ℕ} {v : Fin d → ℤ} :
    v ∈ statBox d n ↔ ∀ i : Fin d, |v i| ≤ n := by
  simp only [mem_statBox, abs_le]

end Boxes

/-! ### 2. Multidimensional Box Fekete Lemma -/

section BoxFekete

private lemma finset_subadd_biUnion {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf0 : f ∅ = 0) (hsub : ∀ s t : Finset α, f (s ∪ t) ≤ f s + f t)
    {ι : Type*} (I : Finset ι) (g : ι → Finset α) :
    f (I.biUnion g) ≤ ∑ i ∈ I, f (g i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [hf0]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (hsub _ _).trans (add_le_add_right ih (f (g a)))

private lemma finset_subadd_card_mul {d : ℕ} {f : Finset (Fin d → ℤ) → ℝ}
    (hf0 : f ∅ = 0) (hsub : ∀ s t, f (s ∪ t) ≤ f s + f t)
    (htrans : ∀ (s : Finset (Fin d → ℤ)) (v : Fin d → ℤ), f (s.image (· + v)) = f s)
    {C : ℝ} (hsingle : f {0} ≤ C) (s : Finset (Fin d → ℤ)) :
    f s ≤ (s.card : ℝ) * C := by
  classical
  have h1 : s = s.biUnion (fun v ↦ ({v} : Finset (Fin d → ℤ))) := by
    ext x; simp
  calc
    f s = f (s.biUnion fun v ↦ {v}) := by rw [← h1]
    _ ≤ ∑ v ∈ s, f {v} := finset_subadd_biUnion hf0 hsub s (fun v ↦ {v})
    _ = ∑ _v ∈ s, f {0} := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv : ({v} : Finset (Fin d → ℤ)) = ({0} : Finset (Fin d → ℤ)).image (· + v) := by
        simp
      rw [hv, htrans]
    _ = (s.card : ℝ) * f {0} := by simp
    _ ≤ (s.card : ℝ) * C := mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _)

/-- **Multidimensional box Fekete limit theorem**: for any nonnegative, translation-invariant,
subadditive set function `f : Finset (Fin d → ℤ) → ℝ` with `f ∅ = 0`, the normalized box values
`f (ergBox d n) / n ^ d` converge as `n → ∞` to their infimum over `n ≥ 1`. -/
theorem tendsto_boxSubadditive_div {d : ℕ} {f : Finset (Fin d → ℤ) → ℝ}
    (hf0 : f ∅ = 0)
    (hnonneg : ∀ s, 0 ≤ f s)
    (hsub : ∀ s t, f (s ∪ t) ≤ f s + f t)
    (htrans : ∀ (s : Finset (Fin d → ℤ)) (v : Fin d → ℤ), f (s.image (· + v)) = f s) :
    Tendsto (fun n : ℕ ↦ f (ergBox d n) / (n ^ d : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ f (ergBox d n) / (n ^ d : ℝ)) '' Set.Ici 1))) := by
  classical
  set a : ℕ → ℝ := fun n ↦ f (ergBox d n) / (n ^ d : ℝ)
  set L : ℝ := sInf (a '' Set.Ici 1)
  have hbdd : BddBelow (a '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, -, rfl⟩
    exact div_nonneg (hnonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hle : ∀ n ≥ 1, L ≤ a n := fun n hn ↦ csInf_le hbdd ⟨n, hn, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨m, hm1, rfl⟩, hym⟩ :=
    (csInf_lt_iff hbdd ⟨a 1, ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℕ)), rfl⟩⟩).mp
      (show L < L + ε / 2 by linarith)
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm1
  have hlim : Tendsto (fun N : ℕ ↦ ((N / m * m : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun N : ℕ ↦ (m : ℝ) / (N : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hdiv : N / m * m ≤ N := Nat.div_mul_le_self N m
      have hrem : N < N / m * m + m := by
        have := Nat.lt_div_mul_add (a := N) hm_pos
        linarith
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_le]
      constructor
      · rw [div_sub_one hNpos.ne', le_div_iff₀ hNpos, neg_mul, div_mul_cancel₀ _ hNpos.ne']
        have : (N : ℝ) < ((N / m * m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hrem
        linarith
      · rw [div_sub_one hNpos.ne']
        refine div_le_div_of_nonneg_right ?_ hNpos.le
        have : ((N / m * m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdiv
        linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    · simpa using (tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ ↦ (((N / m * m : ℕ) : ℝ) / (N : ℝ)) ^ d) atTop (𝓝 1) := by
    simpa using hlim.pow d
  have hbound_lim : Tendsto (fun N : ℕ ↦
      (((N / m * m : ℕ) : ℝ) / (N : ℝ)) ^ d * a m +
        (1 - (((N / m * m : ℕ) : ℝ) / (N : ℝ)) ^ d) * f {0}) atTop (𝓝 (a m)) := by
    have := (hpow.mul_const (a m)).add
      ((tendsto_const_nhds (x := (1 : ℝ)).sub hpow).mul_const (f {0}))
    simpa using this
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hbound_lim) (ε / 2) (half_pos hε)
  refine ⟨max N₀ m, fun N hN ↦ ?_⟩
  have hNm : m ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans hm1 hNm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN_pos d
  set q : ℕ := N / m
  have hqm_le : q * m ≤ N := Nat.div_mul_le_self N m
  let tile : (Fin d → ℤ) → Finset (Fin d → ℤ) :=
    fun u ↦ (ergBox d m).image (· + fun i ↦ u i * (m : ℤ))
  have hcov : (ergBox d q).biUnion tile = ergBox d (q * m) := by
    ext v
    simp only [Finset.mem_biUnion, tile, Finset.mem_image, mem_ergBox]
    constructor
    · rintro ⟨u, hu, w, hw, rfl⟩ i
      have hui := hu i
      have hwi := hw i
      have hm_int : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
      dsimp only [Pi.add_apply]
      refine ⟨by nlinarith, ?_⟩
      push_cast
      nlinarith
    · intro hv
      refine ⟨fun i ↦ v i / (m : ℤ), ?_, fun i ↦ v i % (m : ℤ), ?_, ?_⟩
      · intro i
        have hvi := hv i
        have hm_int : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
        refine ⟨Int.ediv_nonneg hvi.1 hm_int.le, ?_⟩
        rw [Int.ediv_lt_iff_lt_mul hm_int]
        simpa [Nat.cast_mul] using hvi.2
      · intro i
        have hm_int : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
        exact ⟨Int.emod_nonneg _ hm_int.ne', Int.emod_lt_of_pos _ hm_int⟩
      · ext i
        dsimp only [Pi.add_apply]
        linarith [Int.emod_add_mul_ediv (v i) (m : ℤ)]
  have hsub_qm : ergBox d (q * m) ⊆ ergBox d N := ergBox_mono hqm_le
  have hunion : ergBox d N = ergBox d (q * m) ∪ (ergBox d N \ ergBox d (q * m)) :=
    (Finset.union_sdiff_of_subset hsub_qm).symm
  have hfN : f (ergBox d N) ≤ (q ^ d : ℝ) * f (ergBox d m) +
      (((N ^ d - (q * m) ^ d : ℕ) : ℝ)) * f {0} := by
    calc
      f (ergBox d N) = f (ergBox d (q * m) ∪ (ergBox d N \ ergBox d (q * m))) := by
        rw [← hunion]
      _ ≤ f (ergBox d (q * m)) + f (ergBox d N \ ergBox d (q * m)) := hsub _ _
      _ ≤ (∑ u ∈ ergBox d q, f (tile u)) +
          ((ergBox d N \ ergBox d (q * m)).card : ℝ) * f {0} := by
        refine add_le_add ?_ (finset_subadd_card_mul hf0 hsub htrans le_rfl _)
        rw [← hcov]
        exact finset_subadd_biUnion hf0 hsub (ergBox d q) tile
      _ = (q ^ d : ℝ) * f (ergBox d m) +
          (((N ^ d - (q * m) ^ d : ℕ) : ℝ)) * f {0} := by
        have hsum : ∑ u ∈ ergBox d q, f (tile u) = (q ^ d : ℝ) * f (ergBox d m) := by
          have : ∀ u ∈ ergBox d q, f (tile u) = f (ergBox d m) := fun u _ ↦ htrans _ _
          rw [Finset.sum_congr rfl this, Finset.sum_const, card_ergBox, nsmul_eq_mul]
          push_cast; rfl
        rw [hsum, Finset.card_sdiff_of_subset hsub_qm, card_ergBox, card_ergBox]
  have haN : a N ≤ (((q * m : ℕ) : ℝ) / (N : ℝ)) ^ d * a m +
      (1 - (((q * m : ℕ) : ℝ) / (N : ℝ)) ^ d) * f {0} := by
    have hpow_le : (q * m) ^ d ≤ N ^ d := Nat.pow_le_pow_left hqm_le d
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hm_pos) d
    have h1 : (q ^ d : ℝ) * f (ergBox d m) / (N : ℝ) ^ d =
        (((q * m : ℕ) : ℝ) / (N : ℝ)) ^ d * a m := by
      simp only [a, Nat.cast_mul, mul_div_assoc, div_pow, mul_pow]
      field_simp [hNd_pos.ne', hmd_pos.ne']
    have h2 : (((N ^ d - (q * m) ^ d : ℕ) : ℝ)) * f {0} / (N : ℝ) ^ d =
        (1 - (((q * m : ℕ) : ℝ) / (N : ℝ)) ^ d) * f {0} := by
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, div_pow]
      field_simp [hNd_pos.ne']
    calc
      a N = f (ergBox d N) / (N : ℝ) ^ d := rfl
      _ ≤ ((q ^ d : ℝ) * f (ergBox d m) +
          (((N ^ d - (q * m) ^ d : ℕ) : ℝ)) * f {0}) / (N : ℝ) ^ d :=
        div_le_div_of_nonneg_right hfN hNd_pos.le
      _ = (q ^ d : ℝ) * f (ergBox d m) / (N : ℝ) ^ d +
          (((N ^ d - (q * m) ^ d : ℕ) : ℝ)) * f {0} / (N : ℝ) ^ d := add_div _ _ _
      _ = (((q * m : ℕ) : ℝ) / (N : ℝ)) ^ d * a m +
          (1 - (((q * m : ℕ) : ℝ) / (N : ℝ)) ^ d) * f {0} := by rw [h1, h2]
  have hclose := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, abs_lt] at hclose
  rw [Real.dist_eq, abs_lt]
  have hLN : L ≤ a N := hle N hN1
  constructor <;> linarith

end BoxFekete

/-! ### 3. `ℤ^d` Box Language and Topological Entropy -/

section TopEntropy

variable {A : Type*} {d : ℕ}

/-- The set of `Λ`-patterns appearing in configurations of `S ⊆ A^(ℤ^d)`. -/
def zdBoxPatterns (S : Set ((Fin d → ℤ) → A)) (Λ : Finset (Fin d → ℤ)) : Set (Λ → A) :=
  (fun x (j : Λ) ↦ x j.val) '' S

/-- Definitional unfolding of `zdBoxPatterns`. -/
lemma zdBoxPatterns_def (S : Set ((Fin d → ℤ) → A)) (Λ : Finset (Fin d → ℤ)) :
    zdBoxPatterns S Λ = (fun x (j : Λ) ↦ x j.val) '' S := by rfl

/-- Membership characterization for `zdBoxPatterns`. -/
@[simp]
lemma mem_zdBoxPatterns {S : Set ((Fin d → ℤ) → A)} {Λ : Finset (Fin d → ℤ)} {w : Λ → A} :
    w ∈ zdBoxPatterns S Λ ↔ ∃ x ∈ S, ∀ j : Λ, x j.val = w j := by
  simp [zdBoxPatterns_def, funext_iff]

/-- Monotonicity of `zdBoxPatterns` in the configuration set. -/
lemma zdBoxPatterns_mono {S T : Set ((Fin d → ℤ) → A)} (hST : S ⊆ T) (Λ : Finset (Fin d → ℤ)) :
    zdBoxPatterns S Λ ⊆ zdBoxPatterns T Λ :=
  Set.image_mono hST

/-- `zdBoxPatterns` is nonempty iff `S` is nonempty. -/
lemma zdBoxPatterns_nonempty_iff {S : Set ((Fin d → ℤ) → A)} {Λ : Finset (Fin d → ℤ)} :
    (zdBoxPatterns S Λ).Nonempty ↔ S.Nonempty :=
  Set.image_nonempty

/-- `zdBoxPatterns` of the full shift is `univ`. -/
lemma zdBoxPatterns_univ [Nonempty A] (Λ : Finset (Fin d → ℤ)) :
    zdBoxPatterns (Set.univ : Set ((Fin d → ℤ) → A)) Λ = Set.univ := by
  classical
  ext w
  simp only [mem_zdBoxPatterns, Set.mem_univ, true_and, iff_true]
  refine ⟨fun j ↦ if hj : j ∈ Λ then w ⟨j, hj⟩ else Classical.arbitrary A, fun j ↦ ?_⟩
  simp [j.property]

/-- Shift invariance of `zdBoxPatterns` cardinality for a shift-invariant set. -/
lemma card_zdBoxPatterns_image_add {S : Set ((Fin d → ℤ) → A)}
    (hinv : ∀ v : Fin d → ℤ, MapsTo (shift v) S S)
    (Λ : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    Nat.card (zdBoxPatterns S (Λ.image (· + v))) = Nat.card (zdBoxPatterns S Λ) := by
  classical
  refine Nat.card_congr
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨fun j ↦ w ⟨j.val + v, Finset.mem_image_of_mem (· + v) j.property⟩, by
          obtain ⟨x, hx, hxw⟩ := mem_zdBoxPatterns.mp hw
          refine mem_zdBoxPatterns.mpr ⟨shift v x, hinv v hx, fun j ↦ ?_⟩
          simpa [shift_apply, add_comm] using
            hxw ⟨j.val + v, Finset.mem_image_of_mem _ j.property⟩⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨fun k ↦ w ⟨k.val - v, by
          obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.property
          have : k.val - v = j := by rw [← hjk, add_sub_cancel_right]
          rwa [this]⟩, by
          obtain ⟨x, hx, hxw⟩ := mem_zdBoxPatterns.mp hw
          refine mem_zdBoxPatterns.mpr ⟨shift (-v) x, hinv (-v) hx, fun k ↦ ?_⟩
          have hk : k.val - v ∈ Λ := by
            obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.property
            have : k.val - v = j := by rw [← hjk, add_sub_cancel_right]
            rwa [this]
          simpa [shift_apply, sub_eq_add_neg, add_comm] using hxw ⟨k.val - v, hk⟩⟩
      left_inv := by
        rintro ⟨w, hw⟩
        ext k
        simp only [sub_add_cancel]
      right_inv := by
        rintro ⟨w, hw⟩
        ext j
        simp only [add_sub_cancel_right] }

/-- Submultiplicativity of `zdBoxPatterns` cardinality under union of finite supports. -/
lemma card_zdBoxPatterns_union_le [Finite A] (S : Set ((Fin d → ℤ) → A))
    (Λ₁ Λ₂ : Finset (Fin d → ℤ)) :
    Nat.card (zdBoxPatterns S (Λ₁ ∪ Λ₂)) ≤
      Nat.card (zdBoxPatterns S Λ₁) * Nat.card (zdBoxPatterns S Λ₂) := by
  classical
  let f : zdBoxPatterns S (Λ₁ ∪ Λ₂) → zdBoxPatterns S Λ₁ × zdBoxPatterns S Λ₂ :=
    fun ⟨w, hw⟩ ↦
      (⟨fun j ↦ w ⟨j.val, Finset.mem_union_left Λ₂ j.property⟩, by
          obtain ⟨x, hx, hxw⟩ := mem_zdBoxPatterns.mp hw
          exact mem_zdBoxPatterns.mpr
            ⟨x, hx, fun j ↦ hxw ⟨j.val, Finset.mem_union_left Λ₂ j.property⟩⟩⟩,
       ⟨fun j ↦ w ⟨j.val, Finset.mem_union_right Λ₁ j.property⟩, by
          obtain ⟨x, hx, hxw⟩ := mem_zdBoxPatterns.mp hw
          exact mem_zdBoxPatterns.mpr
            ⟨x, hx, fun j ↦ hxw ⟨j.val, Finset.mem_union_right Λ₁ j.property⟩⟩⟩)
  have hinj : Function.Injective f := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    ext ⟨j, hj⟩
    rcases Finset.mem_union.mp hj with hj1 | hj2
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) ⟨j, hj1⟩
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) ⟨j, hj2⟩
  calc
    Nat.card (zdBoxPatterns S (Λ₁ ∪ Λ₂))
        ≤ Nat.card (zdBoxPatterns S Λ₁ × zdBoxPatterns S Λ₂) :=
      Nat.card_le_card_of_injective f hinj
    _ = Nat.card (zdBoxPatterns S Λ₁) * Nat.card (zdBoxPatterns S Λ₂) := Nat.card_prod _ _

/-- The number of `X₀`-admissible patterns on the box `ergBox d n`. -/
def zdLanguageCard [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) (n : ℕ) : ℕ :=
  Nat.card (zdBoxPatterns X₀.carrier (ergBox d n))

/-- Definitional unfolding of `zdLanguageCard`. -/
lemma zdLanguageCard_def [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) (n : ℕ) :
    zdLanguageCard X₀ n = Nat.card (zdBoxPatterns X₀.carrier (ergBox d n)) := by rfl

/-- Cardinality upper bound `zdLanguageCard X₀ n ≤ |A| ^ (n ^ d)`. -/
lemma zdLanguageCard_le_card_pow [Fintype A] [TopologicalSpace A]
    (X₀ : Subshift A (Fin d → ℤ)) (n : ℕ) :
    zdLanguageCard X₀ n ≤ Fintype.card A ^ (n ^ d) := by
  classical
  rw [zdLanguageCard_def]
  calc
    Nat.card (zdBoxPatterns X₀.carrier (ergBox d n))
        ≤ Nat.card (ergBox d n → A) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card A ^ (n ^ d) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, card_ergBox]

/-- For a nonempty subshift `X₀`, `1 ≤ zdLanguageCard X₀ n`. -/
lemma one_le_zdLanguageCard [Finite A] [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) (n : ℕ) :
    1 ≤ zdLanguageCard X₀ n := by
  classical
  rw [zdLanguageCard_def]
  have : Nonempty (zdBoxPatterns X₀.carrier (ergBox d n)) :=
    (zdBoxPatterns_nonempty_iff.mpr hX₀).to_subtype
  exact Nat.card_pos

/-- For the full shift, `zdLanguageCard (fullShift A (Fin d → ℤ)) n = |A| ^ (n ^ d)`. -/
lemma zdLanguageCard_fullShift [Fintype A] [Nonempty A] [TopologicalSpace A] (d n : ℕ) :
    zdLanguageCard (fullShift A (Fin d → ℤ)) n = Fintype.card A ^ (n ^ d) := by
  classical
  rw [zdLanguageCard_def]
  change Nat.card (zdBoxPatterns (Set.univ : Set ((Fin d → ℤ) → A)) (ergBox d n)) = _
  rw [zdBoxPatterns_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_coe, card_ergBox]

/-- Topological entropy of a `ℤ^d`-subshift `X₀`, defined as the infimum of
`(1 / n^d) * log |L_{Λ^+_n}(X₀)|` over `n ≥ 1`. -/
def zdTopEntropy [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) : ℝ :=
  sInf ((fun n : ℕ ↦ Real.log (zdLanguageCard X₀ n) / (n ^ d : ℝ)) '' Set.Ici 1)

/-- Definitional unfolding of `zdTopEntropy`. -/
lemma zdTopEntropy_def [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ)) :
    zdTopEntropy X₀ =
      sInf ((fun n : ℕ ↦ Real.log (zdLanguageCard X₀ n) / (n ^ d : ℝ)) '' Set.Ici 1) := by rfl

/-- For a nonempty `ℤ^d`-subshift `X₀`, `0 ≤ zdTopEntropy X₀`. -/
lemma zdTopEntropy_nonneg [Finite A] [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    0 ≤ zdTopEntropy X₀ := by
  rw [zdTopEntropy_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, -, rfl⟩
  have h1 : (1 : ℝ) ≤ zdLanguageCard X₀ n := by exact_mod_cast one_le_zdLanguageCard hX₀ n
  exact div_nonneg (Real.log_nonneg h1) (pow_nonneg (Nat.cast_nonneg _) _)

/-- For every `n ≥ 1`, `zdTopEntropy X₀ ≤ log (zdLanguageCard X₀ n) / n ^ d`. -/
lemma zdTopEntropy_le_div [Finite A] [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    {n : ℕ} (hn : 1 ≤ n) :
    zdTopEntropy X₀ ≤ Real.log (zdLanguageCard X₀ n) / (n ^ d : ℝ) := by
  rw [zdTopEntropy_def]
  refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
  rintro _ ⟨m, -, rfl⟩
  have h1 : (1 : ℝ) ≤ zdLanguageCard X₀ m := by exact_mod_cast one_le_zdLanguageCard hX₀ m
  exact div_nonneg (Real.log_nonneg h1) (pow_nonneg (Nat.cast_nonneg _) _)

/-- Upper bound `zdTopEntropy X₀ ≤ log |A|`. -/
lemma zdTopEntropy_le_log_card [Fintype A] [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    zdTopEntropy X₀ ≤ Real.log (Fintype.card A) := by
  have h1 := zdTopEntropy_le_div hX₀ (n := 1) le_rfl
  have hcard : (zdLanguageCard X₀ 1 : ℝ) ≤ (Fintype.card A : ℝ) := by
    have hle := zdLanguageCard_le_card_pow X₀ 1
    simp only [one_pow, pow_one] at hle
    exact_mod_cast hle
  have hpos : (0 : ℝ) < zdLanguageCard X₀ 1 := by
    exact_mod_cast Nat.pos_of_ne_zero (by have := one_le_zdLanguageCard hX₀ 1; omega)
  calc
    zdTopEntropy X₀ ≤ Real.log (zdLanguageCard X₀ 1) / ((1 : ℕ) ^ d : ℝ) := h1
    _ = Real.log (zdLanguageCard X₀ 1) := by simp
    _ ≤ Real.log (Fintype.card A) := Real.log_le_log hpos hcard

/-- Topological entropy of the full shift equals `log |A|`. -/
lemma zdTopEntropy_fullShift [Fintype A] [Nonempty A] [TopologicalSpace A] (d : ℕ) :
    zdTopEntropy (fullShift A (Fin d → ℤ)) = Real.log (Fintype.card A) := by
  rw [zdTopEntropy_def]
  have hset : (fun n : ℕ ↦ Real.log (zdLanguageCard (fullShift A (Fin d → ℤ)) n) / (n ^ d : ℝ)) ''
      Set.Ici 1 = {Real.log (Fintype.card A)} := by
    ext r
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [zdLanguageCard_fullShift, Nat.cast_pow, Real.log_pow, Nat.cast_pow]
      have hne : ((n : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      field_simp [hne]
    · rintro rfl
      refine ⟨1, le_rfl, ?_⟩
      rw [zdLanguageCard_fullShift]; simp
  rw [hset, csInf_singleton]

/-- Fekete convergence: `log (zdLanguageCard X₀ n) / n ^ d → zdTopEntropy X₀` as `n → ∞`. -/
theorem tendsto_log_zdLanguageCard_div_zdTopEntropy [Finite A] [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) :
    Tendsto (fun n : ℕ ↦ Real.log (zdLanguageCard X₀ n) / (n ^ d : ℝ)) atTop
      (𝓝 (zdTopEntropy X₀)) := by
  classical
  let f : Finset (Fin d → ℤ) → ℝ :=
    fun Λ ↦ Real.log (Nat.card (zdBoxPatterns X₀.carrier Λ))
  have hpos : ∀ Λ : Finset (Fin d → ℤ),
      1 ≤ Nat.card (zdBoxPatterns X₀.carrier Λ) := fun Λ ↦ by
    have : Nonempty (zdBoxPatterns X₀.carrier Λ) :=
      (zdBoxPatterns_nonempty_iff.mpr hX₀).to_subtype
    exact Nat.card_pos
  have hf0 : f ∅ = 0 := by
    simp only [f]
    have hcard : Nat.card (zdBoxPatterns X₀.carrier ∅) = 1 := by
      obtain ⟨x, hx⟩ := hX₀
      have : Unique (zdBoxPatterns X₀.carrier ∅) :=
        ⟨⟨⟨fun j ↦ x j.val, mem_zdBoxPatterns.mpr ⟨x, hx, fun _ ↦ rfl⟩⟩⟩, fun ⟨w, _⟩ ↦ by
          ext ⟨j, hj⟩
          exact absurd hj (Finset.notMem_empty j)⟩
      exact Nat.card_unique
    rw [hcard, Nat.cast_one, Real.log_one]
  have hnonneg : ∀ Λ, 0 ≤ f Λ := fun Λ ↦
    Real.log_nonneg (by exact_mod_cast hpos Λ)
  have hsub : ∀ Λ₁ Λ₂, f (Λ₁ ∪ Λ₂) ≤ f Λ₁ + f Λ₂ := fun Λ₁ Λ₂ ↦ by
    simp only [f]
    have h1 : (0 : ℝ) < Nat.card (zdBoxPatterns X₀.carrier Λ₁) := by
      exact_mod_cast Nat.pos_of_ne_zero (by have := hpos Λ₁; omega)
    have h2 : (0 : ℝ) < Nat.card (zdBoxPatterns X₀.carrier Λ₂) := by
      exact_mod_cast Nat.pos_of_ne_zero (by have := hpos Λ₂; omega)
    have h12 : (0 : ℝ) < Nat.card (zdBoxPatterns X₀.carrier (Λ₁ ∪ Λ₂)) := by
      exact_mod_cast Nat.pos_of_ne_zero (by have := hpos (Λ₁ ∪ Λ₂); omega)
    rw [← Real.log_mul h1.ne' h2.ne']
    exact Real.log_le_log h12 (by exact_mod_cast card_zdBoxPatterns_union_le _ Λ₁ Λ₂)
  have htrans : ∀ (Λ : Finset (Fin d → ℤ)) (v : Fin d → ℤ), f (Λ.image (· + v)) = f Λ :=
    fun Λ v ↦ by simp only [f, card_zdBoxPatterns_image_add X₀.mapsTo Λ v]
  simpa [f, zdLanguageCard_def, zdTopEntropy_def] using
    tendsto_boxSubadditive_div hf0 hnonneg hsub htrans

/-- **Strict entropy gap for proper subshifts**: every proper nonempty `ℤ^d`-subshift has
topological entropy strictly less than `log |A|`. -/
theorem zdTopEntropy_lt_log_card_of_ne_top [Fintype A] [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    (hproper : X₀.carrier ≠ Set.univ) :
    zdTopEntropy X₀ < Real.log (Fintype.card A) := by
  classical
  have hnot_univ : ∃ x : (Fin d → ℤ) → A, x ∉ X₀.carrier := by
    by_contra h
    push Not at h
    exact hproper (Set.eq_univ_of_forall h)
  obtain ⟨x₀, hx₀⟩ := hnot_univ
  have hopen : IsOpen (X₀.carrierᶜ) := X₀.isClosed.isOpen_compl
  rw [isOpen_pi_iff] at hopen
  obtain ⟨I, U, hU, hsub⟩ := hopen x₀ hx₀
  have hM : ∃ M : ℕ, 1 ≤ M ∧ ∀ v ∈ I, v ∈ statBox d M := by
    by_cases hI : I.Nonempty
    · refine ⟨max 1 (I.sup fun v ↦ Finset.univ.sup fun i : Fin d ↦ (v i).natAbs),
        le_max_left _ _, fun v hv ↦ mem_statBox_iff_abs_le.mpr fun i ↦ ?_⟩
      have h1 : (v i).natAbs ≤ I.sup fun v ↦ Finset.univ.sup fun j : Fin d ↦ (v j).natAbs :=
        le_trans (Finset.le_sup (f := fun j : Fin d ↦ (v j).natAbs) (Finset.mem_univ i))
          (Finset.le_sup (f := fun v ↦ Finset.univ.sup fun j : Fin d ↦ (v j).natAbs) hv)
      have h2 : (v i).natAbs ≤
          max 1 (I.sup fun v ↦ Finset.univ.sup fun j : Fin d ↦ (v j).natAbs) :=
        le_trans h1 (le_max_right _ _)
      have h3 : |v i| = ((v i).natAbs : ℤ) := Int.abs_eq_natAbs (v i)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      exact ⟨1, le_rfl, fun v hv ↦ absurd (hI ▸ hv) (Finset.notMem_empty _)⟩
  obtain ⟨M, hM1, hIsub⟩ := hM
  set k : ℕ := 2 * M + 1
  have hk1 : 1 ≤ k := by omega
  let shiftVec : Fin d → ℤ := fun _ ↦ -(M : ℤ)
  let x₁ : (Fin d → ℤ) → A := shift shiftVec x₀
  let w₀ : ergBox d k → A := fun j ↦ x₁ j.val
  have hw₀_notMem : w₀ ∉ zdBoxPatterns X₀.carrier (ergBox d k) := by
    intro hw₀
    obtain ⟨y, hyX₀, hyw⟩ := mem_zdBoxPatterns.mp hw₀
    have hy' : shift (-shiftVec) y ∈ X₀.carrier := X₀.mapsTo (-shiftVec) hyX₀
    have hagree : shift (-shiftVec) y ∈ Set.pi (I : Set (Fin d → ℤ)) U := by
      intro v hv
      have hvbox : v ∈ statBox d M := hIsub v hv
      have hvm : v + (-shiftVec) ∈ ergBox d k := by
        rw [mem_ergBox]
        intro i
        have := (mem_statBox.mp hvbox) i
        simp only [Pi.add_apply, Pi.neg_apply, shiftVec, neg_neg, k]
        omega
      have heq : shift (-shiftVec) y v = x₀ v := by
        have h1 := hyw ⟨v + (-shiftVec), hvm⟩
        have h2 : shift (-shiftVec) y v = y (v + (-shiftVec)) := by
          simp [shift_apply, add_comm]
        have h3 : w₀ ⟨v + (-shiftVec), hvm⟩ = x₀ v := by
          simp [w₀, x₁, shift_apply, shiftVec, add_comm]
        exact h2.trans (h1.trans h3)
      rw [heq]
      exact (hU v hv).2
    exact hsub hagree hy'
  have hcard_lt : zdLanguageCard X₀ k < Fintype.card A ^ (k ^ d) := by
    rw [zdLanguageCard_def]
    have hlt : Nat.card (zdBoxPatterns X₀.carrier (ergBox d k)) <
        Nat.card (ergBox d k → A) := by
      rw [Nat.card_coe_set_eq]
      have hfin : (Set.univ : Set (ergBox d k → A)).Finite := Set.finite_univ
      have hssub : zdBoxPatterns X₀.carrier (ergBox d k) ⊂ Set.univ :=
        Set.ssubset_univ_iff.mpr fun h ↦ hw₀_notMem (h ▸ Set.mem_univ w₀)
      simpa [Set.ncard_univ] using Set.ncard_lt_ncard hssub hfin
    have hcard_rhs : Nat.card (ergBox d k → A) = Fintype.card A ^ (k ^ d) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, card_ergBox]
    rwa [hcard_rhs] at hlt
  have hpos : (0 : ℝ) < zdLanguageCard X₀ k := by
    exact_mod_cast Nat.pos_of_ne_zero (by have := one_le_zdLanguageCard hX₀ k; omega)
  have hkd_pos : (0 : ℝ) < (k ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
  calc
    zdTopEntropy X₀ ≤ Real.log (zdLanguageCard X₀ k) / (k ^ d : ℝ) :=
      zdTopEntropy_le_div hX₀ hk1
    _ < Real.log ((Fintype.card A ^ (k ^ d) : ℕ) : ℝ) / (k ^ d : ℝ) := by
      refine div_lt_div_of_pos_right (Real.log_lt_log hpos ?_) hkd_pos
      exact_mod_cast hcard_lt
    _ = Real.log (Fintype.card A) := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow]
      field_simp [hkd_pos.ne']

end TopEntropy

/-! ### 4. Box Cylinders, Cylinder Partitions, and `ℤ^d` Measure-Theoretic Entropy -/

section MeasureEntropy

variable {A : Type*} {d : ℕ}

/-- The cylinder set of configurations restricting to `w : Λ → A` on `Λ`. -/
def boxCylinder (Λ : Finset (Fin d → ℤ)) (w : Λ → A) : Set ((Fin d → ℤ) → A) :=
  {x | ∀ j : Λ, x j.val = w j}

/-- Definitional unfolding of `boxCylinder`. -/
lemma boxCylinder_def (Λ : Finset (Fin d → ℤ)) (w : Λ → A) :
    boxCylinder Λ w = {x | ∀ j : Λ, x j.val = w j} := by rfl

/-- Membership characterization for `boxCylinder`. -/
@[simp]
lemma mem_boxCylinder {Λ : Finset (Fin d → ℤ)} {w : Λ → A} {x : (Fin d → ℤ) → A} :
    x ∈ boxCylinder Λ w ↔ ∀ j : Λ, x j.val = w j := by rfl

/-- `boxCylinder Λ w` equals a finite `Set.pi` of singletons. -/
lemma boxCylinder_eq_set_pi (Λ : Finset (Fin d → ℤ)) (w : Λ → A) :
    boxCylinder Λ w =
      Set.pi (Λ : Set (Fin d → ℤ)) (fun j ↦ if hj : j ∈ Λ then {w ⟨j, hj⟩} else Set.univ) := by
  ext x
  simp only [mem_boxCylinder, Set.mem_pi, Finset.mem_coe]
  exact ⟨fun h j hj ↦ by simp [hj, h ⟨j, hj⟩], fun h ⟨j, hj⟩ ↦ by simpa [hj] using h j hj⟩

/-- `boxCylinder Λ w` is clopen when `A` has the discrete topology. -/
lemma isClopen_boxCylinder [TopologicalSpace A] [DiscreteTopology A]
    (Λ : Finset (Fin d → ℤ)) (w : Λ → A) : IsClopen (boxCylinder Λ w) := by
  rw [boxCylinder_eq_set_pi]
  refine ⟨isClosed_set_pi fun j _ ↦ ?_, isOpen_set_pi Λ.finite_toSet fun j _ ↦ ?_⟩
  · split_ifs
    · exact isClosed_singleton
    · exact isClosed_univ
  · split_ifs
    · exact isOpen_discrete _
    · exact isOpen_univ

/-- `boxCylinder Λ w` is measurable when `A` has discrete measurable space. -/
lemma measurableSet_boxCylinder [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (Λ : Finset (Fin d → ℤ)) (w : Λ → A) : MeasurableSet (boxCylinder Λ w) := by
  rw [boxCylinder_eq_set_pi]
  exact MeasurableSet.pi Λ.countable_toSet fun j _ ↦ MeasurableSet.of_discrete

/-- Distinct patterns on `Λ` define disjoint `boxCylinder` sets. -/
lemma disjoint_boxCylinder {Λ : Finset (Fin d → ℤ)} {w₁ w₂ : Λ → A} (hne : w₁ ≠ w₂) :
    Disjoint (boxCylinder Λ w₁) (boxCylinder Λ w₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext j
  exact (hx₁ j).symm.trans (hx₂ j)

/-- `boxCylinder Λ` is injective on nonempty alphabets. -/
lemma boxCylinder_injective [Nonempty A] (Λ : Finset (Fin d → ℤ)) :
    Function.Injective (boxCylinder (A := A) Λ) := by
  classical
  intro w₁ w₂ h
  let x : (Fin d → ℤ) → A := fun j ↦ if hj : j ∈ Λ then w₁ ⟨j, hj⟩ else Classical.arbitrary A
  have hx₁ : x ∈ boxCylinder Λ w₁ := fun j ↦ by simp [x, j.property]
  have hx₂ : x ∈ boxCylinder Λ w₂ := h ▸ hx₁
  ext j
  exact (hx₁ j).symm.trans (hx₂ j)

/-- The finite partition of `A^(ℤ^d)` into box cylinders on `Λ`. -/
def boxPartition (A : Type*) [Fintype A] (d : ℕ) (Λ : Finset (Fin d → ℤ)) :
    Finset (Set ((Fin d → ℤ) → A)) :=
  @Finset.image (Λ → A) (Set ((Fin d → ℤ) → A)) (Classical.decEq _) (boxCylinder Λ) Finset.univ

/-- Definitional unfolding of `boxPartition`. -/
lemma boxPartition_def (A : Type*) [Fintype A] (d : ℕ) (Λ : Finset (Fin d → ℤ)) :
    boxPartition A d Λ =
      @Finset.image (Λ → A) (Set ((Fin d → ℤ) → A)) (Classical.decEq _)
        (boxCylinder Λ) Finset.univ := by rfl

/-- Membership in `boxPartition`. -/
@[simp]
lemma mem_boxPartition [Fintype A] {Λ : Finset (Fin d → ℤ)} {C : Set ((Fin d → ℤ) → A)} :
    C ∈ boxPartition A d Λ ↔ ∃ w : Λ → A, boxCylinder Λ w = C := by
  classical
  simp [boxPartition_def]

/-- `boxPartition A d Λ` is a finite measurable partition of `A^(ℤ^d)`. -/
theorem isMeasurablePartition_boxPartition [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (d : ℕ) (Λ : Finset (Fin d → ℤ)) :
    IsMeasurablePartition (boxPartition A d Λ) := by
  refine ⟨fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := mem_boxPartition.mp hC
    exact measurableSet_boxCylinder Λ w
  · obtain ⟨w₁, rfl⟩ := mem_boxPartition.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨w₂, rfl⟩ := mem_boxPartition.mp (Finset.mem_coe.mp hC₂)
    exact disjoint_boxCylinder fun h ↦ hne (congrArg (boxCylinder Λ) h)
  · ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true, mem_boxPartition]
    exact ⟨boxCylinder Λ (fun j ↦ x j.val), ⟨fun j ↦ x j.val, rfl⟩, fun _ ↦ rfl⟩

/-- `setFamilyEntropy` of `boxPartition A d Λ` expressed as a sum over all patterns `w : Λ → A`. -/
theorem setFamilyEntropy_boxPartition [Fintype A] [Nonempty A] [MeasurableSpace A]
    (μ : Measure ((Fin d → ℤ) → A)) (Λ : Finset (Fin d → ℤ)) :
    setFamilyEntropy μ (boxPartition A d Λ) =
      ∑ w : Λ → A, Real.negMulLog (μ.real (boxCylinder Λ w)) := by
  classical
  rw [setFamilyEntropy_def, boxPartition_def, Finset.sum_image]
  intro w₁ _ w₂ _ h
  exact boxCylinder_injective Λ h

/-- Subadditivity of `boxPartition` entropy under finite union of supports. -/
theorem setFamilyEntropy_boxPartition_union_le [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) [IsProbabilityMeasure μ]
    (Λ₁ Λ₂ : Finset (Fin d → ℤ)) :
    setFamilyEntropy μ (boxPartition A d (Λ₁ ∪ Λ₂)) ≤
      setFamilyEntropy μ (boxPartition A d Λ₁) + setFamilyEntropy μ (boxPartition A d Λ₂) := by
  have h1 := isMeasurablePartition_boxPartition (A := A) d Λ₁
  have h2 := isMeasurablePartition_boxPartition (A := A) d Λ₂
  have h12 := isMeasurablePartition_boxPartition (A := A) d (Λ₁ ∪ Λ₂)
  have href : IsPartitionRefinement (partitionJoin (boxPartition A d Λ₁) (boxPartition A d Λ₂))
      (boxPartition A d (Λ₁ ∪ Λ₂)) := by
    intro C hC
    obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := mem_partitionJoin.mp hC
    obtain ⟨w₁, rfl⟩ := mem_boxPartition.mp hC₁
    obtain ⟨w₂, rfl⟩ := mem_boxPartition.mp hC₂
    by_cases hne : (boxCylinder Λ₁ w₁ ∩ boxCylinder Λ₂ w₂).Nonempty
    · obtain ⟨x, hx₁, hx₂⟩ := hne
      refine ⟨boxCylinder (Λ₁ ∪ Λ₂) (fun j ↦ x j.val), mem_boxPartition.mpr ⟨_, rfl⟩, ?_⟩
      intro y ⟨hy₁, hy₂⟩ ⟨j, hj⟩
      rcases Finset.mem_union.mp hj with hj1 | hj2
      · exact (hy₁ ⟨j, hj1⟩).trans (hx₁ ⟨j, hj1⟩).symm
      · exact (hy₂ ⟨j, hj2⟩).trans (hx₂ ⟨j, hj2⟩).symm
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨boxCylinder (Λ₁ ∪ Λ₂) (fun _ ↦ Classical.arbitrary A),
        mem_boxPartition.mpr ⟨_, rfl⟩, hne ▸ Set.empty_subset _⟩
  exact (setFamilyEntropy_mono_of_isPartitionRefinement μ (h1.partitionJoin h2) h12 href).trans
    (setFamilyEntropy_join_le μ h1 h2)

/-- Predicate asserting that a measure `μ` on `A^(ℤ^d)` is `ℤ^d`-shift-invariant. -/
def IsZdShiftInvariant [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) : Prop :=
  ∀ v : Fin d → ℤ, MeasurePreserving (shift v) μ μ

/-- Definitional unfolding of `IsZdShiftInvariant`. -/
lemma isZdShiftInvariant_def [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) :
    IsZdShiftInvariant μ = ∀ v : Fin d → ℤ, MeasurePreserving (shift v) μ μ := by rfl

/-- `iff` characterization of `IsZdShiftInvariant`. -/
@[simp]
lemma isZdShiftInvariant_iff [MeasurableSpace A] {μ : Measure ((Fin d → ℤ) → A)} :
    IsZdShiftInvariant μ ↔ ∀ v : Fin d → ℤ, MeasurePreserving (shift v) μ μ := by rfl

/-- Translation invariance of `boxPartition` entropy under a `ℤ^d`-shift-invariant measure. -/
theorem setFamilyEntropy_boxPartition_image_add [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {μ : Measure ((Fin d → ℤ) → A)} (hμ : IsZdShiftInvariant μ)
    (Λ : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    setFamilyEntropy μ (boxPartition A d (Λ.image (· + v))) =
      setFamilyEntropy μ (boxPartition A d Λ) := by
  classical
  rw [setFamilyEntropy_boxPartition, setFamilyEntropy_boxPartition]
  let e : (Λ.image (· + v) → A) ≃ (Λ → A) :=
    { toFun := fun w j ↦ w ⟨j.val + v, Finset.mem_image_of_mem (· + v) j.property⟩
      invFun := fun w k ↦ w ⟨k.val - v, by
        obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.property
        have : k.val - v = j := by rw [← hjk, add_sub_cancel_right]
        rwa [this]⟩
      left_inv := fun w ↦ by ext k; simp
      right_inv := fun w ↦ by ext j; simp }
  refine Fintype.sum_equiv e _ _ fun w ↦ ?_
  congr 1
  have hpre : shift v ⁻¹' boxCylinder Λ (e w) = boxCylinder (Λ.image (· + v)) w := by
    ext x
    simp only [Set.mem_preimage, mem_boxCylinder, shift_apply, e, Equiv.coe_fn_mk]
    constructor
    · intro h ⟨k, hk⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      simpa [add_comm] using h ⟨j, hj⟩
    · intro h ⟨j, hj⟩
      simpa [add_comm] using h ⟨j + v, Finset.mem_image_of_mem _ hj⟩
  rw [← hpre, (hμ v).measureReal_preimage (measurableSet_boxCylinder Λ (e w)).nullMeasurableSet]

/-- Measure-theoretic entropy `h(μ)` of a `ℤ^d`-shift-invariant probability measure on `A^(ℤ^d)`. -/
def zdMeasureEntropy [Fintype A] [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) : ℝ :=
  sInf ((fun n : ℕ ↦ setFamilyEntropy μ (boxPartition A d (ergBox d n)) / (n ^ d : ℝ)) ''
    Set.Ici 1)

/-- Definitional unfolding of `zdMeasureEntropy`. -/
lemma zdMeasureEntropy_def [Fintype A] [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) :
    zdMeasureEntropy μ =
      sInf ((fun n : ℕ ↦ setFamilyEntropy μ (boxPartition A d (ergBox d n)) / (n ^ d : ℝ)) ''
        Set.Ici 1) := by rfl

/-- Nonnegativity of `zdMeasureEntropy` for any probability measure. -/
lemma zdMeasureEntropy_nonneg [Fintype A] [MeasurableSpace A]
    (μ : Measure ((Fin d → ℤ) → A)) [IsProbabilityMeasure μ] :
    0 ≤ zdMeasureEntropy μ := by
  rw [zdMeasureEntropy_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, -, rfl⟩
  exact div_nonneg (setFamilyEntropy_nonneg μ _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- For every `n ≥ 1`, `zdMeasureEntropy μ ≤ H_μ(boxPartition (ergBox d n)) / n ^ d`. -/
lemma zdMeasureEntropy_le_div [Fintype A] [MeasurableSpace A]
    (μ : Measure ((Fin d → ℤ) → A)) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) :
    zdMeasureEntropy μ ≤ setFamilyEntropy μ (boxPartition A d (ergBox d n)) / (n ^ d : ℝ) := by
  rw [zdMeasureEntropy_def]
  refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
  rintro _ ⟨m, -, rfl⟩
  exact div_nonneg (setFamilyEntropy_nonneg μ _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- Fekete convergence for `zdMeasureEntropy`: `H_μ(boxPartition (ergBox d n)) / n^d → h(μ)`. -/
theorem tendsto_boxEntropy_div_zdMeasureEntropy [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {μ : Measure ((Fin d → ℤ) → A)} [IsProbabilityMeasure μ]
    (hμ : IsZdShiftInvariant μ) :
    Tendsto (fun n : ℕ ↦ setFamilyEntropy μ (boxPartition A d (ergBox d n)) / (n ^ d : ℝ)) atTop
      (𝓝 (zdMeasureEntropy μ)) := by
  let f : Finset (Fin d → ℤ) → ℝ := fun Λ ↦ setFamilyEntropy μ (boxPartition A d Λ)
  have hf0 : f ∅ = 0 := by
    simp only [f]
    rw [setFamilyEntropy_boxPartition]
    have huniq : ∀ w : (∅ : Finset (Fin d → ℤ)) → A, boxCylinder ∅ w = Set.univ := fun w ↦ by
      ext x; simp
    rw [Finset.sum_eq_zero]
    intro w _
    rw [huniq w, probReal_univ, Real.negMulLog_one]
  simpa [f, zdMeasureEntropy_def] using
    tendsto_boxSubadditive_div hf0
      (fun Λ ↦ setFamilyEntropy_nonneg μ _)
      (fun Λ₁ Λ₂ ↦ setFamilyEntropy_boxPartition_union_le μ Λ₁ Λ₂)
      (fun Λ v ↦ setFamilyEntropy_boxPartition_image_add hμ Λ v)

/-- Upper bound `zdMeasureEntropy μ ≤ log |A|` on a probability space. -/
lemma zdMeasureEntropy_le_log_card [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) [IsProbabilityMeasure μ] :
    zdMeasureEntropy μ ≤ Real.log (Fintype.card A) := by
  have h1 := zdMeasureEntropy_le_div μ (n := 1) le_rfl
  have hcard : (boxPartition A d (ergBox d 1)).card ≤ Fintype.card A := by
    rw [boxPartition_def]
    calc
      (@Finset.image ((ergBox d 1) → A) _ (Classical.decEq _) (boxCylinder _) Finset.univ).card
          ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card A := by simp [card_ergBox]
  have hpos : (0 : ℝ) < (boxPartition A d (ergBox d 1)).card :=
    Nat.cast_pos.mpr (isMeasurablePartition_boxPartition d (ergBox d 1)).nonempty.card_pos
  calc
    zdMeasureEntropy μ ≤ setFamilyEntropy μ (boxPartition A d (ergBox d 1)) / ((1 : ℕ) ^ d : ℝ) :=
      h1
    _ = setFamilyEntropy μ (boxPartition A d (ergBox d 1)) := by simp
    _ ≤ Real.log (boxPartition A d (ergBox d 1)).card :=
      setFamilyEntropy_le_log_card μ (isMeasurablePartition_boxPartition d (ergBox d 1))
    _ ≤ Real.log (Fintype.card A) := Real.log_le_log hpos (by exact_mod_cast hcard)

/-- Cardinality of `boxPartition A d Λ` equals `|A| ^ Λ.card`. -/
lemma card_boxPartition [Fintype A] [Nonempty A] (d : ℕ) (Λ : Finset (Fin d → ℤ)) :
    (boxPartition A d Λ).card = Fintype.card A ^ Λ.card := by
  rw [boxPartition_def]
  have hcard :
      (@Finset.image (Λ → A) (Set ((Fin d → ℤ) → A)) (Classical.decEq _)
        (boxCylinder Λ) Finset.univ).card = (Finset.univ : Finset (Λ → A)).card :=
    Finset.card_image_of_injective Finset.univ (boxCylinder_injective Λ)
  simpa using hcard

/-- Sum of `μ.real (boxCylinder Λ w)` over all patterns `w : Λ → A` equals `1`. -/
lemma sum_measureReal_boxCylinder [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) [IsProbabilityMeasure μ]
    (Λ : Finset (Fin d → ℤ)) :
    ∑ w : Λ → A, μ.real (boxCylinder Λ w) = 1 := by
  have h1 := (isMeasurablePartition_boxPartition (A := A) d Λ).sum_measureReal_eq_one μ
  rw [boxPartition_def] at h1
  have h2 :
      ∑ s ∈ @Finset.image (Λ → A) (Set ((Fin d → ℤ) → A)) (Classical.decEq _)
        (boxCylinder Λ) Finset.univ, μ.real s =
      ∑ w : Λ → A, μ.real (boxCylinder Λ w) :=
    Finset.sum_image (fun w₁ _ w₂ _ h ↦ boxCylinder_injective Λ h)
  exact h2.symm.trans h1

/-- Variational upper bound on a subshift: if `μ` is supported on `X₀`, then
`zdMeasureEntropy μ ≤ zdTopEntropy X₀`. -/
theorem zdMeasureEntropy_le_zdTopEntropy [Fintype A] [Nonempty A] [TopologicalSpace A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty)
    {μ : Measure ((Fin d → ℤ) → A)} [IsProbabilityMeasure μ] (hμ : IsZdShiftInvariant μ)
    (hsupp : μ X₀.carrierᶜ = 0) :
    zdMeasureEntropy μ ≤ zdTopEntropy X₀ := by
  classical
  refine le_of_tendsto_of_tendsto (tendsto_boxEntropy_div_zdMeasureEntropy hμ)
    (tendsto_log_zdLanguageCard_div_zdTopEntropy hX₀) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnd : (0 : ℝ) < (n ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
  refine div_le_div_of_nonneg_right ?_ hnd.le
  rw [setFamilyEntropy_boxPartition]
  let S : Finset (ergBox d n → A) :=
    Finset.univ.filter fun w ↦ w ∈ zdBoxPatterns X₀.carrier (ergBox d n)
  have hzero : ∀ w ∉ S, μ.real (boxCylinder (ergBox d n) w) = 0 := by
    intro w hw
    have hw' : w ∉ zdBoxPatterns X₀.carrier (ergBox d n) := by
      simpa [S] using hw
    have hsub : boxCylinder (ergBox d n) w ⊆ X₀.carrierᶜ := by
      intro x hx hxX₀
      exact hw' (mem_zdBoxPatterns.mpr ⟨x, hxX₀, hx⟩)
    rw [measureReal_def, measure_mono_null hsub hsupp, ENNReal.toReal_zero]
  have hsum_eq : ∑ w : ergBox d n → A, Real.negMulLog (μ.real (boxCylinder (ergBox d n) w)) =
      ∑ w ∈ S, Real.negMulLog (μ.real (boxCylinder (ergBox d n) w)) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro w _ hw
    rw [hzero w hw, Real.negMulLog_zero]
  have hsum_prob : ∑ w ∈ S, μ.real (boxCylinder (ergBox d n) w) = 1 := by
    rw [← sum_measureReal_boxCylinder μ (ergBox d n), ← Finset.sum_subset (Finset.subset_univ S)]
    intro w _ hw
    exact hzero w hw
  have hScard : S.card = zdLanguageCard X₀ n := by
    rw [zdLanguageCard_def, Nat.card_coe_set_eq]
    have : (S : Set (ergBox d n → A)) = zdBoxPatterns X₀.carrier (ergBox d n) := by
      ext w; simp [S]
    rw [← this, Set.ncard_coe_finset]
  have hSpos : (0 : ℝ) < S.card := by
    rw [hScard]
    exact_mod_cast Nat.pos_of_ne_zero (by have := one_le_zdLanguageCard hX₀ n; omega)
  rw [hsum_eq, ← hScard]
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹)
    (p := fun w ↦ μ.real (boxCylinder (ergBox d n) w))
    (fun _ _ ↦ inv_nonneg.mpr hSpos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hSpos.ne'])
    (fun w _ ↦ Set.mem_Ici.mpr (measureReal_nonneg (μ := μ)))
  have hrhs : Real.negMulLog ((S.card : ℝ)⁻¹) = (S.card : ℝ)⁻¹ * Real.log S.card := by
    simp [Real.negMulLog_def]
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum_prob, mul_one, hrhs] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hSpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hSpos.ne',
    one_mul] at hmul
  exact hmul

/-- Two-sided finite-partition entropy bound for a convex combination of probability measures. -/
private lemma setFamilyEntropy_convex_comb_bounds {X : Type*} [MeasurableSpace X]
    {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {P : Finset (Set X)} (hP : IsMeasurablePartition P) :
    t * setFamilyEntropy μ₁ P + (1 - t) * setFamilyEntropy μ₂ P ≤
      setFamilyEntropy (ENNReal.ofReal t • μ₁ + ENNReal.ofReal (1 - t) • μ₂) P ∧
    setFamilyEntropy (ENNReal.ofReal t • μ₁ + ENNReal.ofReal (1 - t) • μ₂) P ≤
      t * setFamilyEntropy μ₁ P + (1 - t) * setFamilyEntropy μ₂ P + Real.log 2 := by
  set μ : Measure X := ENNReal.ofReal t • μ₁ + ENNReal.ofReal (1 - t) • μ₂
  have hμ_real : ∀ s : Set X, μ.real s = t * μ₁.real s + (1 - t) * μ₂.real s := fun s ↦ by
    have h1 : ENNReal.ofReal t * μ₁ s ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₁ s)
    have h2 : ENNReal.ofReal (1 - t) * μ₂ s ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₂ s)
    simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
  constructor
  · rw [setFamilyEntropy_def, setFamilyEntropy_def, setFamilyEntropy_def, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [hμ_real A]
    have := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (measureReal_nonneg (μ := μ₁) (s := A)))
      (Set.mem_Ici.mpr (measureReal_nonneg (μ := μ₂) (s := A))) ht0 (sub_nonneg.mpr ht1) (by ring)
    simpa [smul_eq_mul] using this
  · have hstep : ∀ A ∈ P, Real.negMulLog (μ.real A) ≤
        t * Real.negMulLog (μ₁.real A) + (1 - t) * Real.negMulLog (μ₂.real A) +
          Real.negMulLog t * μ₁.real A + Real.negMulLog (1 - t) * μ₂.real A := fun A _ ↦ by
      rw [hμ_real A]
      set a := t * μ₁.real A
      set b := (1 - t) * μ₂.real A
      have ha : 0 ≤ a := mul_nonneg ht0 measureReal_nonneg
      have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr ht1) measureReal_nonneg
      have hlog_le : Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
        simp only [Real.negMulLog_def]
        by_cases ha0 : a = 0
        · simp [ha0]
        · by_cases hb0 : b = 0
          · simp [hb0]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            have h1 : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha_pos (by linarith)
            have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb_pos (by linarith)
            nlinarith
      calc
        Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := hlog_le
        _ = (t * Real.negMulLog (μ₁.real A) + Real.negMulLog t * μ₁.real A) +
            ((1 - t) * Real.negMulLog (μ₂.real A) + Real.negMulLog (1 - t) * μ₂.real A) := by
          rw [Real.negMulLog_mul, Real.negMulLog_mul]; ring
        _ = t * Real.negMulLog (μ₁.real A) + (1 - t) * Real.negMulLog (μ₂.real A) +
            Real.negMulLog t * μ₁.real A + Real.negMulLog (1 - t) * μ₂.real A := by ring
    have hbin : Real.negMulLog t + Real.negMulLog (1 - t) ≤ Real.log 2 := by
      have hj := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr ht0)
        (Set.mem_Ici.mpr (sub_nonneg.mpr ht1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (1 - t) = 1 / 2 := by
        simp [smul_eq_mul]; ring
      rw [hmid] at hj
      have hrhs : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
        simp [Real.negMulLog_def]
      simp only [smul_eq_mul, hrhs] at hj
      linarith
    calc
      setFamilyEntropy μ P ≤
          ∑ A ∈ P, (t * Real.negMulLog (μ₁.real A) + (1 - t) * Real.negMulLog (μ₂.real A) +
            Real.negMulLog t * μ₁.real A + Real.negMulLog (1 - t) * μ₂.real A) :=
        Finset.sum_le_sum hstep
      _ = t * setFamilyEntropy μ₁ P + (1 - t) * setFamilyEntropy μ₂ P +
          Real.negMulLog t * (∑ A ∈ P, μ₁.real A) +
          Real.negMulLog (1 - t) * (∑ A ∈ P, μ₂.real A) := by
        simp only [setFamilyEntropy_def, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = t * setFamilyEntropy μ₁ P + (1 - t) * setFamilyEntropy μ₂ P +
          (Real.negMulLog t + Real.negMulLog (1 - t)) := by
        rw [hP.sum_measureReal_eq_one μ₁, hP.sum_measureReal_eq_one μ₂]; ring
      _ ≤ t * setFamilyEntropy μ₁ P + (1 - t) * setFamilyEntropy μ₂ P + Real.log 2 := by
        linarith

/-- **Affinity of `zdMeasureEntropy`**: for `d ≥ 1` and `t ∈ [0, 1]`,
`h(t μ₁ + (1 - t) μ₂) = t h(μ₁) + (1 - t) h(μ₂)`. -/
theorem zdMeasureEntropy_convex_comb [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (hd : 0 < d)
    {μ₁ μ₂ : Measure ((Fin d → ℤ) → A)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : IsZdShiftInvariant μ₁) (hμ₂ : IsZdShiftInvariant μ₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    zdMeasureEntropy (ENNReal.ofReal t • μ₁ + ENNReal.ofReal (1 - t) • μ₂) =
      t * zdMeasureEntropy μ₁ + (1 - t) * zdMeasureEntropy μ₂ := by
  set μ : Measure ((Fin d → ℤ) → A) := ENNReal.ofReal t • μ₁ + ENNReal.ofReal (1 - t) • μ₂
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel,
      ENNReal.ofReal_one]
  have hμ : IsZdShiftInvariant μ := fun v ↦ by
    have hmeas : Measurable (shift (A := A) v) := (hμ₁ v).measurable
    refine ⟨hmeas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(hμ₁ v).measure_preimage hs.nullMeasurableSet,
      (hμ₂ v).measure_preimage hs.nullMeasurableSet]
  have h1 := (tendsto_boxEntropy_div_zdMeasureEntropy hμ₁).const_mul t
  have h2 := (tendsto_boxEntropy_div_zdMeasureEntropy hμ₂).const_mul (1 - t)
  have h12 := h1.add h2
  have hlog : Tendsto (fun n : ℕ ↦ Real.log 2 / (n ^ d : ℝ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d) atTop atTop :=
      (tendsto_pow_atTop (Nat.pos_iff_ne_zero.mp hd)).comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := Real.log 2)).div_atTop hpow
  have hupper : Tendsto (fun n : ℕ ↦
      t * (setFamilyEntropy μ₁ (boxPartition A d (ergBox d n)) / (n ^ d : ℝ)) +
        (1 - t) * (setFamilyEntropy μ₂ (boxPartition A d (ergBox d n)) / (n ^ d : ℝ)) +
        Real.log 2 / (n ^ d : ℝ)) atTop
      (𝓝 (t * zdMeasureEntropy μ₁ + (1 - t) * zdMeasureEntropy μ₂)) := by
    simpa using h12.add hlog
  have hμ_tend := tendsto_boxEntropy_div_zdMeasureEntropy hμ
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto hμ_tend hupper ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnd : (0 : ℝ) < (n ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hb := (setFamilyEntropy_convex_comb_bounds (μ₁ := μ₁) (μ₂ := μ₂) ht0 ht1
      (isMeasurablePartition_boxPartition (A := A) d (ergBox d n))).2
    have hdiv := div_le_div_of_nonneg_right hb hnd.le
    simpa [μ, add_div, mul_div_assoc] using hdiv
  · refine le_of_tendsto_of_tendsto h12 hμ_tend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnd : (0 : ℝ) < (n ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hb := (setFamilyEntropy_convex_comb_bounds (μ₁ := μ₁) (μ₂ := μ₂) ht0 ht1
      (isMeasurablePartition_boxPartition (A := A) d (ergBox d n))).1
    have hdiv := div_le_div_of_nonneg_right hb hnd.le
    simpa [μ, add_div, mul_div_assoc] using hdiv

end MeasureEntropy

/-! ### 5. Uniform Bernoulli Product Measure and Uniqueness of Full-Shift MME -/

section UniformBernoulli

/-- Uniform probability measure on a finite alphabet `A`. -/
def uniformAlphabetMeasure (A : Type*) [Fintype A] [MeasurableSpace A] : Measure A :=
  ((Fintype.card A : ℝ≥0∞)⁻¹) • Measure.count

/-- Definitional unfolding of `uniformAlphabetMeasure`. -/
lemma uniformAlphabetMeasure_def (A : Type*) [Fintype A] [MeasurableSpace A] :
    uniformAlphabetMeasure A = ((Fintype.card A : ℝ≥0∞)⁻¹) • Measure.count := by rfl

/-- `uniformAlphabetMeasure A` is a probability measure when `A` is nonempty. -/
instance instIsProbabilityMeasureUniformAlphabetMeasure (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] : IsProbabilityMeasure (uniformAlphabetMeasure A) := by
  refine ⟨?_⟩
  rw [uniformAlphabetMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  have hne : (Fintype.card A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

/-- Measure of a singleton under `uniformAlphabetMeasure A`. -/
@[simp]
lemma uniformAlphabetMeasure_singleton {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (a : A) :
    uniformAlphabetMeasure A {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  rw [uniformAlphabetMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one]

/-- The uniform Bernoulli product measure on the full shift `A^(ℤ^d)`. -/
def zdUniformMeasure (A : Type*) [Fintype A] [MeasurableSpace A] (d : ℕ) :
    Measure ((Fin d → ℤ) → A) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ uniformAlphabetMeasure A

/-- Definitional unfolding of `zdUniformMeasure`. -/
lemma zdUniformMeasure_def (A : Type*) [Fintype A] [MeasurableSpace A] (d : ℕ) :
    zdUniformMeasure A d = Measure.infinitePi fun _ : Fin d → ℤ ↦ uniformAlphabetMeasure A := by
  rfl

/-- `zdUniformMeasure A d` is a probability measure. -/
instance instIsProbabilityMeasureZdUniformMeasure (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] (d : ℕ) : IsProbabilityMeasure (zdUniformMeasure A d) := by
  rw [zdUniformMeasure_def]
  infer_instance

/-- Measure of a box cylinder under `zdUniformMeasure A d`. -/
@[simp]
lemma zdUniformMeasure_boxCylinder (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (d : ℕ) (Λ : Finset (Fin d → ℤ)) (w : Λ → A) :
    zdUniformMeasure A d (boxCylinder Λ w) = ((Fintype.card A : ℝ≥0∞)⁻¹) ^ Λ.card := by
  rw [zdUniformMeasure_def, boxCylinder_eq_set_pi, Measure.infinitePi_pi]
  · have hprod :
        ∏ i ∈ Λ, uniformAlphabetMeasure A (if h : i ∈ Λ then {w ⟨i, h⟩} else Set.univ) =
        ∏ _i ∈ Λ, (Fintype.card A : ℝ≥0∞)⁻¹ :=
      Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rw [hprod, Finset.prod_const]
  · intro _ _; exact MeasurableSet.of_discrete

/-- `zdUniformMeasure A d` is `ℤ^d`-shift-invariant. -/
theorem isZdShiftInvariant_zdUniformMeasure (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] (d : ℕ) :
    IsZdShiftInvariant (zdUniformMeasure A d) := by
  intro v
  have hmeas : Measurable (shift (A := A) v) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (v + k)
  refine ⟨hmeas, ?_⟩
  refine ext_of_generate_finite
    (MeasureTheory.measurableCylinders fun _ : Fin d → ℤ ↦ A) ?_ ?_ ?_ ?_
  · exact (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : Fin d → ℤ ↦ A)).symm
  · exact MeasureTheory.isPiSystem_measurableCylinders
  · intro s hs
    obtain ⟨Λ, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders _).mp hs
    have hcyl_meas :
        MeasurableSet (MeasureTheory.cylinder (α := fun _ : Fin d → ℤ ↦ A) Λ S) := by
      rw [MeasureTheory.cylinder]
      exact hS.preimage (Measurable.of_eval fun j ↦ measurable_pi_apply j.val)
    rw [Measure.map_apply hmeas hcyl_meas]
    have hpre : shift v ⁻¹' MeasureTheory.cylinder Λ S =
        MeasureTheory.cylinder (Λ.image (· + v))
          ((fun (f : Λ.image (· + v) → A) (j : Λ) ↦
            f ⟨j.val + v, Finset.mem_image_of_mem (· + v) j.property⟩) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, MeasureTheory.mem_cylinder]
      have hfn : Λ.restrict (shift v x) =
          fun j ↦ (Λ.image (· + v)).restrict x
            ⟨j.val + v, Finset.mem_image_of_mem (· + v) j.property⟩ := by
        ext j; simp [Finset.restrict, shift_apply, add_comm]
      rw [hfn]
    have hS' : MeasurableSet ((fun (f : Λ.image (· + v) → A) (j : Λ) ↦
        f ⟨j.val + v, Finset.mem_image_of_mem (· + v) j.property⟩) ⁻¹' S) :=
      hS.preimage (Measurable.of_eval fun j ↦ measurable_pi_apply _)
    rw [hpre, zdUniformMeasure_def,
      Measure.infinitePi_cylinder (fun _ ↦ uniformAlphabetMeasure A) hS',
      Measure.infinitePi_cylinder (fun _ ↦ uniformAlphabetMeasure A) hS]
    let idx : Λ ≃ Λ.image (· + v) :=
      { toFun := fun j ↦ ⟨j.val + v, Finset.mem_image_of_mem (· + v) j.property⟩
        invFun := fun k ↦ ⟨k.val - v, by
          obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.property
          have : k.val - v = j := by rw [← hjk, add_sub_cancel_right]
          rwa [this]⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun k ↦ by ext; simp }
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Λ ↦ uniformAlphabetMeasure A) idx.symm
    have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Λ ↦ A) idx.symm) =
        fun (f : Λ.image (· + v) → A) (j : Λ) ↦
          f ⟨j.val + v, Finset.mem_image_of_mem (· + v) j.property⟩ := by
      ext f j
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, idx]
    rw [← hfun]
    exact hmp.measure_preimage hS.nullMeasurableSet
  · simp [Measure.map_apply hmeas MeasurableSet.univ]

/-- Measure-theoretic entropy of `zdUniformMeasure A d` equals `log |A|`. -/
theorem zdMeasureEntropy_zdUniformMeasure (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (d : ℕ) :
    zdMeasureEntropy (zdUniformMeasure A d) = Real.log (Fintype.card A) := by
  have hbox : ∀ n ≥ 1, setFamilyEntropy (zdUniformMeasure A d) (boxPartition A d (ergBox d n)) /
      (n ^ d : ℝ) = Real.log (Fintype.card A) := by
    intro n hn
    rw [setFamilyEntropy_boxPartition]
    have hterm : ∀ w : ergBox d n → A,
        Real.negMulLog ((zdUniformMeasure A d).real (boxCylinder (ergBox d n) w)) =
          ((Fintype.card A : ℝ) ^ (n ^ d))⁻¹ * ((n ^ d : ℝ) * Real.log (Fintype.card A)) := by
      intro w
      rw [measureReal_def, zdUniformMeasure_boxCylinder, card_ergBox, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow, Real.negMulLog_def]
      dsimp only
      rw [Real.log_inv, Real.log_pow, Nat.cast_pow]
      ring
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      card_ergBox, nsmul_eq_mul, Nat.cast_pow]
    have hA : ((Fintype.card A : ℝ) ^ (n ^ d)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hn_ne : (n ^ d : ℝ) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    field_simp [hA, hn_ne]
  rw [zdMeasureEntropy_def]
  have hset : (fun n : ℕ ↦ setFamilyEntropy (zdUniformMeasure A d)
      (boxPartition A d (ergBox d n)) / (n ^ d : ℝ)) '' Set.Ici 1 =
      {Real.log (Fintype.card A)} := by
    ext r
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn, h⟩ ↦ h ▸ hbox n hn, fun hr ↦ ⟨1, le_rfl, hr ▸ hbox 1 le_rfl⟩⟩
  rw [hset, csInf_singleton]

/-- Strict concavity equality case for `Real.negMulLog`: if `∑ p_i = 1` and
`∑ negMulLog p_i = log n`, then `p_i = 1 / n` for all `i`. -/
private lemma eq_inv_card_of_sum_negMulLog_eq_log {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hent : ∑ i, Real.negMulLog (p i) = Real.log (Fintype.card ι)) :
    ∀ i, p i = (Fintype.card ι : ℝ)⁻¹ := by
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i, p i * Real.log (p i * Fintype.card ι) ≥ p i - (Fintype.card ι : ℝ)⁻¹ := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
      have hx : 0 < (p i * Fintype.card ι)⁻¹ := inv_pos.mpr (mul_pos hpi_pos hc)
      have hlog := Real.log_le_sub_one_of_pos hx
      rw [Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpi_pos.le
      have hsimp : p i * ((p i * Fintype.card ι)⁻¹ - 1) = (Fintype.card ι : ℝ)⁻¹ - p i := by
        field_simp [hpi_pos.ne', hc.ne']
      rw [hsimp] at hmul
      linarith
  have hsum_zero : ∑ i, (p i * Real.log (p i * Fintype.card ι) -
      (p i - (Fintype.card ι : ℝ)⁻¹)) = 0 := by
    have hsplit : ∑ i, p i * Real.log (p i * Fintype.card ι) = 0 := by
      have h1 : ∀ i, p i * Real.log (p i * Fintype.card ι) =
          -Real.negMulLog (p i) + p i * Real.log (Fintype.card ι) := by
        intro i
        by_cases hpi : p i = 0
        · simp [hpi]
        · rw [Real.log_mul hpi hc.ne', Real.negMulLog_def]; dsimp only; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum,
        one_mul, hent]
      ring
    rw [Finset.sum_sub_distrib, hsplit, Finset.sum_sub_distrib, hsum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (hterm i)).mp hsum_zero
  intro i
  have heq : p i * Real.log (p i * Fintype.card ι) = p i - (Fintype.card ι : ℝ)⁻¹ :=
    sub_eq_zero.mp (hall i (Finset.mem_univ i))
  by_cases hpi : p i = 0
  · simp [hpi] at heq
  · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
    have hlog_eq : Real.log ((p i * Fintype.card ι)⁻¹) = (p i * Fintype.card ι)⁻¹ - 1 := by
      rw [Real.log_inv]
      have h1 : -(p i * Real.log (p i * Fintype.card ι)) = (Fintype.card ι : ℝ)⁻¹ - p i := by
        linarith
      have h2 := congrArg (· / p i) h1
      have h3 : -(p i * Real.log (p i * Fintype.card ι)) / p i =
          -Real.log (p i * Fintype.card ι) := by field_simp [hpi_pos.ne']
      have h4 : ((Fintype.card ι : ℝ)⁻¹ - p i) / p i = (p i * Fintype.card ι)⁻¹ - 1 := by
        field_simp [hpi_pos.ne', hc.ne']
      rw [h3, h4] at h2
      exact h2
    have hinv_eq : (p i * Fintype.card ι)⁻¹ = 1 := by
      by_contra hne
      have hpos_x : 0 < (p i * Fintype.card ι)⁻¹ := inv_pos.mpr (mul_pos hpi_pos hc)
      have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
      rw [← hlog_eq, Real.exp_log hpos_x] at hlt
      linarith
    have hmul1 : p i * Fintype.card ι = 1 := inv_eq_one.mp hinv_eq
    exact eq_inv_of_mul_eq_one_left hmul1

/-- **Uniqueness of the measure of maximal entropy on the full shift**: if a `ℤ^d`-shift-invariant
probability measure `μ` satisfies `zdMeasureEntropy μ = log |A|`, then `μ = zdUniformMeasure A d`.
-/
theorem eq_zdUniformMeasure_of_zdMeasureEntropy_eq_log_card {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {d : ℕ}
    {μ : Measure ((Fin d → ℤ) → A)} [IsProbabilityMeasure μ]
    (hμ : IsZdShiftInvariant μ) (hent : zdMeasureEntropy μ = Real.log (Fintype.card A)) :
    μ = zdUniformMeasure A d := by
  classical
  have hbox_eq : ∀ n ≥ 1, ∀ w : ergBox d n → A,
      μ (boxCylinder (ergBox d n) w) = zdUniformMeasure A d (boxCylinder (ergBox d n) w) := by
    intro n hn
    have hnd : (0 : ℝ) < (n ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hge : Real.log (Fintype.card A) * (n ^ d : ℝ) ≤
        setFamilyEntropy μ (boxPartition A d (ergBox d n)) := by
      have h1 := zdMeasureEntropy_le_div μ hn
      rw [hent, le_div_iff₀ hnd] at h1
      exact h1
    have hle : setFamilyEntropy μ (boxPartition A d (ergBox d n)) ≤
        Real.log (Fintype.card A) * (n ^ d : ℝ) := by
      have h1 := setFamilyEntropy_le_log_card μ (isMeasurablePartition_boxPartition d (ergBox d n))
      rw [card_boxPartition, card_ergBox, Nat.cast_pow, Real.log_pow, Nat.cast_pow] at h1
      linarith
    have heq_ent : ∑ w : ergBox d n → A, Real.negMulLog (μ.real (boxCylinder (ergBox d n) w)) =
        Real.log (Fintype.card (ergBox d n → A)) := by
      rw [← setFamilyEntropy_boxPartition, le_antisymm hle hge, Fintype.card_fun, Fintype.card_coe,
        card_ergBox, Nat.cast_pow, Real.log_pow, Nat.cast_pow, mul_comm]
    have hsum1 : ∑ w : ergBox d n → A, μ.real (boxCylinder (ergBox d n) w) = 1 :=
      sum_measureReal_boxCylinder μ (ergBox d n)
    have hval := eq_inv_card_of_sum_negMulLog_eq_log
      (fun _ ↦ measureReal_nonneg) hsum1 heq_ent
    intro w
    have hr := hval w
    rw [Fintype.card_fun, Fintype.card_coe, card_ergBox, Nat.cast_pow, ← inv_pow] at hr
    rw [zdUniformMeasure_boxCylinder, card_ergBox]
    have hfin : μ (boxCylinder (ergBox d n) w) ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hr, ENNReal.ofReal_pow (inv_nonneg.mpr
      (Nat.cast_nonneg _)), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast]
  have hcyl_eq : ∀ (Λ : Finset (Fin d → ℤ)) (w : Λ → A),
      μ (boxCylinder Λ w) = zdUniformMeasure A d (boxCylinder Λ w) := by
    intro Λ w
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ v ∈ Λ, v ∈ statBox d M := by
      by_cases hΛ : Λ.Nonempty
      · refine ⟨Λ.sup fun v ↦ Finset.univ.sup fun i : Fin d ↦ (v i).natAbs, fun v hv ↦
          mem_statBox_iff_abs_le.mpr fun i ↦ ?_⟩
        have h1 : (v i).natAbs ≤ Λ.sup fun v ↦ Finset.univ.sup fun j : Fin d ↦ (v j).natAbs :=
          le_trans (Finset.le_sup (f := fun j : Fin d ↦ (v j).natAbs) (Finset.mem_univ i))
            (Finset.le_sup (f := fun v ↦ Finset.univ.sup fun j : Fin d ↦ (v j).natAbs) hv)
        have h2 : |v i| = ((v i).natAbs : ℤ) := Int.abs_eq_natAbs (v i)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hΛ
        exact ⟨0, fun v hv ↦ absurd (hΛ ▸ hv) (Finset.notMem_empty _)⟩
    set shiftV : Fin d → ℤ := fun _ ↦ (M : ℤ)
    set n : ℕ := 2 * M + 1
    have hn1 : 1 ≤ n := by omega
    let Λ' : Finset (Fin d → ℤ) := Λ.image (· + shiftV)
    have hΛ'sub : Λ' ⊆ ergBox d n := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      rw [mem_ergBox]
      intro i
      have := (mem_statBox.mp (hM v hv)) i
      simp only [Pi.add_apply, shiftV, n]; omega
    let w' : Λ' → A := fun u ↦ w ⟨u.val - shiftV, by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp u.property
      have : u.val - shiftV = v := by rw [← hvu, add_sub_cancel_right]
      rwa [this]⟩
    have hpre : shift (-shiftV) ⁻¹' boxCylinder Λ' w' = boxCylinder Λ w := by
      ext x
      simp only [Set.mem_preimage, mem_boxCylinder, shift_apply, w']
      constructor
      · intro h ⟨v, hv⟩
        have h1 := h ⟨v + shiftV, Finset.mem_image_of_mem _ hv⟩
        have hadd : -shiftV + (v + shiftV) = v := by abel
        have hsub : v + shiftV - shiftV = v := add_sub_cancel_right v shiftV
        simpa only [hadd, hsub] using h1
      · intro h ⟨u, hu⟩
        have hsub : -shiftV + u = u - shiftV := by abel
        rw [hsub]
        exact h ⟨u - shiftV, by
          obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu
          rwa [← hvu, add_sub_cancel_right]⟩
    have hshift_eq : ∀ ν : Measure ((Fin d → ℤ) → A), IsZdShiftInvariant ν →
        ν (boxCylinder Λ w) = ν (boxCylinder Λ' w') := fun ν hν ↦ by
      rw [← hpre,
        (hν (-shiftV)).measure_preimage (measurableSet_boxCylinder Λ' w').nullMeasurableSet]
    rw [hshift_eq μ hμ, hshift_eq (zdUniformMeasure A d) (isZdShiftInvariant_zdUniformMeasure A d)]
    let extSet : Finset (ergBox d n → A) :=
      Finset.univ.filter fun u ↦ ∀ j : Λ', u ⟨j.val, hΛ'sub j.property⟩ = w' j
    have hdecomp : boxCylinder Λ' w' = ⋃ u ∈ extSet, boxCylinder (ergBox d n) u := by
      ext x
      simp only [mem_boxCylinder, Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ,
        true_and, extSet]
      exact ⟨fun hx ↦ ⟨fun j ↦ x j.val, fun j ↦ hx j, fun _ ↦ rfl⟩,
        fun ⟨u, hu, hxu⟩ j ↦ (hxu ⟨j.val, hΛ'sub j.property⟩).trans (hu j)⟩
    have hdisj : (extSet : Set (ergBox d n → A)).PairwiseDisjoint (boxCylinder (ergBox d n)) :=
      fun _ _ _ _ hne ↦ disjoint_boxCylinder hne
    rw [hdecomp, measure_biUnion_finset hdisj (fun u _ ↦ measurableSet_boxCylinder _ u),
      measure_biUnion_finset hdisj (fun u _ ↦ measurableSet_boxCylinder _ u)]
    exact Finset.sum_congr rfl fun u _ ↦ hbox_eq n hn1 u
  refine ext_of_generate_finite
    (MeasureTheory.measurableCylinders fun _ : Fin d → ℤ ↦ A)
    (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : Fin d → ℤ ↦ A)).symm
    MeasureTheory.isPiSystem_measurableCylinders ?_ (by simp)
  intro s hs
  obtain ⟨Λ, S, -, rfl⟩ := (MeasureTheory.mem_measurableCylinders _).mp hs
  let Sf : Finset (Λ → A) := Finset.univ.filter (· ∈ S)
  have hdecomp : MeasureTheory.cylinder Λ S = ⋃ w ∈ Sf, boxCylinder Λ w := by
    ext x
    simp only [MeasureTheory.mem_cylinder, Set.mem_iUnion, exists_prop, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_boxCylinder, Sf]
    exact ⟨fun hx ↦ ⟨fun j ↦ x j.val, hx, fun _ ↦ rfl⟩,
      fun ⟨w, hw, hxw⟩ ↦ by convert hw; ext j; exact hxw j⟩
  have hdisj : (Sf : Set (Λ → A)).PairwiseDisjoint (boxCylinder Λ) :=
    fun _ _ _ _ hne ↦ disjoint_boxCylinder hne
  rw [hdecomp, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_boxCylinder Λ w),
    measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_boxCylinder Λ w)]
  exact Finset.sum_congr rfl fun w _ ↦ hcyl_eq Λ w

end UniformBernoulli

end SymbolicDynamics.FullShift
