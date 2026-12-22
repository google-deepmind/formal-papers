module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Shifted Dyadic Grids, Universal Dyadic Maximal Bounds, and Moen's Sharp $A_2$ Sparse Bound

This module develops the dyadic and sparse-operator infrastructure needed for the Lerner–Moen
proof of Hytönen's sharp $A_2$ theorem:

1. The $3^d$ **shifted dyadic cube grids** $\mathcal{D}^\omega$ on `ι → ℝ` (`ω : ι → Fin 3`),
   with nesting, pairwise disjointness, maximal disjoint subfamilies, $5$-dilates (`fiveCube`),
   an expanding nested sequence of cubes exhausting `ι → ℝ` (`expandingCube`), and the
   **three-lattice covering theorem** (`exists_shiftedDyadicCube_superset_fiveCube`).
2. **Lebesgue differentiation** (`ae_tendsto_setLAverage_shiftedDyadicCube`) and
   **Calderón–Zygmund stopping cubes** (`shiftedCZCubes`) along any shifted dyadic grid.
3. The **universal shifted dyadic maximal operator** (`shiftedDyadicMaximal`), proving weak
   type `(1, 1)` with constant `1` and strong type `(p, p)` (`1 < p < ∞`) for an **arbitrary**
   measure `μ` on `ι → ℝ` without any doubling or local finiteness hypothesis.
4. **Moen's sharp $A_2$ sparse operator bound** (`lintegral_sq_sparseOp_rpow_le`): for any
   countable sparse family $\mathcal{S} \subseteq \mathcal{D}^\omega$ with sparsity constant $M_s$
   and any weight $w$ with dyadic $A_2$ characteristic at most $K_w$,
   `‖𝒜_𝒮 h‖_{L²(w)} ≤ 8 * M_s * K_w * ‖h‖_{L²(w)}`.

## Main declarations

* `MeasureTheory.shiftedSign`, `MeasureTheory.shiftedDyadicIndex`,
  `MeasureTheory.shiftedDyadicCube`, `MeasureTheory.shiftedCenter`, `MeasureTheory.fiveCube`,
  `MeasureTheory.expandingCube`: shifted dyadic grids, $5$-dilates, and expanding cubes.
* `MeasureTheory.exists_shiftedDyadicCube_superset_pi_Icc`,
  `MeasureTheory.exists_shiftedDyadicCube_superset_fiveCube`: three-lattice covering theorem.
* `MeasureTheory.ae_tendsto_setLAverage_shiftedDyadicCube`, `MeasureTheory.shiftedCZCubes`:
  Lebesgue differentiation and Calderón–Zygmund cubes along shifted dyadic grids.
* `MeasureTheory.shiftedDyadicMaximalTrunc`, `MeasureTheory.shiftedDyadicMaximal`,
  `MeasureTheory.mul_measure_lt_shiftedDyadicMaximalTrunc_le`,
  `MeasureTheory.lintegral_rpow_shiftedDyadicMaximal_le`: universal measure-free dyadic maximal
  bounds.
* `MeasureTheory.sparseOpFinset`, `MeasureTheory.sparseOp`,
  `MeasureTheory.lintegral_sq_sparseOp_rpow_le`: Moen's linear-$[w]_{A_2}$ sparse operator bound.

## References

* K. Moen, *Sharp weighted bounds without testing or extrapolation*, Arch. Math. **99** (2012),
  457–466.
* A. K. Lerner, *On pointwise estimates involving sparse operators*, New York J. Math. **22**
  (2016), 341–349.
-/

@[expose] public section

namespace MeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Shifted Dyadic Cubes -/

section ShiftedDyadic

variable {ι : Type*}

/-- Alternating sign `(-1)^k` on `ℤ`, used to make shifted dyadic grids nested across levels. -/
def shiftedSign (k : ℤ) : ℤ :=
  if Even k then 1 else -1

@[simp]
theorem shiftedSign_add_one (k : ℤ) : shiftedSign (k + 1) = -shiftedSign k := by
  simp only [shiftedSign]
  by_cases hk : Even k
  · have hodd : ¬ Even (k + 1) := by
      rw [Int.not_even_iff_odd]
      exact hk.add_one
    simp [hk, hodd]
  · have heven : Even (k + 1) := (Int.not_even_iff_odd.mp hk).add_one
    simp [hk, heven]

theorem shiftedSign_eq_one_or_neg_one (k : ℤ) : shiftedSign k = 1 ∨ shiftedSign k = -1 := by
  simp only [shiftedSign]
  split_ifs <;> simp

/-- The position of the shifted dyadic cube of level `k` and shift `ω : ι → Fin 3` containing `x`.
-/
noncomputable def shiftedDyadicIndex (ω : ι → Fin 3) (k : ℤ) (x : ι → ℝ) : ι → ℤ :=
  fun i => ⌊x i / 2 ^ k - (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3⌋

@[simp]
theorem shiftedDyadicIndex_apply (ω : ι → Fin 3) (k : ℤ) (x : ι → ℝ) (i : ι) :
    shiftedDyadicIndex ω k x i = ⌊x i / 2 ^ k - (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3⌋ :=
  rfl

/-- The shifted dyadic cube `Q^ω(k, m)` of level `k` and index `m` in the grid `𝒟^ω`. -/
def shiftedDyadicCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) : Set (ι → ℝ) :=
  {x | shiftedDyadicIndex ω k x = m}

variable {ω : ι → Fin 3} {j k : ℤ} {m m' : ι → ℤ} {x y : ι → ℝ}

@[simp]
theorem mem_shiftedDyadicCube : x ∈ shiftedDyadicCube ω k m ↔ shiftedDyadicIndex ω k x = m :=
  Iff.rfl

theorem mem_shiftedDyadicCube_index (ω : ι → Fin 3) (k : ℤ) (x : ι → ℝ) :
    x ∈ shiftedDyadicCube ω k (shiftedDyadicIndex ω k x) :=
  rfl

theorem shiftedDyadicCube_eq_pi (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube ω k m =
      univ.pi fun i =>
        Ico (((m i : ℝ) + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k)
          (((m i : ℝ) + 1 + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  ext x
  simp only [mem_shiftedDyadicCube, funext_iff, shiftedDyadicIndex_apply, Int.floor_eq_iff,
    mem_univ_pi, mem_Ico]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2'⟩
    constructor
    · rw [← le_div_iff₀ h2]; linarith
    · rw [← div_lt_iff₀ h2]; linarith
  · rintro ⟨h1, h2'⟩
    rw [← le_div_iff₀ h2] at h1
    rw [← div_lt_iff₀ h2] at h2'
    constructor <;> linarith

theorem measurableSet_shiftedDyadicCube [Countable ι] (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    MeasurableSet (shiftedDyadicCube ω k m) := by
  rw [shiftedDyadicCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- Parent-cube index transition in the shifted dyadic grid `𝒟^ω`. -/
theorem shiftedDyadicIndex_add_one (ω : ι → Fin 3) (k : ℤ) (x : ι → ℝ) :
    shiftedDyadicIndex ω (k + 1) x =
      fun i => (shiftedDyadicIndex ω k x i + shiftedSign k * ((ω i).val : ℤ)) / 2 := by
  ext i
  rw [shiftedDyadicIndex_apply, shiftedDyadicIndex_apply, shiftedSign_add_one,
    zpow_add_one₀ two_ne_zero]
  set u : ℝ := x i / 2 ^ k - (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3
  set c : ℤ := shiftedSign k * ((ω i).val : ℤ)
  have hrew :
      x i / (2 ^ k * 2) - ((-shiftedSign k : ℤ) : ℝ) * ((ω i).val : ℝ) / 3 =
        (u + (c : ℝ)) / ((2 : ℕ) : ℝ) := by
    simp only [u, c, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    ring
  rw [hrew, Int.floor_div_natCast, Int.floor_add_intCast]
  rfl

theorem shiftedDyadicIndex_eq_of_le (hjk : j ≤ k)
    (h : shiftedDyadicIndex ω j x = shiftedDyadicIndex ω j y) :
    shiftedDyadicIndex ω k x = shiftedDyadicIndex ω k y := by
  induction k, hjk using Int.leInduction with
  | base => exact h
  | succ k _ ih => rw [shiftedDyadicIndex_add_one, shiftedDyadicIndex_add_one, ih]

theorem shiftedDyadicCube_subset_shiftedDyadicCube (hjk : j ≤ k)
    (hx : x ∈ shiftedDyadicCube ω j m) :
    shiftedDyadicCube ω j m ⊆ shiftedDyadicCube ω k (shiftedDyadicIndex ω k x) :=
  fun _ hy => shiftedDyadicIndex_eq_of_le hjk (hy.trans hx.symm)

theorem shiftedDyadicCube_nonempty (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    (shiftedDyadicCube ω k m).Nonempty := by
  refine ⟨fun i => ((m i : ℝ) + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k, ?_⟩
  rw [shiftedDyadicCube_eq_pi]
  intro i _
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  exact ⟨le_rfl, by nlinarith⟩

@[simp]
theorem disjoint_shiftedDyadicCube :
    Disjoint (shiftedDyadicCube ω k m) (shiftedDyadicCube ω k m') ↔ m ≠ m' := by
  refine ⟨fun h hm => ?_, fun h => Set.disjoint_left.2 fun _ hx hx' => h (hx.symm.trans hx')⟩
  subst hm
  exact (shiftedDyadicCube_nonempty ω k m).ne_empty (disjoint_self.1 h)

theorem shiftedDyadicCube_subset_or_disjoint (hjk : j ≤ k) (m m' : ι → ℤ) :
    shiftedDyadicCube ω j m ⊆ shiftedDyadicCube ω k m' ∨
      Disjoint (shiftedDyadicCube ω j m) (shiftedDyadicCube ω k m') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨x, hxj, hxk⟩
  rw [← mem_shiftedDyadicCube.1 hxk]
  exact shiftedDyadicCube_subset_shiftedDyadicCube hjk hxj

/-- **Maximal shifted dyadic cubes.** In any level-bounded family `T` of shifted dyadic cubes,
the inclusion-maximal cubes form a pairwise disjoint subfamily `T'` covering every cube in `T`. -/
theorem exists_subset_pairwiseDisjoint_forall_shiftedDyadicCube_subset
    {T : Set (ℤ × (ι → ℤ))} {N : ℤ} (hT : ∀ p ∈ T, p.1 ≤ N) :
    ∃ T' ⊆ T, T'.PairwiseDisjoint (fun p => shiftedDyadicCube ω p.1 p.2) ∧
      ∀ p ∈ T, ∃ p' ∈ T', shiftedDyadicCube ω p.1 p.2 ⊆ shiftedDyadicCube ω p'.1 p'.2 := by
  refine ⟨{p ∈ T | ∀ p' ∈ T, shiftedDyadicCube ω p.1 p.2 ⊆ shiftedDyadicCube ω p'.1 p'.2 →
      p'.1 ≤ p.1}, sep_subset _ _, ?_, fun p hp => ?_⟩
  · have key : ∀ p ∈ {p ∈ T | ∀ p' ∈ T,
        shiftedDyadicCube ω p.1 p.2 ⊆ shiftedDyadicCube ω p'.1 p'.2 → p'.1 ≤ p.1},
        ∀ p' ∈ T, p.1 ≤ p'.1 → p ≠ p' →
        Disjoint (shiftedDyadicCube ω p.1 p.2) (shiftedDyadicCube ω p'.1 p'.2) := by
      intro p hp p' hp' hle hne
      refine (shiftedDyadicCube_subset_or_disjoint hle p.2 p'.2).resolve_left fun hsub => hne ?_
      have heq : p.1 = p'.1 := le_antisymm hle (hp.2 p' hp' hsub)
      rw [← heq] at hsub
      exact Prod.ext heq (not_not.1 fun h =>
        (shiftedDyadicCube_nonempty ω _ _).ne_empty
          ((disjoint_shiftedDyadicCube.2 h).eq_bot_of_le hsub))
    intro p hp p' hp' hne
    rcases le_total p.1 p'.1 with h | h
    · exact key p hp p' hp'.1 h hne
    · exact (key p' hp' p hp.1 h hne.symm).symm
  · obtain ⟨j₀, ⟨p₀, hp₀T, rfl, hp₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun j => ∃ p' ∈ T, p'.1 = j ∧
        shiftedDyadicCube ω p.1 p.2 ⊆ shiftedDyadicCube ω p'.1 p'.2)
      ⟨N, fun j ⟨p', hp', hpj, _⟩ => hpj ▸ hT p' hp'⟩ ⟨p.1, p, hp, rfl, subset_rfl⟩
    exact ⟨p₀, ⟨hp₀T, fun p' hp' hsub => hmax _ ⟨p', hp', rfl, hp₀.trans hsub⟩⟩, hp₀⟩

/-- The geometric center of the shifted dyadic cube `Q^ω(k, m)`. -/
noncomputable def shiftedCenter (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) : ι → ℝ :=
  fun i => ((m i : ℝ) + 2⁻¹ + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k

theorem shiftedCenter_def (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedCenter ω k m =
      fun i => ((m i : ℝ) + 2⁻¹ + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k := rfl

theorem shiftedCenter_mem_shiftedDyadicCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedCenter ω k m ∈ shiftedDyadicCube ω k m := by
  rw [shiftedDyadicCube_eq_pi]
  intro i _
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  simp only [shiftedCenter, mem_Ico]
  constructor <;> nlinarith

/-- The canonical shifted grid `ω₀ = fun _ => 1`, whose cubes containing `0` expand to fill all of
`ι → ℝ`. -/
noncomputable def expandingCube (K : ℕ) : Set (ι → ℝ) :=
  shiftedDyadicCube (fun _ => (1 : Fin 3)) K (shiftedDyadicIndex (fun _ => (1 : Fin 3)) K 0)

theorem expandingCube_def (K : ℕ) :
    expandingCube (ι := ι) K =
      shiftedDyadicCube (fun _ => (1 : Fin 3)) K (shiftedDyadicIndex (fun _ => (1 : Fin 3)) K 0) :=
  rfl

theorem expandingCube_mono : Monotone (expandingCube (ι := ι)) := by
  intro j k hjk
  exact shiftedDyadicCube_subset_shiftedDyadicCube (Int.ofNat_le.mpr hjk)
    (mem_shiftedDyadicCube_index _ _ 0)

theorem mem_expandingCube_of_abs_lt {K : ℕ} {x : ι → ℝ}
    (hx : ∀ i, |x i| < (2 : ℝ) ^ (K : ℤ) / 3) : x ∈ expandingCube K := by
  rw [expandingCube, shiftedDyadicCube_eq_pi]
  intro i _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (K : ℤ) := zpow_pos two_pos K
  have hxi' := abs_lt.mp (hx i)
  simp only [shiftedDyadicIndex_apply, Pi.zero_apply, zero_div, zero_sub, Fin.val_one,
    Nat.cast_one, mul_one, mem_Ico]
  rcases shiftedSign_eq_one_or_neg_one (K : ℤ) with hs | hs
  · rw [hs]
    have hfl : ⌊-(((1 : ℤ) : ℝ) / 3)⌋ = -1 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [hfl]
    push_cast
    constructor <;> linarith
  · rw [hs]
    have hfl : ⌊-(((-1 : ℤ) : ℝ) / 3)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [hfl]
    push_cast
    constructor <;> linarith

theorem iUnion_expandingCube [Finite ι] : ⋃ K : ℕ, expandingCube (ι := ι) K = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => |x i|).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * max M 0)
  refine ⟨K, mem_expandingCube_of_abs_lt fun i => ?_⟩
  have hxi : |x i| ≤ M := hM ⟨i, rfl⟩
  have h2K : (K : ℝ) < (2 : ℝ) ^ (K : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self
  linarith [le_max_left M 0, le_max_right M 0]

/-- One-dimensional three-lattice covering lemma: any closed interval of length `< 2^k / 3`
lies inside a shifted dyadic interval of level `k` for one of the three shifts `s : Fin 3`. -/
private lemma exists_shift_Icc_subset_Ico_1d (k : ℤ) {a b : ℝ} (hab : a ≤ b)
    (hdiff : b - a < 2 ^ k / 3) :
    ∃ (s : Fin 3) (m : ℤ),
      Icc a b ⊆
        Ico (((m : ℝ) + (shiftedSign k : ℝ) * (s.val : ℝ) / 3) * 2 ^ k)
          (((m : ℝ) + 1 + (shiftedSign k : ℝ) * (s.val : ℝ) / 3) * 2 ^ k) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set u : ℝ := a / 2 ^ k
  set v : ℝ := b / 2 ^ k
  have hvu : v - u < 1 / 3 := by
    have hsub : v - u = (b - a) / 2 ^ k := by simp only [u, v]; ring
    rw [hsub, div_lt_iff₀ h2]
    linarith
  set n : ℤ := ⌊3 * u⌋
  have hn_le : (n : ℝ) ≤ 3 * u := Int.floor_le (3 * u)
  have hn_lt : 3 * u < (n : ℝ) + 1 := Int.lt_floor_add_one (3 * u)
  have hv_lt : 3 * v < (n : ℝ) + 2 := by linarith
  set q : ℤ := n / 3
  set r : ℤ := n % 3
  have hnr : n = 3 * q + r := (Int.mul_ediv_add_emod n 3).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by norm_num)
  have hr3 : r < 3 := Int.emod_lt_of_pos n (by norm_num)
  have finish : ∀ (s : Fin 3) (m : ℤ),
      (m : ℝ) + (shiftedSign k : ℝ) * (s.val : ℝ) / 3 = (n : ℝ) / 3 →
      Icc a b ⊆
        Ico (((m : ℝ) + (shiftedSign k : ℝ) * (s.val : ℝ) / 3) * 2 ^ k)
          (((m : ℝ) + 1 + (shiftedSign k : ℝ) * (s.val : ℝ) / 3) * 2 ^ k) := by
    intro s m hm x hx
    rw [hm]
    have hx_lo : ((n : ℝ) / 3) * 2 ^ k ≤ x := by
      have ha_eq : a = u * 2 ^ k := (div_mul_cancel₀ a h2.ne').symm
      nlinarith [hx.1]
    have hx_hi : x < ((m : ℝ) + 1 + (shiftedSign k : ℝ) * (s.val : ℝ) / 3) * 2 ^ k := by
      have hb_eq : b = v * 2 ^ k := (div_mul_cancel₀ b h2.ne').symm
      have hmid : (m : ℝ) + 1 + (shiftedSign k : ℝ) * (s.val : ℝ) / 3 = (n : ℝ) / 3 + 1 := by
        linarith
      rw [hmid]
      nlinarith [hx.2]
    exact ⟨hx_lo, hx_hi⟩
  rcases shiftedSign_eq_one_or_neg_one k with hs | hs
  · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr | hr | hr
    · refine ⟨0, q, finish 0 q ?_⟩
      rw [hs, hnr, hr]; simp only [Fin.val_zero]; push_cast; ring
    · refine ⟨1, q, finish 1 q ?_⟩
      rw [hs, hnr, hr]; simp only [Fin.val_one]; push_cast; ring
    · refine ⟨2, q, finish 2 q ?_⟩
      rw [hs, hnr, hr]; simp only [Fin.val_two]; push_cast; ring
  · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr | hr | hr
    · refine ⟨0, q, finish 0 q ?_⟩
      rw [hs, hnr, hr]; simp only [Fin.val_zero]; push_cast; ring
    · refine ⟨2, q + 1, finish 2 (q + 1) ?_⟩
      rw [hs, hnr, hr]; simp only [Fin.val_two]; push_cast; ring
    · refine ⟨1, q + 1, finish 1 (q + 1) ?_⟩
      rw [hs, hnr, hr]; simp only [Fin.val_one]; push_cast; ring

/-- **Three-lattice covering theorem**: any closed box of coordinate side lengths `< 2^k / 3`
lies inside a single shifted dyadic cube of level `k` for some grid `ω : ι → Fin 3`. -/
theorem exists_shiftedDyadicCube_superset_pi_Icc {k : ℤ} {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (hdiff : ∀ i, b i - a i < 2 ^ k / 3) :
    ∃ (ω : ι → Fin 3) (m : ι → ℤ),
      univ.pi (fun i => Icc (a i) (b i)) ⊆ shiftedDyadicCube ω k m := by
  have h1d : ∀ i : ι, ∃ p : Fin 3 × ℤ,
      Icc (a i) (b i) ⊆
        Ico (((p.2 : ℝ) + (shiftedSign k : ℝ) * (p.1.val : ℝ) / 3) * 2 ^ k)
          (((p.2 : ℝ) + 1 + (shiftedSign k : ℝ) * (p.1.val : ℝ) / 3) * 2 ^ k) := by
    intro i
    obtain ⟨s, m, hsm⟩ := exists_shift_Icc_subset_Ico_1d k (hab i) (hdiff i)
    exact ⟨(s, m), hsm⟩
  choose p hp using h1d
  refine ⟨fun i => (p i).1, fun i => (p i).2, ?_⟩
  rw [shiftedDyadicCube_eq_pi]
  exact pi_mono fun i _ => hp i

end ShiftedDyadic

/-! ### 2. Metric Geometry, Five-Dilates, and Volume -/

section Geometry

variable {ι : Type*} [Fintype ι]

private theorem closedBall_shiftedCenter (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    closedBall (shiftedCenter ω k m) (2 ^ k / 2) =
      univ.pi fun i =>
        Icc (((m i : ℝ) + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k)
          (((m i : ℝ) + 1 + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k) := by
  rw [closedBall_pi _ (by positivity)]
  refine pi_congr rfl fun i _ => ?_
  rw [Real.closedBall_eq_Icc, shiftedCenter]
  congr 1 <;> ring

theorem shiftedDyadicCube_subset_closedBall (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube ω k m ⊆ closedBall (shiftedCenter ω k m) (2 ^ k / 2) := by
  rw [closedBall_shiftedCenter, shiftedDyadicCube_eq_pi]
  exact pi_mono fun _ _ => Ico_subset_Icc_self

theorem closure_shiftedDyadicCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    closure (shiftedDyadicCube ω k m) = closedBall (shiftedCenter ω k m) (2 ^ k / 2) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [closedBall_shiftedCenter, shiftedDyadicCube_eq_pi, closure_pi_set]
  refine pi_congr rfl fun i _ => closure_Ico (ne_of_lt (by nlinarith))

theorem shiftedDyadicCube_ae_eq_closedBall (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube ω k m =ᵐ[volume] closedBall (shiftedCenter ω k m) (2 ^ k / 2) := by
  rw [closedBall_shiftedCenter, shiftedDyadicCube_eq_pi, volume_pi]
  exact Measure.pi_Ico_ae_eq_pi_Icc

theorem dist_lt_of_mem_shiftedDyadicCube {ω : ι → Fin 3} {k : ℤ} {m : ι → ℤ} {x y : ι → ℝ}
    (hx : x ∈ shiftedDyadicCube ω k m) (hy : y ∈ shiftedDyadicCube ω k m) :
    dist x y < 2 ^ k := by
  rw [shiftedDyadicCube_eq_pi] at hx hy
  rw [dist_pi_lt_iff (zpow_pos two_pos k)]
  intro i
  have hxi := hx i (mem_univ i)
  have hyi := hy i (mem_univ i)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> nlinarith [hxi.1, hxi.2, hyi.1, hyi.2]

theorem volume_shiftedDyadicCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    volume (shiftedDyadicCube ω k m) = ENNReal.ofReal ((2 ^ k) ^ Fintype.card ι) := by
  rw [shiftedDyadicCube_eq_pi, Real.volume_pi_Ico]
  have hsub : ∀ i : ι,
      (((m i : ℝ) + 1 + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k) -
        (((m i : ℝ) + (shiftedSign k : ℝ) * ((ω i).val : ℝ) / 3) * 2 ^ k) = 2 ^ k := fun i => by
    ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (zpow_nonneg zero_le_two k)]

theorem volume_shiftedDyadicCube_pos (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    0 < volume (shiftedDyadicCube ω k m) := by
  rw [volume_shiftedDyadicCube]
  exact ENNReal.ofReal_pos.2 (by positivity)

theorem volume_shiftedDyadicCube_ne_top (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    volume (shiftedDyadicCube ω k m) ≠ ∞ := by
  rw [volume_shiftedDyadicCube]
  exact ENNReal.ofReal_ne_top

theorem volume_shiftedDyadicCube_add_one (ω : ι → Fin 3) (k : ℤ) (m m' : ι → ℤ) :
    volume (shiftedDyadicCube ω (k + 1) m') =
      2 ^ Fintype.card ι * volume (shiftedDyadicCube ω k m) := by
  simp [volume_shiftedDyadicCube, zpow_add_one₀, mul_pow, ENNReal.ofReal_mul, mul_comm]

theorem volume_shiftedDyadicCube_add_nat (ω : ι → Fin 3) (k : ℤ) (n : ℕ) (m m' : ι → ℤ) :
    volume (shiftedDyadicCube ω (k + n) m') =
      (2 ^ n : ℝ≥0∞) ^ Fintype.card ι * volume (shiftedDyadicCube ω k m) := by
  rw [volume_shiftedDyadicCube, volume_shiftedDyadicCube, zpow_add₀ two_ne_zero, zpow_natCast,
    mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    mul_comm]

theorem tendsto_volume_shiftedDyadicCube_atTop [Nonempty ι] (ω : ι → Fin 3) (m : ℤ → ι → ℤ) :
    Tendsto (fun k => volume (shiftedDyadicCube ω k (m k))) atTop (𝓝 ∞) := by
  simp_rw [volume_shiftedDyadicCube]
  refine ENNReal.tendsto_ofReal_atTop.comp <|
    (tendsto_pow_atTop Fintype.card_ne_zero).comp <|
      tendsto_atTop_atTop_of_monotone (fun _ _ h => zpow_le_zpow_right₀ one_le_two h) fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact ⟨n, hn.le.trans <| by exact_mod_cast (Nat.lt_two_pow_self).le⟩

/-- The concentric $5$-dilate `5 Q^ω(k, m)` of a shifted dyadic cube. -/
noncomputable def fiveCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) : Set (ι → ℝ) :=
  closedBall (shiftedCenter ω k m) (5 * 2 ^ k / 2)

theorem fiveCube_def (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    fiveCube ω k m = closedBall (shiftedCenter ω k m) (5 * 2 ^ k / 2) := rfl

theorem isCompact_fiveCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) : IsCompact (fiveCube ω k m) :=
  isCompact_closedBall _ _

theorem measurableSet_fiveCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    MeasurableSet (fiveCube ω k m) :=
  measurableSet_closedBall

theorem shiftedDyadicCube_subset_fiveCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube ω k m ⊆ fiveCube ω k m :=
  (shiftedDyadicCube_subset_closedBall ω k m).trans
    (closedBall_subset_closedBall (by nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) k]))

theorem volume_fiveCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    volume (fiveCube ω k m) = 5 ^ Fintype.card ι * volume (shiftedDyadicCube ω k m) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [fiveCube, closedBall_pi _ (by positivity)]
  have hpi : (univ.pi fun i => closedBall (shiftedCenter ω k m i) (5 * 2 ^ k / 2)) =
      univ.pi fun i => Icc (shiftedCenter ω k m i - 5 * 2 ^ k / 2)
        (shiftedCenter ω k m i + 5 * 2 ^ k / 2) :=
    pi_congr rfl fun i _ => Real.closedBall_eq_Icc
  conv_lhs => rw [hpi, volume_pi, Measure.pi_pi]
  have hsub : ∀ i : ι,
      volume (Icc (shiftedCenter ω k m i - 5 * 2 ^ k / 2)
        (shiftedCenter ω k m i + 5 * 2 ^ k / 2)) = ENNReal.ofReal (5 * 2 ^ k) := fun i => by
    rw [Real.volume_Icc]
    congr 1; ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, volume_shiftedDyadicCube,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow,
    ENNReal.ofReal_pow (by positivity)]

theorem fiveCube_mono_of_subset {ω : ι → Fin 3} {j k : ℤ} {m m' : ι → ℤ} (hjk : j ≤ k)
    (hsub : shiftedDyadicCube ω j m ⊆ shiftedDyadicCube ω k m') :
    fiveCube ω j m ⊆ fiveCube ω k m' := by
  have hcl : closedBall (shiftedCenter ω j m) (2 ^ j / 2) ⊆
      closedBall (shiftedCenter ω k m') (2 ^ k / 2) := by
    rw [← closure_shiftedDyadicCube, ← closure_shiftedDyadicCube]
    exact closure_mono hsub
  have hdist_c : dist (shiftedCenter ω j m) (shiftedCenter ω k m') ≤ (2 ^ k - 2 ^ j) / 2 := by
    rw [closedBall_shiftedCenter, closedBall_shiftedCenter] at hcl
    have h2j : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
    have h2k : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    have hjk_pow : (2 : ℝ) ^ j ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two hjk
    rw [dist_pi_le_iff (by linarith)]
    intro i
    let lo : ι → ℝ := fun l =>
      ((m l : ℝ) + (shiftedSign j : ℝ) * ((ω l).val : ℝ) / 3) * 2 ^ j
    let hi : ι → ℝ := fun l =>
      ((m l : ℝ) + 1 + (shiftedSign j : ℝ) * ((ω l).val : ℝ) / 3) * 2 ^ j
    have hlo : lo ∈ univ.pi fun l =>
        Icc (((m' l : ℝ) + (shiftedSign k : ℝ) * ((ω l).val : ℝ) / 3) * 2 ^ k)
          (((m' l : ℝ) + 1 + (shiftedSign k : ℝ) * ((ω l).val : ℝ) / 3) * 2 ^ k) :=
      hcl fun l _ => by dsimp only [lo]; exact ⟨le_rfl, by nlinarith⟩
    have hhi : hi ∈ univ.pi fun l =>
        Icc (((m' l : ℝ) + (shiftedSign k : ℝ) * ((ω l).val : ℝ) / 3) * 2 ^ k)
          (((m' l : ℝ) + 1 + (shiftedSign k : ℝ) * ((ω l).val : ℝ) / 3) * 2 ^ k) :=
      hcl fun l _ => by dsimp only [hi]; exact ⟨by nlinarith, le_rfl⟩
    have h1 := (hlo i (mem_univ i)).1
    have h2 := (hhi i (mem_univ i)).2
    rw [Real.dist_eq, abs_le]
    dsimp only [lo, hi, shiftedCenter] at h1 h2 ⊢
    constructor <;> nlinarith
  intro y hy
  rw [fiveCube, mem_closedBall] at hy ⊢
  have hjk_pow : (2 : ℝ) ^ j ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two hjk
  calc dist y (shiftedCenter ω k m')
      ≤ dist y (shiftedCenter ω j m) + dist (shiftedCenter ω j m) (shiftedCenter ω k m') :=
        dist_triangle _ _ _
    _ ≤ 5 * 2 ^ j / 2 + (2 ^ k - 2 ^ j) / 2 := add_le_add hy hdist_c
    _ ≤ 5 * 2 ^ k / 2 := by linarith

theorem two_mul_zpow_lt_dist_of_notMem_fiveCube {ω : ι → Fin 3} {k : ℤ} {m : ι → ℤ} {x y : ι → ℝ}
    (hx : x ∈ shiftedDyadicCube ω k m) (hy : y ∉ fiveCube ω k m) :
    2 * (2 : ℝ) ^ k < dist x y := by
  have hxc : dist x (shiftedCenter ω k m) ≤ 2 ^ k / 2 :=
    mem_closedBall.mp (shiftedDyadicCube_subset_closedBall ω k m hx)
  have hyc : 5 * 2 ^ k / 2 < dist y (shiftedCenter ω k m) := by
    rw [fiveCube, mem_closedBall, not_le] at hy
    exact hy
  have htri : dist y (shiftedCenter ω k m) ≤ dist x y + dist x (shiftedCenter ω k m) := by
    rw [dist_comm x y]
    exact dist_triangle _ _ _
  linarith

/-- Every $5$-dilate `fiveCube ω k m` is contained in a shifted dyadic cube of level `k + 4` in
one of the $3^d$ shifted grids. -/
theorem exists_shiftedDyadicCube_superset_fiveCube (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    ∃ (ω' : ι → Fin 3) (m' : ι → ℤ),
      fiveCube ω k m ⊆ shiftedDyadicCube ω' (k + 4) m' := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hfive : fiveCube ω k m =
      univ.pi fun i =>
        Icc (shiftedCenter ω k m i - 5 * 2 ^ k / 2)
          (shiftedCenter ω k m i + 5 * 2 ^ k / 2) := by
    rw [fiveCube, closedBall_pi _ (by positivity)]
    exact pi_congr rfl fun i _ => Real.closedBall_eq_Icc
  rw [hfive]
  refine exists_shiftedDyadicCube_superset_pi_Icc (fun i => by linarith) fun i => ?_
  have hpow : (2 : ℝ) ^ (k + 4) = 16 * 2 ^ k := by
    rw [zpow_add₀ two_ne_zero]
    norm_num
    ring
  rw [hpow]
  linarith

end Geometry

/-! ### 3. Lebesgue Differentiation and Shifted Calderón–Zygmund Cubes -/

section ShiftedCZ

variable {ι : Type*} [Fintype ι]

/-- **Lebesgue differentiation along shifted dyadic cubes**: for an integrable `g : (ι → ℝ) → ℝ≥0∞`,
at almost every `x` the averages of `g` over `Q^ω(k, m_k(x))` converge to `g x` as `k → -∞`. -/
theorem ae_tendsto_setLAverage_shiftedDyadicCube (ω : ι → Fin 3) {g : (ι → ℝ) → ℝ≥0∞}
    (hg : AEMeasurable g) (hg' : ∫⁻ x, g x ≠ ∞) :
    ∀ᵐ x, Tendsto
      (fun k => ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x), g y ∂volume)
      atBot (𝓝 (g x)) := by
  let c : ℤ → (ι → ℝ) → ι → ℝ := fun k x => shiftedCenter ω k (shiftedDyadicIndex ω k x)
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_lintegral_div hg hg']
    with x hx
  have hδ : Tendsto (fun k : ℤ => (2 : ℝ) ^ k / 2) atBot (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => mem_Ioi.2 (by positivity)⟩
    have htwo : Tendsto (fun k : ℤ => (2 : ℝ) ^ k) atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Real.rpow_intCast] using
        (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
          ((tendsto_intCast_atBot_iff (R := ℝ)).2 tendsto_id)
    simpa using htwo.div_const 2
  have hball := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume (c · x) _ hδ
    (Eventually.of_forall fun k => by
      rw [one_mul]
      exact shiftedDyadicCube_subset_closedBall ω k _ (mem_shiftedDyadicCube_index ω k x))
  refine (hx.comp hball).congr fun k => ?_
  simp only [Function.comp_apply, setLAverage_eq]
  rw [setLIntegral_congr (shiftedDyadicCube_ae_eq_closedBall ω k (shiftedDyadicIndex ω k x)),
    measure_congr (shiftedDyadicCube_ae_eq_closedBall ω k (shiftedDyadicIndex ω k x))]

/-- Maximal shifted dyadic cubes of `g` at height `t`. -/
def shiftedCZCubes (ω : ι → Fin 3) (g : (ι → ℝ) → ℝ≥0∞) (t : ℝ≥0∞) : Set (ℤ × (ι → ℤ)) :=
  {q | t < ⨍⁻ x in shiftedDyadicCube ω q.1 q.2, g x ∂volume ∧
    ∀ j m, q.1 < j → shiftedDyadicCube ω q.1 q.2 ⊆ shiftedDyadicCube ω j m →
      ⨍⁻ x in shiftedDyadicCube ω j m, g x ∂volume ≤ t}

variable {ω : ι → Fin 3} {g : (ι → ℝ) → ℝ≥0∞} {t : ℝ≥0∞} {q : ℤ × (ι → ℤ)}

theorem mem_shiftedCZCubes :
    q ∈ shiftedCZCubes ω g t ↔
      t < ⨍⁻ x in shiftedDyadicCube ω q.1 q.2, g x ∂volume ∧
        ∀ j m, q.1 < j → shiftedDyadicCube ω q.1 q.2 ⊆ shiftedDyadicCube ω j m →
          ⨍⁻ x in shiftedDyadicCube ω j m, g x ∂volume ≤ t :=
  Iff.rfl

theorem mul_volume_lt_setLIntegral_of_mem_shiftedCZCubes (hq : q ∈ shiftedCZCubes ω g t) :
    t * volume (shiftedDyadicCube ω q.1 q.2) < ∫⁻ x in shiftedDyadicCube ω q.1 q.2, g x := by
  have h := hq.1
  rwa [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (.inl (volume_shiftedDyadicCube_pos ω _ _).ne')
    (.inl (volume_shiftedDyadicCube_ne_top ω _ _))] at h

theorem setLAverage_le_of_mem_shiftedCZCubes (hq : q ∈ shiftedCZCubes ω g t) :
    ⨍⁻ x in shiftedDyadicCube ω q.1 q.2, g x ∂volume ≤ 2 ^ Fintype.card ι * t := by
  obtain ⟨x, hx⟩ := shiftedDyadicCube_nonempty ω q.1 q.2
  have hsub := shiftedDyadicCube_subset_shiftedDyadicCube (lt_add_one q.1).le hx
  have hparent := hq.2 _ _ (lt_add_one q.1) hsub
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ y in shiftedDyadicCube ω q.1 q.2, g y
      ≤ ∫⁻ y in shiftedDyadicCube ω (q.1 + 1) (shiftedDyadicIndex ω (q.1 + 1) x), g y :=
        lintegral_mono_set hsub
    _ = volume (shiftedDyadicCube ω (q.1 + 1) (shiftedDyadicIndex ω (q.1 + 1) x)) *
          ⨍⁻ y in shiftedDyadicCube ω (q.1 + 1) (shiftedDyadicIndex ω (q.1 + 1) x), g y ∂volume :=
        (measure_mul_setLAverage _ (volume_shiftedDyadicCube_ne_top ω _ _)).symm
    _ ≤ volume (shiftedDyadicCube ω (q.1 + 1) (shiftedDyadicIndex ω (q.1 + 1) x)) * t := by
        gcongr
    _ = 2 ^ Fintype.card ι * t * volume (shiftedDyadicCube ω q.1 q.2) := by
        rw [volume_shiftedDyadicCube_add_one ω q.1 q.2]
        ring

theorem shiftedDyadicCube_subset_of_mem_shiftedCZCubes_indicator {q₀ : ℤ × (ι → ℤ)}
    (ht : ⨍⁻ x in shiftedDyadicCube ω q₀.1 q₀.2, g x ∂volume ≤ t)
    (hq : q ∈ shiftedCZCubes ω ((shiftedDyadicCube ω q₀.1 q₀.2).indicator g) t) :
    shiftedDyadicCube ω q.1 q.2 ⊆ shiftedDyadicCube ω q₀.1 q₀.2 := by
  set Q₀ := shiftedDyadicCube ω q₀.1 q₀.2
  set Q := shiftedDyadicCube ω q.1 q.2
  have hlt := hq.1
  have hint : ⨍⁻ x in Q, Q₀.indicator g x ∂volume = (∫⁻ x in Q₀ ∩ Q, g x) / volume Q := by
    rw [setLAverage_eq, lintegral_indicator (measurableSet_shiftedDyadicCube ω q₀.1 q₀.2),
      Measure.restrict_restrict (measurableSet_shiftedDyadicCube ω q₀.1 q₀.2)]
  have hcases : Q ⊆ Q₀ ∨ Q₀ ⊆ Q ∨ Disjoint Q₀ Q := by
    rcases le_total q.1 q₀.1 with hle | hle
    · exact (shiftedDyadicCube_subset_or_disjoint hle q.2 q₀.2).imp_right fun hd => .inr hd.symm
    · exact .inr (shiftedDyadicCube_subset_or_disjoint hle q₀.2 q.2)
  rcases hcases with hsub | hsub | hdisj
  · exact hsub
  · refine absurd hlt (not_lt.2 (hint ▸ ?_))
    rw [inter_eq_left.2 hsub]
    refine le_trans ?_ ht
    rw [setLAverage_eq]
    exact ENNReal.div_le_div_left (measure_mono hsub) _
  · rw [hint, hdisj.inter_eq, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.zero_div] at hlt
    exact absurd hlt not_lt_zero

theorem pairwiseDisjoint_shiftedCZCubes :
    (shiftedCZCubes ω g t).PairwiseDisjoint fun q => shiftedDyadicCube ω q.1 q.2 := by
  have key : ∀ q ∈ shiftedCZCubes ω g t, ∀ q' ∈ shiftedCZCubes ω g t, q.1 ≤ q'.1 →
      q ≠ q' → Disjoint (shiftedDyadicCube ω q.1 q.2) (shiftedDyadicCube ω q'.1 q'.2) := by
    intro q hq q' hq' hle hne
    refine (shiftedDyadicCube_subset_or_disjoint hle q.2 q'.2).resolve_left fun hsub => ?_
    rcases hle.lt_or_eq with hlt | heq
    · exact (hq'.1.trans_le (hq.2 _ _ hlt hsub)).false
    · obtain ⟨x, hx⟩ := shiftedDyadicCube_nonempty ω q.1 q.2
      have hx' := mem_shiftedDyadicCube.1 (hsub hx)
      rw [← heq, mem_shiftedDyadicCube.1 hx] at hx'
      exact hne (Prod.ext heq hx')
  intro q hq q' hq' hne
  rcases le_total q.1 q'.1 with h | h
  · exact key q hq q' hq' h hne
  · exact (key q' hq' q hq h hne.symm).symm

theorem exists_mem_shiftedCZCubes_of_lt_setLAverage [Nonempty ι] (hg : ∫⁻ x, g x ≠ ∞)
    (ht : t ≠ 0) {k : ℤ} {m : ι → ℤ} (h : t < ⨍⁻ x in shiftedDyadicCube ω k m, g x ∂volume) :
    ∃ q ∈ shiftedCZCubes ω g t, k ≤ q.1 ∧
      shiftedDyadicCube ω k m ⊆ shiftedDyadicCube ω q.1 q.2 := by
  obtain ⟨x, hx⟩ := shiftedDyadicCube_nonempty ω k m
  let A : ℤ → ℝ≥0∞ :=
    fun j => ⨍⁻ y in shiftedDyadicCube ω j (shiftedDyadicIndex ω j x), g y ∂volume
  have hsmall : ∀ᶠ j in atTop, A j < t := by
    have hlim : Tendsto
        (fun j => (∫⁻ y, g y) / volume (shiftedDyadicCube ω j (shiftedDyadicIndex ω j x)))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div (tendsto_volume_shiftedDyadicCube_atTop ω _) (.inr hg)
    filter_upwards [(tendsto_order.1 hlim).2 t (pos_iff_ne_zero.2 ht)] with j hj
    refine lt_of_le_of_lt ?_ hj
    simp only [A, setLAverage_eq]
    exact ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  obtain ⟨j₀, ⟨hkj₀, hj₀⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => k ≤ j ∧ t < A j)
    ⟨N, fun j hj => le_of_not_gt fun hNj => (hN j hNj.le).not_gt hj.2⟩
    ⟨k, le_rfl, by simpa [A, mem_shiftedDyadicCube.1 hx] using h⟩
  refine ⟨(j₀, shiftedDyadicIndex ω j₀ x), ⟨hj₀, fun j m' hj hsub => ?_⟩, hkj₀,
    shiftedDyadicCube_subset_shiftedDyadicCube hkj₀ hx⟩
  have hm' : shiftedDyadicIndex ω j x = m' :=
    mem_shiftedDyadicCube.1 (hsub (mem_shiftedDyadicCube_index ω j₀ x))
  subst hm'
  exact le_of_not_gt fun hlt => (hmax j ⟨hkj₀.trans hj.le, hlt⟩).not_gt hj

theorem ae_le_of_forall_notMem_shiftedCZCubes [Nonempty ι] (hg : AEMeasurable g)
    (hg' : ∫⁻ x, g x ≠ ∞) (ht : t ≠ 0) :
    ∀ᵐ x, (∀ q ∈ shiftedCZCubes ω g t, x ∉ shiftedDyadicCube ω q.1 q.2) → g x ≤ t := by
  filter_upwards [ae_tendsto_setLAverage_shiftedDyadicCube ω hg hg'] with x hx hnot
  refine le_of_tendsto hx (Eventually.of_forall fun k => le_of_not_gt fun hlt => ?_)
  obtain ⟨q, hq, -, hsub⟩ := exists_mem_shiftedCZCubes_of_lt_setLAverage hg' ht hlt
  exact hnot q hq (hsub (mem_shiftedDyadicCube_index ω k x))

theorem mul_volume_biUnion_shiftedCZCubes_le :
    t * volume (⋃ q ∈ shiftedCZCubes ω g t, shiftedDyadicCube ω q.1 q.2) ≤
      ∫⁻ x in ⋃ q ∈ shiftedCZCubes ω g t, shiftedDyadicCube ω q.1 q.2, g x := by
  rw [measure_biUnion (to_countable _) pairwiseDisjoint_shiftedCZCubes
      fun q _ => measurableSet_shiftedDyadicCube ω _ _,
    lintegral_biUnion (to_countable _) (fun q _ => measurableSet_shiftedDyadicCube ω _ _)
      pairwiseDisjoint_shiftedCZCubes,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun q => (mul_volume_lt_setLIntegral_of_mem_shiftedCZCubes q.property).le

end ShiftedCZ

/-! ### 4. Universal Shifted Dyadic Maximal Operator for Arbitrary Measures -/

section UniversalDyadicMaximal

private lemma measurable_tsum_ennreal {α β : Type*} [MeasurableSpace α] [Countable β]
    {f : β → α → ℝ≥0∞} (hf : ∀ b, Measurable (f b)) :
    Measurable fun x => ∑' b, f b x := by
  have heq : (fun x => ∑' b, f b x) = fun x => ⨆ s : Finset β, ∑ b ∈ s, f b x := by
    ext x; exact tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun b _ => hf b

variable {ι : Type*}

/-- Truncated shifted dyadic maximal operator over levels `k ≤ N`, with respect to an arbitrary
measure `μ`. -/
noncomputable def shiftedDyadicMaximalTrunc (ω : ι → Fin 3) (μ : Measure (ι → ℝ)) (N : ℤ)
    (u : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (_ : k ≤ N), ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x), u y ∂μ

/-- Full shifted dyadic maximal operator over all levels `k : ℤ`, with respect to an arbitrary
measure `μ`. -/
noncomputable def shiftedDyadicMaximal (ω : ι → Fin 3) (μ : Measure (ι → ℝ))
    (u : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x), u y ∂μ

theorem setLAverage_le_shiftedDyadicMaximal (ω : ι → Fin 3) (μ : Measure (ι → ℝ))
    (u : (ι → ℝ) → ℝ≥0∞) {k : ℤ} {m : ι → ℤ} {x : ι → ℝ} (hx : x ∈ shiftedDyadicCube ω k m) :
    ⨍⁻ y in shiftedDyadicCube ω k m, u y ∂μ ≤ shiftedDyadicMaximal ω μ u x := by
  rw [← mem_shiftedDyadicCube.1 hx]
  exact le_iSup (fun j : ℤ =>
    ⨍⁻ y in shiftedDyadicCube ω j (shiftedDyadicIndex ω j x), u y ∂μ) k

theorem shiftedDyadicMaximalTrunc_mono_level (ω : ι → Fin 3) (μ : Measure (ι → ℝ))
    (u : (ι → ℝ) → ℝ≥0∞) {N₁ N₂ : ℤ} (hN : N₁ ≤ N₂) (x : ι → ℝ) :
    shiftedDyadicMaximalTrunc ω μ N₁ u x ≤ shiftedDyadicMaximalTrunc ω μ N₂ u x :=
  iSup₂_le fun k hk => le_iSup₂_of_le k (hk.trans hN) le_rfl

theorem shiftedDyadicMaximalTrunc_le_shiftedDyadicMaximal (ω : ι → Fin 3) (μ : Measure (ι → ℝ))
    (N : ℤ) (u : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) :
    shiftedDyadicMaximalTrunc ω μ N u x ≤ shiftedDyadicMaximal ω μ u x :=
  iSup₂_le fun k _ => le_iSup (fun j : ℤ =>
    ⨍⁻ y in shiftedDyadicCube ω j (shiftedDyadicIndex ω j x), u y ∂μ) k

theorem iSup_nat_shiftedDyadicMaximalTrunc (ω : ι → Fin 3) (μ : Measure (ι → ℝ))
    (u : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) :
    ⨆ n : ℕ, shiftedDyadicMaximalTrunc ω μ (n : ℤ) u x = shiftedDyadicMaximal ω μ u x := by
  refine le_antisymm
    (iSup_le fun n => shiftedDyadicMaximalTrunc_le_shiftedDyadicMaximal ω μ n u x) ?_
  exact iSup_le fun k => le_iSup_of_le k.toNat (le_iSup₂_of_le k (by omega) le_rfl)

variable [Finite ι]

private theorem measurable_shiftedDyadicAverage (ω : ι → Fin 3) (μ : Measure (ι → ℝ)) (k : ℤ)
    (u : (ι → ℝ) → ℝ≥0∞) :
    Measurable fun x => ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x), u y ∂μ := by
  have heq : (fun x => ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x), u y ∂μ) =
      fun x => ∑' m : ι → ℤ,
        (shiftedDyadicCube ω k m).indicator
          (fun _ => ⨍⁻ y in shiftedDyadicCube ω k m, u y ∂μ) x := by
    ext x
    symm
    refine (tsum_eq_single (shiftedDyadicIndex ω k x) fun m hm =>
      indicator_of_notMem (fun hx => hm (mem_shiftedDyadicCube.1 hx).symm) _).trans ?_
    exact indicator_of_mem (mem_shiftedDyadicCube_index ω k x) _
  rw [heq]
  exact measurable_tsum_ennreal fun m =>
    measurable_const.indicator (measurableSet_shiftedDyadicCube ω k m)

theorem measurable_shiftedDyadicMaximalTrunc (ω : ι → Fin 3) (μ : Measure (ι → ℝ)) (N : ℤ)
    (u : (ι → ℝ) → ℝ≥0∞) :
    Measurable (shiftedDyadicMaximalTrunc ω μ N u) :=
  Measurable.iSup fun k => Measurable.iSup fun _ => measurable_shiftedDyadicAverage ω μ k u

theorem measurable_shiftedDyadicMaximal (ω : ι → Fin 3) (μ : Measure (ι → ℝ))
    (u : (ι → ℝ) → ℝ≥0∞) :
    Measurable (shiftedDyadicMaximal ω μ u) :=
  Measurable.iSup fun k => measurable_shiftedDyadicAverage ω μ k u

/-- **Universal weak type `(1, 1)` bound** for the truncated shifted dyadic maximal operator:
holds with constant `1` on the superlevel set itself, for an arbitrary measure `μ`. -/
theorem mul_measure_lt_shiftedDyadicMaximalTrunc_le (ω : ι → Fin 3) (μ : Measure (ι → ℝ)) (N : ℤ)
    (u : (ι → ℝ) → ℝ≥0∞) (t : ℝ≥0∞) :
    t * μ {x | t < shiftedDyadicMaximalTrunc ω μ N u x} ≤
      ∫⁻ x in {x | t < shiftedDyadicMaximalTrunc ω μ N u x}, u x ∂μ := by
  set E : Set (ι → ℝ) := {x | t < shiftedDyadicMaximalTrunc ω μ N u x}
  set T : Set (ℤ × (ι → ℤ)) :=
    {q | q.1 ≤ N ∧ t < ⨍⁻ y in shiftedDyadicCube ω q.1 q.2, u y ∂μ}
  obtain ⟨T', hT'sub, hT'disj, hT'cov⟩ :=
    exists_subset_pairwiseDisjoint_forall_shiftedDyadicCube_subset (ω := ω) (T := T) (N := N)
      (fun q hq => hq.1)
  have hE_eq : E = ⋃ q ∈ T', shiftedDyadicCube ω q.1 q.2 := by
    ext x
    simp only [E, mem_ofPred, mem_iUnion, exists_prop]
    constructor
    · intro hx
      simp only [shiftedDyadicMaximalTrunc, lt_iSup_iff] at hx
      obtain ⟨k, hkN, hkt⟩ := hx
      obtain ⟨q', hq'T', hsub⟩ := hT'cov (k, shiftedDyadicIndex ω k x) ⟨hkN, hkt⟩
      exact ⟨q', hq'T', hsub (mem_shiftedDyadicCube_index ω k x)⟩
    · rintro ⟨q', hq'T', hxq'⟩
      have hq' := hT'sub hq'T'
      have hidx : shiftedDyadicIndex ω q'.1 x = q'.2 := mem_shiftedDyadicCube.1 hxq'
      refine lt_of_lt_of_le hq'.2 ?_
      rw [← hidx]
      exact le_iSup₂_of_le q'.1 hq'.1 le_rfl
  rw [hE_eq, measure_biUnion (to_countable T') hT'disj
      (fun q _ => measurableSet_shiftedDyadicCube ω _ _),
    lintegral_biUnion (to_countable T') (fun q _ => measurableSet_shiftedDyadicCube ω _ _) hT'disj,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => ?_
  have hlt := (hT'sub q.property).2
  rw [setLAverage_eq] at hlt
  by_cases h0 : μ (shiftedDyadicCube ω q.val.1 q.val.2) = 0
  · simp [h0]
  · by_cases htop : μ (shiftedDyadicCube ω q.val.1 q.val.2) = ∞
    · rw [htop, ENNReal.div_top] at hlt
      exact absurd hlt not_lt_zero
    · exact ((ENNReal.lt_div_iff_mul_lt (.inl h0) (.inl htop)).mp hlt).le

/-- **Universal strong type `(p, p)` bound** for the shifted dyadic maximal operator (`1 < p`),
valid for an arbitrary measure `μ` on `ι → ℝ` with constant `p * 2^p / (p - 1)`. -/
theorem lintegral_rpow_shiftedDyadicMaximal_le (ω : ι → Fin 3) (μ : Measure (ι → ℝ))
    {u : (ι → ℝ) → ℝ≥0∞} (hu : AEMeasurable u μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, shiftedDyadicMaximal ω μ u x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have htrunc : ∀ N : ℤ,
      ∫⁻ x, shiftedDyadicMaximalTrunc ω μ N u x ^ p ∂μ ≤
        ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ := by
    intro N
    have hweak : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * μ {x | ENNReal.ofReal t < shiftedDyadicMaximalTrunc ω μ N u x} ≤
          2 * ∫⁻ x in {x | ENNReal.ofReal (2⁻¹ * t) < u x}, u x ∂μ := by
      intro t ht
      set S : Set (ι → ℝ) := {x | ENNReal.ofReal (2⁻¹ * t) < u x}
      set u₁ : (ι → ℝ) → ℝ≥0∞ := S.indicator u
      have hsplit : ∀ y, u y ≤ u₁ y + ENNReal.ofReal (2⁻¹ * t) := by
        intro y
        by_cases hy : y ∈ S
        · simp [u₁, indicator_of_mem hy]
        · simp only [S, mem_ofPred, not_lt] at hy
          exact hy.trans le_add_self
      have hsub : {x | ENNReal.ofReal t < shiftedDyadicMaximalTrunc ω μ N u x} ⊆
          {x | ENNReal.ofReal (2⁻¹ * t) < shiftedDyadicMaximalTrunc ω μ N u₁ x} := by
        intro x hx
        simp only [mem_ofPred, shiftedDyadicMaximalTrunc, lt_iSup_iff] at hx ⊢
        obtain ⟨k, hkN, hkt⟩ := hx
        refine ⟨k, hkN, ?_⟩
        set Q := shiftedDyadicCube ω k (shiftedDyadicIndex ω k x)
        have havg : ⨍⁻ y in Q, u y ∂μ ≤
            ⨍⁻ y in Q, u₁ y ∂μ + ENNReal.ofReal (2⁻¹ * t) := by
          have h1 : ⨍⁻ y in Q, u y ∂μ ≤ ⨍⁻ y in Q, (u₁ y + ENNReal.ofReal (2⁻¹ * t)) ∂μ :=
            setLAverage_mono_ae Q (.of_forall hsplit)
          refine h1.trans ?_
          rw [setLAverage_eq, setLAverage_eq, lintegral_add_right _ measurable_const,
            ENNReal.add_div]
          gcongr
          rw [setLIntegral_const]
          by_cases h0 : μ Q = 0
          · simp [h0]
          · by_cases htop : μ Q = ∞
            · simp [htop]
            · rw [ENNReal.mul_div_cancel_right h0 htop]
        have hlt_sum : ENNReal.ofReal t < ⨍⁻ y in Q, u₁ y ∂μ + ENNReal.ofReal (2⁻¹ * t) :=
          hkt.trans_le havg
        have ht_split : ENNReal.ofReal t =
            ENNReal.ofReal (2⁻¹ * t) + ENNReal.ofReal (2⁻¹ * t) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
        rw [ht_split] at hlt_sum
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (add_le_add_left hle _) hlt_sum
      have hwk := mul_measure_lt_shiftedDyadicMaximalTrunc_le ω μ N u₁ (ENNReal.ofReal (2⁻¹ * t))
      have hmu_le : ENNReal.ofReal (2⁻¹ * t) *
            μ {x | ENNReal.ofReal t < shiftedDyadicMaximalTrunc ω μ N u x} ≤
          ∫⁻ x in S, u x ∂μ := by
        calc ENNReal.ofReal (2⁻¹ * t) *
              μ {x | ENNReal.ofReal t < shiftedDyadicMaximalTrunc ω μ N u x}
            ≤ ENNReal.ofReal (2⁻¹ * t) *
                μ {x | ENNReal.ofReal (2⁻¹ * t) < shiftedDyadicMaximalTrunc ω μ N u₁ x} :=
              mul_le_mul_right (measure_mono hsub) _
          _ ≤ ∫⁻ x in {x | ENNReal.ofReal (2⁻¹ * t) < shiftedDyadicMaximalTrunc ω μ N u₁ x},
                u₁ x ∂μ := hwk
          _ ≤ ∫⁻ x, u₁ x ∂μ := setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in S, u x ∂μ :=
              lintegral_indicator₀ (nullMeasurableSet_lt aemeasurable_const hu) u
      have h2t : ENNReal.ofReal t = 2 * ENNReal.ofReal (2⁻¹ * t) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring
      calc ENNReal.ofReal t * μ {x | ENNReal.ofReal t < shiftedDyadicMaximalTrunc ω μ N u x}
          = 2 * (ENNReal.ofReal (2⁻¹ * t) *
              μ {x | ENNReal.ofReal t < shiftedDyadicMaximalTrunc ω μ N u x}) := by
            rw [h2t, mul_assoc]
        _ ≤ 2 * ∫⁻ x in S, u x ∂μ := mul_le_mul_right hmu_le 2
    have hinterp := TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le hu
      (measurable_shiftedDyadicMaximalTrunc ω μ N u).aemeasurable hp
      (by norm_num : (0 : ℝ) < 2⁻¹) hweak
    have hconst : ENNReal.ofReal (p * (2⁻¹ : ℝ) ^ (1 - p) / (p - 1)) * 2 =
        ENNReal.ofReal (p * 2 ^ p / (p - 1)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
      have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
        conv_rhs => rw [← sub_add_cancel p 1]
        rw [Real.rpow_add two_pos, Real.rpow_one]
      calc p * 2 ^ (p - 1) / (p - 1) * 2 = p * (2 ^ (p - 1) * 2) / (p - 1) := by ring
        _ = p * 2 ^ p / (p - 1) := by rw [h2p]
    rwa [hconst] at hinterp
  have hmono : Monotone fun n : ℕ =>
      fun x => shiftedDyadicMaximalTrunc ω μ (n : ℤ) u x ^ p := by
    intro m n hmn x
    exact ENNReal.rpow_le_rpow
      (shiftedDyadicMaximalTrunc_mono_level ω μ u (Int.ofNat_le.mpr hmn) x) hp0.le
  have hmeas : ∀ n : ℕ, Measurable fun x => shiftedDyadicMaximalTrunc ω μ (n : ℤ) u x ^ p :=
    fun n => (measurable_shiftedDyadicMaximalTrunc ω μ (n : ℤ) u).pow_const p
  have hsup : (fun x => shiftedDyadicMaximal ω μ u x ^ p) =
      fun x => ⨆ n : ℕ, shiftedDyadicMaximalTrunc ω μ (n : ℤ) u x ^ p := by
    ext x
    rw [← iSup_nat_shiftedDyadicMaximalTrunc ω μ u x,
      ENNReal.iSup_rpow_of_nonneg hp0.le]
  rw [hsup, lintegral_iSup hmeas hmono]
  exact iSup_le fun n => htrunc (n : ℤ)

/-- Special case `p = 2` of `lintegral_rpow_shiftedDyadicMaximal_le`, with constant `8`. -/
theorem lintegral_sq_shiftedDyadicMaximal_le (ω : ι → Fin 3) (μ : Measure (ι → ℝ))
    {u : (ι → ℝ) → ℝ≥0∞} (hu : AEMeasurable u μ) :
    ∫⁻ x, shiftedDyadicMaximal ω μ u x ^ (2 : ℝ) ∂μ ≤ 8 * ∫⁻ x, u x ^ (2 : ℝ) ∂μ := by
  have h := lintegral_rpow_shiftedDyadicMaximal_le ω μ hu (p := 2) one_lt_two
  have h8 : ENNReal.ofReal ((2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1)) = 8 := by norm_num
  rwa [h8] at h

end UniversalDyadicMaximal

/-! ### 5. Moen's Sharp $A_2$ Sparse Operator Bound -/

section SparseOperator

variable {ι : Type*} [Fintype ι]

/-- Finite-family sparse averaging operator associated to a finset `F` of shifted dyadic cubes. -/
noncomputable def sparseOpFinset (ω : ι → Fin 3) (F : Finset (ℤ × (ι → ℤ)))
    (h : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) : ℝ≥0∞ :=
  ∑ q ∈ F, (⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume) *
    (shiftedDyadicCube ω q.1 q.2).indicator 1 x

/-- Countable-family sparse averaging operator associated to a family `𝒮` of shifted dyadic cubes.
-/
noncomputable def sparseOp (ω : ι → Fin 3) (𝒮 : Set (ℤ × (ι → ℤ)))
    (h : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) : ℝ≥0∞ :=
  ∑' q : 𝒮, (⨍⁻ y in shiftedDyadicCube ω q.val.1 q.val.2, h y ∂volume) *
    (shiftedDyadicCube ω q.val.1 q.val.2).indicator 1 x

theorem sparseOp_def (ω : ι → Fin 3) (𝒮 : Set (ℤ × (ι → ℤ)))
    (h : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) :
    sparseOp ω 𝒮 h x =
      ∑' q : 𝒮, (⨍⁻ y in shiftedDyadicCube ω q.val.1 q.val.2, h y ∂volume) *
        (shiftedDyadicCube ω q.val.1 q.val.2).indicator 1 x := rfl

theorem measurable_sparseOpFinset (ω : ι → Fin 3) (F : Finset (ℤ × (ι → ℤ)))
    (h : (ι → ℝ) → ℝ≥0∞) : Measurable (sparseOpFinset ω F h) :=
  Finset.measurable_sum F fun q _ =>
    measurable_const.mul (measurable_const.indicator (measurableSet_shiftedDyadicCube ω q.1 q.2))

theorem measurable_sparseOp (ω : ι → Fin 3) (𝒮 : Set (ℤ × (ι → ℤ))) (h : (ι → ℝ) → ℝ≥0∞) :
    Measurable (sparseOp ω 𝒮 h) :=
  measurable_tsum_ennreal fun q =>
    measurable_const.mul
      (measurable_const.indicator (measurableSet_shiftedDyadicCube ω q.val.1 q.val.2))

/-- Finite sum of `AEMeasurable` functions commutes with `lintegral`. -/
private lemma lintegral_finset_sum_ae {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ≥0∞} (hf : ∀ b ∈ s, AEMeasurable (f b) μ) :
    ∫⁻ x, ∑ b ∈ s, f b x ∂μ = ∑ b ∈ s, ∫⁻ x, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

/-- Positivity of `∫⁻ x in S, u x ∂μ` when `u > 0` a.e. and `μ S > 0`. -/
private lemma setLIntegral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {u : α → ℝ≥0∞} (hu_meas : AEMeasurable u μ) (hu_pos : ∀ᵐ x ∂μ, 0 < u x)
    (hS_pos : 0 < μ S) : 0 < ∫⁻ x in S, u x ∂μ := by
  rw [lintegral_congr_ae (ae_restrict_of_ae hu_meas.ae_eq_mk),
    lintegral_pos_iff_support hu_meas.measurable_mk]
  have hae : ∀ᵐ x ∂μ.restrict S, x ∈ Function.support (hu_meas.mk u) := by
    filter_upwards [ae_restrict_of_ae hu_pos, ae_restrict_of_ae hu_meas.ae_eq_mk] with x hx hmk
    exact Function.mem_support.mpr (hmk ▸ hx.ne')
  by_contra hle
  have huniv : (μ.restrict S) univ = 0 := by
    rw [← union_compl_self (Function.support (hu_meas.mk u))]
    exact measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hle)) (ae_iff.mp hae)
  rw [Measure.restrict_apply_univ] at huniv
  exact hS_pos.ne' huniv

/-- Discrete Cauchy–Schwarz inequality in `ℝ≥0∞`. -/
private lemma finset_sum_mul_le_rpow_mul_rpow {α : Type*} (s : Finset α) (a b : α → ℝ≥0∞) :
    ∑ i ∈ s, a i * b i ≤
      (∑ i ∈ s, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * (∑ i ∈ s, b i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have h := ENNReal.inner_le_Lp_mul_Lq s a b Real.HolderConjugate.two_two
  simpa only [one_div] using h

/-- Continuous Cauchy–Schwarz inequality in `ℝ≥0∞`. -/
private lemma setLIntegral_mul_le_rpow_mul_rpow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    ∫⁻ x, u x * v x ∂μ ≤
      (∫⁻ x, u x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) * (∫⁻ x, v x ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu hv
  simpa only [Pi.mul_apply, one_div] using h

/-- Moen's pairing bound for a finite sparse collection of shifted dyadic cubes. -/
private lemma lintegral_sparseOpFinset_mul_le (ω : ι → Fin 3) (F : Finset (ℤ × (ι → ℤ)))
    {E : ℤ × (ι → ℤ) → Set (ι → ℝ)} {M_s K_w : ℝ≥0∞}
    (hE_meas : ∀ q ∈ F, MeasurableSet (E q))
    (hE_sub : ∀ q ∈ F, E q ⊆ shiftedDyadicCube ω q.1 q.2)
    (hE_disj : (F : Set (ℤ × (ι → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ q ∈ F, volume (shiftedDyadicCube ω q.1 q.2) ≤ M_s * volume (E q))
    {w : (ι → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x, 0 < w x ∧ w x < ∞)
    (hw_fin : ∀ q ∈ F, ∫⁻ x in shiftedDyadicCube ω q.1 q.2, w x < ∞)
    (hσ_fin : ∀ q ∈ F, ∫⁻ x in shiftedDyadicCube ω q.1 q.2, (w x)⁻¹ < ∞)
    (hA2 : ∀ q ∈ F,
      (⨍⁻ x in shiftedDyadicCube ω q.1 q.2, w x ∂volume) *
        (⨍⁻ x in shiftedDyadicCube ω q.1 q.2, (w x)⁻¹ ∂volume) ≤ K_w)
    {h g : (ι → ℝ) → ℝ≥0∞} (hh : AEMeasurable h volume) (hg : AEMeasurable g volume) :
    ∫⁻ x, sparseOpFinset ω F h x * g x * w x ≤
      8 * M_s * K_w *
        (∫⁻ x, h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) *
        (∫⁻ x, g x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
  set σ : (ι → ℝ) → ℝ≥0∞ := fun x => (w x)⁻¹
  set μ_w : Measure (ι → ℝ) := volume.withDensity w
  set μ_σ : Measure (ι → ℝ) := volume.withDensity σ
  have hσ_meas : AEMeasurable σ volume := hw_meas.inv
  have hmul_one : ∀ᵐ x, w x * σ x = 1 :=
    hw_pos.mono fun x ⟨h0, htop⟩ => ENNReal.mul_inv_cancel h0.ne' htop.ne
  -- Expand the finite sum inside the lintegral
  have hexpand :
      ∫⁻ x, sparseOpFinset ω F h x * g x * w x =
        ∑ q ∈ F, (⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume) *
          ∫⁻ x in shiftedDyadicCube ω q.1 q.2, g x * w x := by
    have hfun : (fun x => sparseOpFinset ω F h x * g x * w x) =
        fun x => ∑ q ∈ F,
          (⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume) *
            ((shiftedDyadicCube ω q.1 q.2).indicator (g * w) x) := by
      ext x
      simp only [sparseOpFinset, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hx : x ∈ shiftedDyadicCube ω q.1 q.2
      · simp [indicator_of_mem hx, mul_assoc]
      · simp [indicator_of_notMem hx]
    rw [hfun, lintegral_finset_sum_ae (f := fun q x =>
        (⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume) *
          (shiftedDyadicCube ω q.1 q.2).indicator (g * w) x) F fun q _ =>
      aemeasurable_const.mul
        ((hg.mul hw_meas).indicator (measurableSet_shiftedDyadicCube ω q.1 q.2))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lintegral_const_mul'' _ ((hg.mul hw_meas).indicator
        (measurableSet_shiftedDyadicCube ω q.1 q.2)),
      lintegral_indicator (measurableSet_shiftedDyadicCube ω q.1 q.2)]
    rfl
  rw [hexpand]
  let a : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q =>
    (∫⁻ x in E q, shiftedDyadicMaximal ω μ_σ (fun y => h y * w y) x ^ (2 : ℝ) ∂μ_σ) ^ ((1 : ℝ) / 2)
  let b : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q =>
    (∫⁻ x in E q, shiftedDyadicMaximal ω μ_w g x ^ (2 : ℝ) ∂μ_w) ^ ((1 : ℝ) / 2)
  have hterm : ∀ q ∈ F,
      (⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume) *
        (∫⁻ x in shiftedDyadicCube ω q.1 q.2, g x * w x) ≤
      M_s * K_w * (a q * b q) := by
    intro q hq
    set Q := shiftedDyadicCube ω q.1 q.2
    have hQ_meas : MeasurableSet Q := measurableSet_shiftedDyadicCube ω q.1 q.2
    have hQ_pos : 0 < volume Q := volume_shiftedDyadicCube_pos ω q.1 q.2
    have hQ_fin : volume Q ≠ ∞ := volume_shiftedDyadicCube_ne_top ω q.1 q.2
    have hwQ_eq : μ_w Q = ∫⁻ x in Q, w x := withDensity_apply' w Q
    have hσQ_eq : μ_σ Q = ∫⁻ x in Q, σ x := withDensity_apply' σ Q
    have hwQ_fin : μ_w Q ≠ ∞ := by rw [hwQ_eq]; exact (hw_fin q hq).ne
    have hσQ_fin : μ_σ Q ≠ ∞ := by rw [hσQ_eq]; exact (hσ_fin q hq).ne
    have hh_eq : ∫⁻ y in Q, h y = ∫⁻ y in Q, (h y * w y) ∂μ_σ := by
      rw [restrict_withDensity hQ_meas,
        lintegral_withDensity_eq_lintegral_mul₀ (g := fun y => h y * w y)
          hσ_meas.restrict (hh.mul hw_meas).restrict]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hmul_one] with y hy
      rw [Pi.mul_apply, mul_comm (σ y), mul_assoc, hy, mul_one]
    have hg_eq : ∫⁻ x in Q, g x * w x = ∫⁻ x in Q, g x ∂μ_w := by
      rw [restrict_withDensity hQ_meas,
        lintegral_withDensity_eq_lintegral_mul₀ hw_meas.restrict hg.restrict]
      exact lintegral_congr fun x => mul_comm _ _
    have hEq_cs : volume (E q) ≤
        (μ_w (E q)) ^ ((1 : ℝ) / 2) * (μ_σ (E q)) ^ ((1 : ℝ) / 2) := by
      have h1 : volume (E q) = ∫⁻ x in E q, w x ^ ((1 : ℝ) / 2) * σ x ^ ((1 : ℝ) / 2) := by
        rw [← setLIntegral_one]
        refine setLIntegral_congr_fun_ae (hE_meas q hq) ?_
        filter_upwards [hmul_one] with x hx _
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hx, ENNReal.one_rpow]
      rw [h1]
      have hcs := setLIntegral_mul_le_rpow_mul_rpow (volume.restrict (E q))
        (hw_meas.restrict.pow_const ((1 : ℝ) / 2)) (hσ_meas.restrict.pow_const ((1 : ℝ) / 2))
      have hw_sq : ∀ x, (w x ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = w x := fun x => by
        rw [← ENNReal.rpow_mul]; norm_num
      have hσ_sq : ∀ x, (σ x ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = σ x := fun x => by
        rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hw_sq, hσ_sq] at hcs
      rwa [← withDensity_apply' w (E q), ← withDensity_apply' σ (E q)] at hcs
    have ha_ge : (⨍⁻ y in Q, (h y * w y) ∂μ_σ) * (μ_σ (E q)) ^ ((1 : ℝ) / 2) ≤ a q := by
      set c := ⨍⁻ y in Q, (h y * w y) ∂μ_σ
      have hconst : c * (μ_σ (E q)) ^ ((1 : ℝ) / 2) =
          (∫⁻ _ in E q, c ^ (2 : ℝ) ∂μ_σ) ^ ((1 : ℝ) / 2) := by
        rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul]; norm_num
      rw [hconst]
      refine ENNReal.rpow_le_rpow (setLIntegral_mono_ae' (hE_meas q hq) (.of_forall fun x hx =>
        ENNReal.rpow_le_rpow
          (setLAverage_le_shiftedDyadicMaximal ω μ_σ _ (hE_sub q hq hx)) zero_le_two))
        (by positivity)
    have hb_ge : (⨍⁻ x in Q, g x ∂μ_w) * (μ_w (E q)) ^ ((1 : ℝ) / 2) ≤ b q := by
      set c := ⨍⁻ x in Q, g x ∂μ_w
      have hconst : c * (μ_w (E q)) ^ ((1 : ℝ) / 2) =
          (∫⁻ _ in E q, c ^ (2 : ℝ) ∂μ_w) ^ ((1 : ℝ) / 2) := by
        rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul]; norm_num
      rw [hconst]
      refine ENNReal.rpow_le_rpow (setLIntegral_mono_ae' (hE_meas q hq) (.of_forall fun x hx =>
        ENNReal.rpow_le_rpow
          (setLAverage_le_shiftedDyadicMaximal ω μ_w g (hE_sub q hq hx)) zero_le_two))
        (by positivity)
    have hA2_q : (μ_w Q / volume Q) * (μ_σ Q / volume Q) ≤ K_w := by
      simpa only [setLAverage_eq, hwQ_eq, hσQ_eq] using hA2 q hq
    calc (⨍⁻ y in Q, h y ∂volume) * (∫⁻ x in Q, g x * w x)
        = (∫⁻ y in Q, (h y * w y) ∂μ_σ) / volume Q * (∫⁻ x in Q, g x ∂μ_w) := by
          rw [setLAverage_eq, hh_eq, hg_eq]
      _ = ((⨍⁻ y in Q, (h y * w y) ∂μ_σ) * μ_σ Q) / volume Q *
            ((⨍⁻ x in Q, g x ∂μ_w) * μ_w Q) := by
          rw [← mul_comm (μ_σ Q), measure_mul_setLAverage _ hσQ_fin,
            ← mul_comm (μ_w Q), measure_mul_setLAverage _ hwQ_fin]
      _ = ((μ_w Q / volume Q) * (μ_σ Q / volume Q)) * volume Q *
            ((⨍⁻ y in Q, (h y * w y) ∂μ_σ) * (⨍⁻ x in Q, g x ∂μ_w)) := by
          simp only [ENNReal.div_eq_inv_mul]
          rw [show (volume Q)⁻¹ * μ_w Q * ((volume Q)⁻¹ * μ_σ Q) * volume Q =
              (volume Q)⁻¹ * μ_w Q * μ_σ Q * ((volume Q)⁻¹ * volume Q) by ring,
            ENNReal.inv_mul_cancel hQ_pos.ne' hQ_fin, mul_one]
          ring
      _ ≤ K_w * (M_s * volume (E q)) *
            ((⨍⁻ y in Q, (h y * w y) ∂μ_σ) * (⨍⁻ x in Q, g x ∂μ_w)) := by
          gcongr; exact hE_sparse q hq
      _ ≤ K_w * (M_s * ((μ_w (E q)) ^ ((1 : ℝ) / 2) * (μ_σ (E q)) ^ ((1 : ℝ) / 2))) *
            ((⨍⁻ y in Q, (h y * w y) ∂μ_σ) * (⨍⁻ x in Q, g x ∂μ_w)) := by gcongr
      _ = M_s * K_w *
            (((⨍⁻ y in Q, (h y * w y) ∂μ_σ) * (μ_σ (E q)) ^ ((1 : ℝ) / 2)) *
              ((⨍⁻ x in Q, g x ∂μ_w) * (μ_w (E q)) ^ ((1 : ℝ) / 2))) := by ring
      _ ≤ M_s * K_w * (a q * b q) := by gcongr
  have hsum_a : ∑ q ∈ F, a q ^ (2 : ℝ) ≤ 8 * ∫⁻ x, h x ^ (2 : ℝ) * w x := by
    have hsq : ∀ q ∈ F, a q ^ (2 : ℝ) =
        ∫⁻ x in E q, shiftedDyadicMaximal ω μ_σ (fun y => h y * w y) x ^ (2 : ℝ) ∂μ_σ := by
      intro q _; simp only [a, ← ENNReal.rpow_mul]; norm_num
    rw [Finset.sum_congr rfl hsq, ← lintegral_biUnion_finset hE_disj hE_meas]
    calc ∫⁻ x in ⋃ q ∈ F, E q,
            shiftedDyadicMaximal ω μ_σ (fun y => h y * w y) x ^ (2 : ℝ) ∂μ_σ
        ≤ ∫⁻ x, shiftedDyadicMaximal ω μ_σ (fun y => h y * w y) x ^ (2 : ℝ) ∂μ_σ :=
          setLIntegral_le_lintegral _ _
      _ ≤ 8 * ∫⁻ x, (h x * w x) ^ (2 : ℝ) ∂μ_σ :=
          lintegral_sq_shiftedDyadicMaximal_le ω μ_σ
            ((hh.mul hw_meas).mono_ac (withDensity_absolutelyContinuous _ _))
      _ = 8 * ∫⁻ x, h x ^ (2 : ℝ) * w x := by
          congr 1
          rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => (h x * w x) ^ (2 : ℝ))
            hσ_meas ((hh.mul hw_meas).pow_const (2 : ℝ))]
          refine lintegral_congr_ae ?_
          filter_upwards [hmul_one] with x hx
          rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two (w x),
            sq, mul_comm (σ x), mul_assoc, mul_assoc, hx, mul_one]
  have hsum_b : ∑ q ∈ F, b q ^ (2 : ℝ) ≤ 8 * ∫⁻ x, g x ^ (2 : ℝ) * w x := by
    have hsq : ∀ q ∈ F, b q ^ (2 : ℝ) =
        ∫⁻ x in E q, shiftedDyadicMaximal ω μ_w g x ^ (2 : ℝ) ∂μ_w := by
      intro q _; simp only [b, ← ENNReal.rpow_mul]; norm_num
    rw [Finset.sum_congr rfl hsq, ← lintegral_biUnion_finset hE_disj hE_meas]
    calc ∫⁻ x in ⋃ q ∈ F, E q, shiftedDyadicMaximal ω μ_w g x ^ (2 : ℝ) ∂μ_w
        ≤ ∫⁻ x, shiftedDyadicMaximal ω μ_w g x ^ (2 : ℝ) ∂μ_w := setLIntegral_le_lintegral _ _
      _ ≤ 8 * ∫⁻ x, g x ^ (2 : ℝ) ∂μ_w :=
          lintegral_sq_shiftedDyadicMaximal_le ω μ_w
            (hg.mono_ac (withDensity_absolutelyContinuous _ _))
      _ = 8 * ∫⁻ x, g x ^ (2 : ℝ) * w x := by
          congr 1
          rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => g x ^ (2 : ℝ))
            hw_meas (hg.pow_const (2 : ℝ))]
          exact lintegral_congr fun x => mul_comm _ _
  calc ∑ q ∈ F, (⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume) *
          (∫⁻ x in shiftedDyadicCube ω q.1 q.2, g x * w x)
      ≤ ∑ q ∈ F, M_s * K_w * (a q * b q) := Finset.sum_le_sum hterm
    _ = M_s * K_w * ∑ q ∈ F, a q * b q := by rw [Finset.mul_sum]
    _ ≤ M_s * K_w *
          ((∑ q ∈ F, a q ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
            (∑ q ∈ F, b q ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_right (finset_sum_mul_le_rpow_mul_rpow F a b) _
    _ ≤ M_s * K_w *
          ((8 * ∫⁻ x, h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) *
            (8 * ∫⁻ x, g x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2)) := by gcongr
    _ = 8 * M_s * K_w *
          (∫⁻ x, h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) *
          (∫⁻ x, g x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        have h8 : (8 : ℝ≥0∞) ^ ((1 : ℝ) / 2) * (8 : ℝ≥0∞) ^ ((1 : ℝ) / 2) = 8 := by
          rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]; norm_num
        rw [show M_s * K_w * ((8 : ℝ≥0∞) ^ ((1 : ℝ) / 2) *
              (∫⁻ x, h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) *
              ((8 : ℝ≥0∞) ^ ((1 : ℝ) / 2) * (∫⁻ x, g x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2))) =
            ((8 : ℝ≥0∞) ^ ((1 : ℝ) / 2) * (8 : ℝ≥0∞) ^ ((1 : ℝ) / 2)) * M_s * K_w *
              (∫⁻ x, h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) *
              (∫⁻ x, g x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) by ring, h8]

/-- Moen's sharp $A_2$ bound for a finite sparse collection, proved by self-testing
`g = sparseOpFinset ω F h` and cancelling the finite `L²(w)` norm. -/
private lemma lintegral_sq_sparseOpFinset_rpow_le (ω : ι → Fin 3) (F : Finset (ℤ × (ι → ℤ)))
    {E : ℤ × (ι → ℤ) → Set (ι → ℝ)} {M_s K_w : ℝ≥0∞}
    (hE_meas : ∀ q ∈ F, MeasurableSet (E q))
    (hE_sub : ∀ q ∈ F, E q ⊆ shiftedDyadicCube ω q.1 q.2)
    (hE_disj : (F : Set (ℤ × (ι → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ q ∈ F, volume (shiftedDyadicCube ω q.1 q.2) ≤ M_s * volume (E q))
    {w : (ι → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x, 0 < w x ∧ w x < ∞)
    (hw_fin : ∀ q ∈ F, ∫⁻ x in shiftedDyadicCube ω q.1 q.2, w x < ∞)
    (hσ_fin : ∀ q ∈ F, ∫⁻ x in shiftedDyadicCube ω q.1 q.2, (w x)⁻¹ < ∞)
    (hA2 : ∀ q ∈ F,
      (⨍⁻ x in shiftedDyadicCube ω q.1 q.2, w x ∂volume) *
        (⨍⁻ x in shiftedDyadicCube ω q.1 q.2, (w x)⁻¹ ∂volume) ≤ K_w)
    {h : (ι → ℝ) → ℝ≥0∞} (hh : AEMeasurable h volume) :
    (∫⁻ x, sparseOpFinset ω F h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
      8 * M_s * K_w * (∫⁻ x, h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
  by_cases hF : F = ∅
  · subst hF
    simp [sparseOpFinset]
  obtain ⟨q₀, hq₀⟩ := Finset.ne_empty_iff_nonempty.mp hF
  have hMs_ne : M_s ≠ 0 := by
    intro h0
    have hsp := hE_sparse q₀ hq₀
    rw [h0, zero_mul] at hsp
    exact not_lt_of_ge hsp (volume_shiftedDyadicCube_pos ω q₀.1 q₀.2)
  have hKw_ne : K_w ≠ 0 := by
    intro h0
    have ha2 := hA2 q₀ hq₀
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at ha2
    have hQ_pos := volume_shiftedDyadicCube_pos ω q₀.1 q₀.2
    have hQ_fin := volume_shiftedDyadicCube_ne_top ω q₀.1 q₀.2
    rcases ha2 with hw0 | hσ0
    · rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at hw0
      rcases hw0 with hw0 | htop
      · exact (setLIntegral_pos_of_ae_pos hw_meas (hw_pos.mono fun _ h => h.1) hQ_pos).ne' hw0
      · exact hQ_fin htop
    · rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at hσ0
      rcases hσ0 with hσ0 | htop
      · exact (setLIntegral_pos_of_ae_pos hw_meas.inv
          (hw_pos.mono fun _ h => ENNReal.inv_pos.mpr h.2.ne) hQ_pos).ne' hσ0
      · exact hQ_fin htop
  by_cases hh_top : ∫⁻ x, h x ^ (2 : ℝ) * w x = ∞
  · rw [hh_top, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (mul_ne_zero (mul_ne_zero (by norm_num) hMs_ne) hKw_ne)]
    exact le_top
  -- Since `∫⁻ h^2 * w < ∞`, every cube average `⨍_{Q} h` is finite, so `I < ∞`
  have havg_fin : ∀ q ∈ F, ⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume < ∞ := by
    intro q hq
    rw [setLAverage_eq]
    refine ENNReal.div_lt_top ?_ (volume_shiftedDyadicCube_pos ω q.1 q.2).ne'
    have hmul : ∫⁻ y in shiftedDyadicCube ω q.1 q.2, h y =
        ∫⁻ y in shiftedDyadicCube ω q.1 q.2,
          (h y * w y ^ ((1 : ℝ) / 2)) * (w y)⁻¹ ^ ((1 : ℝ) / 2) := by
      refine setLIntegral_congr_fun_ae (measurableSet_shiftedDyadicCube ω q.1 q.2) ?_
      filter_upwards [hw_pos] with y ⟨h0, htop⟩ _
      rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_inv_cancel h0.ne' htop.ne, ENNReal.one_rpow, mul_one]
    rw [hmul]
    have hcs := setLIntegral_mul_le_rpow_mul_rpow
      (volume.restrict (shiftedDyadicCube ω q.1 q.2))
      ((hh.mul (hw_meas.pow_const ((1 : ℝ) / 2))).restrict)
      ((hw_meas.inv.pow_const ((1 : ℝ) / 2)).restrict)
    have h1 : (∫⁻ y in shiftedDyadicCube ω q.1 q.2,
        (h y * w y ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) < ∞ := by
      have hsq : ∀ y, (h y * w y ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = h y ^ (2 : ℝ) * w y := fun y => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul]
        norm_num
      simp_rw [hsq]
      exact (setLIntegral_le_lintegral _ _).trans_lt (lt_top_iff_ne_top.mpr hh_top)
    have h2 : (∫⁻ y in shiftedDyadicCube ω q.1 q.2,
        ((w y)⁻¹ ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) < ∞ := by
      have hsq : ∀ y, ((w y)⁻¹ ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = (w y)⁻¹ := fun y => by
        rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hsq]
      exact hσ_fin q hq
    exact (hcs.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) h1.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) h2.ne))).ne
  set I : ℝ≥0∞ := (∫⁻ x, sparseOpFinset ω F h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2)
  have hI_lt_top : I < ∞ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    set C : ℝ≥0∞ := ∑ q ∈ F, ⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume
    have hC_lt_top : C < ∞ := ENNReal.sum_lt_top.mpr fun q hq => havg_fin q hq
    have hpt : ∀ x, sparseOpFinset ω F h x ^ (2 : ℝ) * w x ≤
        C ^ (2 : ℝ) * ∑ q ∈ F, (shiftedDyadicCube ω q.1 q.2).indicator w x := by
      intro x
      by_cases hx : ∃ q ∈ F, x ∈ shiftedDyadicCube ω q.1 q.2
      · obtain ⟨q₁, hq₁F, hxq₁⟩ := hx
        have hleC : sparseOpFinset ω F h x ≤ C := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hxq : x ∈ shiftedDyadicCube ω q.1 q.2
          · simp [indicator_of_mem hxq]
          · simp [indicator_of_notMem hxq]
        have hw_le : w x ≤ ∑ q ∈ F, (shiftedDyadicCube ω q.1 q.2).indicator w x := by
          calc w x = (shiftedDyadicCube ω q₁.1 q₁.2).indicator w x :=
                (indicator_of_mem hxq₁ w).symm
            _ ≤ ∑ q ∈ F, (shiftedDyadicCube ω q.1 q.2).indicator w x :=
                Finset.single_le_sum
                  (f := fun q => (shiftedDyadicCube ω q.1 q.2).indicator w x)
                  (fun _ _ => zero_le) hq₁F
        exact mul_le_mul' (ENNReal.rpow_le_rpow hleC zero_le_two) hw_le
      · push Not at hx
        have hzero : sparseOpFinset ω F h x = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          simp [indicator_of_notMem (hx q hq)]
        rw [hzero, ENNReal.zero_rpow_of_pos two_pos, zero_mul]
        exact zero_le
    refine ((lintegral_mono hpt).trans_lt ?_).ne
    have hsum_meas : AEMeasurable
        (fun x => ∑ q ∈ F, (shiftedDyadicCube ω q.1 q.2).indicator w x) volume :=
      Finset.aemeasurable_fun_sum F fun q _ =>
        hw_meas.indicator (measurableSet_shiftedDyadicCube ω q.1 q.2)
    rw [lintegral_const_mul'' (f := fun x => ∑ q ∈ F, (shiftedDyadicCube ω q.1 q.2).indicator w x)
        (C ^ (2 : ℝ)) hsum_meas,
      lintegral_finset_sum_ae F fun q _ =>
        hw_meas.indicator (measurableSet_shiftedDyadicCube ω q.1 q.2)]
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_two hC_lt_top.ne) ?_
    refine ENNReal.sum_lt_top.mpr fun q hq => ?_
    rw [lintegral_indicator (measurableSet_shiftedDyadicCube ω q.1 q.2)]
    exact hw_fin q hq
  -- Self-test with `g = sparseOpFinset ω F h`
  have hpair := lintegral_sparseOpFinset_mul_le ω F hE_meas hE_sub hE_disj hE_sparse
    hw_meas hw_pos hw_fin hσ_fin hA2 hh (measurable_sparseOpFinset ω F h).aemeasurable
  have hI_sq : I * I = ∫⁻ x, sparseOpFinset ω F h x * sparseOpFinset ω F h x * w x := by
    have hsq : ∀ x, sparseOpFinset ω F h x ^ (2 : ℝ) * w x =
        sparseOpFinset ω F h x * sparseOpFinset ω F h x * w x := fun x => by
      rw [ENNReal.rpow_two, sq]
    dsimp only [I]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr hsq
  by_cases hI0 : I = 0
  · rw [hI0]; exact zero_le
  · rw [← hI_sq] at hpair
    exact (ENNReal.mul_le_mul_iff_left hI0 hI_lt_top.ne).mp hpair

/-- **Moen's sharp $A_2$ sparse operator theorem**: for any countable sparse family `𝒮` in a
shifted dyadic grid `𝒟^ω` with sparsity constant `M_s` and any weight `w` with dyadic $A_2$
characteristic at most `K_w`,
`(∫⁻ (𝒜_𝒮 h)² w)^(1/2) ≤ 8 * M_s * K_w * (∫⁻ h² w)^(1/2)`. -/
theorem lintegral_sq_sparseOp_rpow_le (ω : ι → Fin 3) (𝒮 : Set (ℤ × (ι → ℤ)))
    {E : ℤ × (ι → ℤ) → Set (ι → ℝ)} {M_s K_w : ℝ≥0∞}
    (hE_meas : ∀ q ∈ 𝒮, MeasurableSet (E q))
    (hE_sub : ∀ q ∈ 𝒮, E q ⊆ shiftedDyadicCube ω q.1 q.2)
    (hE_disj : 𝒮.PairwiseDisjoint E)
    (hE_sparse : ∀ q ∈ 𝒮, volume (shiftedDyadicCube ω q.1 q.2) ≤ M_s * volume (E q))
    {w : (ι → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x, 0 < w x ∧ w x < ∞)
    (hw_fin : ∀ q ∈ 𝒮, ∫⁻ x in shiftedDyadicCube ω q.1 q.2, w x < ∞)
    (hσ_fin : ∀ q ∈ 𝒮, ∫⁻ x in shiftedDyadicCube ω q.1 q.2, (w x)⁻¹ < ∞)
    (hA2 : ∀ q ∈ 𝒮,
      (⨍⁻ x in shiftedDyadicCube ω q.1 q.2, w x ∂volume) *
        (⨍⁻ x in shiftedDyadicCube ω q.1 q.2, (w x)⁻¹ ∂volume) ≤ K_w)
    {h : (ι → ℝ) → ℝ≥0∞} (hh : AEMeasurable h volume) :
    (∫⁻ x, sparseOp ω 𝒮 h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
      8 * M_s * K_w * (∫⁻ x, h x ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
  classical
  rcases 𝒮.eq_empty_or_nonempty with rfl | hne
  · simp [sparseOp]
  -- Enumerate `𝒮` to exhaust it by an increasing sequence of finsets `F n`
  have hne_sub : Nonempty 𝒮 := hne.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat 𝒮
  let F : ℕ → Finset (ℤ × (ι → ℤ)) := fun n => ((Finset.range n).image enum).image Subtype.val
  have hF_sub : ∀ n, (F n : Set (ℤ × (ι → ℤ))) ⊆ 𝒮 := by
    intro n q hq
    simp only [F, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range] at hq
    rcases hq with ⟨⟨q', hq'⟩, _, rfl⟩
    exact hq'
  have hF_mono : Monotone F := fun m n hmn =>
    Finset.image_subset_image (Finset.image_subset_image (Finset.range_mono hmn))
  have hsup : ∀ x, sparseOp ω 𝒮 h x = ⨆ n : ℕ, sparseOpFinset ω (F n) h x := by
    intro x
    let term : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q =>
      (⨍⁻ y in shiftedDyadicCube ω q.1 q.2, h y ∂volume) *
        (shiftedDyadicCube ω q.1 q.2).indicator 1 x
    rw [sparseOp, tsum_eq_iSup_sum]
    refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun n => ?_)
    · have hcov : ∀ q ∈ s, ∃ k : ℕ, enum k = q := fun q _ => henum q
      choose idx hidx using hcov
      set N : ℕ := s.attach.sup (fun q => idx q.val q.property) + 1
      refine le_iSup_of_le N ?_
      have hs_sub : s.image Subtype.val ⊆ F N := by
        intro q hq
        rw [Finset.mem_image] at hq
        rcases hq with ⟨q', hq's, rfl⟩
        rw [Finset.mem_image]
        refine ⟨q', ?_, rfl⟩
        rw [Finset.mem_image]
        refine ⟨idx q' hq's, Finset.mem_range.mpr ?_, hidx q' hq's⟩
        have hle : idx q' hq's ≤ s.attach.sup (fun r => idx r.val r.property) :=
          Finset.le_sup (f :=
              fun r : {r // r ∈ s} => idx r.val r.property) (Finset.mem_attach s ⟨q', hq's⟩)
        omega
      calc ∑ q ∈ s, term q.val
          = ∑ q ∈ s.image Subtype.val, term q :=
            (Finset.sum_image (f := term) fun _ _ _ _ heq => Subtype.ext heq).symm
        _ ≤ ∑ q ∈ F N, term q := Finset.sum_le_sum_of_subset hs_sub
    · set s : Finset 𝒮 := (Finset.range n).image enum
      refine le_iSup_of_le s ?_
      exact (Finset.sum_image (f := term) fun _ _ _ _ heq => Subtype.ext heq).le
  -- Replace `w` by its measurable version `w' = hw_meas.mk w` to apply `lintegral_iSup`
  set w' := hw_meas.mk w
  have hww' : w =ᵐ[volume] w' := hw_meas.ae_eq_mk
  have hw'_meas : Measurable w' := hw_meas.measurable_mk
  have hmono_fn : Monotone fun n : ℕ => fun x => sparseOpFinset ω (F n) h x ^ (2 : ℝ) * w' x := by
    intro m n hmn x
    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ zero_le_two) (w' x)
    exact Finset.sum_le_sum_of_subset (hF_mono hmn)
  have hmeas_fn : ∀ n : ℕ, Measurable fun x => sparseOpFinset ω (F n) h x ^ (2 : ℝ) * w' x :=
    fun n => ((measurable_sparseOpFinset ω (F n) h).pow_const (2 : ℝ)).mul hw'_meas
  have hsup_sq : (fun x => sparseOp ω 𝒮 h x ^ (2 : ℝ) * w' x) =
      fun x => ⨆ n : ℕ, sparseOpFinset ω (F n) h x ^ (2 : ℝ) * w' x := by
    ext x
    rw [hsup x, ENNReal.iSup_rpow_of_nonneg zero_le_two, ENNReal.iSup_mul]
  have hcongr_lhs : ∫⁻ x, sparseOp ω 𝒮 h x ^ (2 : ℝ) * w x =
      ∫⁻ x, sparseOp ω 𝒮 h x ^ (2 : ℝ) * w' x :=
    lintegral_congr_ae (hww'.mono fun x hx => by simp [hx])
  rw [hcongr_lhs, hsup_sq, lintegral_iSup hmeas_fn hmono_fn,
    ENNReal.iSup_rpow_of_nonneg (by positivity)]
  refine iSup_le fun n => ?_
  have hcongr_n : ∫⁻ x, sparseOpFinset ω (F n) h x ^ (2 : ℝ) * w' x =
      ∫⁻ x, sparseOpFinset ω (F n) h x ^ (2 : ℝ) * w x :=
    lintegral_congr_ae (hww'.symm.mono fun x hx => by simp [hx])
  rw [hcongr_n]
  exact lintegral_sq_sparseOpFinset_rpow_le ω (F n)
    (fun q hq => hE_meas q (hF_sub n hq))
    (fun q hq => hE_sub q (hF_sub n hq))
    (hE_disj.subset (hF_sub n))
    (fun q hq => hE_sparse q (hF_sub n hq))
    hw_meas hw_pos
    (fun q hq => hw_fin q (hF_sub n hq))
    (fun q hq => hσ_fin q (hF_sub n hq))
    (fun q hq => hA2 q (hF_sub n hq))
    hh

end SparseOperator

end MeasureTheory
