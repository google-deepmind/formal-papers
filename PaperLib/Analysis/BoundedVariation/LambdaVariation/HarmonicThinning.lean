module

public import PaperLib.Analysis.BoundedVariation.LambdaVariation.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Weighted Harmonic Thinning, Coloring Selection, and Interval Disjointification

This module develops the finite combinatorial infrastructure used in Dragoshanskiĭ's 2D continuity
theorem (`BVH 2 ⊆ CVH 2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `weightedHarmonicSum` and `weightedHarmonicSum2D`: 1D and 2D shifted harmonic weighted sums over
  finite index ranges, with monotonicity, concatenation (`append`), and subset restriction bounds.
* `thinning_average_bound_weighted`: the general 1D random-$R$-thinning average inequality for any
  nonnegative weight vector `w : Fin m → ℝ`.
* `coloring_selection_1d` and `coloring_selection_2d`: pigeonhole extraction of deterministic
  $R$-colorings with many heavy color classes (or 2D color pairs).
* `pigeonhole_avoidance_2d`: grid avoidance of heavy `x`- and `y`-loss rows/columns.
* `DisjointFromFamily`, `crossingSet`, `card_crossingSet_le`, and `colorBucket`: splitting an
  interval family against a fixed $R$-colored family by dropping at most `2 * m₀` crossing
  intervals.
-/

public section
noncomputable section

namespace LambdaVariation

open Set BigOperators Finset

/-! ## Weighted Harmonic Sums -/

/-- The 1D shifted harmonic weighted sum $\sum_{i=0}^{m-1} \frac{w_i}{N + i}$. -/
def weightedHarmonicSum (N : ℕ) {m : ℕ} (w : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, w i / ((N + i.val : ℕ) : ℝ)

theorem weightedHarmonicSum_def (N : ℕ) {m : ℕ} (w : Fin m → ℝ) :
    weightedHarmonicSum N w = ∑ i : Fin m, w i / ((N + i.val : ℕ) : ℝ) := by
  rfl

theorem weightedHarmonicSum_nonneg (N : ℕ) {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ weightedHarmonicSum N w :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (hw i) (by positivity)

theorem weightedHarmonicSum_anti {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hle : N₁ ≤ N₂)
    {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weightedHarmonicSum N₂ w ≤ weightedHarmonicSum N₁ w := by
  rw [weightedHarmonicSum_def, weightedHarmonicSum_def]
  refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (hw i) ?_ ?_
  · exact_mod_cast (by omega : 0 < N₁ + i.val)
  · exact_mod_cast (by omega : N₁ + i.val ≤ N₂ + i.val)

theorem weightedHarmonicSum_append (N : ℕ) {m₁ m₂ : ℕ}
    (w₁ : Fin m₁ → ℝ) (w₂ : Fin m₂ → ℝ) :
    weightedHarmonicSum N (Fin.append w₁ w₂) =
      weightedHarmonicSum N w₁ + weightedHarmonicSum (N + m₁) w₂ := by
  rw [weightedHarmonicSum_def, Fin.sum_univ_add, weightedHarmonicSum_def,
    weightedHarmonicSum_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.append_right, add_assoc]

/-- The 2D shifted harmonic weighted sum $\sum_{i,j} \frac{W_{ij}}{(N + i)(M + j)}$. -/
def weightedHarmonicSum2D (N M : ℕ) {p q : ℕ} (W : Fin p → Fin q → ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q,
    W i j / (((N + i.val : ℕ) : ℝ) * ((M + j.val : ℕ) : ℝ))

theorem weightedHarmonicSum2D_def (N M : ℕ) {p q : ℕ} (W : Fin p → Fin q → ℝ) :
    weightedHarmonicSum2D N M W =
      ∑ i : Fin p, ∑ j : Fin q,
        W i j / (((N + i.val : ℕ) : ℝ) * ((M + j.val : ℕ) : ℝ)) := by
  rfl

theorem weightedHarmonicSum2D_nonneg (N M : ℕ) {p q : ℕ} {W : Fin p → Fin q → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) : 0 ≤ weightedHarmonicSum2D N M W :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    div_nonneg (hW i j) (by positivity)

theorem weightedHarmonicSum2D_anti {N₁ N₂ M₁ M₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hM₁ : 1 ≤ M₁) (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    {p q : ℕ} {W : Fin p → Fin q → ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    weightedHarmonicSum2D N₂ M₂ W ≤ weightedHarmonicSum2D N₁ M₁ W := by
  rw [weightedHarmonicSum2D_def, weightedHarmonicSum2D_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  refine div_le_div_of_nonneg_left (hW i j) ?_ ?_
  · have : 0 < (N₁ + i.val) * (M₁ + j.val) :=
      Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  · have h1 : ((N₁ + i.val : ℕ) : ℝ) ≤ ((N₂ + i.val : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have h2 : ((M₁ + j.val : ℕ) : ℝ) ≤ ((M₂ + j.val : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Block superadditivity for 2D shifted harmonic sums: appending a bottom-right block keeps the
sum of the top-left block at shift `(1, 1)` and bottom-right block at shift `(p₁ + 1, q₁ + 1)`
bounded by the combined sum at shift `(1, 1)`. -/
theorem weightedHarmonicSum2D_block_ge {p₁ p₂ q₁ q₂ : ℕ}
    (W : Fin (p₁ + p₂) → Fin (q₁ + q₂) → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    weightedHarmonicSum2D 1 1 (fun i j ↦ W (Fin.castAdd p₂ i) (Fin.castAdd q₂ j)) +
      weightedHarmonicSum2D (p₁ + 1) (q₁ + 1)
        (fun i j ↦ W (Fin.natAdd p₁ i) (Fin.natAdd q₁ j)) ≤
      weightedHarmonicSum2D 1 1 W := by
  rw [weightedHarmonicSum2D_def]
  conv_rhs => rw [weightedHarmonicSum2D_def, Fin.sum_univ_add]
  have htop :
      ∑ i : Fin p₁, ∑ j : Fin q₁,
          W (Fin.castAdd p₂ i) (Fin.castAdd q₂ j) /
            (((1 + i.val : ℕ) : ℝ) * ((1 + j.val : ℕ) : ℝ)) ≤
        ∑ i : Fin p₁, ∑ j : Fin (q₁ + q₂),
          W (Fin.castAdd p₂ i) j /
            (((1 + (Fin.castAdd p₂ i).val : ℕ) : ℝ) * ((1 + j.val : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    refine le_add_of_le_of_nonneg ?_
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (hW _ _) (by positivity))
    refine Finset.sum_le_sum fun j _ ↦ le_of_eq ?_
    simp [Fin.val_castAdd]
  have hbot :
      weightedHarmonicSum2D (p₁ + 1) (q₁ + 1)
        (fun i j ↦ W (Fin.natAdd p₁ i) (Fin.natAdd q₁ j)) ≤
        ∑ i : Fin p₂, ∑ j : Fin (q₁ + q₂),
          W (Fin.natAdd p₁ i) j /
            (((1 + (Fin.natAdd p₁ i).val : ℕ) : ℝ) * ((1 + j.val : ℕ) : ℝ)) := by
    rw [weightedHarmonicSum2D_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    refine le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (hW _ _) (by positivity)) ?_
    refine Finset.sum_le_sum fun j _ ↦ le_of_eq ?_
    simp [Fin.val_natAdd, add_assoc, add_comm, add_left_comm]
  exact add_le_add htop hbot

/-! ## Order-Embedding Restriction Bounds -/

private theorem strictMono_fin_id_le {p m : ℕ} (e : Fin p ↪o Fin m) (r : Fin p) :
    r.val ≤ (e r).val := by
  obtain ⟨k, hk⟩ := r
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt
      (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) (e.strictMono (Nat.lt_succ_self k)))

private theorem finset_eq_image_orderEmbOfFin {m : ℕ} (S : Finset (Fin m)) :
    S = Finset.univ.image (S.orderEmbOfFin rfl) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun hk ↦ by
      have hk' : k ∈ (S : Set (Fin m)) := Finset.mem_coe.mpr hk
      rwa [← Finset.range_orderEmbOfFin S rfl] at hk',
    fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem S rfl r⟩

/-- Compressing a nonnegative 1D weighted harmonic sum to the order-preserving embedding of a
subset `S` only decreases denominators and hence increases the sum. -/
theorem weightedHarmonicSum_restrict_ge {N m : ℕ} (hN : 1 ≤ N)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin m)) :
    (∑ i ∈ S, w i / ((N + i.val : ℕ) : ℝ)) ≤
      weightedHarmonicSum N (fun r ↦ w (S.orderEmbOfFin rfl r)) := by
  let e := S.orderEmbOfFin rfl
  conv_lhs => rw [finset_eq_image_orderEmbOfFin S]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), weightedHarmonicSum_def]
  refine Finset.sum_le_sum fun r _ ↦ div_le_div_of_nonneg_left (hw (e r)) ?_ ?_
  · exact_mod_cast (by omega : 0 < N + r.val)
  · exact_mod_cast (Nat.add_le_add_left (strictMono_fin_id_le e r) N)

/-- Compressing a nonnegative 2D weighted harmonic sum to the order-preserving embeddings of
subsets `Sx` and `Sy` only decreases denominators and hence increases the sum. -/
theorem weightedHarmonicSum2D_restrict_ge {N M p q : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {W : Fin p → Fin q → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (Sx : Finset (Fin p)) (Sy : Finset (Fin q)) :
    (∑ i ∈ Sx, ∑ j ∈ Sy, W i j / (((N + i.val : ℕ) : ℝ) * ((M + j.val : ℕ) : ℝ))) ≤
      weightedHarmonicSum2D N M
        (fun r t ↦ W (Sx.orderEmbOfFin rfl r) (Sy.orderEmbOfFin rfl t)) := by
  let ex := Sx.orderEmbOfFin rfl
  let ey := Sy.orderEmbOfFin rfl
  conv_lhs =>
    rw [finset_eq_image_orderEmbOfFin Sx, Finset.sum_image (fun _ _ _ _ h ↦ ex.injective h)]
    arg 2; ext r
    rw [finset_eq_image_orderEmbOfFin Sy, Finset.sum_image (fun _ _ _ _ h ↦ ey.injective h)]
  rw [weightedHarmonicSum2D_def]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  refine div_le_div_of_nonneg_left (hW (ex r) (ey t)) ?_ ?_
  · exact_mod_cast Nat.mul_pos (by omega : 0 < N + r.val) (by omega : 0 < M + t.val)
  · have h1 : ((N + r.val : ℕ) : ℝ) ≤ ((N + (ex r).val : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_left (strictMono_fin_id_le ex r) N)
    have h2 : ((M + t.val : ℕ) : ℝ) ≤ ((M + (ey t).val : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_left (strictMono_fin_id_le ey t) M)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-! ## Weighted 1D Random-Thinning Average Inequality -/

private theorem weightedHarmonicSum_restrict_eq_rank {m : ℕ} (w : Fin m → ℝ) (N : ℕ)
    (S : Finset (Fin m)) :
    let e := S.orderEmbOfFin rfl
    weightedHarmonicSum N (fun r ↦ w (e r)) =
      ∑ i ∈ S, w i / ((N + (S.filter (· < i)).card : ℕ) : ℝ) := by
  intro e
  conv_rhs => rw [finset_eq_image_orderEmbOfFin S]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), weightedHarmonicSum_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : (Finset.univ.image e).filter (· < e r) = (Finset.Iio r).image e := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun ⟨⟨j, hj⟩, hklt⟩ ↦ ⟨j, e.lt_iff_lt.mp (hj.symm ▸ hklt), hj⟩,
      fun ⟨j, hjlt, hj⟩ ↦ ⟨⟨j, hj⟩, hj ▸ e.strictMono hjlt⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]

private theorem card_filter_eq_coord {m R : ℕ} (T : Finset (Fin m → Fin R)) (j : Fin m)
    (hT : ∀ σ ∈ T, ∀ c : Fin R, Function.update σ j c ∈ T) (c : Fin R) :
    R * (T.filter (fun σ ↦ σ j = c)).card = T.card := by
  have hsame : ∀ c' : Fin R, (T.filter (fun σ ↦ σ j = c')).card =
      (T.filter (fun σ ↦ σ j = c)).card := fun c' ↦
    Finset.card_bij (fun σ _ ↦ Function.update σ j c)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨hT σ (Finset.mem_filter.mp hσ).1 c, by simp⟩)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ funext fun k ↦ by
        by_cases h : k = j
        · subst h; exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        · have := congrFun heq k; simpa [h] using this)
      (fun τ hτ ↦ ⟨Function.update τ j c',
        Finset.mem_filter.mpr ⟨hT τ (Finset.mem_filter.mp hτ).1 c', by simp⟩,
        funext fun k ↦ by by_cases h : k = j <;> simp [h, (Finset.mem_filter.mp hτ).2]⟩)
  have hpart : T = Finset.univ.biUnion (fun c' : Fin R ↦ T.filter (fun σ ↦ σ j = c')) := by
    ext σ; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R)))
      (fun c' : Fin R ↦ T.filter (fun σ ↦ σ j = c')) := fun c₁ _ c₂ _ hne ↦ by
    change Disjoint _ _
    exact Finset.disjoint_left.mpr fun σ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun c' _ ↦ hsame c'] at hcard
  simpa using hcard.symm

/-- General 1D random-$R$-thinning inequality for any nonnegative weight vector `w : Fin m → ℝ`
and any chosen color `c : Fin R`. -/
theorem thinning_average_bound_weighted {N R m : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (c : Fin R) :
    let S : (Fin m → Fin R) → Finset (Fin m) := fun σ ↦ Finset.univ.filter (fun i ↦ σ i = c)
    weightedHarmonicSum (R * N) w ≤
      (1 / ((R : ℝ) ^ m)) *
        ∑ σ : Fin m → Fin R,
          weightedHarmonicSum N (fun r ↦ w ((S σ).orderEmbOfFin rfl r)) := by
  intro S
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRm_pos : (0 : ℝ) < (R : ℝ) ^ m := pow_pos hR_pos m
  let rk : (Fin m → Fin R) → Fin m → ℕ := fun σ i ↦ ((S σ).filter (· < i)).card
  have hswap :
      (∑ σ : Fin m → Fin R, weightedHarmonicSum N (fun r ↦ w ((S σ).orderEmbOfFin rfl r))) =
      ∑ i : Fin m, w i *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin R ↦ σ i = c),
          (((N : ℝ) + (rk σ i : ℝ))⁻¹) := by
    have h1 : ∀ σ, weightedHarmonicSum N (fun r ↦ w ((S σ).orderEmbOfFin rfl r)) =
        ∑ i : Fin m, if σ i = c then w i * ((N : ℝ) + (rk σ i : ℝ))⁻¹ else 0 := by
      intro σ
      rw [weightedHarmonicSum_restrict_eq_rank, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [S, rk, div_eq_mul_inv]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hswap, Finset.mul_sum, weightedHarmonicSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let T : Finset (Fin m → Fin R) := Finset.univ.filter (fun σ ↦ σ i = c)
  have hT_card : (R : ℝ) * (T.card : ℝ) = (R : ℝ) ^ m := by
    have hc := card_filter_eq_coord (Finset.univ : Finset (Fin m → Fin R)) i
      (fun _ _ _ ↦ Finset.mem_univ _) c
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hsum_rk : (R : ℝ) * (∑ σ ∈ T, (rk σ i : ℝ)) = (i.val : ℝ) * (T.card : ℝ) := by
    have hnat : R * (∑ σ ∈ T, rk σ i) = i.val * T.card := by
      have hrk : ∀ σ ∈ T, rk σ i = ∑ j ∈ Finset.Iio i, if σ j = c then 1 else 0 := fun σ _ ↦ by
        dsimp [rk, S]
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext j; simp [and_comm]
      rw [Finset.sum_congr rfl hrk, Finset.sum_comm, Finset.mul_sum]
      have hinner : ∀ j ∈ Finset.Iio i, R * (∑ σ ∈ T, if σ j = c then 1 else 0) = T.card := by
        intro j hj
        rw [Finset.sum_boole, Nat.cast_id]
        exact card_filter_eq_coord T j (fun σ hσ c' ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [(ne_of_lt (Finset.mem_Iio.mp hj)).symm,
            (Finset.mem_filter.mp hσ).2]⟩) c
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Fin.card_Iio, smul_eq_mul]
    exact_mod_cast hnat
  let α : ℝ := (N : ℝ) + (i.val : ℝ) / (R : ℝ)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hα_pos : 0 < α := by positivity
  have htan : ∀ σ ∈ T,
      α⁻¹ - (((N : ℝ) + (rk σ i : ℝ)) - α) * (α ^ 2)⁻¹ ≤ ((N : ℝ) + (rk σ i : ℝ))⁻¹ := by
    intro σ _
    have hb_pos : 0 < (N : ℝ) + (rk σ i : ℝ) := by positivity
    have hdiff : ((N : ℝ) + (rk σ i : ℝ))⁻¹ -
        (α⁻¹ - (((N : ℝ) + (rk σ i : ℝ)) - α) * (α ^ 2)⁻¹) =
        (((N : ℝ) + (rk σ i : ℝ)) - α) ^ 2 / (α ^ 2 * ((N : ℝ) + (rk σ i : ℝ))) := by
      field_simp; ring
    linarith [div_nonneg (sq_nonneg (((N : ℝ) + (rk σ i : ℝ)) - α))
      (mul_nonneg (sq_nonneg α) hb_pos.le)]
  have hzero : ∑ σ ∈ T, (((N : ℝ) + (rk σ i : ℝ)) - α) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    have hrk' : (∑ σ ∈ T, (rk σ i : ℝ)) = (T.card : ℝ) * ((i.val : ℝ) / (R : ℝ)) := by
      field_simp; linarith [hsum_rk]
    dsimp [α]; linarith
  have hsum_ge : (T.card : ℝ) * α⁻¹ ≤ ∑ σ ∈ T, ((N : ℝ) + (rk σ i : ℝ))⁻¹ := by
    have h1 := Finset.sum_le_sum htan
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero,
      Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hscale : (1 / (R : ℝ) ^ m) * ((T.card : ℝ) * α⁻¹) =
      (((R * N + i.val : ℕ) : ℝ))⁻¹ := by
    have hTR : (T.card : ℝ) / (R : ℝ) ^ m = 1 / (R : ℝ) := by
      rw [div_eq_div_iff hRm_pos.ne' hR_pos.ne']; linarith [hT_card]
    calc
      _ = ((T.card : ℝ) / (R : ℝ) ^ m) * α⁻¹ := by ring
      _ = (1 / (R : ℝ)) * α⁻¹ := by rw [hTR]
      _ = ((R : ℝ) * α)⁻¹ := by field_simp
      _ = (((R * N + i.val : ℕ) : ℝ))⁻¹ := by congr 1; dsimp [α]; push_cast; field_simp
  have hcoeff := hscale ▸ mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  calc
    w i / (((R * N + i.val : ℕ) : ℝ))
      = w i * (((R * N + i.val : ℕ) : ℝ))⁻¹ := div_eq_mul_inv _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoeff (hw i)
    _ = _ := by ring

/-! ## Deterministic Coloring Selection & 2D Grid Avoidance -/

/-- From a 1D weighted harmonic sum exceeding `ε` at shift `R * N`, select a single $R$-coloring
`σ` having at least `(R * ε) / (2 * C)` heavy color classes of weight at least `ε / 2` at shift
`N`. -/
theorem coloring_selection_1d {N R m : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hgt : ε < weightedHarmonicSum (R * N) w)
    (hbd : ∀ T : Finset (Fin m),
      weightedHarmonicSum N (fun r ↦ w (T.orderEmbOfFin rfl r)) ≤ C) :
    ∃ (σ : Fin m → Fin R) (G : Finset (Fin R)),
      (∀ c ∈ G, ε / 2 ≤
        weightedHarmonicSum N
          (fun r ↦ w ((Finset.univ.filter (fun i ↦ σ i = c)).orderEmbOfFin rfl r))) ∧
      (R : ℝ) * ε / (2 * C) ≤ (G.card : ℝ) := by
  let S : (Fin m → Fin R) → Fin R → Finset (Fin m) :=
    fun σ c ↦ Finset.univ.filter (fun i ↦ σ i = c)
  let V : (Fin m → Fin R) → Fin R → ℝ :=
    fun σ c ↦ weightedHarmonicSum N (fun r ↦ w ((S σ c).orderEmbOfFin rfl r))
  have : NeZero R := ⟨by omega⟩
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRm_pos : (0 : ℝ) < (R : ℝ) ^ m := pow_pos hR_pos m
  have havg_c : ∀ c : Fin R, (R : ℝ) ^ m * ε < ∑ σ : Fin m → Fin R, V σ c := fun c ↦ by
    have h1 := hgt.trans_le (thinning_average_bound_weighted hN hR w hw c)
    have h2 := mul_lt_mul_of_pos_left h1 hRm_pos
    have h3 : (R : ℝ) ^ m * ((1 / (R : ℝ) ^ m) * ∑ σ, V σ c) = ∑ σ, V σ c := by
      have := hRm_pos.ne'; field_simp
    linarith
  have hsum_all : (R : ℝ) ^ m * ((R : ℝ) * ε) <
      ∑ σ : Fin m → Fin R, ∑ c : Fin R, V σ c := by
    rw [Finset.sum_comm]
    calc
      (R : ℝ) ^ m * ((R : ℝ) * ε) = ∑ _c : Fin R, ((R : ℝ) ^ m * ε) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ < ∑ c : Fin R, ∑ σ : Fin m → Fin R, V σ c :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ havg_c c
  have hex : ∃ σ : Fin m → Fin R, (R : ℝ) * ε < ∑ c : Fin R, V σ c := by
    by_contra hcon; push Not at hcon
    have hcard : ((Finset.univ : Finset (Fin m → Fin R)).card : ℝ) = (R : ℝ) ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      push_cast; rfl
    have hle : ∑ σ : Fin m → Fin R, ∑ c : Fin R, V σ c ≤ (R : ℝ) ^ m * ((R : ℝ) * ε) := by
      calc
        _ ≤ ∑ _σ : Fin m → Fin R, ((R : ℝ) * ε) := Finset.sum_le_sum fun σ _ ↦ hcon σ
        _ = (R : ℝ) ^ m * ((R : ℝ) * ε) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    linarith
  rcases hex with ⟨σ, hσ⟩
  let G : Finset (Fin R) := Finset.univ.filter (fun c ↦ ε / 2 ≤ V σ c)
  have hpart : ∑ c : Fin R, V σ c = (∑ c ∈ G, V σ c) + ∑ c ∈ Finset.univ \ G, V σ c := by
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    congr 1
    ext c
    simp [G]
  have hG_bd : ∑ c ∈ G, V σ c ≤ (G.card : ℝ) * C := by
    calc
      _ ≤ ∑ _c ∈ G, C := Finset.sum_le_sum fun c _ ↦ hbd (S σ c)
      _ = (G.card : ℝ) * C := by simp
  have hGc_bd : ∑ c ∈ Finset.univ \ G, V σ c ≤ (R : ℝ) * (ε / 2) := by
    have hle_R : ((Finset.univ \ G).card : ℝ) ≤ R := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ \ G)).trans (by simp)
    calc
      _ ≤ ∑ _c ∈ Finset.univ \ G, (ε / 2) := Finset.sum_le_sum fun c hc ↦ by
            have := (Finset.mem_sdiff.mp hc).2
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this.le
      _ = ((Finset.univ \ G).card : ℝ) * (ε / 2) := by simp
      _ ≤ (R : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_right hle_R (by positivity)
  have hR_half : (R : ℝ) * ε / 2 ≤ (G.card : ℝ) * C := by linarith
  refine ⟨σ, G, fun c hc ↦ (Finset.mem_filter.mp hc).2, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 2 * C)]
  linarith

/-- From a 2D weighted harmonic sum exceeding `ε` at shifts `(R * N, R * M)`, select
$R$-colorings `σx, σy` with at least `(R^2 * ε) / (2 * C)` heavy color pairs `(cx, cy)` of
weight at least `ε / 2` at shifts `(N, M)`. -/
theorem coloring_selection_2d {N M R p q : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hR : 1 ≤ R)
    {W : Fin p → Fin q → ℝ} (hW : ∀ i j, 0 ≤ W i j) {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hgt : ε < weightedHarmonicSum2D (R * N) (R * M) W)
    (hbd : ∀ (Tx : Finset (Fin p)) (Ty : Finset (Fin q)),
      weightedHarmonicSum2D N M
        (fun r t ↦ W (Tx.orderEmbOfFin rfl r) (Ty.orderEmbOfFin rfl t)) ≤ C) :
    ∃ (σx : Fin p → Fin R) (σy : Fin q → Fin R) (G : Finset (Fin R × Fin R)),
      (∀ pair ∈ G, ε / 2 ≤
        weightedHarmonicSum2D N M
          (fun r t ↦
            W ((Finset.univ.filter (fun i ↦ σx i = pair.1)).orderEmbOfFin rfl r)
              ((Finset.univ.filter (fun j ↦ σy j = pair.2)).orderEmbOfFin rfl t))) ∧
      ((R : ℝ) ^ 2 * ε) / (2 * C) ≤ (G.card : ℝ) := by
  have : NeZero R := ⟨by omega⟩
  let Sx : (Fin p → Fin R) → Fin R → Finset (Fin p) :=
    fun σx cx ↦ Finset.univ.filter (fun i ↦ σx i = cx)
  let Sy : (Fin q → Fin R) → Fin R → Finset (Fin q) :=
    fun σy cy ↦ Finset.univ.filter (fun j ↦ σy j = cy)
  let V : (Fin p → Fin R) → (Fin q → Fin R) → Fin R → Fin R → ℝ :=
    fun σx σy cx cy ↦ weightedHarmonicSum2D N M
      (fun r t ↦ W ((Sx σx cx).orderEmbOfFin rfl r) ((Sy σy cy).orderEmbOfFin rfl t))
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRp_pos : (0 : ℝ) < (R : ℝ) ^ p := pow_pos hR_pos p
  have hRq_pos : (0 : ℝ) < (R : ℝ) ^ q := pow_pos hR_pos q
  have hRpq_pos : (0 : ℝ) < (R : ℝ) ^ (p + q) := pow_pos hR_pos (p + q)
  have havg_pair : ∀ cx cy : Fin R,
      (R : ℝ) ^ (p + q) * ε < ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R, V σx σy cx cy := by
    intro cx cy
    let a : Fin p → ℝ := fun i ↦ ∑ j : Fin q, W i j / ((R * M + j.val : ℕ) : ℝ)
    have ha_nn : ∀ i, 0 ≤ a i :=
      fun i ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (hW i j) (by positivity)
    have hsum_a : weightedHarmonicSum (R * N) a = weightedHarmonicSum2D (R * N) (R * M) W := by
      rw [weightedHarmonicSum_def, weightedHarmonicSum2D_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, div_div, mul_comm
        (((R : ℝ) * (M : ℝ) + (j.val : ℝ)))]
    have hthin_x := hgt.trans_le (hsum_a ▸ thinning_average_bound_weighted hN hR a ha_nn cx)
    have hstep_y : ∀ σx : Fin p → Fin R,
        weightedHarmonicSum N (fun r ↦ a ((Sx σx cx).orderEmbOfFin rfl r)) ≤
          (1 / (R : ℝ) ^ q) * ∑ σy : Fin q → Fin R, V σx σy cx cy := fun σx ↦ by
      let b : Fin q → ℝ := fun j ↦
        ∑ r : Fin (Sx σx cx).card, W ((Sx σx cx).orderEmbOfFin rfl r) j / ((N + r.val : ℕ) : ℝ)
      have hb_nn : ∀ j, 0 ≤ b j :=
        fun j ↦ Finset.sum_nonneg fun r _ ↦ div_nonneg (hW _ _) (by positivity)
      have hLHS : weightedHarmonicSum N (fun r ↦ a ((Sx σx cx).orderEmbOfFin rfl r)) =
          weightedHarmonicSum (R * M) b := by
        rw [weightedHarmonicSum_def, weightedHarmonicSum_def]
        simp_rw [a, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [div_div, div_div]
        congr 1
        push_cast; ring
      have hRHS : ∀ σy : Fin q → Fin R,
          weightedHarmonicSum M (fun t ↦ b ((Sy σy cy).orderEmbOfFin rfl t)) =
            V σx σy cx cy := fun σy ↦ by
        rw [weightedHarmonicSum_def]
        dsimp only [V]
        rw [weightedHarmonicSum2D_def]
        simp only [b, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Nat.cast_add, Nat.cast_add, div_div]
      calc
        weightedHarmonicSum N (fun r ↦ a ((Sx σx cx).orderEmbOfFin rfl r))
          = weightedHarmonicSum (R * M) b := hLHS
        _ ≤ (1 / (R : ℝ) ^ q) * ∑ σy : Fin q → Fin R,
              weightedHarmonicSum M (fun t ↦ b ((Sy σy cy).orderEmbOfFin rfl t)) :=
            thinning_average_bound_weighted hM hR b hb_nn cy
        _ = (1 / (R : ℝ) ^ q) * ∑ σy : Fin q → Fin R, V σx σy cx cy := by
            simp_rw [hRHS]
    have hcomb : ε < (1 / (R : ℝ) ^ (p + q)) *
        ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R, V σx σy cx cy := by
      calc
        ε < (1 / (R : ℝ) ^ p) * ∑ σx : Fin p → Fin R,
              weightedHarmonicSum N (fun r ↦ a ((Sx σx cx).orderEmbOfFin rfl r)) := hthin_x
        _ ≤ (1 / (R : ℝ) ^ p) * ∑ σx : Fin p → Fin R,
              ((1 / (R : ℝ) ^ q) * ∑ σy : Fin q → Fin R, V σx σy cx cy) := by
            gcongr with σx _
            exact hstep_y σx
        _ = (1 / (R : ℝ) ^ (p + q)) *
              ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R, V σx σy cx cy := by
            rw [← Finset.mul_sum, ← mul_assoc, pow_add]; ring
    have hmul := mul_lt_mul_of_pos_left hcomb hRpq_pos
    have hsimp : (R : ℝ) ^ (p + q) * ((1 / (R : ℝ) ^ (p + q)) *
        ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R, V σx σy cx cy) =
        ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R, V σx σy cx cy := by
      have := hRpq_pos.ne'; field_simp
    linarith
  have hsum_all : (R : ℝ) ^ (p + q) * ((R : ℝ) ^ 2 * ε) <
      ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R,
        ∑ pair : Fin R × Fin R, V σx σy pair.1 pair.2 := by
    have hswap1 :
        (∑ pair : Fin R × Fin R, ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R,
          V σx σy pair.1 pair.2) =
        ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R,
          ∑ pair : Fin R × Fin R, V σx σy pair.1 pair.2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σx _ ↦ ?_
      rw [Finset.sum_comm]
    rw [← hswap1]
    have hcard_sq : ((Finset.univ : Finset (Fin R × Fin R)).card : ℝ) = (R : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      push_cast; ring
    calc
      (R : ℝ) ^ (p + q) * ((R : ℝ) ^ 2 * ε)
        = ∑ _pair : Fin R × Fin R, ((R : ℝ) ^ (p + q) * ε) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_sq]; ring
      _ < ∑ pair : Fin R × Fin R, ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R,
            V σx σy pair.1 pair.2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun pair _ ↦ havg_pair pair.1 pair.2
  have hex : ∃ (σx : Fin p → Fin R) (σy : Fin q → Fin R),
      (R : ℝ) ^ 2 * ε < ∑ pair : Fin R × Fin R, V σx σy pair.1 pair.2 := by
    by_contra hcon; push Not at hcon
    have hle :
        ∑ σx : Fin p → Fin R, ∑ σy : Fin q → Fin R,
          ∑ pair : Fin R × Fin R, V σx σy pair.1 pair.2 ≤
        (R : ℝ) ^ (p + q) * ((R : ℝ) ^ 2 * ε) := by
      calc
        _ ≤ ∑ _σx : Fin p → Fin R, ∑ _σy : Fin q → Fin R, ((R : ℝ) ^ 2 * ε) :=
            Finset.sum_le_sum fun σx _ ↦ Finset.sum_le_sum fun σy _ ↦ hcon σx σy
        _ = (R : ℝ) ^ p * ((R : ℝ) ^ q * ((R : ℝ) ^ 2 * ε)) := by
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
              Fintype.card_fin]
            push_cast; rfl
        _ = (R : ℝ) ^ (p + q) * ((R : ℝ) ^ 2 * ε) := by rw [pow_add]; ring
    linarith
  rcases hex with ⟨σx, σy, hσ⟩
  let G : Finset (Fin R × Fin R) := Finset.univ.filter (fun pair ↦ ε / 2 ≤ V σx σy pair.1 pair.2)
  have hpart :
      ∑ pair : Fin R × Fin R, V σx σy pair.1 pair.2 =
        (∑ pair ∈ G, V σx σy pair.1 pair.2) +
          ∑ pair ∈ Finset.univ \ G, V σx σy pair.1 pair.2 := by
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    congr 1; ext pair; simp [G]
  have hG_bd : ∑ pair ∈ G, V σx σy pair.1 pair.2 ≤ (G.card : ℝ) * C := by
    calc
      _ ≤ ∑ _pair ∈ G, C := Finset.sum_le_sum fun pair _ ↦ hbd (Sx σx pair.1) (Sy σy pair.2)
      _ = (G.card : ℝ) * C := by simp
  have hGc_bd : ∑ pair ∈ Finset.univ \ G, V σx σy pair.1 pair.2 ≤ (R : ℝ) ^ 2 * (ε / 2) := by
    have hle_R2 : ((Finset.univ \ G).card : ℝ) ≤ (R : ℝ) ^ 2 := by
      have hcard_u : (Finset.univ : Finset (Fin R × Fin R)).card = R ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
      exact_mod_cast (Finset.card_le_univ (Finset.univ \ G)).trans hcard_u.le
    calc
      _ ≤ ∑ _pair ∈ Finset.univ \ G, (ε / 2) := Finset.sum_le_sum fun pair hp ↦ by
            have := (Finset.mem_sdiff.mp hp).2
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this.le
      _ = ((Finset.univ \ G).card : ℝ) * (ε / 2) := by simp
      _ ≤ (R : ℝ) ^ 2 * (ε / 2) := mul_le_mul_of_nonneg_right hle_R2 (by positivity)
  have hR2_half : (R : ℝ) ^ 2 * ε / 2 ≤ (G.card : ℝ) * C := by linarith
  refine ⟨σx, σy, G, fun pair hp ↦ (Finset.mem_filter.mp hp).2, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 2 * C)]
  linarith

/-- 2D grid avoidance: inside a dense subset `G ⊆ Fin R × Fin R`, if row losses and column
losses each sum to at most `C` and `2 * R * (C / δ) < G.card`, there is a pair in `G` whose
row and column losses are both at most `δ`. -/
theorem pigeonhole_avoidance_2d {R : ℕ} (G : Finset (Fin R × Fin R))
    {lossX lossY : Fin R → ℝ} (hx0 : ∀ c, 0 ≤ lossX c) (hy0 : ∀ c, 0 ≤ lossY c)
    {C δ : ℝ} (hδ : 0 < δ)
    (hxSum : ∑ c : Fin R, lossX c ≤ C) (hySum : ∑ c : Fin R, lossY c ≤ C)
    (hG : 2 * (R : ℝ) * (C / δ) < (G.card : ℝ)) :
    ∃ pair ∈ G, lossX pair.1 ≤ δ ∧ lossY pair.2 ≤ δ := by
  let Bx : Finset (Fin R) := Finset.univ.filter (fun c ↦ δ < lossX c)
  let By : Finset (Fin R) := Finset.univ.filter (fun c ↦ δ < lossY c)
  have hBx_le : (Bx.card : ℝ) ≤ C / δ := by
    have h1 : (Bx.card : ℝ) * δ ≤ ∑ c ∈ Bx, lossX c := by
      calc
        (Bx.card : ℝ) * δ = ∑ _c ∈ Bx, δ := by simp
        _ ≤ ∑ c ∈ Bx, lossX c := Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2.le
    have h2 : ∑ c ∈ Bx, lossX c ≤ ∑ c : Fin R, lossX c :=
      Finset.sum_le_univ_sum_of_nonneg hx0
    exact (le_div_iff₀ hδ).mpr (h1.trans (h2.trans hxSum))
  have hBy_le : (By.card : ℝ) ≤ C / δ := by
    have h1 : (By.card : ℝ) * δ ≤ ∑ c ∈ By, lossY c := by
      calc
        (By.card : ℝ) * δ = ∑ _c ∈ By, δ := by simp
        _ ≤ ∑ c ∈ By, lossY c := Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2.le
    have h2 : ∑ c ∈ By, lossY c ≤ ∑ c : Fin R, lossY c :=
      Finset.sum_le_univ_sum_of_nonneg hy0
    exact (le_div_iff₀ hδ).mpr (h1.trans (h2.trans hySum))
  let Bad : Finset (Fin R × Fin R) :=
    (Bx ×ˢ (Finset.univ : Finset (Fin R))) ∪ ((Finset.univ : Finset (Fin R)) ×ˢ By)
  have hBad_card : (Bad.card : ℝ) ≤ 2 * (R : ℝ) * (C / δ) := by
    have h1 : (Bad.card : ℝ) ≤
        ((Bx ×ˢ (Finset.univ : Finset (Fin R))).card : ℝ) +
          (((Finset.univ : Finset (Fin R)) ×ˢ By).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    push_cast at h1
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith
  have hdiff : (G \ Bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : G ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (G.card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    linarith
  rcases hdiff with ⟨pair, hpair⟩
  rw [Finset.mem_sdiff] at hpair
  refine ⟨pair, hpair.1, ?_, ?_⟩
  · by_contra hcon; push Not at hcon
    exact hpair.2 (Finset.mem_union_left _ (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩, Finset.mem_univ _⟩))
  · by_contra hcon; push Not at hcon
    exact hpair.2 (Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩⟩))

/-! ## Interval Family Appending, Crossing Bounds, and Disjointification -/

/-- Disjointness of every open interval in `(a, b)` from every open interval in `(a₀, b₀)`. -/
def DisjointFromFamily {m₀ m : ℕ} (a₀ b₀ : Fin m₀ → ℝ) (a b : Fin m → ℝ) : Prop :=
  ∀ (i : Fin m₀) (j : Fin m), Disjoint (Set.Ioo (a₀ i) (b₀ i)) (Set.Ioo (a j) (b j))

@[simp]
theorem disjointFromFamily_iff {m₀ m : ℕ} {a₀ b₀ : Fin m₀ → ℝ} {a b : Fin m → ℝ} :
    DisjointFromFamily a₀ b₀ a b ↔
      ∀ (i : Fin m₀) (j : Fin m), Disjoint (Set.Ioo (a₀ i) (b₀ i)) (Set.Ioo (a j) (b j)) := by
  rfl

/-- Appending two mutually disjoint torus interval families produces a torus interval family. -/
theorem IsTorusIntervalFamily.append {m₁ m₂ : ℕ} {a₁ b₁ : Fin m₁ → ℝ} {a₂ b₂ : Fin m₂ → ℝ}
    (h₁ : IsTorusIntervalFamily m₁ a₁ b₁) (h₂ : IsTorusIntervalFamily m₂ a₂ b₂)
    (hdisj : DisjointFromFamily a₁ b₁ a₂ b₂) :
    IsTorusIntervalFamily (m₁ + m₂) (Fin.append a₁ a₂) (Fin.append b₁ b₂) := by
  rw [isTorusIntervalFamily_iff] at h₁ h₂ ⊢
  refine ⟨Fin.addCases (fun i ↦ by simpa [Fin.append_left] using h₁.1 i)
    (fun j ↦ by simpa [Fin.append_right] using h₂.1 j), fun i j ↦ ?_⟩
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ hij ↦ ?_) (fun j₂ hij ↦ ?_) j
  · simp only [Fin.append_left]
    exact h₁.2 (fun h ↦ hij (by rw [h]))
  · simp only [Fin.append_left, Fin.append_right]
    exact hdisj i₁ j₂
  · simp only [Fin.append_left, Fin.append_right]
    exact (hdisj j₁ i₂).symm
  · simp only [Fin.append_right]
    exact h₂.2 (fun h ↦ hij (by rw [h]))

/-- Restricting a torus interval family to a subset `S` via its order-preserving embedding yields
a torus interval family of length `S.card`. -/
theorem IsTorusIntervalFamily.restrict {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) (S : Finset (Fin m)) :
    let e := S.orderEmbOfFin rfl
    IsTorusIntervalFamily S.card (fun r ↦ a (e r)) (fun r ↦ b (e r)) := by
  intro e
  rw [isTorusIntervalFamily_iff] at hab ⊢
  exact ⟨fun r ↦ hab.1 (e r), fun _ _ hij ↦ hab.2 (fun h ↦ hij (e.injective h))⟩

/-- Indices `j : Fin m` whose open interval `(a j, b j)` contains an endpoint of `(a₀, b₀)`. -/
def crossingSet {m₀ m : ℕ} (a₀ b₀ : Fin m₀ → ℝ) (a b : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ ∃ i : Fin m₀,
    a₀ i ∈ Set.Ioo (a j) (b j) ∨ b₀ i ∈ Set.Ioo (a j) (b j))

/-- At most `2 * m₀` pairwise disjoint open intervals `(a j, b j)` can contain an endpoint of
`(a₀, b₀)` in their open interior. -/
theorem card_crossingSet_le {m₀ m : ℕ} (a₀ b₀ : Fin m₀ → ℝ) {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) :
    (crossingSet a₀ b₀ a b).card ≤ 2 * m₀ := by
  classical
  by_cases hm₀ : m₀ = 0
  · subst hm₀
    have hemp : crossingSet a₀ b₀ a b = ∅ := by
      ext j; simp [crossingSet]
    simp [hemp]
  · have hpos : 0 < m₀ := Nat.pos_of_ne_zero hm₀
    rw [isTorusIntervalFamily_iff] at hab
    let P₁ : Fin m → Prop := fun j ↦ ∃ i : Fin m₀, a₀ i ∈ Set.Ioo (a j) (b j)
    let P₂ : Fin m → Prop := fun j ↦ ∃ i : Fin m₀, b₀ i ∈ Set.Ioo (a j) (b j)
    let f : Fin m → Fin m₀ ⊕ Fin m₀ := fun j ↦
      if h : P₁ j then Sum.inl (Classical.choose h)
      else if h' : P₂ j then Sum.inr (Classical.choose h')
      else Sum.inl ⟨0, hpos⟩
    have hinj : Set.InjOn f (crossingSet a₀ b₀ a b : Set (Fin m)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, crossingSet, Finset.mem_filter, Finset.mem_univ, true_and]
        at hj₁ hj₂
      by_contra hne
      have hdisj := Set.disjoint_left.mp (hab.2 hne)
      by_cases h₁ : P₁ j₁
      · have hf₁ : f j₁ = Sum.inl (Classical.choose h₁) :=
          dite_eq_left_of_eq_true (eq_true h₁)
        by_cases h₂ : P₁ j₂
        · have hf₂ : f j₂ = Sum.inl (Classical.choose h₂) :=
            dite_eq_left_of_eq_true (eq_true h₂)
          rw [hf₁, hf₂] at heq
          have hic : Classical.choose h₁ = Classical.choose h₂ := Sum.inl.inj heq
          exact hdisj (Classical.choose_spec h₁) (hic ▸ Classical.choose_spec h₂)
        · rcases hj₂ with ⟨i₂, hi₂ | hi₂⟩
          · exact absurd ⟨i₂, hi₂⟩ h₂
          · have h₂' : P₂ j₂ := ⟨i₂, hi₂⟩
            have hf₂ : f j₂ = Sum.inr (Classical.choose h₂') := by
              dsimp only [f]
              rw [dite_eq_right_of_eq_false (eq_false h₂), dite_eq_left_of_eq_true (eq_true h₂')]
            rw [hf₁, hf₂] at heq
            cases heq
      · rcases hj₁ with ⟨i₁, hi₁ | hi₁⟩
        · exact absurd ⟨i₁, hi₁⟩ h₁
        · have h₁' : P₂ j₁ := ⟨i₁, hi₁⟩
          have hf₁ : f j₁ = Sum.inr (Classical.choose h₁') := by
            dsimp only [f]
            rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_left_of_eq_true (eq_true h₁')]
          by_cases h₂ : P₁ j₂
          · have hf₂ : f j₂ = Sum.inl (Classical.choose h₂) :=
              dite_eq_left_of_eq_true (eq_true h₂)
            rw [hf₁, hf₂] at heq
            cases heq
          · rcases hj₂ with ⟨i₂, hi₂ | hi₂⟩
            · exact absurd ⟨i₂, hi₂⟩ h₂
            · have h₂' : P₂ j₂ := ⟨i₂, hi₂⟩
              have hf₂ : f j₂ = Sum.inr (Classical.choose h₂') := by
                dsimp only [f]
                rw [dite_eq_right_of_eq_false (eq_false h₂), dite_eq_left_of_eq_true (eq_true h₂')]
              rw [hf₁, hf₂] at heq
              have hic : Classical.choose h₁' = Classical.choose h₂' := Sum.inr.inj heq
              exact hdisj (Classical.choose_spec h₁') (hic ▸ Classical.choose_spec h₂')
    have hle := Finset.card_le_card_of_injOn f
      (fun j _ ↦ Finset.mem_coe.mpr (Finset.mem_univ (f j))) hinj
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hle
    omega

/-- Any non-crossing open interval `(a j, b j)` that intersects `(a₀ i, b₀ i)` is contained in
the closed interval `[a₀ i, b₀ i]`. -/
theorem subset_of_not_crossing_of_not_disjoint {m₀ m : ℕ} {a₀ b₀ : Fin m₀ → ℝ}
    {a b : Fin m → ℝ} {j : Fin m} (hj : j ∉ crossingSet a₀ b₀ a b)
    {i : Fin m₀} (hnd : ¬ Disjoint (Set.Ioo (a₀ i) (b₀ i)) (Set.Ioo (a j) (b j))) :
    a₀ i ≤ a j ∧ b j ≤ b₀ i := by
  simp only [crossingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_or] at hj
  rw [Set.not_disjoint_iff] at hnd
  rcases hnd with ⟨t, ⟨ht1, ht2⟩, ⟨ht3, ht4⟩⟩
  constructor
  · by_contra hlt; push Not at hlt
    exact (hj i).1 ⟨hlt, ht1.trans ht4⟩
  · by_contra hlt; push Not at hlt
    exact (hj i).2 ⟨ht3.trans ht2, hlt⟩

/-- Partition of the non-crossing indices `(Finset.univ \ crossingSet a₀ b₀ a b)` by which color
`c : Fin R` under `σ : Fin m₀ → Fin R` their open interval hits. -/
def colorBucket {m₀ m R : ℕ} (a₀ b₀ : Fin m₀ → ℝ) (σ : Fin m₀ → Fin R)
    (a b : Fin m → ℝ) (c : Fin R) : Finset (Fin m) := by
  classical
  exact (Finset.univ \ crossingSet a₀ b₀ a b).filter
    (fun j ↦ ∃ i : Fin m₀, σ i = c ∧ ¬ Disjoint (Set.Ioo (a₀ i) (b₀ i)) (Set.Ioo (a j) (b j)))

@[simp]
theorem mem_colorBucket_iff {m₀ m R : ℕ} {a₀ b₀ : Fin m₀ → ℝ} {σ : Fin m₀ → Fin R}
    {a b : Fin m → ℝ} {c : Fin R} {j : Fin m} :
    j ∈ colorBucket a₀ b₀ σ a b c ↔
      j ∉ crossingSet a₀ b₀ a b ∧
        ∃ i : Fin m₀, σ i = c ∧ ¬ Disjoint (Set.Ioo (a₀ i) (b₀ i)) (Set.Ioo (a j) (b j)) := by
  classical
  simp [colorBucket]

/-- The color buckets `colorBucket a₀ b₀ σ a b c` for distinct colors `c : Fin R` are pairwise
disjoint whenever `(a₀, b₀)` and `(a, b)` are torus interval families. -/
theorem pairwiseDisjoint_colorBucket {m₀ m R : ℕ} {a₀ b₀ : Fin m₀ → ℝ}
    (ha₀ : IsTorusIntervalFamily m₀ a₀ b₀) (σ : Fin m₀ → Fin R)
    {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R)))
      (colorBucket a₀ b₀ σ a b) := by
  intro c₁ _ c₂ _ hne
  change Disjoint (colorBucket a₀ b₀ σ a b c₁) (colorBucket a₀ b₀ σ a b c₂)
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_colorBucket_iff] at hj₁ hj₂
  rcases hj₁.2 with ⟨i₁, hσ₁, hnd₁⟩
  rcases hj₂.2 with ⟨i₂, hσ₂, hnd₂⟩
  have hsub₁ := subset_of_not_crossing_of_not_disjoint hj₁.1 hnd₁
  have hsub₂ := subset_of_not_crossing_of_not_disjoint hj₂.1 hnd₂
  have hj_lt : a j < b j := ((isTorusIntervalFamily_iff.mp hab).1 j).2.1
  have hm₁ : (a j + b j) / 2 ∈ Set.Ioo (a₀ i₁) (b₀ i₁) :=
    ⟨by linarith [hsub₁.1, hj_lt], by linarith [hsub₁.2, hj_lt]⟩
  have hm₂ : (a j + b j) / 2 ∈ Set.Ioo (a₀ i₂) (b₀ i₂) :=
    ⟨by linarith [hsub₂.1, hj_lt], by linarith [hsub₂.2, hj_lt]⟩
  have hi_eq : i₁ = i₂ := by
    by_contra hine
    exact Set.disjoint_left.mp ((isTorusIntervalFamily_iff.mp ha₀).2 hine) hm₁ hm₂
  exact hne (hσ₁.symm.trans (hi_eq ▸ hσ₂))

/-- Removing all crossing intervals and the color bucket for color `c` leaves a subfamily disjoint
from the `c`-colored subfamily of `(a₀, b₀)`. -/
theorem disjointFromFamily_colorSdiff {m₀ m R : ℕ} (a₀ b₀ : Fin m₀ → ℝ)
    (σ : Fin m₀ → Fin R) (a b : Fin m → ℝ) (c : Fin R) :
    let Sc := Finset.univ.filter (fun i : Fin m₀ ↦ σ i = c)
    let ec := Sc.orderEmbOfFin rfl
    let Surv := (Finset.univ \ crossingSet a₀ b₀ a b) \ colorBucket a₀ b₀ σ a b c
    let e := Surv.orderEmbOfFin rfl
    DisjointFromFamily (fun r ↦ a₀ (ec r)) (fun r ↦ b₀ (ec r))
      (fun t ↦ a (e t)) (fun t ↦ b (e t)) := by
  intro Sc ec Surv e r t
  have hr : ec r ∈ Sc := Finset.orderEmbOfFin_mem Sc rfl r
  have ht : e t ∈ Surv := Finset.orderEmbOfFin_mem Surv rfl t
  have hc : σ (ec r) = c := (Finset.mem_filter.mp hr).2
  have hnot : e t ∉ colorBucket a₀ b₀ σ a b c := (Finset.mem_sdiff.mp ht).2
  have hsurv : e t ∈ Finset.univ \ crossingSet a₀ b₀ a b := (Finset.mem_sdiff.mp ht).1
  by_contra hnd
  exact hnot (mem_colorBucket_iff.mpr ⟨(Finset.mem_sdiff.mp hsurv).2, ec r, hc, hnd⟩)

end LambdaVariation

end
end

