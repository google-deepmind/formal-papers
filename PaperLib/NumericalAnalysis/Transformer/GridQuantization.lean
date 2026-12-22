module

public import PaperLib.NumericalAnalysis.NeuralNetwork.TableLookup
public import PaperLib.NumericalAnalysis.Transformer.PiecewiseLinearBlocks

/-!
# Coordinatewise Grid Quantization and Base-`K` Out-of-Bounds Token Packing

This module builds the coordinatewise grid quantizer and token-level base-`K` out-of-bounds
aggregator out of width-`4` residual `relu` feed-forward blocks (`FeedForwardSublayer d 4`):

1. **Good bins and bad transition strips (`goodBin`, `badCoordStrip`)**: partitions `[-B, B]` into
   `K` interior subintervals `goodBin B K η k` (`k < K`) separated by `η`-width transition strips
   `badCoordStrip B K η` of total Lebesgue measure at most `(K + 1) * η`, proving the grid
   error bound `abs_sub_gridPoint_le_of_mem_goodBin` and trichotomy
   `mem_goodBin_or_abs_ge_of_notMem_badCoordStrip`.
2. **Coordinatewise quantizer (`quantizeOOBVal`, `coordQuantizeFFNs`, `allCoordsQuantizeFFNs`)**:
   maps every `goodBin B K η k` to `(k : ℝ)`, out-of-bounds coordinates `|x r| ≥ B + η` to
   `quantizeOOBVal B K > K`, and all of `ℝ^d` coordinatewise into `[0, quantizeOOBVal B K]`.
3. **Tokenwise base-`K` packing and out-of-bounds sentinel (`tokenPackOOBFFNs`)**: aggregates
   quantized coordinates into `1 + flatGridIndex K k ∈ {1, ..., K ^ d}` in coordinate `0` when
   every coordinate is a grid digit `< K`, collapses any out-of-bounds token (`∃ r₀, K ≤ x r₀`)
   to `10000 * (K ^ d) ^ 2` in coordinate `0`, and preserves `[1, 10000 * (K ^ d) ^ 2]` globally
   on nonnegative inputs while leaving coordinates `r ≠ ⟨0, hd⟩` invariant.

## Main declarations

- `NeuralNetwork.goodBin`, `NeuralNetwork.goodBin_subset_Icc`,
  `NeuralNetwork.abs_sub_gridPoint_le_of_mem_goodBin`, `NeuralNetwork.badCoordStrip`,
  `NeuralNetwork.measurableSet_badCoordStrip`, `NeuralNetwork.volume_badCoordStrip_le`,
  `NeuralNetwork.mem_goodBin_or_abs_ge_of_notMem_badCoordStrip`.
- `NeuralNetwork.quantizeOOBVal`, `NeuralNetwork.lt_quantizeOOBVal`,
  `NeuralNetwork.coordQuantizeFFNs`, `NeuralNetwork.evalFFNResidualVec_coordQuantizeFFNs_ne`,
  `NeuralNetwork.evalFFNResidualVec_coordQuantizeFFNs_mem_Icc`,
  `NeuralNetwork.evalFFNResidualVec_coordQuantizeFFNs_good`,
  `NeuralNetwork.evalFFNResidualVec_coordQuantizeFFNs_oob`.
- `NeuralNetwork.allCoordsQuantizeFFNs`,
  `NeuralNetwork.evalFFNResidualVec_allCoordsQuantizeFFNs_mem_Icc`,
  `NeuralNetwork.evalFFNResidualVec_allCoordsQuantizeFFNs_good`,
  `NeuralNetwork.evalFFNResidualVec_allCoordsQuantizeFFNs_oob`.
- `NeuralNetwork.tokenPackOOBFFNs`, `NeuralNetwork.evalFFNResidualVec_tokenPackOOBFFNs_ne`,
  `NeuralNetwork.evalFFNResidualVec_tokenPackOOBFFNs_mem_Icc`,
  `NeuralNetwork.evalFFNResidualVec_tokenPackOOBFFNs_good`,
  `NeuralNetwork.evalFFNResidualVec_tokenPackOOBFFNs_oob`.

## References

* Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc Thang, *A Hyper-Transformer model for Controllable
  Pareto Front Learning with Split Feasibility Constraints*, arXiv:2402.05955 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

open MeasureTheory

/-! ### 1. Good Grid Subintervals and Transition Strips -/

section GridBins

/-- Good interior subinterval `k < K` of `[-B, B]` avoiding `η`-width transition strips. -/
noncomputable def goodBin (B : ℝ) (K : ℕ) (η : ℝ) (k : ℕ) : Set ℝ :=
  if k < K - 1 then
    Set.Icc (-B + (k : ℝ) * ((2 * B) / K)) (-B + ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
  else
    Set.Icc (-B + (k : ℝ) * ((2 * B) / K)) B

lemma goodBin_def (B : ℝ) (K : ℕ) (η : ℝ) (k : ℕ) :
    goodBin B K η k =
      if k < K - 1 then
        Set.Icc (-B + (k : ℝ) * ((2 * B) / K)) (-B + ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
      else
        Set.Icc (-B + (k : ℝ) * ((2 * B) / K)) B := by rfl

lemma goodBin_subset_Icc {B : ℝ} (hB : 0 ≤ B) {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 ≤ η)
    {k : ℕ} (hk : k < K) :
    goodBin B K η k ⊆ Set.Icc (-B) B := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hΔ : 0 ≤ (2 * B) / K := div_nonneg (by linarith) hKpos.le
  intro t ht
  rw [goodBin_def] at ht
  have hk_mul : (k : ℝ) * ((2 * B) / K) ≥ 0 := mul_nonneg (Nat.cast_nonneg k) hΔ
  split_ifs at ht with hk1
  · have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : k + 1 ≤ K)
    have htop : ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) ≤ 2 * B := by
      calc ((k + 1 : ℕ) : ℝ) * ((2 * B) / K)
          ≤ (K : ℝ) * ((2 * B) / K) := mul_le_mul_of_nonneg_right hk1_le hΔ
        _ = 2 * B := mul_div_cancel₀ _ hKpos.ne'
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact ⟨by linarith [ht.1], ht.2⟩

lemma abs_sub_gridPoint_le_of_mem_goodBin (B : ℝ) {K : ℕ} (hK : 1 ≤ K)
    {k : ℕ} (hk : k < K) {η : ℝ} (hη : 0 ≤ η) {t : ℝ} (ht : t ∈ goodBin B K η k) :
    |t - (-B + (k : ℝ) * ((2 * B) / K))| ≤ (2 * B) / K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [goodBin_def] at ht
  split_ifs at ht with hk1
  · rw [abs_of_nonneg (by linarith [ht.1])]
    have hk1' : ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) =
        (k : ℝ) * ((2 * B) / K) + (2 * B) / K := by push_cast; ring
    linarith [ht.2, hk1']
  · have hkeq : k = K - 1 := by omega
    have hB_eq : B = -B + ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) := by
      have hk1' : ((k + 1 : ℕ) : ℝ) = K := by exact_mod_cast (by omega : k + 1 = K)
      rw [hk1', mul_div_cancel₀ _ hKpos.ne']
      ring
    have hk1' : ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) =
        (k : ℝ) * ((2 * B) / K) + (2 * B) / K := by push_cast; ring
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, hB_eq, hk1']

/-- Union of the `K + 1` open transition strips around `±B` and the internal grid boundaries. -/
noncomputable def badCoordStrip (B : ℝ) (K : ℕ) (η : ℝ) : Set ℝ :=
  Set.Ioo (-B - η) (-B) ∪ Set.Ioo B (B + η) ∪
    ⋃ s ∈ Finset.range (K - 1),
      Set.Ioo (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
        (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K))

lemma badCoordStrip_def (B : ℝ) (K : ℕ) (η : ℝ) :
    badCoordStrip B K η =
      Set.Ioo (-B - η) (-B) ∪ Set.Ioo B (B + η) ∪
        ⋃ s ∈ Finset.range (K - 1),
          Set.Ioo (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
            (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K)) := by rfl

lemma measurableSet_badCoordStrip (B : ℝ) (K : ℕ) (η : ℝ) :
    MeasurableSet (badCoordStrip B K η) :=
  (measurableSet_Ioo.union measurableSet_Ioo).union
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo)

/-- Lebesgue measure of `badCoordStrip B K η` is at most `(K + 1) * η` for `1 ≤ K` and `0 ≤ η`. -/
theorem volume_badCoordStrip_le (B : ℝ) {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 ≤ η) :
    volume (badCoordStrip B K η) ≤ ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * η) := by
  have h1 : volume (Set.Ioo (-B - η) (-B)) = ENNReal.ofReal η := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have h2 : volume (Set.Ioo B (B + η)) = ENNReal.ofReal η := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have h3 :
      volume (⋃ s ∈ Finset.range (K - 1),
        Set.Ioo (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
          (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K))) ≤
        ENNReal.ofReal (((K - 1 : ℕ) : ℝ) * η) := by
    calc
      volume (⋃ s ∈ Finset.range (K - 1),
          Set.Ioo (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
            (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K)))
          ≤ ∑ s ∈ Finset.range (K - 1),
              volume (Set.Ioo (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
                (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K))) :=
            measure_biUnion_finset_le _ _
      _ = ∑ _s ∈ Finset.range (K - 1), ENNReal.ofReal η := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Real.volume_Ioo]
            congr 1
            ring
      _ = ENNReal.ofReal (((K - 1 : ℕ) : ℝ) * η) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hsub : ((K + 1 : ℕ) : ℝ) * η = η + η + ((K - 1 : ℕ) : ℝ) * η := by
    have hKeq : ((K + 1 : ℕ) : ℝ) = 2 + ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K + 1 = 2 + (K - 1))
    rw [hKeq]
    ring
  rw [badCoordStrip_def]
  calc
    volume (Set.Ioo (-B - η) (-B) ∪ Set.Ioo B (B + η) ∪
        ⋃ s ∈ Finset.range (K - 1),
          Set.Ioo (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
            (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K)))
        ≤ volume (Set.Ioo (-B - η) (-B) ∪ Set.Ioo B (B + η)) +
            volume (⋃ s ∈ Finset.range (K - 1),
              Set.Ioo (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) - η)
                (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K))) :=
          measure_union_le _ _
    _ ≤ (volume (Set.Ioo (-B - η) (-B)) + volume (Set.Ioo B (B + η))) +
            ENNReal.ofReal (((K - 1 : ℕ) : ℝ) * η) :=
          add_le_add (measure_union_le _ _) h3
    _ = ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * η) := by
          rw [h1, h2, hsub, ENNReal.ofReal_add (add_nonneg hη hη)
            (mul_nonneg (Nat.cast_nonneg _) hη), ENNReal.ofReal_add hη hη]

/-- Every point outside `badCoordStrip B K η` either lies in `goodBin B K η k` for some `k < K`
or satisfies the out-of-bounds threshold `B + η ≤ |t|`. -/
theorem mem_goodBin_or_abs_ge_of_notMem_badCoordStrip {B : ℝ} (hB : 0 < B) {K : ℕ} (hK : 2 ≤ K)
    (η : ℝ) {t : ℝ} (ht : t ∉ badCoordStrip B K η) :
    (∃ k < K, t ∈ goodBin B K η k) ∨ B + η ≤ |t| := by
  by_cases hoob : B + η ≤ |t|
  · exact Or.inr hoob
  · left
    have habs : |t| < B + η := lt_of_not_ge hoob
    have hlt_bounds := abs_lt.mp habs
    have hlo : -B ≤ t := by
      by_contra hlt
      exact ht (Set.mem_union_left _
        (Set.mem_union_left _ ⟨by linarith [hlt_bounds.1], lt_of_not_ge hlt⟩))
    have hhi : t ≤ B := by
      by_contra hlt
      exact ht (Set.mem_union_left _ (Set.mem_union_right _ ⟨lt_of_not_ge hlt, hlt_bounds.2⟩))
    set Δ : ℝ := (2 * B) / K
    have hKpos : (0 : ℝ) < K := by positivity
    have hΔ : 0 < Δ := div_pos (by linarith) hKpos
    rcases eq_or_lt_of_le hhi with htB | ht_lt_B
    · refine ⟨K - 1, by omega, ?_⟩
      rw [goodBin_def]
      have hnot : ¬ (K - 1 < K - 1) := lt_irrefl _
      simp only [hnot, ↓reduceIte, Set.mem_Icc]
      have hK1 : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : K - 1 ≤ K)
      have hprod : ((K - 1 : ℕ) : ℝ) * Δ ≤ 2 * B := by
        calc ((K - 1 : ℕ) : ℝ) * Δ ≤ (K : ℝ) * Δ := mul_le_mul_of_nonneg_right hK1 hΔ.le
          _ = 2 * B := mul_div_cancel₀ _ hKpos.ne'
      exact ⟨by linarith [htB], hhi⟩
    · set u : ℝ := (t + B) / Δ
      have hu0 : 0 ≤ u := div_nonneg (by linarith) hΔ.le
      have huK : u < K := by
        rw [div_lt_iff₀ hΔ]
        have hKΔ : (K : ℝ) * Δ = 2 * B := mul_div_cancel₀ _ hKpos.ne'
        linarith
      set k : ℕ := Nat.floor u
      have hk_lt : k < K := (Nat.floor_lt hu0).mpr huK
      have hk_lo : (k : ℝ) ≤ u := Nat.floor_le hu0
      have hk_hi : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
      have ht_lo : -B + (k : ℝ) * Δ ≤ t := by
        have := (le_div_iff₀ hΔ).mp hk_lo
        linarith
      have ht_hi : t < -B + ((k + 1 : ℕ) : ℝ) * Δ := by
        have := (div_lt_iff₀ hΔ).mp hk_hi
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        linarith
      refine ⟨k, hk_lt, ?_⟩
      rw [goodBin_def]
      by_cases hk1 : k < K - 1
      · simp only [hk1, ↓reduceIte, Set.mem_Icc]
        refine ⟨ht_lo, ?_⟩
        by_contra hstrip
        have hge : -B + ((k + 1 : ℕ) : ℝ) * Δ - η < t := lt_of_not_ge hstrip
        exact ht (Set.mem_union_right _
          (Set.mem_biUnion (Finset.mem_range.mpr hk1) ⟨hge, ht_hi⟩))
      · simp only [hk1, ↓reduceIte, Set.mem_Icc]
        exact ⟨ht_lo, hhi⟩

end GridBins

/-! ### 2. Single-Coordinate and Multi-Coordinate Grid Quantizer -/

section CoordQuantize

/-- Uniform shifted sentinel value assigned by `coordQuantizeFFNs` to out-of-bounds inputs. -/
noncomputable def quantizeOOBVal (B : ℝ) (K : ℕ) : ℝ :=
  (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10) + (B + K + 10)

lemma quantizeOOBVal_def (B : ℝ) (K : ℕ) :
    quantizeOOBVal B K = (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10) + (B + K + 10) := by rfl

lemma lt_quantizeOOBVal {B : ℝ} (hB : 0 ≤ B) (K : ℕ) :
    (K : ℝ) < quantizeOOBVal B K := by
  have h1 : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * (2 * B + 10) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [quantizeOOBVal_def]
  linarith

private noncomputable def sepStart (B : ℝ) (K : ℕ) (s : ℕ) : ℝ :=
  -B + (s : ℝ) * ((2 * B) / K) + (s : ℝ) * (2 * B + 10)

private noncomputable def sepEnd (B : ℝ) (K : ℕ) (η : ℝ) (s : ℕ) : ℝ :=
  if s < K - 1 then
    -B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) - η + (s : ℝ) * (2 * B + 10)
  else
    B + (s : ℝ) * (2 * B + 10)

private noncomputable def sepFFNList {d : ℕ} (r : Fin d) (B η : ℝ) (K : ℕ) :
    List (FeedForwardSublayer d 4) :=
  (List.range (K - 1)).map fun s ↦
    separatorFFN r (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) + (s : ℝ) * (2 * B + 10)) η
      (2 * B + 10)

private noncomputable def flattenFFNList {d : ℕ} (r : Fin d) (B η : ℝ) (K : ℕ) :
    List (FeedForwardSublayer d 4) :=
  (List.range K).map fun k ↦
    flattenIntervalFFN r (sepStart B K k) (sepEnd B K η k) 1

private noncomputable def moverFFNList {d : ℕ} (r : Fin d) (B : ℝ) (K : ℕ) :
    List (FeedForwardSublayer d 4) :=
  (List.range K).map fun k ↦
    pointMoverFFN r (sepStart B K k + (B + K + 10)) (k : ℝ) 1

/-- Residual FFN stack quantizing coordinate `r` into `{0, ..., K - 1}` on `goodBin` and
`quantizeOOBVal B K` for `B + η ≤ |x r|`. -/
noncomputable def coordQuantizeFFNs {d : ℕ} (r : Fin d) (B η : ℝ) (K : ℕ) :
    List (FeedForwardSublayer d 4) :=
  [clampSymmetricFFN r B η (B + 10)] ++
    sepFFNList r B η K ++
    flattenFFNList r B η K ++
    [shiftCoordFFN r (B + K + 10)] ++
    moverFFNList r B K

private lemma sepFFNList_eval_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r) (B η : ℝ) (K : ℕ)
    (F : FeedForwardSublayer d 4) (hF : F ∈ sepFFNList r B η K) (x : Fin d → ℝ) :
    F.eval relu x r' = 0 := by
  simp only [sepFFNList, List.mem_map, List.mem_range] at hF
  rcases hF with ⟨s, _, rfl⟩
  exact separatorFFN_eval_ne hr _ _ _ x

private lemma flattenFFNList_eval_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r) (B η : ℝ) (K : ℕ)
    (F : FeedForwardSublayer d 4) (hF : F ∈ flattenFFNList r B η K) (x : Fin d → ℝ) :
    F.eval relu x r' = 0 := by
  simp only [flattenFFNList, List.mem_map, List.mem_range] at hF
  rcases hF with ⟨k, _, rfl⟩
  exact flattenIntervalFFN_eval_ne hr _ _ _ x

private lemma moverFFNList_eval_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r) (B : ℝ) (K : ℕ)
    (F : FeedForwardSublayer d 4) (hF : F ∈ moverFFNList r B K) (x : Fin d → ℝ) :
    F.eval relu x r' = 0 := by
  simp only [moverFFNList, List.mem_map, List.mem_range] at hF
  rcases hF with ⟨k, _, rfl⟩
  exact pointMoverFFN_eval_ne hr _ _ _ x

private lemma coordQuantizeFFNs_eval_eq_of_coord_eq {d : ℕ} (r : Fin d) (B η : ℝ) (K : ℕ)
    (F : FeedForwardSublayer d 4) (hF : F ∈ coordQuantizeFFNs r B η K)
    (x y : Fin d → ℝ) (hxy : x r = y r) :
    F.eval relu x r = F.eval relu y r := by
  simp only [coordQuantizeFFNs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with (((rfl | hF) | hF) | rfl) | hF
  · rw [clampSymmetricFFN_def]
    exact singleCoordFFN_eval_eq_of_coord_eq r _ _ _ _ hxy
  · simp only [sepFFNList, List.mem_map, List.mem_range] at hF
    rcases hF with ⟨s, _, rfl⟩
    rw [separatorFFN_def]
    exact singleCoordFFN_eval_eq_of_coord_eq r _ _ _ _ hxy
  · simp only [flattenFFNList, List.mem_map, List.mem_range] at hF
    rcases hF with ⟨k, _, rfl⟩
    rw [flattenIntervalFFN_def]
    exact singleCoordFFN_eval_eq_of_coord_eq r _ _ _ _ hxy
  · rw [shiftCoordFFN_def]
    exact singleCoordFFN_eval_eq_of_coord_eq r _ _ _ _ hxy
  · simp only [moverFFNList, List.mem_map, List.mem_range] at hF
    rcases hF with ⟨k, _, rfl⟩
    rw [pointMoverFFN_def]
    exact singleCoordFFN_eval_eq_of_coord_eq r _ _ _ _ hxy

/-- Every coordinate `r' ≠ r` is left untouched by `coordQuantizeFFNs r B η K`. -/
@[simp, grind =]
theorem evalFFNResidualVec_coordQuantizeFFNs_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r)
    (B η : ℝ) (K : ℕ) (x : Fin d → ℝ) :
    evalFFNResidualVec (coordQuantizeFFNs r B η K) x r' = x r' := by
  refine evalFFNResidualVec_eq_of_forall_eval_eq_zero (fun F hF z ↦ ?_) x
  simp only [coordQuantizeFFNs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with (((rfl | hF) | hF) | rfl) | hF
  · exact clampSymmetricFFN_eval_ne hr B η (B + 10) z
  · exact sepFFNList_eval_ne hr B η K F hF z
  · exact flattenFFNList_eval_ne hr B η K F hF z
  · exact shiftCoordFFN_eval_ne hr _ z
  · exact moverFFNList_eval_ne hr B K F hF z

private lemma evalFFNResidualVec_sepPrefix {d : ℕ} (r : Fin d) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) {K : ℕ} (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K) :
    ∀ m ≤ K - 1, ∀ (x : Fin d → ℝ),
      (x r ∈ Set.Icc (-B) (B + 10) →
        evalFFNResidualVec
          ((List.range m).map fun s ↦
            separatorFFN r (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) + (s : ℝ) * (2 * B + 10)) η
              (2 * B + 10))
          x r ∈ Set.Icc (-B) ((B + 10) + (m : ℝ) * (2 * B + 10))) ∧
      (∀ j < m, x r ∈ goodBin B K η j →
        evalFFNResidualVec
          ((List.range m).map fun s ↦
            separatorFFN r (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) + (s : ℝ) * (2 * B + 10)) η
              (2 * B + 10))
          x r = x r + (j : ℝ) * (2 * B + 10)) ∧
      (∀ j, m ≤ j → j < K → x r ∈ goodBin B K η j →
        evalFFNResidualVec
          ((List.range m).map fun s ↦
            separatorFFN r (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) + (s : ℝ) * (2 * B + 10)) η
              (2 * B + 10))
          x r = x r + (m : ℝ) * (2 * B + 10)) ∧
      (x r = B + 10 →
        evalFFNResidualVec
          ((List.range m).map fun s ↦
            separatorFFN r (-B + ((s + 1 : ℕ) : ℝ) * ((2 * B) / K) + (s : ℝ) * (2 * B + 10)) η
              (2 * B + 10))
          x r = (B + 10) + (m : ℝ) * (2 * B + 10)) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hΔ : 0 ≤ (2 * B) / K := div_nonneg (by linarith) hKpos.le
  intro m hm x
  induction m generalizing x with
  | zero =>
    refine ⟨fun hx ↦ by simpa using hx, fun j hj ↦ by omega,
      fun j _ _ _ ↦ by simp, fun hx ↦ by simpa using hx⟩
  | succ m ih =>
    have ih' := ih (by omega) x
    rw [List.range_succ, List.map_append, List.map_singleton, evalFFNResidualVec_append]
    set F := separatorFFN r
      (-B + ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) + (m : ℝ) * (2 * B + 10)) η (2 * B + 10)
    have hstep : ∀ z : Fin d → ℝ,
        evalFFNResidualVec [F] z r =
          separatorRamp (-B + ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) + (m : ℝ) * (2 * B + 10))
            η (2 * B + 10) (z r) := fun z ↦ by
      rw [evalFFNResidualVec_cons, evalFFNResidualVec_nil, Pi.add_apply]
      exact separatorFFN_eval_eq r _ η (2 * B + 10) z
    rw [hstep]
    have hL : (0 : ℝ) ≤ 2 * B + 10 := by linarith
    have hmono := separatorRamp_mono
      (τ := -B + ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) + (m : ℝ) * (2 * B + 10)) hη hL
    have hm_lt : m < K - 1 := by omega
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : m + 1 ≤ K)
    have hmΔ : ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) ≤ 2 * B := by
      calc ((m + 1 : ℕ) : ℝ) * ((2 * B) / K)
          ≤ (K : ℝ) * ((2 * B) / K) := mul_le_mul_of_nonneg_right hm1_le hΔ
        _ = 2 * B := mul_div_cancel₀ _ hKpos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hx
      have hz := ih'.1 hx
      have hτ_gt : (-B : ℝ) ≤
          (-B + ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) + (m : ℝ) * (2 * B + 10)) - η := by
        have hm_pos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have h1 : (2 * B) / K ≤ ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) :=
          le_mul_of_one_le_left hΔ hm_pos
        have h2 : (0 : ℝ) ≤ (m : ℝ) * (2 * B + 10) := mul_nonneg (Nat.cast_nonneg m) hL
        linarith
      have hτ_le : -B + ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) + (m : ℝ) * (2 * B + 10) ≤
          (B + 10) + (m : ℝ) * (2 * B + 10) := by linarith
      have hlo0 : separatorRamp
          (-B + ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) + (m : ℝ) * (2 * B + 10)) η (2 * B + 10)
          (-B) = -B := separatorRamp_eq_self hη hτ_gt
      have hhi := hmono hz.2
      rw [separatorRamp_eq_add hη hτ_le] at hhi
      have hm1_cast : ((m + 1 : ℕ) : ℝ) * (2 * B + 10) =
          (m : ℝ) * (2 * B + 10) + (2 * B + 10) := by push_cast; ring
      exact ⟨by linarith [hlo0, hmono hz.1], by linarith [hhi, hm1_cast]⟩
    · intro j hj hxj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjm
      · rw [ih'.2.1 j hlt hxj]
        have hle : x r + (j : ℝ) * (2 * B + 10) ≤
            (-B + ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) + (m : ℝ) * (2 * B + 10)) - η := by
          have hj_le : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt.le
          have hm1 : (m : ℝ) * (2 * B + 10) - (j : ℝ) * (2 * B + 10) ≥ 0 := by nlinarith
          rw [goodBin_def] at hxj
          have hjK : j < K - 1 := by omega
          simp only [hjK, ↓reduceIte, Set.mem_Icc] at hxj
          have hup : x r ≤ -B + ((j + 1 : ℕ) : ℝ) * ((2 * B) / K) - η := hxj.2
          have hmul : ((j + 1 : ℕ) : ℝ) * ((2 * B) / K) ≤
              ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ m + 1)) hΔ
          linarith
        exact separatorRamp_eq_self hη hle
      · rw [hjm] at hxj ⊢
        rw [ih'.2.2.1 m le_rfl (by omega) hxj, goodBin_def] at *
        simp only [hm_lt, ↓reduceIte, Set.mem_Icc] at hxj
        exact separatorRamp_eq_self hη (by linarith [hxj.2])
    · intro j hmj hjK hxj
      rw [ih'.2.2.1 j (by omega) hjK hxj]
      rw [goodBin_def] at hxj
      have hge_x : -B + (j : ℝ) * ((2 * B) / K) ≤ x r := by
        split_ifs at hxj <;> exact hxj.1
      have hge_mul : ((m + 1 : ℕ) : ℝ) * ((2 * B) / K) ≤ (j : ℝ) * ((2 * B) / K) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmj) hΔ
      rw [separatorRamp_eq_add hη (by linarith)]
      push_cast
      ring
    · intro hx
      rw [ih'.2.2.2 hx]
      rw [separatorRamp_eq_add hη (by linarith)]
      push_cast
      ring

private lemma sepStart_le_sepEnd {B η : ℝ} (hB : 0 ≤ B) {K : ℕ} (hK : 2 ≤ K)
    (hηK : η ≤ (2 * B) / K) {k : ℕ} (hk : k < K) :
    sepStart B K k ≤ sepEnd B K η k := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hΔ : 0 ≤ (2 * B) / K := div_nonneg (by linarith) hKpos.le
  rw [sepStart, sepEnd]
  split_ifs with hk1
  · have hmul : ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) =
        (k : ℝ) * ((2 * B) / K) + (2 * B) / K := by push_cast; ring
    linarith
  · have hk_le : (k : ℝ) ≤ K := by exact_mod_cast hk.le
    have : (k : ℝ) * ((2 * B) / K) ≤ 2 * B := by
      calc (k : ℝ) * ((2 * B) / K) ≤ (K : ℝ) * ((2 * B) / K) := mul_le_mul_of_nonneg_right hk_le hΔ
        _ = 2 * B := mul_div_cancel₀ _ hKpos.ne'
    linarith

private lemma sepEnd_add_ten_le_sepStart {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) {K : ℕ}
    (hK : 2 ≤ K) {k : ℕ} (hk : k + 1 < K) :
    sepEnd B K η k + 10 ≤ sepStart B K (k + 1) := by
  rw [sepEnd, sepStart]
  have hk1 : k < K - 1 := by omega
  simp only [hk1, ↓reduceIte]
  push_cast
  linarith

private lemma sepEnd_add_ten_le_oob {B : ℝ} (hB : 0 ≤ B) {K : ℕ} (hK : 2 ≤ K)
    {η : ℝ} (hη : 0 ≤ η) {k : ℕ} (hk : k < K) :
    sepEnd B K η k + 10 ≤ (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hΔ : 0 ≤ (2 * B) / K := div_nonneg (by linarith) hKpos.le
  rw [sepEnd]
  split_ifs with hk1
  · have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : k + 1 ≤ K)
    have hmul1 : ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) ≤ 2 * B := by
      calc ((k + 1 : ℕ) : ℝ) * ((2 * B) / K)
          ≤ (K : ℝ) * ((2 * B) / K) := mul_le_mul_of_nonneg_right hk1_le hΔ
        _ = 2 * B := mul_div_cancel₀ _ hKpos.ne'
    have hmul2 : (k : ℝ) * (2 * B + 10) ≤ ((K - 1 : ℕ) : ℝ) * (2 * B + 10) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ K - 1)) (by linarith)
    linarith
  · have hmul2 : (k : ℝ) * (2 * B + 10) ≤ ((K - 1 : ℕ) : ℝ) * (2 * B + 10) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ K - 1)) (by linarith)
    linarith

private lemma evalFFNResidualVec_flattenPrefix {d : ℕ} (r : Fin d) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) {K : ℕ} (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K) :
    ∀ m ≤ K, ∀ (x : Fin d → ℝ),
      (x r ∈ Set.Icc (-B) ((B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10)) →
        evalFFNResidualVec
          ((List.range m).map fun k ↦ flattenIntervalFFN r (sepStart B K k) (sepEnd B K η k) 1)
          x r ∈ Set.Icc (-B) ((B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10))) ∧
      (∀ k < m, x r ∈ Set.Icc (sepStart B K k) (sepEnd B K η k) →
        evalFFNResidualVec
          ((List.range m).map fun j ↦ flattenIntervalFFN r (sepStart B K j) (sepEnd B K η j) 1)
          x r = sepStart B K k) ∧
      (x r = (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10) →
        evalFFNResidualVec
          ((List.range m).map fun j ↦ flattenIntervalFFN r (sepStart B K j) (sepEnd B K η j) 1)
          x r = (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10)) := by
  intro m hm x
  induction m with
  | zero =>
    refine ⟨fun hx ↦ by simpa using hx, fun k hk ↦ by omega, fun hx ↦ by simpa using hx⟩
  | succ m ih =>
    have ih' := ih (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton, evalFFNResidualVec_append]
    have hstep : ∀ z : Fin d → ℝ,
        evalFFNResidualVec [flattenIntervalFFN r (sepStart B K m) (sepEnd B K η m) 1] z r =
          flattenInterval (sepStart B K m) (sepEnd B K η m) 1 (z r) := fun z ↦ by
      rw [evalFFNResidualVec_cons, evalFFNResidualVec_nil, Pi.add_apply]
      exact flattenIntervalFFN_eval_eq r _ _ 1 z
    rw [hstep]
    have hle : sepStart B K m ≤ sepEnd B K η m := sepStart_le_sepEnd hB hK hηK (by omega)
    have hmono := flattenInterval_mono hle zero_lt_one (w := 1)
    have hlo_bound : (-B : ℝ) ≤ sepStart B K m := by
      have hKpos : (0 : ℝ) < K := by positivity
      have hΔ : 0 ≤ (2 * B) / K := div_nonneg (by linarith) hKpos.le
      rw [sepStart]
      have : 0 ≤ (m : ℝ) * ((2 * B) / K) := mul_nonneg (Nat.cast_nonneg _) hΔ
      have : 0 ≤ (m : ℝ) * (2 * B + 10) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    have hhi_bound : sepEnd B K η m + 1 ≤ (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10) := by
      linarith [sepEnd_add_ten_le_oob hB hK hη.le (by omega : m < K)]
    refine ⟨?_, ?_, ?_⟩
    · intro hx
      have hz := ih'.1 hx
      have hlo0 : flattenInterval (sepStart B K m) (sepEnd B K η m) 1 (-B) = -B :=
        flattenInterval_eq_self_of_le hlo_bound hle zero_lt_one
      have hhi0 :
          flattenInterval (sepStart B K m) (sepEnd B K η m) 1
            ((B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10)) =
            (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10) :=
        flattenInterval_eq_self_of_ge hle zero_lt_one hhi_bound
      exact ⟨hlo0 ▸ hmono hz.1, hhi0 ▸ hmono hz.2⟩
    · intro k hk hxk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkm
      · rw [ih'.2.1 k hlt hxk]
        have hsep : sepStart B K k ≤ sepStart B K m := by
          have h1 := sepEnd_add_ten_le_sepStart hB hη hK (by omega : k + 1 < K)
          have h2 : sepStart B K (k + 1) ≤ sepStart B K m := by
            have hKpos : (0 : ℝ) < K := by positivity
            have hΔ : 0 ≤ (2 * B) / K := div_nonneg (by linarith) hKpos.le
            rw [sepStart, sepStart]
            have hm1 : ((k + 1 : ℕ) : ℝ) * ((2 * B) / K) ≤ (m : ℝ) * ((2 * B) / K) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hΔ
            have hm2 : ((k + 1 : ℕ) : ℝ) * (2 * B + 10) ≤ (m : ℝ) * (2 * B + 10) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by linarith)
            linarith
          have h0 := sepStart_le_sepEnd hB hK hηK (by omega : k < K)
          linarith
        exact flattenInterval_eq_self_of_le hsep hle zero_lt_one
      · have hz_eq : ∀ n ≤ m, evalFFNResidualVec
            ((List.range n).map fun j ↦ flattenIntervalFFN r (sepStart B K j) (sepEnd B K η j) 1)
            x r = x r := by
          intro n hn
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.range_succ, List.map_append, List.map_singleton, evalFFNResidualVec_append]
            have hs : ∀ z : Fin d → ℝ,
                evalFFNResidualVec
                  [flattenIntervalFFN r (sepStart B K n) (sepEnd B K η n) 1] z r =
                  flattenInterval (sepStart B K n) (sepEnd B K η n) 1 (z r) := fun z ↦ by
              rw [evalFFNResidualVec_cons, evalFFNResidualVec_nil, Pi.add_apply]
              exact flattenIntervalFFN_eval_eq r _ _ 1 z
            rw [hs, ihn (by omega)]
            have hle_n := sepStart_le_sepEnd hB hK hηK (by omega : n < K)
            have hge_n : sepEnd B K η n + 1 ≤ x r := by
              have h1 := sepEnd_add_ten_le_sepStart hB hη hK (by omega : n + 1 < K)
              have h3 : sepStart B K (n + 1) ≤ sepStart B K k := by
                have hKpos : (0 : ℝ) < K := by positivity
                have hΔ : 0 ≤ (2 * B) / K := div_nonneg (by linarith) hKpos.le
                rw [sepStart, sepStart]
                have hm1 : ((n + 1 : ℕ) : ℝ) * ((2 * B) / K) ≤ (k : ℝ) * ((2 * B) / K) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 1 ≤ k)) hΔ
                have hm2 : ((n + 1 : ℕ) : ℝ) * (2 * B + 10) ≤ (k : ℝ) * (2 * B + 10) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 1 ≤ k))
                    (by linarith)
                linarith
              linarith [hxk.1]
            exact flattenInterval_eq_self_of_ge hle_n zero_lt_one hge_n
        rw [hz_eq m le_rfl, hkm]
        exact flattenInterval_eq_left_of_mem (hkm ▸ hxk) zero_lt_one
    · intro hx
      rw [ih'.2.2 hx]
      exact flattenInterval_eq_self_of_ge hle zero_lt_one hhi_bound

private lemma evalFFNResidualVec_moverPrefix {d : ℕ} (r : Fin d) {B : ℝ} (hB : 0 ≤ B)
    {K : ℕ} (hK : 2 ≤ K) :
    ∀ m ≤ K, ∀ (x : Fin d → ℝ),
      (x r ∈ Set.Icc (0 : ℝ) (quantizeOOBVal B K) →
        evalFFNResidualVec
          ((List.range m).map fun k ↦
            pointMoverFFN r (sepStart B K k + (B + K + 10)) (k : ℝ) 1) x r ∈
          Set.Icc (0 : ℝ) (quantizeOOBVal B K)) ∧
      (∀ k < K, x r = sepStart B K k + (B + K + 10) →
        evalFFNResidualVec
          ((List.range m).map fun j ↦
            pointMoverFFN r (sepStart B K j + (B + K + 10)) (j : ℝ) 1) x r =
          if k < m then (k : ℝ) else sepStart B K k + (B + K + 10)) ∧
      (x r = quantizeOOBVal B K →
        evalFFNResidualVec
          ((List.range m).map fun j ↦
            pointMoverFFN r (sepStart B K j + (B + K + 10)) (j : ℝ) 1) x r =
          quantizeOOBVal B K) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hΔ : 0 ≤ (2 * B) / K := div_nonneg (by linarith) hKpos.le
  intro m hm x
  induction m with
  | zero =>
    refine ⟨fun hx ↦ by simpa using hx, fun k _ hx ↦ by simpa using hx,
      fun hx ↦ by simpa using hx⟩
  | succ m ih =>
    have ih' := ih (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton, evalFFNResidualVec_append]
    have hstep : ∀ z : Fin d → ℝ,
        evalFFNResidualVec
          [pointMoverFFN r (sepStart B K m + (B + K + 10)) (m : ℝ) 1] z r =
          pointMover (sepStart B K m + (B + K + 10)) (m : ℝ) 1 (z r) := fun z ↦ by
      rw [evalFFNResidualVec_cons, evalFFNResidualVec_nil, Pi.add_apply]
      exact pointMoverFFN_eval_eq r _ _ 1 z
    rw [hstep]
    have hc_lo : (K : ℝ) + 9 ≤ (sepStart B K m + (B + K + 10)) - 1 := by
      rw [sepStart]
      have : 0 ≤ (m : ℝ) * ((2 * B) / K) := mul_nonneg (Nat.cast_nonneg _) hΔ
      have : 0 ≤ (m : ℝ) * (2 * B + 10) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    have hc_hi : (sepStart B K m + (B + K + 10)) + 1 ≤ quantizeOOBVal B K - 9 := by
      rw [sepStart, quantizeOOBVal_def]
      have h1 : (m : ℝ) * ((2 * B) / K) ≤ 2 * B := by
        calc (m : ℝ) * ((2 * B) / K) ≤ (K : ℝ) * ((2 * B) / K) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ K)) hΔ
          _ = 2 * B := mul_div_cancel₀ _ hKpos.ne'
      have h2 : (m : ℝ) * (2 * B + 10) ≤ ((K - 1 : ℕ) : ℝ) * (2 * B + 10) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ K - 1)) (by linarith)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro hx
      have hz := ih'.1 hx
      refine pointMover_mem_Icc zero_lt_one (by linarith) (by linarith) ?_ hz
      exact ⟨Nat.cast_nonneg m, (by exact_mod_cast (by omega : m ≤ K) : (m : ℝ) ≤ K).trans
        (lt_quantizeOOBVal hB K).le⟩
    · intro k hk hxk
      rw [ih'.2.1 k hk hxk]
      split_ifs with hkm hkm'
      · have hk_le : (k : ℝ) ≤ sepStart B K m + (B + K + 10) - 1 := by
          have : (k : ℝ) ≤ K := by exact_mod_cast hk.le
          linarith
        exact pointMover_eq_self_of_le zero_lt_one hk_le
      · exfalso; omega
      · have hkm_eq : k = m := by omega
        subst hkm_eq
        exact pointMover_at_center _ _ zero_lt_one
      · have hk_ge_or_le : m < k := by omega
        have hsep : sepStart B K m + (B + K + 10) + 1 ≤ sepStart B K k + (B + K + 10) := by
          rw [sepStart, sepStart]
          have h1 : (m : ℝ) * ((2 * B) / K) ≤ (k : ℝ) * ((2 * B) / K) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_ge_or_le.le) hΔ
          have h2 : ((m + 1 : ℕ) : ℝ) * (2 * B + 10) ≤ (k : ℝ) * (2 * B + 10) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_ge_or_le) (by linarith)
          push_cast at h2
          linarith
        exact pointMover_eq_self_of_ge zero_lt_one hsep
    · intro hx
      rw [ih'.2.2 hx]
      exact pointMover_eq_self_of_ge zero_lt_one (by linarith)

private noncomputable def cqStage1 {d : ℕ} (r : Fin d) (B η : ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  x + (clampSymmetricFFN r B η (B + 10)).eval relu x

private noncomputable def cqStage2 {d : ℕ} (r : Fin d) (B η : ℝ) (K : ℕ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  evalFFNResidualVec (sepFFNList r B η K) (cqStage1 r B η x)

private noncomputable def cqStage3 {d : ℕ} (r : Fin d) (B η : ℝ) (K : ℕ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  evalFFNResidualVec (flattenFFNList r B η K) (cqStage2 r B η K x)

private noncomputable def cqStage4 {d : ℕ} (r : Fin d) (B η : ℝ) (K : ℕ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  cqStage3 r B η K x + (shiftCoordFFN r (B + K + 10)).eval relu (cqStage3 r B η K x)

private lemma evalFFNResidualVec_coordQuantizeFFNs_eq {d : ℕ} (r : Fin d) (B η : ℝ) (K : ℕ)
    (x : Fin d → ℝ) :
    evalFFNResidualVec (coordQuantizeFFNs r B η K) x =
      evalFFNResidualVec (moverFFNList r B K) (cqStage4 r B η K x) := by
  simp only [coordQuantizeFFNs, cqStage4, cqStage3, cqStage2, cqStage1,
    evalFFNResidualVec_append, evalFFNResidualVec_cons, evalFFNResidualVec_nil]

/-- Global range invariant: `coordQuantizeFFNs r B η K` maps `ℝ^d` coordinate `r` into
`[0, quantizeOOBVal B K]`. -/
theorem evalFFNResidualVec_coordQuantizeFFNs_mem_Icc {d : ℕ} (r : Fin d) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) {K : ℕ} (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K)
    (x : Fin d → ℝ) :
    evalFFNResidualVec (coordQuantizeFFNs r B η K) x r ∈ Set.Icc 0 (quantizeOOBVal B K) := by
  rw [evalFFNResidualVec_coordQuantizeFFNs_eq]
  have h1 : cqStage1 r B η x r ∈ Set.Icc (-B) (B + 10) := by
    rw [cqStage1, Pi.add_apply, clampSymmetricFFN_eval_eq]
    exact clampSymmetric_mem_Icc hη hB (by linarith)
  have h2 : cqStage2 r B η K x r ∈
      Set.Icc (-B) ((B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10)) := by
    rw [cqStage2, sepFFNList]
    exact (evalFFNResidualVec_sepPrefix r hB hη hK hηK (K - 1) le_rfl (cqStage1 r B η x)).1 h1
  have h3 : cqStage3 r B η K x r ∈
      Set.Icc (-B) ((B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10)) := by
    rw [cqStage3, flattenFFNList]
    exact (evalFFNResidualVec_flattenPrefix r hB hη hK hηK K le_rfl (cqStage2 r B η K x)).1 h2
  have h4 : cqStage4 r B η K x r ∈ Set.Icc 0 (quantizeOOBVal B K) := by
    rw [cqStage4, Pi.add_apply, shiftCoordFFN_eval_eq, quantizeOOBVal_def]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  rw [moverFFNList]
  exact (evalFFNResidualVec_moverPrefix r hB hK K le_rfl (cqStage4 r B η K x)).1 h4

/-- Good-bin quantization: if `x r ∈ goodBin B K η k` (`k < K`), `coordQuantizeFFNs` outputs
`(k : ℝ)` in coordinate `r`. -/
theorem evalFFNResidualVec_coordQuantizeFFNs_good {d : ℕ} (r : Fin d) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) {K : ℕ} (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K)
    {k : ℕ} (hk : k < K) {x : Fin d → ℝ} (hx : x r ∈ goodBin B K η k) :
    evalFFNResidualVec (coordQuantizeFFNs r B η K) x r = (k : ℝ) := by
  have hx_box := goodBin_subset_Icc hB (by omega) hη.le hk hx
  rw [evalFFNResidualVec_coordQuantizeFFNs_eq]
  have hclamp : cqStage1 r B η x r = x r := by
    rw [cqStage1, Pi.add_apply, clampSymmetricFFN_eval_eq]
    exact clampSymmetric_eq_self hη hx_box
  have hsep : cqStage2 r B η K x r = x r + (k : ℝ) * (2 * B + 10) := by
    rw [cqStage2, sepFFNList]
    have hp := evalFFNResidualVec_sepPrefix r hB hη hK hηK (K - 1) le_rfl (cqStage1 r B η x)
    by_cases hk1 : k < K - 1
    · have hres := hp.2.1 k hk1 (by rwa [hclamp])
      rwa [hclamp] at hres
    · have hkeq : k = K - 1 := by omega
      have hres := hp.2.2.1 (K - 1) le_rfl (by omega) (by rw [hclamp, ← hkeq]; exact hx)
      rw [hclamp] at hres
      rw [hres, hkeq]
  have hsep_mem : cqStage2 r B η K x r ∈ Set.Icc (sepStart B K k) (sepEnd B K η k) := by
    rw [hsep, sepStart, sepEnd]
    rw [goodBin_def] at hx
    split_ifs at hx ⊢ <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hflat : cqStage3 r B η K x r = sepStart B K k := by
    rw [cqStage3, flattenFFNList]
    exact (evalFFNResidualVec_flattenPrefix r hB hη hK hηK K le_rfl
      (cqStage2 r B η K x)).2.1 k hk hsep_mem
  have hshift : cqStage4 r B η K x r = sepStart B K k + (B + K + 10) := by
    rw [cqStage4, Pi.add_apply, shiftCoordFFN_eval_eq, hflat]
  rw [moverFFNList]
  have hmove := (evalFFNResidualVec_moverPrefix r hB hK K le_rfl (cqStage4 r B η K x)).2.1 k hk
    hshift
  simpa [hk] using hmove

/-- Out-of-bounds quantization: if `B + η ≤ |x r|`, `coordQuantizeFFNs` outputs `quantizeOOBVal B K`
in coordinate `r`. -/
theorem evalFFNResidualVec_coordQuantizeFFNs_oob {d : ℕ} (r : Fin d) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) {K : ℕ} (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K)
    {x : Fin d → ℝ} (hx : B + η ≤ |x r|) :
    evalFFNResidualVec (coordQuantizeFFNs r B η K) x r = quantizeOOBVal B K := by
  rw [evalFFNResidualVec_coordQuantizeFFNs_eq]
  have hclamp : cqStage1 r B η x r = B + 10 := by
    rw [cqStage1, Pi.add_apply, clampSymmetricFFN_eval_eq]
    exact clampSymmetric_eq_of_abs_ge hη hB hx
  have hsep : cqStage2 r B η K x r = (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10) := by
    rw [cqStage2, sepFFNList]
    exact (evalFFNResidualVec_sepPrefix r hB hη hK hηK (K - 1) le_rfl (cqStage1 r B η x)).2.2.2
      hclamp
  have hflat : cqStage3 r B η K x r = (B + 10) + ((K - 1 : ℕ) : ℝ) * (2 * B + 10) := by
    rw [cqStage3, flattenFFNList]
    exact (evalFFNResidualVec_flattenPrefix r hB hη hK hηK K le_rfl (cqStage2 r B η K x)).2.2 hsep
  have hshift : cqStage4 r B η K x r = quantizeOOBVal B K := by
    rw [cqStage4, Pi.add_apply, shiftCoordFFN_eval_eq, hflat, quantizeOOBVal_def]
  rw [moverFFNList]
  exact (evalFFNResidualVec_moverPrefix r hB hK K le_rfl (cqStage4 r B η K x)).2.2 hshift

/-- Full `d`-coordinate quantizer applying `coordQuantizeFFNs r B η K` sequentially to each
coordinate `r : Fin d`. -/
noncomputable def allCoordsQuantizeFFNs (d K : ℕ) (B η : ℝ) : List (FeedForwardSublayer d 4) :=
  (List.finRange d).flatMap fun r ↦ coordQuantizeFFNs r B η K

/-- Coordinatewise reduction of `allCoordsQuantizeFFNs`: coordinate `r` depends solely on `x r`
via `coordQuantizeFFNs r B η K`. -/
theorem evalFFNResidualVec_allCoordsQuantizeFFNs_apply {d K : ℕ} (B η : ℝ) (x : Fin d → ℝ)
    (r : Fin d) :
    evalFFNResidualVec (allCoordsQuantizeFFNs d K B η) x r =
      evalFFNResidualVec (coordQuantizeFFNs r B η K) x r := by
  have hres := evalFFNResidualVec_flatMap_coord
    (fs := fun r ↦ coordQuantizeFFNs r B η K)
    (fun r r' hr F hF z ↦ by
      simp only [coordQuantizeFFNs, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hF
      rcases hF with (((rfl | hF) | hF) | rfl) | hF
      · exact clampSymmetricFFN_eval_ne hr B η (B + 10) z
      · exact sepFFNList_eval_ne hr B η K F hF z
      · exact flattenFFNList_eval_ne hr B η K F hF z
      · exact shiftCoordFFN_eval_ne hr _ z
      · exact moverFFNList_eval_ne hr B K F hF z)
    (fun r F hF ↦ coordQuantizeFFNs_eval_eq_of_coord_eq r B η K F hF)
    (List.nodup_finRange d) x r
  simpa [allCoordsQuantizeFFNs, List.mem_finRange] using hres

/-- Global range invariant for `allCoordsQuantizeFFNs`: every output coordinate lies in
`[0, quantizeOOBVal B K]`. -/
theorem evalFFNResidualVec_allCoordsQuantizeFFNs_mem_Icc {d K : ℕ} {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K)
    (x : Fin d → ℝ) (r : Fin d) :
    evalFFNResidualVec (allCoordsQuantizeFFNs d K B η) x r ∈ Set.Icc 0 (quantizeOOBVal B K) := by
  rw [evalFFNResidualVec_allCoordsQuantizeFFNs_apply]
  exact evalFFNResidualVec_coordQuantizeFFNs_mem_Icc r hB hη hK hηK x

/-- Multi-coordinate good-bin quantization: if `x r ∈ goodBin B K η (k r)` for all `r`,
`allCoordsQuantizeFFNs` outputs `fun r ↦ (k r : ℝ)`. -/
theorem evalFFNResidualVec_allCoordsQuantizeFFNs_good {d K : ℕ} {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K)
    {k : Fin d → ℕ} (hk : ∀ r, k r < K) {x : Fin d → ℝ}
    (hx : ∀ r, x r ∈ goodBin B K η (k r)) (r : Fin d) :
    evalFFNResidualVec (allCoordsQuantizeFFNs d K B η) x r = (k r : ℝ) := by
  rw [evalFFNResidualVec_allCoordsQuantizeFFNs_apply]
  exact evalFFNResidualVec_coordQuantizeFFNs_good r hB hη hK hηK (hk r) (hx r)

/-- Multi-coordinate out-of-bounds quantization: any coordinate with `B + η ≤ |x r₀|` is
mapped to `quantizeOOBVal B K`. -/
theorem evalFFNResidualVec_allCoordsQuantizeFFNs_oob {d K : ℕ} {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K)
    {x : Fin d → ℝ} {r₀ : Fin d} (hx : B + η ≤ |x r₀|) :
    evalFFNResidualVec (allCoordsQuantizeFFNs d K B η) x r₀ = quantizeOOBVal B K := by
  rw [evalFFNResidualVec_allCoordsQuantizeFFNs_apply]
  exact evalFFNResidualVec_coordQuantizeFFNs_oob r₀ hB hη hK hηK hx

end CoordQuantize

/-! ### 3. Tokenwise Base-`K` Packing and Out-of-Bounds Aggregation -/

section TokenPacker

/-- Tokenwise base-`K` packer and out-of-bounds sentinel aggregator acting on quantized
coordinates, placing the packed label `1 + flatGridIndex K k` or the sentinel
`10000 * (K ^ d) ^ 2` into coordinate `0` (`⟨0, hd⟩`) while leaving `r ≠ ⟨0, hd⟩` fixed. -/
noncomputable def tokenPackOOBFFNs {d : ℕ} (hd : 0 < d) (K : ℕ) :
    List (FeedForwardSublayer d 4) :=
  let C : ℝ := 10000 * ((K ^ d : ℕ) : ℝ) ^ 2
  [shiftCoordFFN ⟨0, hd⟩ 1, oobLiftCoordZeroFFN hd K C] ++
    (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
      packCoordStepFFN hd r K C) ++
    [upperClampFFN ⟨0, hd⟩ C]

lemma tokenPackOOBFFNs_def {d : ℕ} (hd : 0 < d) (K : ℕ) :
    tokenPackOOBFFNs hd K =
      let C : ℝ := 10000 * ((K ^ d : ℕ) : ℝ) ^ 2
      [shiftCoordFFN ⟨0, hd⟩ 1, oobLiftCoordZeroFFN hd K C] ++
        (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
          packCoordStepFFN hd r K C) ++
        [upperClampFFN ⟨0, hd⟩ C] := by rfl

/-- `tokenPackOOBFFNs` leaves every coordinate `r' ≠ ⟨0, hd⟩` untouched. -/
@[simp, grind =]
theorem evalFFNResidualVec_tokenPackOOBFFNs_ne {d : ℕ} (hd : 0 < d) (K : ℕ)
    {r' : Fin d} (hr : r' ≠ ⟨0, hd⟩) (x : Fin d → ℝ) :
    evalFFNResidualVec (tokenPackOOBFFNs hd K) x r' = x r' := by
  refine evalFFNResidualVec_eq_of_forall_eval_eq_zero (fun F hF z ↦ ?_) x
  simp only [tokenPackOOBFFNs_def, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hF
  rcases hF with ((rfl | rfl) | ⟨r, _, rfl⟩) | rfl
  · exact shiftCoordFFN_eval_ne hr 1 z
  · exact oobLiftCoordZeroFFN_eval_ne hd K _ hr z
  · exact packCoordStepFFN_eval_ne hd r K _ hr z
  · exact upperClampFFN_eval_ne hr _ z

private lemma evalFFNResidualVec_packCoordList {d : ℕ} (hd : 0 < d) (K : ℕ) (C : ℝ) :
    ∀ (rs : List (Fin d)), (∀ r ∈ rs, r ≠ ⟨0, hd⟩) → ∀ z : Fin d → ℝ,
      evalFFNResidualVec (rs.map fun r ↦ packCoordStepFFN hd r K C) z ⟨0, hd⟩ =
        z ⟨0, hd⟩ +
          (rs.map fun r ↦
            ((K ^ r.val : ℕ) : ℝ) * relu (z r) +
              C * relu (z r - ((K - 1 : ℕ) : ℝ))).sum := by
  intro rs hrs z
  induction rs generalizing z with
  | nil => simp
  | cons r rs ih =>
    have hr0 : r ≠ ⟨0, hd⟩ := hrs r List.mem_cons_self
    have hrs' : ∀ s ∈ rs, s ≠ ⟨0, hd⟩ := fun s hs ↦ hrs s (List.mem_cons_of_mem r hs)
    rw [List.map_cons, evalFFNResidualVec_cons, ih hrs']
    have hhead0 : (z + (packCoordStepFFN hd r K C).eval relu z) ⟨0, hd⟩ =
        z ⟨0, hd⟩ + ((K ^ r.val : ℕ) : ℝ) * relu (z r) +
          C * relu (z r - ((K - 1 : ℕ) : ℝ)) := by
      rw [Pi.add_apply, packCoordStepFFN_eval_eq]
    have hcongr :
        (rs.map fun s ↦
          ((K ^ s.val : ℕ) : ℝ) *
            relu ((z + (packCoordStepFFN hd r K C).eval relu z) s) +
            C * relu ((z + (packCoordStepFFN hd r K C).eval relu z) s -
              ((K - 1 : ℕ) : ℝ))) =
        (rs.map fun s ↦
          ((K ^ s.val : ℕ) : ℝ) * relu (z s) +
            C * relu (z s - ((K - 1 : ℕ) : ℝ))) := by
      refine List.map_congr_left fun s hs ↦ ?_
      have hs0 : s ≠ ⟨0, hd⟩ := hrs' s hs
      rw [Pi.add_apply, packCoordStepFFN_eval_ne hd r K C hs0 z, add_zero]
    rw [hhead0, hcongr, List.map_cons, List.sum_cons]
    ring

private lemma sum_map_filter_ne_zero {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) :
    (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map f).sum =
      (∑ r : Fin d, f r) - f ⟨0, hd⟩ := by
  have hsum_nodup : ∀ {l : List (Fin d)}, l.Nodup → (l.map f).sum = ∑ r ∈ l.toFinset, f r := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (List.mem_toFinset.not.mpr hl.1), ih hl.2]
  set rs : List (Fin d) := (List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)
  have hrs_nodup : rs.Nodup := (List.nodup_finRange d).filter _
  have hset : rs.toFinset = Finset.univ.erase ⟨0, hd⟩ := by
    ext r
    simp [rs]
  rw [hsum_nodup hrs_nodup, hset]
  have hadd := Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hd⟩)
  linarith

private lemma mem_filter_ne_zero {d : ℕ} (hd : 0 < d) (r : Fin d) :
    r ∈ (List.finRange d).filter (fun s ↦ s ≠ ⟨0, hd⟩) ↔ r ≠ ⟨0, hd⟩ := by
  simp [List.mem_filter, List.mem_finRange]

private lemma evalFFNResidualVec_tokenPackOOBFFNs_eq {d : ℕ} (hd : 0 < d) (K : ℕ)
    (x : Fin d → ℝ) :
    evalFFNResidualVec (tokenPackOOBFFNs hd K) x ⟨0, hd⟩ =
      min
        (x ⟨0, hd⟩ + 1 +
          (10000 * ((K ^ d : ℕ) : ℝ) ^ 2) * relu (x ⟨0, hd⟩ + 1 - K) +
          (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
            ((K ^ r.val : ℕ) : ℝ) * relu (x r) +
              (10000 * ((K ^ d : ℕ) : ℝ) ^ 2) * relu (x r - ((K - 1 : ℕ) : ℝ))).sum)
        (10000 * ((K ^ d : ℕ) : ℝ) ^ 2) := by
  set C : ℝ := 10000 * ((K ^ d : ℕ) : ℝ) ^ 2
  simp only [tokenPackOOBFFNs_def, evalFFNResidualVec_append, evalFFNResidualVec_cons,
    evalFFNResidualVec_nil]
  set z₁ := x + (shiftCoordFFN ⟨0, hd⟩ 1).eval relu x
  set z₂ := z₁ + (oobLiftCoordZeroFFN hd K C).eval relu z₁
  set fs := ((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
    packCoordStepFFN hd r K C
  set z₃ := evalFFNResidualVec fs z₂
  have hz₁_0 : z₁ ⟨0, hd⟩ = x ⟨0, hd⟩ + 1 := by
    dsimp only [z₁]
    rw [Pi.add_apply, shiftCoordFFN_eval_eq]
  have hz₁_ne : ∀ r ≠ ⟨0, hd⟩, z₁ r = x r := fun r hr ↦ by
    dsimp only [z₁]
    rw [Pi.add_apply, shiftCoordFFN_eval_ne hr, add_zero]
  have hz₂_0 : z₂ ⟨0, hd⟩ = x ⟨0, hd⟩ + 1 + C * relu (x ⟨0, hd⟩ + 1 - K) := by
    dsimp only [z₂]
    rw [Pi.add_apply, oobLiftCoordZeroFFN_eval_eq, hz₁_0]
  have hz₂_ne : ∀ r ≠ ⟨0, hd⟩, z₂ r = x r := fun r hr ↦ by
    dsimp only [z₂]
    rw [Pi.add_apply, oobLiftCoordZeroFFN_eval_ne hd K C hr, add_zero, hz₁_ne r hr]
  have hz₃_0 :
      z₃ ⟨0, hd⟩ =
        x ⟨0, hd⟩ + 1 + C * relu (x ⟨0, hd⟩ + 1 - K) +
          (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
            ((K ^ r.val : ℕ) : ℝ) * relu (x r) +
              C * relu (x r - ((K - 1 : ℕ) : ℝ))).sum := by
    dsimp only [z₃, fs]
    rw [evalFFNResidualVec_packCoordList hd K C _ (fun r hr ↦ (mem_filter_ne_zero hd r).mp hr) z₂,
      hz₂_0]
    congr 2
    refine List.map_congr_left fun r hr ↦ ?_
    rw [hz₂_ne r ((mem_filter_ne_zero hd r).mp hr)]
  rw [Pi.add_apply, upperClampFFN_eval_eq, hz₃_0]

/-- Global range invariant: for `1 ≤ K` and `∀ r, 0 ≤ x r`, `tokenPackOOBFFNs` maps coordinate
`0` into `[1, 10000 * (K ^ d) ^ 2]`. -/
theorem evalFFNResidualVec_tokenPackOOBFFNs_mem_Icc {d : ℕ} (hd : 0 < d) {K : ℕ} (hK : 1 ≤ K)
    {x : Fin d → ℝ} (hx : ∀ r, 0 ≤ x r) :
    evalFFNResidualVec (tokenPackOOBFFNs hd K) x ⟨0, hd⟩ ∈
      Set.Icc 1 (10000 * ((K ^ d : ℕ) : ℝ) ^ 2) := by
  rw [evalFFNResidualVec_tokenPackOOBFFNs_eq]
  set C : ℝ := 10000 * ((K ^ d : ℕ) : ℝ) ^ 2
  have hKd : (1 : ℝ) ≤ (K ^ d : ℕ) := by exact_mod_cast Nat.one_le_pow d K hK
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith
  have hC0 : 0 ≤ C := by linarith
  have hsum_nonneg :
      0 ≤ (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
        ((K ^ r.val : ℕ) : ℝ) * relu (x r) + C * relu (x r - ((K - 1 : ℕ) : ℝ))).sum :=
    List.sum_nonneg fun y hy ↦ by
      simp only [List.mem_map] at hy
      rcases hy with ⟨r, _, rfl⟩
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (relu_nonneg _))
        (mul_nonneg hC0 (relu_nonneg _))
  have hge1 :
      1 ≤ x ⟨0, hd⟩ + 1 + C * relu (x ⟨0, hd⟩ + 1 - K) +
        (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
          ((K ^ r.val : ℕ) : ℝ) * relu (x r) + C * relu (x r - ((K - 1 : ℕ) : ℝ))).sum := by
    have h0 := hx ⟨0, hd⟩
    have hlift : 0 ≤ C * relu (x ⟨0, hd⟩ + 1 - K) := mul_nonneg hC0 (relu_nonneg _)
    linarith
  exact ⟨le_min hge1 hC1, min_le_right _ _⟩

/-- Good-token packing: for `2 ≤ K` and integer grid digits `x r = (k r : ℝ)` with `k r < K`,
`tokenPackOOBFFNs` outputs `1 + (flatGridIndex K k : ℝ)` in coordinate `0`. -/
theorem evalFFNResidualVec_tokenPackOOBFFNs_good {d : ℕ} (hd : 0 < d) {K : ℕ} (hK : 2 ≤ K)
    {k : Fin d → ℕ} (hk : ∀ r, k r < K) {x : Fin d → ℝ} (hx : ∀ r, x r = (k r : ℝ)) :
    evalFFNResidualVec (tokenPackOOBFFNs hd K) x ⟨0, hd⟩ =
      1 + (flatGridIndex K k : ℝ) := by
  rw [evalFFNResidualVec_tokenPackOOBFFNs_eq]
  set C : ℝ := 10000 * ((K ^ d : ℕ) : ℝ) ^ 2
  have hk0_le : (k ⟨0, hd⟩ : ℝ) + 1 ≤ (K : ℝ) := by
    exact_mod_cast (hk ⟨0, hd⟩ : k ⟨0, hd⟩ + 1 ≤ K)
  have h0_term : x ⟨0, hd⟩ + 1 + C * relu (x ⟨0, hd⟩ + 1 - K) = (k ⟨0, hd⟩ : ℝ) + 1 := by
    rw [hx ⟨0, hd⟩, relu_eq_zero_of_nonpos (by linarith), mul_zero, add_zero]
  have hcongr :
      (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
        ((K ^ r.val : ℕ) : ℝ) * relu (x r) + C * relu (x r - ((K - 1 : ℕ) : ℝ))) =
      (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
        ((K ^ r.val : ℕ) : ℝ) * (k r : ℝ)) := by
    refine List.map_congr_left fun r _ ↦ ?_
    have hkr : (k r : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := hk r; omega : k r ≤ K - 1)
    rw [hx r, relu_eq_self_of_nonneg (Nat.cast_nonneg _),
      relu_eq_zero_of_nonpos (by linarith), mul_zero, add_zero]
  have hsum_flat :
      (k ⟨0, hd⟩ : ℝ) + 1 +
        (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map fun r ↦
          ((K ^ r.val : ℕ) : ℝ) * (k r : ℝ)).sum =
        1 + (flatGridIndex K k : ℝ) := by
    rw [sum_map_filter_ne_zero hd fun r ↦ ((K ^ r.val : ℕ) : ℝ) * (k r : ℝ),
      Fin.val_mk, pow_zero, Nat.cast_one, one_mul, flatGridIndex_def]
    push_cast
    simp only [mul_comm]
    ring
  have hbound : 1 + (flatGridIndex K k : ℝ) ≤ C := by
    have hlt : flatGridIndex K k + 1 ≤ K ^ d := flatGridIndex_lt hk
    have hltR : 1 + (flatGridIndex K k : ℝ) ≤ ((K ^ d : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + flatGridIndex K k ≤ K ^ d)
    have hKd1 : (1 : ℝ) ≤ ((K ^ d : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow d K (by omega)
    dsimp [C]
    nlinarith
  rw [h0_term, hcongr, hsum_flat, min_eq_left hbound]

/-- Out-of-bounds token collapse: for `2 ≤ K`, `∀ r, 0 ≤ x r`, and any out-of-bounds coordinate
`(K : ℝ) ≤ x r₀`, `tokenPackOOBFFNs` outputs `10000 * (K ^ d) ^ 2` in coordinate `0`. -/
theorem evalFFNResidualVec_tokenPackOOBFFNs_oob {d : ℕ} (hd : 0 < d) {K : ℕ} (hK : 2 ≤ K)
    {x : Fin d → ℝ} (hx : ∀ r, 0 ≤ x r) {r₀ : Fin d} (hoob : (K : ℝ) ≤ x r₀) :
    evalFFNResidualVec (tokenPackOOBFFNs hd K) x ⟨0, hd⟩ = 10000 * ((K ^ d : ℕ) : ℝ) ^ 2 := by
  rw [evalFFNResidualVec_tokenPackOOBFFNs_eq]
  set C : ℝ := 10000 * ((K ^ d : ℕ) : ℝ) ^ 2
  have hC0 : 0 ≤ C := by positivity
  set term : Fin d → ℝ := fun r ↦
    ((K ^ r.val : ℕ) : ℝ) * relu (x r) + C * relu (x r - ((K - 1 : ℕ) : ℝ))
  have hterm_nonneg : ∀ r, 0 ≤ term r := fun r ↦
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (relu_nonneg _)) (mul_nonneg hC0 (relu_nonneg _))
  have hsum_nonneg : 0 ≤ (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map term).sum :=
    List.sum_nonneg fun y hy ↦ by
      simp only [List.mem_map] at hy
      rcases hy with ⟨r, _, rfl⟩
      exact hterm_nonneg r
  have hge_C :
      C ≤ x ⟨0, hd⟩ + 1 + C * relu (x ⟨0, hd⟩ + 1 - K) +
        (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map term).sum := by
    by_cases hr₀ : r₀ = ⟨0, hd⟩
    · subst hr₀
      have h1 : 1 ≤ x ⟨0, hd⟩ + 1 - K := by linarith
      have h2 : C ≤ C * relu (x ⟨0, hd⟩ + 1 - K) := by
        rw [relu_eq_self_of_nonneg (by linarith)]
        exact le_mul_of_one_le_right hC0 h1
      have h0 := hx ⟨0, hd⟩
      linarith
    · have hmem : r₀ ∈ (List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩) :=
        (mem_filter_ne_zero hd r₀).mpr hr₀
      have hterm_mem : term r₀ ∈ ((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map term :=
        List.mem_map.mpr ⟨r₀, hmem, rfl⟩
      have hle_sum : term r₀ ≤ (((List.finRange d).filter (fun r ↦ r ≠ ⟨0, hd⟩)).map term).sum :=
        List.single_le_sum (fun y hy ↦ by
          simp only [List.mem_map] at hy
          rcases hy with ⟨r, _, rfl⟩
          exact hterm_nonneg r) _ hterm_mem
      have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
        exact_mod_cast (by omega : K - 1 + 1 = K)
      have hC_le : C ≤ C * relu (x r₀ - ((K - 1 : ℕ) : ℝ)) := by
        rw [relu_eq_self_of_nonneg (by linarith)]
        exact le_mul_of_one_le_right hC0 (by linarith)
      have hmul_nn : 0 ≤ ((K ^ r₀.val : ℕ) : ℝ) * relu (x r₀) :=
        mul_nonneg (Nat.cast_nonneg _) (relu_nonneg _)
      have h0 := hx ⟨0, hd⟩
      have hlift : 0 ≤ C * relu (x ⟨0, hd⟩ + 1 - K) := mul_nonneg hC0 (relu_nonneg _)
      linarith
  exact min_eq_right hge_C

end TokenPacker

end NeuralNetwork
