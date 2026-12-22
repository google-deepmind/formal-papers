module

public import PaperLib.Combinatorics.Discrepancy.Basic

/-!
# Beck--Fiala Discrepancy and Coordinate $\ell_1$-Filtering

This module develops coordinate $\ell_1$-weights, Markov heavy-coordinate cardinality bounds, and
$\ell_1$-filtering dimension reduction for classical and online prefix Beck--Fiala discrepancy over
finite coordinate spaces.

1. **Coordinate $\ell_1$-weights and zero-extensions (`Discrepancy.coordL1Weight`,
   `Discrepancy.heavyCoords`, `Discrepancy.heavyCoordRestrict`)**: seminorm properties of column
   $\ell_1$-weights, $\ell_1$-norm preservation under injective zero-extension, $\ell_1$-norm
   contraction under subtype restriction followed by zero-extension, and evaluation formulas for
   heavy-coordinate restrictions.
2. **Light-coordinate automatic bounds and Fubini--Markov cardinality**: signed prefix and full
   sums at coordinate $i$ are bounded by `Discrepancy.coordL1Weight v i` (hence by $1$ whenever
   $i \notin \mathrm{heavyCoords}(v)$), while Fubini summation shows that any Beck--Fiala sequence
   of length $n$ has total coordinate $\ell_1$-weight at most $n$ and therefore at most $n$ heavy
   coordinates (strictly fewer than $n$ when $n > 0$).
3. **Dimension reduction to horizon $n$ and $n - 1$**: any classical or prefix Beck--Fiala bound
   $C$ at dimension $n$ (or $n - 1$ when $n > 0$) lifts to $\max(1, C)$ across every finite
   coordinate space, yielding
   $\mathrm{disc}^{\mathrm{pref}}_{\mathrm{BF}}(n, m) \le
   \max(1, \mathrm{disc}^{\mathrm{pref}}_{\mathrm{BF}}(n, n))$ (`prefixBeckFialaDiscrepancy`)
   and, for $n > 0$,
   $\mathrm{disc}^{\mathrm{pref}}_{\mathrm{BF}}(n, m) \le
   \max(1, \mathrm{disc}^{\mathrm{pref}}_{\mathrm{BF}}(n, n - 1))$.

## Main declarations

- `Discrepancy.coordL1Weight`, `Discrepancy.heavyCoords`, `Discrepancy.heavyCoordRestrict`:
  coordinate $\ell_1$-weight $W_i(v) = \sum_j |v_{j,i}|$, heavy coordinate set
  $\{i \mid 1 < W_i(v)\}$, and zero-extended restriction to heavy coordinates.
- `Discrepancy.sum_abs_extend_eq`, `Discrepancy.norm_toLp_one_extend_eq`,
  `Discrepancy.sum_abs_extend_subtype_le`, `Discrepancy.norm_toLp_one_extend_subtype_le`,
  `Discrepancy.extend_subtype_mem_l1Ball`: $\ell_1$-norm preservation and subtype contraction for
  injective zero-extensions.
- `Discrepancy.abs_signedPrefixSum_le_one_of_notMem_heavyCoords`,
  `Discrepancy.abs_signedSum_le_one_of_notMem_heavyCoords`: automatic discrepancy bound $1$ on
  light coordinates for every sign vector.
- `Discrepancy.IsBeckFialaSeq.sum_coordL1Weight_le`,
  `Discrepancy.IsBeckFialaSeq.card_heavyCoords_le`,
  `Discrepancy.IsBeckFialaSeq.card_heavyCoords_lt`,
  `Discrepancy.IsBeckFialaSeq.card_heavyCoords_le_pred`: Fubini--Markov heavy-coordinate bounds.
- `Discrepancy.isPrefixBeckFialaBound_max_of_diag`, `Discrepancy.isBeckFialaBound_max_of_diag`,
  `Discrepancy.isPrefixBeckFialaBound_max_of_pred`, `Discrepancy.isBeckFialaBound_max_of_pred`,
  `Discrepancy.prefixBeckFialaDiscrepancy_le_max_diag`,
  `Discrepancy.prefixBeckFialaDiscrepancy_le_max_pred`: dimension reduction to $n$ and $n - 1$.
-/

@[expose] public section

namespace Discrepancy

/-! ### Section 1: Coordinate $\ell_1$-Weights and Zero-Extensions -/

section CoordWeights

variable {n : ℕ} {ι : Type*}

/-- Coordinate $\ell_1$-weight $W_i(v) = \sum_{j < n} |v_{j,i}|$ of a vector sequence at $i$. -/
def coordL1Weight (v : Fin n → ι → ℝ) (i : ι) : ℝ := ∑ j : Fin n, |v j i|

/-- Function-level definitional formula for `Discrepancy.coordL1Weight`. -/
lemma coordL1Weight_def (v : Fin n → ι → ℝ) :
    coordL1Weight v = fun i ↦ ∑ j : Fin n, |v j i| := rfl

/-- Pointwise evaluation formula for `Discrepancy.coordL1Weight`. -/
@[simp, grind =] lemma coordL1Weight_apply (v : Fin n → ι → ℝ) (i : ι) :
    coordL1Weight v i = ∑ j : Fin n, |v j i| := rfl

/-- The zero vector sequence has coordinate $\ell_1$-weight $0$ at every coordinate. -/
lemma coordL1Weight_zero (i : ι) : coordL1Weight (0 : Fin n → ι → ℝ) i = 0 := by simp

/-- Negating a vector sequence preserves every coordinate $\ell_1$-weight. -/
lemma coordL1Weight_neg (v : Fin n → ι → ℝ) (i : ι) :
    coordL1Weight (-v) i = coordL1Weight v i := by simp

/-- Scalar multiplication scales `Discrepancy.coordL1Weight` by $|c|$. -/
lemma coordL1Weight_smul (c : ℝ) (v : Fin n → ι → ℝ) (i : ι) :
    coordL1Weight (c • v) i = |c| * coordL1Weight v i := by
  rw [coordL1Weight_apply, coordL1Weight_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ _root_.abs_mul c (v j i)

/-- Pointwise multiplication by a constant $c$ scales `Discrepancy.coordL1Weight` by $|c|$. -/
lemma coordL1Weight_const_mul (c : ℝ) (v : Fin n → ι → ℝ) (i : ι) :
    coordL1Weight (fun j r ↦ c * v j r) i = |c| * coordL1Weight v i :=
  coordL1Weight_smul c v i

/-- Triangle inequality (subadditivity) for `Discrepancy.coordL1Weight`. -/
lemma coordL1Weight_add_le (u v : Fin n → ι → ℝ) (i : ι) :
    coordL1Weight (u + v) i ≤ coordL1Weight u i + coordL1Weight v i := by
  rw [coordL1Weight_apply, coordL1Weight_apply, coordL1Weight_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_add_le (u j i) (v j i)

/-- Every coordinate $\ell_1$-weight is nonnegative. -/
lemma coordL1Weight_nonneg (v : Fin n → ι → ℝ) (i : ι) : 0 ≤ coordL1Weight v i := by
  rw [coordL1Weight_apply]
  exact Finset.sum_nonneg fun j _ ↦ abs_nonneg (v j i)

/-- For any sign vector $\varepsilon$, every prefix signed sum at coordinate $i$ has absolute
value at most `Discrepancy.coordL1Weight v i`. -/
theorem abs_signedPrefixSum_le_coordL1Weight {ε : Fin n → ℝ} (hε : IsSignVector ε)
    (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) :
    |∑ j ∈ Finset.Iic k, ε j * v j i| ≤ coordL1Weight v i := by
  rw [coordL1Weight_apply]
  exact (abs_signedPrefixSum_le_sum_abs hε v k i).trans
    (Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (v j i))

/-- For any sign vector $\varepsilon$, the full signed sum at coordinate $i$ has absolute value
at most `Discrepancy.coordL1Weight v i`. -/
theorem abs_signedSum_le_coordL1Weight {ε : Fin n → ℝ} (hε : IsSignVector ε)
    (v : Fin n → ι → ℝ) (i : ι) :
    |∑ j : Fin n, ε j * v j i| ≤ coordL1Weight v i := by
  rw [coordL1Weight_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun j _ ↦ hε.abs_mul j (v j i))

end CoordWeights

section ZeroExtend

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Extending $w : \iota \to \mathbb{R}$ by zero along an injection
$e : \iota \hookrightarrow \kappa$ preserves the sum of absolute coordinate values. -/
theorem sum_abs_extend_eq {e : ι → κ} (he : Function.Injective e) (w : ι → ℝ) :
    ∑ y : κ, |Function.extend e w 0 y| = ∑ i : ι, |w i| := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [he.extend_apply]
  · intro y _ hy
    rw [Function.extend_apply' _ _ _ (by simpa using hy), Pi.zero_apply, abs_zero]

/-- Extending $w : \iota \to \mathbb{R}$ by zero along an injection preserves its `PiLp 1` norm. -/
theorem norm_toLp_one_extend_eq {e : ι → κ} (he : Function.Injective e) (w : ι → ℝ) :
    ‖WithLp.toLp 1 (Function.extend e w 0)‖ = ‖WithLp.toLp 1 w‖ := by
  simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using sum_abs_extend_eq he w

/-- Restricting $w : \iota \to \mathbb{R}$ to a subtype and extending by zero along an injection
into $\kappa$ does not increase the sum of absolute coordinate values. -/
theorem sum_abs_extend_subtype_le {P : ι → Prop} {e : {x : ι // P x} → κ}
    (he : Function.Injective e) (w : ι → ℝ) :
    ∑ y : κ, |Function.extend e (fun x ↦ w x.val) 0 y| ≤ ∑ i : ι, |w i| := by
  classical
  calc
    ∑ y : κ, |Function.extend e (fun x ↦ w x.val) 0 y|
      = ∑ x : {x : ι // P x}, |w x.val| := sum_abs_extend_eq he (fun x ↦ w x.val)
    _ = ∑ i ∈ Finset.univ.filter P, |w i| :=
        (Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp) (fun i ↦ |w i|)).symm
    _ ≤ ∑ i : ι, |w i| := Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (w i)

/-- Restricting $w : \iota \to \mathbb{R}$ to a subtype and extending by zero along an injection
into $\kappa$ contracts its `PiLp 1` norm. -/
theorem norm_toLp_one_extend_subtype_le {P : ι → Prop} {e : {x : ι // P x} → κ}
    (he : Function.Injective e) (w : ι → ℝ) :
    ‖WithLp.toLp 1 (Function.extend e (fun x ↦ w x.val) 0)‖ ≤ ‖WithLp.toLp 1 w‖ := by
  simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using sum_abs_extend_subtype_le he w

/-- Restricting $w \in \mathrm{l1Ball}(\iota)$ to a subtype and extending by zero along an
injection into $\kappa$ produces a vector in `TauCeti.l1Ball κ`. -/
lemma extend_subtype_mem_l1Ball {P : ι → Prop} {e : {x : ι // P x} → κ}
    (he : Function.Injective e) {w : ι → ℝ} (hw : w ∈ TauCeti.l1Ball ι) :
    Function.extend e (fun x ↦ w x.val) 0 ∈ TauCeti.l1Ball κ := by
  rw [TauCeti.mem_l1Ball]
  exact (sum_abs_extend_subtype_le he w).trans ((TauCeti.mem_l1Ball ι w).mp hw)

end ZeroExtend

/-! ### Section 2: Heavy Coordinates, Markov Bounds, and Dimension Reduction -/

private lemma exists_injective_fin_of_card_le {α : Type*} (s : Finset α) {k : ℕ}
    (hs : s.card ≤ k) : ∃ e : s → Fin k, Function.Injective e := by
  have hcard : Fintype.card s ≤ k := by rwa [Fintype.card_coe]
  exact ⟨Fin.castLEEmb hcard ∘ Fintype.equivFin s,
    (Fin.castLEEmb hcard).injective.comp (Fintype.equivFin s).injective⟩

section HeavyCoords

variable {n k : ℕ} {ι : Type*} [Fintype ι]

/-- The finite set of heavy coordinates $\{i \in \iota \mid 1 < W_i(v)\}$ of a sequence $v$. -/
noncomputable def heavyCoords (v : Fin n → ι → ℝ) : Finset ι :=
  have := Classical.propDecidable
  Finset.univ.filter fun i ↦ 1 < coordL1Weight v i

/-- Explicit `Finset.filter` formula for `Discrepancy.heavyCoords`. -/
lemma heavyCoords_def (v : Fin n → ι → ℝ) [DecidablePred fun i ↦ 1 < coordL1Weight v i] :
    heavyCoords v = Finset.univ.filter fun i ↦ 1 < coordL1Weight v i := by
  dsimp only [heavyCoords]; convert rfl

/-- Membership in `Discrepancy.heavyCoords v` means coordinate $\ell_1$-weight strictly over $1$. -/
@[simp, grind =] lemma mem_heavyCoords_iff {v : Fin n → ι → ℝ} {i : ι} :
    i ∈ heavyCoords v ↔ 1 < coordL1Weight v i := by
  classical
  rw [heavyCoords_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- A coordinate is light (not in `heavyCoords v`) iff its coordinate $\ell_1$-weight is $\le 1$. -/
lemma notMem_heavyCoords_iff {v : Fin n → ι → ℝ} {i : ι} :
    i ∉ heavyCoords v ↔ coordL1Weight v i ≤ 1 := by
  rw [mem_heavyCoords_iff, not_lt]

/-- Heavy-coordinate restriction of $v : \mathrm{Fin}\,n \to \iota \to \mathbb{R}$ along a map
$e : \mathrm{heavyCoords}(v) \to \mathrm{Fin}\,k$, extending by zero outside the range of $e$. -/
noncomputable def heavyCoordRestrict (v : Fin n → ι → ℝ)
    (e : heavyCoords v → Fin k) : Fin n → Fin k → ℝ :=
  fun j ↦ Function.extend e (fun x ↦ v j x.val) 0

/-- Explicit definitional formula for `Discrepancy.heavyCoordRestrict`. -/
lemma heavyCoordRestrict_def (v : Fin n → ι → ℝ) (e : heavyCoords v → Fin k) :
    heavyCoordRestrict v e = fun j ↦ Function.extend e (fun x ↦ v j x.val) 0 := rfl

/-- The $j$-th vector of `Discrepancy.heavyCoordRestrict v e` is the zero-extension along $e$. -/
lemma heavyCoordRestrict_eq_extend (v : Fin n → ι → ℝ) (e : heavyCoords v → Fin k) (j : Fin n) :
    heavyCoordRestrict v e j = Function.extend e (fun x ↦ v j x.val) 0 := rfl

/-- Along an injective reindexing $e$, `Discrepancy.heavyCoordRestrict` evaluates at $e(x)$ to the
original heavy coordinate $v_{j, x}$. -/
lemma heavyCoordRestrict_apply {v : Fin n → ι → ℝ} {e : heavyCoords v → Fin k}
    (he : Function.Injective e) (j : Fin n) (x : heavyCoords v) :
    heavyCoordRestrict v e j (e x) = v j x.val := by
  rw [heavyCoordRestrict_eq_extend]
  exact he.extend_apply (fun y : heavyCoords v ↦ v j y.val) 0 x

/-- Outside the range of $e$, `Discrepancy.heavyCoordRestrict` vanishes. -/
lemma heavyCoordRestrict_apply_of_notMem_range (v : Fin n → ι → ℝ) (e : heavyCoords v → Fin k)
    (j : Fin n) {y : Fin k} (hy : y ∉ Set.range e) :
    heavyCoordRestrict v e j y = 0 := by
  rw [heavyCoordRestrict_eq_extend, Function.extend_apply' _ _ _ (by simpa using hy),
    Pi.zero_apply]

/-- At any light coordinate $i \notin \mathrm{heavyCoords}(v)$, every prefix signed sum under any
sign vector $\varepsilon$ has absolute value at most $1$. -/
theorem abs_signedPrefixSum_le_one_of_notMem_heavyCoords {v : Fin n → ι → ℝ} {i : ι}
    (hi : i ∉ heavyCoords v) {ε : Fin n → ℝ} (hε : IsSignVector ε) (r : Fin n) :
    |∑ j ∈ Finset.Iic r, ε j * v j i| ≤ 1 :=
  (abs_signedPrefixSum_le_coordL1Weight hε v r i).trans (notMem_heavyCoords_iff.mp hi)

/-- At any light coordinate $i \notin \mathrm{heavyCoords}(v)$, the full signed sum under any sign
vector $\varepsilon$ has absolute value at most $1$. -/
theorem abs_signedSum_le_one_of_notMem_heavyCoords {v : Fin n → ι → ℝ} {i : ι}
    (hi : i ∉ heavyCoords v) {ε : Fin n → ℝ} (hε : IsSignVector ε) :
    |∑ j : Fin n, ε j * v j i| ≤ 1 :=
  (abs_signedSum_le_coordL1Weight hε v i).trans (notMem_heavyCoords_iff.mp hi)

/-- Fubini identity for coordinate $\ell_1$-weights: summing `Discrepancy.coordL1Weight v i` over
$i \in \iota$ equals summing $\sum_i |v_{j,i}|$ over $j \in \mathrm{Fin}\,n$. -/
theorem sum_coordL1Weight_eq_sum_sum_abs (v : Fin n → ι → ℝ) :
    ∑ i : ι, coordL1Weight v i = ∑ j : Fin n, ∑ i : ι, |v j i| := by
  simp only [coordL1Weight_apply]
  exact Finset.sum_comm

/-- Summing `Discrepancy.coordL1Weight v i` over $i \in \iota$ equals the sum of $\ell_1$-norms
$\sum_j \|v_j\|_1$. -/
theorem sum_coordL1Weight_eq_sum_norm_toLp_one (v : Fin n → ι → ℝ) :
    ∑ i : ι, coordL1Weight v i = ∑ j : Fin n, ‖WithLp.toLp 1 (v j)‖ := by
  rw [sum_coordL1Weight_eq_sum_sum_abs]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs]

/-- Total $\ell_1$-mass bound: a Beck--Fiala sequence of length $n$ has total coordinate
$\ell_1$-weight at most $n$. -/
theorem IsBeckFialaSeq.sum_coordL1Weight_le {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) :
    ∑ i : ι, coordL1Weight v i ≤ n := by
  rw [sum_coordL1Weight_eq_sum_norm_toLp_one]
  calc
    ∑ j : Fin n, ‖WithLp.toLp 1 (v j)‖
      ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ isBeckFialaSeq_iff_norm_toLp_le_one.mp hv j
    _ = n := by simp

/-- Markov heavy-coordinate bound: any Beck--Fiala sequence of length $n$ has at most $n$ heavy
coordinates. -/
theorem IsBeckFialaSeq.card_heavyCoords_le {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) :
    (heavyCoords v).card ≤ n := by
  have hcard : ((heavyCoords v).card : ℝ) ≤ n :=
    calc
      ((heavyCoords v).card : ℝ)
        = ∑ _i ∈ heavyCoords v, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ heavyCoords v, coordL1Weight v i :=
          Finset.sum_le_sum fun i hi ↦ (mem_heavyCoords_iff.mp hi).le
      _ ≤ ∑ i : ι, coordL1Weight v i :=
          Finset.sum_le_univ_sum_of_nonneg (coordL1Weight_nonneg v)
      _ ≤ n := hv.sum_coordL1Weight_le
  exact_mod_cast hcard

/-- Strict Markov heavy-coordinate bound: when $n > 0$, any Beck--Fiala sequence of length $n$ has
strictly fewer than $n$ heavy coordinates. -/
theorem IsBeckFialaSeq.card_heavyCoords_lt {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v)
    (hn : 0 < n) : (heavyCoords v).card < n := by
  rcases (heavyCoords v).eq_empty_or_nonempty with hempty | hne
  · simpa [hempty] using hn
  · have hlt : ((heavyCoords v).card : ℝ) < n :=
      calc
        ((heavyCoords v).card : ℝ)
          = ∑ _i ∈ heavyCoords v, (1 : ℝ) := by simp
        _ < ∑ i ∈ heavyCoords v, coordL1Weight v i :=
            Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ mem_heavyCoords_iff.mp hi
        _ ≤ ∑ i : ι, coordL1Weight v i :=
            Finset.sum_le_univ_sum_of_nonneg (coordL1Weight_nonneg v)
        _ ≤ n := hv.sum_coordL1Weight_le
    exact_mod_cast hlt

/-- When $n > 0$, any Beck--Fiala sequence of length $n$ has at most $n - 1$ heavy coordinates. -/
theorem IsBeckFialaSeq.card_heavyCoords_le_pred {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v)
    (hn : 0 < n) : (heavyCoords v).card ≤ n - 1 :=
  Nat.le_sub_one_of_lt (hv.card_heavyCoords_lt hn)

/-- Restricting a Beck--Fiala sequence to its heavy coordinates and extending by zero along an
injection into $\mathrm{Fin}\,k$ yields a Beck--Fiala sequence in $\mathbb{R}^k$. -/
theorem IsBeckFialaSeq.heavyCoordRestrict {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v)
    {e : heavyCoords v → Fin k} (he : Function.Injective e) :
    IsBeckFialaSeq (Discrepancy.heavyCoordRestrict v e) := by
  rw [isBeckFialaSeq_iff]
  intro j
  rw [heavyCoordRestrict_eq_extend]
  exact extend_subtype_mem_l1Ball he (isBeckFialaSeq_iff.mp hv j)

private lemma hasPrefixDiscrepancyAtMost_max_of_card_heavyCoords_le {C : ℝ}
    (hB : IsPrefixBeckFialaBound n k C) {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v)
    (hk : (heavyCoords v).card ≤ k) : HasPrefixDiscrepancyAtMost v (max 1 C) := by
  obtain ⟨e, he⟩ := exists_injective_fin_of_card_le (heavyCoords v) hk
  obtain ⟨ε, hε, hbound⟩ := hasPrefixDiscrepancyAtMost_iff.mp
    (isPrefixBeckFialaBound_iff.mp hB _ (hv.heavyCoordRestrict he))
  rw [hasPrefixDiscrepancyAtMost_iff]
  refine ⟨ε, hε, fun r i ↦ ?_⟩
  by_cases hi : i ∈ heavyCoords v
  · have hsum : (∑ j ∈ Finset.Iic r, ε j * v j i) =
        ∑ j ∈ Finset.Iic r, ε j * heavyCoordRestrict v e j (e ⟨i, hi⟩) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [heavyCoordRestrict_apply he j ⟨i, hi⟩]
    rw [hsum]
    exact (hbound r (e ⟨i, hi⟩)).trans (le_max_right 1 C)
  · exact (abs_signedPrefixSum_le_one_of_notMem_heavyCoords hi hε r).trans (le_max_left 1 C)

private lemma hasDiscrepancyAtMost_max_of_card_heavyCoords_le {C : ℝ}
    (hB : IsBeckFialaBound n k C) {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v)
    (hk : (heavyCoords v).card ≤ k) : HasDiscrepancyAtMost v (max 1 C) := by
  obtain ⟨e, he⟩ := exists_injective_fin_of_card_le (heavyCoords v) hk
  obtain ⟨ε, hε, hbound⟩ := hasDiscrepancyAtMost_iff.mp
    (isBeckFialaBound_iff.mp hB _ (hv.heavyCoordRestrict he))
  rw [hasDiscrepancyAtMost_iff]
  refine ⟨ε, hε, fun i ↦ ?_⟩
  by_cases hi : i ∈ heavyCoords v
  · have hsum : (∑ j : Fin n, ε j * v j i) =
        ∑ j : Fin n, ε j * heavyCoordRestrict v e j (e ⟨i, hi⟩) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [heavyCoordRestrict_apply he j ⟨i, hi⟩]
    rw [hsum]
    exact (hbound (e ⟨i, hi⟩)).trans (le_max_right 1 C)
  · exact (abs_signedSum_le_one_of_notMem_heavyCoords hi hε).trans (le_max_left 1 C)

/-- Coordinate $\ell_1$-filtering reduction to diagonal dimension $(n, n)$ for online prefix
discrepancy over any finite coordinate type $\iota$. -/
theorem hasPrefixDiscrepancyAtMost_max_of_isPrefixBeckFialaBound_diag {C : ℝ}
    (hB : IsPrefixBeckFialaBound n n C) {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) :
    HasPrefixDiscrepancyAtMost v (max 1 C) :=
  hasPrefixDiscrepancyAtMost_max_of_card_heavyCoords_le hB hv hv.card_heavyCoords_le

/-- Coordinate $\ell_1$-filtering reduction to diagonal dimension $(n, n)$ for classical
discrepancy over any finite coordinate type $\iota$. -/
theorem hasDiscrepancyAtMost_max_of_isBeckFialaBound_diag {C : ℝ}
    (hB : IsBeckFialaBound n n C) {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) :
    HasDiscrepancyAtMost v (max 1 C) :=
  hasDiscrepancyAtMost_max_of_card_heavyCoords_le hB hv hv.card_heavyCoords_le

/-- Strengthened coordinate $\ell_1$-filtering reduction to dimension $n - 1$ (when $n > 0$) for
online prefix discrepancy over any finite coordinate type $\iota$. -/
theorem hasPrefixDiscrepancyAtMost_max_of_isPrefixBeckFialaBound_pred (hn : 0 < n) {C : ℝ}
    (hB : IsPrefixBeckFialaBound n (n - 1) C) {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) :
    HasPrefixDiscrepancyAtMost v (max 1 C) :=
  hasPrefixDiscrepancyAtMost_max_of_card_heavyCoords_le hB hv (hv.card_heavyCoords_le_pred hn)

/-- Strengthened coordinate $\ell_1$-filtering reduction to dimension $n - 1$ (when $n > 0$) for
classical discrepancy over any finite coordinate type $\iota$. -/
theorem hasDiscrepancyAtMost_max_of_isBeckFialaBound_pred (hn : 0 < n) {C : ℝ}
    (hB : IsBeckFialaBound n (n - 1) C) {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) :
    HasDiscrepancyAtMost v (max 1 C) :=
  hasDiscrepancyAtMost_max_of_card_heavyCoords_le hB hv (hv.card_heavyCoords_le_pred hn)

end HeavyCoords

section FinReduction

variable {n m : ℕ} {C : ℝ}

/-- Any prefix Beck--Fiala bound $C$ for $(n, n)$ induces the dimension-free prefix bound
$\max(1, C)$ for $(n, m)$ across all $m \in \mathbb{N}$. -/
theorem isPrefixBeckFialaBound_max_of_diag (hB : IsPrefixBeckFialaBound n n C) :
    IsPrefixBeckFialaBound n m (max 1 C) :=
  isPrefixBeckFialaBound_iff.mpr fun _ hv ↦
    hasPrefixDiscrepancyAtMost_max_of_isPrefixBeckFialaBound_diag hB hv

/-- Any classical Beck--Fiala bound $C$ for $(n, n)$ induces the dimension-free classical bound
$\max(1, C)$ for $(n, m)$ across all $m \in \mathbb{N}$. -/
theorem isBeckFialaBound_max_of_diag (hB : IsBeckFialaBound n n C) :
    IsBeckFialaBound n m (max 1 C) :=
  isBeckFialaBound_iff.mpr fun _ hv ↦
    hasDiscrepancyAtMost_max_of_isBeckFialaBound_diag hB hv

/-- When $n > 0$, any prefix Beck--Fiala bound $C$ for $(n, n - 1)$ induces the prefix bound
$\max(1, C)$ for $(n, m)$ across all $m \in \mathbb{N}$. -/
theorem isPrefixBeckFialaBound_max_of_pred (hn : 0 < n)
    (hB : IsPrefixBeckFialaBound n (n - 1) C) : IsPrefixBeckFialaBound n m (max 1 C) :=
  isPrefixBeckFialaBound_iff.mpr fun _ hv ↦
    hasPrefixDiscrepancyAtMost_max_of_isPrefixBeckFialaBound_pred hn hB hv

/-- When $n > 0$, any classical Beck--Fiala bound $C$ for $(n, n - 1)$ induces the classical bound
$\max(1, C)$ for $(n, m)$ across all $m \in \mathbb{N}$. -/
theorem isBeckFialaBound_max_of_pred (hn : 0 < n)
    (hB : IsBeckFialaBound n (n - 1) C) : IsBeckFialaBound n m (max 1 C) :=
  isBeckFialaBound_iff.mpr fun _ hv ↦
    hasDiscrepancyAtMost_max_of_isBeckFialaBound_pred hn hB hv

/-- Optimal prefix Beck--Fiala discrepancy at $(n, m)$ never exceeds the maximum of $1$ and its
diagonal value at $(n, n)$. -/
theorem prefixBeckFialaDiscrepancy_le_max_diag (n m : ℕ) :
    prefixBeckFialaDiscrepancy n m ≤ max 1 (prefixBeckFialaDiscrepancy n n) :=
  prefixBeckFialaDiscrepancy_le_of_isPrefixBeckFialaBound
    (zero_le_one.trans (le_max_left 1 _))
    (isPrefixBeckFialaBound_max_of_diag (isPrefixBeckFialaBound_prefixBeckFialaDiscrepancy n n))

/-- When $n > 0$, optimal prefix Beck--Fiala discrepancy at $(n, m)$ never exceeds the maximum of
$1$ and its value at $(n, n - 1)$. -/
theorem prefixBeckFialaDiscrepancy_le_max_pred {n : ℕ} (hn : 0 < n) (m : ℕ) :
    prefixBeckFialaDiscrepancy n m ≤ max 1 (prefixBeckFialaDiscrepancy n (n - 1)) :=
  prefixBeckFialaDiscrepancy_le_of_isPrefixBeckFialaBound
    (zero_le_one.trans (le_max_left 1 _))
    (isPrefixBeckFialaBound_max_of_pred hn
      (isPrefixBeckFialaBound_prefixBeckFialaDiscrepancy n (n - 1)))

/-! ### Section 3: Non-Vacuity and Non-Tautology Witnesses on $\mathrm{Fin}\,2$ -/

/-- Nontrivial witness on `Fin 2`: there exists a Beck--Fiala sequence in $(\mathbb{R}^2)^2$
having both a heavy coordinate (`(heavyCoords v).Nonempty`) and a light coordinate
(`heavyCoords v ≠ Finset.univ`). -/
theorem exists_isBeckFialaSeq_heavyCoords_nonempty_and_ne_univ :
    ∃ v : Fin 2 → Fin 2 → ℝ,
      IsBeckFialaSeq v ∧ (heavyCoords v).Nonempty ∧ heavyCoords v ≠ Finset.univ := by
  let v : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 3 / 4 else 0
  have hv : IsBeckFialaSeq v := by
    rw [isBeckFialaSeq_iff]
    intro _
    rw [TauCeti.mem_l1Ball, Fin.sum_univ_two]
    norm_num [v]
  have h0 : (0 : Fin 2) ∈ heavyCoords v := by
    rw [mem_heavyCoords_iff, coordL1Weight_apply, Fin.sum_univ_two]
    norm_num [v]
  have h1 : (1 : Fin 2) ∉ heavyCoords v := by
    rw [notMem_heavyCoords_iff, coordL1Weight_apply, Fin.sum_univ_two]
    norm_num [v]
  exact ⟨v, hv, ⟨0, h0⟩, fun huniv ↦ h1 (huniv ▸ Finset.mem_univ 1)⟩

/-- Boundary witness on `Fin 2`: there exists a nonzero Beck--Fiala sequence in $(\mathbb{R}^2)^2$
reaching coordinate $\ell_1$-weight $1$ with `heavyCoords v = ∅`. -/
theorem exists_ne_zero_isBeckFialaSeq_heavyCoords_eq_empty :
    ∃ v : Fin 2 → Fin 2 → ℝ, v ≠ 0 ∧ IsBeckFialaSeq v ∧ heavyCoords v = ∅ := by
  let v : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 / 2 else 0
  have hv0 : v ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [v] at h00
  have hv : IsBeckFialaSeq v := by
    rw [isBeckFialaSeq_iff]
    intro _
    rw [TauCeti.mem_l1Ball, Fin.sum_univ_two]
    norm_num [v]
  have hempty : heavyCoords v = ∅ := Finset.ext fun i ↦
    ⟨fun hi ↦ absurd hi (by
      rw [notMem_heavyCoords_iff, coordL1Weight_apply, Fin.sum_univ_two]
      fin_cases i <;> norm_num [v]),
     fun hi ↦ (Finset.notMem_empty i hi).elim⟩
  exact ⟨v, hv0, hv, hempty⟩

end FinReduction

end Discrepancy
