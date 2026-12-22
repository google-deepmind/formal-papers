module

public import PaperLib.Combinatorics.Young.Abacus
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Int.ConditionallyCompleteOrder

import PaperLib.Combinatorics.Young.CoreHookProduct

/-!
# Residue Diagrams, Garvan–Kim–Stanton Words, and Core–Quotient Conjugation

This module develops $t$-residue cell counts, cyclic residue differences, extended $t$-residue
exposed region sets, the Garvan–Kim–Stanton Littlewood $t$-core / $t$-quotient decomposition, the
zero-sum charge vector bijection and quadratic $t$-core size formula, maximal exposed regions and
bounded largest-part characterizations, and diagram conjugation symmetry:

1. **Cell $t$-residues, residue counts, and cyclic residue differences**:
   `YoungDiagram.cellResidue`, `YoungDiagram.residueCount`, and `YoungDiagram.residueDiff` count
   cells of fixed content residue $(j - i) \bmod t$, partition $|\mu|$, telescope to zero around
   $\mathrm{Fin}\, t$, and transform anti-palindromically under diagram transposition.
2. **Extended $t$-residue exposed region sets**: `YoungDiagram.exposedRegions` packages the region
   indices $r \in \mathbb{Z}$ of end-of-row exposed cells $\mu_k - k - 1 = t(r - 1) + i$, bridging
   directly to `YoungDiagram.abacusRunner`, uniquely determining $\mu$, and satisfying complement
   reflection $r \in E_i(\mu', t) \iff 1 - r \notin E_{t - 1 - i}(\mu, t)$ under transposition.
3. **Garvan–Kim–Stanton Littlewood decomposition and shifted $\beta$-sets**:
   `YoungDiagram.tCore`, `YoungDiagram.tQuotient`, and `YoungDiagram.tCoreQuotientEquiv` reindex
   `YoungDiagram.pCoreQuotientEquiv` via $\hat{\mu}_i = \nu_{(i + 1) \bmod t}'$, establishing
   $E_i(\mu, t) = \mathcal{B}_{n_i(\mu, t)}(\hat{\mu}_i')$
   (`YoungDiagram.exposedRegions_eq_shiftedBetaSet`) and invariance of `YoungDiagram.residueDiff`
   under passing to the $t$-core (`YoungDiagram.residueDiff_tCore`).
4. **$t$-core zero-sum charge bijection, quadratic norm, and maximal exposed regions**:
   `YoungDiagram.tCoreEquivZeroSumVec` identifies $t$-core Young diagrams with zero-sum integer
   vectors $\sum_{i = 0}^{t - 1} n_i = 0$, yielding the exact quadratic size formula
   $|\mu_{\text{$t$-core}}| = \frac{t}{2}\sum_i n_i^2 + \sum_i i n_i$
   (`YoungDiagram.two_mul_card_tCore_eq`, `YoungDiagram.ratCast_card_tCore_eq`), the greatest
   exposed region `YoungDiagram.maxExposedRegion` ($\chi_i = \hat{\mu}_{i, 0}' + n_i$), and the
   ceiling characterization of $\mu_0 \le t N + \nu$
   (`YoungDiagram.rowLen_zero_le_mul_add_iff_maxExposedRegion`,
   `YoungDiagram.rowLen_zero_le_mul_add_iff_tQuotient_colLen`).
5. **Conjugation symmetry and concrete benchmark checks**: `YoungDiagram.tCore_transpose`,
   `YoungDiagram.tQuotient_transpose`, `YoungDiagram.transpose_eq_self_iff_tCore_and_tQuotient`,
   `YoungDiagram.isCore_transpose_eq_self_iff_residueDiff`, and
   `YoungDiagram.tQuotient_mid_transpose_of_odd` characterize transposition and self-conjugacy in
   Garvan–Kim–Stanton coordinates, accompanied by concrete $3$-residue and $3$-quotient evaluations
   on $(10, 7, 4, 3)$.

## Main declarations

- `YoungDiagram.cellResidue`, `YoungDiagram.residueCount`, `YoungDiagram.residueDiff`,
  `YoungDiagram.sum_residueCount_eq_card`, `YoungDiagram.sum_residueDiff_fin_eq_zero`,
  `YoungDiagram.residueCount_transpose`, `YoungDiagram.residueDiff_transpose`: cell $t$-residues,
  residue counts, cyclic residue differences, and transposition identities.
- `YoungDiagram.exposedRegions`, `YoungDiagram.mem_exposedRegions_iff_bounds`,
  `YoungDiagram.forall_exposedRegions_eq_iff`, `YoungDiagram.mem_exposedRegions_transpose_iff`:
  exposed region sets, Euclidean region bounds, diagram uniqueness, and transpose reflection.
- `YoungDiagram.tCore`, `YoungDiagram.tQuotient`, `YoungDiagram.tCoreQuotientEquiv`,
  `YoungDiagram.card_eq_card_tCore_add_mul_sum_tQuotient`,
  `YoungDiagram.exposedRegions_eq_shiftedBetaSet`, `YoungDiagram.residueDiff_tCore`:
  Garvan–Kim–Stanton $t$-core / $t$-quotient equivalence and shifted $\beta$-set representation.
- `YoungDiagram.tCoreEquivZeroSumVec`, `YoungDiagram.two_mul_card_tCore_eq`,
  `YoungDiagram.ratCast_card_tCore_eq`, `YoungDiagram.maxExposedRegion`,
  `YoungDiagram.isGreatest_maxExposedRegion`,
  `YoungDiagram.maxExposedRegion_eq_colLen_add_residueDiff`,
  `YoungDiagram.rowLen_zero_le_mul_add_iff_maxExposedRegion`,
  `YoungDiagram.rowLen_zero_le_mul_add_iff_tQuotient_colLen`: $t$-core charge-vector equivalence,
  quadratic norm formula, maximal exposed regions, and bounded largest-part criteria.
- `YoungDiagram.tCore_transpose`, `YoungDiagram.tQuotient_transpose`,
  `YoungDiagram.transpose_eq_self_iff_tCore_and_tQuotient`,
  `YoungDiagram.isCore_transpose_eq_self_iff_residueDiff`,
  `YoungDiagram.tQuotient_mid_transpose_of_odd`: conjugation symmetry of $t$-cores and
  $t$-quotients and concrete $(10, 7, 4, 3)$ witnesses.

## References

* Alexander Berkovich, Aritram Dhar, *On partitions with bounded largest part and fixed integral
  GBG-rank modulo primes*, arXiv:2312.15117 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace YoungDiagram

/-! ### Cell $t$-residues, residue counts, and cyclic residue differences -/

/-- The **$t$-residue** $\mathrm{res}_t(i, j) \in \mathbb{N}$ of a cell `c = (i, j)`, defined as
the non-negative Euclidean remainder of $j - i \in \mathbb{Z}$ modulo $t$. -/
def cellResidue (t : ℕ) (c : ℕ × ℕ) : ℕ :=
  (((c.2 : ℤ) - (c.1 : ℤ)) % (t : ℤ)).toNat

/-- Definitional formula for `YoungDiagram.cellResidue`. -/
theorem cellResidue_def (t : ℕ) (c : ℕ × ℕ) :
    cellResidue t c = (((c.2 : ℤ) - (c.1 : ℤ)) % (t : ℤ)).toNat := (rfl)

/-- Simp evaluation formula for `YoungDiagram.cellResidue`. -/
@[simp, grind =]
theorem cellResidue_apply (t : ℕ) (c : ℕ × ℕ) :
    cellResidue t c = (((c.2 : ℤ) - (c.1 : ℤ)) % (t : ℤ)).toNat := (rfl)

/-- For $0 < t$, the $t$-residue of every cell is strictly less than $t$. -/
theorem cellResidue_lt {t : ℕ} (ht : 0 < t) (c : ℕ × ℕ) : cellResidue t c < t := by
  rw [cellResidue_def]
  have h0 := Int.emod_nonneg ((c.2 : ℤ) - (c.1 : ℤ)) (by omega : (t : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos ((c.2 : ℤ) - (c.1 : ℤ)) (by omega : (0 : ℤ) < t)
  omega

/-- For $0 < t$, casting `YoungDiagram.cellResidue` to $\mathbb{Z}$ recovers $((j - i) \bmod t)$. -/
theorem intCast_cellResidue {t : ℕ} (ht : 0 < t) (c : ℕ × ℕ) :
    (cellResidue t c : ℤ) = ((c.2 : ℤ) - (c.1 : ℤ)) % (t : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- Swapping coordinates negates the cell content modulo $t$: for $0 < t$,
$\mathrm{res}_t(j, i) = (t - \mathrm{res}_t(i, j)) \bmod t$. -/
theorem cellResidue_swap {t : ℕ} (ht : 0 < t) (c : ℕ × ℕ) :
    cellResidue t c.swap = (t - cellResidue t c) % t := by
  have hlt := cellResidue_lt ht c
  have hcast := intCast_cellResidue ht c
  have hcast_swap := intCast_cellResidue ht c.swap
  have hdiv := Int.mul_ediv_add_emod ((c.2 : ℤ) - (c.1 : ℤ)) (t : ℤ)
  rw [← hcast] at hdiv
  rcases eq_or_lt_of_le (Nat.zero_le (cellResidue t c)) with hr0 | hrpos
  · have hsub : (c.swap.2 : ℤ) - (c.swap.1 : ℤ) = (t : ℤ) * (-(((c.2 : ℤ) - (c.1 : ℤ)) / t)) := by
      dsimp only [Prod.swap]; rw [← hr0, Nat.cast_zero, add_zero] at hdiv; linarith
    have hneg : ((c.swap.2 : ℤ) - (c.swap.1 : ℤ)) % (t : ℤ) = 0 := by rw [hsub, Int.mul_emod_right]
    rw [← hr0, Nat.sub_zero, Nat.mod_self]; omega
  · have hsub : (c.swap.2 : ℤ) - (c.swap.1 : ℤ) =
        (t : ℤ) * (-(((c.2 : ℤ) - (c.1 : ℤ)) / t) - 1) + ((t : ℤ) - (cellResidue t c : ℤ)) := by
      dsimp only [Prod.swap]; linarith
    have hneg : ((c.swap.2 : ℤ) - (c.swap.1 : ℤ)) % (t : ℤ) = (t : ℤ) - (cellResidue t c : ℤ) := by
      rw [hsub, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega : t - cellResidue t c < t)]; omega

/-- The **$i$-th $t$-residue count** $r_i(\mu, t)$ of a Young diagram `μ`, counting cells
$c \in \mu$ with $\mathrm{res}_t(c) = i$. -/
def residueCount (t : ℕ) (μ : YoungDiagram) (i : ℕ) : ℕ :=
  (μ.cells.filter fun c ↦ cellResidue t c = i).card

/-- Definitional formula for `YoungDiagram.residueCount`. -/
theorem residueCount_def (t : ℕ) (μ : YoungDiagram) (i : ℕ) :
    μ.residueCount t i = (μ.cells.filter fun c ↦ cellResidue t c = i).card := (rfl)

/-- Every residue count of the empty Young diagram $\bot$ is $0$. -/
@[simp, grind =]
theorem residueCount_bot (t i : ℕ) : (⊥ : YoungDiagram).residueCount t i = 0 := by
  simp [residueCount_def]

/-- For $0 < t$ and $t \le i$, the $i$-th $t$-residue count of `μ` vanishes. -/
theorem residueCount_eq_zero_of_le {t i : ℕ} (ht : 0 < t) (μ : YoungDiagram) (hi : t ≤ i) :
    μ.residueCount t i = 0 := by
  rw [residueCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _; have := cellResidue_lt ht c; omega

/-- For $0 < t$, the $t$-residue counts partition the cells of `μ`:
$\sum_{i = 0}^{t - 1} r_i(\mu, t) = |\mu|$. -/
theorem sum_residueCount_eq_card {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    ∑ i ∈ Finset.range t, μ.residueCount t i = μ.card := by
  simp only [residueCount_def, YoungDiagram.card]
  exact (Finset.card_eq_sum_card_fiberwise
    fun c _ ↦ Finset.mem_range.mpr (cellResidue_lt ht c)).symm

/-- Transposition negates the residue index modulo $t$: for $i < t$,
$r_i(\mu', t) = r_{(t - i) \bmod t}(\mu, t)$. -/
theorem residueCount_transpose {t i : ℕ} (μ : YoungDiagram) (hi : i < t) :
    μ.transpose.residueCount t i = μ.residueCount t ((t - i) % t) := by
  have ht : 0 < t := by omega
  rw [residueCount_def, residueCount_def]
  refine Finset.card_nbij Prod.swap (fun c hc ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun c hc ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_cells, mem_transpose] at hc ⊢
    exact ⟨hc.1, by rw [cellResidue_swap ht, hc.2]⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_cells] at hc
    refine ⟨c.swap, ?_, Prod.swap_swap c⟩
    simp only [Finset.mem_coe, Finset.mem_filter, mem_cells, mem_transpose, Prod.swap_swap]
    have hsw := cellResidue_swap ht c
    rw [hc.2] at hsw
    refine ⟨hc.1, hsw.trans ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
    · simp
    · rw [Nat.mod_eq_of_lt (by omega : t - i < t),
        show t - (t - i) = i by omega, Nat.mod_eq_of_lt hi]

/-- For $0 < t$, the $0$-th $t$-residue count is invariant under transposition. -/
@[simp, grind =]
theorem residueCount_transpose_zero {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.transpose.residueCount t 0 = μ.residueCount t 0 := by
  simpa using μ.residueCount_transpose ht

/-- The **$i$-th cyclic $t$-residue difference**
$n_i(\mu, t) = r_i(\mu, t) - r_{(i + 1) \bmod t}(\mu, t) \in \mathbb{Z}$. -/
def residueDiff (t : ℕ) (μ : YoungDiagram) (i : ℕ) : ℤ :=
  (μ.residueCount t i : ℤ) - (μ.residueCount t ((i + 1) % t) : ℤ)

/-- Definitional formula for `YoungDiagram.residueDiff`. -/
theorem residueDiff_def (t : ℕ) (μ : YoungDiagram) (i : ℕ) :
    μ.residueDiff t i = (μ.residueCount t i : ℤ) - (μ.residueCount t ((i + 1) % t) : ℤ) := (rfl)

/-- Every cyclic residue difference of the empty Young diagram $\bot$ is $0$. -/
@[simp, grind =]
theorem residueDiff_bot (t i : ℕ) : (⊥ : YoungDiagram).residueDiff t i = 0 := by
  simp [residueDiff_def]

/-- For $i + 1 < t$, `YoungDiagram.residueDiff` equals $r_i(\mu, t) - r_{i + 1}(\mu, t)$. -/
theorem residueDiff_of_add_one_lt {t i : ℕ} (μ : YoungDiagram) (hi : i + 1 < t) :
    μ.residueDiff t i = (μ.residueCount t i : ℤ) - (μ.residueCount t (i + 1) : ℤ) := by
  rw [residueDiff_def, Nat.mod_eq_of_lt hi]

/-- For $1 \le t$, at $i = t - 1$, `YoungDiagram.residueDiff` wraps around to
$r_{t - 1}(\mu, t) - r_0(\mu, t)$. -/
theorem residueDiff_pred {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.residueDiff t (t - 1) = (μ.residueCount t (t - 1) : ℤ) - (μ.residueCount t 0 : ℤ) := by
  rw [residueDiff_def, show t - 1 + 1 = t by omega, Nat.mod_self]

/-- The cyclic residue differences sum to $0$ over `Finset.range t`. -/
theorem sum_residueDiff_range_eq_zero (t : ℕ) (μ : YoungDiagram) :
    ∑ i ∈ Finset.range t, μ.residueDiff t i = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · let g : ℕ → ℤ := fun k ↦ (μ.residueCount t (k % t) : ℤ)
    have hcongr : ∀ i ∈ Finset.range t, μ.residueDiff t i = g i - g (i + 1) := fun i hi ↦ by
      simp only [residueDiff_def, g, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub' g t]
    simp [g]

/-- The cyclic residue differences sum to $0$ over `Fin t`. -/
theorem sum_residueDiff_fin_eq_zero (t : ℕ) (μ : YoungDiagram) :
    ∑ i : Fin t, μ.residueDiff t i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ μ.residueDiff t i), μ.sum_residueDiff_range_eq_zero t]

/-- Under transposition, for $i < t$, $n_i(\mu', t) = -n_{t - 1 - i}(\mu, t)$. -/
theorem residueDiff_transpose {t i : ℕ} (μ : YoungDiagram) (hi : i < t) :
    μ.transpose.residueDiff t i = -μ.residueDiff t (t - 1 - i) := by
  have ht : 0 < t := by omega
  rw [residueDiff_def, residueDiff_def, μ.residueCount_transpose hi,
    μ.residueCount_transpose (Nat.mod_lt (i + 1) ht)]
  have h1 : (t - 1 - i + 1) % t = (t - i) % t := by rw [show t - 1 - i + 1 = t - i by omega]
  have h2 : (t - (i + 1) % t) % t = t - 1 - i := by
    by_cases hlt : i + 1 < t
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : t - (i + 1) < t)]; omega
    · rw [show i + 1 = t by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
  rw [h1, h2]; ring

/-! ### Extended $t$-residue exposed region sets -/

/-- The **$i$-th extended $t$-residue exposed region set** $E_i(\mu, t) \subseteq \mathbb{Z}$ of a
Young diagram `μ`, consisting of all $r \in \mathbb{Z}$ such that $\mu_k - k - 1 = t(r - 1) + i$
for some row $k \in \mathbb{N}$. -/
def exposedRegions (t : ℕ) (μ : YoungDiagram) (i : ℕ) : Set ℤ :=
  {r : ℤ | ∃ k : ℕ, (μ.rowLen k : ℤ) - (k : ℤ) - 1 = (t : ℤ) * (r - 1) + (i : ℤ)}

/-- Definitional formula for `YoungDiagram.exposedRegions`. -/
theorem exposedRegions_def (t : ℕ) (μ : YoungDiagram) (i : ℕ) :
    μ.exposedRegions t i =
      {r : ℤ | ∃ k : ℕ, (μ.rowLen k : ℤ) - (k : ℤ) - 1 = (t : ℤ) * (r - 1) + (i : ℤ)} := (rfl)

/-- Membership characterization for `YoungDiagram.exposedRegions`. -/
@[simp, grind =]
theorem mem_exposedRegions_iff {t : ℕ} {μ : YoungDiagram} {i : ℕ} {r : ℤ} :
    r ∈ μ.exposedRegions t i ↔
      ∃ k : ℕ, (μ.rowLen k : ℤ) - (k : ℤ) - 1 = (t : ℤ) * (r - 1) + (i : ℤ) := Iff.rfl

private theorem mem_exposedRegions_iff_mem_shiftedBetaSet_zero {t i : ℕ} {μ : YoungDiagram}
    {r : ℤ} :
    r ∈ μ.exposedRegions t i ↔ (t : ℤ) * (r - 1) + (i : ℤ) + 1 ∈ μ.shiftedBetaSet 0 := by
  simp only [mem_exposedRegions_iff, mem_shiftedBetaSet_iff, intBetaNumber_apply, add_zero]
  exact exists_congr fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Euclidean region-bound characterization of `YoungDiagram.exposedRegions`: for $i < t$, an
integer $r$ belongs to $E_i(\mu, t)$ if and only if some $m_k = \mu_k - k - 1$ satisfies
$t(r - 1) \le m_k < t r$ and $m_k \bmod t = i$. -/
theorem mem_exposedRegions_iff_bounds {t i : ℕ} (μ : YoungDiagram) (hi : i < t) (r : ℤ) :
    r ∈ μ.exposedRegions t i ↔
      ∃ k : ℕ, (t : ℤ) * (r - 1) ≤ (μ.rowLen k : ℤ) - (k : ℤ) - 1 ∧
        (μ.rowLen k : ℤ) - (k : ℤ) - 1 < (t : ℤ) * r ∧
        ((μ.rowLen k : ℤ) - (k : ℤ) - 1) % (t : ℤ) = (i : ℤ) := by
  rw [mem_exposedRegions_iff]
  refine exists_congr fun k ↦ ⟨fun h ↦ ⟨by omega, by nlinarith, ?_⟩, fun ⟨hlo, hhi, hmod⟩ ↦ ?_⟩
  · rw [h, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  · set m := (μ.rowLen k : ℤ) - (k : ℤ) - 1
    have hdiv : (t : ℤ) * (m / (t : ℤ)) + (i : ℤ) = m := by
      simpa only [hmod] using Int.mul_ediv_add_emod m (t : ℤ)
    have hq_ge : r - 1 ≤ m / (t : ℤ) := by
      by_contra hlt
      have := mul_le_mul_of_nonneg_left (by omega : m / (t : ℤ) ≤ r - 2) (by omega : (0 : ℤ) ≤ t)
      linarith
    have hq_le : m / (t : ℤ) ≤ r - 1 := by
      by_contra hgt
      have := mul_le_mul_of_nonneg_left (by omega : r ≤ m / (t : ℤ)) (by omega : (0 : ℤ) ≤ t)
      linarith
    have hq : m / (t : ℤ) = r - 1 := le_antisymm hq_le hq_ge
    rw [hq] at hdiv; exact hdiv.symm

/-- For $i < t$, $E_i(\bot, t)$ is the non-positive ray $\{r \in \mathbb{Z} \mid r \le 0\}$. -/
@[simp, grind =]
theorem exposedRegions_bot {t i : ℕ} (hi : i < t) :
    (⊥ : YoungDiagram).exposedRegions t i = {r : ℤ | r ≤ 0} := by
  ext r
  simp only [mem_exposedRegions_iff, rowLen_bot, Nat.cast_zero, zero_sub, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hr ↦ ⟨(-1 - ((t : ℤ) * (r - 1) + (i : ℤ))).toNat, ?_⟩⟩
  · by_contra hgt
    have := mul_le_mul_of_nonneg_left (by omega : (0 : ℤ) ≤ r - 1) (by omega : (0 : ℤ) ≤ t)
    linarith
  · have : (t : ℤ) * (r - 1) ≤ -(t : ℤ) := by
      have := mul_le_mul_of_nonneg_left (by omega : r - 1 ≤ -1) (by omega : (0 : ℤ) ≤ t); linarith
    rw [Int.toNat_of_nonneg (by omega)]; ring

/-- For $i < t$, $E_i(\bot, t)$ equals $\mathcal{B}_0(\bot)$. -/
theorem exposedRegions_bot_eq_shiftedBetaSet {t i : ℕ} (hi : i < t) :
    (⊥ : YoungDiagram).exposedRegions t i = (⊥ : YoungDiagram).shiftedBetaSet 0 := by
  rw [exposedRegions_bot hi, shiftedBetaSet_bot]

/-- Bridge to `YoungDiagram.abacusRunner`: $r \in E_i(\mu, t) \iff r - 1 \in
\mathcal{R}_{t, i + 1}(\mu)$. -/
theorem mem_exposedRegions_iff_mem_abacusRunner_add_one (t : ℕ) (μ : YoungDiagram) (i : ℕ)
    (r : ℤ) :
    r ∈ μ.exposedRegions t i ↔ r - 1 ∈ μ.abacusRunner t (i + 1) := by
  simp only [mem_exposedRegions_iff, mem_abacusRunner_iff, intBetaNumber_apply, Nat.cast_add,
    Nat.cast_one]
  exact exists_congr fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $1 \le t$, $r \in E_{t - 1}(\mu, t) \iff r \in \mathcal{R}_{t, 0}(\mu)$. -/
theorem mem_exposedRegions_pred_iff_mem_abacusRunner_zero {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (r : ℤ) :
    r ∈ μ.exposedRegions t (t - 1) ↔ r ∈ μ.abacusRunner t 0 := by
  simp only [mem_exposedRegions_iff, mem_abacusRunner_iff, intBetaNumber_apply, Nat.cast_zero,
    add_zero]
  rw [show ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 by omega]
  exact exists_congr fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $1 \le t$, $E_{t - 1}(\mu, t)$ equals the $0$-th runner $\mathcal{R}_{t, 0}(\mu)$. -/
theorem exposedRegions_pred_eq_abacusRunner_zero {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.exposedRegions t (t - 1) = μ.abacusRunner t 0 := by
  ext r; exact μ.mem_exposedRegions_pred_iff_mem_abacusRunner_zero ht r

/-- For $1 \le t$, a Young diagram is uniquely determined by its $t$ exposed region sets. -/
theorem forall_exposedRegions_eq_iff {t : ℕ} (ht : 1 ≤ t) {μ₁ μ₂ : YoungDiagram} :
    (∀ i < t, μ₁.exposedRegions t i = μ₂.exposedRegions t i) ↔ μ₁ = μ₂ := by
  refine ⟨fun h ↦ ?_, fun h _ _ ↦ h ▸ rfl⟩
  have hrun : ∀ r : Fin t, μ₁.abacusRunner t r.val = μ₂.abacusRunner t r.val := fun ⟨r, hr⟩ ↦ by
    rcases r with _ | i
    · rw [← exposedRegions_pred_eq_abacusRunner_zero ht,
        ← exposedRegions_pred_eq_abacusRunner_zero ht, h (t - 1) (by omega)]
    · ext q
      have hq₁ := μ₁.mem_exposedRegions_iff_mem_abacusRunner_add_one t i (q + 1)
      have hq₂ := μ₂.mem_exposedRegions_iff_mem_abacusRunner_add_one t i (q + 1)
      rw [add_sub_cancel_right] at hq₁ hq₂
      rw [← hq₁, h i (by omega), hq₂]
  have hβ : μ₁.shiftedBetaSet 0 = μ₂.shiftedBetaSet 0 := by
    rw [← Abacus.interleaveRunners_abacusRunner ht μ₁,
      ← Abacus.interleaveRunners_abacusRunner ht μ₂]
    exact congrArg (Abacus.interleaveRunners t) (funext hrun)
  exact (shiftedBetaSet_inj.mp hβ).2

private theorem intBetaNumber_or_one_sub_transpose (ν : YoungDiagram) (z : ℤ) :
    z ∈ Set.range ν.intBetaNumber ∨ ∃ j : ℕ, z = 1 - ν.transpose.intBetaNumber j := by
  classical
  have hex : ∃ k : ℕ, ν.intBetaNumber k ≤ z := ⟨ν.colLen 0 + (-z).toNat, by
    rw [intBetaNumber_eq_neg_of_colLen_le ν (Nat.le_add_right _ _)]; omega⟩
  let k₀ := Nat.find hex
  have hk₀ : ν.intBetaNumber k₀ ≤ z := Nat.find_spec hex
  rcases eq_or_lt_of_le hk₀ with heq | hlt
  · exact Or.inl ⟨k₀, heq⟩
  · right; rw [intBetaNumber_apply] at hlt
    let j₀ := (z + (k₀ : ℤ) - 1).toNat
    have hj₀ : (j₀ : ℤ) = z + (k₀ : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
    have hcol_le : ν.colLen j₀ ≤ k₀ :=
      not_lt.mp (mt mem_iff_lt_colLen.mpr (by rw [mem_iff_lt_rowLen]; omega))
    have hk₀_le : k₀ ≤ ν.colLen j₀ := by
      rcases eq_or_ne k₀ 0 with hk0 | hkpos; · omega
      have hprev := Nat.find_min hex (by omega : k₀ - 1 < k₀); rw [intBetaNumber_apply] at hprev
      have : k₀ - 1 < ν.colLen j₀ := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
      omega
    have hcol : ν.colLen j₀ = k₀ := le_antisymm hcol_le hk₀_le
    exact ⟨j₀, by rw [intBetaNumber_apply, rowLen_transpose, hcol]; omega⟩

/-- Complement reflection of `YoungDiagram.shiftedBetaSet` under diagram transposition:
$q \in \mathcal{B}_c(\nu') \iff 1 - q \notin \mathcal{B}_{-c}(\nu)$. -/
theorem mem_shiftedBetaSet_transpose_iff (ν : YoungDiagram) (c q : ℤ) :
    q ∈ ν.transpose.shiftedBetaSet c ↔ 1 - q ∉ ν.shiftedBetaSet (-c) := by
  simp only [mem_shiftedBetaSet_iff]
  refine ⟨fun ⟨j, hj⟩ ⟨k, hk⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have := ν.rowLen_add_colLen_ne_add_add_one k j
    rw [intBetaNumber_apply, rowLen_transpose] at hj; rw [intBetaNumber_apply] at hk; omega
  · rcases intBetaNumber_or_one_sub_transpose ν (1 - q + c) with ⟨k, hk⟩ | ⟨j, hj⟩
    · exact False.elim (hnot ⟨k, by linarith⟩)
    · exact ⟨j, by linarith⟩

/-- Complement reflection of `YoungDiagram.exposedRegions` under transposition ($i < t$):
$r \in E_i(\mu', t) \iff 1 - r \notin E_{t - 1 - i}(\mu, t)$. -/
theorem mem_exposedRegions_transpose_iff {t i : ℕ} (μ : YoungDiagram) (hi : i < t) (r : ℤ) :
    r ∈ μ.transpose.exposedRegions t i ↔ 1 - r ∉ μ.exposedRegions t (t - 1 - i) := by
  rw [mem_exposedRegions_iff_mem_shiftedBetaSet_zero,
    mem_exposedRegions_iff_mem_shiftedBetaSet_zero, mem_shiftedBetaSet_transpose_iff, neg_zero]
  have hcast : ((t - 1 - i : ℕ) : ℤ) = (t : ℤ) - 1 - (i : ℤ) := by omega
  have heq : 1 - ((t : ℤ) * (r - 1) + (i : ℤ) + 1) =
      (t : ℤ) * (1 - r - 1) + ((t - 1 - i : ℕ) : ℤ) + 1 := by rw [hcast]; ring
  rw [heq]

/-- Set-level complement reflection formula for `YoungDiagram.exposedRegions` under transposition
($i < t$). -/
theorem exposedRegions_transpose {t i : ℕ} (μ : YoungDiagram) (hi : i < t) :
    μ.transpose.exposedRegions t i = {r : ℤ | 1 - r ∉ μ.exposedRegions t (t - 1 - i)} := by
  ext r; exact μ.mem_exposedRegions_transpose_iff hi r

/-! ### Garvan–Kim–Stanton Littlewood decomposition and shifted $\beta$-sets -/

/-- The **Garvan–Kim–Stanton $t$-core** $\mu_{\text{$t$-core}}$ of `μ` ($1 \le t$). -/
noncomputable def tCore (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    {μ₀ : YoungDiagram // μ₀.IsCore t} :=
  (pCoreQuotientEquiv t ht μ).1

/-- Definitional formula for `YoungDiagram.tCore`. -/
theorem tCore_def (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.tCore t ht = (pCoreQuotientEquiv t ht μ).1 := (rfl)

/-- The **Garvan–Kim–Stanton $t$-quotient** $\hat{\mu} : \mathrm{Fin}\, t \to \mathrm{YoungDiagram}$
of `μ` ($1 \le t$), defined by $\hat{\mu}_i = \nu_{(i + 1) \bmod t}'$. -/
noncomputable def tQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) : Fin t → YoungDiagram :=
  fun i ↦ ((pCoreQuotientEquiv t ht μ).2 ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩).transpose

/-- Definitional formula for `YoungDiagram.tQuotient`. -/
theorem tQuotient_def (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.tQuotient t ht =
      fun i ↦ ((pCoreQuotientEquiv t ht μ).2 ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩).transpose := (rfl)

/-- Pointwise evaluation formula for `YoungDiagram.tQuotient`. -/
theorem tQuotient_apply (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (i : Fin t) :
    μ.tQuotient t ht i =
      ((pCoreQuotientEquiv t ht μ).2 ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩).transpose := (rfl)

private theorem transpose_bot_eq : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext c; simp

private def finShiftEquiv (t : ℕ) (ht : 1 ≤ t) : Fin t ≃ Fin t where
  toFun i := ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩
  invFun r := ⟨(r.val + t - 1) % t, Nat.mod_lt _ ht⟩
  left_inv i := by
    ext; dsimp only
    by_cases hlt : i.val + 1 < t
    · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + t - 1 = t + i.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt i.isLt]
    · rw [show i.val + 1 = t by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv r := by
    ext; dsimp only
    rcases eq_or_lt_of_le (Nat.zero_le r.val) with hr0 | hrpos
    · have hr0' : r.val = 0 := hr0.symm
      rw [hr0', zero_add, Nat.mod_eq_of_lt (by omega : t - 1 < t),
        show t - 1 + 1 = t by omega, Nat.mod_self]
    · rw [show r.val + t - 1 = t + (r.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : r.val - 1 < t), show r.val - 1 + 1 = r.val by omega,
        Nat.mod_eq_of_lt r.isLt]

private def quotReindexEquiv (t : ℕ) (ht : 1 ≤ t) :
    (Fin t → YoungDiagram) ≃ (Fin t → YoungDiagram) where
  toFun ν i := (ν (finShiftEquiv t ht i)).transpose
  invFun μhat r := (μhat ((finShiftEquiv t ht).symm r)).transpose
  left_inv ν := funext fun r ↦ by simp
  right_inv μhat := funext fun i ↦ by simp

/-- **Garvan–Kim–Stanton $t$-core / $t$-quotient equivalence** decomposing any Young diagram `μ`
(for $1 \le t$) into $(\mu_{\text{$t$-core}}, \hat{\mu})$. -/
noncomputable def tCoreQuotientEquiv (t : ℕ) (ht : 1 ≤ t) :
    YoungDiagram ≃ {μ₀ : YoungDiagram // μ₀.IsCore t} × (Fin t → YoungDiagram) :=
  (pCoreQuotientEquiv t ht).trans (Equiv.prodCongr (Equiv.refl _) (quotReindexEquiv t ht))

/-- Evaluation of `YoungDiagram.tCoreQuotientEquiv` into `(μ.tCore t ht, μ.tQuotient t ht)`. -/
@[simp, grind =]
theorem tCoreQuotientEquiv_apply (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    tCoreQuotientEquiv t ht μ = (μ.tCore t ht, μ.tQuotient t ht) := (rfl)

/-- Reconstructing from `(μ₀, μhat)` via `Equiv.symm` of `YoungDiagram.tCoreQuotientEquiv` has
$t$-core `μ₀`. -/
@[simp, grind =]
theorem tCore_tCoreQuotientEquiv_symm (t : ℕ) (ht : 1 ≤ t)
    (x : {μ₀ : YoungDiagram // μ₀.IsCore t} × (Fin t → YoungDiagram)) :
    ((tCoreQuotientEquiv t ht).symm x).tCore t ht = x.1 := by
  simpa only [tCoreQuotientEquiv_apply] using
    congrArg Prod.fst ((tCoreQuotientEquiv t ht).apply_symm_apply x)

/-- Reconstructing from `(μ₀, μhat)` via `Equiv.symm` of `YoungDiagram.tCoreQuotientEquiv` has
$t$-quotient tuple `μhat`. -/
@[simp, grind =]
theorem tQuotient_tCoreQuotientEquiv_symm (t : ℕ) (ht : 1 ≤ t)
    (x : {μ₀ : YoungDiagram // μ₀.IsCore t} × (Fin t → YoungDiagram)) :
    ((tCoreQuotientEquiv t ht).symm x).tQuotient t ht = x.2 := by
  simpa only [tCoreQuotientEquiv_apply] using
    congrArg Prod.snd ((tCoreQuotientEquiv t ht).apply_symm_apply x)

/-- For $1 \le t$, if `μ` is already a $t$-core, its `YoungDiagram.tCore` is `⟨μ, hμ⟩`. -/
theorem tCore_of_isCore (t : ℕ) (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : μ.IsCore t) :
    μ.tCore t ht = ⟨μ, hμ⟩ :=
  congrArg Prod.fst <| (pCoreQuotientEquiv_eq_iff t ht μ (⟨μ, hμ⟩, fun _ ↦ ⊥)).mpr
    ⟨μ.pAbacusCharge t ht, fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hμ r,
      fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hμ r⟩

/-- For $1 \le t$, if `μ` is a $t$-core, every component of its `YoungDiagram.tQuotient` is
$\bot$. -/
theorem tQuotient_of_isCore (t : ℕ) (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : μ.IsCore t) :
    μ.tQuotient t ht = fun _ ↦ ⊥ := by
  have heq := (pCoreQuotientEquiv_eq_iff t ht μ (⟨μ, hμ⟩, fun _ ↦ ⊥)).mpr
    ⟨μ.pAbacusCharge t ht, fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hμ r,
      fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hμ r⟩
  funext i; rw [tQuotient_apply, congrFun (congrArg Prod.snd heq), transpose_bot_eq]

/-- The Garvan–Kim–Stanton $t$-core of $\bot$ is $\bot$. -/
@[simp, grind =]
theorem tCore_bot (t : ℕ) (ht : 1 ≤ t) :
    (⊥ : YoungDiagram).tCore t ht = ⟨⊥, isCore_bot t⟩ :=
  tCore_of_isCore t ht (isCore_bot t)

/-- The Garvan–Kim–Stanton $t$-quotient of $\bot$ is constantly $\bot$. -/
@[simp, grind =]
theorem tQuotient_bot (t : ℕ) (ht : 1 ≤ t) :
    (⊥ : YoungDiagram).tQuotient t ht = fun _ ↦ ⊥ :=
  tQuotient_of_isCore t ht (isCore_bot t)

/-- **Weight identity for the Garvan–Kim–Stanton decomposition**: for $1 \le t$,
$|\mu| = |\mu_{\text{$t$-core}}| + t \sum_{i = 0}^{t - 1} |\hat{\mu}_i|$. -/
theorem card_eq_card_tCore_add_mul_sum_tQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.card = (μ.tCore t ht).val.card + t * ∑ i : Fin t, (μ.tQuotient t ht i).card := by
  rw [card_eq_card_pCore_add_mul_sum_pQuotient t ht μ, tCore_def]
  congr 2; symm
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Equiv.sum_comp (finShiftEquiv t ht) fun r ↦ ((pCoreQuotientEquiv t ht μ).2 r).card)
  rw [tQuotient_apply, card_transpose]; rfl

private theorem exposedRegions_eq_of_runner (t : ℕ) (ht : 1 ≤ t) (μ ν : YoungDiagram) (c : ℤ)
    (i : Fin t) (hrun : μ.abacusRunner t ((i.val + 1) % t) = ν.shiftedBetaSet c) :
    μ.exposedRegions t i.val = ν.shiftedBetaSet (c + if i.val + 1 < t then 1 else 0) := by
  ext r
  by_cases hlt : i.val + 1 < t
  · rw [ite_eq_left hlt, mem_exposedRegions_iff_mem_abacusRunner_add_one,
      ← Nat.mod_eq_of_lt hlt, hrun, mem_shiftedBetaSet_iff, mem_shiftedBetaSet_iff]
    exact exists_congr fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [ite_eq_right hlt, add_zero, show i.val = t - 1 by omega,
      mem_exposedRegions_pred_iff_mem_abacusRunner_zero ht,
      ← (by rw [show i.val + 1 = t by omega, Nat.mod_self] : (i.val + 1) % t = 0), hrun]

private theorem coreZeroSumCharge_eq_pAbacusCharge_add (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (i : Fin t) :
    μ.coreZeroSumCharge t ht i =
      μ.pAbacusCharge t ht ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩ + if i.val + 1 < t then 1 else 0 := by
  by_cases hlt : i.val + 1 < t
  · rw [coreZeroSumCharge_of_add_one_lt ht μ hlt, ite_eq_left hlt]
    congr 2; exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
  · have heq : i.val + 1 = t := by have := i.isLt; omega
    rw [coreZeroSumCharge_of_add_one_eq ht μ heq, ite_eq_right hlt, add_zero]
    congr 1; exact Fin.ext (by simp [heq])

private theorem exposedRegions_eq_shiftedBetaSet_coreZeroSumCharge (t : ℕ) (ht : 1 ≤ t)
    (μ : YoungDiagram) (i : Fin t) :
    μ.exposedRegions t i.val =
      (μ.tQuotient t ht i).transpose.shiftedBetaSet (μ.coreZeroSumCharge t ht i) := by
  rw [tQuotient_apply, transpose_transpose, coreZeroSumCharge_eq_pAbacusCharge_add]
  exact exposedRegions_eq_of_runner t ht μ _ _ i
    (abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩)

private theorem exposedRegions_tCore_eq_shiftedBetaSet_coreZeroSumCharge (t : ℕ) (ht : 1 ≤ t)
    (μ : YoungDiagram) (i : Fin t) :
    (μ.tCore t ht).val.exposedRegions t i.val =
      (⊥ : YoungDiagram).shiftedBetaSet (μ.coreZeroSumCharge t ht i) := by
  rw [tCore_def, coreZeroSumCharge_eq_pAbacusCharge_add]
  exact exposedRegions_eq_of_runner t ht _ ⊥ _ i
    (abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot t ht μ
      ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩)

private theorem mayaCutoffFinset_shiftedBetaSet_eq (c : ℤ) (ν : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (ν.colLen 0 : ℤ)) (hB : (ν.rowLen 0 : ℤ) + c ≤ B) :
    Abacus.mayaCutoffFinset (ν.shiftedBetaSet c) M B =
      (Finset.range (c - M + 1).toNat).image (fun k : ℕ ↦ ν.intBetaNumber k + c) := by
  ext q
  simp only [Abacus.mem_mayaCutoffFinset, mem_shiftedBetaSet_iff, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hqM, _⟩, ⟨k, hkq⟩⟩
    refine ⟨k, ?_, hkq⟩
    by_contra hge
    rw [← hkq, ν.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hqM; omega
  · rintro ⟨k, hk, hkq⟩
    subst hkq
    have hle := ν.strictAnti_intBetaNumber.antitone (Nat.zero_le k)
    simp only [intBetaNumber_apply] at hle ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩

private theorem card_mayaCutoffFinset_shiftedBetaSet_eq (c : ℤ) (ν : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (ν.colLen 0 : ℤ)) (hB : (ν.rowLen 0 : ℤ) + c ≤ B) :
    ((Abacus.mayaCutoffFinset (ν.shiftedBetaSet c) M B).card : ℤ) = c - M + 1 := by
  rw [mayaCutoffFinset_shiftedBetaSet_eq c ν hM hB,
    Finset.card_image_of_injective _ fun _ _ h ↦ ν.strictAnti_intBetaNumber.injective (by linarith),
    Finset.card_range]
  omega

private theorem residueCount_erase_corner (t : ℕ) {μ : YoungDiagram} {x : ℕ × ℕ}
    (hx : μ.IsCorner x) (s : ℕ) :
    (μ.residueCount t s : ℤ) =
      ((μ.erase x).residueCount t s : ℤ) + if s = cellResidue t x then 1 else 0 := by
  rw [residueCount_def, residueCount_def, hx.cells_erase]
  by_cases hs : s = cellResidue t x
  · subst hs; rw [ite_eq_left rfl, Finset.filter_erase]
    have hmem : x ∈ μ.cells.filter (fun c ↦ cellResidue t c = cellResidue t x) :=
      Finset.mem_filter.mpr ⟨(mem_cells x).mpr hx.mem, rfl⟩
    have := Finset.card_erase_add_one hmem; omega
  · rw [ite_eq_right hs, Finset.filter_erase]
    have hnot : x ∉ μ.cells.filter (fun c ↦ cellResidue t c = s) := by
      rw [Finset.mem_filter]; exact fun ⟨_, h⟩ ↦ hs h.symm
    rw [Finset.erase_eq_of_notMem hnot]; ring

private theorem card_sdiff_cutoff_of_unique_diff {t : ℕ} (ht : 1 ≤ t) (i : Fin t) (A₁ A₂ : Set ℤ)
    (z M B : ℤ) (hz_in : z ∈ A₁) (hz_out : z ∉ A₂) (hother : ∀ w ≠ z, w ∈ A₁ → w ∈ A₂)
    (hM : M ≤ z / (t : ℤ) + 1) (hB : z / (t : ℤ) + 1 ≤ B) :
    ((Abacus.mayaCutoffFinset {r : ℤ | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ A₁} M B \
      Abacus.mayaCutoffFinset {r : ℤ | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ A₂} M B).card : ℤ) =
      if z % (t : ℤ) = (i.val : ℤ) then 1 else 0 := by
  set S := Abacus.mayaCutoffFinset {r : ℤ | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ A₁} M B \
    Abacus.mayaCutoffFinset {r : ℤ | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ A₂} M B
  by_cases hmod : z % (t : ℤ) = (i.val : ℤ)
  · have hdiv : (t : ℤ) * ((z / (t : ℤ) + 1) - 1) + (i.val : ℤ) = z := by
      simpa only [add_sub_cancel_right, hmod] using Int.mul_ediv_add_emod z (t : ℤ)
    have hS : S = {z / (t : ℤ) + 1} := by
      ext r
      simp only [S, Finset.mem_sdiff, Abacus.mem_mayaCutoffFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨hbnd, hin⟩, hout⟩ ↦ ?_, fun hr ↦ ?_⟩
      · have heq : (t : ℤ) * (r - 1) + (i.val : ℤ) = z := by
          by_contra hne; exact hout ⟨hbnd, hother _ hne hin⟩
        have hmul : (t : ℤ) * (r - 1) = (t : ℤ) * (z / (t : ℤ)) := by linarith
        linarith [mul_left_cancel₀ (by omega : (t : ℤ) ≠ 0) hmul]
      · exact ⟨⟨hr.symm ▸ ⟨hM, hB⟩, by rwa [hr, hdiv]⟩,
          fun ⟨_, h⟩ ↦ hz_out (by rwa [hr, hdiv] at h)⟩
    rw [ite_eq_left hmod, hS, Finset.card_singleton, Nat.cast_one]
  · have hS : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun r hr ↦ ?_
      simp only [S, Finset.mem_sdiff, Abacus.mem_mayaCutoffFinset, Set.mem_ofPred_eq] at hr
      have hne : (t : ℤ) * (r - 1) + (i.val : ℤ) ≠ z := fun heq ↦ hmod <| by
        rw [← heq, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
      exact hr.2 ⟨hr.1.1, hother _ hne hr.1.2⟩
    rw [ite_eq_right hmod, hS, Finset.card_empty, Nat.cast_zero]

private theorem coreZeroSumCharge_erase_corner_step (t : ℕ) (ht : 1 ≤ t) {μ : YoungDiagram}
    {x : ℕ × ℕ} (hx : μ.IsCorner x) (i : Fin t) :
    μ.coreZeroSumCharge t ht i - (μ.erase x).coreZeroSumCharge t ht i =
      (if i.val = cellResidue t x then 1 else 0) -
        (if (i.val + 1) % t = cellResidue t x then 1 else 0) := by
  let m := fun (ν : YoungDiagram) (k : ℕ) ↦ (ν.rowLen k : ℤ) - (k : ℤ) - 1
  set z₁ : ℤ := (x.2 : ℤ) - (x.1 : ℤ)
  set z₀ : ℤ := z₁ - 1
  have hrow_x : μ.rowLen x.1 = x.2 + 1 := hx.rowLen_eq_snd_add_one
  have hm_eq : ∀ k ≠ x.1, m (μ.erase x) k = m μ k := fun k hk ↦ by
    simp only [m, hx.rowLen_erase, ite_eq_right (Ne.symm hk)]
  have hm_x : m μ x.1 = z₁ := by simp only [m, z₁, hrow_x]; push_cast; ring
  have hm'_x : m (μ.erase x) x.1 = z₀ := by
    simp only [m, z₀, z₁, hx.rowLen_erase, ite_true, hrow_x]; omega
  have hz₁_out : z₁ ∉ Set.range (m (μ.erase x)) := fun ⟨k, hk⟩ ↦ by
    by_cases hkx : k = x.1
    · subst hkx; omega
    · rw [hm_eq k hkx, ← hm_x] at hk
      exact hkx (μ.strictAnti_intBetaNumber.injective
        (by dsimp only [m] at hk; simp only [intBetaNumber_apply]; omega))
  have hz₀_out : z₀ ∉ Set.range (m μ) := fun ⟨k, hk⟩ ↦ by
    by_cases hkx : k = x.1
    · subst hkx; omega
    · rw [← hm_eq k hkx, ← hm'_x] at hk
      exact hkx ((μ.erase x).strictAnti_intBetaNumber.injective
        (by dsimp only [m] at hk; simp only [intBetaNumber_apply]; omega))
  have hother₁ : ∀ w ≠ z₁, w ∈ Set.range (m μ) → w ∈ Set.range (m (μ.erase x)) :=
    fun w hw₁ ⟨k, hk⟩ ↦ ⟨k, (hm_eq k fun h ↦ hw₁ (by rw [← hk, h, hm_x])).trans hk⟩
  have hother₂ : ∀ w ≠ z₀, w ∈ Set.range (m (μ.erase x)) → w ∈ Set.range (m μ) :=
    fun w hw₀ ⟨k, hk⟩ ↦ ⟨k, (hm_eq k fun h ↦ hw₀ (by rw [← hk, h, hm'_x])).symm.trans hk⟩
  set c₁ := μ.coreZeroSumCharge t ht i
  set c₂ := (μ.erase x).coreZeroSumCharge t ht i
  set ν₁ := (μ.tQuotient t ht i).transpose
  set ν₂ := ((μ.erase x).tQuotient t ht i).transpose
  set M := min (min (c₁ - (ν₁.colLen 0 : ℤ)) (c₂ - (ν₂.colLen 0 : ℤ)))
    (min (z₁ / (t : ℤ) + 1) (z₀ / (t : ℤ) + 1))
  set B := max (max ((ν₁.rowLen 0 : ℤ) + c₁) ((ν₂.rowLen 0 : ℤ) + c₂))
    (max (z₁ / (t : ℤ) + 1) (z₀ / (t : ℤ) + 1))
  have hC₁ := card_mayaCutoffFinset_shiftedBetaSet_eq c₁ ν₁ (M := M) (B := B)
    (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC₂ := card_mayaCutoffFinset_shiftedBetaSet_eq c₂ ν₂ (M := M) (B := B)
    (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
  rw [← exposedRegions_eq_shiftedBetaSet_coreZeroSumCharge t ht μ i] at hC₁
  rw [← exposedRegions_eq_shiftedBetaSet_coreZeroSumCharge t ht (μ.erase x) i] at hC₂
  have hE_eq : ∀ ν : YoungDiagram,
      ν.exposedRegions t i.val = {r : ℤ | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ Set.range (m ν)} := by
    intro ν; ext r; simp [mem_exposedRegions_iff, m]
  rw [hE_eq μ] at hC₁; rw [hE_eq (μ.erase x)] at hC₂
  have hs₁ := card_sdiff_cutoff_of_unique_diff ht i (Set.range (m μ)) (Set.range (m (μ.erase x)))
    z₁ M B ⟨x.1, hm_x⟩ hz₁_out hother₁
    (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hs₂ := card_sdiff_cutoff_of_unique_diff ht i (Set.range (m (μ.erase x))) (Set.range (m μ))
    z₀ M B ⟨x.1, hm'_x⟩ hz₀_out hother₂
    (le_trans (min_le_right _ _) (min_le_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hbal : ((Abacus.mayaCutoffFinset {r | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ Set.range (m μ)}
      M B).card : ℤ) -
      ((Abacus.mayaCutoffFinset {r | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ Set.range (m (μ.erase x))}
      M B).card : ℤ) =
      (if z₁ % (t : ℤ) = (i.val : ℤ) then 1 else 0) -
        (if z₀ % (t : ℤ) = (i.val : ℤ) then 1 else 0) := by
    have h₁ := Finset.card_sdiff_add_card_inter
      (Abacus.mayaCutoffFinset {r | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ Set.range (m μ)} M B)
      (Abacus.mayaCutoffFinset
        {r | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ Set.range (m (μ.erase x))} M B)
    have h₂ := Finset.card_sdiff_add_card_inter
      (Abacus.mayaCutoffFinset
        {r | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ Set.range (m (μ.erase x))} M B)
      (Abacus.mayaCutoffFinset {r | (t : ℤ) * (r - 1) + (i.val : ℤ) ∈ Set.range (m μ)} M B)
    rw [Finset.inter_comm] at h₂; omega
  have hmod₁ : (z₁ % (t : ℤ) = (i.val : ℤ)) ↔ i.val = cellResidue t x := by
    rw [← intCast_cellResidue ht x]; omega
  have hmod₂ : (z₀ % (t : ℤ) = (i.val : ℤ)) ↔ (i.val + 1) % t = cellResidue t x := by
    have ha_lt := cellResidue_lt ht x
    have ha_cast := intCast_cellResidue ht x
    have hdiv₁ := Int.mul_ediv_add_emod z₁ (t : ℤ); rw [← ha_cast] at hdiv₁
    refine ⟨fun h₀ ↦ ?_, fun h₁ ↦ ?_⟩
    · have hdiv₀ := Int.mul_ediv_add_emod z₀ (t : ℤ); rw [h₀] at hdiv₀
      have hz₁_eq : z₁ = (t : ℤ) * (z₀ / (t : ℤ)) + ((i.val : ℤ) + 1) := by linarith
      have hm := congrArg (· % (t : ℤ)) hz₁_eq
      rw [Int.mul_add_emod_self_left, ← ha_cast] at hm
      by_cases hlt : i.val + 1 < t
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm; rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show (i.val : ℤ) + 1 = (t : ℤ) by omega, Int.emod_self] at hm
        rw [show i.val + 1 = t by omega, Nat.mod_self]; omega
    · rw [← h₁] at hdiv₁
      by_cases hlt : i.val + 1 < t
      · rw [Nat.mod_eq_of_lt hlt] at hdiv₁
        have hz₀_eq : z₀ = (t : ℤ) * (z₁ / (t : ℤ)) + (i.val : ℤ) := by push_cast at hdiv₁; linarith
        rw [hz₀_eq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      · rw [show i.val + 1 = t by omega, Nat.mod_self, Nat.cast_zero, add_zero] at hdiv₁
        have hz₀_eq : z₀ = (t : ℤ) * (z₁ / (t : ℤ) - 1) + (i.val : ℤ) := by
          have : (i.val : ℤ) = (t : ℤ) - 1 := by omega
          linarith
        rw [hz₀_eq, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
  simp only [hmod₁, hmod₂] at hbal
  linarith

private theorem coreZeroSumCharge_eq_residueDiff_aux (t : ℕ) (ht : 1 ≤ t) :
    ∀ (n : ℕ) (μ : YoungDiagram), μ.card = n → ∀ i : Fin t,
      μ.coreZeroSumCharge t ht i = μ.residueDiff t i.val
  | 0, μ, hcard, i => by
    have hbot : μ = ⊥ := by
      ext c
      refine ⟨fun hc ↦ False.elim ?_, fun hc ↦ False.elim (notMem_bot c hc)⟩
      have hpos : 0 < μ.card := Finset.card_pos.mpr ⟨c, (mem_cells c).mpr hc⟩
      omega
    subst hbot
    have hE := exposedRegions_eq_shiftedBetaSet_coreZeroSumCharge t ht ⊥ i
    rw [exposedRegions_bot_eq_shiftedBetaSet i.isLt] at hE
    rw [(shiftedBetaSet_inj.mp hE.symm).1, residueDiff_bot]
  | n + 1, μ, hcard, i => by
    obtain ⟨x, hx⟩ := exists_isCorner (by omega : 0 < μ.card)
    have ih := coreZeroSumCharge_erase_corner_step t ht hx i
    have ih_prev := coreZeroSumCharge_eq_residueDiff_aux t ht n (μ.erase x)
      (by have := hx.card_erase; omega) i
    have hr₁ := residueCount_erase_corner t hx i.val
    have hr₂ := residueCount_erase_corner t hx ((i.val + 1) % t)
    rw [residueDiff_def] at ih_prev ⊢; linarith

/-- **Shifted $\beta$-set representation of exposed region sets**: for $1 \le t$, the $i$-th
exposed region set of `μ` equals the $n_i(\mu, t)$-shifted $\beta$-set of $\hat{\mu}_i'$. -/
theorem exposedRegions_eq_shiftedBetaSet (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (i : Fin t) :
    μ.exposedRegions t i.val =
      (μ.tQuotient t ht i).transpose.shiftedBetaSet (μ.residueDiff t i.val) :=
  coreZeroSumCharge_eq_residueDiff_aux t ht μ.card μ rfl i ▸
    exposedRegions_eq_shiftedBetaSet_coreZeroSumCharge t ht μ i

/-- For $1 \le t$, the $i$-th exposed region set of $\mu_{\text{$t$-core}}$ is the downward integer
ray $\mathcal{B}_{n_i(\mu, t)}(\bot) = \{r \in \mathbb{Z} \mid r \le n_i(\mu, t)\}$. -/
theorem exposedRegions_tCore (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (i : Fin t) :
    (μ.tCore t ht).val.exposedRegions t i.val =
      (⊥ : YoungDiagram).shiftedBetaSet (μ.residueDiff t i.val) :=
  coreZeroSumCharge_eq_residueDiff_aux t ht μ.card μ rfl i ▸
    exposedRegions_tCore_eq_shiftedBetaSet_coreZeroSumCharge t ht μ i

/-- Passing from `μ` to its $t$-core preserves all cyclic $t$-residue differences. -/
@[simp, grind =]
theorem residueDiff_tCore (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (i : Fin t) :
    (μ.tCore t ht).val.residueDiff t i.val = μ.residueDiff t i.val := by
  have h₁ := exposedRegions_eq_shiftedBetaSet t ht (μ.tCore t ht).val i
  rw [tQuotient_of_isCore t ht (μ.tCore t ht).property, transpose_bot_eq] at h₁
  exact (shiftedBetaSet_inj.mp (h₁.symm.trans (exposedRegions_tCore t ht μ i))).1

/-- Reconstructing a Young diagram via `Equiv.symm` of `YoungDiagram.tCoreQuotientEquiv` has the
cyclic residue differences of its $t$-core component. -/
@[simp, grind =]
theorem residueDiff_tCoreQuotientEquiv_symm (t : ℕ) (ht : 1 ≤ t)
    (x : {μ₀ : YoungDiagram // μ₀.IsCore t} × (Fin t → YoungDiagram)) (i : Fin t) :
    ((tCoreQuotientEquiv t ht).symm x).residueDiff t i.val = x.1.val.residueDiff t i.val := by
  rw [← residueDiff_tCore t ht ((tCoreQuotientEquiv t ht).symm x) i, tCore_tCoreQuotientEquiv_symm]

/-! ### $t$-core zero-sum charge bijection, quadratic norm, and maximal exposed regions -/

/-- **Bijection between $t$-core Young diagrams and zero-sum integer $t$-tuples**: sending a
$t$-core $\mu_0$ (for $1 \le t$) to $(n_0(\mu_0, t), \dots, n_{t - 1}(\mu_0, t))$ is an
equivalence onto $\{n : \mathrm{Fin}\, t \to \mathbb{Z} \mid \sum_i n_i = 0\}$. -/
noncomputable def tCoreEquivZeroSumVec (t : ℕ) (ht : 1 ≤ t) :
    {μ₀ : YoungDiagram // μ₀.IsCore t} ≃ {n : Fin t → ℤ // ∑ i : Fin t, n i = 0} :=
  coreZeroSumEquiv t ht

/-- Coordinate evaluation of `YoungDiagram.tCoreEquivZeroSumVec` at `i : Fin t`. -/
@[simp, grind =]
theorem tCoreEquivZeroSumVec_apply_coe (t : ℕ) (ht : 1 ≤ t)
    (μ₀ : {μ₀ : YoungDiagram // μ₀.IsCore t}) (i : Fin t) :
    (tCoreEquivZeroSumVec t ht μ₀).val i = μ₀.val.residueDiff t i.val := by
  rw [tCoreEquivZeroSumVec, coe_coreZeroSumEquiv_apply]
  exact coreZeroSumCharge_eq_residueDiff_aux t ht μ₀.val.card μ₀.val rfl i

/-- Reconstructing a $t$-core from a zero-sum vector `n` via `Equiv.symm` of
`YoungDiagram.tCoreEquivZeroSumVec` recovers `n` as its cyclic residue differences. -/
@[simp, grind =]
theorem residueDiff_tCoreEquivZeroSumVec_symm (t : ℕ) (ht : 1 ≤ t)
    (n : {n : Fin t → ℤ // ∑ i : Fin t, n i = 0}) (i : Fin t) :
    ((tCoreEquivZeroSumVec t ht).symm n).val.residueDiff t i.val = n.val i := by
  simpa only [tCoreEquivZeroSumVec_apply_coe] using
    congrFun (congrArg Subtype.val ((tCoreEquivZeroSumVec t ht).apply_symm_apply n)) i

private theorem two_mul_ediv_two_mul_sub_one (x : ℤ) :
    2 * (x * (x - 1) / 2) = x * (x - 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · obtain ⟨k, rfl⟩ : 2 ∣ x := Int.dvd_of_emod_eq_zero h
    rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  · obtain ⟨k, hk⟩ : 2 ∣ x - 1 := Int.dvd_of_emod_eq_zero (by omega)
    rw [show x = 2 * k + 1 by omega,
      show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

/-- **Integer quadratic size formula for $t$-core Young diagrams**: for $1 \le t$ and a $t$-core
`μ₀`,
$2|\mu_0| = t \sum_{i = 0}^{t - 1} n_i(\mu_0, t)^2 + 2 \sum_{i = 0}^{t - 1} i\,n_i(\mu_0, t)$. -/
theorem two_mul_card_of_isCore {t : ℕ} (ht : 1 ≤ t) {μ₀ : YoungDiagram} (h₀ : μ₀.IsCore t) :
    2 * (μ₀.card : ℤ) =
      (t : ℤ) * ∑ i : Fin t, (μ₀.residueDiff t i.val) ^ 2 +
        2 * ∑ i : Fin t, (i.val : ℤ) * μ₀.residueDiff t i.val := by
  have hc := congrArg (2 * ·) (card_eq_sum_coreZeroSumCharge ht h₀)
  have hd : ∀ i : Fin t, μ₀.coreZeroSumCharge t ht i = μ₀.residueDiff t i.val :=
    fun i ↦ coreZeroSumCharge_eq_residueDiff_aux t ht μ₀.card μ₀ rfl i
  simp_rw [hd, Finset.mul_sum, mul_add] at hc
  have hterm : ∀ i : Fin t,
      2 * ((t : ℤ) * (μ₀.residueDiff t i.val * (μ₀.residueDiff t i.val - 1) / 2)) =
        (t : ℤ) * (μ₀.residueDiff t i.val) ^ 2 - (t : ℤ) * μ₀.residueDiff t i.val := fun i ↦ by
    have h2 := two_mul_ediv_two_mul_sub_one (μ₀.residueDiff t i.val)
    calc 2 * ((t : ℤ) * (μ₀.residueDiff t i.val * (μ₀.residueDiff t i.val - 1) / 2))
        = (t : ℤ) * (2 * (μ₀.residueDiff t i.val * (μ₀.residueDiff t i.val - 1) / 2)) := by ring
      _ = (t : ℤ) * (μ₀.residueDiff t i.val * (μ₀.residueDiff t i.val - 1)) := by rw [h2]
      _ = (t : ℤ) * (μ₀.residueDiff t i.val) ^ 2 - (t : ℤ) * μ₀.residueDiff t i.val := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_residueDiff_fin_eq_zero, mul_zero, sub_zero] at hc
  exact hc

/-- **Rational quadratic size formula for $t$-core Young diagrams**: for $1 \le t$ and a $t$-core
`μ₀`, $|\mu_0| = \frac{t}{2}\sum_i n_i(\mu_0, t)^2 + \sum_i i\,n_i(\mu_0, t)$ in $\mathbb{Q}$. -/
theorem ratCast_card_of_isCore {t : ℕ} (ht : 1 ≤ t) {μ₀ : YoungDiagram} (h₀ : μ₀.IsCore t) :
    (μ₀.card : ℚ) =
      ((t : ℚ) / 2) * ∑ i : Fin t, (μ₀.residueDiff t i.val : ℚ) ^ 2 +
        ∑ i : Fin t, (i.val : ℚ) * (μ₀.residueDiff t i.val : ℚ) := by
  have h := congrArg (Int.cast (R := ℚ)) (two_mul_card_of_isCore ht h₀)
  push_cast at h; linarith

/-- Integer quadratic size formula on `{μ₀ : YoungDiagram // μ₀.IsCore t}`. -/
theorem two_mul_card_tCoreSubtype_eq (t : ℕ) (ht : 1 ≤ t)
    (μ₀ : {μ₀ : YoungDiagram // μ₀.IsCore t}) :
    2 * (μ₀.val.card : ℤ) =
      (t : ℤ) * ∑ i : Fin t, (μ₀.val.residueDiff t i.val) ^ 2 +
        2 * ∑ i : Fin t, (i.val : ℤ) * μ₀.val.residueDiff t i.val :=
  two_mul_card_of_isCore ht μ₀.property

/-- Rational quadratic size formula on `{μ₀ : YoungDiagram // μ₀.IsCore t}`. -/
theorem ratCast_card_tCoreSubtype_eq (t : ℕ) (ht : 1 ≤ t)
    (μ₀ : {μ₀ : YoungDiagram // μ₀.IsCore t}) :
    (μ₀.val.card : ℚ) =
      ((t : ℚ) / 2) * ∑ i : Fin t, (μ₀.val.residueDiff t i.val : ℚ) ^ 2 +
        ∑ i : Fin t, (i.val : ℚ) * (μ₀.val.residueDiff t i.val : ℚ) :=
  ratCast_card_of_isCore ht μ₀.property

/-- Integer quadratic size formula for the $t$-core reconstructed via
`YoungDiagram.tCoreEquivZeroSumVec` from a zero-sum vector `n`. -/
theorem two_mul_card_tCoreEquivZeroSumVec_symm (t : ℕ) (ht : 1 ≤ t)
    (n : {n : Fin t → ℤ // ∑ i : Fin t, n i = 0}) :
    2 * (((tCoreEquivZeroSumVec t ht).symm n).val.card : ℤ) =
      (t : ℤ) * ∑ i : Fin t, (n.val i) ^ 2 + 2 * ∑ i : Fin t, (i.val : ℤ) * n.val i := by
  simpa only [residueDiff_tCoreEquivZeroSumVec_symm] using
    two_mul_card_tCoreSubtype_eq t ht ((tCoreEquivZeroSumVec t ht).symm n)

/-- Rational quadratic size formula for the $t$-core reconstructed via
`YoungDiagram.tCoreEquivZeroSumVec` from a zero-sum vector `n`. -/
theorem ratCast_card_tCoreEquivZeroSumVec_symm (t : ℕ) (ht : 1 ≤ t)
    (n : {n : Fin t → ℤ // ∑ i : Fin t, n i = 0}) :
    (((tCoreEquivZeroSumVec t ht).symm n).val.card : ℚ) =
      ((t : ℚ) / 2) * ∑ i : Fin t, (n.val i : ℚ) ^ 2 +
        ∑ i : Fin t, (i.val : ℚ) * (n.val i : ℚ) := by
  simpa only [residueDiff_tCoreEquivZeroSumVec_symm] using
    ratCast_card_tCoreSubtype_eq t ht ((tCoreEquivZeroSumVec t ht).symm n)

/-- **Garvan–Kim–Stanton integer quadratic $t$-core size formula**: for $1 \le t$ and any Young
diagram `μ`, $2|\mu_{\text{$t$-core}}| = t \sum_i n_i(\mu, t)^2 + 2 \sum_i i\,n_i(\mu, t)$. -/
theorem two_mul_card_tCore_eq (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    2 * ((μ.tCore t ht).val.card : ℤ) =
      (t : ℤ) * ∑ i : Fin t, (μ.residueDiff t i.val) ^ 2 +
        2 * ∑ i : Fin t, (i.val : ℤ) * μ.residueDiff t i.val := by
  simpa only [residueDiff_tCore] using two_mul_card_of_isCore ht (μ.tCore t ht).property

/-- **Garvan–Kim–Stanton rational quadratic $t$-core size formula**: for $1 \le t$ and any Young
diagram `μ`, $|\mu_{\text{$t$-core}}| = \frac{t}{2}\sum_i n_i(\mu, t)^2 + \sum_i i\,n_i(\mu, t)$. -/
theorem ratCast_card_tCore_eq (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    ((μ.tCore t ht).val.card : ℚ) =
      ((t : ℚ) / 2) * ∑ i : Fin t, (μ.residueDiff t i.val : ℚ) ^ 2 +
        ∑ i : Fin t, (i.val : ℚ) * (μ.residueDiff t i.val : ℚ) := by
  simpa only [residueDiff_tCore] using ratCast_card_of_isCore ht (μ.tCore t ht).property

private theorem isGreatest_shiftedBetaSet (ν : YoungDiagram) (c : ℤ) :
    IsGreatest (ν.shiftedBetaSet c) ((ν.rowLen 0 : ℤ) + c) := by
  refine ⟨mem_shiftedBetaSet_iff.mpr ⟨0, by simp [intBetaNumber_apply]⟩, fun q hq ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_shiftedBetaSet_iff.mp hq
  have hle := ν.strictAnti_intBetaNumber.antitone (Nat.zero_le k)
  simp only [intBetaNumber_apply] at hk hle; omega

/-- Every exposed region set $E_i(\mu, t)$ ($0 \le i < t$) is non-empty. -/
theorem exposedRegions_nonempty (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (i : Fin t) :
    (μ.exposedRegions t i.val).Nonempty := by
  rw [exposedRegions_eq_shiftedBetaSet t ht μ i]
  exact ⟨_, (isGreatest_shiftedBetaSet _ _).1⟩

/-- Every exposed region set $E_i(\mu, t)$ ($0 \le i < t$) is bounded above in $\mathbb{Z}$. -/
theorem bddAbove_exposedRegions (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (i : Fin t) :
    BddAbove (μ.exposedRegions t i.val) := by
  rw [exposedRegions_eq_shiftedBetaSet t ht μ i]
  exact ⟨_, (isGreatest_shiftedBetaSet _ _).2⟩

/-- The **$i$-th maximal exposed region** $\chi_i(\mu, t) = \sup E_i(\mu, t) \in \mathbb{Z}$ of a
Young diagram `μ` (for $i \in \mathrm{Fin}\, t$). -/
noncomputable def maxExposedRegion (t : ℕ) (μ : YoungDiagram) (i : Fin t) : ℤ :=
  sSup (μ.exposedRegions t i.val)

/-- Definitional formula for `YoungDiagram.maxExposedRegion`. -/
theorem maxExposedRegion_def (t : ℕ) (μ : YoungDiagram) (i : Fin t) :
    μ.maxExposedRegion t i = sSup (μ.exposedRegions t i.val) := (rfl)

/-- **Exact formula for the maximal exposed region**: for $1 \le t$ and $i \in \mathrm{Fin}\, t$,
$\chi_i(\mu, t) = \hat{\mu}_{i, 0}' + n_i(\mu, t)$. -/
theorem maxExposedRegion_eq_colLen_add_residueDiff (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (i : Fin t) :
    μ.maxExposedRegion t i =
      ((μ.tQuotient t ht i).colLen 0 : ℤ) + μ.residueDiff t i.val := by
  have hg : IsGreatest (μ.exposedRegions t i.val)
      (((μ.tQuotient t ht i).colLen 0 : ℤ) + μ.residueDiff t i.val) := by
    rw [exposedRegions_eq_shiftedBetaSet t ht μ i, ← rowLen_transpose]
    exact isGreatest_shiftedBetaSet _ _
  rw [maxExposedRegion_def]; exact hg.csSup_eq

/-- For $i \in \mathrm{Fin}\, t$, `YoungDiagram.maxExposedRegion` is the greatest element of
$E_i(\mu, t)$. -/
theorem isGreatest_maxExposedRegion (t : ℕ) (μ : YoungDiagram) (i : Fin t) :
    IsGreatest (μ.exposedRegions t i.val) (μ.maxExposedRegion t i) := by
  have ht : 1 ≤ t := by have := i.isLt; omega
  rw [maxExposedRegion_eq_colLen_add_residueDiff t ht, exposedRegions_eq_shiftedBetaSet t ht μ i,
    ← rowLen_transpose]
  exact isGreatest_shiftedBetaSet _ _

private theorem ceil_sub_div_eq_ite {t ν : ℕ} (hν : ν < t) (i : Fin t) :
    ⌈((ν : ℚ) - (i.val : ℚ)) / (t : ℚ)⌉ = if i.val < ν then 1 else 0 := by
  have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
  have hi_lt : (i.val : ℚ) < (t : ℚ) := Nat.cast_lt.mpr i.isLt
  have hν_lt : (ν : ℚ) < (t : ℚ) := Nat.cast_lt.mpr hν
  split_ifs with hlt
  · have hlt_q : (i.val : ℚ) < (ν : ℚ) := Nat.cast_lt.mpr hlt
    rw [Int.ceil_eq_iff, Int.cast_one, sub_self]
    exact ⟨div_pos (by linarith) ht_pos,
      (div_le_one ht_pos).mpr (by linarith [Nat.cast_nonneg' (α := ℚ) i.val])⟩
  · have hle_q : (ν : ℚ) ≤ (i.val : ℚ) := Nat.cast_le.mpr (not_lt.mp hlt)
    rw [Int.ceil_eq_iff, Int.cast_zero, zero_sub]
    exact ⟨(lt_div_iff₀ ht_pos).mpr (by linarith [Nat.cast_nonneg' (α := ℚ) ν]),
      div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le⟩

/-- **Bounded largest-part characterization via maximal exposed regions**: for $N \in \mathbb{N}$
and $\nu < t$, $\mu_0 \le t N + \nu$ holds if and only if
$\chi_i(\mu, t) \le N + \lceil (\nu - i) / t \rceil$ for all $i \in \mathrm{Fin}\, t$. -/
theorem rowLen_zero_le_mul_add_iff_maxExposedRegion (t : ℕ) (μ : YoungDiagram)
    (N : ℕ) {ν : ℕ} (hν : ν < t) :
    μ.rowLen 0 ≤ t * N + ν ↔
      ∀ i : Fin t, μ.maxExposedRegion t i ≤ (N : ℤ) + ⌈((ν : ℚ) - (i.val : ℚ)) / (t : ℚ)⌉ := by
  have ht : 1 ≤ t := by omega
  have hbound : ∀ (i : Fin t) (r : ℤ),
      (t : ℤ) * (r - 1) + (i.val : ℤ) ≤ (t : ℤ) * (N : ℤ) + (ν : ℤ) - 1 ↔
        r ≤ (N : ℤ) + ⌈((ν : ℚ) - (i.val : ℚ)) / (t : ℚ)⌉ := fun i r ↦ by
    rw [ceil_sub_div_eq_ite hν i]
    split_ifs with hlt
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · by_contra hgt
        have := mul_le_mul_of_nonneg_left (by omega : (N : ℤ) + 1 ≤ r - 1) (by omega : (0 : ℤ) ≤ t)
        linarith
      · have := mul_le_mul_of_nonneg_left (by omega : r - 1 ≤ (N : ℤ)) (by omega : (0 : ℤ) ≤ t)
        omega
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · by_contra hgt
        have := mul_le_mul_of_nonneg_left (by omega : (N : ℤ) ≤ r - 1) (by omega : (0 : ℤ) ≤ t)
        omega
      · have := mul_le_mul_of_nonneg_left (by omega : r - 1 ≤ (N : ℤ) - 1) (by omega : (0 : ℤ) ≤ t)
        have : (i.val : ℤ) < (t : ℤ) := Int.ofNat_lt.mpr i.isLt
        linarith
  refine ⟨fun hle i ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (μ.isGreatest_maxExposedRegion t i).1
    rw [← hbound i]
    have hanti := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le k)
    simp only [intBetaNumber_apply] at hanti; omega
  · set m₀ : ℤ := (μ.rowLen 0 : ℤ) - 1
    have hrem_nn := Int.emod_nonneg m₀ (by omega : (t : ℤ) ≠ 0)
    have hrem_lt := Int.emod_lt_of_pos m₀ (by omega : (0 : ℤ) < t)
    let i₀ : Fin t := ⟨(m₀ % (t : ℤ)).toNat, by omega⟩
    set r₀ : ℤ := m₀ / (t : ℤ) + 1
    have hm₀_eq : m₀ = (t : ℤ) * (r₀ - 1) + (i₀.val : ℤ) := by
      have := Int.mul_ediv_add_emod m₀ (t : ℤ)
      have : (i₀.val : ℤ) = m₀ % (t : ℤ) := Int.toNat_of_nonneg hrem_nn
      linarith
    have hr₀_mem : r₀ ∈ μ.exposedRegions t i₀.val :=
      ⟨0, by rw [Nat.cast_zero, sub_zero]; exact hm₀_eq⟩
    have hr₀_le : r₀ ≤ μ.maxExposedRegion t i₀ :=
      (μ.isGreatest_maxExposedRegion t i₀).2 hr₀_mem
    have hm₀_le := (hbound i₀ r₀).mpr (hr₀_le.trans (hall i₀))
    omega

/-- **Bounded largest-part characterization via $t$-quotient row counts**: for $1 \le t$,
$N \in \mathbb{N}$, and $\nu < t$, $\mu_0 \le t N + \nu$ holds if and only if
$\hat{\mu}_{i, 0}' \le N + \lceil (\nu - i) / t \rceil - n_i(\mu, t)$ for all
$i \in \mathrm{Fin}\, t$. -/
theorem rowLen_zero_le_mul_add_iff_tQuotient_colLen (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (N : ℕ) {ν : ℕ} (hν : ν < t) :
    μ.rowLen 0 ≤ t * N + ν ↔
      ∀ i : Fin t,
        ((μ.tQuotient t ht i).colLen 0 : ℤ) ≤
          (N : ℤ) + ⌈((ν : ℚ) - (i.val : ℚ)) / (t : ℚ)⌉ - μ.residueDiff t i.val := by
  rw [μ.rowLen_zero_le_mul_add_iff_maxExposedRegion t N hν]
  refine forall_congr' fun i ↦ ?_
  rw [μ.maxExposedRegion_eq_colLen_add_residueDiff t ht i]; omega

/-! ### Conjugation symmetry and concrete benchmark checks -/

/-- Under diagram transposition, the Garvan–Kim–Stanton $t$-core transposes:
$(\mu')_{\text{$t$-core}} = (\mu_{\text{$t$-core}})'$. -/
@[simp, grind =]
theorem tCore_transpose (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    (μ.transpose.tCore t ht).val = (μ.tCore t ht).val.transpose := by
  let coreT : {μ₀ : YoungDiagram // μ₀.IsCore t} :=
    ⟨(μ.tCore t ht).val.transpose, isCore_transpose_iff.mpr (μ.tCore t ht).property⟩
  suffices h : μ.transpose.tCore t ht = coreT from congrArg Subtype.val h
  apply (tCoreEquivZeroSumVec t ht).injective
  ext i
  simp only [tCoreEquivZeroSumVec_apply_coe, coreT, residueDiff_tCore,
    μ.residueDiff_transpose i.isLt, (μ.tCore t ht).val.residueDiff_transpose i.isLt]
  have hrev : t - 1 - i.val = i.rev.val := by rw [Fin.val_rev]; omega
  rw [hrev, residueDiff_tCore]

/-- Under diagram transposition, the Garvan–Kim–Stanton $t$-quotient reverses and transposes:
$\widehat{\mu'}_i = \hat{\mu}_{t - 1 - i}'$. -/
@[simp, grind =]
theorem tQuotient_transpose (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (i : Fin t) :
    μ.transpose.tQuotient t ht i = (μ.tQuotient t ht i.rev).transpose := by
  have h₁ := exposedRegions_eq_shiftedBetaSet t ht μ.transpose i
  have h₂ : μ.transpose.exposedRegions t i.val =
      (μ.tQuotient t ht i.rev).shiftedBetaSet (-μ.residueDiff t i.rev.val) := by
    ext r
    have hrev : t - 1 - i.val = i.rev.val := by rw [Fin.val_rev]; omega
    rw [μ.mem_exposedRegions_transpose_iff i.isLt r, hrev,
      exposedRegions_eq_shiftedBetaSet t ht μ i.rev,
      ← neg_neg (μ.residueDiff t i.rev.val), ← mem_shiftedBetaSet_transpose_iff,
      transpose_transpose, neg_neg]
  have heq := (shiftedBetaSet_inj.mp (h₁.symm.trans h₂)).2
  simpa only [transpose_transpose] using congrArg YoungDiagram.transpose heq

/-- **Self-conjugacy in Garvan–Kim–Stanton coordinates**: a Young diagram `μ` is self-conjugate
($\mu' = \mu$) if and only if its $t$-core is self-conjugate and
$\hat{\mu}_i = \hat{\mu}_{t - 1 - i}'$ for all $i \in \mathrm{Fin}\, t$. -/
theorem transpose_eq_self_iff_tCore_and_tQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.transpose = μ ↔
      (μ.tCore t ht).val.transpose = (μ.tCore t ht).val ∧
        ∀ i : Fin t, μ.tQuotient t ht i = (μ.tQuotient t ht i.rev).transpose := by
  rw [← (tCoreQuotientEquiv t ht).injective.eq_iff, tCoreQuotientEquiv_apply,
    tCoreQuotientEquiv_apply, Prod.ext_iff, Subtype.ext_iff, funext_iff]
  dsimp only
  rw [tCore_transpose]
  exact and_congr_right' (forall_congr' fun i ↦ by rw [tQuotient_transpose, eq_comm])

/-- A $t$-core Young diagram `μ₀` ($1 \le t$) is self-conjugate if and only if its cyclic residue
differences satisfy $n_i(\mu_0, t) = -n_{t - 1 - i}(\mu_0, t)$ for all $i \in \mathrm{Fin}\, t$. -/
theorem isCore_transpose_eq_self_iff_residueDiff {t : ℕ} (ht : 1 ≤ t) {μ₀ : YoungDiagram}
    (h₀ : μ₀.IsCore t) :
    μ₀.transpose = μ₀ ↔ ∀ i : Fin t, μ₀.residueDiff t i.val = -μ₀.residueDiff t i.rev.val := by
  let x₁ : {μ : YoungDiagram // μ.IsCore t} := ⟨μ₀.transpose, isCore_transpose_iff.mpr h₀⟩
  let x₂ : {μ : YoungDiagram // μ.IsCore t} := ⟨μ₀, h₀⟩
  change x₁.val = x₂.val ↔ _
  rw [← Subtype.ext_iff, ← (tCoreEquivZeroSumVec t ht).injective.eq_iff, Subtype.ext_iff,
    funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [tCoreEquivZeroSumVec_apply_coe, x₁, x₂, μ₀.residueDiff_transpose i.isLt]
  have hrev : t - 1 - i.val = i.rev.val := by rw [Fin.val_rev]; omega
  rw [hrev, eq_comm]

/-- For odd $t \ge 1$ and any self-conjugate $\mu' = \mu$, the middle Garvan–Kim–Stanton
$t$-quotient component $\hat{\mu}_{(t - 1) / 2}$ is self-conjugate. -/
theorem tQuotient_mid_transpose_of_odd {t : ℕ} (ht : 1 ≤ t) (hodd : Odd t)
    {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    (μ.tQuotient t ht ⟨(t - 1) / 2, by omega⟩).transpose =
      μ.tQuotient t ht ⟨(t - 1) / 2, by omega⟩ := by
  let mid : Fin t := ⟨(t - 1) / 2, by omega⟩
  have hmid : mid.rev = mid := by
    rcases hodd with ⟨k, rfl⟩; ext; simp only [mid, Fin.val_rev]; omega
  have h := ((transpose_eq_self_iff_tCore_and_tQuotient t ht μ).mp hμ).2 mid
  rw [hmid] at h; exact h.symm

/-- Concrete Garvan–Kim–Stanton $3$-residue benchmark on $\mu = (10, 7, 4, 3)$: each of the three
$3$-residue classes $0, 1, 2$ occurs with multiplicity $8$. -/
theorem residueCount_tenSevenFourThree :
    let μ := ofRowLensFin ![10, 7, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    μ.residueCount 3 0 = 8 ∧ μ.residueCount 3 1 = 8 ∧ μ.residueCount 3 2 = 8 := by
  intro μ
  have hcol : μ.colLen 0 ≤ 4 := colLen_zero_ofRowLensFin_le _ _
  have heval : ∀ r : ℕ, μ.residueCount 3 r =
      ∑ i : Fin 4, ((Finset.range ((![10, 7, 4, 3] : Fin 4 → ℕ) i)).filter
        fun j ↦ cellResidue 3 (i.val, j) = r).card := fun r ↦ by
    rw [residueCount_def, card_filter_cells μ _ hcol, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [rowLen_ofRowLensFin _ _ i]
  rw [heval 0, heval 1, heval 2]; decide

/-- Concrete Garvan–Kim–Stanton benchmark on $\mu = (10, 7, 4, 3)$ ($t = 3$): the maximal exposed
regions $\chi_0, \chi_1, \chi_2$ equal $4, 1, 2$ respectively. -/
theorem maxExposedRegion_tenSevenFourThree (i : Fin 3) :
    let μ := ofRowLensFin ![10, 7, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    μ.maxExposedRegion 3 i = (![4, 1, 2] : Fin 3 → ℤ) i := by
  intro μ
  have hrow : ∀ k (hk : k < 4), μ.rowLen k = (![10, 7, 4, 3] : Fin 4 → ℕ) ⟨k, hk⟩ := fun k hk ↦
    rowLen_ofRowLensFin ![10, 7, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨k, hk⟩
  have hg : IsGreatest (μ.exposedRegions 3 i.val) ((![4, 1, 2] : Fin 3 → ℤ) i) := by
    refine ⟨?_, fun r ⟨k, hk⟩ ↦ ?_⟩
    · rcases i with ⟨_ | _ | _ | i, hi⟩
      · exact ⟨0, by rw [hrow 0 (by omega)]; dsimp⟩
      · exact ⟨2, by rw [hrow 2 (by omega)]; dsimp⟩
      · exact ⟨1, by rw [hrow 1 (by omega)]; dsimp⟩
      · omega
    · by_cases hk4 : k < 4
      · rw [hrow k hk4] at hk
        rcases k with _ | _ | _ | _ | k
        all_goals first | omega | (rcases i with ⟨_ | _ | _ | _, _⟩ <;> dsimp at hk ⊢ <;> omega)
      · have hzero : μ.rowLen k = 0 :=
          rowLen_ofRowLensFin_eq_zero_of_le ![10, 7, 4, 3]
            (Fin.antitone_iff_succ_le.mpr (by decide)) (by omega : 4 ≤ k)
        rw [hzero] at hk
        rcases i with ⟨_ | _ | _ | _, _⟩ <;> dsimp at hk ⊢ <;> omega
  rw [maxExposedRegion_def]; exact hg.csSup_eq

/-- Concrete Garvan–Kim–Stanton benchmark on $\mu = (10, 7, 4, 3)$ ($t = 3$): the row counts of the
three $3$-quotient diagrams $\hat{\mu}_0, \hat{\mu}_1, \hat{\mu}_2$ equal $4, 1, 2$. -/
theorem colLen_zero_tQuotient_tenSevenFourThree (i : Fin 3) :
    let μ := ofRowLensFin ![10, 7, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    (μ.tQuotient 3 (by decide) i).colLen 0 = (![4, 1, 2] : Fin 3 → ℕ) i := by
  intro μ
  dsimp only [μ]
  have hmax := maxExposedRegion_tenSevenFourThree i
  dsimp only at hmax
  rw [maxExposedRegion_eq_colLen_add_residueDiff 3 (by decide)] at hmax
  obtain ⟨hr0, hr1, hr2⟩ := residueCount_tenSevenFourThree
  have hdiff : (ofRowLensFin ![10, 7, 4, 3]
      (Fin.antitone_iff_succ_le.mpr (by decide))).residueDiff 3 i.val = 0 := by
    rcases i with ⟨_ | _ | _ | _, _⟩
    · rw [residueDiff_def]; dsimp only; rw [hr0, hr1]; ring
    · rw [residueDiff_def]; dsimp only; rw [hr1, hr2]; ring
    · rw [residueDiff_def]; dsimp only; rw [hr2, hr0]; ring
    · omega
  rw [hdiff, add_zero] at hmax
  exact Int.ofNat_inj.mp (by rcases i with ⟨_ | _ | _ | _, _⟩ <;> simpa using hmax)

end YoungDiagram

end
