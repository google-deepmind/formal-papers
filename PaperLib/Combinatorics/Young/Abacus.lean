module

public import PaperLib.Combinatorics.Young.CorePartition

import Mathlib.Tactic.Linarith

/-!
# Integer Beta-Numbers, Abacus Runners, and Core–Quotient Decomposition

This module develops unshifted integer $\beta$-numbers, $p$-abacus runners, $c$-shifted
$\beta$-sets, Maya sets in $\mathbb{Z}$, $p$-core integer partition counts, and the canonical
James–Kerber $p$-core / $p$-quotient decomposition of Young diagrams:

1. **Integer $\beta$-numbers, $p$-abacus runners, and shifted $\beta$-sets**:
   `YoungDiagram.intBetaNumber` ($\beta_i^{\mathbb{Z}}(\mu) = \mu_i - i \in \mathbb{Z}$),
   `YoungDiagram.abacusRunner`, `YoungDiagram.shiftedBetaSet`, and top-row prepending
   `YoungDiagram.consRow` connect directly to `TauCeti`'s bounded `YoungDiagram.betaNumber`,
   furnishing the Frobenius row hook-gap characterization
   `YoungDiagram.exists_mem_and_hookLength_eq_iff` and the three-way James–Kerber $p$-core
   characterization `YoungDiagram.isCore_tfae`.
2. **Core counts on integer partitions**: `Nat.Partition.numPCorePartitions` counts $p$-core
   partitions of $n$, with exact evaluations at $n = 0$, $n = 1$ ($p \ge 2$), and $p = 1$, and
   strict positivity for $n < p$.
3. **Maya sets and the $p$-core / $p$-quotient bijection**: `Abacus.IsMayaSet`, finite interval
   cutoffs `Abacus.mayaCutoffFinset`, and runner interleaving `Abacus.interleaveRunners` yield
   unique charge-diagram representations (`Abacus.IsMayaSet.existsUnique_shiftedBetaSet`) and the
   canonical equivalence `YoungDiagram.pCoreQuotientEquiv` with runner-charge tuple
   `YoungDiagram.pAbacusCharge` and exact cell-weight identity
   $|\mu| = |\mu_{\mathrm{core}}| + p \sum_{r = 0}^{p - 1} |\nu_r|$
   (`YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient`).

## Main declarations

- `YoungDiagram.intBetaNumber`, `YoungDiagram.abacusRunner`, `YoungDiagram.shiftedBetaSet`,
  `YoungDiagram.consRow`, `YoungDiagram.exists_mem_and_hookLength_eq_iff`,
  `YoungDiagram.isCore_iff_intBetaNumber_sub_mem`, `YoungDiagram.isCore_iff_abacusRunner_pred_mem`,
  `YoungDiagram.isCore_tfae`: unshifted integer $\beta$-numbers, $p$-abacus runners, shifted
  $\beta$-sets, top-row prepending, and James–Kerber abacus characterizations.
- `Nat.Partition.numPCorePartitions`, `Nat.Partition.numPCorePartitions_zero`,
  `Nat.Partition.numPCorePartitions_one`, `Nat.Partition.numPCorePartitions_one_left`,
  `Nat.Partition.numPCorePartitions_pos_of_lt`: $p$-core integer partition counts and positivity.
- `Abacus.IsMayaSet`, `Abacus.IsMayaSet.existsUnique_shiftedBetaSet`, `Abacus.mayaCutoffFinset`,
  `Abacus.interleaveRunners`: Maya sets, unique charge-diagram decomposition, finite cutoffs, and
  runner interleaving.
- `YoungDiagram.pCoreQuotientEquiv`, `YoungDiagram.pAbacusCharge`,
  `YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv`,
  `YoungDiagram.abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot`,
  `YoungDiagram.pCoreQuotientEquiv_eq_iff`, `YoungDiagram.pCoreQuotientEquiv_symm_eq_iff`,
  `YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient`: canonical $p$-core / $p$-quotient
  bijection, runner-charge characterizations, and cell-weight identity.

## References

* Hyunsoo Cho, JiSun Huh, Hayan Nam, Jaebum Sohn, *Combinatorics on Bounded Free Motzkin Paths
  and its Applications*, arXiv:2205.15554 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace YoungDiagram

/-! ### Unshifted integer $\beta$-numbers, $p$-abacus runners, and shifted $\beta$-sets -/

/-- The **$i$-th unshifted integer $\beta$-number** $\beta_i^{\mathbb{Z}}(\mu) = \mu_i - i \in
\mathbb{Z}$ of a Young diagram `μ`. -/
def intBetaNumber (μ : YoungDiagram) (i : ℕ) : ℤ := (μ.rowLen i : ℤ) - (i : ℤ)

/-- Definitional evaluation formula for `YoungDiagram.intBetaNumber`. -/
@[simp, grind =]
theorem intBetaNumber_apply (μ : YoungDiagram) (i : ℕ) :
    μ.intBetaNumber i = (μ.rowLen i : ℤ) - (i : ℤ) := (rfl)

/-- The sequence $i \mapsto \beta_i^{\mathbb{Z}}(\mu)$ is strictly antitone on $\mathbb{N}$. -/
theorem strictAnti_intBetaNumber (μ : YoungDiagram) : StrictAnti μ.intBetaNumber := by
  intro i j hij; rw [intBetaNumber_apply, intBetaNumber_apply]
  have := μ.rowLen_anti i j hij.le; omega

/-- Beyond the row count $\mu'_0 \le i$, the integer $\beta$-number equals $-i$. -/
theorem intBetaNumber_eq_neg_of_colLen_le (μ : YoungDiagram) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.intBetaNumber i = -(i : ℤ) := by
  rw [intBetaNumber_apply, rowLen_eq_zero_iff.mpr hi]; omega

/-- Bridge between `TauCeti`'s bounded `YoungDiagram.betaNumber` and `YoungDiagram.intBetaNumber`:
for $i < r$, $(\beta_i(\mu, r) : \mathbb{Z}) = \beta_i^{\mathbb{Z}}(\mu) + r - 1$. -/
theorem betaNumber_eq_intBetaNumber_add (μ : YoungDiagram) {r i : ℕ} (hi : i < r) :
    (μ.betaNumber r i : ℤ) = μ.intBetaNumber i + (r : ℤ) - 1 := by
  rw [betaNumber_def, intBetaNumber_apply]; omega

/-- Integer $\beta$-number difference identity for the hook length of a cell $(i, j) \in \mu$:
$\beta_i^{\mathbb{Z}}(\mu) - (j + 1 - \mu'_j) = h_\mu(i, j)$. -/
theorem hookLength_int_eq_intBetaNumber_sub (μ : YoungDiagram) {i j : ℕ} (hij : (i, j) ∈ μ) :
    μ.intBetaNumber i - ((j : ℤ) + 1 - (μ.colLen j : ℤ)) = (μ.hookLength (i, j) : ℤ) := by
  have := mem_iff_lt_rowLen.mp hij; have := mem_iff_lt_colLen.mp hij
  simp only [intBetaNumber_apply, hookLength_def, armLength_def, legLength_def]; omega

/-- The **$r$-th runner of the $p$-abacus** of a Young diagram `μ`, consisting of all integer
quotients $q \in \mathbb{Z}$ such that $p q + r = \beta_i^{\mathbb{Z}}(\mu)$ for some $i \in
\mathbb{N}$. -/
def abacusRunner (p : ℕ) (μ : YoungDiagram) (r : ℕ) : Set ℤ :=
  {q : ℤ | ∃ i : ℕ, μ.intBetaNumber i = (p : ℤ) * q + (r : ℤ)}

/-- Definitional formula for `YoungDiagram.abacusRunner`. -/
theorem abacusRunner_def (p : ℕ) (μ : YoungDiagram) (r : ℕ) :
    μ.abacusRunner p r = {q : ℤ | ∃ i : ℕ, μ.intBetaNumber i = (p : ℤ) * q + (r : ℤ)} := (rfl)

/-- Membership characterization for `YoungDiagram.abacusRunner`: $q \in \mathcal{R}_{p, r}(\mu)$ if
and only if $p q + r = \beta_i^{\mathbb{Z}}(\mu)$ for some $i \in \mathbb{N}$. -/
@[simp, grind =]
theorem mem_abacusRunner_iff {p : ℕ} {μ : YoungDiagram} {r : ℕ} {q : ℤ} :
    q ∈ μ.abacusRunner p r ↔ ∃ i : ℕ, μ.intBetaNumber i = (p : ℤ) * q + (r : ℤ) := Iff.rfl

/-- For $0 < p$ and every row index $i \in \mathbb{N}$, the Euclidean quotient
$\beta_i^{\mathbb{Z}}(\mu) / p$ belongs to the $(\beta_i^{\mathbb{Z}}(\mu) \bmod p)$-th runner of
the $p$-abacus of `μ`. -/
theorem intBetaNumber_ediv_mem_abacusRunner {p : ℕ} (hp : 0 < p) (μ : YoungDiagram) (i : ℕ) :
    μ.intBetaNumber i / (p : ℤ) ∈ μ.abacusRunner p (μ.intBetaNumber i % (p : ℤ)).toNat := by
  refine ⟨i, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg (μ.intBetaNumber i) (by omega))]
  exact (Int.mul_ediv_add_emod (μ.intBetaNumber i) (p : ℤ)).symm

private theorem intBetaNumber_ne_colGap (μ : YoungDiagram) (k j : ℕ) :
    μ.intBetaNumber k ≠ (j : ℤ) + 1 - (μ.colLen j : ℤ) := by
  have := μ.rowLen_add_colLen_ne_add_add_one k j; rw [intBetaNumber_apply]; omega

private theorem mem_range_intBetaNumber_or_exists_colGap (μ : YoungDiagram) (z : ℤ) :
    z ∈ Set.range μ.intBetaNumber ∨ ∃ j : ℕ, z = (j : ℤ) + 1 - (μ.colLen j : ℤ) := by
  classical
  have hex : ∃ k : ℕ, μ.intBetaNumber k ≤ z := ⟨μ.colLen 0 + (-z).toNat, by
    rw [intBetaNumber_eq_neg_of_colLen_le μ (Nat.le_add_right _ _)]; omega⟩
  let k₀ := Nat.find hex
  have hk₀ : μ.intBetaNumber k₀ ≤ z := Nat.find_spec hex
  rcases eq_or_lt_of_le hk₀ with heq | hlt
  · exact Or.inl ⟨k₀, heq⟩
  · right; rw [intBetaNumber_apply] at hlt
    let j₀ := (z + (k₀ : ℤ) - 1).toNat
    have hj₀ : (j₀ : ℤ) = z + (k₀ : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
    have hcol_le : μ.colLen j₀ ≤ k₀ :=
      not_lt.mp (mt mem_iff_lt_colLen.mpr (by rw [mem_iff_lt_rowLen]; omega))
    have hk₀_le : k₀ ≤ μ.colLen j₀ := by
      rcases eq_or_ne k₀ 0 with hk0 | hkpos; · omega
      have hprev := Nat.find_min hex (by omega : k₀ - 1 < k₀); rw [intBetaNumber_apply] at hprev
      have : k₀ - 1 < μ.colLen j₀ := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
      omega
    have : μ.colLen j₀ = k₀ := le_antisymm hcol_le hk₀_le
    exact ⟨j₀, by omega⟩

/-- **Frobenius integer $\beta$-number characterization of row hook lengths**: for any Young diagram
`μ`, row index $i \in \mathbb{N}$, and positive integer $1 \le h$, row $i$ of `μ` contains a cell
of hook length $h$ if and only if $\beta_i^{\mathbb{Z}}(\mu) - h$ does not belong to the range of
`YoungDiagram.intBetaNumber`. -/
theorem exists_mem_and_hookLength_eq_iff (μ : YoungDiagram) (i : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (∃ j : ℕ, (i, j) ∈ μ ∧ μ.hookLength (i, j) = h) ↔
      μ.intBetaNumber i - (h : ℤ) ∉ Set.range μ.intBetaNumber := by
  refine ⟨fun ⟨j, hij, hrfl⟩ ⟨k, hk⟩ ↦ μ.intBetaNumber_ne_colGap k j
    (by have := hrfl ▸ μ.hookLength_int_eq_intBetaNumber_sub hij; linarith), fun hnot ↦ ?_⟩
  rcases μ.mem_range_intBetaNumber_or_exists_colGap (μ.intBetaNumber i - (h : ℤ)) with
    hmem | ⟨j, hj⟩
  · exact False.elim (hnot hmem)
  · have hij : (i, j) ∈ μ := by
      by_contra hni; have := not_lt.mp (mt mem_iff_lt_rowLen.mpr hni)
      have := not_lt.mp (mt mem_iff_lt_colLen.mpr hni); rw [intBetaNumber_apply] at hj; omega
    have := μ.hookLength_int_eq_intBetaNumber_sub hij; exact ⟨j, hij, by omega⟩

private theorem sub_mul_mem_range_intBetaNumber_of_step {μ : YoungDiagram} {p : ℕ}
    (hstep : ∀ i : ℕ, μ.intBetaNumber i - (p : ℤ) ∈ Set.range μ.intBetaNumber) :
    ∀ (m i : ℕ), μ.intBetaNumber i - (m : ℤ) * (p : ℤ) ∈ Set.range μ.intBetaNumber
  | 0, i => ⟨i, by ring⟩
  | m + 1, i => by
    obtain ⟨k, hk⟩ := sub_mul_mem_range_intBetaNumber_of_step hstep m i
    obtain ⟨k', hk'⟩ := hstep k; exact ⟨k', by push_cast; linarith⟩

/-- For $1 \le p$, a Young diagram `μ` is a $p$-core if and only if subtracting $p$ from any
integer $\beta$-number of `μ` yields another integer $\beta$-number of `μ`. -/
theorem isCore_iff_intBetaNumber_sub_mem {p : ℕ} (hp : 1 ≤ p) (μ : YoungDiagram) :
    μ.IsCore p ↔ ∀ i : ℕ, μ.intBetaNumber i - (p : ℤ) ∈ Set.range μ.intBetaNumber := by
  refine ⟨fun hcore i ↦ ?_, fun hstep ⟨i, j⟩ hij ⟨m, hm⟩ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨j, hij, hlen⟩ := (μ.exists_mem_and_hookLength_eq_iff i hp).mpr hnot
    exact hcore (i, j) hij ⟨1, by simpa using hlen⟩
  · apply (μ.exists_mem_and_hookLength_eq_iff i (μ.hookLength_pos (i, j))).mp ⟨j, hij, rfl⟩
    have hmul : (μ.hookLength (i, j) : ℤ) = (m : ℤ) * (p : ℤ) := by
      rw [hm, mul_comm]; push_cast; rfl
    exact hmul.symm ▸ sub_mul_mem_range_intBetaNumber_of_step hstep m i

/-- **James–Kerber $p$-abacus runner characterization of $p$-cores**: for $1 \le p$, a Young
diagram `μ` is a $p$-core if and only if each of its $p$ runners $\mathcal{R}_{p, r}(\mu)$
($0 \le r < p$) is downward-closed under $q \mapsto q - 1$. -/
theorem isCore_iff_abacusRunner_pred_mem {p : ℕ} (hp : 1 ≤ p) (μ : YoungDiagram) :
    μ.IsCore p ↔ ∀ r < p, ∀ q ∈ μ.abacusRunner p r, q - 1 ∈ μ.abacusRunner p r := by
  rw [μ.isCore_iff_intBetaNumber_sub_mem hp]
  refine ⟨fun hstep r _ q ⟨i, hi⟩ ↦ by obtain ⟨k, hk⟩ := hstep i; exact ⟨k, by linarith⟩,
    fun hrunner i ↦ ?_⟩
  have hr_nonneg : 0 ≤ μ.intBetaNumber i % (p : ℤ) := Int.emod_nonneg _ (by omega)
  have hr_lt : (μ.intBetaNumber i % (p : ℤ)).toNat < p := by
    have := Int.emod_lt_of_pos (μ.intBetaNumber i) (by omega : (0 : ℤ) < p); omega
  obtain ⟨k, hk⟩ := hrunner _ hr_lt _ (μ.intBetaNumber_ediv_mem_abacusRunner hp i)
  have := Int.mul_ediv_add_emod (μ.intBetaNumber i) (p : ℤ)
  have := Int.toNat_of_nonneg hr_nonneg
  exact ⟨k, by linarith⟩

/-- The **$c$-shifted $\beta$-set** $\mathcal{B}_c(\mu) = \{\beta_i^{\mathbb{Z}}(\mu) + c \mid
i \in \mathbb{N}\} \subseteq \mathbb{Z}$ of a Young diagram `μ` at integer charge $c \in
\mathbb{Z}$. -/
def shiftedBetaSet (μ : YoungDiagram) (c : ℤ) : Set ℤ := Set.range fun i ↦ μ.intBetaNumber i + c

/-- Definitional formula for `YoungDiagram.shiftedBetaSet`. -/
theorem shiftedBetaSet_def (μ : YoungDiagram) (c : ℤ) :
    μ.shiftedBetaSet c = Set.range fun i : ℕ ↦ μ.intBetaNumber i + c := (rfl)

/-- Membership characterization for `YoungDiagram.shiftedBetaSet`: $q \in \mathcal{B}_c(\mu)$ if
and only if $q = \beta_i^{\mathbb{Z}}(\mu) + c$ for some $i \in \mathbb{N}$. -/
@[simp, grind =]
theorem mem_shiftedBetaSet_iff {μ : YoungDiagram} {c q : ℤ} :
    q ∈ μ.shiftedBetaSet c ↔ ∃ i : ℕ, μ.intBetaNumber i + c = q := Iff.rfl

/-- At charge $c = 0$, `YoungDiagram.shiftedBetaSet` equals the range of
`YoungDiagram.intBetaNumber`. -/
@[simp, grind =]
theorem shiftedBetaSet_zero (μ : YoungDiagram) :
    μ.shiftedBetaSet 0 = Set.range μ.intBetaNumber := by ext q; simp

/-- **James–Kerber three-way equivalence characterizing $p$-core Young diagrams**: for $1 \le p$,
being a $p$-core, having $\mathcal{B}_0(\mu)$ downward-closed under step $p$, and having each
runner $\mathcal{R}_{p, r}(\mu)$ ($0 \le r < p$) downward-closed under step $1$ are equivalent. -/
theorem isCore_tfae {p : ℕ} (hp : 1 ≤ p) (μ : YoungDiagram) :
    List.TFAE [μ.IsCore p, ∀ i : ℕ, μ.intBetaNumber i - (p : ℤ) ∈ μ.shiftedBetaSet 0,
      ∀ r < p, ∀ q ∈ μ.abacusRunner p r, q - 1 ∈ μ.abacusRunner p r] := by
  tfae_have 1 ↔ 2 := by simpa only [shiftedBetaSet_zero] using μ.isCore_iff_intBetaNumber_sub_mem hp
  tfae_have 1 ↔ 3 := μ.isCore_iff_abacusRunner_pred_mem hp
  tfae_finish

/-- The $c$-shifted $\beta$-set of the empty Young diagram $\bot$ is the downward integer ray
$\{q \in \mathbb{Z} \mid q \le c\}$. -/
theorem shiftedBetaSet_bot (c : ℤ) : (⊥ : YoungDiagram).shiftedBetaSet c = {q : ℤ | q ≤ c} := by
  ext q
  simp only [mem_shiftedBetaSet_iff, intBetaNumber_apply, rowLen_bot, Nat.cast_zero, zero_sub,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨i, hi⟩ ↦ by omega, fun hq ↦ ⟨(c - q).toNat, ?_⟩⟩
  rw [Int.toNat_of_nonneg (by omega)]; ring

/-- Two shifted $\beta$-sets $\mathcal{B}_{c_1}(\mu_1)$ and $\mathcal{B}_{c_2}(\mu_2)$ coincide if
and only if both their integer charges and their Young diagrams coincide. -/
theorem shiftedBetaSet_inj {c₁ c₂ : ℤ} {μ₁ μ₂ : YoungDiagram} :
    μ₁.shiftedBetaSet c₁ = μ₂.shiftedBetaSet c₂ ↔ c₁ = c₂ ∧ μ₁ = μ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hμ⟩ ↦ hc ▸ hμ ▸ rfl⟩
  have hsa₁ : StrictAnti (fun i : ℕ ↦ μ₁.intBetaNumber i + c₁) :=
    fun i j hij ↦ by dsimp only; linarith [μ₁.strictAnti_intBetaNumber hij]
  have hsa₂ : StrictAnti (fun i : ℕ ↦ μ₂.intBetaNumber i + c₂) :=
    fun i j hij ↦ by dsimp only; linarith [μ₂.strictAnti_intBetaNumber hij]
  have hfun := (hsa₁.range_inj_of_wellFoundedLT hsa₂).mp h
  have hN := congrFun hfun (max (μ₁.colLen 0) (μ₂.colLen 0))
  rw [intBetaNumber_eq_neg_of_colLen_le μ₁ (le_max_left _ _),
    intBetaNumber_eq_neg_of_colLen_le μ₂ (le_max_right _ _)] at hN
  obtain rfl : c₁ = c₂ := by omega
  refine ⟨rfl, rowLen_injective (funext fun i ↦ ?_)⟩
  have hi := congrFun hfun i; simp only [intBetaNumber_apply] at hi; omega

/-- Prepending $r_0 \ge \mu_0$ to the first $\mu'_0$ row lengths of `μ` yields an antitone map on
`Fin (μ.colLen 0 + 1)`. -/
theorem antitone_consRowFin {r₀ : ℕ} {μ : YoungDiagram} (hr₀ : μ.rowLen 0 ≤ r₀) :
    Antitone (Fin.cons (α := fun _ : Fin (μ.colLen 0 + 1) ↦ ℕ) r₀
      (fun k : Fin (μ.colLen 0) ↦ μ.rowLen k)) := by
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
  · exact le_rfl
  · simpa using (μ.rowLen_anti 0 j' (Nat.zero_le _)).trans hr₀
  · exact False.elim (Nat.not_succ_le_zero i' (Fin.le_iff_val_le_val.mp hij))
  · simpa using μ.rowLen_anti i' j' (Nat.le_of_succ_le_succ (Fin.le_iff_val_le_val.mp hij))

/-- Prepend a top row of length $r_0 \ge \mu_0$ to a Young diagram `μ` via
`YoungDiagram.ofRowLensFin`. -/
def consRow (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) : YoungDiagram :=
  ofRowLensFin (Fin.cons (α := fun _ : Fin (μ.colLen 0 + 1) ↦ ℕ) r₀
    (fun k : Fin (μ.colLen 0) ↦ μ.rowLen k)) (antitone_consRowFin hr₀)

/-- Definitional formula for `YoungDiagram.consRow`. -/
theorem consRow_def (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) :
    consRow r₀ μ hr₀ =
      ofRowLensFin (Fin.cons (α := fun _ : Fin (μ.colLen 0 + 1) ↦ ℕ) r₀
        (fun k : Fin (μ.colLen 0) ↦ μ.rowLen k)) (antitone_consRowFin hr₀) := (rfl)

/-- Row $0$ of `YoungDiagram.consRow` has length $r_0$. -/
@[simp, grind =]
theorem rowLen_consRow_zero (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) :
    (consRow r₀ μ hr₀).rowLen 0 = r₀ := by
  simpa [consRow] using rowLen_ofRowLensFin _ (antitone_consRowFin hr₀) 0

/-- Row $k + 1$ of `YoungDiagram.consRow` has length $\mu_k$. -/
@[simp, grind =]
theorem rowLen_consRow_succ (r₀ : ℕ) (μ : YoungDiagram) (hr₀ : μ.rowLen 0 ≤ r₀) (k : ℕ) :
    (consRow r₀ μ hr₀).rowLen (k + 1) = μ.rowLen k := by
  by_cases hk : k < μ.colLen 0
  · have h := rowLen_ofRowLensFin _ (antitone_consRowFin hr₀) (Fin.succ ⟨k, hk⟩)
    rwa [Fin.cons_succ] at h
  · rw [consRow, rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.succ_le_succ (not_lt.mp hk)),
      rowLen_eq_zero_iff.mpr (not_lt.mp hk)]

/-- Prepending a top row of length $b - (c + 1)$ to `μ` shifts the charge to $c + 1$ and inserts
$b$ into $\mathcal{B}_c(\mu)$. -/
theorem shiftedBetaSet_consRow (c b : ℤ) (μ : YoungDiagram) (hb : (μ.rowLen 0 : ℤ) + c < b) :
    (consRow (b - (c + 1)).toNat μ (by omega)).shiftedBetaSet (c + 1) =
      insert b (μ.shiftedBetaSet c) := by
  let μ' := consRow (b - (c + 1)).toNat μ (by omega)
  have h0 : μ'.intBetaNumber 0 + (c + 1) = b := by
    simp only [μ', intBetaNumber_apply, rowLen_consRow_zero, Nat.cast_zero, sub_zero]
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have hsucc : ∀ k, μ'.intBetaNumber (k + 1) + (c + 1) = μ.intBetaNumber k + c := fun k ↦ by
    simp only [μ', intBetaNumber_apply, rowLen_consRow_succ]; push_cast; ring
  ext q; simp only [mem_shiftedBetaSet_iff, Set.mem_insert_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hq ↦ ?_⟩
  · rcases i with _ | k
    · exact Or.inl (hi.symm.trans h0)
    · exact Or.inr ⟨k, (hsucc k).symm.trans hi⟩
  · rcases hq with rfl | ⟨k, rfl⟩
    · exact ⟨0, h0⟩
    · exact ⟨k + 1, hsucc k⟩

end YoungDiagram

/-! ### $p$-core integer partition counts -/

namespace Nat.Partition

/-- The **$p$-core partition counting function** $c_p(n)$, counting $p$-core partitions of $n$. -/
def numPCorePartitions (p n : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Nat.Partition n ↦ π.IsCore p).card

/-- Definitional formula for `Nat.Partition.numPCorePartitions`. -/
@[grind =]
theorem numPCorePartitions_def (p n : ℕ) :
    numPCorePartitions p n =
      (Finset.univ.filter fun π : Nat.Partition n ↦ π.IsCore p).card := (rfl)

/-- For every $p \in \mathbb{N}$, there is $1$ $p$-core partition of $0$. -/
@[simp, grind =]
theorem numPCorePartitions_zero (p : ℕ) : numPCorePartitions p 0 = 1 := by
  rw [numPCorePartitions_def, Finset.filter_true_of_mem fun π _ ↦ isCore_of_zero p π]
  exact Fintype.card_unique

/-- For every $2 \le p$, there is $1$ $p$-core partition of $1$. -/
theorem numPCorePartitions_one {p : ℕ} (hp : 2 ≤ p) : numPCorePartitions p 1 = 1 := by
  rw [numPCorePartitions_def, Finset.filter_true_of_mem fun π _ ↦ isCore_of_one hp π]
  exact Fintype.card_unique

/-- At $p = 1$, the number of $1$-core partitions of $n$ is $1$ if $n = 0$ and $0$ otherwise. -/
theorem numPCorePartitions_one_left (n : ℕ) :
    numPCorePartitions 1 n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; rw [ite_eq_left rfl, numPCorePartitions_zero]
  · rw [ite_eq_right hn, numPCorePartitions_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _; rw [isCore_iff, YoungDiagram.isCore_one_iff]; intro hbot
    have hcard : (YoungDiagram.ofPartition π).card = n := YoungDiagram.card_ofPartition π
    rw [hbot] at hcard; exact hn hcard.symm

/-- Whenever $n < p$, the number of $p$-core partitions of $n$ is strictly positive. -/
theorem numPCorePartitions_pos_of_lt {n p : ℕ} (hp : n < p) :
    0 < numPCorePartitions p n := by
  rw [numPCorePartitions_def, Finset.card_pos]
  exact ⟨Nat.Partition.indiscrete n,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCore_indiscrete hp⟩⟩

end Nat.Partition

/-! ### Maya sets, finite interval cutoffs, and runner interleaving -/

namespace Abacus

/-- A subset $S \subseteq \mathbb{Z}$ is a **Maya set** (`Abacus.IsMayaSet`) if it contains a
downward ray $(-\infty, A] \cap \mathbb{Z}$ and is bounded above in $\mathbb{Z}$. -/
def IsMayaSet (S : Set ℤ) : Prop :=
  (∃ A : ℤ, ∀ q ≤ A, q ∈ S) ∧ (∃ B : ℤ, ∀ q ∈ S, q ≤ B)

/-- Defining characterization of `Abacus.IsMayaSet`: $S \subseteq \mathbb{Z}$ contains a downward
ray $(-\infty, A] \cap \mathbb{Z}$ and is bounded above in $\mathbb{Z}$. -/
@[simp, grind =]
theorem isMayaSet_iff {S : Set ℤ} :
    IsMayaSet S ↔ (∃ A : ℤ, ∀ q ≤ A, q ∈ S) ∧ (∃ B : ℤ, ∀ q ∈ S, q ≤ B) := Iff.rfl

/-- Every shifted $\beta$-set $\mathcal{B}_c(\mu)$ is a Maya set. -/
theorem isMayaSet_shiftedBetaSet (c : ℤ) (μ : YoungDiagram) :
    IsMayaSet (μ.shiftedBetaSet c) := by
  refine ⟨⟨c - (μ.colLen 0 : ℤ), fun q hq ↦ ⟨(c - q).toNat, ?_⟩⟩,
    ⟨(μ.rowLen 0 : ℤ) + c, fun q ⟨i, hi⟩ ↦ ?_⟩⟩
  · dsimp only
    rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega), Int.toNat_of_nonneg (by omega)]; ring
  · dsimp only at hi; have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
    simp only [YoungDiagram.intBetaNumber_apply] at hi hle; omega

/-- Non-vacuity witness on nontrivial `Set ℤ`: $\{q \in \mathbb{Z} \mid q \le 0\}$ is a Maya set. -/
theorem exists_isMayaSet : ∃ S : Set ℤ, IsMayaSet S :=
  ⟨(⊥ : YoungDiagram).shiftedBetaSet 0, isMayaSet_shiftedBetaSet 0 ⊥⟩

/-- Non-tautology witness on nontrivial `Set ℤ`: $\emptyset \subseteq \mathbb{Z}$ is not a Maya
set. -/
theorem exists_not_isMayaSet : ∃ S : Set ℤ, ¬ IsMayaSet S :=
  ⟨∅, fun ⟨⟨A, hA⟩, _⟩ ↦ hA A le_rfl⟩

private theorem exists_shiftedBetaSet_eq_aux :
    ∀ (m : ℕ) {S : Set ℤ} {A : ℤ}, (∀ q ≤ A, q ∈ S) → (∀ q ∈ S, q ≤ A + (m : ℤ)) →
      ∃ (c : ℤ) (μ : YoungDiagram), μ.shiftedBetaSet c = S
  | 0, S, A, hlow, hhigh => ⟨A, ⊥, by
      rw [YoungDiagram.shiftedBetaSet_bot]; ext q
      exact ⟨fun hq ↦ hlow q hq, fun hq ↦ by simpa using hhigh q hq⟩⟩
  | m + 1, S, A, hlow, hhigh => by
    let b : ℤ := A + (m : ℤ) + 1
    by_cases hb : b ∈ S
    · let S' : Set ℤ := S \ {b}
      have hlow' : ∀ q ≤ A, q ∈ S' := fun q hq ↦
        ⟨hlow q hq, by simp only [Set.mem_singleton_iff]; omega⟩
      have hhigh' : ∀ q ∈ S', q ≤ A + (m : ℤ) := fun q ⟨hqS, hqb⟩ ↦ by
        simp only [Set.mem_singleton_iff] at hqb
        have : q ≤ b := by simpa [b, add_assoc] using hhigh q hqS
        omega
      obtain ⟨c', μ', hS'⟩ := exists_shiftedBetaSet_eq_aux m hlow' hhigh'
      have htop_le : (μ'.rowLen 0 : ℤ) + c' ≤ A + (m : ℤ) := by
        simpa [YoungDiagram.intBetaNumber_apply] using hhigh' _ (hS' ▸ ⟨0, rfl⟩)
      refine ⟨c' + 1, YoungDiagram.consRow (b - (c' + 1)).toNat μ' (by omega), ?_⟩
      rw [YoungDiagram.shiftedBetaSet_consRow c' b μ' (by omega), hS']
      exact Set.insert_sdiff_self_of_mem hb
    · refine exists_shiftedBetaSet_eq_aux m hlow fun q hqS ↦ ?_
      have : q ≤ b := by simpa [b, add_assoc] using hhigh q hqS
      have : q ≠ b := fun heq ↦ hb (heq ▸ hqS); omega

private theorem exists_shiftedBetaSet_eq {S : Set ℤ} (hS : IsMayaSet S) :
    ∃ (c : ℤ) (μ : YoungDiagram), μ.shiftedBetaSet c = S := by
  rcases hS with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
  have := hB A (hA A le_rfl)
  exact exists_shiftedBetaSet_eq_aux (B - A).toNat hA fun q hq ↦ by have := hB q hq; omega

/-- **Unique charge-diagram decomposition of Maya sets**: every Maya set $S \subseteq \mathbb{Z}$
is uniquely represented as $\mathcal{B}_c(\nu)$ for a pair $(c, \nu) \in \mathbb{Z} \times
\mathrm{YoungDiagram}$. -/
theorem IsMayaSet.existsUnique_shiftedBetaSet {S : Set ℤ} (hS : IsMayaSet S) :
    ∃! q : ℤ × YoungDiagram, q.2.shiftedBetaSet q.1 = S := by
  obtain ⟨c, ν, hcν⟩ := exists_shiftedBetaSet_eq hS; refine ⟨(c, ν), hcν, fun ⟨c', ν'⟩ h' ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := YoungDiagram.shiftedBetaSet_inj.mp (h'.trans hcν.symm); rfl

private theorem shiftedBetaSet_downward_closed_iff {c : ℤ} {μ : YoungDiagram} :
    (∀ q ∈ μ.shiftedBetaSet c, q - 1 ∈ μ.shiftedBetaSet c) ↔ μ = ⊥ := by
  refine ⟨fun hdown ↦ ?_, fun h q hq ↦ ?_⟩
  · let b := μ.intBetaNumber 0 + c
    have hray : ∀ k : ℕ, b - (k : ℤ) ∈ μ.shiftedBetaSet c := fun k ↦ by
      induction k with
      | zero => simpa [b] using (⟨0, rfl⟩ : b ∈ μ.shiftedBetaSet c)
      | succ m ih => convert hdown _ ih using 1; push_cast; ring
    have heq : μ.shiftedBetaSet c = (⊥ : YoungDiagram).shiftedBetaSet b := by
      rw [YoungDiagram.shiftedBetaSet_bot]; ext q
      simp only [YoungDiagram.mem_shiftedBetaSet_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hq ↦ ?_⟩
      · have := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i); omega
      · obtain ⟨i, hi⟩ := hray (b - q).toNat
        rw [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at hi; exact ⟨i, hi⟩
    exact (YoungDiagram.shiftedBetaSet_inj.mp heq).2
  · subst h; rw [YoungDiagram.shiftedBetaSet_bot] at hq ⊢
    simp only [Set.mem_ofPred_eq] at hq ⊢; omega

/-- Finite cutoff of a subset $S \subseteq \mathbb{Z}$ to the closed integer interval $[M, B]$. -/
noncomputable def mayaCutoffFinset (S : Set ℤ) (M B : ℤ) : Finset ℤ := by
  classical
  exact ((Finset.range (B - M + 1).toNat).image fun k : ℕ ↦ M + (k : ℤ)).filter (· ∈ S)

/-- Membership characterization for `Abacus.mayaCutoffFinset`: $q$ lies in the finite cutoff of
$S$ to $[M, B]$ if and only if $M \le q \le B$ and $q \in S$. -/
@[simp, grind =]
theorem mem_mayaCutoffFinset {S : Set ℤ} {M B q : ℤ} :
    q ∈ mayaCutoffFinset S M B ↔ (M ≤ q ∧ q ≤ B) ∧ q ∈ S := by
  classical
  simp only [mayaCutoffFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨⟨k, hk, hq⟩, hS⟩ ↦ ⟨by omega, hS⟩,
    fun ⟨⟨hM, hB⟩, hS⟩ ↦ ⟨⟨(q - M).toNat, by omega, by omega⟩, hS⟩⟩

private theorem mayaCutoffFinset_shiftedBetaSet (c : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + c ≤ B) :
    mayaCutoffFinset (μ.shiftedBetaSet c) M B =
      (Finset.range (c - M + 1).toNat).image (fun i : ℕ ↦ μ.intBetaNumber i + c) := by
  ext q; simp only [mem_mayaCutoffFinset, YoungDiagram.mem_shiftedBetaSet_iff, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hqM, _⟩, ⟨i, rfl⟩⟩; refine ⟨i, ?_, rfl⟩
    by_contra hge; rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hqM; omega
  · rintro ⟨i, hi, rfl⟩; have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
    simp only [YoungDiagram.intBetaNumber_apply] at hle ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩

private theorem card_mayaCutoffFinset_shiftedBetaSet (c : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + c ≤ B) :
    ((mayaCutoffFinset (μ.shiftedBetaSet c) M B).card : ℤ) = c - M + 1 := by
  rw [mayaCutoffFinset_shiftedBetaSet c μ hM hB,
    Finset.card_image_of_injective _ fun _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith),
    Finset.card_range]; omega

private theorem sum_mayaCutoffFinset_shiftedBetaSet_sub_bot (c : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + c ≤ B) :
    (∑ q ∈ mayaCutoffFinset (μ.shiftedBetaSet c) M B, q) -
      (∑ q ∈ mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet c) M B, q) = (μ.card : ℤ) := by
  have hM_bot : M ≤ c - ((⊥ : YoungDiagram).colLen 0 : ℤ) := by rw [YoungDiagram.colLen_bot]; omega
  have hB_bot : ((⊥ : YoungDiagram).rowLen 0 : ℤ) + c ≤ B := by rw [YoungDiagram.rowLen_bot]; omega
  rw [mayaCutoffFinset_shiftedBetaSet c μ hM hB, mayaCutoffFinset_shiftedBetaSet c ⊥ hM_bot hB_bot,
    Finset.sum_image (fun _ _ _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith)),
    Finset.sum_image
      (fun _ _ _ _ h ↦ (⊥ : YoungDiagram).strictAnti_intBetaNumber.injective (by linarith)),
    ← Finset.sum_sub_distrib]
  simp_rw [show ∀ i : ℕ, (μ.intBetaNumber i + c) - ((⊥ : YoungDiagram).intBetaNumber i + c) =
    (μ.rowLen i : ℤ) from fun _ ↦ by simp]
  rw [← Nat.cast_sum, ← μ.card_eq_sum_range_rowLen (by omega : μ.colLen 0 ≤ (c - M + 1).toNat)]

/-- Interleave $p$ runner subsets $S_0, \dots, S_{p - 1} \subseteq \mathbb{Z}$ into the combined
subset $\{p q + r \mid 0 \le r < p,\; q \in S_r\} \subseteq \mathbb{Z}$. -/
def interleaveRunners (p : ℕ) (S : Fin p → Set ℤ) : Set ℤ :=
  {x : ℤ | ∃ r : Fin p, ∃ q ∈ S r, x = (p : ℤ) * q + (r.val : ℤ)}

/-- Definitional formula for `Abacus.interleaveRunners`. -/
theorem interleaveRunners_def (p : ℕ) (S : Fin p → Set ℤ) :
    interleaveRunners p S = {x : ℤ | ∃ r : Fin p, ∃ q ∈ S r, x = (p : ℤ) * q + (r.val : ℤ)} := (rfl)

/-- Membership characterization for `Abacus.interleaveRunners`: $x$ belongs to the interleaved set
if and only if $x = p q + r$ for some $r \in \mathrm{Fin}\, p$ and $q \in S_r$. -/
@[simp, grind =]
theorem mem_interleaveRunners_iff {p : ℕ} {S : Fin p → Set ℤ} {x : ℤ} :
    x ∈ interleaveRunners p S ↔ ∃ r : Fin p, ∃ q ∈ S r, x = (p : ℤ) * q + (r.val : ℤ) := Iff.rfl

private theorem mul_add_fin_sigma_inj {p : ℕ} {x y : Σ _ : Fin p, ℤ}
    (h : (p : ℤ) * x.2 + (x.1.val : ℤ) = (p : ℤ) * y.2 + (y.1.val : ℤ)) : x = y := by
  rcases x with ⟨r₁, q₁⟩; rcases y with ⟨r₂, q₂⟩; dsimp only at h
  have hr₁ : r₁.val < p := r₁.isLt; have hr₂ : r₂.val < p := r₂.isLt
  have hmod := congrArg (· % (p : ℤ)) h
  rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  obtain rfl : r₁ = r₂ := Fin.ext (by omega)
  exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) (by linarith)))

private theorem mem_interleaveRunners_mul_add {p : ℕ} (S : Fin p → Set ℤ) (r : Fin p) (q : ℤ) :
    (p : ℤ) * q + (r.val : ℤ) ∈ interleaveRunners p S ↔ q ∈ S r := by
  refine ⟨fun ⟨r', q', hq', heq⟩ ↦ ?_, fun hq ↦ ⟨r, q, hq, rfl⟩⟩
  cases mul_add_fin_sigma_inj (x := ⟨r', q'⟩) (y := ⟨r, q⟩) heq.symm; exact hq'

/-- For $1 \le p$, interleaving the $p$-abacus runners of `μ` recovers $\mathcal{B}_0(\mu)$. -/
theorem interleaveRunners_abacusRunner {p : ℕ} (hp : 1 ≤ p) (μ : YoungDiagram) :
    interleaveRunners p (fun r ↦ μ.abacusRunner p r.val) = μ.shiftedBetaSet 0 := by
  rw [YoungDiagram.shiftedBetaSet_zero]
  ext x
  simp only [mem_interleaveRunners_iff, YoungDiagram.mem_abacusRunner_iff, Set.mem_range]
  refine ⟨fun ⟨_, _, ⟨i, hi⟩, h⟩ ↦ ⟨i, h ▸ hi⟩, ?_⟩
  rintro ⟨i, rfl⟩
  have hr_nonneg : 0 ≤ μ.intBetaNumber i % (p : ℤ) := Int.emod_nonneg _ (by omega)
  have hr_lt : (μ.intBetaNumber i % (p : ℤ)).toNat < p := by
    have := Int.emod_lt_of_pos (μ.intBetaNumber i) (by omega : (0 : ℤ) < p); omega
  have hediv : μ.intBetaNumber i = (p : ℤ) * (μ.intBetaNumber i / (p : ℤ)) +
      ((μ.intBetaNumber i % (p : ℤ)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hr_nonneg]
    exact (Int.mul_ediv_add_emod (μ.intBetaNumber i) (p : ℤ)).symm
  exact ⟨⟨(μ.intBetaNumber i % (p : ℤ)).toNat, hr_lt⟩, μ.intBetaNumber i / (p : ℤ),
    ⟨i, hediv⟩, hediv⟩

/-- For $1 \le p$, every $p$-abacus runner of `μ` is a Maya set. -/
theorem isMayaSet_abacusRunner {p : ℕ} (hp : 1 ≤ p) (μ : YoungDiagram) (r : ℕ) :
    IsMayaSet (μ.abacusRunner p r) := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := isMayaSet_iff.mp (isMayaSet_shiftedBetaSet 0 μ)
  rw [YoungDiagram.shiftedBetaSet_zero] at hA hB; rw [isMayaSet_iff]
  refine ⟨⟨min 0 (A - (r : ℤ)), fun q hq ↦ ?_⟩, ⟨B, fun q ⟨i, hi⟩ ↦ ?_⟩⟩
  · have : q ≤ 0 := le_trans hq (min_le_left _ _)
    have : q ≤ A - (r : ℤ) := le_trans hq (min_le_right _ _); exact hA _ (by nlinarith)
  · have hle := hB _ ⟨i, rfl⟩
    rcases le_or_gt q 0 with hq0 | hq0
    · have h0 := hB _ ⟨0, rfl⟩; rw [YoungDiagram.intBetaNumber_apply] at h0; omega
    · nlinarith

/-- For $1 \le p$, interleaving $p$ Maya sets produces a Maya set. -/
theorem isMayaSet_interleaveRunners {p : ℕ} (hp : 1 ≤ p) {S : Fin p → Set ℤ}
    (hS : ∀ r : Fin p, IsMayaSet (S r)) : IsMayaSet (interleaveRunners p S) := by
  classical
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  choose A hA using fun r ↦ (isMayaSet_iff.mp (hS r)).1
  choose B hB using fun r ↦ (isMayaSet_iff.mp (hS r)).2
  let Amin := Finset.univ.inf' hne A; let Bmax := Finset.univ.sup' hne B
  refine ⟨⟨(p : ℤ) * Amin, fun x hx ↦ ?_⟩,
    ⟨(p : ℤ) * max Bmax 0 + (p : ℤ), fun x ⟨r, q, hq, hx⟩ ↦ ?_⟩⟩
  · have hr_nonneg : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (by omega)
    have hr_lt : (x % (p : ℤ)).toNat < p := by
      have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < p); omega
    let r : Fin p := ⟨(x % (p : ℤ)).toNat, hr_lt⟩
    have hx_eq : x = (p : ℤ) * (x / (p : ℤ)) + (r.val : ℤ) := by
      dsimp only [r]; rw [Int.toNat_of_nonneg hr_nonneg]
      exact (Int.mul_ediv_add_emod x (p : ℤ)).symm
    have hq_le : x / (p : ℤ) ≤ Amin := by
      by_contra hgt
      have := mul_le_mul_of_nonneg_left (by omega : Amin + 1 ≤ x / (p : ℤ)) (by omega : (0 : ℤ) ≤ p)
      linarith
    exact ⟨r, x / (p : ℤ), hA r _ (hq_le.trans (Finset.inf'_le A (Finset.mem_univ r))), hx_eq⟩
  · have hqmax : q ≤ max Bmax 0 := (hB r q hq).trans
      ((Finset.le_sup' (f := B) (Finset.mem_univ r)).trans (le_max_left _ _))
    have := mul_le_mul_of_nonneg_left hqmax (by omega : (0 : ℤ) ≤ p)
    have : (r.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr r.isLt; linarith

private theorem mayaCutoffFinset_interleaveRunners {p : ℕ} (S : Fin p → Set ℤ) (M B : ℤ) :
    mayaCutoffFinset (interleaveRunners p S) ((p : ℤ) * M) ((p : ℤ) * B + (p : ℤ) - 1) =
      (Finset.univ.sigma fun r : Fin p ↦ mayaCutoffFinset (S r) M B).image
        (fun rq ↦ (p : ℤ) * rq.2 + (rq.1.val : ℤ)) := by
  ext x; simp only [mem_mayaCutoffFinset, mem_interleaveRunners_iff,
    Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨hxM, hxB⟩, ⟨r, q, hq, hx⟩⟩ ↦ ?_, fun ⟨⟨r, q⟩, ⟨⟨hqM, hqB⟩, hq⟩, hx⟩ ↦ ?_⟩ <;>
    subst hx <;> have : (r.val : ℤ) < (p : ℤ) := by exact_mod_cast r.isLt
  · have hqM : M ≤ q := by
      by_contra hlt
      have := mul_le_mul_of_nonneg_left (by omega : q ≤ M - 1) (by omega : (0 : ℤ) ≤ p); linarith
    have hqB : q ≤ B := by
      by_contra hgt
      have := mul_le_mul_of_nonneg_left (by omega : B + 1 ≤ q) (by omega : (0 : ℤ) ≤ p); linarith
    exact ⟨⟨r, q⟩, ⟨⟨hqM, hqB⟩, hq⟩, rfl⟩
  · have := mul_le_mul_of_nonneg_left hqM (by omega : (0 : ℤ) ≤ p)
    have := mul_le_mul_of_nonneg_left hqB (by omega : (0 : ℤ) ≤ p)
    exact ⟨⟨by linarith, by linarith⟩, ⟨r, q, hq, rfl⟩⟩

private theorem card_mayaCutoffFinset_interleaveRunners {p : ℕ} (S : Fin p → Set ℤ) (M B : ℤ) :
    (mayaCutoffFinset (interleaveRunners p S) ((p : ℤ) * M) ((p : ℤ) * B + (p : ℤ) - 1)).card =
      ∑ r : Fin p, (mayaCutoffFinset (S r) M B).card := by
  have hinj : Function.Injective (fun rq : Σ _ : Fin p, ℤ ↦ (p : ℤ) * rq.2 + (rq.1.val : ℤ)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ mul_add_fin_sigma_inj h
  rw [mayaCutoffFinset_interleaveRunners, Finset.card_image_of_injective _ hinj, Finset.card_sigma]

private theorem sum_mayaCutoffFinset_interleaveRunners {p : ℕ} (S : Fin p → Set ℤ) (M B : ℤ) :
    ∑ x ∈ mayaCutoffFinset (interleaveRunners p S) ((p : ℤ) * M) ((p : ℤ) * B + (p : ℤ) - 1), x =
      ∑ r : Fin p, ∑ q ∈ mayaCutoffFinset (S r) M B, ((p : ℤ) * q + (r.val : ℤ)) := by
  rw [mayaCutoffFinset_interleaveRunners, Finset.sum_image fun _ _ _ _ h ↦ mul_add_fin_sigma_inj h,
    Finset.sum_sigma]

private theorem card_mayaCutoffFinset_shiftedBetaSet_eq_bot (c : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + c ≤ B) :
    (mayaCutoffFinset (μ.shiftedBetaSet c) M B).card =
      (mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet c) M B).card := by
  have := card_mayaCutoffFinset_shiftedBetaSet c μ hM hB
  have := card_mayaCutoffFinset_shiftedBetaSet (M := M) (B := B) c ⊥
    (by rw [YoungDiagram.colLen_bot]; omega) (by rw [YoungDiagram.rowLen_bot]; omega)
  omega

private theorem exists_interleaveRunners_cutoff_bounds {p : ℕ} (hp : 1 ≤ p) (c : Fin p → ℤ)
    (ν : Fin p → YoungDiagram) (c₁ c₂ : ℤ) (μ₁ μ₂ : YoungDiagram) :
    ∃ M B : ℤ, (p : ℤ) * M ≤ c₁ - (μ₁.colLen 0 : ℤ) ∧ (p : ℤ) * M ≤ c₂ - (μ₂.colLen 0 : ℤ) ∧
      (μ₁.rowLen 0 : ℤ) + c₁ ≤ (p : ℤ) * B + (p : ℤ) - 1 ∧
      (μ₂.rowLen 0 : ℤ) + c₂ ≤ (p : ℤ) * B + (p : ℤ) - 1 ∧
      (∀ r, M ≤ c r - ((ν r).colLen 0 : ℤ)) ∧ (∀ r, ((ν r).rowLen 0 : ℤ) + c r ≤ B) := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let M := min (Finset.univ.inf' hne fun r ↦ c r - ((ν r).colLen 0 : ℤ))
    (min (min (c₁ - (μ₁.colLen 0 : ℤ)) (c₂ - (μ₂.colLen 0 : ℤ))) (-1))
  let B := max (max (Finset.univ.sup' hne fun r ↦ ((ν r).rowLen 0 : ℤ) + c r) 0)
    (max ((μ₁.rowLen 0 : ℤ) + c₁) ((μ₂.rowLen 0 : ℤ) + c₂))
  have hpM : (p : ℤ) * M ≤ M := by
    have : M < 0 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by omega)
    nlinarith
  have hpB : B ≤ (p : ℤ) * B + (p : ℤ) - 1 := by
    have : 0 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
    nlinarith
  exact ⟨M, B,
    le_trans hpM (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))),
    le_trans hpM (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))),
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpB,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpB,
    fun r ↦ le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ r)),
    fun r ↦ le_trans (Finset.le_sup' (f := fun r ↦ ((ν r).rowLen 0 : ℤ) + c r) (Finset.mem_univ r))
      (le_trans (le_max_left _ _) (le_max_left _ _))⟩

private theorem interleaveRunners_shiftedBetaSet_charge_eq {p : ℕ} (hp : 1 ≤ p) (c : Fin p → ℤ)
    (ν : Fin p → YoungDiagram) {c₁ c₂ : ℤ} {μ₁ μ₂ : YoungDiagram}
    (h₁ : μ₁.shiftedBetaSet c₁ = interleaveRunners p (fun r ↦ (ν r).shiftedBetaSet (c r)))
    (h₂ : μ₂.shiftedBetaSet c₂ = interleaveRunners p
      (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c r))) :
    c₁ = c₂ := by
  obtain ⟨M, B, hM₁, hM₂, hB₁, hB₂, hMr, hBr⟩ :=
    exists_interleaveRunners_cutoff_bounds hp c ν c₁ c₂ μ₁ μ₂
  have hc₁ := card_mayaCutoffFinset_shiftedBetaSet c₁ μ₁ hM₁ hB₁
  have hc₂ := card_mayaCutoffFinset_shiftedBetaSet c₂ μ₂ hM₂ hB₂
  rw [h₁, card_mayaCutoffFinset_interleaveRunners] at hc₁
  rw [h₂, card_mayaCutoffFinset_interleaveRunners] at hc₂
  simp_rw [fun r ↦ card_mayaCutoffFinset_shiftedBetaSet_eq_bot (c r) (ν r) (hMr r) (hBr r)] at hc₁
  linarith

private theorem interleaveRunners_shiftedBetaSet_card_eq {p : ℕ} (hp : 1 ≤ p) (c : Fin p → ℤ)
    (ν : Fin p → YoungDiagram) {μ₁ μ₂ : YoungDiagram}
    (h₁ : μ₁.shiftedBetaSet 0 = interleaveRunners p (fun r ↦ (ν r).shiftedBetaSet (c r)))
    (h₂ : μ₂.shiftedBetaSet 0 = interleaveRunners p
      (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c r))) :
    μ₁.card = μ₂.card + p * ∑ r : Fin p, (ν r).card := by
  obtain ⟨M, B, hM₁, hM₂, hB₁, hB₂, hMr, hBr⟩ :=
    exists_interleaveRunners_cutoff_bounds hp c ν 0 0 μ₁ μ₂
  have hs₁ := sum_mayaCutoffFinset_shiftedBetaSet_sub_bot 0 μ₁ hM₁ hB₁
  have hs₂ := sum_mayaCutoffFinset_shiftedBetaSet_sub_bot 0 μ₂ hM₂ hB₂
  have hdiff : (μ₁.card : ℤ) - (μ₂.card : ℤ) =
      (∑ x ∈ mayaCutoffFinset (μ₁.shiftedBetaSet 0) ((p : ℤ) * M) ((p : ℤ) * B + (p : ℤ) - 1), x) -
      (∑ x ∈ mayaCutoffFinset (μ₂.shiftedBetaSet 0) ((p : ℤ) * M) ((p : ℤ) * B + (p : ℤ) - 1),
        x) := by linarith
  rw [h₁, h₂, sum_mayaCutoffFinset_interleaveRunners, sum_mayaCutoffFinset_interleaveRunners,
    ← Finset.sum_sub_distrib] at hdiff
  have hr_sum : ∀ r : Fin p,
      (∑ q ∈ mayaCutoffFinset ((ν r).shiftedBetaSet (c r)) M B, ((p : ℤ) * q + (r.val : ℤ))) -
      (∑ q ∈ mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet (c r)) M B,
        ((p : ℤ) * q + (r.val : ℤ))) = (p : ℤ) * ((ν r).card : ℤ) := fun r ↦ by
    have hsub := sum_mayaCutoffFinset_shiftedBetaSet_sub_bot (c r) (ν r) (hMr r) (hBr r)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      card_mayaCutoffFinset_shiftedBetaSet_eq_bot (c r) (ν r) (hMr r) (hBr r),
      ← Finset.mul_sum, ← Finset.mul_sum, nsmul_eq_mul, add_sub_add_right_eq_sub, ← mul_sub, hsub]
  simp_rw [hr_sum] at hdiff
  rw [← Finset.mul_sum, ← Nat.cast_sum] at hdiff
  omega

end Abacus

/-! ### Canonical James–Kerber $p$-core / $p$-quotient decomposition -/

namespace YoungDiagram

private theorem existsUnique_pCoreQuotient {p : ℕ} (hp : 1 ≤ p) (μ : YoungDiagram) :
    ∃! x : {μ₀ : YoungDiagram // μ₀.IsCore p} × (Fin p → YoungDiagram),
      ∃ c : Fin p → ℤ,
        (∀ r : Fin p, μ.abacusRunner p r.val = (x.2 r).shiftedBetaSet (c r)) ∧
        (∀ r : Fin p, x.1.val.abacusRunner p r.val = (⊥ : YoungDiagram).shiftedBetaSet (c r)) := by
  choose c ν hcν using fun r : Fin p ↦
    Abacus.exists_shiftedBetaSet_eq (Abacus.isMayaSet_abacusRunner hp μ r.val)
  obtain ⟨c₂, μ₀, hμ₀⟩ := Abacus.exists_shiftedBetaSet_eq
    (Abacus.isMayaSet_interleaveRunners hp fun r ↦ Abacus.isMayaSet_shiftedBetaSet (c r) ⊥)
  have h₁ : μ.shiftedBetaSet 0 =
      Abacus.interleaveRunners p (fun r ↦ (ν r).shiftedBetaSet (c r)) := by
    simpa only [hcν] using (Abacus.interleaveRunners_abacusRunner hp μ).symm
  obtain rfl : c₂ = 0 := (Abacus.interleaveRunners_shiftedBetaSet_charge_eq hp c ν h₁ hμ₀).symm
  have hrun_μ₀ : ∀ r : Fin p, μ₀.abacusRunner p r.val =
      (⊥ : YoungDiagram).shiftedBetaSet (c r) := fun r ↦ by
    ext q; rw [mem_abacusRunner_iff, ← Set.mem_range, ← shiftedBetaSet_zero, hμ₀,
      Abacus.mem_interleaveRunners_mul_add]
  have hcore : μ₀.IsCore p := (μ₀.isCore_iff_abacusRunner_pred_mem hp).mpr fun r hr q hq ↦
    hrun_μ₀ ⟨r, hr⟩ ▸ Abacus.shiftedBetaSet_downward_closed_iff.mpr rfl q (hrun_μ₀ ⟨r, hr⟩ ▸ hq)
  refine ⟨(⟨μ₀, hcore⟩, ν), ⟨c, fun r ↦ (hcν r).symm, hrun_μ₀⟩,
    fun ⟨⟨μ₀', _⟩, ν'⟩ ⟨c', h1', h2'⟩ ↦ ?_⟩
  have hpair : ∀ r : Fin p, c' r = c r ∧ ν' r = ν r := fun r ↦
    shiftedBetaSet_inj.mp ((h1' r).symm.trans (hcν r).symm)
  obtain ⟨rfl, rfl⟩ : c' = c ∧ ν' = ν := ⟨funext fun r ↦ (hpair r).1, funext fun r ↦ (hpair r).2⟩
  have hβ_eq : μ₀'.shiftedBetaSet 0 = μ₀.shiftedBetaSet 0 := by
    rw [← Abacus.interleaveRunners_abacusRunner hp μ₀',
      ← Abacus.interleaveRunners_abacusRunner hp μ₀]; simp_rw [h2', hrun_μ₀]
  exact Prod.ext (Subtype.ext (shiftedBetaSet_inj.mp hβ_eq).2) rfl

private theorem bijective_pCoreQuotient {p : ℕ} (hp : 1 ≤ p) :
    Function.Bijective (fun μ : YoungDiagram ↦ (existsUnique_pCoreQuotient hp μ).choose) := by
  refine ⟨fun μ₁ μ₂ h ↦ ?_, fun x ↦ ?_⟩
  · dsimp only at h
    obtain ⟨c₁, h1₁, h2₁⟩ := (existsUnique_pCoreQuotient hp μ₁).choose_spec.1
    obtain ⟨c₂, h1₂, h2₂⟩ := (existsUnique_pCoreQuotient hp μ₂).choose_spec.1; rw [← h] at h1₂ h2₂
    obtain rfl : c₁ = c₂ := funext fun r ↦ (shiftedBetaSet_inj.mp ((h2₁ r).symm.trans (h2₂ r))).1
    have hβ : μ₁.shiftedBetaSet 0 = μ₂.shiftedBetaSet 0 := by
      rw [← Abacus.interleaveRunners_abacusRunner hp μ₁,
        ← Abacus.interleaveRunners_abacusRunner hp μ₂]
      exact congrArg (Abacus.interleaveRunners p) (funext fun r ↦ (h1₁ r).trans (h1₂ r).symm)
    exact (shiftedBetaSet_inj.mp hβ).2
  · have hcore_run : ∀ r : Fin p,
        ∃ c₀, x.1.val.abacusRunner p r.val = (⊥ : YoungDiagram).shiftedBetaSet c₀ := fun r ↦ by
      obtain ⟨c₀, ν₀, h₀⟩ :=
        Abacus.exists_shiftedBetaSet_eq (Abacus.isMayaSet_abacusRunner hp x.1.val r.val)
      have hdown : ∀ q ∈ ν₀.shiftedBetaSet c₀, q - 1 ∈ ν₀.shiftedBetaSet c₀ := by
        rw [h₀]; exact (x.1.val.isCore_iff_abacusRunner_pred_mem hp).mp x.1.property r.val r.isLt
      exact ⟨c₀, (Abacus.shiftedBetaSet_downward_closed_iff.mp hdown ▸ h₀).symm⟩
    choose c hc_spec using hcore_run
    obtain ⟨c₁, μ, hμ⟩ := Abacus.exists_shiftedBetaSet_eq
      (Abacus.isMayaSet_interleaveRunners hp fun r ↦ Abacus.isMayaSet_shiftedBetaSet (c r) (x.2 r))
    have h₂ : x.1.val.shiftedBetaSet 0 =
        Abacus.interleaveRunners p (fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c r)) := by
      simp_rw [← hc_spec]; exact (Abacus.interleaveRunners_abacusRunner hp x.1.val).symm
    obtain rfl : c₁ = 0 := Abacus.interleaveRunners_shiftedBetaSet_charge_eq hp c x.2 hμ h₂
    have hrun_μ : ∀ r : Fin p, μ.abacusRunner p r.val = (x.2 r).shiftedBetaSet (c r) := fun r ↦ by
      ext q; rw [mem_abacusRunner_iff, ← Set.mem_range, ← shiftedBetaSet_zero, hμ,
        Abacus.mem_interleaveRunners_mul_add]
    exact ⟨μ, ((existsUnique_pCoreQuotient hp μ).choose_spec.2 x ⟨c, hrun_μ, hc_spec⟩).symm⟩

/-- **Canonical James–Kerber $p$-abacus equivalence** decomposing any Young diagram `μ` (for
$1 \le p$) into its $p$-core and its $p$-quotient tuple of $p$ Young diagrams. -/
noncomputable def pCoreQuotientEquiv (p : ℕ) (hp : 1 ≤ p) :
    YoungDiagram ≃ {μ : YoungDiagram // μ.IsCore p} × (Fin p → YoungDiagram) :=
  Equiv.ofBijective (fun μ ↦ (existsUnique_pCoreQuotient hp μ).choose) (bijective_pCoreQuotient hp)

private theorem pCoreQuotientEquiv_apply (p : ℕ) (hp : 1 ≤ p) (μ : YoungDiagram) :
    pCoreQuotientEquiv p hp μ = (existsUnique_pCoreQuotient hp μ).choose :=
  Equiv.ofBijective_apply _ _ μ

/-- The **$p$-abacus runner charge tuple** $c : \mathrm{Fin}\, p \to \mathbb{Z}$ of a Young diagram
`μ` (for $1 \le p$), determined by $\mathcal{R}_{p, r}(\mu) = \mathcal{B}_{c_r}(\nu_r)$ and
$\mathcal{R}_{p, r}(\mu_{\mathrm{core}}) = \mathcal{B}_{c_r}(\bot)$. -/
noncomputable def pAbacusCharge (p : ℕ) (hp : 1 ≤ p) (μ : YoungDiagram) : Fin p → ℤ :=
  (existsUnique_pCoreQuotient hp μ).choose_spec.1.choose

/-- For $1 \le p$, the $r$-th $p$-abacus runner of `μ` equals the
`YoungDiagram.pAbacusCharge`-shifted $\beta$-set of the $r$-th $p$-quotient diagram under
`YoungDiagram.pCoreQuotientEquiv`. -/
theorem abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv (p : ℕ) (hp : 1 ≤ p)
    (μ : YoungDiagram) (r : Fin p) :
    μ.abacusRunner p r.val =
      ((pCoreQuotientEquiv p hp μ).2 r).shiftedBetaSet (μ.pAbacusCharge p hp r) := by
  rw [pCoreQuotientEquiv_apply]
  exact (existsUnique_pCoreQuotient hp μ).choose_spec.1.choose_spec.1 r

/-- For $1 \le p$, the $r$-th $p$-abacus runner of the $p$-core of `μ` under
`YoungDiagram.pCoreQuotientEquiv` equals the downward ray $\mathcal{B}_{c_r}(\bot)$ at the shared
runner charge `YoungDiagram.pAbacusCharge`. -/
theorem abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot (p : ℕ) (hp : 1 ≤ p)
    (μ : YoungDiagram) (r : Fin p) :
    (pCoreQuotientEquiv p hp μ).1.val.abacusRunner p r.val =
      (⊥ : YoungDiagram).shiftedBetaSet (μ.pAbacusCharge p hp r) := by
  rw [pCoreQuotientEquiv_apply]
  exact (existsUnique_pCoreQuotient hp μ).choose_spec.1.choose_spec.2 r

/-- For $1 \le p$, `YoungDiagram.pCoreQuotientEquiv` at `μ` is uniquely characterized by the
existence of a shared runner charge tuple $c : \mathrm{Fin}\, p \to \mathbb{Z}$ representing each
runner of `μ` and its $p$-core as $\mathcal{B}_{c_r}(\nu_r)$ and $\mathcal{B}_{c_r}(\bot)$. -/
theorem pCoreQuotientEquiv_eq_iff (p : ℕ) (hp : 1 ≤ p) (μ : YoungDiagram)
    (x : {μ₀ : YoungDiagram // μ₀.IsCore p} × (Fin p → YoungDiagram)) :
    pCoreQuotientEquiv p hp μ = x ↔
      ∃ c : Fin p → ℤ,
        (∀ r : Fin p, μ.abacusRunner p r.val = (x.2 r).shiftedBetaSet (c r)) ∧
        (∀ r : Fin p, x.1.val.abacusRunner p r.val = (⊥ : YoungDiagram).shiftedBetaSet (c r)) := by
  rw [pCoreQuotientEquiv_apply]
  exact ⟨fun h ↦ h ▸ (existsUnique_pCoreQuotient hp μ).choose_spec.1,
    fun hx ↦ ((existsUnique_pCoreQuotient hp μ).choose_spec.2 x hx).symm⟩

/-- Every $p$-core Young diagram $\mu_0$ (for $1 \le p$) has $r$-th $p$-abacus runner equal to the
downward ray $\mathcal{B}_{c_r}(\bot)$ at its own runner charge `YoungDiagram.pAbacusCharge`. -/
theorem abacusRunner_eq_shiftedBetaSet_bot_of_isCore (p : ℕ) (hp : 1 ≤ p)
    {μ₀ : YoungDiagram} (h₀ : μ₀.IsCore p) (r : Fin p) :
    μ₀.abacusRunner p r.val = (⊥ : YoungDiagram).shiftedBetaSet (μ₀.pAbacusCharge p hp r) := by
  have hrun := abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv p hp μ₀ r
  have hdown : ∀ q ∈ ((pCoreQuotientEquiv p hp μ₀).2 r).shiftedBetaSet (μ₀.pAbacusCharge p hp r),
      q - 1 ∈ ((pCoreQuotientEquiv p hp μ₀).2 r).shiftedBetaSet (μ₀.pAbacusCharge p hp r) := by
    rw [← hrun]; exact (μ₀.isCore_iff_abacusRunner_pred_mem hp).mp h₀ r.val r.isLt
  rwa [Abacus.shiftedBetaSet_downward_closed_iff.mp hdown] at hrun

/-- Reconstructing a Young diagram from a $p$-core and $p$-quotient tuple via `Equiv.symm` of
`YoungDiagram.pCoreQuotientEquiv` preserves the $p$-abacus runner charge tuple of the $p$-core. -/
@[simp, grind =]
theorem pAbacusCharge_pCoreQuotientEquiv_symm (p : ℕ) (hp : 1 ≤ p)
    (x : {μ : YoungDiagram // μ.IsCore p} × (Fin p → YoungDiagram)) :
    ((pCoreQuotientEquiv p hp).symm x).pAbacusCharge p hp = x.1.val.pAbacusCharge p hp := by
  funext r
  have h₁ := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot p hp
    ((pCoreQuotientEquiv p hp).symm x) r
  rw [Equiv.apply_symm_apply] at h₁
  exact (shiftedBetaSet_inj.mp (h₁.symm.trans
    (abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp x.1.property r))).1

/-- Runner characterization of the inverse `Equiv.symm` of `YoungDiagram.pCoreQuotientEquiv`: for
every $0 \le r < p$, the $r$-th $p$-abacus runner of the reconstructed diagram equals the
`YoungDiagram.pAbacusCharge`-shifted $\beta$-set of $x_2(r)$ at the runner charge of $x_1$. -/
@[simp, grind =]
theorem abacusRunner_pCoreQuotientEquiv_symm (p : ℕ) (hp : 1 ≤ p)
    (x : {μ : YoungDiagram // μ.IsCore p} × (Fin p → YoungDiagram)) (r : Fin p) :
    ((pCoreQuotientEquiv p hp).symm x).abacusRunner p r.val =
      (x.2 r).shiftedBetaSet (x.1.val.pAbacusCharge p hp r) := by
  have h := abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv p hp
    ((pCoreQuotientEquiv p hp).symm x) r
  rwa [Equiv.apply_symm_apply, pAbacusCharge_pCoreQuotientEquiv_symm] at h

/-- Explicit reconstruction of the range of `YoungDiagram.intBetaNumber` under `Equiv.symm` of
`YoungDiagram.pCoreQuotientEquiv` by interleaving the shifted $\beta$-sets of the $p$-quotient
diagrams at the $p$-core's runner charges. -/
@[grind =]
theorem range_intBetaNumber_pCoreQuotientEquiv_symm (p : ℕ) (hp : 1 ≤ p)
    (x : {μ : YoungDiagram // μ.IsCore p} × (Fin p → YoungDiagram)) :
    Set.range ((pCoreQuotientEquiv p hp).symm x).intBetaNumber =
      Abacus.interleaveRunners p (fun r ↦ (x.2 r).shiftedBetaSet
          (x.1.val.pAbacusCharge p hp r)) := by
  rw [← shiftedBetaSet_zero, ← Abacus.interleaveRunners_abacusRunner hp]
  simp_rw [abacusRunner_pCoreQuotientEquiv_symm]

/-- Uniqueness characterization of `Equiv.symm` of `YoungDiagram.pCoreQuotientEquiv`: `μ` equals
the diagram reconstructed from $(x_1, x_2)$ if and only if its $p$-abacus runners equal
$\mathcal{B}_{c_r}(x_2(r))$ at the runner charges $c_r$ of $x_1$. -/
theorem pCoreQuotientEquiv_symm_eq_iff (p : ℕ) (hp : 1 ≤ p)
    (x : {μ₀ : YoungDiagram // μ₀.IsCore p} × (Fin p → YoungDiagram)) (μ : YoungDiagram) :
    (pCoreQuotientEquiv p hp).symm x = μ ↔
      ∀ r : Fin p, μ.abacusRunner p r.val =
          (x.2 r).shiftedBetaSet (x.1.val.pAbacusCharge p hp r) := by
  rw [Equiv.symm_apply_eq, eq_comm, pCoreQuotientEquiv_eq_iff]
  refine ⟨fun ⟨c, h1, h2⟩ r ↦ ?_, fun h ↦ ⟨x.1.val.pAbacusCharge p hp, h,
    fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp x.1.property r⟩⟩
  have hc : c r = x.1.val.pAbacusCharge p hp r :=
    (shiftedBetaSet_inj.mp
      ((h2 r).symm.trans (abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp x.1.property r))).1
  exact hc ▸ h1 r

/-- **Weight identity for the $p$-core / $p$-quotient decomposition**: for every $1 \le p$ and
every Young diagram `μ`, $|\mu| = |\mu_{\mathrm{core}}| + p \sum_{r = 0}^{p - 1} |\nu_r|$. -/
theorem card_eq_card_pCore_add_mul_sum_pQuotient (p : ℕ) (hp : 1 ≤ p) (μ : YoungDiagram) :
    μ.card = ((pCoreQuotientEquiv p hp μ).1 : YoungDiagram).card +
      p * ∑ r : Fin p, ((pCoreQuotientEquiv p hp μ).2 r).card :=
  Abacus.interleaveRunners_shiftedBetaSet_card_eq hp (μ.pAbacusCharge p hp) _
    (by simp_rw [← abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv p hp μ]
        exact (Abacus.interleaveRunners_abacusRunner hp μ).symm)
    (by simp_rw [← abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot p hp μ]
        exact (Abacus.interleaveRunners_abacusRunner hp _).symm)

end YoungDiagram

end
