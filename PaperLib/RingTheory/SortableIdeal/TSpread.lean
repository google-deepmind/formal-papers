module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# `t`-Spread Monomials and `t`-Spread Strongly Stable Ideals

Following Ene, Herzog, and Qureshi, $u = x_{i_1} \cdots x_{i_d}$ in $R[x_0, \ldots, x_{n-1}]$ with
$0 \le i_1 \le \cdots \le i_d < n$ is *$t$-spread* ($t \in \mathbb{N}$) if $i_{j+1} - i_j \ge t$
for $1 \le j \le d - 1$ (with degree $\le 1$ monomials $t$-spread for all $t$). Building on
`PaperLib.RingTheory.MvPolynomial.MonomialIdeal`, this module develops `t`-spread variable
tuples, exponent vectors, tuple monomials, `t`-spread monomials, `t`-spread ideals, and
`t`-spread strongly stable ideals.

## Main declarations

- `Fin.IsTSpreadTuple`, `Fin.isTSpreadTuple_zero_iff`, `Fin.IsTSpreadTuple.strictMono`,
  `Fin.isTSpreadTuple_of_le_one`: `t`-spread tuples `Fin d → Fin n` and index-gap bounds.
- `Finsupp.tupleToExp`, `Finsupp.sortedTuple`, `Finsupp.tupleToExp_eq_iff_of_monotone`,
  `MvPolynomial.tupleMonomial`, `MvPolynomial.tupleMonomial_eq_iff_of_monotone`: tuple exponents,
  monic tuple monomials, canonical sorting, and injectivity on monotone tuples.
- `Finsupp.IsTSpreadExp`, `Finsupp.isTSpreadExp_zero`, `Finsupp.isTSpreadExp_of_degree_le_one`,
  `Finsupp.isTSpreadExp_iff_of_one_le`, `Finsupp.IsTSpreadExp.of_le`,
  `Fin.IsTSpreadTuple.isTSpreadExp_tupleToExp`, `MvPolynomial.IsTSpreadMonomial`,
  `MvPolynomial.isTSpreadMonomial_tupleMonomial`: `t`-spread exponents and monomials, support-gap
  characterization ($1 \le t$), and downward closure.
- `MvPolynomial.IsTSpreadIdeal`, `MvPolynomial.isTSpreadIdeal_iff_exists_span`,
  `MvPolynomial.isTSpreadIdeal_zero_iff`, `MvPolynomial.IsTSpreadIdeal.isSquarefreeMonomialIdeal`,
  `MvPolynomial.IsTSpreadStronglyStable`,
  `MvPolynomial.IsTSpreadStronglyStable.monomial_sub_single_add_mem`: `t`-spread and strongly stable
  ideals and the Borel exchange upgrade from minimal generators to all members.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. `t`-spread variable index tuples -/

namespace Fin

/-- `idx : Fin d → Fin n` is `t`-spread if it is monotone and consecutive entries have gap `≥ t`.
-/
def IsTSpreadTuple {d n : ℕ} (t : ℕ) (idx : Fin d → Fin n) : Prop :=
  Monotone idx ∧ ∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → (idx j₁).val + t ≤ (idx j₂).val

lemma isTSpreadTuple_def {d n : ℕ} (t : ℕ) (idx : Fin d → Fin n) : IsTSpreadTuple t idx =
    (Monotone idx ∧ ∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → (idx j₁).val + t ≤ (idx j₂).val) := rfl

@[grind =] lemma isTSpreadTuple_iff {d n t : ℕ} {idx : Fin d → Fin n} : IsTSpreadTuple t idx ↔
    Monotone idx ∧ ∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → (idx j₁).val + t ≤ (idx j₂).val :=
  Iff.rfl

/-- Every `t`-spread tuple is monotone. -/
theorem IsTSpreadTuple.monotone {d n t : ℕ} {idx : Fin d → Fin n} (h : IsTSpreadTuple t idx) :
    Monotone idx := h.1

/-- Consecutive entries of a `t`-spread tuple have index gap at least `t`. -/
theorem IsTSpreadTuple.add_le_of_succ {d n t : ℕ} {idx : Fin d → Fin n} (h : IsTSpreadTuple t idx)
    {j₁ j₂ : Fin d} (hj : j₁.val + 1 = j₂.val) : (idx j₁).val + t ≤ (idx j₂).val := h.2 j₁ j₂ hj

private lemma add_mul_le_of_forall_succ {d n t : ℕ} {idx : Fin d → Fin n}
    (hsucc : ∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → (idx j₁).val + t ≤ (idx j₂).val) :
    ∀ k : ℕ, ∀ j₁ j₂ : Fin d, j₁ ≤ j₂ → j₂.val - j₁.val = k → (idx j₁).val + k * t ≤ (idx j₂).val
  | 0, j₁, j₂, hj, hk => by obtain rfl : j₁ = j₂ := Fin.ext (by omega); simp
  | k + 1, j₁, j₂, hj, hk => by
    let mid : Fin d := ⟨j₁.val + k, by omega⟩
    have h₁ := add_mul_le_of_forall_succ hsucc k j₁ mid (Fin.le_def.mpr (by dsimp [mid]; omega))
      (by simp [mid])
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact le_trans (Nat.add_le_add_right h₁ t) (hsucc mid j₂ (by dsimp [mid]; omega))

/-- `idx` is `t`-spread iff consecutive entries satisfy `(idx j₁).val + t ≤ (idx j₂).val`. -/
theorem isTSpreadTuple_iff_forall_succ {d n t : ℕ} {idx : Fin d → Fin n} : IsTSpreadTuple t idx ↔
    ∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → (idx j₁).val + t ≤ (idx j₂).val :=
  ⟨fun h ↦ h.2, fun hsucc ↦ ⟨fun j₁ j₂ hj ↦ Fin.le_def.mpr <|
    le_trans (Nat.le_add_right _ _) (add_mul_le_of_forall_succ hsucc _ j₁ j₂ hj rfl), hsucc⟩⟩

/-- Multi-step gap bound: `(idx j₁).val + (j₂.val - j₁.val) * t ≤ (idx j₂).val` for `j₁ ≤ j₂`. -/
theorem IsTSpreadTuple.add_mul_le {d n t : ℕ} {idx : Fin d → Fin n} (h : IsTSpreadTuple t idx)
    {j₁ j₂ : Fin d} (hj : j₁ ≤ j₂) : (idx j₁).val + (j₂.val - j₁.val) * t ≤ (idx j₂).val :=
  add_mul_le_of_forall_succ h.2 (j₂.val - j₁.val) j₁ j₂ hj rfl

/-- Every entry `idx k` of a `t`-spread tuple satisfies `k.val * t ≤ (idx k).val`. -/
theorem IsTSpreadTuple.mul_le_val {d n t : ℕ} {idx : Fin d → Fin n}
    (h : IsTSpreadTuple t idx) (k : Fin d) : k.val * t ≤ (idx k).val := by
  have hgap := h.add_mul_le (show (⟨0, k.pos⟩ : Fin d) ≤ k from Fin.le_def.mpr (Nat.zero_le _))
  simpa using le_trans (Nat.le_add_left _ _) hgap

/-- A tuple `idx : Fin d → Fin n` is `0`-spread iff it is monotone. -/
@[simp, grind =] theorem isTSpreadTuple_zero_iff {d n : ℕ} {idx : Fin d → Fin n} :
    IsTSpreadTuple 0 idx ↔ Monotone idx :=
  ⟨IsTSpreadTuple.monotone,
    fun h ↦ ⟨h, fun _ _ hj ↦ by simpa using Fin.le_def.mp (h (Fin.le_def.mpr (by omega)))⟩⟩

/-- Decreasing the spread parameter preserves `Fin.IsTSpreadTuple`. -/
theorem IsTSpreadTuple.anti_left {d n t₁ t₂ : ℕ} {idx : Fin d → Fin n}
    (ht : t₁ ≤ t₂) (h : IsTSpreadTuple t₂ idx) : IsTSpreadTuple t₁ idx :=
  ⟨h.1, fun j₁ j₂ hj ↦ le_trans (Nat.add_le_add_left ht _) (h.2 j₁ j₂ hj)⟩

/-- For `1 ≤ t`, every `t`-spread tuple is strictly monotone. -/
theorem IsTSpreadTuple.strictMono {d n t : ℕ} {idx : Fin d → Fin n}
    (h : IsTSpreadTuple t idx) (ht : 1 ≤ t) : StrictMono idx := fun j₁ j₂ hj ↦ by
  have hgap := h.add_mul_le (le_of_lt hj)
  have hpos : 1 ≤ (j₂.val - j₁.val) * t := Nat.mul_pos (Nat.sub_pos_of_lt (Fin.lt_def.mp hj)) ht
  exact Fin.lt_def.mpr (by omega)

/-- Degree-`0` and degree-`1` convention: for `d ≤ 1`, every `idx : Fin d → Fin n` is `t`-spread. -/
theorem isTSpreadTuple_of_le_one {d n : ℕ} (hd : d ≤ 1) (idx : Fin d → Fin n) (t : ℕ) :
    IsTSpreadTuple t idx := isTSpreadTuple_iff_forall_succ.mpr fun _ _ _ ↦ by omega

@[simp] lemma isTSpreadTuple_fin_zero {n : ℕ} (t : ℕ) (idx : Fin 0 → Fin n) :
    IsTSpreadTuple t idx := isTSpreadTuple_of_le_one (Nat.zero_le 1) idx t

@[simp] lemma isTSpreadTuple_fin_one {n : ℕ} (t : ℕ) (idx : Fin 1 → Fin n) :
    IsTSpreadTuple t idx := isTSpreadTuple_of_le_one le_rfl idx t

end Fin

/-! ### 2. Exponent vectors of index tuples, canonical sorting, and `t`-spread exponents -/

namespace Finsupp

/-- Exponent vector `∑ j : Fin d, Finsupp.single (idx j) 1` associated to `idx : Fin d → Fin n`. -/
noncomputable def tupleToExp {d n : ℕ} (idx : Fin d → Fin n) : Fin n →₀ ℕ :=
  ∑ j : Fin d, Finsupp.single (idx j) 1

lemma tupleToExp_def {d n : ℕ} (idx : Fin d → Fin n) :
    tupleToExp idx = ∑ j : Fin d, Finsupp.single (idx j) 1 := rfl

@[simp, grind =] theorem tupleToExp_apply {d n : ℕ} (idx : Fin d → Fin n) (i : Fin n) :
    tupleToExp idx i = (Finset.univ.filter (fun j : Fin d ↦ idx j = i)).card := by
  classical
  rw [tupleToExp_def, sum_apply, Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : idx j = i
  · subst hji; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hji), ite_eq_right hji]

@[grind =] theorem mem_support_tupleToExp_iff {d n : ℕ} {idx : Fin d → Fin n} {i : Fin n} :
    i ∈ (tupleToExp idx).support ↔ ∃ j : Fin d, idx j = i := by
  rw [Finsupp.mem_support_iff, tupleToExp_apply, ne_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; simp

/-- The total degree of `Finsupp.tupleToExp idx` for `idx : Fin d → Fin n` is `d`. -/
@[simp, grind =] theorem degree_tupleToExp {d n : ℕ} (idx : Fin d → Fin n) :
    (tupleToExp idx).degree = d := by rw [tupleToExp_def, map_sum]; simp

@[simp] lemma tupleToExp_fin_zero {n : ℕ} (idx : Fin 0 → Fin n) : tupleToExp idx = 0 := by
  simp [tupleToExp_def]

@[simp] lemma tupleToExp_fin_one {n : ℕ} (idx : Fin 1 → Fin n) :
    tupleToExp idx = Finsupp.single (idx 0) 1 := by simp [tupleToExp_def]

lemma tupleToExp_comp_cast {d₁ d₂ n : ℕ} (h : d₁ = d₂) (idx : Fin d₂ → Fin n) :
    tupleToExp (idx ∘ Fin.cast h) = tupleToExp idx := by subst h; rfl

private noncomputable def countLe {n : ℕ} (m : Fin n) : (Fin n →₀ ℕ) →+ ℕ :=
  Finsupp.weight (fun i : Fin n ↦ if i ≤ m then 1 else 0)

private lemma countLe_single_one {n : ℕ} (m i : Fin n) :
    countLe m (Finsupp.single i 1) = if i ≤ m then 1 else 0 := by
  rw [countLe, Finsupp.weight_single, one_smul]

private lemma countLe_tupleToExp {d n : ℕ} (idx : Fin d → Fin n) (m : Fin n) :
    countLe m (tupleToExp idx) = (Finset.univ.filter (fun j : Fin d ↦ idx j ≤ m)).card := by
  rw [tupleToExp_def, map_sum, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ ↦ countLe_single_one m (idx j)

private lemma le_countLe_tupleToExp_of_monotone {d n : ℕ} {idx : Fin d → Fin n}
    (h : Monotone idx) (k : Fin d) : k.val + 1 ≤ countLe (idx k) (tupleToExp idx) := by
  rw [countLe_tupleToExp]
  have hsub : Finset.univ.filter (· ≤ k) ⊆ Finset.univ.filter (fun j ↦ idx j ≤ idx k) :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h (Finset.mem_filter.mp hj).2⟩
  have hcard : (Finset.univ.filter (fun j : Fin d ↦ j ≤ k)).card = k.val + 1 := by
    rw [← Fin.card_Iic k]; congr 1; ext j; simp
  exact hcard ▸ Finset.card_le_card hsub

private lemma le_of_monotone_of_le_countLe {d n : ℕ} {idx : Fin d → Fin n} (h : Monotone idx)
    {k : Fin d} {m : Fin n} (hcnt : k.val + 1 ≤ countLe m (tupleToExp idx)) : idx k ≤ m := by
  by_contra! hlt; rw [countLe_tupleToExp] at hcnt
  have hsub : Finset.univ.filter (fun j ↦ idx j ≤ m) ⊆ Finset.univ.filter (· < k) := fun j hj ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩; by_contra! hkj
    exact not_lt_of_ge (Finset.mem_filter.mp hj).2 (lt_of_lt_of_le hlt (h hkj))
  have hcard : (Finset.univ.filter (fun j : Fin d ↦ j < k)).card = k.val := by
    rw [← Fin.card_Iio k]; congr 1; ext j; simp
  have hle := hcard ▸ Finset.card_le_card hsub; omega

/-- **Injectivity of `tupleToExp` on monotone tuples.** Two monotone tuples `Fin d → Fin n` have
the same exponent vector iff they are equal. -/
theorem tupleToExp_eq_iff_of_monotone {d n : ℕ} {idx₁ idx₂ : Fin d → Fin n}
    (h₁ : Monotone idx₁) (h₂ : Monotone idx₂) : tupleToExp idx₁ = tupleToExp idx₂ ↔ idx₁ = idx₂ :=
  ⟨fun heq ↦ funext fun k ↦ le_antisymm
    (le_of_monotone_of_le_countLe h₁ (heq.symm ▸ le_countLe_tupleToExp_of_monotone h₂ k))
    (le_of_monotone_of_le_countLe h₂ (heq ▸ le_countLe_tupleToExp_of_monotone h₁ k)),
    fun h ↦ h ▸ rfl⟩

private lemma exists_monotone_tupleToExp_of_degree_eq {n : ℕ} :
    ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree = d →
      ∃ idx : Fin d → Fin n, Monotone idx ∧ tupleToExp idx = α
  | 0, α, hdeg => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [(Finsupp.degree_eq_zero_iff α).mp hdeg]⟩
  | d + 1, α, hdeg => by
    have hsup : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by simp [h0] at hdeg
    let m : Fin n := α.support.max' hsup; let α' : Fin n →₀ ℕ := α - Finsupp.single m 1
    have hα'_add : α' + Finsupp.single m 1 = α :=
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsup))
    have hdeg' : α'.degree = d := by
      have h1 := congrArg Finsupp.degree hα'_add
      rw [map_add, Finsupp.degree_single, hdeg] at h1; omega
    obtain ⟨idx', hmono', hsum'⟩ := exists_monotone_tupleToExp_of_degree_eq d α' hdeg'
    have hle_m : ∀ j : Fin d, idx' j ≤ m := fun j ↦ Finset.le_max' α.support (idx' j) <|
      Finsupp.support_mono (hα'_add ▸ le_self_add : α' ≤ α)
        (hsum' ▸ mem_support_tupleToExp_iff.mpr ⟨j, rfl⟩)
    let idx : Fin (d + 1) → Fin n := Fin.lastCases m idx'
    refine ⟨idx, fun j₁ j₂ hj ↦ ?_, ?_⟩
    · refine Fin.lastCases (motive := fun j₂ ↦ ∀ j₁, j₁ ≤ j₂ → idx j₁ ≤ idx j₂)
        (fun j₁ _ ↦ ?_) (fun j₂' j₁ hj ↦ ?_) j₂ j₁ hj
      · refine Fin.lastCases le_rfl (fun j₁' ↦ ?_) j₁; simpa [idx] using hle_m j₁'
      · refine Fin.lastCases (fun hj ↦ absurd hj (not_le_of_gt (Fin.castSucc_lt_last j₂')))
          (fun j₁' hj ↦ ?_) j₁ hj
        simpa [idx] using hmono' (Fin.castSucc_le_castSucc_iff.mp hj)
    · rw [tupleToExp_def, Fin.sum_univ_castSucc]
      simp only [idx, Fin.lastCases_castSucc, Fin.lastCases_last, ← tupleToExp_def, hsum', hα'_add]

/-- Every `α : Fin n →₀ ℕ` is `tupleToExp idx` for a monotone `idx : Fin α.degree → Fin n`. -/
theorem exists_monotone_tupleToExp {n : ℕ} (α : Fin n →₀ ℕ) :
    ∃ idx : Fin α.degree → Fin n, Monotone idx ∧ tupleToExp idx = α :=
  exists_monotone_tupleToExp_of_degree_eq α.degree α rfl

/-- Unique canonical monotone tuple `Fin α.degree → Fin n` representing `α : Fin n →₀ ℕ`. -/
noncomputable def sortedTuple {n : ℕ} (α : Fin n →₀ ℕ) : Fin α.degree → Fin n :=
  Classical.choose (exists_monotone_tupleToExp α)

/-- `Finsupp.sortedTuple α` is monotone. -/
theorem monotone_sortedTuple {n : ℕ} (α : Fin n →₀ ℕ) : Monotone (sortedTuple α) :=
  (Classical.choose_spec (exists_monotone_tupleToExp α)).1

@[simp, grind =] theorem tupleToExp_sortedTuple {n : ℕ} (α : Fin n →₀ ℕ) :
    tupleToExp (sortedTuple α) = α := (Classical.choose_spec (exists_monotone_tupleToExp α)).2

/-- Uniqueness characterization of `Finsupp.sortedTuple α` among monotone tuples. -/
theorem sortedTuple_eq_iff {n : ℕ} {α : Fin n →₀ ℕ} {idx : Fin α.degree → Fin n}
    (h : Monotone idx) : sortedTuple α = idx ↔ tupleToExp idx = α := by
  rw [← tupleToExp_eq_iff_of_monotone (monotone_sortedTuple α) h, tupleToExp_sortedTuple, eq_comm]

/-- `α : Fin n →₀ ℕ` is `t`-spread if `α = tupleToExp idx` for a `t`-spread `idx`. -/
def IsTSpreadExp {n : ℕ} (t : ℕ) (α : Fin n →₀ ℕ) : Prop :=
  ∃ idx : Fin α.degree → Fin n, Fin.IsTSpreadTuple t idx ∧ tupleToExp idx = α

lemma isTSpreadExp_def {n : ℕ} (t : ℕ) (α : Fin n →₀ ℕ) : α.IsTSpreadExp t =
    (∃ idx : Fin α.degree → Fin n, Fin.IsTSpreadTuple t idx ∧ tupleToExp idx = α) := rfl

@[grind =] lemma isTSpreadExp_iff {n t : ℕ} {α : Fin n →₀ ℕ} : α.IsTSpreadExp t ↔
    ∃ idx : Fin α.degree → Fin n, Fin.IsTSpreadTuple t idx ∧ tupleToExp idx = α := Iff.rfl

/-- `α` is `t`-spread iff its canonical monotone tuple `sortedTuple α` is `t`-spread. -/
theorem isTSpreadExp_iff_sortedTuple {n t : ℕ} {α : Fin n →₀ ℕ} :
    α.IsTSpreadExp t ↔ Fin.IsTSpreadTuple t (sortedTuple α) :=
  ⟨fun ⟨_, hidx, heq⟩ ↦ ((sortedTuple_eq_iff hidx.monotone).mpr heq).symm ▸ hidx,
    fun h ↦ ⟨sortedTuple α, h, tupleToExp_sortedTuple α⟩⟩

/-- `α` is `t`-spread iff `α = tupleToExp idx` for some `d` and `t`-spread `idx : Fin d → Fin n`. -/
theorem isTSpreadExp_iff_exists_tuple {n t : ℕ} {α : Fin n →₀ ℕ} : α.IsTSpreadExp t ↔
    ∃ (d : ℕ) (idx : Fin d → Fin n), Fin.IsTSpreadTuple t idx ∧ tupleToExp idx = α := by
  refine ⟨fun ⟨idx, hidx, heq⟩ ↦ ⟨α.degree, idx, hidx, heq⟩, fun ⟨d, idx, hidx, heq⟩ ↦ ?_⟩
  obtain rfl : d = α.degree := by rw [← heq, degree_tupleToExp]
  exact ⟨idx, hidx, heq⟩

@[simp, grind =] theorem isTSpreadExp_tupleToExp {d n t : ℕ} {idx : Fin d → Fin n}
    (h : Monotone idx) : (tupleToExp idx).IsTSpreadExp t ↔ Fin.IsTSpreadTuple t idx := by
  refine ⟨fun ⟨idx', hidx', heq⟩ ↦ ?_,
    fun hsp ↦ isTSpreadExp_iff_exists_tuple.mpr ⟨d, idx, hsp, rfl⟩⟩
  have hdeg : d = (tupleToExp idx).degree := (degree_tupleToExp idx).symm
  let idx'' : Fin d → Fin n := idx' ∘ Fin.cast hdeg
  have hsp'' : Fin.IsTSpreadTuple t idx'' := ⟨fun _ _ hj ↦ hidx'.1 (Fin.le_def.mpr hj),
    fun j₁ j₂ hj ↦ hidx'.2 (Fin.cast hdeg j₁) (Fin.cast hdeg j₂) hj⟩
  have heq'' : tupleToExp idx'' = tupleToExp idx := by simpa [idx'', tupleToExp_comp_cast] using heq
  rwa [(tupleToExp_eq_iff_of_monotone hsp''.monotone h).mp heq''] at hsp''

/-- Every exponent vector `α : Fin n →₀ ℕ` is `0`-spread. -/
@[simp] theorem isTSpreadExp_zero {n : ℕ} (α : Fin n →₀ ℕ) : α.IsTSpreadExp 0 := by
  rw [isTSpreadExp_iff_sortedTuple, Fin.isTSpreadTuple_zero_iff]; exact monotone_sortedTuple α

/-- Every exponent vector `α : Fin n →₀ ℕ` of degree `≤ 1` is `t`-spread for every `t : ℕ`. -/
theorem isTSpreadExp_of_degree_le_one {n : ℕ} {α : Fin n →₀ ℕ} (h : α.degree ≤ 1) (t : ℕ) :
    α.IsTSpreadExp t :=
  isTSpreadExp_iff_sortedTuple.mpr (Fin.isTSpreadTuple_of_le_one h (sortedTuple α) t)

@[simp] theorem isTSpreadExp_zero_right {n : ℕ} (t : ℕ) : (0 : Fin n →₀ ℕ).IsTSpreadExp t :=
  isTSpreadExp_of_degree_le_one (by simp) t

@[simp] theorem isTSpreadExp_single_one {n : ℕ} (i : Fin n) (t : ℕ) :
    (Finsupp.single i 1).IsTSpreadExp t := isTSpreadExp_of_degree_le_one (by simp) t

/-- Decreasing the spread parameter preserves `Finsupp.IsTSpreadExp`. -/
theorem IsTSpreadExp.anti_left {n t₁ t₂ : ℕ} {α : Fin n →₀ ℕ}
    (ht : t₁ ≤ t₂) (h : α.IsTSpreadExp t₂) : α.IsTSpreadExp t₁ :=
  isTSpreadExp_iff_sortedTuple.mpr ((isTSpreadExp_iff_sortedTuple.mp h).anti_left ht)

/-- **Support and squarefreeness characterization for `1 ≤ t`.** When `1 ≤ t`, `α : Fin n →₀ ℕ` is
`t`-spread iff `∀ i, α i ≤ 1` and `i.val + t ≤ j.val` for all `i, j ∈ α.support` with `i < j`. -/
theorem isTSpreadExp_iff_of_one_le {n t : ℕ} (ht : 1 ≤ t) {α : Fin n →₀ ℕ} :
    α.IsTSpreadExp t ↔ (∀ i : Fin n, α i ≤ 1) ∧
      ∀ i ∈ α.support, ∀ j ∈ α.support, i < j → i.val + t ≤ j.val := by
  constructor
  · rintro ⟨idx, hidx, heq⟩; rw [← heq]
    have hstrict : StrictMono idx := hidx.strictMono ht
    refine ⟨fun i ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · rw [tupleToExp_apply]
      exact Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
        hstrict.injective ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
    · obtain ⟨k₁, rfl⟩ := mem_support_tupleToExp_iff.mp hi
      obtain ⟨k₂, rfl⟩ := mem_support_tupleToExp_iff.mp hj
      have hk : k₁ < k₂ := hstrict.lt_iff_lt.mp hij
      have hmul : t ≤ (k₂.val - k₁.val) * t := by
        simpa using Nat.mul_le_mul_right t (Nat.sub_pos_of_lt (Fin.lt_def.mp hk))
      exact le_trans (Nat.add_le_add_left hmul _) (hidx.add_mul_le (le_of_lt hk))
  · rintro ⟨hsqf, hgap⟩; rw [isTSpreadExp_iff_sortedTuple]
    let idx := sortedTuple α
    have hmono := monotone_sortedTuple α
    have hsum := tupleToExp_sortedTuple α
    refine ⟨hmono, fun j₁ j₂ hj ↦ ?_⟩
    have hj_ne : j₁ ≠ j₂ := fun h ↦ by subst h; omega
    have hval_ne : idx j₁ ≠ idx j₂ := fun heq ↦ by
      have hsub : ({j₁, j₂} : Finset (Fin α.degree)) ⊆
          Finset.univ.filter (fun k ↦ idx k = idx j₁) := fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_singleton.mp hk') ▸ heq.symm⟩
      have hcard : 2 ≤ α (idx j₁) := by
        rw [← hsum, tupleToExp_apply]
        simpa [Finset.card_pair hj_ne] using Finset.card_le_card hsub
      exact absurd (le_trans hcard (hsqf (idx j₁))) (by omega)
    exact hgap (idx j₁) (hsum ▸ mem_support_tupleToExp_iff.mpr ⟨j₁, rfl⟩)
      (idx j₂) (hsum ▸ mem_support_tupleToExp_iff.mpr ⟨j₂, rfl⟩)
      (lt_of_le_of_ne (hmono (Fin.le_def.mpr (by omega))) hval_ne)

/-- **Downward sub-exponent hereditary property.** If `β ≤ α` and `α.IsTSpreadExp t`, then
`β.IsTSpreadExp t`. -/
theorem IsTSpreadExp.of_le {n t : ℕ} {α β : Fin n →₀ ℕ}
    (hβα : β ≤ α) (hα : α.IsTSpreadExp t) : β.IsTSpreadExp t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact isTSpreadExp_zero β
  · rw [isTSpreadExp_iff_of_one_le ht] at hα ⊢
    exact ⟨fun i ↦ le_trans (hβα i) (hα.1 i), fun i hi j hj hij ↦
      hα.2 i (Finsupp.support_mono hβα hi) j (Finsupp.support_mono hβα hj) hij⟩

/-- Decreasing a monotone variable index in `tupleToExp w` via `single i 1 - single j 1` (`i < j`)
yields a monotone tuple `w'` dominated coordinatewise by `w`. -/
lemma le_of_tupleToExp_sub_single_add {d n : ℕ} {w w' : Fin d → Fin n} (hw : Monotone w)
    (hw' : Monotone w') {i j : Fin n} (hij : i < j) (hj : j ∈ (tupleToExp w).support)
    (heq : tupleToExp w' = tupleToExp w - Finsupp.single j 1 + Finsupp.single i 1) :
    ∀ k : Fin d, w' k ≤ w k := fun k ↦ by
  refine le_of_monotone_of_le_countLe hw' ?_
  have hcancel := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hj)
  have hcnt_le : countLe (w k) (tupleToExp w) ≤ countLe (w k) (tupleToExp w') := by
    conv_lhs => rw [← hcancel]
    rw [heq, map_add, map_add, countLe_single_one, countLe_single_one]
    refine Nat.add_le_add_left ?_ _
    by_cases hjw : j ≤ w k
    · rw [ite_eq_left hjw, ite_eq_left (le_of_lt (lt_of_lt_of_le hij hjw))]
    · rw [ite_eq_right hjw]; exact Nat.zero_le _
  exact le_trans (le_countLe_tupleToExp_of_monotone hw k) hcnt_le

end Finsupp

namespace Fin

/-- Every `t`-spread tuple `idx` gives a `t`-spread exponent `Finsupp.tupleToExp idx`. -/
theorem IsTSpreadTuple.isTSpreadExp_tupleToExp {d n t : ℕ} {idx : Fin d → Fin n}
    (h : IsTSpreadTuple t idx) : (Finsupp.tupleToExp idx).IsTSpreadExp t :=
  (Finsupp.isTSpreadExp_tupleToExp h.monotone).mpr h

end Fin

/-! ### 3. Tuple monomials and `t`-spread monomials -/

namespace MvPolynomial

section TupleMonomial
variable {d n : ℕ}

/-- Monic monomial `∏ j : Fin d, X (idx j)` in `MvPolynomial (Fin n) R` of `idx : Fin d → Fin n`. -/
noncomputable def tupleMonomial (R : Type*) [CommSemiring R] (idx : Fin d → Fin n) :
    MvPolynomial (Fin n) R := ∏ j : Fin d, X (idx j)

lemma tupleMonomial_def (R : Type*) [CommSemiring R] (idx : Fin d → Fin n) :
    tupleMonomial R idx = ∏ j : Fin d, X (idx j) := rfl

/-- `tupleMonomial R idx` coincides with `monomial (Finsupp.tupleToExp idx) 1`. -/
@[simp, grind =] theorem tupleMonomial_eq_monomial (R : Type*) [CommSemiring R]
    (idx : Fin d → Fin n) : tupleMonomial R idx = monomial (Finsupp.tupleToExp idx) 1 := by
  rw [tupleMonomial_def, Finsupp.tupleToExp_def]
  have hprod : ∀ s : Finset (Fin d), ∏ j ∈ s, (X (idx j) : MvPolynomial (Fin n) R) =
      monomial (∑ j ∈ s, Finsupp.single (idx j) 1) 1 := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, one_def]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, X, monomial_mul_monomial, mul_one]
  exact hprod Finset.univ

/-- Over `[Nontrivial R]`, monic monomials `monomial α 1` and `monomial β 1` are equal iff
`α = β`. -/
lemma monomial_one_eq_iff {σ R : Type*} [CommSemiring R] [Nontrivial R] {α β : σ →₀ ℕ} :
    monomial α (1 : R) = monomial β (1 : R) ↔ α = β :=
  (monomial_left_injective one_ne_zero).eq_iff

/-- **Injectivity of `tupleMonomial` on monotone tuples.** Over `[Nontrivial R]`, monotone tuples
`idx₁, idx₂ : Fin d → Fin n` yield equal monomials iff `idx₁ = idx₂`. -/
theorem tupleMonomial_eq_iff_of_monotone {R : Type*} [CommSemiring R] [Nontrivial R]
    {idx₁ idx₂ : Fin d → Fin n} (h₁ : Monotone idx₁) (h₂ : Monotone idx₂) :
    tupleMonomial R idx₁ = tupleMonomial R idx₂ ↔ idx₁ = idx₂ := by
  rw [tupleMonomial_eq_monomial, tupleMonomial_eq_monomial, monomial_one_eq_iff,
    Finsupp.tupleToExp_eq_iff_of_monotone h₁ h₂]

end TupleMonomial

section IsTSpreadMonomial
variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- `u` is a (monic) `t`-spread monomial if `u = monomial α 1` for a `t`-spread `α`. -/
def IsTSpreadMonomial (t : ℕ) (u : MvPolynomial (Fin n) R) : Prop :=
  ∃ α : Fin n →₀ ℕ, α.IsTSpreadExp t ∧ u = monomial α 1

lemma isTSpreadMonomial_def (t : ℕ) (u : MvPolynomial (Fin n) R) :
    IsTSpreadMonomial t u = (∃ α : Fin n →₀ ℕ, α.IsTSpreadExp t ∧ u = monomial α 1) := rfl

@[grind =] lemma isTSpreadMonomial_iff {t : ℕ} {u : MvPolynomial (Fin n) R} :
    IsTSpreadMonomial t u ↔ ∃ α : Fin n →₀ ℕ, α.IsTSpreadExp t ∧ u = monomial α 1 := Iff.rfl

@[simp] theorem isTSpreadMonomial_X (t : ℕ) (i : Fin n) :
    IsTSpreadMonomial t (X i : MvPolynomial (Fin n) R) :=
  ⟨Finsupp.single i 1, Finsupp.isTSpreadExp_single_one i t, rfl⟩

@[simp] theorem isTSpreadMonomial_one (t : ℕ) :
    IsTSpreadMonomial t (1 : MvPolynomial (Fin n) R) :=
  ⟨0, Finsupp.isTSpreadExp_zero_right t, one_def⟩

@[simp, grind =] theorem isTSpreadMonomial_monomial_one [Nontrivial R] {t : ℕ} {α : Fin n →₀ ℕ} :
    IsTSpreadMonomial t (monomial α (1 : R)) ↔ α.IsTSpreadExp t :=
  ⟨fun ⟨_, hβ, heq⟩ ↦ (monomial_one_eq_iff.mp heq) ▸ hβ, fun hα ↦ ⟨α, hα, rfl⟩⟩

/-- Over `[Nontrivial R]`, for monotone `idx`, `tupleMonomial R idx` is `t`-spread iff `idx` is. -/
@[grind =] theorem isTSpreadMonomial_tupleMonomial [Nontrivial R] {d t : ℕ} {idx : Fin d → Fin n}
    (h : Monotone idx) : IsTSpreadMonomial t (tupleMonomial R idx) ↔ Fin.IsTSpreadTuple t idx := by
  rw [tupleMonomial_eq_monomial, isTSpreadMonomial_monomial_one, Finsupp.isTSpreadExp_tupleToExp h]

end IsTSpreadMonomial

/-! ### 4. `t`-spread ideals and `t`-spread strongly stable ideals -/

section TSpreadIdeals
variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- `I` is a `t`-spread ideal if `I` is a monomial ideal whose minimal monomial basis exponents
`minimalMonomialExponents I` are all `t`-spread. -/
def IsTSpreadIdeal (t : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) : Prop :=
  IsMonomialIdeal I ∧ ∀ α ∈ minimalMonomialExponents I, α.IsTSpreadExp t

lemma isTSpreadIdeal_def (t : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) :
    IsTSpreadIdeal t I =
      (IsMonomialIdeal I ∧ ∀ α ∈ minimalMonomialExponents I, α.IsTSpreadExp t) := rfl

@[grind =] lemma isTSpreadIdeal_iff {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)} :
    IsTSpreadIdeal t I ↔
      IsMonomialIdeal I ∧ ∀ α ∈ minimalMonomialExponents I, α.IsTSpreadExp t := Iff.rfl

/-- Every `t`-spread ideal is a monomial ideal. -/
theorem IsTSpreadIdeal.isMonomialIdeal {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsTSpreadIdeal t I) : IsMonomialIdeal I := hI.1

/-- **Generator characterization of `t`-spread ideals.** `I` is `t`-spread iff `I` is spanned by
monic monomials of a set of `t`-spread exponents. -/
theorem isTSpreadIdeal_iff_exists_span {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)} :
    IsTSpreadIdeal t I ↔ ∃ S : Set (Fin n →₀ ℕ),
      (∀ α ∈ S, α.IsTSpreadExp t) ∧ I = Ideal.span ((fun α ↦ monomial α (1 : R)) '' S) := by
  refine ⟨fun hI ↦ ⟨minimalMonomialExponents I, hI.2, hI.1.eq_span_minimalMonomialExponents⟩, ?_⟩
  rintro ⟨S, hS, hspan⟩; refine ⟨hspan ▸ isMonomialIdeal_span_monomial_image S, fun α hα ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · have h0 : (0 : Fin n →₀ ℕ) ∈ monomialUpperSet I :=
      mem_monomialUpperSet_iff.mpr (Subsingleton.elim (monomial 0 (1 : R)) 0 ▸ I.zero_mem)
    exact (hα.eq_of_le h0 zero_le) ▸ Finsupp.isTSpreadExp_zero_right t
  · exact hS α (IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan hα)

/-- Any ideal spanned by monic monomials of `t`-spread exponents is a `t`-spread ideal. -/
theorem isTSpreadIdeal_span_monomial_image {t : ℕ} {S : Set (Fin n →₀ ℕ)}
    (hS : ∀ α ∈ S, α.IsTSpreadExp t) :
    IsTSpreadIdeal t (Ideal.span ((fun α ↦ monomial α (1 : R)) '' S)) :=
  isTSpreadIdeal_iff_exists_span.mpr ⟨S, hS, rfl⟩

/-- `I` is `0`-spread iff `I` is a monomial ideal. -/
@[simp, grind =] theorem isTSpreadIdeal_zero_iff {I : Ideal (MvPolynomial (Fin n) R)} :
    IsTSpreadIdeal 0 I ↔ IsMonomialIdeal I :=
  ⟨IsTSpreadIdeal.isMonomialIdeal, fun h ↦ ⟨h, fun α _ ↦ Finsupp.isTSpreadExp_zero α⟩⟩

/-- Decreasing the spread parameter preserves `MvPolynomial.IsTSpreadIdeal`. -/
theorem IsTSpreadIdeal.anti_left {t₁ t₂ : ℕ} {I : Ideal (MvPolynomial (Fin n) R)}
    (ht : t₁ ≤ t₂) (hI : IsTSpreadIdeal t₂ I) : IsTSpreadIdeal t₁ I :=
  ⟨hI.1, fun α hα ↦ (hI.2 α hα).anti_left ht⟩

/-- For `1 ≤ t`, every `t`-spread ideal is a squarefree monomial ideal. -/
theorem IsTSpreadIdeal.isSquarefreeMonomialIdeal {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsTSpreadIdeal t I) (ht : 1 ≤ t) : IsSquarefreeMonomialIdeal I := by
  rw [isSquarefreeMonomialIdeal_iff]; refine ⟨Finsupp.support '' minimalMonomialExponents I, ?_⟩
  conv_lhs => rw [hI.1.eq_span_minimalMonomialExponents]
  rw [Set.image_image]; congr 1; ext p; simp only [Set.mem_image]
  refine exists_congr fun α ↦ and_congr_right fun hα ↦ ?_
  have hsqf := ((Finsupp.isTSpreadExp_iff_of_one_le ht).mp (hI.2 α hα)).1
  have hrad : exponentRadical α = α := Finsupp.ext fun i ↦ by simp [min_eq_left (hsqf i)]
  rw [← monomial_exponentRadical_eq_squarefreeMonomial, hrad]

@[simp] theorem isTSpreadIdeal_bot (t : ℕ) :
    IsTSpreadIdeal t (⊥ : Ideal (MvPolynomial (Fin n) R)) :=
  isTSpreadIdeal_iff_exists_span.mpr ⟨∅, by simp, by simp⟩

@[simp] theorem isTSpreadIdeal_top (t : ℕ) :
    IsTSpreadIdeal t (⊤ : Ideal (MvPolynomial (Fin n) R)) :=
  isTSpreadIdeal_iff_exists_span.mpr ⟨{0}, by simp,
    by rw [Set.image_singleton, ← one_def, Ideal.span_singleton_one]⟩

/-- Binary sums of `t`-spread ideals are `t`-spread ideals. -/
theorem IsTSpreadIdeal.sup {t : ℕ} {I J : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsTSpreadIdeal t I) (hJ : IsTSpreadIdeal t J) : IsTSpreadIdeal t (I ⊔ J) := by
  obtain ⟨S₁, hS₁, rfl⟩ := isTSpreadIdeal_iff_exists_span.mp hI
  obtain ⟨S₂, hS₂, rfl⟩ := isTSpreadIdeal_iff_exists_span.mp hJ
  rw [← Ideal.span_union, ← Set.image_union]
  exact isTSpreadIdeal_span_monomial_image fun α hα ↦ hα.elim (hS₁ α) (hS₂ α)

/-- `I` is `t`-spread strongly stable if `I` is `t`-spread and closed under `t`-spread Borel
exchanges `i < j` (`j ∈ α.support`) on minimal generators `α ∈ minimalMonomialExponents I`. -/
def IsTSpreadStronglyStable (t : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) : Prop :=
  IsTSpreadIdeal t I ∧ ∀ α ∈ minimalMonomialExponents I, ∀ i j : Fin n, i < j → j ∈ α.support →
    (α - Finsupp.single j 1 + Finsupp.single i 1).IsTSpreadExp t →
    monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I

lemma isTSpreadStronglyStable_def (t : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) :
    IsTSpreadStronglyStable t I = (IsTSpreadIdeal t I ∧ ∀ α ∈ minimalMonomialExponents I,
      ∀ i j : Fin n, i < j → j ∈ α.support →
        (α - Finsupp.single j 1 + Finsupp.single i 1).IsTSpreadExp t →
        monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I) := rfl

@[grind =] lemma isTSpreadStronglyStable_iff {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)} :
    IsTSpreadStronglyStable t I ↔ IsTSpreadIdeal t I ∧ ∀ α ∈ minimalMonomialExponents I,
      ∀ i j : Fin n, i < j → j ∈ α.support →
        (α - Finsupp.single j 1 + Finsupp.single i 1).IsTSpreadExp t →
        monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I := Iff.rfl

/-- Every `t`-spread strongly stable ideal is a `t`-spread ideal. -/
theorem IsTSpreadStronglyStable.isTSpreadIdeal {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsTSpreadStronglyStable t I) : IsTSpreadIdeal t I := hI.1

/-- Every `t`-spread strongly stable ideal is a monomial ideal. -/
theorem IsTSpreadStronglyStable.isMonomialIdeal {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsTSpreadStronglyStable t I) : IsMonomialIdeal I := hI.1.1

@[simp] theorem isTSpreadStronglyStable_top (t : ℕ) :
    IsTSpreadStronglyStable t (⊤ : Ideal (MvPolynomial (Fin n) R)) :=
  ⟨isTSpreadIdeal_top t, fun _ _ _ _ _ _ _ ↦ Submodule.mem_top⟩

@[simp] theorem isTSpreadStronglyStable_bot (t : ℕ) :
    IsTSpreadStronglyStable t (⊥ : Ideal (MvPolynomial (Fin n) R)) := by
  refine ⟨isTSpreadIdeal_bot t, fun α hα _ _ _ _ _ ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim (monomial _ (1 : R)) 0 ▸ Submodule.zero_mem ⊥
  · have hmem : α ∈ monomialUpperSet (⊥ : Ideal (MvPolynomial (Fin n) R)) := hα.prop
    rw [monomialUpperSet_bot] at hmem; exact False.elim hmem

/-- **All-members Borel exchange upgrade.** In a `t`-spread strongly stable ideal `I`, for *any*
`monomial α 1 ∈ I` and `i < j`, if `α - single j 1 + single i 1` is `t`-spread, then
`monomial (α - single j 1 + single i 1) 1 ∈ I`. -/
theorem IsTSpreadStronglyStable.monomial_sub_single_add_mem {t : ℕ}
    {I : Ideal (MvPolynomial (Fin n) R)} (hI : IsTSpreadStronglyStable t I)
    {α : Fin n →₀ ℕ} (hα : monomial α (1 : R) ∈ I) {i j : Fin n} (hij : i < j)
    (hβ : (α - Finsupp.single j 1 + Finsupp.single i 1).IsTSpreadExp t) :
    monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I := by
  obtain ⟨γ, hγ_min, hγα⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hα)
  by_cases hjγ : j ∈ γ.support
  · have hle : γ - Finsupp.single j 1 + Finsupp.single i 1 ≤
        α - Finsupp.single j 1 + Finsupp.single i 1 := fun x ↦
      Nat.add_le_add_right (Nat.sub_le_sub_right (hγα x) _) _
    exact monomial_one_mem_of_le hle (hI.2 γ hγ_min i j hij hjγ (hβ.of_le hle))
  · have hγj : γ j = 0 := Finsupp.notMem_support_iff.mp hjγ
    have hle : γ ≤ α - Finsupp.single j 1 + Finsupp.single i 1 := fun x ↦ by
      simp only [add_apply, Finsupp.tsub_apply]
      by_cases hxj : x = j
      · subst hxj; omega
      · rw [Finsupp.single_eq_of_ne hxj]; exact le_trans (hγα x) (Nat.le_add_right _ _)
    exact monomial_one_mem_of_le hle hγ_min.prop

/-- Equivalence between `IsTSpreadStronglyStable` and Borel exchange closure on all `t`-spread
monomials in `I`. -/
theorem isTSpreadStronglyStable_iff_forall_mem {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)} :
    IsTSpreadStronglyStable t I ↔ IsTSpreadIdeal t I ∧
      ∀ α : Fin n →₀ ℕ, α.IsTSpreadExp t → monomial α (1 : R) ∈ I →
        ∀ i j : Fin n, i < j → j ∈ α.support →
          (α - Finsupp.single j 1 + Finsupp.single i 1).IsTSpreadExp t →
          monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I :=
  ⟨fun hI ↦ ⟨hI.1, fun _ _ hα _ _ hij _ hβ ↦ hI.monomial_sub_single_add_mem hα hij hβ⟩,
    fun ⟨hI_sp, hall⟩ ↦ ⟨hI_sp, fun α hα i j hij hj hβ ↦
      hall α (hI_sp.2 α hα) hα.prop i j hij hj hβ⟩⟩

end TSpreadIdeals

end MvPolynomial
