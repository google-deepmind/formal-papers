module

public import PaperLib.Optimization.Submodular.CorrelationGap.Basic

/-!
# Correlation Gap, Pairwise Independent Correlation Gap, and Sharp Low-Dimensional Bounds

This module develops the extremal ratio theory comparing `concaveClosure` against `multilinearExt`
and `pairwiseIndepExt` for nonnegative monotone submodular set functions on finite ground sets:

* **Correlation gap ratios and conjecture predicates**: `correlationGap`,
  `pairwiseIndepCorrelationGap`, `PairwiseIndepCorrelationGapBoundAt`, and the $4/3$ predicates
  `PairwiseIndepCorrelationGapConjectureAt` (open at $n = 4$) and
  `PairwiseIndepCorrelationGapConjecture`.
* **Equivalences, invariance, and monotonicity**: `1 ≤ c` necessity, division-free equivalences
  `pairwiseIndepCorrelationGapBoundAt_iff_forall_mul` and
  `pairwiseIndepCorrelationGapBoundAt_iff_mul`, universe-polymorphic `Fintype` transfer
  `pairwiseIndepCorrelationGapBoundAt_iff_forall_fintype`, and downward dimension monotonicity
  `PairwiseIndepCorrelationGapBoundAt.mono`.
* **Sharp bounds for $n \le 3$**: unitary gap on `[Subsingleton E]` ($n \in \{0, 1\}$), the sharp
  Chekuri–Vondrák–Zenklusen $4/3$ bound for $n = 2$ (`min_one_add_le_four_thirds_or`,
  `pairwiseIndepCorrelationGapConjectureAt_two`, sharpness on `orFnFinTwo` at `halfVecFinTwo`), and
  the sharp Ramachandra–Natarajan $4/3$ bound for $n = 3$ via segment parameterization of
  `pairwiseIndepDistSet x` (`pairwiseDistFinThree`, `pairwiseLowerFinThree`,
  `pairwiseUpperFinThree`) and eight-generator conical decompositions (`submodGenFinThree`,
  `thirdOrderDiffFinThree`, `pairwiseIndepCorrelationGapConjectureAt_three`).

## Main declarations

* `PaperLib.Optimization.correlationGap`, `PaperLib.Optimization.pairwiseIndepCorrelationGap`,
  `PaperLib.Optimization.PairwiseIndepCorrelationGapBoundAt`,
  `PaperLib.Optimization.PairwiseIndepCorrelationGapConjectureAt`,
  `PaperLib.Optimization.PairwiseIndepCorrelationGapConjecture`
* `PaperLib.Optimization.one_le_of_pairwiseIndepCorrelationGapBoundAt`,
  `PaperLib.Optimization.pairwiseIndepCorrelationGapBoundAt_iff_forall_mul`,
  `PaperLib.Optimization.pairwiseIndepCorrelationGapBoundAt_iff_mul`,
  `PaperLib.Optimization.pairwiseIndepCorrelationGapBoundAt_iff_forall_fintype`,
  `PaperLib.Optimization.PairwiseIndepCorrelationGapBoundAt.mono`
* `PaperLib.Optimization.pairwiseIndepDistSet_eq_marginalDistSet_of_subsingleton`,
  `PaperLib.Optimization.pairwiseIndepExt_eq_concaveClosure_of_subsingleton`,
  `PaperLib.Optimization.pairwiseIndepCorrelationGapBoundAt_zero`,
  `PaperLib.Optimization.pairwiseIndepCorrelationGapBoundAt_one`
* `PaperLib.Optimization.min_one_add_le_four_thirds_or`,
  `PaperLib.Optimization.pairwiseIndepCorrelationGapConjectureAt_two`,
  `PaperLib.Optimization.orFnFinTwo`, `PaperLib.Optimization.halfVecFinTwo`,
  `PaperLib.Optimization.not_pairwiseIndepCorrelationGapBoundAt_two_of_lt`
* `PaperLib.Optimization.pairwiseDistFinThree`,
  `PaperLib.Optimization.mem_pairwiseIndepDistSet_fin_three_iff`,
  `PaperLib.Optimization.thirdOrderDiffFinThree`, `PaperLib.Optimization.submodGenFinThree`,
  `PaperLib.Optimization.pairwiseIndepCorrelationGapConjectureAt_three`,
  `PaperLib.Optimization.not_pairwiseIndepCorrelationGapBoundAt_three_of_lt`

## References

* Arjun Ramachandra, Karthik Natarajan, *Counterexample to a conjecture on the pairwise
  independent correlation gap using AI*, arXiv:2606.19663 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Optimization

/-! ### Correlation gap ratios and pairwise independent correlation gap bounds -/

section GapDefs
variable {E : Type*} [Fintype E]

/-- The **independent correlation gap** $f^+(x) / F(x)$ comparing `concaveClosure f x` against
`multilinearExt f x`. -/
noncomputable def correlationGap (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  concaveClosure f x / multilinearExt f x

/-- Definitional formula for `PaperLib.Optimization.correlationGap`. -/
theorem correlationGap_def (f : Finset E → ℝ) (x : E → ℝ) :
    correlationGap f x = concaveClosure f x / multilinearExt f x := by rfl

/-- Whenever $x \in [0, 1]^E$ and `0 < multilinearExt f x`, `1 ≤ correlationGap f x`. -/
theorem one_le_correlationGap {f : Finset E → ℝ} {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1)
    (hpos : 0 < multilinearExt f x) : 1 ≤ correlationGap f x := by
  rw [correlationGap_def, one_le_div hpos]
  exact (multilinearExt_le_pairwiseIndepExt f hx).trans (pairwiseIndepExt_le_concaveClosure f hx)

/-- The **pairwise independent correlation gap** $f^+(x) / f^{\mathrm{pw}}(x)$ comparing
`concaveClosure f x` against `pairwiseIndepExt f x`. -/
noncomputable def pairwiseIndepCorrelationGap (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  concaveClosure f x / pairwiseIndepExt f x

/-- Definitional formula for `PaperLib.Optimization.pairwiseIndepCorrelationGap`. -/
theorem pairwiseIndepCorrelationGap_def (f : Finset E → ℝ) (x : E → ℝ) :
    pairwiseIndepCorrelationGap f x = concaveClosure f x / pairwiseIndepExt f x := by rfl

/-- Whenever $x \in [0, 1]^E$ and `0 < pairwiseIndepExt f x`,
`1 ≤ pairwiseIndepCorrelationGap f x`. -/
theorem one_le_pairwiseIndepCorrelationGap {f : Finset E → ℝ} {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hpos : 0 < pairwiseIndepExt f x) :
    1 ≤ pairwiseIndepCorrelationGap f x := by
  rw [pairwiseIndepCorrelationGap_def, one_le_div hpos]
  exact pairwiseIndepExt_le_concaveClosure f hx

/-- For $x \in [0, 1]^E$, nonnegative $f$, and `0 < multilinearExt f x`, the pairwise independent
correlation gap is at most the independent correlation gap. -/
theorem pairwiseIndepCorrelationGap_le_correlationGap {f : Finset E → ℝ} {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hf : ∀ S, 0 ≤ f S) (hpos : 0 < multilinearExt f x) :
    pairwiseIndepCorrelationGap f x ≤ correlationGap f x := by
  rw [pairwiseIndepCorrelationGap_def, correlationGap_def]
  exact div_le_div_of_nonneg_left (concaveClosure_nonneg hf hx) hpos
    (multilinearExt_le_pairwiseIndepExt f hx)

end GapDefs

section ConjectureDefs

/-- Dimension-$n$ pairwise independent correlation gap bound with constant $c$: every nonnegative
monotone submodular set function $f : \mathrm{Finset}\,(\mathrm{Fin}\,n) \to \mathbb{R}$ and
marginal vector $x \in [0, 1]^n$ with `0 < pairwiseIndepExt f x` satisfy
`pairwiseIndepCorrelationGap f x ≤ c`. -/
def PairwiseIndepCorrelationGapBoundAt (n : ℕ) (c : ℝ) : Prop :=
  ∀ (f : Finset (Fin n) → ℝ), (∀ S, 0 ≤ f S) → Monotone f → TauCeti.IsSubmodular f →
    ∀ (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc 0 1) → 0 < pairwiseIndepExt f x →
      pairwiseIndepCorrelationGap f x ≤ c

/-- Definitional formula for `PaperLib.Optimization.PairwiseIndepCorrelationGapBoundAt`. -/
theorem pairwiseIndepCorrelationGapBoundAt_def (n : ℕ) (c : ℝ) :
    PairwiseIndepCorrelationGapBoundAt n c =
      (∀ (f : Finset (Fin n) → ℝ), (∀ S, 0 ≤ f S) → Monotone f → TauCeti.IsSubmodular f →
        ∀ (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc 0 1) → 0 < pairwiseIndepExt f x →
          pairwiseIndepCorrelationGap f x ≤ c) := by rfl

/-- Logical characterization of `PaperLib.Optimization.PairwiseIndepCorrelationGapBoundAt`. -/
@[grind =]
theorem pairwiseIndepCorrelationGapBoundAt_iff {n : ℕ} {c : ℝ} :
    PairwiseIndepCorrelationGapBoundAt n c ↔
      ∀ (f : Finset (Fin n) → ℝ), (∀ S, 0 ≤ f S) → Monotone f → TauCeti.IsSubmodular f →
        ∀ (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc 0 1) → 0 < pairwiseIndepExt f x →
          pairwiseIndepCorrelationGap f x ≤ c := by rfl

/-- The Ramachandra–Natarajan dimension-$n$ pairwise independent correlation gap $4/3$ bound
predicate `PairwiseIndepCorrelationGapBoundAt n (4 / 3)` (proved for $n \le 3$, open at the
critical dimension $n = 4$, and refuted for $n \ge 5$). -/
def PairwiseIndepCorrelationGapConjectureAt (n : ℕ) : Prop :=
  PairwiseIndepCorrelationGapBoundAt n (4 / 3)

/-- Definitional formula for `PaperLib.Optimization.PairwiseIndepCorrelationGapConjectureAt`. -/
theorem pairwiseIndepCorrelationGapConjectureAt_def (n : ℕ) :
    PairwiseIndepCorrelationGapConjectureAt n =
      PairwiseIndepCorrelationGapBoundAt n (4 / 3) := by rfl

/-- Logical characterization of `PaperLib.Optimization.PairwiseIndepCorrelationGapConjectureAt`. -/
@[simp, grind =]
theorem pairwiseIndepCorrelationGapConjectureAt_iff {n : ℕ} :
    PairwiseIndepCorrelationGapConjectureAt n ↔
      PairwiseIndepCorrelationGapBoundAt n (4 / 3) := by rfl

/-- Global across-dimension predicate asserting `PairwiseIndepCorrelationGapConjectureAt n` for all
$n \in \mathbb{N}$. -/
def PairwiseIndepCorrelationGapConjecture : Prop :=
  ∀ n : ℕ, PairwiseIndepCorrelationGapConjectureAt n

/-- Definitional formula for `PaperLib.Optimization.PairwiseIndepCorrelationGapConjecture`. -/
theorem pairwiseIndepCorrelationGapConjecture_def :
    PairwiseIndepCorrelationGapConjecture =
      ∀ n : ℕ, PairwiseIndepCorrelationGapConjectureAt n := by rfl

/-- Logical characterization of `PaperLib.Optimization.PairwiseIndepCorrelationGapConjecture`. -/
@[grind =]
theorem pairwiseIndepCorrelationGapConjecture_iff :
    PairwiseIndepCorrelationGapConjecture ↔
      ∀ n : ℕ, PairwiseIndepCorrelationGapConjectureAt n := by rfl

end ConjectureDefs

/-! ### Division-free equivalence, ground-set invariance, and dimension monotonicity -/

section EquivalenceAndMonotonicity

/-- Any valid pairwise independent correlation gap bound constant $c$ in dimension $n$ satisfies
$1 \le c$. -/
theorem one_le_of_pairwiseIndepCorrelationGapBoundAt {n : ℕ} {c : ℝ}
    (h : PairwiseIndepCorrelationGapBoundAt n c) : 1 ≤ c := by
  have hx : ∀ i : Fin n, (0 : Fin n → ℝ) i ∈ Set.Icc 0 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hpw : pairwiseIndepExt (fun _ : Finset (Fin n) ↦ (1 : ℝ)) 0 = 1 :=
    pairwiseIndepExt_const 1 hx
  have hcc : concaveClosure (fun _ : Finset (Fin n) ↦ (1 : ℝ)) 0 = 1 :=
    concaveClosure_const 1 hx
  have hpos : 0 < pairwiseIndepExt (fun _ : Finset (Fin n) ↦ (1 : ℝ)) 0 := by
    rw [hpw]; exact zero_lt_one
  have hbound := h (fun _ ↦ 1) (fun _ ↦ zero_le_one) monotone_const
    (TauCeti.isSubmodular_const 1) 0 hx hpos
  rwa [pairwiseIndepCorrelationGap_def, hcc, hpw, div_one] at hbound

/-- Division-free equivalence: for every $c \in \mathbb{R}$,
`PairwiseIndepCorrelationGapBoundAt n c` holds if and only if
`concaveClosure f x ≤ c * pairwiseIndepExt f x` for all nonnegative monotone submodular $f$ on
`Fin n` and all $x \in [0, 1]^n$. -/
theorem pairwiseIndepCorrelationGapBoundAt_iff_forall_mul {n : ℕ} {c : ℝ} :
    PairwiseIndepCorrelationGapBoundAt n c ↔
      ∀ (f : Finset (Fin n) → ℝ), (∀ S, 0 ≤ f S) → Monotone f → TauCeti.IsSubmodular f →
        ∀ (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc 0 1) →
          concaveClosure f x ≤ c * pairwiseIndepExt f x := by
  rw [pairwiseIndepCorrelationGapBoundAt_def]
  refine ⟨fun h f hf_nn hf_mono hf_sub x hx ↦ ?_, fun h f hf_nn hf_mono hf_sub x hx hpos ↦ ?_⟩
  · rcases (pairwiseIndepExt_nonneg hf_nn hx).eq_or_lt with hzero | hpos
    · have hpw0 : pairwiseIndepExt f x = 0 := hzero.symm
      rw [(concaveClosure_eq_zero_iff_pairwiseIndepExt_eq_zero hf_nn hf_mono hf_sub hx).mpr hpw0,
        hpw0, mul_zero]
    · have hgap := h f hf_nn hf_mono hf_sub x hx hpos
      rwa [pairwiseIndepCorrelationGap_def, div_le_iff₀ hpos] at hgap
  · rw [pairwiseIndepCorrelationGap_def, div_le_iff₀ hpos]
    exact h f hf_nn hf_mono hf_sub x hx

/-- Multiplicative characterization of `PairwiseIndepCorrelationGapBoundAt n c` recording $1 \le c$
explicitly alongside `concaveClosure f x ≤ c * pairwiseIndepExt f x`. -/
theorem pairwiseIndepCorrelationGapBoundAt_iff_mul {n : ℕ} {c : ℝ} :
    PairwiseIndepCorrelationGapBoundAt n c ↔
      1 ≤ c ∧ ∀ (f : Finset (Fin n) → ℝ), (∀ S, 0 ≤ f S) → Monotone f →
        TauCeti.IsSubmodular f → ∀ (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc 0 1) →
          concaveClosure f x ≤ c * pairwiseIndepExt f x :=
  ⟨fun h ↦ ⟨one_le_of_pairwiseIndepCorrelationGapBoundAt h,
      pairwiseIndepCorrelationGapBoundAt_iff_forall_mul.mp h⟩,
    fun ⟨_, hmul⟩ ↦ pairwiseIndepCorrelationGapBoundAt_iff_forall_mul.mpr hmul⟩

/-- Division-free characterization of `PairwiseIndepCorrelationGapConjectureAt n`. -/
theorem pairwiseIndepCorrelationGapConjectureAt_iff_mul {n : ℕ} :
    PairwiseIndepCorrelationGapConjectureAt n ↔
      ∀ (f : Finset (Fin n) → ℝ), (∀ S, 0 ≤ f S) → Monotone f → TauCeti.IsSubmodular f →
        ∀ (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc 0 1) →
          concaveClosure f x ≤ (4 / 3 : ℝ) * pairwiseIndepExt f x := by
  rw [pairwiseIndepCorrelationGapConjectureAt_def,
    pairwiseIndepCorrelationGapBoundAt_iff_forall_mul]

/-- Upward monotonicity of `PairwiseIndepCorrelationGapBoundAt n c` in the bound constant $c$. -/
theorem PairwiseIndepCorrelationGapBoundAt.of_le {n : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (h : PairwiseIndepCorrelationGapBoundAt n c₁) : PairwiseIndepCorrelationGapBoundAt n c₂ := by
  rw [pairwiseIndepCorrelationGapBoundAt_def] at h ⊢
  exact fun f hf_nn hf_mono hf_sub x hx hpos ↦ (h f hf_nn hf_mono hf_sub x hx hpos).trans hc

private lemma isSubmodular_map_embedding {E E' : Type*} [DecidableEq E] [DecidableEq E']
    (e : E ↪ E') {f : Finset E' → ℝ} (hf : TauCeti.IsSubmodular f) :
    TauCeti.IsSubmodular (fun S : Finset E ↦ f (S.map e)) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  change f ((A ∪ B).map e) + f ((A ∩ B).map e) ≤ f (A.map e) + f (B.map e)
  rw [Finset.map_union, Finset.map_inter]
  exact hf.apply (A.map e) (B.map e)

private lemma isSubmodular_preimage_embedding {E E' : Type*} [DecidableEq E] [DecidableEq E']
    (e : E ↪ E') {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) :
    TauCeti.IsSubmodular (fun S' : Finset E' ↦ f (S'.preimage e e.injective.injOn)) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hu : (A ∪ B).preimage e e.injective.injOn =
      A.preimage e e.injective.injOn ∪ B.preimage e e.injective.injOn := by
    ext i; simp only [Finset.mem_preimage, Finset.mem_union]
  have hi : (A ∩ B).preimage e e.injective.injOn =
      A.preimage e e.injective.injOn ∩ B.preimage e e.injective.injOn := by
    ext i; simp only [Finset.mem_preimage, Finset.mem_inter]
  change f ((A ∪ B).preimage e e.injective.injOn) + f ((A ∩ B).preimage e e.injective.injOn) ≤ _
  rw [hu, hi]
  exact hf.apply _ _

/-- Transfer of `PairwiseIndepCorrelationGapBoundAt n c` in division-free form to any finite ground
set $E$ of cardinality $n$. -/
theorem PairwiseIndepCorrelationGapBoundAt.concaveClosure_le_mul_of_card_eq {E : Type*}
    [Fintype E] [DecidableEq E] {n : ℕ} {c : ℝ} (h : PairwiseIndepCorrelationGapBoundAt n c)
    (hcard : Fintype.card E = n) {f : Finset E → ℝ} (hf_nn : ∀ S, 0 ≤ f S)
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    concaveClosure f x ≤ c * pairwiseIndepExt f x := by
  let e : Fin n ≃ E := (Fintype.equivOfCardEq (by simp [hcard])).symm
  rw [← concaveClosure_comp_equiv e f x, ← pairwiseIndepExt_comp_equiv e f x]
  exact pairwiseIndepCorrelationGapBoundAt_iff_forall_mul.mp h
    (fun S ↦ f (S.map e.toEmbedding)) (fun _ ↦ hf_nn _)
    (fun _ _ hAB ↦ hf_mono (Finset.map_subset_map.mpr hAB))
    (isSubmodular_map_embedding e.toEmbedding hf_sub) (x ∘ e) (fun i ↦ hx (e i))

/-- Universe-polymorphic characterization of `PairwiseIndepCorrelationGapBoundAt n c` over all
finite ground sets `E : Type u` of cardinality $n$. -/
theorem pairwiseIndepCorrelationGapBoundAt_iff_forall_fintype.{u} {n : ℕ} {c : ℝ} :
    PairwiseIndepCorrelationGapBoundAt n c ↔
      ∀ (E : Type u) [Fintype E] [DecidableEq E], Fintype.card E = n →
        ∀ (f : Finset E → ℝ), (∀ S, 0 ≤ f S) → Monotone f → TauCeti.IsSubmodular f →
          ∀ (x : E → ℝ), (∀ i, x i ∈ Set.Icc 0 1) → 0 < pairwiseIndepExt f x →
            pairwiseIndepCorrelationGap f x ≤ c := by
  refine ⟨fun h E _ _ hcard f hf_nn hf_mono hf_sub x hx hpos ↦ ?_, fun hall ↦ ?_⟩
  · rw [pairwiseIndepCorrelationGap_def, div_le_iff₀ hpos]
    exact h.concaveClosure_le_mul_of_card_eq hcard hf_nn hf_mono hf_sub hx
  · rw [pairwiseIndepCorrelationGapBoundAt_def]
    intro f hf_nn hf_mono hf_sub x hx hpos
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have hpos' : 0 < pairwiseIndepExt (fun S ↦ f (S.map e.toEmbedding)) (x ∘ e) := by
      rwa [pairwiseIndepExt_comp_equiv e f x]
    have hle := hall (ULift.{u} (Fin n)) (by simp) (fun S ↦ f (S.map e.toEmbedding))
      (fun _ ↦ hf_nn _) (fun _ _ hAB ↦ hf_mono (Finset.map_subset_map.mpr hAB))
      (isSubmodular_map_embedding e.toEmbedding hf_sub) (x ∘ e) (fun i ↦ hx (e i)) hpos'
    rwa [pairwiseIndepCorrelationGap_def, concaveClosure_comp_equiv e f x,
      pairwiseIndepExt_comp_equiv e f x, ← pairwiseIndepCorrelationGap_def] at hle

private lemma extend_zero_mem_unit_Icc {E E' : Type*} (e : E ↪ E') {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (j : E') : Function.extend e x 0 j ∈ Set.Icc 0 1 := by
  classical
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj; rw [e.injective.extend_apply]; exact hx i
  · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply]; exact ⟨le_rfl, zero_le_one⟩

/-- Downward monotonicity in dimension: if `m ≤ n` and `PairwiseIndepCorrelationGapBoundAt n c`
holds, then `PairwiseIndepCorrelationGapBoundAt m c` also holds. -/
theorem PairwiseIndepCorrelationGapBoundAt.mono {m n : ℕ} {c : ℝ} (hmn : m ≤ n)
    (h : PairwiseIndepCorrelationGapBoundAt n c) : PairwiseIndepCorrelationGapBoundAt m c := by
  rw [pairwiseIndepCorrelationGapBoundAt_iff_forall_mul] at h ⊢
  intro f hf_nn hf_mono hf_sub x hx
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  rw [← concaveClosure_extend_zero emb f hx, ← pairwiseIndepExt_extend_zero emb f hx]
  exact h (fun S' ↦ f (S'.preimage emb emb.injective.injOn)) (fun _ ↦ hf_nn _)
    (fun _ _ hAB ↦ hf_mono fun _ hi ↦ Finset.mem_preimage.mpr (hAB (Finset.mem_preimage.mp hi)))
    (isSubmodular_preimage_embedding emb hf_sub) (Function.extend emb x 0)
    (extend_zero_mem_unit_Icc emb hx)

/-- Downward monotonicity in dimension for `PairwiseIndepCorrelationGapConjectureAt`: if `m ≤ n`
and `PairwiseIndepCorrelationGapConjectureAt n` holds, then
`PairwiseIndepCorrelationGapConjectureAt m` holds. -/
theorem PairwiseIndepCorrelationGapConjectureAt.mono {m n : ℕ} (hmn : m ≤ n)
    (h : PairwiseIndepCorrelationGapConjectureAt n) :
    PairwiseIndepCorrelationGapConjectureAt m := by
  rw [pairwiseIndepCorrelationGapConjectureAt_def] at h ⊢
  exact h.mono hmn

end EquivalenceAndMonotonicity

/-! ### Unitary correlation gap in dimensions zero and one -/

section SubsingletonGround

section AnySubsingleton
variable {E : Type*} [Fintype E] [Subsingleton E]

/-- On a subsingleton ground set $E$ (`|E| ≤ 1`), `pairwiseIndepDistSet x` coincides with
`marginalDistSet x` for every $x : E \to \mathbb{R}$. -/
theorem pairwiseIndepDistSet_eq_marginalDistSet_of_subsingleton (x : E → ℝ) :
    pairwiseIndepDistSet x = marginalDistSet x := by
  ext θ
  simp only [mem_pairwiseIndepDistSet_iff, and_iff_left_iff_imp]
  exact fun _ i j hij ↦ (hij (Subsingleton.elim i j)).elim

/-- On a subsingleton ground set $E$ (`|E| ≤ 1`), `marginalDistSet x` collapses to the singleton
`{indepProdDist x}` whenever $x \in [0, 1]^E$. -/
theorem marginalDistSet_eq_singleton_indepProdDist_of_subsingleton {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    marginalDistSet x = {indepProdDist x} := by
  classical
  ext θ
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ indepProdDist_mem_marginalDistSet hx⟩
  have hθ' := mem_marginalDistSet_iff.mp hθ
  have hne_eq : ∀ S : Finset E, S ≠ ∅ → θ S = indepProdDist x S := fun S hS ↦ by
    obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hS
    have hsingle : ∀ φ : Finset E → ℝ, marginalProb φ e = φ S := fun φ ↦ by
      rw [marginalProb_eq_sum_ite]
      have hite : ∀ T : Finset E, (if e ∈ T then φ T else 0) = if T = S then φ T else 0 := by
        intro T; congr 1; apply propext
        exact ⟨fun heT ↦ by ext y; rw [Subsingleton.elim y e]; simp [heT, he], fun hTS ↦ hTS ▸ he⟩
      simp_rw [hite]; simp
    rw [← hsingle θ, ← hsingle (indepProdDist x), hθ'.2 e, marginalProb_indepProdDist]
  have hs1 := hθ'.1.sum_eq_one
  have hs2 := (isProbDist_indepProdDist hx).sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at hs1 hs2
  have herase : ∑ T ∈ Finset.univ.erase (∅ : Finset E), θ T =
      ∑ T ∈ Finset.univ.erase (∅ : Finset E), indepProdDist x T :=
    Finset.sum_congr rfl fun T hT ↦ hne_eq T (Finset.ne_of_mem_erase hT)
  ext S
  by_cases hS : S = ∅
  · subst hS; linarith
  · exact hne_eq S hS

/-- On a subsingleton ground set $E$ (`|E| ≤ 1`), `pairwiseIndepDistSet x` collapses to the
singleton `{indepProdDist x}` whenever $x \in [0, 1]^E$. -/
theorem pairwiseIndepDistSet_eq_singleton_indepProdDist_of_subsingleton {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    pairwiseIndepDistSet x = {indepProdDist x} := by
  rw [pairwiseIndepDistSet_eq_marginalDistSet_of_subsingleton,
    marginalDistSet_eq_singleton_indepProdDist_of_subsingleton hx]

/-- On a subsingleton ground set $E$ (`|E| ≤ 1`), `pairwiseIndepExt f x = concaveClosure f x` for
all $f : \mathrm{Finset}\,E \to \mathbb{R}$ and $x : E \to \mathbb{R}$. -/
theorem pairwiseIndepExt_eq_concaveClosure_of_subsingleton (f : Finset E → ℝ) (x : E → ℝ) :
    pairwiseIndepExt f x = concaveClosure f x := by
  rw [pairwiseIndepExt_def, concaveClosure_def,
    pairwiseIndepDistSet_eq_marginalDistSet_of_subsingleton]

/-- On a subsingleton ground set $E$ (`|E| ≤ 1`), `multilinearExt f x = concaveClosure f x` for
all $f : \mathrm{Finset}\,E \to \mathbb{R}$ and $x \in [0, 1]^E$. -/
theorem multilinearExt_eq_concaveClosure_of_subsingleton (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    multilinearExt f x = concaveClosure f x := by
  rw [multilinearExt_def, concaveClosure_def,
    marginalDistSet_eq_singleton_indepProdDist_of_subsingleton hx, Set.image_singleton,
    csSup_singleton]

end AnySubsingleton

/-- In dimension $1$, the pairwise independent correlation gap is bounded by $1$. -/
theorem pairwiseIndepCorrelationGapBoundAt_one : PairwiseIndepCorrelationGapBoundAt 1 1 := by
  rw [pairwiseIndepCorrelationGapBoundAt_iff_forall_mul]
  intro f _ _ _ x _
  rw [one_mul, pairwiseIndepExt_eq_concaveClosure_of_subsingleton]

/-- In dimension $0$, the pairwise independent correlation gap is bounded by $1$. -/
theorem pairwiseIndepCorrelationGapBoundAt_zero : PairwiseIndepCorrelationGapBoundAt 0 1 :=
  pairwiseIndepCorrelationGapBoundAt_one.mono (Nat.zero_le 1)

/-- In dimension $0$, `PairwiseIndepCorrelationGapConjectureAt 0` holds. -/
theorem pairwiseIndepCorrelationGapConjectureAt_zero :
    PairwiseIndepCorrelationGapConjectureAt 0 := by
  rw [pairwiseIndepCorrelationGapConjectureAt_def]
  exact pairwiseIndepCorrelationGapBoundAt_zero.of_le (by norm_num)

/-- In dimension $1$, `PairwiseIndepCorrelationGapConjectureAt 1` holds. -/
theorem pairwiseIndepCorrelationGapConjectureAt_one :
    PairwiseIndepCorrelationGapConjectureAt 1 := by
  rw [pairwiseIndepCorrelationGapConjectureAt_def]
  exact pairwiseIndepCorrelationGapBoundAt_one.of_le (by norm_num)

end SubsingletonGround

/-! ### Shared expectation and indicator helpers for low-dimensional conical decompositions -/

section IndicatorHelpers

private def elemInd {E : Type*} [DecidableEq E] (i : E) (S : Finset E) : ℝ :=
  if i ∈ S then 1 else 0

private def pairOrInd {E : Type*} [DecidableEq E] (i j : E) (S : Finset E) : ℝ :=
  if i ∈ S ∨ j ∈ S then 1 else 0

private lemma setExpectation_elemInd {E : Type*} [Fintype E] [DecidableEq E] {x : E → ℝ}
    {θ : Finset E → ℝ} (hθ : θ ∈ marginalDistSet x) (i : E) :
    setExpectation (elemInd i) θ = x i := by
  have heq : setExpectation (elemInd i) θ = marginalProb θ i := by
    rw [setExpectation_def, marginalProb_eq_sum_ite]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [elemInd]; split_ifs <;> ring
  rw [heq, (mem_marginalDistSet_iff.mp hθ).2 i]

private lemma setExpectation_elemInd_le_four_thirds {E : Type*} [Fintype E] [DecidableEq E]
    {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) {θ θ' : Finset E → ℝ}
    (hθ : θ ∈ marginalDistSet x) (hθ' : θ' ∈ pairwiseIndepDistSet x) (i : E) :
    setExpectation (elemInd i) θ ≤ (4 / 3 : ℝ) * setExpectation (elemInd i) θ' := by
  rw [setExpectation_elemInd hθ i,
    setExpectation_elemInd (mem_pairwiseIndepDistSet_iff.mp hθ').1 i]
  linarith [(hx i).1]

private lemma setExpectation_pairAnd {E : Type*} [Fintype E] [DecidableEq E] {x : E → ℝ}
    {θ : Finset E → ℝ} (hθ : θ ∈ pairwiseIndepDistSet x) {i j : E} (hij : i ≠ j) :
    setExpectation (fun S ↦ if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) θ = x i * x j := by
  have heq : setExpectation (fun S ↦ if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) θ = pairProb θ i j := by
    rw [setExpectation_def, pairProb_eq_sum_ite]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [heq, (mem_pairwiseIndepDistSet_iff.mp hθ).2 i j hij]

/-- Key two-variable OR correlation gap inequality: for all $u, v \in [0, 1]$,
$\min(1, u + v) \le \frac{4}{3}(u + v - u v)$. -/
theorem min_one_add_le_four_thirds_or {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    min 1 (u + v) ≤ (4 / 3 : ℝ) * (u + v - u * v) := by
  rcases hu with ⟨hu0, hu1⟩
  rcases hv with ⟨hv0, hv1⟩
  by_cases huv : u + v ≤ 1
  · rw [min_eq_right huv]; nlinarith [sq_nonneg (u - v)]
  · rw [min_eq_left (le_of_not_ge huv)]; nlinarith [sq_nonneg ((1 - u) - (1 - v))]

private lemma setExpectation_pairOrInd_le_min {E : Type*} [Fintype E] [DecidableEq E] {x : E → ℝ}
    {θ : Finset E → ℝ} (hθ : θ ∈ marginalDistSet x) (i j : E) :
    setExpectation (pairOrInd i j) θ ≤ min 1 (x i + x j) := by
  have hθp := (mem_marginalDistSet_iff.mp hθ).1
  refine le_min (setExpectation_le_of_forall_le hθp fun _ ↦ ?_) ?_
  · dsimp only [pairOrInd]; split_ifs <;> norm_num
  · calc
      setExpectation (pairOrInd i j) θ
          ≤ setExpectation (fun S ↦ elemInd i S + elemInd j S) θ :=
            setExpectation_mono hθp.nonneg fun S ↦ by
              dsimp only [pairOrInd, elemInd]
              by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
      _ = x i + x j := by
            rw [setExpectation_add_left, setExpectation_elemInd hθ i, setExpectation_elemInd hθ j]

private lemma setExpectation_pairOrInd_eq_of_mem_pairwise {E : Type*} [Fintype E] [DecidableEq E]
    {x : E → ℝ} {θ : Finset E → ℝ} (hθ : θ ∈ pairwiseIndepDistSet x) {i j : E} (hij : i ≠ j) :
    setExpectation (pairOrInd i j) θ = x i + x j - x i * x j := by
  have hθm := (mem_pairwiseIndepDistSet_iff.mp hθ).1
  have hpt : (fun S : Finset E ↦ pairOrInd i j S + (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0)) =
      fun S ↦ elemInd i S + elemInd j S := by
    ext S; dsimp only [pairOrInd, elemInd]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  have hsum := congrArg (fun g ↦ setExpectation g θ) hpt
  rw [setExpectation_add_left, setExpectation_add_left, setExpectation_pairAnd hθ hij,
    setExpectation_elemInd hθm i, setExpectation_elemInd hθm j] at hsum
  linarith

private lemma setExpectation_pairOrInd_le_four_thirds {E : Type*} [Fintype E] [DecidableEq E]
    {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) {θ θ' : Finset E → ℝ}
    (hθ : θ ∈ marginalDistSet x) (hθ' : θ' ∈ pairwiseIndepDistSet x) {i j : E} (hij : i ≠ j) :
    setExpectation (pairOrInd i j) θ ≤ (4 / 3 : ℝ) * setExpectation (pairOrInd i j) θ' := by
  rw [setExpectation_pairOrInd_eq_of_mem_pairwise hθ' hij]
  exact (setExpectation_pairOrInd_le_min hθ i j).trans (min_one_add_le_four_thirds_or (hx i) (hx j))

private lemma setExpectation_le_of_conical {E : Type*} [Fintype E] {m : ℕ} {f : Finset E → ℝ}
    {c : Fin m → ℝ} {g : Fin m → Finset E → ℝ} {θ θ' : Finset E → ℝ}
    (hf : ∀ S, f S = ∑ k : Fin m, c k * g k S) (hc : ∀ k, 0 ≤ c k)
    (hg : ∀ k, setExpectation (g k) θ ≤ (4 / 3 : ℝ) * setExpectation (g k) θ') :
    setExpectation f θ ≤ (4 / 3 : ℝ) * setExpectation f θ' := by
  have hlin : ∀ φ : Finset E → ℝ,
      setExpectation f φ = ∑ k : Fin m, c k * setExpectation (g k) φ := fun φ ↦ by
    rw [funext hf]; simp only [setExpectation_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin θ, hlin θ', Finset.mul_sum]
  exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hg k) (hc k)).trans_eq
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma concaveClosure_add_const_left {E : Type*} [Fintype E] (c : ℝ) (f : Finset E → ℝ)
    {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    concaveClosure (fun S ↦ c + f S) x = c + concaveClosure f x := by
  obtain ⟨θ, hθ, _, heq⟩ := exists_mem_marginalDistSet_isGreatest f hx
  have hθp := (mem_marginalDistSet_iff.mp hθ).1
  rw [concaveClosure_eq_of_mem_of_forall_le hθ, setExpectation_add_left,
    setExpectation_const_of_isProbDist c hθp, heq]
  intro θ' hθ'
  have hθ'p := (mem_marginalDistSet_iff.mp hθ').1
  rw [setExpectation_add_left, setExpectation_const_of_isProbDist c hθ'p,
    setExpectation_add_left, setExpectation_const_of_isProbDist c hθp, heq]
  exact add_le_add_right (le_concaveClosure_of_mem_marginalDistSet f hθ') c

private lemma pairwiseIndepExt_add_const_left {E : Type*} [Fintype E] (c : ℝ) (f : Finset E → ℝ)
    {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    pairwiseIndepExt (fun S ↦ c + f S) x = c + pairwiseIndepExt f x := by
  obtain ⟨θ, hθ, _, heq⟩ := exists_mem_pairwiseIndepDistSet_isGreatest f hx
  have hθp := (mem_marginalDistSet_iff.mp (mem_pairwiseIndepDistSet_iff.mp hθ).1).1
  rw [pairwiseIndepExt_eq_of_mem_of_forall_le hθ, setExpectation_add_left,
    setExpectation_const_of_isProbDist c hθp, heq]
  intro θ' hθ'
  have hθ'p := (mem_marginalDistSet_iff.mp (mem_pairwiseIndepDistSet_iff.mp hθ').1).1
  rw [setExpectation_add_left, setExpectation_const_of_isProbDist c hθ'p,
    setExpectation_add_left, setExpectation_const_of_isProbDist c hθp, heq]
  exact add_le_add_right (le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet f hθ') c

end IndicatorHelpers

/-! ### Dimension $2$: Chekuri–Vondrák–Zenklusen $4/3$ bound and OR sharpness -/

section DimTwo

private lemma univ_finset_fin_two :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide

private lemma finset_fin_two_cases : ∀ S : Finset (Fin 2),
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide

private lemma sum_finset_fin_two {M : Type*} [AddCommMonoid M] (φ : Finset (Fin 2) → M) :
    ∑ S : Finset (Fin 2), φ S = φ ∅ + φ {0} + φ {1} + φ {0, 1} := by
  rw [univ_finset_fin_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

/-- The two-element OR set function $g_{\mathrm{OR}}(S) = \mathbf{1}_{S \ne \emptyset}$ on
`Finset (Fin 2)`. -/
def orFnFinTwo (S : Finset (Fin 2)) : ℝ := if S.Nonempty then 1 else 0

/-- Definitional formula for `PaperLib.Optimization.orFnFinTwo`. -/
theorem orFnFinTwo_def (S : Finset (Fin 2)) :
    orFnFinTwo S = if S.Nonempty then 1 else 0 := by rfl

/-- Evaluating `PaperLib.Optimization.orFnFinTwo` at `∅` yields $0$. -/
@[simp, grind =]
theorem orFnFinTwo_empty : orFnFinTwo ∅ = 0 := by simp [orFnFinTwo_def]

/-- Evaluating `PaperLib.Optimization.orFnFinTwo` on any nonempty subset $S$ yields $1$. -/
theorem orFnFinTwo_of_nonempty {S : Finset (Fin 2)} (hS : S.Nonempty) : orFnFinTwo S = 1 := by
  simp [orFnFinTwo_def, hS]

/-- `PaperLib.Optimization.orFnFinTwo S` equals $\min(1, |S|)$. -/
theorem orFnFinTwo_eq_min_card (S : Finset (Fin 2)) :
    orFnFinTwo S = min 1 (S.card : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [orFnFinTwo_def]
  · rw [orFnFinTwo_of_nonempty hS, min_eq_left]
    exact_mod_cast hS.card_pos

private lemma orFnFinTwo_eq_coverageFn :
    orFnFinTwo = coverageFn (fun _ : Fin 2 ↦ ({0} : Finset (Fin 1))) := by
  ext S; rw [orFnFinTwo_def, coverageFn_def]
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · have hne : S.Nonempty := ⟨i, hi⟩
    have hbi : S.biUnion (fun _ : Fin 2 ↦ ({0} : Finset (Fin 1))) = {0} := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, hu⟩ ↦ hu, fun hu ↦ ⟨i, hi, hu⟩⟩
    simp [hne, hbi]

private lemma orFnFinTwo_eq_pairOrInd : orFnFinTwo = pairOrInd (0 : Fin 2) 1 := by
  ext S
  rcases finset_fin_two_cases S with rfl | rfl | rfl | rfl <;> simp [orFnFinTwo_def, pairOrInd]

/-- Nonnegativity of `PaperLib.Optimization.orFnFinTwo`. -/
theorem orFnFinTwo_nonneg (S : Finset (Fin 2)) : 0 ≤ orFnFinTwo S := by
  rw [orFnFinTwo_eq_coverageFn]; exact coverageFn_nonneg _ S

/-- Monotonicity of `PaperLib.Optimization.orFnFinTwo` with respect to subset inclusion. -/
theorem monotone_orFnFinTwo : Monotone orFnFinTwo := by
  rw [orFnFinTwo_eq_coverageFn]; exact monotone_coverageFn _

/-- Submodularity of `PaperLib.Optimization.orFnFinTwo` on `Finset (Fin 2)`. -/
theorem isSubmodular_orFnFinTwo : TauCeti.IsSubmodular orFnFinTwo := by
  rw [orFnFinTwo_eq_coverageFn]; exact isSubmodular_coverageFn _

/-- `PaperLib.Optimization.orFnFinTwo` is a polymatroid rank function on `Finset (Fin 2)`. -/
theorem isPolymatroidFn_orFnFinTwo : IsPolymatroidFn orFnFinTwo := by
  rw [orFnFinTwo_eq_coverageFn]; exact isPolymatroidFn_coverageFn _

/-- On `Fin 2`, `pairwiseIndepDistSet x` is the singleton `{indepProdDist x}` for every
$x \in [0, 1]^2$. -/
theorem pairwiseIndepDistSet_fin_two_eq_singleton {x : Fin 2 → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    pairwiseIndepDistSet x = {indepProdDist x} := by
  ext θ
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ indepProdDist_mem_pairwiseIndepDistSet hx⟩
  have hformula : ∀ φ ∈ pairwiseIndepDistSet x,
      φ {0, 1} = x 0 * x 1 ∧ φ {0} = x 0 - x 0 * x 1 ∧
        φ {1} = x 1 - x 0 * x 1 ∧ φ ∅ = 1 - x 0 - x 1 + x 0 * x 1 := fun φ hφ ↦ by
    have hφ' := mem_pairwiseIndepDistSet_iff.mp hφ
    have hφm := mem_marginalDistSet_iff.mp hφ'.1
    have hp := hφ'.2 0 1 (by decide)
    have hm0 := hφm.2 0
    have hm1 := hφm.2 1
    have hs := hφm.1.sum_eq_one
    rw [pairProb_eq_sum_ite, sum_finset_fin_two] at hp
    rw [marginalProb_eq_sum_ite, sum_finset_fin_two] at hm0 hm1
    rw [sum_finset_fin_two] at hs
    simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert] at hp hm0 hm1
    norm_num at hp hm0 hm1
    exact ⟨hp, by linarith, by linarith, by linarith⟩
  obtain ⟨h11, h10, h01, h00⟩ := hformula θ hθ
  obtain ⟨i11, i10, i01, i00⟩ := hformula (indepProdDist x)
    (indepProdDist_mem_pairwiseIndepDistSet hx)
  ext S
  rcases finset_fin_two_cases S with rfl | rfl | rfl | rfl
  · exact h00.trans i00.symm
  · exact h10.trans i10.symm
  · exact h01.trans i01.symm
  · exact h11.trans i11.symm

/-- On `Fin 2`, `pairwiseIndepExt f x` coincides with `multilinearExt f x` for every
$x \in [0, 1]^2$. -/
theorem pairwiseIndepExt_fin_two_eq_multilinearExt (f : Finset (Fin 2) → ℝ) {x : Fin 2 → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    pairwiseIndepExt f x = multilinearExt f x := by
  rw [pairwiseIndepExt_def, multilinearExt_def, pairwiseIndepDistSet_fin_two_eq_singleton hx,
    Set.image_singleton, csSup_singleton]

/-- Exact conical decomposition of an arbitrary set function $f : \mathrm{Finset}\,(\mathrm{Fin}\,2)
\to \mathbb{R}$ into constant, modular, and `orFnFinTwo` components. -/
theorem conical_decomp_fin_two (f : Finset (Fin 2) → ℝ) (S : Finset (Fin 2)) :
    f S = f ∅ + (f {0, 1} - f {1}) * (if (0 : Fin 2) ∈ S then 1 else 0) +
      (f {0, 1} - f {0}) * (if (1 : Fin 2) ∈ S then 1 else 0) +
      (f {0} + f {1} - f {0, 1} - f ∅) * orFnFinTwo S := by
  (rcases finset_fin_two_cases S with rfl | rfl | rfl | rfl <;>
    (simp only [orFnFinTwo_def, Finset.not_nonempty_empty, Finset.singleton_nonempty,
      Finset.insert_nonempty, Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert];
     norm_num)); all_goals ring

/-- **Chekuri–Vondrák–Zenklusen two-element pairwise independent correlation gap bound**:
`PairwiseIndepCorrelationGapConjectureAt 2` holds unconditionally. -/
theorem pairwiseIndepCorrelationGapConjectureAt_two :
    PairwiseIndepCorrelationGapConjectureAt 2 := by
  rw [pairwiseIndepCorrelationGapConjectureAt_iff_mul]
  intro f hf_nn hf_mono hf_sub x hx
  rw [concaveClosure_le_iff hx]
  intro θ hθ
  let θ_ind := indepProdDist x
  have hθ_ind : θ_ind ∈ pairwiseIndepDistSet x := indepProdDist_mem_pairwiseIndepDistSet hx
  let c : Fin 4 → ℝ := fun k ↦ match k.val with
    | 0 => f ∅
    | 1 => f {0, 1} - f {1}
    | 2 => f {0, 1} - f {0}
    | _ => f {0} + f {1} - f {0, 1} - f ∅
  let g : Fin 4 → Finset (Fin 2) → ℝ := fun k ↦ match k.val with
    | 0 => fun _ ↦ 1
    | 1 => elemInd 0
    | 2 => elemInd 1
    | _ => orFnFinTwo
  have hle : setExpectation f θ ≤ (4 / 3 : ℝ) * setExpectation f θ_ind := by
    refine setExpectation_le_of_conical (c := c) (g := g) (fun S ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [Fin.sum_univ_four, conical_decomp_fin_two f S]
      change _ = f ∅ * 1 + (f {0, 1} - f {1}) * elemInd 0 S +
        (f {0, 1} - f {0}) * elemInd 1 S + (f {0} + f {1} - f {0, 1} - f ∅) * orFnFinTwo S
      dsimp only [elemInd]; ring
    · fin_cases k
      · exact hf_nn ∅
      · exact sub_nonneg.mpr (hf_mono (by decide))
      · exact sub_nonneg.mpr (hf_mono (by decide))
      · have hsub := hf_sub.apply ({0} : Finset (Fin 2)) {1}
        rw [(by decide : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1}),
          (by decide : ({0} : Finset (Fin 2)) ⊓ {1} = ∅)] at hsub
        change 0 ≤ f {0} + f {1} - f {0, 1} - f ∅; linarith
    · fin_cases k
      · change setExpectation (fun _ ↦ 1) θ ≤ (4 / 3 : ℝ) * setExpectation (fun _ ↦ 1) θ_ind
        rw [setExpectation_const_of_isProbDist 1 (mem_marginalDistSet_iff.mp hθ).1,
          setExpectation_const_of_isProbDist 1
            (mem_marginalDistSet_iff.mp (mem_pairwiseIndepDistSet_iff.mp hθ_ind).1).1]; norm_num
      · exact setExpectation_elemInd_le_four_thirds hx hθ hθ_ind 0
      · exact setExpectation_elemInd_le_four_thirds hx hθ hθ_ind 1
      · change setExpectation orFnFinTwo θ ≤ (4 / 3 : ℝ) * setExpectation orFnFinTwo θ_ind
        rw [orFnFinTwo_eq_pairOrInd]
        exact setExpectation_pairOrInd_le_four_thirds hx hθ hθ_ind (by decide)
  exact hle.trans (mul_le_mul_of_nonneg_left
    (le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet f hθ_ind) (by norm_num))

/-- Midpoint marginal vector $(1/2, 1/2)$ on `Fin 2`. -/
noncomputable def halfVecFinTwo : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional formula for `PaperLib.Optimization.halfVecFinTwo`. -/
theorem halfVecFinTwo_def : halfVecFinTwo = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by rfl

/-- Coordinate evaluation of `PaperLib.Optimization.halfVecFinTwo`. -/
@[simp, grind =]
theorem halfVecFinTwo_apply (i : Fin 2) : halfVecFinTwo i = 1 / 2 := by rfl

private lemma halfVecFinTwo_mem_Icc (i : Fin 2) : halfVecFinTwo i ∈ Set.Icc 0 1 := by
  rw [halfVecFinTwo_apply]; constructor <;> norm_num

/-- At `halfVecFinTwo = (1/2, 1/2)`, `concaveClosure orFnFinTwo halfVecFinTwo = 1`. -/
theorem concaveClosure_orFnFinTwo_halfVecFinTwo :
    concaveClosure orFnFinTwo halfVecFinTwo = 1 := by
  let θ_anti : Finset (Fin 2) → ℝ := fun S ↦ if S.card = 1 then 1 / 2 else 0
  have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have hθ_mem : θ_anti ∈ marginalDistSet halfVecFinTwo := by
    rw [mem_marginalDistSet_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨⟨fun _ ↦ by dsimp only [θ_anti]; split_ifs <;> norm_num, ?_⟩, fun i ↦ ?_⟩
    · rw [sum_finset_fin_two]; dsimp only [θ_anti]
      simp only [Finset.card_empty, Finset.card_singleton, hcard01]; norm_num
    · rw [marginalProb_eq_sum_ite, sum_finset_fin_two]
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
        (dsimp only [θ_anti];
         simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert,
           Finset.card_singleton, hcard01]; norm_num)
  have hexp : setExpectation orFnFinTwo θ_anti = 1 := by
    rw [setExpectation_def, sum_finset_fin_two]; dsimp only [θ_anti]
    simp only [orFnFinTwo_def, Finset.card_empty, Finset.card_singleton, hcard01,
      Finset.not_nonempty_empty, Finset.singleton_nonempty, Finset.insert_nonempty]; norm_num
  refine le_antisymm ((concaveClosure_le_iff halfVecFinTwo_mem_Icc).mpr fun θ hθ ↦ ?_)
    (hexp ▸ le_concaveClosure_of_mem_marginalDistSet orFnFinTwo hθ_mem)
  exact setExpectation_le_of_forall_le (mem_marginalDistSet_iff.mp hθ).1 fun S ↦ by
    rw [orFnFinTwo_def]; split_ifs <;> norm_num

/-- At `halfVecFinTwo = (1/2, 1/2)`, `pairwiseIndepExt orFnFinTwo halfVecFinTwo = 3 / 4`. -/
theorem pairwiseIndepExt_orFnFinTwo_halfVecFinTwo :
    pairwiseIndepExt orFnFinTwo halfVecFinTwo = 3 / 4 := by
  rw [pairwiseIndepExt_fin_two_eq_multilinearExt orFnFinTwo halfVecFinTwo_mem_Icc,
    multilinearExt_def, orFnFinTwo_eq_pairOrInd,
    setExpectation_pairOrInd_eq_of_mem_pairwise
      (indepProdDist_mem_pairwiseIndepDistSet halfVecFinTwo_mem_Icc) (by decide)]
  norm_num

/-- At `halfVecFinTwo = (1/2, 1/2)`, `pairwiseIndepCorrelationGap orFnFinTwo halfVecFinTwo = 4 / 3`.
-/
theorem pairwiseIndepCorrelationGap_orFnFinTwo_halfVecFinTwo :
    pairwiseIndepCorrelationGap orFnFinTwo halfVecFinTwo = 4 / 3 := by
  rw [pairwiseIndepCorrelationGap_def, concaveClosure_orFnFinTwo_halfVecFinTwo,
    pairwiseIndepExt_orFnFinTwo_halfVecFinTwo]
  norm_num

/-- Sharpness in dimension $2$: no constant $c < 4/3$ satisfies
`PairwiseIndepCorrelationGapBoundAt 2 c`. -/
theorem not_pairwiseIndepCorrelationGapBoundAt_two_of_lt {c : ℝ} (hc : c < 4 / 3) :
    ¬ PairwiseIndepCorrelationGapBoundAt 2 c := by
  intro h
  have hpos : 0 < pairwiseIndepExt orFnFinTwo halfVecFinTwo := by
    rw [pairwiseIndepExt_orFnFinTwo_halfVecFinTwo]; norm_num
  have hle := h orFnFinTwo orFnFinTwo_nonneg monotone_orFnFinTwo isSubmodular_orFnFinTwo
    halfVecFinTwo halfVecFinTwo_mem_Icc hpos
  rw [pairwiseIndepCorrelationGap_orFnFinTwo_halfVecFinTwo] at hle
  linarith

/-- For every dimension $n \ge 2$, no constant $c < 4/3$ satisfies
`PairwiseIndepCorrelationGapBoundAt n c`. -/
theorem not_pairwiseIndepCorrelationGapBoundAt_of_two_le_of_lt {n : ℕ} {c : ℝ} (hn : 2 ≤ n)
    (hc : c < 4 / 3) : ¬ PairwiseIndepCorrelationGapBoundAt n c :=
  fun h ↦ not_pairwiseIndepCorrelationGapBoundAt_two_of_lt hc (h.mono hn)

end DimTwo

/-! ### Dimension $3$: segment parameterization, conical decompositions, and $4/3$ bound -/

section DimThree

private lemma univ_finset_fin_three :
    (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide

private lemma finset_fin_three_cases : ∀ S : Finset (Fin 3),
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
      S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by decide

private lemma sum_finset_fin_three {M : Type*} [AddCommMonoid M] (φ : Finset (Fin 3) → M) :
    ∑ S : Finset (Fin 3), φ S =
      φ ∅ + φ {0} + φ {1} + φ {2} + φ {0, 1} + φ {0, 2} + φ {1, 2} + φ {0, 1, 2} := by
  rw [univ_finset_fin_three,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

/-- Lower endpoint $L(x) = \max(0, x_0 x_1 + x_0 x_2 - x_0, x_0 x_1 + x_1 x_2 - x_1,
x_0 x_2 + x_1 x_2 - x_2)$ of the three-element probability parameter in
`pairwiseIndepDistSet x` on `Fin 3`. -/
def pairwiseLowerFinThree (x : Fin 3 → ℝ) : ℝ :=
  max (max 0 (x 0 * x 1 + x 0 * x 2 - x 0))
    (max (x 0 * x 1 + x 1 * x 2 - x 1) (x 0 * x 2 + x 1 * x 2 - x 2))

/-- Definitional formula for `PaperLib.Optimization.pairwiseLowerFinThree`. -/
theorem pairwiseLowerFinThree_def (x : Fin 3 → ℝ) :
    pairwiseLowerFinThree x =
      max (max 0 (x 0 * x 1 + x 0 * x 2 - x 0))
        (max (x 0 * x 1 + x 1 * x 2 - x 1) (x 0 * x 2 + x 1 * x 2 - x 2)) := by rfl

/-- Upper endpoint $U(x) = \min(x_0 x_1, x_0 x_2, x_1 x_2, 1 - x_0 - x_1 - x_2 + x_0 x_1 +
x_0 x_2 + x_1 x_2)$ of the three-element probability parameter in `pairwiseIndepDistSet x` on
`Fin 3`. -/
def pairwiseUpperFinThree (x : Fin 3 → ℝ) : ℝ :=
  min (min (x 0 * x 1) (x 0 * x 2))
    (min (x 1 * x 2) (1 - x 0 - x 1 - x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2))

/-- Definitional formula for `PaperLib.Optimization.pairwiseUpperFinThree`. -/
theorem pairwiseUpperFinThree_def (x : Fin 3 → ℝ) :
    pairwiseUpperFinThree x =
      min (min (x 0 * x 1) (x 0 * x 2))
        (min (x 1 * x 2) (1 - x 0 - x 1 - x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) := by rfl

/-- Explicit one-parameter affine family of set weights on `Finset (Fin 3)` matching unary
marginals $x$ and uncorrelated pair probabilities $x_i x_j$ ($i \ne j$), parameterized by
$p = \theta(\{0, 1, 2\})$. -/
def pairwiseDistFinThree (x : Fin 3 → ℝ) (p : ℝ) (S : Finset (Fin 3)) : ℝ :=
  if (0 : Fin 3) ∈ S then
    if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then p else x 0 * x 1 - p
    else if (2 : Fin 3) ∈ S then x 0 * x 2 - p else x 0 - x 0 * x 1 - x 0 * x 2 + p
  else
    if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then x 1 * x 2 - p
      else x 1 - x 0 * x 1 - x 1 * x 2 + p
    else if (2 : Fin 3) ∈ S then x 2 - x 0 * x 2 - x 1 * x 2 + p
      else 1 - x 0 - x 1 - x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - p

/-- Definitional formula for `PaperLib.Optimization.pairwiseDistFinThree`. -/
theorem pairwiseDistFinThree_def (x : Fin 3 → ℝ) (p : ℝ) (S : Finset (Fin 3)) :
    pairwiseDistFinThree x p S =
      if (0 : Fin 3) ∈ S then
        if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then p else x 0 * x 1 - p
        else if (2 : Fin 3) ∈ S then x 0 * x 2 - p else x 0 - x 0 * x 1 - x 0 * x 2 + p
      else
        if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then x 1 * x 2 - p
          else x 1 - x 0 * x 1 - x 1 * x 2 + p
        else if (2 : Fin 3) ∈ S then x 2 - x 0 * x 2 - x 1 * x 2 + p
          else 1 - x 0 - x 1 - x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - p := by rfl

private lemma pairwiseDistFinThree_eval (x : Fin 3 → ℝ) (p : ℝ) :
    pairwiseDistFinThree x p ∅ =
      1 - x 0 - x 1 - x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - p ∧
    pairwiseDistFinThree x p {0} = x 0 - x 0 * x 1 - x 0 * x 2 + p ∧
    pairwiseDistFinThree x p {1} = x 1 - x 0 * x 1 - x 1 * x 2 + p ∧
    pairwiseDistFinThree x p {2} = x 2 - x 0 * x 2 - x 1 * x 2 + p ∧
    pairwiseDistFinThree x p {0, 1} = x 0 * x 1 - p ∧
    pairwiseDistFinThree x p {0, 2} = x 0 * x 2 - p ∧
    pairwiseDistFinThree x p {1, 2} = x 1 * x 2 - p ∧
    pairwiseDistFinThree x p {0, 1, 2} = p :=
  ⟨by simp [pairwiseDistFinThree], by simp [pairwiseDistFinThree],
   by simp [pairwiseDistFinThree], by simp [pairwiseDistFinThree],
   by simp [pairwiseDistFinThree], by simp [pairwiseDistFinThree],
   by simp [pairwiseDistFinThree], by simp [pairwiseDistFinThree]⟩

private lemma pairwiseDistFinThree_sum_eq_one (x : Fin 3 → ℝ) (p : ℝ) :
    ∑ S : Finset (Fin 3), pairwiseDistFinThree x p S = 1 := by
  obtain ⟨h0, h1, h2, h3, h12, h13, h23, h123⟩ := pairwiseDistFinThree_eval x p
  rw [sum_finset_fin_three, h0, h1, h2, h3, h12, h13, h23, h123]; ring

private lemma marginalProb_pairwiseDistFinThree (x : Fin 3 → ℝ) (p : ℝ) (i : Fin 3) :
    marginalProb (pairwiseDistFinThree x p) i = x i := by
  obtain ⟨h0, h1, h2, h3, h12, h13, h23, h123⟩ := pairwiseDistFinThree_eval x p
  rw [marginalProb_eq_sum_ite, sum_finset_fin_three, h0, h1, h2, h3, h12, h13, h23, h123]
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
    (simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert]; norm_num; ring)

private lemma pairProb_pairwiseDistFinThree_of_lt (x : Fin 3 → ℝ) (p : ℝ) {i j : Fin 3}
    (hij : i < j) : pairProb (pairwiseDistFinThree x p) i j = x i * x j := by
  obtain ⟨h0, h1, h2, h3, h12, h13, h23, h123⟩ := pairwiseDistFinThree_eval x p
  rw [pairProb_eq_sum_ite, sum_finset_fin_three, h0, h1, h2, h3, h12, h13, h23, h123]
  have hlt : ∀ a b : Fin 3, a < b → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
    decide
  rcases hlt i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert]; norm_num)

/-- `pairwiseDistFinThree x p` belongs to `pairwiseIndepDistSet x` if and only if
$p \in [\mathrm{pairwiseLowerFinThree}\,x, \mathrm{pairwiseUpperFinThree}\,x]$. -/
theorem pairwiseDistFinThree_mem_pairwiseIndepDistSet_iff {x : Fin 3 → ℝ} {p : ℝ} :
    pairwiseDistFinThree x p ∈ pairwiseIndepDistSet x ↔
      p ∈ Set.Icc (pairwiseLowerFinThree x) (pairwiseUpperFinThree x) := by
  obtain ⟨he0, he1, he2, he3, he12, he13, he23, he123⟩ := pairwiseDistFinThree_eval x p
  rw [mem_pairwiseIndepDistSet_iff_lt, mem_marginalDistSet_iff, ProbabilityTheory.isProbDist_iff,
    and_iff_left (fun i j hij ↦ pairProb_pairwiseDistFinThree_of_lt x p hij),
    and_iff_left (marginalProb_pairwiseDistFinThree x p),
    and_iff_left (pairwiseDistFinThree_sum_eq_one x p),
    Set.mem_Icc, pairwiseLowerFinThree_def, pairwiseUpperFinThree_def, max_le_iff, max_le_iff,
    max_le_iff, le_min_iff, le_min_iff, le_min_iff]
  refine ⟨fun hnn ↦ ⟨⟨⟨he123 ▸ hnn {0, 1, 2}, by linarith [he1 ▸ hnn {0}]⟩,
      by linarith [he2 ▸ hnn {1}], by linarith [he3 ▸ hnn {2}]⟩,
      ⟨by linarith [he12 ▸ hnn {0, 1}], by linarith [he13 ▸ hnn {0, 2}]⟩,
      by linarith [he23 ▸ hnn {1, 2}], by linarith [he0 ▸ hnn ∅]⟩,
    fun ⟨⟨⟨_h1, _h2⟩, _h3, _h4⟩, ⟨_h5, _h6⟩, _h7, _h8⟩ S ↦ ?_⟩
  rcases finset_fin_three_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (rw [he0]; linarith) | (rw [he1]; linarith) | (rw [he2]; linarith) |
      (rw [he3]; linarith) | (rw [he12]; linarith) | (rw [he13]; linarith) |
      (rw [he23]; linarith) | (rw [he123]; linarith)

/-- Exact segment parameterization of `pairwiseIndepDistSet x` on `Fin 3`: $\theta$ belongs to
`pairwiseIndepDistSet x` iff $\theta(\{0, 1, 2\}) \in [\mathrm{pairwiseLowerFinThree}\,x,
\mathrm{pairwiseUpperFinThree}\,x]$ and $\theta = \mathrm{pairwiseDistFinThree}\,x\,
(\theta(\{0, 1, 2\}))$. -/
theorem mem_pairwiseIndepDistSet_fin_three_iff {x : Fin 3 → ℝ} {θ : Finset (Fin 3) → ℝ} :
    θ ∈ pairwiseIndepDistSet x ↔
      θ {0, 1, 2} ∈ Set.Icc (pairwiseLowerFinThree x) (pairwiseUpperFinThree x) ∧
        θ = pairwiseDistFinThree x (θ {0, 1, 2}) := by
  refine ⟨fun hθ ↦ ?_, fun ⟨hp, heq⟩ ↦ heq ▸
    pairwiseDistFinThree_mem_pairwiseIndepDistSet_iff.mpr hp⟩
  obtain ⟨he0, he1, he2, he3, he12, he13, he23, he123⟩ :=
    pairwiseDistFinThree_eval x (θ {0, 1, 2})
  have heq : θ = pairwiseDistFinThree x (θ {0, 1, 2}) := by
    have hθ' := mem_pairwiseIndepDistSet_iff.mp hθ
    have hθm := mem_marginalDistSet_iff.mp hθ'.1
    have hp01 := hθ'.2 0 1 (by decide)
    have hp02 := hθ'.2 0 2 (by decide)
    have hp12 := hθ'.2 1 2 (by decide)
    have hm0 := hθm.2 0; have hm1 := hθm.2 1; have hm2 := hθm.2 2
    have hs := hθm.1.sum_eq_one
    rw [pairProb_eq_sum_ite, sum_finset_fin_three] at hp01 hp02 hp12
    rw [marginalProb_eq_sum_ite, sum_finset_fin_three] at hm0 hm1 hm2
    rw [sum_finset_fin_three] at hs
    simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert]
      at hp01 hp02 hp12 hm0 hm1 hm2
    norm_num at hp01 hp02 hp12 hm0 hm1 hm2
    ext S
    rcases finset_fin_three_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (rw [he0]; linarith) | (rw [he1]; linarith) | (rw [he2]; linarith) |
        (rw [he3]; linarith) | (rw [he12]; linarith) | (rw [he13]; linarith) |
        (rw [he23]; linarith) | rw [he123]
  exact ⟨pairwiseDistFinThree_mem_pairwiseIndepDistSet_iff.mp (heq ▸ hθ), heq⟩

private lemma indepProdDist_fin_three_univ (x : Fin 3 → ℝ) :
    indepProdDist x {0, 1, 2} = x 0 * x 1 * x 2 := by
  rw [indepProdDist_eq_prod, Fin.prod_univ_three]
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]

/-- For $x \in [0, 1]^3$, `pairwiseLowerFinThree x ≤ x 0 * x 1 * x 2`. -/
theorem pairwiseLowerFinThree_le_prod {x : Fin 3 → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    pairwiseLowerFinThree x ≤ x 0 * x 1 * x 2 := by
  have hmem := (mem_pairwiseIndepDistSet_fin_three_iff.mp
    (indepProdDist_mem_pairwiseIndepDistSet hx)).1.1
  rwa [indepProdDist_fin_three_univ] at hmem

/-- For $x \in [0, 1]^3$, `x 0 * x 1 * x 2 ≤ pairwiseUpperFinThree x`. -/
theorem prod_le_pairwiseUpperFinThree {x : Fin 3 → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    x 0 * x 1 * x 2 ≤ pairwiseUpperFinThree x := by
  have hmem := (mem_pairwiseIndepDistSet_fin_three_iff.mp
    (indepProdDist_mem_pairwiseIndepDistSet hx)).1.2
  rwa [indepProdDist_fin_three_univ] at hmem

/-- Third-order inclusion-exclusion difference
$\Delta_3(f) = f(\{0, 1, 2\}) - f(\{0, 1\}) - f(\{0, 2\}) - f(\{1, 2\}) +
f(\{0\}) + f(\{1\}) + f(\{2\})$ of a set function $f : \mathrm{Finset}\,(\mathrm{Fin}\,3) \to
\mathbb{R}$. -/
def thirdOrderDiffFinThree (f : Finset (Fin 3) → ℝ) : ℝ :=
  f {0, 1, 2} - f {0, 1} - f {0, 2} - f {1, 2} + f {0} + f {1} + f {2}

/-- Definitional formula for `PaperLib.Optimization.thirdOrderDiffFinThree`. -/
theorem thirdOrderDiffFinThree_def (f : Finset (Fin 3) → ℝ) :
    thirdOrderDiffFinThree f =
      f {0, 1, 2} - f {0, 1} - f {0, 2} - f {1, 2} + f {0} + f {1} + f {2} := by rfl

/-- The eight normalized monotone submodular generators $g_0, \dots, g_7$ on `Finset (Fin 3)`
(indexed $0, \dots, 7$ corresponding to $g_1, \dots, g_8$): the three coordinate indicators, the
three $2$-element OR functions, $\min(1, |S|)$, and $\min(2, |S|)$. -/
def submodGenFinThree (k : Fin 8) (S : Finset (Fin 3)) : ℝ :=
  match k.val with
  | 0 => if (0 : Fin 3) ∈ S then 1 else 0
  | 1 => if (1 : Fin 3) ∈ S then 1 else 0
  | 2 => if (2 : Fin 3) ∈ S then 1 else 0
  | 3 => if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then 1 else 0
  | 4 => if (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 1 else 0
  | 5 => if (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 1 else 0
  | 6 => min 1 (S.card : ℝ)
  | _ => min 2 (S.card : ℝ)

/-- Definitional characterization of `PaperLib.Optimization.submodGenFinThree` across all eight
indices. -/
theorem submodGenFinThree_def (k : Fin 8) (S : Finset (Fin 3)) :
    submodGenFinThree k S =
      match k.val with
      | 0 => if (0 : Fin 3) ∈ S then 1 else 0
      | 1 => if (1 : Fin 3) ∈ S then 1 else 0
      | 2 => if (2 : Fin 3) ∈ S then 1 else 0
      | 3 => if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then 1 else 0
      | 4 => if (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 1 else 0
      | 5 => if (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 1 else 0
      | 6 => min 1 (S.card : ℝ)
      | _ => min 2 (S.card : ℝ) := by rfl

/-- Conical decomposition on `Finset (Fin 3)` in the nonnegative third-order difference regime:
when $f(\emptyset) = 0$, $f$ is monotone and submodular, and `0 ≤ thirdOrderDiffFinThree f`, $f$
decomposes with nonnegative weights over the first seven generators `submodGenFinThree 0..6`. -/
theorem conical_decomp_fin_three_of_nonneg {f : Finset (Fin 3) → ℝ} (hf0 : f ∅ = 0)
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (hd3 : 0 ≤ thirdOrderDiffFinThree f) :
    ∃ α : Fin 7 → ℝ, (∀ k, 0 ≤ α k) ∧
      ∀ S, f S = ∑ k : Fin 7, α k * submodGenFinThree k.castSucc S := by
  let α : Fin 7 → ℝ := fun k ↦ match k.val with
    | 0 => f {0, 1, 2} - f {1, 2}
    | 1 => f {0, 1, 2} - f {0, 2}
    | 2 => f {0, 1, 2} - f {0, 1}
    | 3 => f {0, 2} + f {1, 2} - f {2} - f {0, 1, 2}
    | 4 => f {0, 1} + f {1, 2} - f {1} - f {0, 1, 2}
    | 5 => f {0, 1} + f {0, 2} - f {0} - f {0, 1, 2}
    | _ => thirdOrderDiffFinThree f
  refine ⟨α, fun k ↦ ?_, fun S ↦ ?_⟩
  · fin_cases k
    · exact sub_nonneg.mpr (hf_mono (by decide))
    · exact sub_nonneg.mpr (hf_mono (by decide))
    · exact sub_nonneg.mpr (hf_mono (by decide))
    · have h := hf_sub.apply ({0, 2} : Finset (Fin 3)) {1, 2}
      rw [(by decide : ({0, 2} : Finset (Fin 3)) ⊔ {1, 2} = {0, 1, 2}),
        (by decide : ({0, 2} : Finset (Fin 3)) ⊓ {1, 2} = {2})] at h
      change 0 ≤ f {0, 2} + f {1, 2} - f {2} - f {0, 1, 2}; linarith
    · have h := hf_sub.apply ({0, 1} : Finset (Fin 3)) {1, 2}
      rw [(by decide : ({0, 1} : Finset (Fin 3)) ⊔ {1, 2} = {0, 1, 2}),
        (by decide : ({0, 1} : Finset (Fin 3)) ⊓ {1, 2} = {1})] at h
      change 0 ≤ f {0, 1} + f {1, 2} - f {1} - f {0, 1, 2}; linarith
    · have h := hf_sub.apply ({0, 1} : Finset (Fin 3)) {0, 2}
      rw [(by decide : ({0, 1} : Finset (Fin 3)) ⊔ {0, 2} = {0, 1, 2}),
        (by decide : ({0, 1} : Finset (Fin 3)) ⊓ {0, 2} = {0})] at h
      change 0 ≤ f {0, 1} + f {0, 2} - f {0} - f {0, 1, 2}; linarith
    · exact hd3
  · rw [Fin.sum_univ_seven]
    (rcases finset_fin_three_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [α, thirdOrderDiffFinThree, submodGenFinThree]; norm_num [hf0])); all_goals ring

/-- Conical decomposition on `Finset (Fin 3)` in the nonpositive third-order difference regime:
when $f(\emptyset) = 0$, $f$ is monotone and submodular, and `thirdOrderDiffFinThree f ≤ 0`, $f$
decomposes with nonnegative weights over `submodGenFinThree 0..5` and `submodGenFinThree 7`. -/
theorem conical_decomp_fin_three_of_nonpos {f : Finset (Fin 3) → ℝ} (hf0 : f ∅ = 0)
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (hd3 : thirdOrderDiffFinThree f ≤ 0) :
    ∃ β : Fin 7 → ℝ, (∀ k, 0 ≤ β k) ∧
      ∀ S, f S = ∑ k : Fin 6, β k.castSucc * submodGenFinThree k.castSucc.castSucc S +
        β 6 * submodGenFinThree 7 S := by
  let β : Fin 7 → ℝ := fun k ↦ match k.val with
    | 0 => f {0, 1, 2} - f {1, 2}
    | 1 => f {0, 1, 2} - f {0, 2}
    | 2 => f {0, 1, 2} - f {0, 1}
    | 3 => f {0} + f {1} - f {0, 1}
    | 4 => f {0} + f {2} - f {0, 2}
    | 5 => f {1} + f {2} - f {1, 2}
    | _ => -thirdOrderDiffFinThree f
  refine ⟨β, fun k ↦ ?_, fun S ↦ ?_⟩
  · fin_cases k
    · exact sub_nonneg.mpr (hf_mono (by decide))
    · exact sub_nonneg.mpr (hf_mono (by decide))
    · exact sub_nonneg.mpr (hf_mono (by decide))
    · have h := hf_sub.apply ({0} : Finset (Fin 3)) {1}
      rw [(by decide : ({0} : Finset (Fin 3)) ⊔ {1} = {0, 1}),
        (by decide : ({0} : Finset (Fin 3)) ⊓ {1} = ∅), hf0, add_zero] at h
      change 0 ≤ f {0} + f {1} - f {0, 1}; linarith
    · have h := hf_sub.apply ({0} : Finset (Fin 3)) {2}
      rw [(by decide : ({0} : Finset (Fin 3)) ⊔ {2} = {0, 2}),
        (by decide : ({0} : Finset (Fin 3)) ⊓ {2} = ∅), hf0, add_zero] at h
      change 0 ≤ f {0} + f {2} - f {0, 2}; linarith
    · have h := hf_sub.apply ({1} : Finset (Fin 3)) {2}
      rw [(by decide : ({1} : Finset (Fin 3)) ⊔ {2} = {1, 2}),
        (by decide : ({1} : Finset (Fin 3)) ⊓ {2} = ∅), hf0, add_zero] at h
      change 0 ≤ f {1} + f {2} - f {1, 2}; linarith
    · change 0 ≤ -thirdOrderDiffFinThree f; linarith
  · rw [Fin.sum_univ_six]
    (rcases finset_fin_three_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [β, thirdOrderDiffFinThree, submodGenFinThree]; norm_num [hf0])); all_goals ring

private lemma setExpectation_card_fin_three {x : Fin 3 → ℝ} {θ : Finset (Fin 3) → ℝ}
    (hθ : θ ∈ marginalDistSet x) :
    setExpectation (fun S : Finset (Fin 3) ↦ (S.card : ℝ)) θ = x 0 + x 1 + x 2 := by
  have hcard : (fun S : Finset (Fin 3) ↦ (S.card : ℝ)) =
      fun S ↦ elemInd 0 S + elemInd 1 S + elemInd 2 S := by
    ext S
    rcases finset_fin_three_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [elemInd]; norm_num)
  rw [hcard, setExpectation_add_left, setExpectation_add_left,
    setExpectation_elemInd hθ 0, setExpectation_elemInd hθ 1, setExpectation_elemInd hθ 2]

private lemma min_one_add_three_le_four_thirds {a b c : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    min 1 (a + b + c) ≤ (4 / 3 : ℝ) * (a + b + c - a * c - b * c) := by
  by_cases hab : a + b ≤ 1
  · linarith [min_one_add_le_four_thirds_or ⟨add_nonneg ha.1 hb.1, hab⟩ hc]
  · linarith [show 1 ≤ a + b + c - a * c - b * c by nlinarith [hc.2], min_le_left 1 (a + b + c)]

private lemma setExpectation_gen_six_le_four_thirds {x : Fin 3 → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) {θ : Finset (Fin 3) → ℝ} (hθ : θ ∈ marginalDistSet x) :
    setExpectation (submodGenFinThree 6) θ ≤
      (4 / 3 : ℝ) * setExpectation (submodGenFinThree 6)
        (pairwiseDistFinThree x (pairwiseUpperFinThree x)) := by
  obtain ⟨he0, he1, he2, he3, he12, he13, he23, he123⟩ :=
    pairwiseDistFinThree_eval x (pairwiseUpperFinThree x)
  have hθp := (mem_marginalDistSet_iff.mp hθ).1
  have hupper : setExpectation (submodGenFinThree 6) θ ≤ min 1 (x 0 + x 1 + x 2) :=
    le_min (setExpectation_le_of_forall_le hθp fun _ ↦ min_le_left 1 _)
      ((setExpectation_mono hθp.nonneg fun _ ↦ min_le_right 1 _).trans_eq
        (setExpectation_card_fin_three hθ))
  have hexp : setExpectation (submodGenFinThree 6)
      (pairwiseDistFinThree x (pairwiseUpperFinThree x)) =
      x 0 + x 1 + x 2 - x 0 * x 1 - x 0 * x 2 - x 1 * x 2 + pairwiseUpperFinThree x := by
    rw [setExpectation_def, sum_finset_fin_three, he0, he1, he2, he3, he12, he13, he23, he123]
    dsimp only [submodGenFinThree]; norm_num; ring
  rw [hexp]; refine hupper.trans ?_
  have hch : pairwiseUpperFinThree x = x 0 * x 1 ∨ pairwiseUpperFinThree x = x 0 * x 2 ∨
      pairwiseUpperFinThree x = x 1 * x 2 ∨
      pairwiseUpperFinThree x = 1 - x 0 - x 1 - x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
    rw [pairwiseUpperFinThree_def]
    rcases min_choice (min (x 0 * x 1) (x 0 * x 2))
      (min (x 1 * x 2) (1 - x 0 - x 1 - x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) with h1 | h2
    · rcases min_choice (x 0 * x 1) (x 0 * x 2) with h11 | h12 <;>
        [exact Or.inl (h1.trans h11); exact Or.inr (Or.inl (h1.trans h12))]
    · rcases min_choice (x 1 * x 2)
        (1 - x 0 - x 1 - x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2) with h21 | h22 <;>
        [exact Or.inr (Or.inr (Or.inl (h2.trans h21)));
         exact Or.inr (Or.inr (Or.inr (h2.trans h22)))]
  rcases hch with hp | hp | hp | hp
  · rw [hp]; linarith [min_one_add_three_le_four_thirds (hx 0) (hx 1) (hx 2)]
  · rw [hp, show x 0 + x 1 + x 2 = x 0 + x 2 + x 1 by ring]
    linarith [min_one_add_three_le_four_thirds (hx 0) (hx 2) (hx 1)]
  · rw [hp, show x 0 + x 1 + x 2 = x 1 + x 2 + x 0 by ring]
    linarith [min_one_add_three_le_four_thirds (hx 1) (hx 2) (hx 0)]
  · rw [hp]; linarith [min_le_left 1 (x 0 + x 1 + x 2)]

private lemma min_two_add_three_le_four_thirds {a b c : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    min 2 (a + b + c) ≤ (4 / 3 : ℝ) * (a + b + c - (a * b + a * c - a)) := by
  by_cases hbc : 1 ≤ b + c
  · have hr : b + c - 1 ∈ Set.Icc 0 1 := ⟨by linarith, by linarith [hb.2, hc.2]⟩
    have hor := min_one_add_le_four_thirds_or ha hr
    have hmin : min 2 (a + b + c) ≤ 1 + min 1 (a + (b + c - 1)) := by
      rcases le_total 2 (a + b + c) with h2 | h2
      · rw [min_eq_left h2, min_eq_left (by linarith)]; norm_num
      · rw [min_eq_right h2, min_eq_right (by linarith)]; linarith
    linarith
  · linarith [show a * b + a * c - a ≤ 0 by nlinarith [ha.1], min_le_right 2 (a + b + c),
      ha.1, hb.1, hc.1]

private lemma setExpectation_gen_seven_le_four_thirds {x : Fin 3 → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) {θ : Finset (Fin 3) → ℝ} (hθ : θ ∈ marginalDistSet x) :
    setExpectation (submodGenFinThree 7) θ ≤
      (4 / 3 : ℝ) * setExpectation (submodGenFinThree 7)
        (pairwiseDistFinThree x (pairwiseLowerFinThree x)) := by
  obtain ⟨he0, he1, he2, he3, he12, he13, he23, he123⟩ :=
    pairwiseDistFinThree_eval x (pairwiseLowerFinThree x)
  have hθp := (mem_marginalDistSet_iff.mp hθ).1
  have hupper : setExpectation (submodGenFinThree 7) θ ≤ min 2 (x 0 + x 1 + x 2) :=
    le_min (setExpectation_le_of_forall_le hθp fun _ ↦ min_le_left 2 _)
      ((setExpectation_mono hθp.nonneg fun _ ↦ min_le_right 2 _).trans_eq
        (setExpectation_card_fin_three hθ))
  have hexp : setExpectation (submodGenFinThree 7)
      (pairwiseDistFinThree x (pairwiseLowerFinThree x)) =
      x 0 + x 1 + x 2 - pairwiseLowerFinThree x := by
    rw [setExpectation_def, sum_finset_fin_three, he0, he1, he2, he3, he12, he13, he23, he123]
    dsimp only [submodGenFinThree]; norm_num; ring
  rw [hexp]; refine hupper.trans ?_
  have hch : pairwiseLowerFinThree x = 0 ∨
      pairwiseLowerFinThree x = x 0 * x 1 + x 0 * x 2 - x 0 ∨
      pairwiseLowerFinThree x = x 0 * x 1 + x 1 * x 2 - x 1 ∨
      pairwiseLowerFinThree x = x 0 * x 2 + x 1 * x 2 - x 2 := by
    rw [pairwiseLowerFinThree_def]
    rcases max_choice (max 0 (x 0 * x 1 + x 0 * x 2 - x 0))
      (max (x 0 * x 1 + x 1 * x 2 - x 1) (x 0 * x 2 + x 1 * x 2 - x 2)) with h1 | h2
    · rcases max_choice 0 (x 0 * x 1 + x 0 * x 2 - x 0) with h11 | h12 <;>
        [exact Or.inl (h1.trans h11); exact Or.inr (Or.inl (h1.trans h12))]
    · rcases max_choice (x 0 * x 1 + x 1 * x 2 - x 1)
        (x 0 * x 2 + x 1 * x 2 - x 2) with h21 | h22 <;>
        [exact Or.inr (Or.inr (Or.inl (h2.trans h21)));
         exact Or.inr (Or.inr (Or.inr (h2.trans h22)))]
  rcases hch with hp | hp | hp | hp
  · rw [hp]; linarith [min_le_right 2 (x 0 + x 1 + x 2), (hx 0).1, (hx 1).1, (hx 2).1]
  · rw [hp]; linarith [min_two_add_three_le_four_thirds (hx 0) (hx 1) (hx 2)]
  · rw [hp, show x 0 + x 1 + x 2 = x 1 + x 0 + x 2 by ring]
    linarith [min_two_add_three_le_four_thirds (hx 1) (hx 0) (hx 2)]
  · rw [hp, show x 0 + x 1 + x 2 = x 2 + x 0 + x 1 by ring]
    linarith [min_two_add_three_le_four_thirds (hx 2) (hx 0) (hx 1)]

private lemma setExpectation_gen_lt_six_le_four_thirds {x : Fin 3 → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) {θ θ' : Finset (Fin 3) → ℝ} (hθ : θ ∈ marginalDistSet x)
    (hθ' : θ' ∈ pairwiseIndepDistSet x) (k : Fin 6) :
    setExpectation (submodGenFinThree k.castSucc.castSucc) θ ≤
      (4 / 3 : ℝ) * setExpectation (submodGenFinThree k.castSucc.castSucc) θ' := by
  fin_cases k
  · exact setExpectation_elemInd_le_four_thirds hx hθ hθ' 0
  · exact setExpectation_elemInd_le_four_thirds hx hθ hθ' 1
  · exact setExpectation_elemInd_le_four_thirds hx hθ hθ' 2
  · exact setExpectation_pairOrInd_le_four_thirds hx hθ hθ' (by decide : (0 : Fin 3) ≠ 1)
  · exact setExpectation_pairOrInd_le_four_thirds hx hθ hθ' (by decide : (0 : Fin 3) ≠ 2)
  · exact setExpectation_pairOrInd_le_four_thirds hx hθ hθ' (by decide : (1 : Fin 3) ≠ 2)

/-- **Ramachandra–Natarajan three-element pairwise independent correlation gap bound**:
`PairwiseIndepCorrelationGapConjectureAt 3` holds unconditionally. -/
theorem pairwiseIndepCorrelationGapConjectureAt_three :
    PairwiseIndepCorrelationGapConjectureAt 3 := by
  rw [pairwiseIndepCorrelationGapConjectureAt_iff_mul]
  intro f hf_nn hf_mono hf_sub x hx
  let f₀ : Finset (Fin 3) → ℝ := contractSetFn f ∅
  have hf_split : f = fun S ↦ f ∅ + f₀ S := by
    ext S; dsimp only [f₀]; rw [contractSetFn_empty_left]; ring
  have hle_ult : pairwiseLowerFinThree x ≤ pairwiseUpperFinThree x :=
    (pairwiseLowerFinThree_le_prod hx).trans (prod_le_pairwiseUpperFinThree hx)
  have hf₀_bound : concaveClosure f₀ x ≤ (4 / 3 : ℝ) * pairwiseIndepExt f₀ x := by
    rw [concaveClosure_le_iff hx]; intro θ hθ
    rcases le_total 0 (thirdOrderDiffFinThree f₀) with hd3 | hd3
    · obtain ⟨α, hα_nn, hα_eq⟩ := conical_decomp_fin_three_of_nonneg
        (contractSetFn_empty_right f ∅) (hf_mono.contractSetFn ∅) (hf_sub.contractSetFn ∅) hd3
      let θ_max := pairwiseDistFinThree x (pairwiseUpperFinThree x)
      have hθ_max : θ_max ∈ pairwiseIndepDistSet x :=
        pairwiseDistFinThree_mem_pairwiseIndepDistSet_iff.mpr ⟨hle_ult, le_rfl⟩
      have hle := setExpectation_le_of_conical hα_eq hα_nn
        (Fin.lastCases (setExpectation_gen_six_le_four_thirds hx hθ)
          (fun j ↦ setExpectation_gen_lt_six_le_four_thirds hx hθ hθ_max j))
      exact hle.trans (mul_le_mul_of_nonneg_left
        (le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet f₀ hθ_max) (by norm_num))
    · obtain ⟨β, hβ_nn, hβ_eq⟩ := conical_decomp_fin_three_of_nonpos
        (contractSetFn_empty_right f ∅) (hf_mono.contractSetFn ∅) (hf_sub.contractSetFn ∅) hd3
      let θ_min := pairwiseDistFinThree x (pairwiseLowerFinThree x)
      have hθ_min : θ_min ∈ pairwiseIndepDistSet x :=
        pairwiseDistFinThree_mem_pairwiseIndepDistSet_iff.mpr ⟨le_rfl, hle_ult⟩
      let ray : Fin 7 → Finset (Fin 3) → ℝ := fun k ↦
        if k.val = 6 then submodGenFinThree 7 else submodGenFinThree ⟨k.val, by omega⟩
      have hray_eq : ∀ S, f₀ S = ∑ k : Fin 7, β k * ray k S := fun S ↦ by
        dsimp only [f₀]; rw [hβ_eq S, Fin.sum_univ_six, Fin.sum_univ_seven]
        dsimp only [ray]; norm_num
      have hray_le : ∀ k : Fin 7,
          setExpectation (ray k) θ ≤ (4 / 3 : ℝ) * setExpectation (ray k) θ_min := fun k ↦ by
        fin_cases k
        · exact setExpectation_gen_lt_six_le_four_thirds hx hθ hθ_min 0
        · exact setExpectation_gen_lt_six_le_four_thirds hx hθ hθ_min 1
        · exact setExpectation_gen_lt_six_le_four_thirds hx hθ hθ_min 2
        · exact setExpectation_gen_lt_six_le_four_thirds hx hθ hθ_min 3
        · exact setExpectation_gen_lt_six_le_four_thirds hx hθ hθ_min 4
        · exact setExpectation_gen_lt_six_le_four_thirds hx hθ hθ_min 5
        · exact setExpectation_gen_seven_le_four_thirds hx hθ
      exact (setExpectation_le_of_conical hray_eq hβ_nn hray_le).trans
        (mul_le_mul_of_nonneg_left
          (le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet f₀ hθ_min) (by norm_num))
  rw [hf_split, concaveClosure_add_const_left (f ∅) f₀ hx,
    pairwiseIndepExt_add_const_left (f ∅) f₀ hx]
  linarith [hf_nn ∅]

/-- For every dimension $n \le 3$, `PairwiseIndepCorrelationGapConjectureAt n` holds. -/
theorem pairwiseIndepCorrelationGapConjectureAt_of_le_three {n : ℕ} (hn : n ≤ 3) :
    PairwiseIndepCorrelationGapConjectureAt n :=
  pairwiseIndepCorrelationGapConjectureAt_three.mono hn

/-- Sharpness in dimension $3$: no constant $c < 4/3$ satisfies
`PairwiseIndepCorrelationGapBoundAt 3 c`. -/
theorem not_pairwiseIndepCorrelationGapBoundAt_three_of_lt {c : ℝ} (hc : c < 4 / 3) :
    ¬ PairwiseIndepCorrelationGapBoundAt 3 c :=
  not_pairwiseIndepCorrelationGapBoundAt_of_two_le_of_lt (by decide : 2 ≤ 3) hc

end DimThree

end PaperLib.Optimization

end
