module

public import PaperLib.Combinatorics.BooleanFunction.CertificateComplexity

/-!
# Symmetric Boolean Functions, Maximal Constant Runs, and Complexity Formulas

This module develops symmetric functions on finite Boolean hypercubes $\iota \to \mathrm{Bool}$,
their Hamming-weight value sequences, maximal constant intervals (runs), and exact formulas for
pointwise and average sensitivity, Dahiya--Mahajan certificate complexity, and local and global
block sensitivity:

1. **Symmetric functions and Hamming-weight value sequences**: permutation invariance
   `BooleanFunction.IsSymmetric`, cardinality-of-support characterization
   `BooleanFunction.isSymmetric_iff_card_boolSupport_eq`, canonical Hamming-weight vectors
   `BooleanFunction.weightVec`, value sequences `BooleanFunction.IsWeightSeq` and
   `BooleanFunction.weightSeq`, and constant, disjunction, parity, and $\mathrm{Fin}\,2$ witnesses.
2. **Maximal constant intervals (runs)**: maximal constant subintervals
   `BooleanFunction.IsMaxConstInterval` on $\{0, \dots, n\}$, endpoint finders
   `BooleanFunction.runLeft` and `BooleanFunction.runRight`, uniqueness and covering existence, and
   minimum constant interval length `BooleanFunction.minConstIntervalLen`.
3. **Symmetric sensitivity and average sensitivity**: local sensitivity formula
   `BooleanFunction.pointwiseSensitivity_of_isWeightSeq`, hypercube sensitivity sum
   `BooleanFunction.sum_pointwiseSensitivity_of_isWeightSeq`, and binomial edge-sum formulas
   `BooleanFunction.averageSensitivity_of_isWeightSeq` and
   `BooleanFunction.averageSensitivity_of_isWeightSeq_dual`.
4. **Dahiya--Mahajan certificate formula**: pointwise certificate complexity
   `BooleanFunction.pointwiseCertificateComplexity_of_isWeightSeq` and global certificate complexity
   `BooleanFunction.certificateComplexity_of_isWeightSeq` ($n + 1 - L_{\min}$, and
   $n - L_{\min} + 1$ for non-constant functions).
5. **Symmetric local block sensitivity and run endpoint maximum**: local block sensitivity
   `BooleanFunction.pointwiseBlockSensitivity_of_isWeightSeq`, endpoint maximum
   `BooleanFunction.runBsContrib`, convexity bound
   `BooleanFunction.pointwiseBlockSensitivity_le_runBsContrib`, endpoint attainment
   `BooleanFunction.exists_pointwiseBlockSensitivity_eq_runBsContrib`, and global block
   sensitivity characterizations `BooleanFunction.blockSensitivity_le_iff_forall_isMaxConstInterval`
   and `BooleanFunction.exists_isMaxConstInterval_runBsContrib_eq_blockSensitivity`.

## Main declarations

- `BooleanFunction.IsSymmetric`, `BooleanFunction.isSymmetric_def`,
  `BooleanFunction.isSymmetric_iff`, `BooleanFunction.IsSymmetric.comp_perm`,
  `BooleanFunction.isSymmetric_iff_card_boolSupport_eq`, `BooleanFunction.weightVec`,
  `BooleanFunction.weightVec_def`, `BooleanFunction.weightVec_apply`,
  `BooleanFunction.card_boolSupport_weightVec_of_le`, `BooleanFunction.exists_card_boolSupport_eq`,
  `BooleanFunction.IsWeightSeq`, `BooleanFunction.isWeightSeq_def`,
  `BooleanFunction.isWeightSeq_iff`, `BooleanFunction.IsWeightSeq.isSymmetric`,
  `BooleanFunction.IsWeightSeq.eq_of_card_eq`, `BooleanFunction.weightSeq`,
  `BooleanFunction.weightSeq_def`, `BooleanFunction.isWeightSeq_weightSeq`,
  `BooleanFunction.exists_isWeightSeq_of_isSymmetric`, `BooleanFunction.isSymmetric_const`,
  `BooleanFunction.isSymmetric_orBool`, `BooleanFunction.isSymmetric_parity`,
  `BooleanFunction.exists_isSymmetric_fin_two`, `BooleanFunction.exists_not_isSymmetric_fin_two`.
- `BooleanFunction.IsMaxConstInterval`, `BooleanFunction.isMaxConstInterval_def`,
  `BooleanFunction.isMaxConstInterval_iff`, `BooleanFunction.IsMaxConstInterval.eq_of_mem`,
  `BooleanFunction.IsMaxConstInterval.unique_of_mem`, `BooleanFunction.runLeft`,
  `BooleanFunction.runLeft_def`, `BooleanFunction.runLeft_zero`, `BooleanFunction.runLeft_succ`,
  `BooleanFunction.runRight`, `BooleanFunction.runRight_def`, `BooleanFunction.runLeft_le`,
  `BooleanFunction.le_runRight`, `BooleanFunction.runRight_le`,
  `BooleanFunction.isMaxConstInterval_runLeft_runRight`, `BooleanFunction.minConstIntervalLen`,
  `BooleanFunction.minConstIntervalLen_def`, `BooleanFunction.minConstIntervalLen_pos`,
  `BooleanFunction.minConstIntervalLen_le_of_isMaxConstInterval`,
  `BooleanFunction.exists_isMaxConstInterval_len_eq_minConstIntervalLen`,
  `BooleanFunction.minConstIntervalLen_le_succ`.
- `BooleanFunction.pointwiseSensitivity_of_isWeightSeq`,
  `BooleanFunction.sum_pointwiseSensitivity_of_isWeightSeq`,
  `BooleanFunction.averageSensitivity_of_isWeightSeq`,
  `BooleanFunction.averageSensitivity_of_isWeightSeq_dual`,
  `BooleanFunction.pointwiseCertificateComplexity_of_isWeightSeq`,
  `BooleanFunction.pointwiseCertificateComplexity_of_isWeightSeq'`,
  `BooleanFunction.pointwiseCertificateComplexity_of_isWeightSeq_of_ne`,
  `BooleanFunction.certificateComplexity_of_isWeightSeq`,
  `BooleanFunction.certificateComplexity_of_isWeightSeq_of_ne`,
  `BooleanFunction.pointwiseBlockSensitivity_of_isWeightSeq`,
  `BooleanFunction.pointwiseBlockSensitivity_of_isWeightSeq'`, `BooleanFunction.runBsContrib`,
  `BooleanFunction.runBsContrib_def`, `BooleanFunction.pointwiseBlockSensitivity_le_runBsContrib`,
  `BooleanFunction.exists_pointwiseBlockSensitivity_eq_runBsContrib`,
  `BooleanFunction.blockSensitivity_le_iff_forall_isMaxConstInterval`,
  `BooleanFunction.exists_isMaxConstInterval_runBsContrib_eq_blockSensitivity`.

## References

* Yuan Li, Jing Zhang, *Sensitivity and Block Sensitivity of Elementary Symmetric Boolean
  Functions of Arbitrary Degree*, arXiv:2609.23781 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace BooleanFunction

open PaperLib.BooleanFunction

/-! ### Symmetric Functions and Hamming-Weight Value Sequences -/

section SymmetricDefs

/-- A function $f : (\iota \to \mathrm{Bool}) \to \alpha$ is symmetric if it is invariant under
all coordinate permutations $\sigma \in \mathrm{Sym}(\iota)$. -/
def IsSymmetric {ι α : Type*} (f : (ι → Bool) → α) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : ι → Bool), f (x ∘ σ) = f x

/-- Definitional unfolding of `BooleanFunction.IsSymmetric`. -/
lemma isSymmetric_def {ι α : Type*} (f : (ι → Bool) → α) :
    IsSymmetric f = ∀ (σ : Equiv.Perm ι) (x : ι → Bool), f (x ∘ σ) = f x := rfl

/-- Logical characterization of `BooleanFunction.IsSymmetric`. -/
@[simp, grind =]
lemma isSymmetric_iff {ι α : Type*} {f : (ι → Bool) → α} :
    IsSymmetric f ↔ ∀ (σ : Equiv.Perm ι) (x : ι → Bool), f (x ∘ σ) = f x := Iff.rfl

/-- A symmetric function is invariant under precomposition by any coordinate permutation. -/
lemma IsSymmetric.comp_perm {ι α : Type*} {f : (ι → Bool) → α} (hf : IsSymmetric f)
    (σ : Equiv.Perm ι) (x : ι → Bool) : f (x ∘ σ) = f x := hf σ x

private lemma card_boolSupport_comp_equiv {ι σ : Type*} [Fintype ι] [Fintype σ]
    (e : ι ≃ σ) (y : σ → Bool) :
    (boolSupport (y ∘ e)).card = (boolSupport y).card := by
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi; simpa [mem_boolSupport_iff] using hi
  · intro j hj; exact ⟨e.symm j, by simpa [mem_boolSupport_iff] using hj, e.apply_symm_apply j⟩

/-- On a finite index type $\iota$, a function $f : (\iota \to \mathrm{Bool}) \to \alpha$ is
symmetric if and only if $f(x)$ depends only on the Hamming weight $|S(x)|$. -/
theorem isSymmetric_iff_card_boolSupport_eq {ι α : Type*} [Fintype ι] {f : (ι → Bool) → α} :
    IsSymmetric f ↔
      ∀ x y : ι → Bool, (boolSupport x).card = (boolSupport y).card → f x = f y := by
  refine ⟨fun hf x y hxy ↦ ?_, fun h σ x ↦ h (x ∘ σ) x (card_boolSupport_comp_equiv σ x)⟩
  classical
  have hcard_in : Fintype.card {i : ι // i ∈ boolSupport x} =
      Fintype.card {i : ι // i ∈ boolSupport y} := by
    rw [Fintype.card_coe, Fintype.card_coe, hxy]
  have hcard_out : Fintype.card {i : ι // i ∉ boolSupport x} =
      Fintype.card {i : ι // i ∉ boolSupport y} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_in]
  let eIn := Fintype.equivOfCardEq hcard_in
  let eOut := Fintype.equivOfCardEq hcard_out
  let σ : Equiv.Perm ι :=
    (Equiv.sumCompl (fun i ↦ i ∈ boolSupport x)).symm.trans
      ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (fun i ↦ i ∈ boolSupport y)))
  have hyσ : y ∘ σ = x := by
    ext i
    dsimp [σ]
    by_cases hi : i ∈ boolSupport x
    · have hs : (Equiv.sumCompl (fun i ↦ i ∈ boolSupport x)).symm i = Sum.inl ⟨i, hi⟩ :=
        (Equiv.sumCompl _).symm_apply_eq.mpr rfl
      rw [hs, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl,
        mem_boolSupport_iff.mp (eIn ⟨i, hi⟩).property, mem_boolSupport_iff.mp hi]
    · have hs : (Equiv.sumCompl (fun i ↦ i ∈ boolSupport x)).symm i = Sum.inr ⟨i, hi⟩ :=
        (Equiv.sumCompl _).symm_apply_eq.mpr rfl
      rw [hs, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr,
        Bool.eq_false_iff.mpr (mt mem_boolSupport_iff.mpr (eOut ⟨i, hi⟩).property),
        Bool.eq_false_iff.mpr (mt mem_boolSupport_iff.mpr hi)]
  exact hyσ ▸ hf σ y

/-- Canonical prefix-indicator vector of Hamming weight $\min(w, n)$ on $\mathrm{Fin}\,n$, setting
coordinates $i < w$ to `true` and $i \ge w$ to `false`. -/
def weightVec (n w : ℕ) : Fin n → Bool := fun i ↦ decide ((i : ℕ) < w)

/-- Definitional unfolding of `BooleanFunction.weightVec`. -/
lemma weightVec_def (n w : ℕ) : weightVec n w = fun i : Fin n ↦ decide ((i : ℕ) < w) := rfl

/-- Coordinate evaluation of `BooleanFunction.weightVec`. -/
@[simp, grind =]
lemma weightVec_apply (n w : ℕ) (i : Fin n) : weightVec n w i = decide ((i : ℕ) < w) := rfl

/-- When $w \le n$, the canonical vector `BooleanFunction.weightVec` has Hamming weight $w$. -/
lemma card_boolSupport_weightVec_of_le {n w : ℕ} (hw : w ≤ n) :
    (boolSupport (weightVec n w)).card = w := by
  have hbij : (boolSupport (weightVec n w)).card = (Finset.range w).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro i hi
      rw [mem_boolSupport_iff, weightVec_apply, decide_eq_true_iff] at hi
      exact Finset.mem_range.mpr hi
    · intro k hk
      have hkw : k < w := Finset.mem_range.mp hk
      exact ⟨⟨k, hkw.trans_le hw⟩, by simp [mem_boolSupport_iff, hkw], rfl⟩
  rw [hbij, Finset.card_range]

/-- For every finite index type $\iota$ and weight $w \le |\iota|$, there exists a configuration
$x : \iota \to \mathrm{Bool}$ of Hamming weight $w$. -/
theorem exists_card_boolSupport_eq {ι : Type*} [Fintype ι] {w : ℕ} (hw : w ≤ Fintype.card ι) :
    ∃ x : ι → Bool, (boolSupport x).card = w := by
  classical
  obtain ⟨S, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa using hw)
  refine ⟨fun i ↦ decide (i ∈ S), ?_⟩
  have hsup : boolSupport (fun i : ι ↦ decide (i ∈ S)) = S := by ext i; simp [mem_boolSupport_iff]
  rw [hsup, hcard]

/-- Predicate asserting that $v : \mathbb{N} \to \alpha$ is a Hamming-weight value sequence for
$f : (\iota \to \mathrm{Bool}) \to \alpha$, i.e., $f(x) = v(|S(x)|)$ for all $x$. -/
def IsWeightSeq {ι α : Type*} [Fintype ι] (f : (ι → Bool) → α) (v : ℕ → α) : Prop :=
  ∀ x : ι → Bool, f x = v (boolSupport x).card

/-- Definitional unfolding of `BooleanFunction.IsWeightSeq`. -/
lemma isWeightSeq_def {ι α : Type*} [Fintype ι] (f : (ι → Bool) → α) (v : ℕ → α) :
    IsWeightSeq f v = ∀ x : ι → Bool, f x = v (boolSupport x).card := rfl

/-- Logical characterization of `BooleanFunction.IsWeightSeq`. -/
lemma isWeightSeq_iff {ι α : Type*} [Fintype ι] {f : (ι → Bool) → α} {v : ℕ → α} :
    IsWeightSeq f v ↔ ∀ x : ι → Bool, f x = v (boolSupport x).card := Iff.rfl

/-- Any function represented by a Hamming-weight value sequence is symmetric. -/
lemma IsWeightSeq.isSymmetric {ι α : Type*} [Fintype ι] {f : (ι → Bool) → α} {v : ℕ → α}
    (hf : IsWeightSeq f v) : IsSymmetric f :=
  isSymmetric_iff_card_boolSupport_eq.mpr fun x y hxy ↦ by rw [hf x, hf y, hxy]

/-- A function with a Hamming-weight value sequence takes equal values on inputs of equal
Hamming weight. -/
lemma IsWeightSeq.eq_of_card_eq {ι α : Type*} [Fintype ι] {f : (ι → Bool) → α} {v : ℕ → α}
    (hf : IsWeightSeq f v) {x y : ι → Bool} (hxy : (boolSupport x).card = (boolSupport y).card) :
    f x = f y := by rw [hf x, hf y, hxy]

/-- The canonical Hamming-weight value sequence $w \mapsto f(\mathrm{weightVec}\,n\,w)$ of a
function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \alpha$. -/
def weightSeq (n : ℕ) {α : Type*} (f : (Fin n → Bool) → α) (w : ℕ) : α := f (weightVec n w)

/-- Definitional unfolding of `BooleanFunction.weightSeq`. -/
lemma weightSeq_def (n : ℕ) {α : Type*} (f : (Fin n → Bool) → α) (w : ℕ) :
    weightSeq n f w = f (weightVec n w) := rfl

/-- For a symmetric function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \alpha$,
`BooleanFunction.weightSeq` is a Hamming-weight value sequence for $f$. -/
lemma isWeightSeq_weightSeq {n : ℕ} {α : Type*} {f : (Fin n → Bool) → α} (hf : IsSymmetric f) :
    IsWeightSeq f (weightSeq n f) := fun x ↦
  isSymmetric_iff_card_boolSupport_eq.mp hf x (weightVec n (boolSupport x).card)
    (card_boolSupport_weightVec_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))).symm

/-- Every symmetric function on a finite Boolean hypercube admits a Hamming-weight value sequence.
-/
theorem exists_isWeightSeq_of_isSymmetric {ι α : Type*} [Fintype ι] {f : (ι → Bool) → α}
    (hf : IsSymmetric f) : ∃ v : ℕ → α, IsWeightSeq f v := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun w ↦ f (weightVec (Fintype.card ι) w ∘ e), fun x ↦ ?_⟩
  have hcard : (boolSupport (weightVec (Fintype.card ι) (boolSupport x).card ∘ e)).card =
      (boolSupport x).card := by
    rw [card_boolSupport_comp_equiv e, card_boolSupport_weightVec_of_le (Finset.card_le_univ _)]
  exact isSymmetric_iff_card_boolSupport_eq.mp hf x _ hcard.symm

end SymmetricDefs

section SymmetryWitnesses

/-- Every constant function on $\iota \to \mathrm{Bool}$ is symmetric. -/
lemma isSymmetric_const {ι α : Type*} (c : α) : IsSymmetric (fun _ : ι → Bool ↦ c) :=
  fun _ _ ↦ rfl

/-- The Boolean disjunction `BooleanFunction.orBool` on any finite index type $\iota$ is symmetric.
-/
lemma isSymmetric_orBool {ι : Type*} [Fintype ι] : IsSymmetric (orBool : (ι → Bool) → Bool) := by
  have hw : IsWeightSeq (orBool : (ι → Bool) → Bool) (fun w ↦ decide (0 < w)) := fun x ↦ by
    rw [Bool.eq_iff_iff, orBool_eq_true_iff_boolSupport_nonempty, decide_eq_true_iff,
      Finset.card_pos]
  exact hw.isSymmetric

/-- The global parity function `BooleanFunction.parity` on any finite index type $\iota$ is
symmetric. -/
lemma isSymmetric_parity {ι : Type*} [Fintype ι] : IsSymmetric (parity : (ι → Bool) → Bool) :=
  isSymmetric_iff_card_boolSupport_eq.mpr fun x y hxy ↦ by rw [parity_def, parity_def, hxy]

/-- Non-vacuity witness on $\mathrm{Fin}\,2 \to \mathrm{Bool}$: there exists a symmetric Boolean
function. -/
theorem exists_isSymmetric_fin_two : ∃ f : (Fin 2 → Bool) → Bool, IsSymmetric f :=
  ⟨parity, isSymmetric_parity⟩

/-- Negative witness on $\mathrm{Fin}\,2 \to \mathrm{Bool}$: the first-coordinate dictatorship
$x \mapsto x_0$ is not symmetric. -/
theorem exists_not_isSymmetric_fin_two : ∃ f : (Fin 2 → Bool) → Bool, ¬ IsSymmetric f := by
  refine ⟨fun x ↦ x 0, fun h ↦ ?_⟩
  let x : Fin 2 → Bool := fun i ↦ decide (i = 0)
  have heq := h (Equiv.swap 0 1) x
  dsimp only at heq
  have h0 : x 0 = true := by simp [x]
  have h1 : (x ∘ Equiv.swap 0 1) 0 = false := by simp [x]
  rw [h0, h1] at heq
  exact Bool.false_ne_true heq

end SymmetryWitnesses

/-! ### Maximal Constant Intervals of Sequences -/

section MaxConstIntervals

/-- A subinterval $[a, b] \subseteq [0, n]$ is a maximal constant interval (run) of
$v : \mathbb{N} \to \alpha$ if $v$ is constant on $[a, b]$ and differs at both $a - 1$ (when
$a > 0$) and $b + 1$ (when $b < n$). -/
def IsMaxConstInterval {α : Type*} (v : ℕ → α) (n a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ n ∧ (∀ j, a ≤ j → j ≤ b → v j = v a) ∧
    (0 < a → v (a - 1) ≠ v a) ∧ (b < n → v (b + 1) ≠ v b)

/-- Definitional unfolding of `BooleanFunction.IsMaxConstInterval`. -/
lemma isMaxConstInterval_def {α : Type*} (v : ℕ → α) (n a b : ℕ) :
    IsMaxConstInterval v n a b =
      (a ≤ b ∧ b ≤ n ∧ (∀ j, a ≤ j → j ≤ b → v j = v a) ∧
        (0 < a → v (a - 1) ≠ v a) ∧ (b < n → v (b + 1) ≠ v b)) := rfl

/-- Logical characterization of `BooleanFunction.IsMaxConstInterval`. -/
lemma isMaxConstInterval_iff {α : Type*} {v : ℕ → α} {n a b : ℕ} :
    IsMaxConstInterval v n a b ↔
      a ≤ b ∧ b ≤ n ∧ (∀ j, a ≤ j → j ≤ b → v j = v a) ∧
        (0 < a → v (a - 1) ≠ v a) ∧ (b < n → v (b + 1) ≠ v b) := Iff.rfl

/-- Any two indices inside a maximal constant interval have equal values under $v$. -/
lemma IsMaxConstInterval.eq_of_mem {α : Type*} {v : ℕ → α} {n a b : ℕ}
    (h : IsMaxConstInterval v n a b) {j k : ℕ} (hja : a ≤ j) (hjb : j ≤ b)
    (hka : a ≤ k) (hkb : k ≤ b) : v j = v k :=
  (h.2.2.1 j hja hjb).trans (h.2.2.1 k hka hkb).symm

/-- Two maximal constant intervals containing a common weight $w$ must coincide. -/
theorem IsMaxConstInterval.unique_of_mem {α : Type*} {v : ℕ → α} {n a₁ b₁ a₂ b₂ w : ℕ}
    (h₁ : IsMaxConstInterval v n a₁ b₁) (h₂ : IsMaxConstInterval v n a₂ b₂)
    (ha₁ : a₁ ≤ w) (hb₁ : w ≤ b₁) (ha₂ : a₂ ≤ w) (hb₂ : w ≤ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₂.2.2.2.1 (by omega) (h₁.eq_of_mem (by omega) (by omega) (by omega) (by omega))
    · exact h₁.2.2.2.1 (by omega) (h₂.eq_of_mem (by omega) (by omega) (by omega) (by omega))
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₁.2.2.2.2 (lt_of_lt_of_le hlt h₂.2.1)
        (h₂.eq_of_mem (by omega) (by omega) (by omega) (by omega))
    · exact h₂.2.2.2.2 (lt_of_lt_of_le hgt h₁.2.1)
        (h₁.eq_of_mem (by omega) (by omega) (by omega) (by omega))

/-- Left endpoint of the maximal constant interval of $v : \mathbb{N} \to \alpha$ containing
weight $w$, defined by structural recursion. -/
def runLeft {α : Type*} [DecidableEq α] (v : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | w + 1 => if v w = v (w + 1) then runLeft v w else w + 1

/-- Pattern-matching unfolding of `BooleanFunction.runLeft`. -/
lemma runLeft_def {α : Type*} [DecidableEq α] (v : ℕ → α) (w : ℕ) :
    runLeft v w = match w with
      | 0 => 0
      | k + 1 => if v k = v (k + 1) then runLeft v k else k + 1 := by
  cases w <;> rfl

/-- At weight $0$, `BooleanFunction.runLeft` returns $0$. -/
@[simp, grind =]
lemma runLeft_zero {α : Type*} [DecidableEq α] (v : ℕ → α) : runLeft v 0 = 0 := rfl

/-- Recursive step of `BooleanFunction.runLeft`. -/
@[simp, grind =]
lemma runLeft_succ {α : Type*} [DecidableEq α] (v : ℕ → α) (w : ℕ) :
    runLeft v (w + 1) = if v w = v (w + 1) then runLeft v w else w + 1 := rfl

/-- Right endpoint of the maximal constant interval of $v : \mathbb{N} \to \alpha$ containing
weight $w$ within $[0, n]$ (defaulting to $w$ when $w > n$). -/
def runRight {α : Type*} [DecidableEq α] (v : ℕ → α) (n w : ℕ) : ℕ :=
  if hw : w ≤ n then
    ((Finset.Icc w n).filter (fun b ↦ ∀ j ∈ Finset.Icc w b, v j = v w)).max'
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hw⟩, fun j hj ↦ by
        rw [le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1]⟩⟩
  else w

/-- Definitional unfolding of `BooleanFunction.runRight`. -/
lemma runRight_def {α : Type*} [DecidableEq α] (v : ℕ → α) (n w : ℕ) :
    runRight v n w =
      if hw : w ≤ n then
        ((Finset.Icc w n).filter (fun b ↦ ∀ j ∈ Finset.Icc w b, v j = v w)).max'
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hw⟩, fun j hj ↦ by
            rw [le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1]⟩⟩
      else w := rfl

/-- `BooleanFunction.runLeft` is bounded above by $w$. -/
lemma runLeft_le {α : Type*} [DecidableEq α] (v : ℕ → α) (w : ℕ) : runLeft v w ≤ w := by
  induction w with
  | zero => simp
  | succ w ih => rw [runLeft_succ]; split_ifs <;> omega

/-- `BooleanFunction.runRight` is bounded below by $w$. -/
lemma le_runRight {α : Type*} [DecidableEq α] (v : ℕ → α) (n w : ℕ) : w ≤ runRight v n w := by
  rw [runRight_def]; split_ifs with hw
  · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hw⟩,
      fun j hj ↦ by rw [le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1]⟩)
  · exact le_rfl

/-- When $w \le n$, `BooleanFunction.runRight` is bounded above by $n$. -/
lemma runRight_le {α : Type*} [DecidableEq α] (v : ℕ → α) {n w : ℕ} (hw : w ≤ n) :
    runRight v n w ≤ n := by
  rw [runRight_def]; split_ifs
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1).2

private lemma eq_of_runLeft_le {α : Type*} [DecidableEq α] (v : ℕ → α) (w : ℕ) :
    ∀ j, runLeft v w ≤ j → j ≤ w → v j = v w := by
  induction w with
  | zero => intro j _ hj0; rw [Nat.le_zero.mp hj0]
  | succ w ih =>
    intro j hj_lo hj_hi
    rw [runLeft_succ] at hj_lo; split_ifs at hj_lo with heq
    · rcases eq_or_lt_of_le hj_hi with rfl | hlt
      · rfl
      · exact (ih j hj_lo (Nat.lt_succ_iff.mp hlt)).trans heq
    · rw [le_antisymm hj_hi hj_lo]

private lemma ne_pred_runLeft {α : Type*} [DecidableEq α] (v : ℕ → α) (w : ℕ) :
    0 < runLeft v w → v (runLeft v w - 1) ≠ v w := by
  induction w with
  | zero => intro hpos; simp at hpos
  | succ w ih =>
    rw [runLeft_succ]; split_ifs with heq
    · intro hpos; rw [← heq]; exact ih hpos
    · intro _; simpa using heq

private lemma eq_of_le_runRight {α : Type*} [DecidableEq α] (v : ℕ → α) {n w : ℕ} (hw : w ≤ n) :
    ∀ j, w ≤ j → j ≤ runRight v n w → v j = v w := by
  intro j hj_lo hj_hi
  rw [runRight_def] at hj_hi
  split_ifs at hj_hi
  let S := (Finset.Icc w n).filter (fun b ↦ ∀ k ∈ Finset.Icc w b, v k = v w)
  have hmem : S.max' ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hw⟩,
      fun k hk ↦ by rw [le_antisymm (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1]⟩⟩ ∈ S :=
    Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 j (Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩)

private lemma ne_succ_runRight {α : Type*} [DecidableEq α] (v : ℕ → α) {n w : ℕ} (hw : w ≤ n) :
    runRight v n w < n → v (runRight v n w + 1) ≠ v w := by
  intro hlt heq
  have hb_in : runRight v n w + 1 ∈
      (Finset.Icc w n).filter (fun c ↦ ∀ j ∈ Finset.Icc w c, v j = v w) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(le_runRight v n w).trans (Nat.le_succ _), hlt⟩, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hjlt
    · exact heq
    · exact eq_of_le_runRight v hw j (Finset.mem_Icc.mp hj).1 (Nat.lt_succ_iff.mp hjlt)
  have hle : runRight v n w + 1 ≤ runRight v n w := by
    conv_rhs => rw [runRight_def]
    split_ifs
    exact Finset.le_max' _ _ hb_in
  omega

/-- For any $w \le n$, `[runLeft v w, runRight v n w]` is a maximal constant interval of $v$ on
$[0, n]$. -/
theorem isMaxConstInterval_runLeft_runRight {α : Type*} [DecidableEq α] (v : ℕ → α) {n w : ℕ}
    (hw : w ≤ n) : IsMaxConstInterval v n (runLeft v w) (runRight v n w) := by
  have ha_le : runLeft v w ≤ w := runLeft_le v w
  have hw_le : w ≤ runRight v n w := le_runRight v n w
  have hvw : ∀ j, runLeft v w ≤ j → j ≤ runRight v n w → v j = v w := fun j hlo hhi ↦
    (le_total j w).elim (fun hjw ↦ eq_of_runLeft_le v w j hlo hjw)
      (fun hwj ↦ eq_of_le_runRight v hw j hwj hhi)
  have hva : v (runLeft v w) = v w := hvw _ le_rfl (ha_le.trans hw_le)
  have hvb : v (runRight v n w) = v w := hvw _ (ha_le.trans hw_le) le_rfl
  refine ⟨ha_le.trans hw_le, runRight_le v hw, fun j hlo hhi ↦ (hvw j hlo hhi).trans hva.symm,
    fun hpos ↦ hva ▸ ne_pred_runLeft v w hpos, fun hlt ↦ hvb ▸ ne_succ_runRight v hw hlt⟩

/-- Minimum length $b - a + 1$ of a maximal constant interval $[a, b] \subseteq [0, n]$ of
$v : \mathbb{N} \to \alpha$. -/
def minConstIntervalLen {α : Type*} [DecidableEq α] (v : ℕ → α) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).image (fun w ↦ runRight v n w - runLeft v w + 1)).min'
    ⟨runRight v n 0 - runLeft v 0 + 1,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩

/-- Definitional unfolding of `BooleanFunction.minConstIntervalLen`. -/
lemma minConstIntervalLen_def {α : Type*} [DecidableEq α] (v : ℕ → α) (n : ℕ) :
    minConstIntervalLen v n =
      ((Finset.range (n + 1)).image (fun w ↦ runRight v n w - runLeft v w + 1)).min'
        ⟨runRight v n 0 - runLeft v 0 + 1,
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩ :=
  rfl

/-- Every maximal constant interval has length at least $1$, so
`BooleanFunction.minConstIntervalLen` is strictly positive. -/
lemma minConstIntervalLen_pos {α : Type*} [DecidableEq α] (v : ℕ → α) (n : ℕ) :
    0 < minConstIntervalLen v n := by
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((Finset.range (n + 1)).image (fun w ↦ runRight v n w - runLeft v w + 1))
    ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩)
  rw [minConstIntervalLen_def, ← hw]
  exact Nat.succ_pos _

/-- Any maximal constant interval $[a, b] \subseteq [0, n]$ has length at least
`BooleanFunction.minConstIntervalLen`. -/
lemma minConstIntervalLen_le_of_isMaxConstInterval {α : Type*} [DecidableEq α] {v : ℕ → α}
    {n a b : ℕ} (h : IsMaxConstInterval v n a b) :
    minConstIntervalLen v n ≤ b - a + 1 := by
  have han : a ≤ n := h.1.trans h.2.1
  obtain ⟨ha, hb⟩ := (isMaxConstInterval_runLeft_runRight v han).unique_of_mem h
    (runLeft_le v a) (le_runRight v n a) le_rfl h.1
  rw [minConstIntervalLen_def]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le han), by rw [ha, hb]⟩)

/-- There exists a maximal constant interval $[a, b] \subseteq [0, n]$ attaining
`BooleanFunction.minConstIntervalLen`. -/
theorem exists_isMaxConstInterval_len_eq_minConstIntervalLen {α : Type*} [DecidableEq α]
    (v : ℕ → α) (n : ℕ) :
    ∃ a b : ℕ, IsMaxConstInterval v n a b ∧ b - a + 1 = minConstIntervalLen v n := by
  have hmem := Finset.min'_mem
    ((Finset.range (n + 1)).image (fun w ↦ runRight v n w - runLeft v w + 1))
    ⟨runRight v n 0 - runLeft v 0 + 1,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hmem
  exact ⟨runLeft v w, runRight v n w,
    isMaxConstInterval_runLeft_runRight v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw_mem)), hw_eq⟩

/-- `BooleanFunction.minConstIntervalLen` on $[0, n]$ is at most $n + 1$. -/
lemma minConstIntervalLen_le_succ {α : Type*} [DecidableEq α] (v : ℕ → α) (n : ℕ) :
    minConstIntervalLen v n ≤ n + 1 := by
  obtain ⟨a, b, hab, hlen⟩ := exists_isMaxConstInterval_len_eq_minConstIntervalLen v n
  have hbn : b ≤ n := hab.2.1
  omega

end MaxConstIntervals

/-! ### Symmetric Sensitivity and Average Sensitivity -/

section SymmetricSensitivity

private lemma card_boolSupport_flipCoord_of_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → Bool} {i : ι} (hxi : x i = true) :
    0 < (boolSupport x).card ∧
      (boolSupport (flipCoord i x)).card = (boolSupport x).card - 1 := by
  have hi : i ∈ boolSupport x := mem_boolSupport_iff.mpr hxi
  have hsup : boolSupport (flipCoord i x) = (boolSupport x).erase i := by
    ext j; rw [mem_boolSupport_iff, Finset.mem_erase, mem_boolSupport_iff]
    by_cases hij : j = i
    · subst hij; simp [flipCoord_same, hxi]
    · simp [hij, flipCoord_of_ne x hij]
  rw [hsup, Finset.card_erase_of_mem hi]
  exact ⟨Finset.card_pos.mpr ⟨i, hi⟩, rfl⟩

private lemma card_boolSupport_flipCoord_of_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → Bool} {i : ι} (hxi : x i = false) :
    (boolSupport x).card < Fintype.card ι ∧
      (boolSupport (flipCoord i x)).card = (boolSupport x).card + 1 := by
  have hi : i ∉ boolSupport x := fun h ↦ by
    rw [mem_boolSupport_iff, hxi] at h; exact Bool.false_ne_true h
  have hsup : boolSupport (flipCoord i x) = insert i (boolSupport x) := by
    ext j; rw [mem_boolSupport_iff, Finset.mem_insert, mem_boolSupport_iff]
    by_cases hij : j = i
    · subst hij; simp [flipCoord_same, hxi]
    · simp [hij, flipCoord_of_ne x hij]
  have hlt : (boolSupport x).card < Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hu ↦
      hi (hu.symm ▸ Finset.mem_univ i))
  rw [hsup, Finset.card_insert_of_notMem hi]
  exact ⟨hlt, rfl⟩

/-- **Local Sensitivity Formula for Symmetric Functions**: if $f$ has weight sequence $v$ and
$x$ has Hamming weight $j = |S(x)|$, then $s(f, x) = j \cdot \mathbf{1}_{j > 0,\, v_j \ne v_{j-1}} +
(|\iota| - j) \cdot \mathbf{1}_{j < |\iota|,\, v_j \ne v_{j+1}}$. -/
theorem pointwiseSensitivity_of_isWeightSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    (x : ι → Bool) :
    pointwiseSensitivity f x =
      (if 0 < (boolSupport x).card ∧ v (boolSupport x).card ≠ v ((boolSupport x).card - 1)
        then (boolSupport x).card else 0) +
      (if (boolSupport x).card < Fintype.card ι ∧
          v (boolSupport x).card ≠ v ((boolSupport x).card + 1)
        then Fintype.card ι - (boolSupport x).card else 0) := by
  have hpart : (sensitiveCoords f x ∩ boolSupport x).card +
      (sensitiveCoords f x \ boolSupport x).card = pointwiseSensitivity f x := by
    rw [pointwiseSensitivity_def, Finset.card_inter_add_card_sdiff]
  have hA : (sensitiveCoords f x ∩ boolSupport x).card =
      if 0 < (boolSupport x).card ∧ v (boolSupport x).card ≠ v ((boolSupport x).card - 1)
        then (boolSupport x).card else 0 := by
    split_ifs with hcond
    · refine congrArg Finset.card (Finset.inter_eq_right.mpr fun i hi ↦ ?_)
      rw [mem_sensitiveCoords_iff, hf x, hf (flipCoord i x),
        (card_boolSupport_flipCoord_of_true (mem_boolSupport_iff.mp hi)).2]
      exact hcond.2
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_)
      obtain ⟨hs, hS⟩ := Finset.mem_inter.mp hi
      obtain ⟨hpos, hcard⟩ := card_boolSupport_flipCoord_of_true (mem_boolSupport_iff.mp hS)
      rw [mem_sensitiveCoords_iff, hf x, hf (flipCoord i x), hcard] at hs
      exact hcond ⟨hpos, hs⟩
  have hB : (sensitiveCoords f x \ boolSupport x).card =
      if (boolSupport x).card < Fintype.card ι ∧
          v (boolSupport x).card ≠ v ((boolSupport x).card + 1)
        then Fintype.card ι - (boolSupport x).card else 0 := by
    split_ifs with hcond
    · have hsub : sensitiveCoords f x \ boolSupport x = Finset.univ \ boolSupport x := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_sensitiveCoords_iff]
        refine ⟨fun h ↦ h.2, fun hi ↦ ⟨?_, hi⟩⟩
        have hxi : x i = false := Bool.eq_false_iff.mpr (mt mem_boolSupport_iff.mpr hi)
        rw [hf x, hf (flipCoord i x), (card_boolSupport_flipCoord_of_false hxi).2]
        exact hcond.2
      rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_)
      obtain ⟨hs, hS⟩ := Finset.mem_sdiff.mp hi
      have hxi : x i = false := Bool.eq_false_iff.mpr (mt mem_boolSupport_iff.mpr hS)
      obtain ⟨hlt, hcard⟩ := card_boolSupport_flipCoord_of_false hxi
      rw [mem_sensitiveCoords_iff, hf x, hf (flipCoord i x), hcard] at hs
      exact hcond ⟨hlt, hs⟩
  rw [← hpart, hA, hB]

private lemma card_filter_card_boolSupport_eq_and_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {k : ℕ} (hk1 : 1 ≤ k) :
    (Finset.univ.filter (fun x : ι → Bool ↦ (boolSupport x).card = k ∧ x i = true)).card =
      (Fintype.card ι - 1).choose (k - 1) := by
  have hbij :
      (Finset.univ.filter (fun x : ι → Bool ↦ (boolSupport x).card = k ∧ x i = true)).card =
        ((Finset.univ.erase i).powersetCard (k - 1)).card := by
    refine Finset.card_bij' (fun x _ ↦ (boolSupport x).erase i)
      (fun A _ j ↦ decide (j ∈ insert i A)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, hcard, hxi⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem (mem_boolSupport_iff.mpr hxi), hcard]
    · intro A hA
      obtain ⟨hsub, hcardA⟩ := Finset.mem_powersetCard.mp hA
      have hiA : i ∉ A := fun hiA ↦ (Finset.mem_erase.mp (hsub hiA)).1 rfl
      have hsup : boolSupport (fun j : ι ↦ decide (j ∈ insert i A)) = insert i A := by
        ext j; simp [mem_boolSupport_iff]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp⟩
      rw [hsup, Finset.card_insert_of_notMem hiA, hcardA, Nat.sub_add_cancel hk1]
    · intro x hx
      have hi : i ∈ boolSupport x := mem_boolSupport_iff.mpr (Finset.mem_filter.mp hx).2.2
      ext j
      rw [Finset.insert_erase hi]
      by_cases hxj : x j = true <;> simp [hxj, mem_boolSupport_iff]
    · intro A hA
      have hiA : i ∉ A := fun hiA ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA).1 hiA)).1 rfl
      have hsup : boolSupport (fun j : ι ↦ decide (j ∈ insert i A)) = insert i A := by
        ext j; simp [mem_boolSupport_iff]
      rw [hsup, Finset.erase_insert hiA]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

/-- **Hypercube Sensitivity Sum Formula for Symmetric Functions**: summing $s(f, x)$ over the
hypercube counts each boundary level $k \in \{1, \dots, |\iota|\}$ with $v_{k-1} \ne v_k$ twice
with multiplicity $k \binom{|\iota|}{k}$. -/
theorem sum_pointwiseSensitivity_of_isWeightSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v) :
    ∑ x : ι → Bool, pointwiseSensitivity f x =
      2 * ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        if v (k - 1) ≠ v k then k * (Fintype.card ι).choose k else 0 := by
  rw [sum_pointwiseSensitivity_eq_two_mul_sum_card_filter]
  congr 1
  have hcol : ∀ i : ι,
      (Finset.univ.filter (fun x : ι → Bool ↦ x i = true ∧ f x ≠ f (flipCoord i x))).card =
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          if v (k - 1) ≠ v k then (Fintype.card ι - 1).choose (k - 1) else 0 := fun i ↦ by
    have hmap : ∀ x ∈ Finset.univ.filter
        (fun x : ι → Bool ↦ x i = true ∧ f x ≠ f (flipCoord i x)),
        (boolSupport x).card ∈ Finset.Icc 1 (Fintype.card ι) := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr
        ⟨i, mem_boolSupport_iff.mpr (Finset.mem_filter.mp hx).2.1⟩, Finset.card_le_univ _⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    split_ifs with hvk
    · rw [← card_filter_card_boolSupport_eq_and_true i hk1]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨hxi, _⟩, hcard⟩ ↦ ⟨hcard, hxi⟩, fun ⟨hcard, hxi⟩ ↦ ⟨⟨hxi, ?_⟩, hcard⟩⟩
      rw [hf x, hf (flipCoord i x), (card_boolSupport_flipCoord_of_true hxi).2, hcard]
      exact hvk.symm
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx hcard ↦ ?_)
      obtain ⟨_, hxi, hne⟩ := Finset.mem_filter.mp hx
      rw [hf x, hf (flipCoord i x), (card_boolSupport_flipCoord_of_true hxi).2, hcard] at hne
      exact hvk hne.symm
  simp_rw [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  split_ifs with hvk
  · have hbinom := Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (k - 1)
    rw [Nat.sub_add_cancel (hk1.trans hkn), Nat.sub_add_cancel hk1] at hbinom
    linarith
  · ring

/-- **Average Sensitivity Formula for Symmetric Functions**:
$\mathrm{as}(f) = 2^{1 - |\iota|} \sum_{k=1}^{|\iota|} \mathbf{1}_{v_{k-1} \ne v_k}\, k
\binom{|\iota|}{k}$. -/
theorem averageSensitivity_of_isWeightSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v) :
    averageSensitivity f =
      (2 : ℝ) ^ (1 - (Fintype.card ι : ℤ)) *
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          if v (k - 1) ≠ v k then ((k * (Fintype.card ι).choose k : ℕ) : ℝ) else 0 := by
  have hsum : (∑ x : ι → Bool, (pointwiseSensitivity f x : ℝ)) =
      2 * ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        if v (k - 1) ≠ v k then ((k * (Fintype.card ι).choose k : ℕ) : ℝ) else 0 := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (sum_pointwiseSensitivity_of_isWeightSeq hf)
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, apply_ite, Nat.cast_zero] at hnat ⊢
    exact hnat
  rw [averageSensitivity_eq_two_pow_neg_mul_sum, hsum, ← mul_assoc,
    show (2 : ℝ) ^ (-(Fintype.card ι : ℤ)) * 2 =
      (2 : ℝ) ^ (-(Fintype.card ι : ℤ)) * (2 : ℝ) ^ (1 : ℤ) by rw [zpow_one],
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show -(Fintype.card ι : ℤ) + 1 = 1 - (Fintype.card ι : ℤ) by ring]

/-- Dual binomial form of `BooleanFunction.averageSensitivity_of_isWeightSeq`:
$\mathrm{as}(f) = 2^{1 - |\iota|} \sum_{k=1}^{|\iota|} \mathbf{1}_{v_{k-1} \ne v_k}\,
(|\iota| - k + 1) \binom{|\iota|}{k - 1}$. -/
theorem averageSensitivity_of_isWeightSeq_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v) :
    averageSensitivity f =
      (2 : ℝ) ^ (1 - (Fintype.card ι : ℤ)) *
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          if v (k - 1) ≠ v k then
            (((Fintype.card ι - k + 1) * (Fintype.card ι).choose (k - 1) : ℕ) : ℝ)
          else 0 := by
  rw [averageSensitivity_of_isWeightSeq hf]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  split_ifs with hvk
  · have hch := Nat.choose_succ_right_eq (Fintype.card ι) (k - 1)
    rw [Nat.sub_add_cancel hk1, show Fintype.card ι - (k - 1) = Fintype.card ι - k + 1 by omega]
      at hch
    rw [show k * (Fintype.card ι).choose k =
      (Fintype.card ι - k + 1) * (Fintype.card ι).choose (k - 1) by linarith]
  · rfl

end SymmetricSensitivity

/-! ### Dahiya–Mahajan Certificate Formula -/

section SymmetricCertificates

private lemma boolSupport_flipBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (x : ι → Bool) :
    boolSupport (flipBlock B x) = (boolSupport x \ B) ∪ (B \ boolSupport x) := by
  ext i
  simp only [mem_boolSupport_iff, Finset.mem_union, Finset.mem_sdiff, flipBlock_apply]
  by_cases hiB : i ∈ B <;> cases hxi : x i <;> simp [hiB]

private lemma card_boolSupport_flipBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (x : ι → Bool) :
    (boolSupport (flipBlock B x)).card =
      (boolSupport x).card - (B ∩ boolSupport x).card + (B \ boolSupport x).card := by
  have hdisj : Disjoint (boolSupport x \ B) (B \ boolSupport x) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hcard := Finset.card_inter_add_card_sdiff (boolSupport x) B
  rw [Finset.inter_comm] at hcard
  rw [boolSupport_flipBlock, Finset.card_union_of_disjoint hdisj,
    show (boolSupport x \ B).card = (boolSupport x).card - (B ∩ boolSupport x).card by omega]

private lemma card_boolSupport_flipBlock_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset ι} {x : ι → Bool} (hB : B ⊆ boolSupport x) :
    (boolSupport (flipBlock B x)).card = (boolSupport x).card - B.card := by
  rw [card_boolSupport_flipBlock, Finset.inter_eq_left.mpr hB,
    Finset.sdiff_eq_empty_iff_subset.mpr hB, Finset.card_empty, add_zero]

private lemma card_boolSupport_flipBlock_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset ι} {x : ι → Bool} (hB : Disjoint B (boolSupport x)) :
    (boolSupport (flipBlock B x)).card = (boolSupport x).card + B.card := by
  rw [card_boolSupport_flipBlock, Finset.disjoint_iff_inter_eq_empty.mp hB,
    Finset.sdiff_eq_self_iff_disjoint.mpr hB, Finset.card_empty, Nat.sub_zero]

/-- **Dahiya--Mahajan Pointwise Certificate Formula**: if $f$ has weight sequence $v$ and $x$ has
Hamming weight $w \in [a, b]$ in a maximal constant interval $[a, b] \subseteq [0, |\iota|]$,
then $C(f, x) = a + (|\iota| - b)$. -/
theorem pointwiseCertificateComplexity_of_isWeightSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {a b : ℕ} (hab : IsMaxConstInterval v (Fintype.card ι) a b) {x : ι → Bool}
    (hax : a ≤ (boolSupport x).card) (hxb : (boolSupport x).card ≤ b) :
    pointwiseCertificateComplexity f x = a + (Fintype.card ι - b) := by
  have hUcard : (Finset.univ \ boolSupport x).card = Fintype.card ι - (boolSupport x).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hbn : b ≤ Fintype.card ι := hab.2.1
  refine le_antisymm ?_ ?_
  · obtain ⟨C₁, hC₁S, hC₁card⟩ := Finset.exists_subset_card_eq hax
    obtain ⟨C₂, hC₂U, hC₂card⟩ := Finset.exists_subset_card_eq (by rw [hUcard]; omega :
      Fintype.card ι - b ≤ (Finset.univ \ boolSupport x).card)
    have hdisj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      (Finset.mem_sdiff.mp (hC₂U hi₂)).2 (hC₁S hi₁)
    have hcert : IsCertificate f x (C₁ ∪ C₂) := fun y hy ↦ by
      have hy_lo : a ≤ (boolSupport y).card := hC₁card ▸ Finset.card_le_card fun i hi ↦
        mem_boolSupport_iff.mpr ((hy i (Finset.mem_union_left C₂ hi)).trans
          (mem_boolSupport_iff.mp (hC₁S hi)))
      have hy_hi : (boolSupport y).card ≤ b := by
        have hdisj_y : Disjoint C₂ (boolSupport y) := Finset.disjoint_left.mpr fun i hi₂ hiy ↦
          (Finset.mem_sdiff.mp (hC₂U hi₂)).2 (mem_boolSupport_iff.mpr
            ((hy i (Finset.mem_union_right C₁ hi₂)).symm.trans (mem_boolSupport_iff.mp hiy)))
        have hcard_le := Finset.card_le_card
          (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj_y.symm⟩)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C₂), Finset.card_univ, hC₂card]
          at hcard_le
        omega
      rw [hf y, hf x]
      exact hab.eq_of_mem hy_lo hy_hi hax hxb
    exact (pointwiseCertificateComplexity_le_of_isCertificate hcert).trans_eq
      (by rw [Finset.card_union_of_disjoint hdisj, hC₁card, hC₂card])
  · refine le_pointwiseCertificateComplexity_iff.mpr fun C hC ↦ ?_
    have hCpart := Finset.card_inter_add_card_sdiff C (boolSupport x)
    have ha_le : a ≤ (C ∩ boolSupport x).card := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        by_contra! hlt
        have hSC := Finset.card_inter_add_card_sdiff (boolSupport x) C
        rw [Finset.inter_comm] at hSC
        obtain ⟨D₁, hD₁sub, hD₁card⟩ := Finset.exists_subset_card_eq (by omega :
          (boolSupport x).card - a + 1 ≤ (boolSupport x \ C).card)
        have hfeq : f (flipBlock D₁ x) = f x := hC (flipBlock D₁ x) fun i hiC ↦
          flipBlock_of_notMem x fun hiD ↦ (Finset.mem_sdiff.mp (hD₁sub hiD)).2 hiC
        have hsup : (boolSupport (flipBlock D₁ x)).card = a - 1 := by
          rw [card_boolSupport_flipBlock_of_subset (hD₁sub.trans Finset.sdiff_subset), hD₁card]
          omega
        rw [hf (flipBlock D₁ x), hf x, hsup] at hfeq
        exact hab.2.2.2.1 ha_pos (hfeq.trans (hab.eq_of_mem hax hxb le_rfl hab.1))
    have hnb_le : Fintype.card ι - b ≤ (C \ boolSupport x).card := by
      by_cases hbn_eq : b = Fintype.card ι
      · simp [hbn_eq]
      · have hbn_lt : b < Fintype.card ι := lt_of_le_of_ne hbn hbn_eq
        by_contra! hlt
        have hUC := Finset.card_inter_add_card_sdiff (Finset.univ \ boolSupport x) C
        have hCU : (Finset.univ \ boolSupport x) ∩ C = C \ boolSupport x := by
          ext i; simp [Finset.mem_inter, Finset.mem_sdiff, and_comm]
        rw [hCU, hUcard] at hUC
        obtain ⟨D₂, hD₂sub, hD₂card⟩ := Finset.exists_subset_card_eq (by omega :
          b - (boolSupport x).card + 1 ≤ ((Finset.univ \ boolSupport x) \ C).card)
        have hD₂disj : Disjoint D₂ (boolSupport x) := Finset.disjoint_left.mpr fun i hiD hiS ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hD₂sub hiD)).1).2 hiS
        have hfeq : f (flipBlock D₂ x) = f x := hC (flipBlock D₂ x) fun i hiC ↦
          flipBlock_of_notMem x fun hiD ↦ (Finset.mem_sdiff.mp (hD₂sub hiD)).2 hiC
        have hsup : (boolSupport (flipBlock D₂ x)).card = b + 1 := by
          rw [card_boolSupport_flipBlock_of_disjoint hD₂disj, hD₂card]
          omega
        rw [hf (flipBlock D₂ x), hf x, hsup] at hfeq
        exact hab.2.2.2.2 hbn_lt (hfeq.trans (hab.eq_of_mem hax hxb hab.1 le_rfl))
    omega

/-- Run-length form of `BooleanFunction.pointwiseCertificateComplexity_of_isWeightSeq`:
$C(f, x) = |\iota| + 1 - (b - a + 1)$ (guarding $\mathbb{N}$-subtraction when $b - a + 1 =
|\iota| + 1$). -/
theorem pointwiseCertificateComplexity_of_isWeightSeq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {a b : ℕ} (hab : IsMaxConstInterval v (Fintype.card ι) a b) {x : ι → Bool}
    (hax : a ≤ (boolSupport x).card) (hxb : (boolSupport x).card ≤ b) :
    pointwiseCertificateComplexity f x = Fintype.card ι + 1 - (b - a + 1) := by
  rw [pointwiseCertificateComplexity_of_isWeightSeq hf hab hax hxb]
  have ha_le : a ≤ b := hab.1
  have hb_le : b ≤ Fintype.card ι := hab.2.1
  omega

/-- For a function $f$ with weight sequence $v$ and a configuration $x$ whose Hamming weight lies
in a non-trivial maximal constant interval $[a, b] \subseteq [0, |\iota|]$ ($0 < a$ or
$b < |\iota|$), $C(f, x) = |\iota| - (b - a + 1) + 1$. -/
theorem pointwiseCertificateComplexity_of_isWeightSeq_of_ne {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α}
    (hf : IsWeightSeq f v) {a b : ℕ} (hab : IsMaxConstInterval v (Fintype.card ι) a b)
    (hne : 0 < a ∨ b < Fintype.card ι) {x : ι → Bool}
    (hax : a ≤ (boolSupport x).card) (hxb : (boolSupport x).card ≤ b) :
    pointwiseCertificateComplexity f x = Fintype.card ι - (b - a + 1) + 1 := by
  rw [pointwiseCertificateComplexity_of_isWeightSeq' hf hab hax hxb]
  have ha_le : a ≤ b := hab.1
  have hb_le : b ≤ Fintype.card ι := hab.2.1
  omega

/-- **Dahiya--Mahajan Global Certificate Formula**: for any function $f$ with weight sequence $v$,
$C(f) = |\iota| + 1 - L_{\min}(v, |\iota|)$. -/
theorem certificateComplexity_of_isWeightSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v) :
    certificateComplexity f =
      Fintype.card ι + 1 - minConstIntervalLen v (Fintype.card ι) := by
  refine le_antisymm ?_ ?_
  · refine certificateComplexity_le_iff.mpr fun x ↦ ?_
    have hab := isMaxConstInterval_runLeft_runRight v (Finset.card_le_univ (boolSupport x))
    rw [pointwiseCertificateComplexity_of_isWeightSeq' hf hab (runLeft_le v _) (le_runRight v _ _)]
    exact Nat.sub_le_sub_left (minConstIntervalLen_le_of_isMaxConstInterval hab) _
  · obtain ⟨a, b, hab, hlen⟩ :=
      exists_isMaxConstInterval_len_eq_minConstIntervalLen v (Fintype.card ι)
    obtain ⟨x, hx⟩ := exists_card_boolSupport_eq (ι := ι) (hab.1.trans hab.2.1)
    have hpt := pointwiseCertificateComplexity_of_isWeightSeq' hf hab (hx ▸ le_rfl) (hx ▸ hab.1)
    rw [hlen] at hpt
    exact hpt ▸ pointwiseCertificateComplexity_le_certificateComplexity f x

/-- For any non-constant function $f$ with weight sequence $v$,
$C(f) = |\iota| - L_{\min}(v, |\iota|) + 1$. -/
theorem certificateComplexity_of_isWeightSeq_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    (hne : ∃ x y : ι → Bool, f x ≠ f y) :
    certificateComplexity f =
      Fintype.card ι - minConstIntervalLen v (Fintype.card ι) + 1 := by
  obtain ⟨a, b, hab, hlen⟩ :=
    exists_isMaxConstInterval_len_eq_minConstIntervalLen v (Fintype.card ι)
  have hlt : minConstIntervalLen v (Fintype.card ι) ≤ Fintype.card ι := by
    by_contra! hgt
    have hle := minConstIntervalLen_le_succ v (Fintype.card ι)
    have ha_le : a ≤ b := hab.1
    have hb_le : b ≤ Fintype.card ι := hab.2.1
    have ha0 : a = 0 := by omega
    have hb_eq : b = Fintype.card ι := by omega
    obtain ⟨x, y, hxy⟩ := hne
    apply hxy
    rw [hf x, hf y]
    exact hab.eq_of_mem (ha0 ▸ Nat.zero_le _) (hb_eq ▸ Finset.card_le_univ _)
      (ha0 ▸ Nat.zero_le _) (hb_eq ▸ Finset.card_le_univ _)
  rw [certificateComplexity_of_isWeightSeq hf]
  omega

end SymmetricCertificates

/-! ### Symmetric Local Block Sensitivity and Run Endpoint Maximum -/

section SymmetricBlockSensitivity

private lemma exists_pairwiseDisjoint_subsets_card_mul {ι : Type*} {k : ℕ} (hk : 0 < k) :
    ∀ (m : ℕ) (T : Finset ι), m * k ≤ T.card →
      ∃ ℱ : Finset (Finset ι),
        ℱ.card = m ∧ (∀ B ∈ ℱ, B ⊆ T ∧ B.card = k) ∧
          (∀ B₁ ∈ ℱ, ∀ B₂ ∈ ℱ, B₁ ≠ B₂ → Disjoint B₁ B₂)
  | 0, _, _ => ⟨∅, by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | m + 1, T, hm => by
    classical
    have hk_le : k ≤ T.card := (Nat.le_mul_of_pos_left k (Nat.succ_pos m)).trans hm
    obtain ⟨B, hBT, hBk⟩ := Finset.exists_subset_card_eq hk_le
    have hT' : m * k ≤ (T \ B).card := by
      rw [Finset.card_sdiff_of_subset hBT, hBk]; exact Nat.le_sub_of_add_le (by linarith)
    obtain ⟨ℱ', hcard', hsub', hdisj'⟩ := exists_pairwiseDisjoint_subsets_card_mul hk m (T \ B) hT'
    have hB_notMem : B ∉ ℱ' := fun hmem ↦ by
      obtain ⟨i, hiB⟩ := Finset.card_pos.mp (hBk ▸ hk)
      exact (Finset.mem_sdiff.mp ((hsub' B hmem).1 hiB)).2 hiB
    refine ⟨insert B ℱ', Finset.card_insert_of_notMem hB_notMem ▸ hcard' ▸ rfl, fun C hC ↦ ?_,
      fun C₁ hC₁ C₂ hC₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact ⟨hBT, hBk⟩
      · exact ⟨(hsub' C hC').1.trans Finset.sdiff_subset, (hsub' C hC').2⟩
    · rcases Finset.mem_insert.mp hC₁ with rfl | hC₁' <;>
        rcases Finset.mem_insert.mp hC₂ with rfl | hC₂'
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          (Finset.mem_sdiff.mp ((hsub' C₂ hC₂').1 hi₂)).2 hi₁
      · exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          (Finset.mem_sdiff.mp ((hsub' C₁ hC₁').1 hi₁)).2 hi₂
      · exact hdisj' C₁ hC₁' C₂ hC₂' hne

private lemma exists_pairwiseDisjoint_subsets_card {ι : Type*} (T : Finset ι) {k : ℕ}
    (hk : 0 < k) :
    ∃ ℱ : Finset (Finset ι),
      ℱ.card = T.card / k ∧ (∀ B ∈ ℱ, B ⊆ T ∧ B.card = k) ∧
        (∀ B₁ ∈ ℱ, ∀ B₂ ∈ ℱ, B₁ ≠ B₂ → Disjoint B₁ B₂) :=
  exists_pairwiseDisjoint_subsets_card_mul hk (T.card / k) T (Nat.div_mul_le_self T.card k)

/-- **Local Block Sensitivity Formula for Symmetric Functions**: if $f$ has weight sequence $v$
and $x$ has Hamming weight $w \in [a, b]$ in a maximal constant interval $[a, b] \subseteq [0,
|\iota|]$, then $\mathrm{bs}(f, x) = \mathbf{1}_{a > 0}\lfloor w / (w - a + 1)\rfloor +
\mathbf{1}_{b < |\iota|}\lfloor (|\iota| - w) / (b - w + 1)\rfloor$. -/
theorem pointwiseBlockSensitivity_of_isWeightSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {a b : ℕ} (hab : IsMaxConstInterval v (Fintype.card ι) a b) {x : ι → Bool}
    (hax : a ≤ (boolSupport x).card) (hxb : (boolSupport x).card ≤ b) :
    pointwiseBlockSensitivity f x =
      (if a = 0 then 0 else (boolSupport x).card / ((boolSupport x).card - a + 1)) +
      (if b = Fintype.card ι then 0
        else (Fintype.card ι - (boolSupport x).card) / (b - (boolSupport x).card + 1)) := by
  have hUcard : (Finset.univ \ boolSupport x).card = Fintype.card ι - (boolSupport x).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hbn : b ≤ Fintype.card ι := hab.2.1
  refine le_antisymm ?_ ?_
  · refine pointwiseBlockSensitivity_le_iff.mpr fun ℬ hℬ ↦ ?_
    let ℬ_down := ℬ.filter (fun B ↦ (boolSupport (flipBlock B x)).card < a)
    let ℬ_up := ℬ.filter (fun B ↦ b < (boolSupport (flipBlock B x)).card)
    have hcov : ℬ ⊆ ℬ_down ∪ ℬ_up := fun B hB ↦ by
      have hne := hℬ.1 B hB
      rw [hf x, hf (flipBlock B x)] at hne
      have hout : (boolSupport (flipBlock B x)).card < a ∨
          b < (boolSupport (flipBlock B x)).card := by
        by_contra! hin; exact hne (hab.eq_of_mem hax hxb hin.1 hin.2)
      exact hout.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, h⟩))
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, h⟩))
    have hdown_le : ℬ_down.card ≤
        if a = 0 then 0 else (boolSupport x).card / ((boolSupport x).card - a + 1) := by
      split_ifs with ha0
      · have hemp : ℬ_down = ∅ := Finset.filter_eq_empty_iff.mpr fun B _ ↦ by omega
        rw [hemp, Finset.card_empty]
      · refine (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_
        have hdisj : Set.PairwiseDisjoint (ℬ_down : Set (Finset ι))
            (fun B ↦ B ∩ boolSupport x) := fun B₁ hB₁ B₂ hB₂ hne ↦
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
            (hℬ.2 B₁ (Finset.mem_filter.mp hB₁).1 B₂ (Finset.mem_filter.mp hB₂).1 hne)
        have hmul : ℬ_down.card * ((boolSupport x).card - a + 1) ≤
            ∑ B ∈ ℬ_down, (B ∩ boolSupport x).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun B hB ↦ ?_
          have hlt := (Finset.mem_filter.mp hB).2
          rw [card_boolSupport_flipBlock] at hlt
          have hle_w : (B ∩ boolSupport x).card ≤ (boolSupport x).card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        exact hmul.trans ((Finset.card_biUnion hdisj).symm ▸
          Finset.card_le_card (Finset.biUnion_subset.mpr fun B _ ↦ Finset.inter_subset_right))
    have hup_le : ℬ_up.card ≤
        if b = Fintype.card ι then 0
        else (Fintype.card ι - (boolSupport x).card) / (b - (boolSupport x).card + 1) := by
      split_ifs with hbn_eq
      · have hemp : ℬ_up = ∅ := Finset.filter_eq_empty_iff.mpr fun B _ ↦ by
          have hle : (boolSupport (flipBlock B x)).card ≤ Fintype.card ι := Finset.card_le_univ _
          omega
        rw [hemp, Finset.card_empty]
      · refine (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_
        have hdisj : Set.PairwiseDisjoint (ℬ_up : Set (Finset ι))
            (fun B ↦ B \ boolSupport x) := fun B₁ hB₁ B₂ hB₂ hne ↦
          Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
            (hℬ.2 B₁ (Finset.mem_filter.mp hB₁).1 B₂ (Finset.mem_filter.mp hB₂).1 hne)
        have hmul : ℬ_up.card * (b - (boolSupport x).card + 1) ≤
            ∑ B ∈ ℬ_up, (B \ boolSupport x).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun B hB ↦ ?_
          have hgt := (Finset.mem_filter.mp hB).2
          rw [card_boolSupport_flipBlock] at hgt
          omega
        refine hmul.trans ?_
        rw [← Finset.card_biUnion hdisj, ← hUcard]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun B _ i hi ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩)
    exact (Finset.card_le_card hcov).trans
      ((Finset.card_union_le ℬ_down ℬ_up).trans (Nat.add_le_add hdown_le hup_le))
  · have hex_down : ∃ ℱ_down : Finset (Finset ι),
        ℱ_down.card =
          (if a = 0 then 0 else (boolSupport x).card / ((boolSupport x).card - a + 1)) ∧
        (∀ B ∈ ℱ_down, B ⊆ boolSupport x ∧ B.Nonempty ∧ f x ≠ f (flipBlock B x)) ∧
        (∀ B₁ ∈ ℱ_down, ∀ B₂ ∈ ℱ_down, B₁ ≠ B₂ → Disjoint B₁ B₂) := by
      by_cases ha0 : a = 0
      · exact ⟨∅, by simp [ha0], fun _ h ↦ (Finset.notMem_empty _ h).elim,
          fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        obtain ⟨ℱ, hcard, hsub, hdisj⟩ := exists_pairwiseDisjoint_subsets_card (boolSupport x)
          (k := (boolSupport x).card - a + 1) (Nat.succ_pos _)
        refine ⟨ℱ, by simp [ha0, hcard], fun B hB ↦ ?_, hdisj⟩
        obtain ⟨hBS, hBk⟩ := hsub B hB
        refine ⟨hBS, Finset.card_pos.mp (hBk ▸ Nat.succ_pos _), fun heq ↦ ?_⟩
        rw [hf x, hf (flipBlock B x), card_boolSupport_flipBlock_of_subset hBS, hBk,
          show (boolSupport x).card - ((boolSupport x).card - a + 1) = a - 1 by omega] at heq
        exact hab.2.2.2.1 ha_pos (heq.symm.trans (hab.eq_of_mem hax hxb le_rfl hab.1))
    have hex_up : ∃ ℱ_up : Finset (Finset ι),
        ℱ_up.card = (if b = Fintype.card ι then 0
          else (Fintype.card ι - (boolSupport x).card) / (b - (boolSupport x).card + 1)) ∧
        (∀ B ∈ ℱ_up, B ⊆ Finset.univ \ boolSupport x ∧ B.Nonempty ∧
          f x ≠ f (flipBlock B x)) ∧
        (∀ B₁ ∈ ℱ_up, ∀ B₂ ∈ ℱ_up, B₁ ≠ B₂ → Disjoint B₁ B₂) := by
      by_cases hbn_eq : b = Fintype.card ι
      · exact ⟨∅, by simp [hbn_eq], fun _ h ↦ (Finset.notMem_empty _ h).elim,
          fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      · have hbn_lt : b < Fintype.card ι := lt_of_le_of_ne hbn hbn_eq
        obtain ⟨ℱ, hcard, hsub, hdisj⟩ := exists_pairwiseDisjoint_subsets_card
          (Finset.univ \ boolSupport x) (k := b - (boolSupport x).card + 1) (Nat.succ_pos _)
        refine ⟨ℱ, by simp [hbn_eq, hcard, hUcard], fun B hB ↦ ?_, hdisj⟩
        obtain ⟨hBU, hBk⟩ := hsub B hB
        have hBdisj : Disjoint B (boolSupport x) := Finset.disjoint_left.mpr fun i hiB hiS ↦
          (Finset.mem_sdiff.mp (hBU hiB)).2 hiS
        refine ⟨hBU, Finset.card_pos.mp (hBk ▸ Nat.succ_pos _), fun heq ↦ ?_⟩
        rw [hf x, hf (flipBlock B x), card_boolSupport_flipBlock_of_disjoint hBdisj, hBk,
          show (boolSupport x).card + (b - (boolSupport x).card + 1) = b + 1 by omega] at heq
        exact hab.2.2.2.2 hbn_lt (heq.symm.trans (hab.eq_of_mem hax hxb hab.1 le_rfl))
    obtain ⟨ℱ_down, hcard_d, hsub_d, hdisj_d⟩ := hex_down
    obtain ⟨ℱ_up, hcard_u, hsub_u, hdisj_u⟩ := hex_up
    have hdisj_du : ∀ B₁ ∈ ℱ_down, ∀ B₂ ∈ ℱ_up, Disjoint B₁ B₂ := fun B₁ hB₁ B₂ hB₂ ↦
      Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        (Finset.mem_sdiff.mp ((hsub_u B₂ hB₂).1 hi₂)).2 ((hsub_d B₁ hB₁).1 hi₁)
    have hfam_disj : Disjoint ℱ_down ℱ_up := Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ by
      obtain ⟨i, hi⟩ := (hsub_d B hB₁).2.1
      exact Finset.disjoint_left.mp (hdisj_du B hB₁ B hB₂) hi hi
    have hℬ : IsSensitiveBlockFamily f x (ℱ_down ∪ ℱ_up) := by
      refine ⟨fun B hB ↦ (Finset.mem_union.mp hB).elim (fun h ↦ (hsub_d B h).2.2)
        (fun h ↦ (hsub_u B h).2.2), fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
      rcases Finset.mem_union.mp hB₁ with h₁ | h₁ <;>
        rcases Finset.mem_union.mp hB₂ with h₂ | h₂
      · exact hdisj_d B₁ h₁ B₂ h₂ hne
      · exact hdisj_du B₁ h₁ B₂ h₂
      · exact (hdisj_du B₂ h₂ B₁ h₁).symm
      · exact hdisj_u B₁ h₁ B₂ h₂ hne
    rw [← hcard_d, ← hcard_u, ← Finset.card_union_of_disjoint hfam_disj]
    exact le_pointwiseBlockSensitivity_of_isSensitiveBlockFamily hℬ

/-- Conditional-free form of `BooleanFunction.pointwiseBlockSensitivity_of_isWeightSeq`: for $f$
with weight sequence $v$ and $x$ of Hamming weight $w \in [a, b]$ in a maximal constant interval
$[a, b] \subseteq [0, |\iota|]$, $\mathrm{bs}(f, x) = \lfloor w / (w - a + 1)\rfloor +
\lfloor (|\iota| - w) / (b - w + 1)\rfloor$. -/
theorem pointwiseBlockSensitivity_of_isWeightSeq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {a b : ℕ} (hab : IsMaxConstInterval v (Fintype.card ι) a b) {x : ι → Bool}
    (hax : a ≤ (boolSupport x).card) (hxb : (boolSupport x).card ≤ b) :
    pointwiseBlockSensitivity f x =
      (boolSupport x).card / ((boolSupport x).card - a + 1) +
        (Fintype.card ι - (boolSupport x).card) / (b - (boolSupport x).card + 1) := by
  rw [pointwiseBlockSensitivity_of_isWeightSeq hf hab hax hxb]
  congr 1
  · split_ifs with ha0
    · rw [ha0, Nat.sub_zero, Nat.div_eq_of_lt (Nat.lt_succ_self _)]
    · rfl
  · split_ifs with hbn
    · rw [hbn]
      exact (Nat.div_eq_of_lt (Nat.lt_succ_self _)).symm
    · rfl

/-- Endpoint block-sensitivity contribution of a maximal constant interval $[a, b] \subseteq
[0, n]$: $\max\bigl(a + \lfloor (n - a)/(b - a + 1)\rfloor,\; n - b + \lfloor b / (b - a + 1)
\rfloor\bigr)$. -/
def runBsContrib (n a b : ℕ) : ℕ :=
  max (a + (n - a) / (b - a + 1)) (n - b + b / (b - a + 1))

/-- Definitional unfolding of `BooleanFunction.runBsContrib`. -/
lemma runBsContrib_def (n a b : ℕ) :
    runBsContrib n a b = max (a + (n - a) / (b - a + 1)) (n - b + b / (b - a + 1)) := rfl

private lemma le_add_div_of_cast_le {M c d L : ℕ} (hL : 0 < L)
    (h : (M : ℝ) ≤ (c : ℝ) + (d : ℝ) / (L : ℝ)) : M ≤ c + d / L := by
  by_contra! hgt
  have h1 : (c : ℝ) + ((d / L : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hgt
  have h2 : ((d / L : ℕ) : ℝ) + 1 ≤ (d : ℝ) / (L : ℝ) := by linarith
  have h3 : (((d / L + 1) * L : ℕ) : ℝ) ≤ (d : ℝ) := by
    push_cast; exact (le_div_iff₀ (Nat.cast_pos.mpr hL)).mp h2
  have h4 : (d / L + 1) * L ≤ d := by exact_mod_cast h3
  have h5 : d < (d / L + 1) * L := by
    have hdm := Nat.div_add_mod d L; have hlt := Nat.mod_lt d hL; nlinarith
  omega

private lemma blockSensitivity_convex_real {a b n L t M : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hbn : b < n) (hL_def : L = b - a + 1) (hL2 : 2 ≤ L) (ht : t + 1 ≤ L)
    (hM : (M : ℝ) ≤ (2 : ℝ) + ((a - 1 : ℕ) : ℝ) / ((t : ℝ) + 1) +
      ((n - b - 1 : ℕ) : ℝ) / ((L : ℝ) - (t : ℝ))) :
    M ≤ max (a + (n - a) / L) (n - b + b / L) := by
  have hL_pos : 0 < L := by omega
  have hL_r : (0 : ℝ) < (L : ℝ) := by positivity
  have hLm1_r : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    linarith
  have ht1_r : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have htL_r : (t : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast ht
  have hLt_r : (0 : ℝ) < (L : ℝ) - (t : ℝ) := by linarith
  let lam : ℝ := (t : ℝ) / ((L : ℝ) - 1)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := (div_le_one hLm1_r).mpr (by linarith)
  have hrem : 0 ≤ (L : ℝ) - 1 - (t : ℝ) := by linarith
  have hconv1 : (1 : ℝ) / ((t : ℝ) + 1) ≤ (1 - lam) * 1 + lam / (L : ℝ) := by
    have hdiff : (1 - lam) * 1 + lam / (L : ℝ) - (1 : ℝ) / ((t : ℝ) + 1) =
        (t : ℝ) * ((L : ℝ) - 1 - (t : ℝ)) / ((L : ℝ) * ((t : ℝ) + 1)) := by
      dsimp only [lam]; field_simp [hL_r.ne', hLm1_r.ne', ht1_r.ne']; ring
    have : 0 ≤ (t : ℝ) * ((L : ℝ) - 1 - (t : ℝ)) / ((L : ℝ) * ((t : ℝ) + 1)) := by positivity
    linarith
  have hconv2 : (1 : ℝ) / ((L : ℝ) - (t : ℝ)) ≤ (1 - lam) / (L : ℝ) + lam * 1 := by
    have hdiff : (1 - lam) / (L : ℝ) + lam * 1 - (1 : ℝ) / ((L : ℝ) - (t : ℝ)) =
        (t : ℝ) * ((L : ℝ) - 1 - (t : ℝ)) / ((L : ℝ) * ((L : ℝ) - (t : ℝ))) := by
      dsimp only [lam]; field_simp [hL_r.ne', hLm1_r.ne', hLt_r.ne']; ring
    have : 0 ≤ (t : ℝ) * ((L : ℝ) - 1 - (t : ℝ)) / ((L : ℝ) * ((L : ℝ) - (t : ℝ))) := by
      positivity
    linarith
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha]; simp
  have hnb1 : ((n - b - 1 : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hbn.le]; simp
  have hna : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub (hab.trans hbn.le)
  have hnb : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := Nat.cast_sub hbn.le
  have hL_eq : (L : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
    rw [hL_def, Nat.cast_add, Nat.cast_sub hab]; simp
  let r0 : ℝ := (a : ℝ) + ((n - a : ℕ) : ℝ) / (L : ℝ)
  let r1 : ℝ := ((n - b : ℕ) : ℝ) + (b : ℝ) / (L : ℝ)
  have hr0 : (2 : ℝ) + ((a - 1 : ℕ) : ℝ) * 1 + ((n - b - 1 : ℕ) : ℝ) / (L : ℝ) = r0 := by
    dsimp only [r0]; rw [ha1, hnb1, hna]; field_simp [hL_r.ne']; rw [hL_eq]; ring
  have hr1 : (2 : ℝ) + ((a - 1 : ℕ) : ℝ) / (L : ℝ) + ((n - b - 1 : ℕ) : ℝ) * 1 = r1 := by
    dsimp only [r1]; rw [ha1, hnb1, hnb]; field_simp [hL_r.ne']; rw [hL_eq]; ring
  have hm1 := mul_le_mul_of_nonneg_left hconv1 (Nat.cast_nonneg (a - 1))
  have hm2 := mul_le_mul_of_nonneg_left hconv2 (Nat.cast_nonneg (n - b - 1))
  rw [mul_one_div] at hm1 hm2
  have hlin : (2 : ℝ) + ((a - 1 : ℕ) : ℝ) * ((1 - lam) * 1 + lam / (L : ℝ)) +
      ((n - b - 1 : ℕ) : ℝ) * ((1 - lam) / (L : ℝ) + lam * 1) =
      (1 - lam) * r0 + lam * r1 := by rw [← hr0, ← hr1]; ring
  have hmax : (1 - lam) * r0 + lam * r1 ≤ max r0 r1 := by
    have h0 := mul_le_mul_of_nonneg_left (le_max_left r0 r1) (by linarith : 0 ≤ 1 - lam)
    have h1 := mul_le_mul_of_nonneg_left (le_max_right r0 r1) hlam0
    linarith
  have hM_max : (M : ℝ) ≤ max r0 r1 := by linarith
  rcases le_max_iff.mp hM_max with hM0 | hM1
  · exact (le_add_div_of_cast_le hL_pos hM0).trans (le_max_left _ _)
  · exact (le_add_div_of_cast_le hL_pos hM1).trans (le_max_right _ _)

private lemma blockSensitivity_formula_le_runBsContrib {n a b w : ℕ}
    (haw : a ≤ w) (hwb : w ≤ b) (hbn : b ≤ n) :
    w / (w - a + 1) + (n - w) / (b - w + 1) ≤ runBsContrib n a b := by
  rw [runBsContrib_def]
  by_cases ha0 : a = 0
  · subst ha0
    rw [Nat.sub_zero, Nat.div_eq_of_lt (Nat.lt_succ_self w), zero_add]
    by_cases hbn_eq : b = n
    · subst hbn_eq; rw [Nat.div_eq_of_lt (Nat.lt_succ_self _)]; exact Nat.zero_le _
    · have hsplit : n - w = (n - b - 1) + (b - w + 1) := by omega
      have hdiv : (n - w) / (b - w + 1) ≤ n - b := by
        rw [hsplit, Nat.add_div_right _ (Nat.succ_pos _)]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.div_le_self (n - b - 1) _) 1) (by omega)
      exact hdiv.trans ((Nat.le_add_right _ _).trans (le_max_right _ _))
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    by_cases hbn_eq : b = n
    · subst hbn_eq
      rw [Nat.div_eq_of_lt (Nat.lt_succ_self (b - w)), add_zero]
      have hsplit : w = (a - 1) + (w - a + 1) := by omega
      have hdiv : w / (w - a + 1) ≤ a := by
        conv_lhs => arg 1; rw [hsplit]
        rw [Nat.add_div_right _ (Nat.succ_pos _)]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.div_le_self (a - 1) _) 1) (by omega)
      exact hdiv.trans ((Nat.le_add_right _ _).trans (le_max_left _ _))
    · have hbn_lt : b < n := lt_of_le_of_ne hbn hbn_eq
      set L := b - a + 1
      set t := w - a
      by_cases hL1 : L = 1
      · have hwa : w = a := by omega
        have hba : b = a := by omega
        have ht0 : t = 0 := by omega
        rw [hwa, hba, ht0, zero_add, Nat.div_one, Nat.sub_self, zero_add, Nat.div_one]
        exact (le_of_eq (by rw [hL1, Nat.div_one])).trans (le_max_left _ _)
      · have hsplit1 : w = (a - 1) + (t + 1) := by omega
        have hsplit2 : n - w = (n - b - 1) + (L - t) := by omega
        have hdiv1 : w / (w - a + 1) = (a - 1) / (t + 1) + 1 := by
          have hw_eq : w - a + 1 = t + 1 := rfl
          rw [hw_eq]; conv_lhs => arg 1; rw [hsplit1]
          exact Nat.add_div_right _ (Nat.succ_pos t)
        have hdiv2 : (n - w) / (b - w + 1) = (n - b - 1) / (L - t) + 1 := by
          rw [show b - w + 1 = L - t by omega]
          conv_lhs => arg 1; rw [hsplit2]
          exact Nat.add_div_right _ (by omega : 0 < L - t)
        set M := w / (w - a + 1) + (n - w) / (b - w + 1)
        have hM_cast : (M : ℝ) ≤ (2 : ℝ) + ((a - 1 : ℕ) : ℝ) / ((t : ℝ) + 1) +
            ((n - b - 1 : ℕ) : ℝ) / ((L : ℝ) - (t : ℝ)) := by
          have hc1 : (((a - 1) / (t + 1) : ℕ) : ℝ) ≤ ((a - 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) :=
            Nat.cast_div_le
          have hc2 : (((n - b - 1) / (L - t) : ℕ) : ℝ) ≤
              ((n - b - 1 : ℕ) : ℝ) / ((L - t : ℕ) : ℝ) := Nat.cast_div_le
          rw [show ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 by push_cast; ring] at hc1
          rw [Nat.cast_sub (by omega : t ≤ L)] at hc2
          have hM_nat : M = (a - 1) / (t + 1) + 1 + ((n - b - 1) / (L - t) + 1) := by
            simp only [M, hdiv1, hdiv2]
          rw [hM_nat]; push_cast; linarith
        exact blockSensitivity_convex_real ha_pos (haw.trans hwb) hbn_lt rfl (by omega)
          (by omega) hM_cast

/-- **Run Endpoint Maximum Bound**: on any maximal constant interval $[a, b] \subseteq [0,
|\iota|]$, every configuration $x$ of Hamming weight $w \in [a, b]$ has pointwise block
sensitivity bounded above by `BooleanFunction.runBsContrib`. -/
theorem pointwiseBlockSensitivity_le_runBsContrib {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {a b : ℕ} (hab : IsMaxConstInterval v (Fintype.card ι) a b) {x : ι → Bool}
    (hax : a ≤ (boolSupport x).card) (hxb : (boolSupport x).card ≤ b) :
    pointwiseBlockSensitivity f x ≤ runBsContrib (Fintype.card ι) a b := by
  rw [pointwiseBlockSensitivity_of_isWeightSeq' hf hab hax hxb]
  exact blockSensitivity_formula_le_runBsContrib hax hxb hab.2.1

/-- **Run Endpoint Attainment**: for every maximal constant interval $[a, b] \subseteq [0,
|\iota|]$ of a weight sequence $v$ for $f$, there exists a configuration $x$ of Hamming weight
$w \in [a, b]$ attaining $\mathrm{bs}(f, x) = \mathrm{runBsContrib}(|\iota|, a, b)$. -/
theorem exists_pointwiseBlockSensitivity_eq_runBsContrib {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {a b : ℕ} (hab : IsMaxConstInterval v (Fintype.card ι) a b) :
    ∃ x : ι → Bool, a ≤ (boolSupport x).card ∧ (boolSupport x).card ≤ b ∧
      pointwiseBlockSensitivity f x = runBsContrib (Fintype.card ι) a b := by
  by_cases hcmp : Fintype.card ι - b + b / (b - a + 1) ≤ a + (Fintype.card ι - a) / (b - a + 1)
  · obtain ⟨x, hx⟩ := exists_card_boolSupport_eq (ι := ι) (hab.1.trans hab.2.1)
    refine ⟨x, hx ▸ le_rfl, hx ▸ hab.1, ?_⟩
    rw [pointwiseBlockSensitivity_of_isWeightSeq' hf hab (hx ▸ le_rfl) (hx ▸ hab.1),
      hx, Nat.sub_self, zero_add, Nat.div_one, runBsContrib_def, max_eq_left hcmp]
  · obtain ⟨x, hx⟩ := exists_card_boolSupport_eq (ι := ι) hab.2.1
    refine ⟨x, hx ▸ hab.1, hx ▸ le_rfl, ?_⟩
    rw [pointwiseBlockSensitivity_of_isWeightSeq' hf hab (hx ▸ hab.1) (hx ▸ le_rfl),
      hx, Nat.sub_self, zero_add, Nat.div_one, add_comm (b / (b - a + 1)) (Fintype.card ι - b),
      runBsContrib_def, max_eq_right (le_of_not_ge hcmp)]

/-- Global block sensitivity characterization via maximal constant intervals: $\mathrm{bs}(f) \le k$
if and only if every maximal constant interval $[a, b] \subseteq [0, |\iota|]$ has
$\mathrm{runBsContrib}(|\iota|, a, b) \le k$. -/
theorem blockSensitivity_le_iff_forall_isMaxConstInterval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {k : ℕ} :
    blockSensitivity f ≤ k ↔
      ∀ a b : ℕ, IsMaxConstInterval v (Fintype.card ι) a b →
        runBsContrib (Fintype.card ι) a b ≤ k := by
  refine ⟨fun h a b hab ↦ ?_, fun h ↦ blockSensitivity_le_iff.mpr fun x ↦ ?_⟩
  · obtain ⟨x, _, _, hx⟩ := exists_pointwiseBlockSensitivity_eq_runBsContrib hf hab
    exact hx ▸ (pointwiseBlockSensitivity_le_blockSensitivity f x).trans h
  · have hab := isMaxConstInterval_runLeft_runRight v (Finset.card_le_univ (boolSupport x))
    exact (pointwiseBlockSensitivity_le_runBsContrib hf hab (runLeft_le v _)
      (le_runRight v _ _)).trans (h _ _ hab)

/-- There exists a maximal constant interval $[a, b] \subseteq [0, |\iota|]$ whose endpoint
contribution equals the global block sensitivity $\mathrm{bs}(f)$. -/
theorem exists_isMaxConstInterval_runBsContrib_eq_blockSensitivity {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α}
    (hf : IsWeightSeq f v) :
    ∃ a b : ℕ, IsMaxConstInterval v (Fintype.card ι) a b ∧
      runBsContrib (Fintype.card ι) a b = blockSensitivity f := by
  obtain ⟨x, hx⟩ := exists_pointwiseBlockSensitivity_eq_blockSensitivity f
  have hab := isMaxConstInterval_runLeft_runRight v (Finset.card_le_univ (boolSupport x))
  obtain ⟨y, _, _, hy⟩ := exists_pointwiseBlockSensitivity_eq_runBsContrib hf hab
  have heq : runBsContrib (Fintype.card ι) (runLeft v (boolSupport x).card)
      (runRight v (Fintype.card ι) (boolSupport x).card) = blockSensitivity f :=
    le_antisymm (hy ▸ pointwiseBlockSensitivity_le_blockSensitivity f y)
      (hx ▸ pointwiseBlockSensitivity_le_runBsContrib hf hab (runLeft_le v _)
        (le_runRight v _ _))
  exact ⟨runLeft v (boolSupport x).card, runRight v (Fintype.card ι) (boolSupport x).card,
    hab, heq⟩

end SymmetricBlockSensitivity

end BooleanFunction
