module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Combinatorics.BooleanFunction.BlockSensitivity

import PaperLib.Analysis.BooleanFunction.Influence

/-!
# Certificates, Certificate Complexity, Sensitivity Chains, and Average Sensitivity

This module develops certificate complexity on finite Boolean hypercubes $\iota \to \mathrm{Bool}$,
the universal sensitivity--block-sensitivity--certificate complexity hierarchy
$s(f) \le \mathrm{bs}(f) \le C(f)$, average sensitivity $\mathrm{as}(f) = \mathbb{E}_x[s(f, x)]$,
the combinatorial sensitive-edge counting identity, and non-vacuity and separation witnesses:

1. **Certificates and certificate complexity**: `BooleanFunction.IsCertificate`, pointwise
   certificate complexity `BooleanFunction.pointwiseCertificateComplexity` ($C(f, x)$) defined via
   `Finset.inf'` over all certificates at $x$, and global certificate complexity
   `BooleanFunction.certificateComplexity` ($C(f) = \max_x C(f, x)$), together with attainment,
   dimension bounds, and characterizations of constant functions ($C(f) = 0$).
2. **Universal complexity chain $s(f) \le \mathrm{bs}(f) \le C(f)$**: every sensitive disjoint block
   family at $x$ intersects every certificate at $x$, yielding $|\mathcal{B}| \le |S|$
   (`BooleanFunction.card_le_card_of_isSensitiveBlockFamily_of_isCertificate`) and the pointwise
   and global inequalities
   `BooleanFunction.pointwiseBlockSensitivity_le_pointwiseCertificateComplexity`,
   `BooleanFunction.blockSensitivity_le_certificateComplexity`,
   `BooleanFunction.pointwiseSensitivity_le_pointwiseCertificateComplexity`, and
   `BooleanFunction.booleanSensitivity_le_certificateComplexity`, with exact values $|\iota|$ for
   `BooleanFunction.orBool` and `BooleanFunction.parity`.
3. **Average sensitivity and sensitive-edge counting**: `BooleanFunction.averageSensitivity`
   defined as `BooleanFunction.cubeExpect (fun x ↦ (pointwiseSensitivity f x : ℝ))`, upper bounds
   by `BooleanFunction.booleanSensitivity` and $|\iota|$, the bridge
   `BooleanFunction.averageSensitivity_eq_totalInf_boolSign_comp` to total Walsh--Fourier influence
   of the $\pm 1$ encoding, the involution pairing identity
   `BooleanFunction.sum_pointwiseSensitivity_eq_two_mul_sum_card_filter`, the scaled edge-counting
   formula `BooleanFunction.averageSensitivity_eq_two_pow_one_sub_mul_sum_card_filter`, and exact
   evaluations on constants, `BooleanFunction.parity`, and `BooleanFunction.orBool`.
4. **Dictator evaluations and `Fin 2` witnesses**: exact sensitivity, certificate complexity, and
   average sensitivity of coordinate dictatorships, together with `Fin 2` non-vacuity and
   separation witnesses.

## Main declarations

- `BooleanFunction.IsCertificate`, `BooleanFunction.isCertificate_def`,
  `BooleanFunction.isCertificate_iff`, `BooleanFunction.IsCertificate.mono`,
  `BooleanFunction.isCertificate_univ`, `BooleanFunction.isCertificate_const`,
  `BooleanFunction.instDecidablePredIsCertificate`,
  `BooleanFunction.inter_nonempty_of_isCertificate`: certificate predicate and basic API.
- `BooleanFunction.pointwiseCertificateComplexity`,
  `BooleanFunction.pointwiseCertificateComplexity_def`,
  `BooleanFunction.pointwiseCertificateComplexity_le_of_isCertificate`,
  `BooleanFunction.pointwiseCertificateComplexity_le_iff`,
  `BooleanFunction.le_pointwiseCertificateComplexity_iff`,
  `BooleanFunction.exists_isCertificate_card_eq`,
  `BooleanFunction.pointwiseCertificateComplexity_le_card`,
  `BooleanFunction.pointwiseCertificateComplexity_const`,
  `BooleanFunction.pointwiseCertificateComplexity_eq_zero_iff`: local certificate complexity
  $C(f, x)$.
- `BooleanFunction.certificateComplexity`, `BooleanFunction.certificateComplexity_def`,
  `BooleanFunction.pointwiseCertificateComplexity_le_certificateComplexity`,
  `BooleanFunction.certificateComplexity_le_iff`,
  `BooleanFunction.exists_pointwiseCertificateComplexity_eq_certificateComplexity`,
  `BooleanFunction.certificateComplexity_le_card`, `BooleanFunction.certificateComplexity_const`,
  `BooleanFunction.certificateComplexity_eq_zero_iff`: global certificate complexity $C(f)$.
- `BooleanFunction.card_le_card_of_isSensitiveBlockFamily_of_isCertificate`,
  `BooleanFunction.pointwiseBlockSensitivity_le_pointwiseCertificateComplexity`,
  `BooleanFunction.blockSensitivity_le_certificateComplexity`,
  `BooleanFunction.pointwiseSensitivity_le_pointwiseCertificateComplexity`,
  `BooleanFunction.booleanSensitivity_le_certificateComplexity`,
  `BooleanFunction.certificateComplexity_orBool`, `BooleanFunction.certificateComplexity_parity`:
  the universal hierarchy $s(f) \le \mathrm{bs}(f) \le C(f)$ and extremal disjunction/parity laws.
- `BooleanFunction.averageSensitivity`, `BooleanFunction.averageSensitivity_def`,
  `BooleanFunction.averageSensitivity_eq_sum_div`,
  `BooleanFunction.averageSensitivity_eq_two_pow_neg_mul_sum`,
  `BooleanFunction.averageSensitivity_nonneg`,
  `BooleanFunction.averageSensitivity_le_booleanSensitivity`,
  `BooleanFunction.averageSensitivity_le_card`, `BooleanFunction.averageSensitivity_const`,
  `BooleanFunction.averageSensitivity_parity`,
  `BooleanFunction.averageSensitivity_eq_totalInf_boolSign_comp`,
  `BooleanFunction.sum_pointwiseSensitivity_eq_two_mul_sum_card_filter`,
  `BooleanFunction.averageSensitivity_eq_two_pow_one_sub_mul_sum_card_filter`,
  `BooleanFunction.averageSensitivity_orBool`: average sensitivity and sensitive-edge counting.
- `BooleanFunction.isCertificate_eval_coord`, `BooleanFunction.pointwiseSensitivity_eval_coord`,
  `BooleanFunction.pointwiseCertificateComplexity_eval_coord`,
  `BooleanFunction.certificateComplexity_eval_coord`,
  `BooleanFunction.averageSensitivity_eval_coord`,
  `BooleanFunction.exists_certificateComplexity_fin_two_eq_two`,
  `BooleanFunction.exists_certificateComplexity_fin_two_eq_zero`,
  `BooleanFunction.exists_certificateComplexity_fin_two_eq_one`,
  `BooleanFunction.exists_not_isCertificate_fin_two`: dictator formulas and `Fin 2` witnesses.

## References

* Yuan Li, Jing Zhang, *Sensitivity and Block Sensitivity of Elementary Symmetric Boolean
  Functions of Arbitrary Degree*, arXiv:2609.23781 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace BooleanFunction

open PaperLib.BooleanFunction

/-! ### Certificates and Pointwise / Global Certificate Complexity -/

section Certificates

/-- A coordinate subset $S \subseteq \iota$ is a certificate for
$f : (\iota \to \mathrm{Bool}) \to \alpha$ at input $x : \iota \to \mathrm{Bool}$ if every
input $y : \iota \to \mathrm{Bool}$ agreeing with $x$ on $S$ satisfies $f(y) = f(x)$. -/
def IsCertificate {ι α : Type*} (f : (ι → Bool) → α) (x : ι → Bool) (S : Finset ι) : Prop :=
  ∀ y : ι → Bool, (∀ i ∈ S, y i = x i) → f y = f x

/-- Definitional unfolding of `BooleanFunction.IsCertificate`. -/
lemma isCertificate_def {ι α : Type*} (f : (ι → Bool) → α) (x : ι → Bool) (S : Finset ι) :
    IsCertificate f x S = ∀ y : ι → Bool, (∀ i ∈ S, y i = x i) → f y = f x :=
  rfl

/-- Logical characterization of `BooleanFunction.IsCertificate`. -/
@[simp, grind =]
lemma isCertificate_iff {ι α : Type*} {f : (ι → Bool) → α} {x : ι → Bool} {S : Finset ι} :
    IsCertificate f x S ↔ ∀ y : ι → Bool, (∀ i ∈ S, y i = x i) → f y = f x :=
  Iff.rfl

/-- Upward monotonicity of certificates: every superset of a certificate at $x$ is a certificate
at $x$. -/
lemma IsCertificate.mono {ι α : Type*} {f : (ι → Bool) → α} {x : ι → Bool} {S T : Finset ι}
    (hS : IsCertificate f x S) (hST : S ⊆ T) :
    IsCertificate f x T :=
  fun y hy ↦ hS y fun i hi ↦ hy i (hST hi)

/-- On a finite index type $\iota$, `Finset.univ` is always a certificate for $f$ at $x$. -/
lemma isCertificate_univ {ι α : Type*} [Fintype ι] (f : (ι → Bool) → α) (x : ι → Bool) :
    IsCertificate f x Finset.univ :=
  fun _ hy ↦ congrArg f (funext fun i ↦ hy i (Finset.mem_univ i))

/-- Every subset $S \subseteq \iota$ is a certificate for any constant function at every input. -/
lemma isCertificate_const {ι α : Type*} (c : α) (x : ι → Bool) (S : Finset ι) :
    IsCertificate (fun _ : ι → Bool ↦ c) x S :=
  fun _ _ ↦ rfl

/-- Decidability of `BooleanFunction.IsCertificate` when $\iota$ is finite with decidable equality
and $\alpha$ has decidable equality. -/
instance instDecidablePredIsCertificate {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    DecidablePred (IsCertificate f x) := fun S ↦
  inferInstanceAs (Decidable (∀ y : ι → Bool, (∀ i ∈ S, y i = x i) → f y = f x))

/-- Any block $B \subseteq \iota$ whose flip changes $f(x)$ must intersect every certificate $S$
for $f$ at $x$. -/
lemma inter_nonempty_of_isCertificate {ι : Type*} [DecidableEq ι] {α : Type*}
    {f : (ι → Bool) → α} {x : ι → Bool} {B S : Finset ι}
    (hB : f x ≠ f (flipBlock B x)) (hS : IsCertificate f x S) :
    (B ∩ S).Nonempty := by
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  apply hB
  symm
  refine hS (flipBlock B x) fun i hi ↦ ?_
  have hiB : i ∉ B := fun hiB ↦
    Finset.notMem_empty i (h_empty ▸ Finset.mem_inter.mpr ⟨hiB, hi⟩)
  exact flipBlock_of_notMem x hiB

/-- Pointwise certificate complexity $C(f, x)$: the minimum cardinality of a certificate
$S \subseteq \iota$ for $f : (\iota \to \mathrm{Bool}) \to \alpha$ at $x : \iota \to \mathrm{Bool}$.
-/
def pointwiseCertificateComplexity {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) : ℕ :=
  ((Finset.univ : Finset ι).powerset.filter (IsCertificate f x)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isCertificate_univ f x⟩⟩
    Finset.card

/-- Definitional unfolding of `BooleanFunction.pointwiseCertificateComplexity`. -/
lemma pointwiseCertificateComplexity_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseCertificateComplexity f x =
      ((Finset.univ : Finset ι).powerset.filter (IsCertificate f x)).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isCertificate_univ f x⟩⟩
        Finset.card :=
  rfl

/-- Any certificate $S \subseteq \iota$ for $f$ at $x$ bounds
`BooleanFunction.pointwiseCertificateComplexity` above by $|S|$. -/
lemma pointwiseCertificateComplexity_le_of_isCertificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {x : ι → Bool} {S : Finset ι}
    (hS : IsCertificate f x S) :
    pointwiseCertificateComplexity f x ≤ S.card := by
  rw [pointwiseCertificateComplexity_def]
  exact Finset.inf'_le Finset.card (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)

/-- Upper-bound characterization of `BooleanFunction.pointwiseCertificateComplexity`. -/
@[simp, grind =]
lemma pointwiseCertificateComplexity_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] {f : (ι → Bool) → α} {x : ι → Bool} {k : ℕ} :
    pointwiseCertificateComplexity f x ≤ k ↔
      ∃ S : Finset ι, IsCertificate f x S ∧ S.card ≤ k := by
  have hne : ((Finset.univ : Finset ι).powerset.filter (IsCertificate f x)).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isCertificate_univ f x⟩⟩
  rw [pointwiseCertificateComplexity_def]
  refine Iff.trans (Finset.inf'_le_iff hne) ?_
  refine ⟨fun ⟨S, hmem, hcard⟩ ↦ ⟨S, (Finset.mem_filter.mp hmem).2, hcard⟩,
    fun ⟨S, hS, hcard⟩ ↦ ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩, hcard⟩⟩

/-- Lower-bound characterization of `BooleanFunction.pointwiseCertificateComplexity`. -/
@[simp, grind =]
lemma le_pointwiseCertificateComplexity_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] {f : (ι → Bool) → α} {x : ι → Bool} {k : ℕ} :
    k ≤ pointwiseCertificateComplexity f x ↔
      ∀ S : Finset ι, IsCertificate f x S → k ≤ S.card := by
  have hne : ((Finset.univ : Finset ι).powerset.filter (IsCertificate f x)).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isCertificate_univ f x⟩⟩
  rw [pointwiseCertificateComplexity_def]
  refine Iff.trans (Finset.le_inf'_iff hne Finset.card) ?_
  refine ⟨fun h S hS ↦ h S (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩),
    fun h S hmem ↦ h S (Finset.mem_filter.mp hmem).2⟩

/-- There exists a certificate $S \subseteq \iota$ for $f$ at $x$ attaining
`BooleanFunction.pointwiseCertificateComplexity`. -/
theorem exists_isCertificate_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    ∃ S : Finset ι, IsCertificate f x S ∧ S.card = pointwiseCertificateComplexity f x := by
  let C := (Finset.univ : Finset ι).powerset.filter (IsCertificate f x)
  have hne : C.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isCertificate_univ f x⟩⟩
  obtain ⟨S, hmem, hinf⟩ := Finset.exists_mem_eq_inf' hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hmem).2, hinf.symm⟩

/-- Pointwise certificate complexity is at most the dimension $|\iota|$. -/
theorem pointwiseCertificateComplexity_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseCertificateComplexity f x ≤ Fintype.card ι := by
  simpa using pointwiseCertificateComplexity_le_of_isCertificate (isCertificate_univ f x)

/-- Constant functions have zero pointwise certificate complexity at every input. -/
@[simp]
lemma pointwiseCertificateComplexity_const {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (c : α) (x : ι → Bool) :
    pointwiseCertificateComplexity (fun _ : ι → Bool ↦ c) x = 0 :=
  Nat.eq_zero_of_le_zero (by
    simpa using pointwiseCertificateComplexity_le_of_isCertificate (isCertificate_const c x ∅))

/-- Pointwise certificate complexity at $x$ vanishes if and only if $f$ is constant. -/
lemma pointwiseCertificateComplexity_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {x : ι → Bool} :
    pointwiseCertificateComplexity f x = 0 ↔ ∀ y : ι → Bool, f y = f x := by
  rw [← Nat.le_zero, pointwiseCertificateComplexity_le_iff]
  refine ⟨fun ⟨S, hS, hcard⟩ y ↦ ?_, fun h ↦ ⟨∅, fun y _ ↦ h y, by simp⟩⟩
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hS
  exact hS y (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))

/-- Global certificate complexity $C(f) := \max_{x \in \{0, 1\}^\iota} C(f, x)$ of
$f : (\iota \to \mathrm{Bool}) \to \alpha$. -/
def certificateComplexity {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (f : (ι → Bool) → α) : ℕ :=
  Finset.univ.sup (pointwiseCertificateComplexity f)

/-- Definitional unfolding of `BooleanFunction.certificateComplexity`. -/
lemma certificateComplexity_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (f : (ι → Bool) → α) :
    certificateComplexity f = Finset.univ.sup (pointwiseCertificateComplexity f) :=
  rfl

/-- Pointwise certificate complexity is bounded above by `BooleanFunction.certificateComplexity`. -/
lemma pointwiseCertificateComplexity_le_certificateComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseCertificateComplexity f x ≤ certificateComplexity f :=
  Finset.le_sup (f := pointwiseCertificateComplexity f) (Finset.mem_univ x)

/-- Upper-bound characterization of `BooleanFunction.certificateComplexity`. -/
@[simp, grind =]
lemma certificateComplexity_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] {f : (ι → Bool) → α} {k : ℕ} :
    certificateComplexity f ≤ k ↔ ∀ x : ι → Bool, pointwiseCertificateComplexity f x ≤ k := by
  simp [certificateComplexity_def]

/-- There exists a hypercube input $x : \iota \to \mathrm{Bool}$ attaining
`BooleanFunction.certificateComplexity`. -/
theorem exists_pointwiseCertificateComplexity_eq_certificateComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    ∃ x : ι → Bool, pointwiseCertificateComplexity f x = certificateComplexity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (pointwiseCertificateComplexity f)
  exact ⟨x, hx.symm⟩

/-- Global certificate complexity is at most the dimension $|\iota|$. -/
theorem certificateComplexity_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) :
    certificateComplexity f ≤ Fintype.card ι :=
  certificateComplexity_le_iff.mpr fun x ↦ pointwiseCertificateComplexity_le_card f x

/-- Constant functions have zero global certificate complexity. -/
@[simp]
lemma certificateComplexity_const {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (c : α) :
    certificateComplexity (fun _ : ι → Bool ↦ c) = 0 :=
  Nat.eq_zero_of_le_zero (certificateComplexity_le_iff.mpr fun x ↦
    (pointwiseCertificateComplexity_const c x).le)

/-- Global certificate complexity vanishes if and only if $f$ is constant. -/
lemma certificateComplexity_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] {f : (ι → Bool) → α} :
    certificateComplexity f = 0 ↔ ∀ x y : ι → Bool, f x = f y := by
  rw [← Nat.le_zero, certificateComplexity_le_iff]
  refine ⟨fun h x y ↦ ?_, fun h x ↦ ?_⟩
  · have hx0 : pointwiseCertificateComplexity f x = 0 := Nat.eq_zero_of_le_zero (h x)
    exact (pointwiseCertificateComplexity_eq_zero_iff.mp hx0 y).symm
  · exact (pointwiseCertificateComplexity_eq_zero_iff.mpr fun y ↦ h y x).le

end Certificates

/-! ### Universal Complexity Chain and Extremal Witnesses -/

section ComplexityChain

/-- Every sensitive disjoint block family for $f$ at $x$ has cardinality at most the cardinality
of any certificate for $f$ at $x$. -/
theorem card_le_card_of_isSensitiveBlockFamily_of_isCertificate {ι : Type*} [DecidableEq ι]
    {α : Type*} {f : (ι → Bool) → α} {x : ι → Bool} {ℬ : Finset (Finset ι)} {S : Finset ι}
    (hℬ : IsSensitiveBlockFamily f x ℬ) (hS : IsCertificate f x S) :
    ℬ.card ≤ S.card := by
  classical
  have hpick : ∀ B : ℬ, ∃ i ∈ S, i ∈ B.val := fun B ↦ by
    obtain ⟨i, hi⟩ := inter_nonempty_of_isCertificate (hℬ.1 B.val B.property) hS
    exact ⟨i, (Finset.mem_inter.mp hi).2, (Finset.mem_inter.mp hi).1⟩
  let φ : ℬ → S := fun B ↦ ⟨(hpick B).choose, (hpick B).choose_spec.1⟩
  have hinj : Function.Injective φ := fun B₁ B₂ hEq ↦ by
    by_contra hne
    have hval : (hpick B₁).choose = (hpick B₂).choose := congrArg Subtype.val hEq
    have hmem1 : (hpick B₁).choose ∈ B₁.val := (hpick B₁).choose_spec.2
    have hmem2 : (hpick B₁).choose ∈ B₂.val := hval ▸ (hpick B₂).choose_spec.2
    have hdisj := hℬ.2 B₁.val B₁.property B₂.val B₂.property (fun h ↦ hne (Subtype.ext h))
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2
  rw [← Fintype.card_coe ℬ, ← Fintype.card_coe S]
  exact Fintype.card_le_of_injective φ hinj

/-- Pointwise block sensitivity is bounded above by pointwise certificate complexity:
$\mathrm{bs}(f, x) \le C(f, x)$. -/
theorem pointwiseBlockSensitivity_le_pointwiseCertificateComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseBlockSensitivity f x ≤ pointwiseCertificateComplexity f x := by
  obtain ⟨ℬ, hℬ, hcardℬ⟩ := exists_isSensitiveBlockFamily_card_eq f x
  obtain ⟨S, hS, hcardS⟩ := exists_isCertificate_card_eq f x
  rw [← hcardℬ, ← hcardS]
  exact card_le_card_of_isSensitiveBlockFamily_of_isCertificate hℬ hS

/-- **Block Sensitivity vs. Certificate Complexity**: for every
$f : (\iota \to \mathrm{Bool}) \to \alpha$, $\mathrm{bs}(f) \le C(f)$. -/
theorem blockSensitivity_le_certificateComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    blockSensitivity f ≤ certificateComplexity f :=
  blockSensitivity_le_iff.mpr fun x ↦
    (pointwiseBlockSensitivity_le_pointwiseCertificateComplexity f x).trans
      (pointwiseCertificateComplexity_le_certificateComplexity f x)

/-- Pointwise sensitivity is bounded above by pointwise certificate complexity:
$s(f, x) \le C(f, x)$. -/
theorem pointwiseSensitivity_le_pointwiseCertificateComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    pointwiseSensitivity f x ≤ pointwiseCertificateComplexity f x :=
  (pointwiseSensitivity_le_pointwiseBlockSensitivity f x).trans
    (pointwiseBlockSensitivity_le_pointwiseCertificateComplexity f x)

/-- **Sensitivity vs. Certificate Complexity**: for every
$f : (\iota \to \mathrm{Bool}) \to \alpha$, $s(f) \le C(f)$. -/
theorem booleanSensitivity_le_certificateComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    booleanSensitivity f ≤ certificateComplexity f :=
  (booleanSensitivity_le_blockSensitivity f).trans (blockSensitivity_le_certificateComplexity f)

/-- The Boolean disjunction `BooleanFunction.orBool` on $\iota \to \mathrm{Bool}$ has certificate
complexity $|\iota|$. -/
@[simp, grind =]
theorem certificateComplexity_orBool {ι : Type*} [Fintype ι] [DecidableEq ι] :
    certificateComplexity (orBool : (ι → Bool) → Bool) = Fintype.card ι :=
  le_antisymm (certificateComplexity_le_card orBool)
    (booleanSensitivity_orBool.symm.trans_le (booleanSensitivity_le_certificateComplexity orBool))

/-- The global parity function `BooleanFunction.parity` on $\iota \to \mathrm{Bool}$ has certificate
complexity $|\iota|$. -/
@[simp, grind =]
theorem certificateComplexity_parity {ι : Type*} [Fintype ι] [DecidableEq ι] :
    certificateComplexity (parity : (ι → Bool) → Bool) = Fintype.card ι :=
  le_antisymm (certificateComplexity_le_card parity)
    (booleanSensitivity_parity.symm.trans_le (booleanSensitivity_le_certificateComplexity parity))

end ComplexityChain

/-! ### Average Sensitivity and Sensitive-Edge Counting -/

section AverageSensitivity

private lemma univ_boolCube_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (@Finset.univ (ι → Bool) instFintypeBoolCube) = (@Finset.univ (ι → Bool) Pi.instFintype) := by
  ext x
  simp [@Finset.mem_univ _ Pi.instFintype]

/-- Average sensitivity $\mathrm{as}(f) := \mathbb{E}_x[s(f, x)]$ of a function
$f : (\iota \to \mathrm{Bool}) \to \alpha$ under the uniform distribution on
$\iota \to \mathrm{Bool}$. -/
noncomputable def averageSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) : ℝ :=
  cubeExpect (fun x ↦ (pointwiseSensitivity f x : ℝ))

/-- Definitional unfolding of `BooleanFunction.averageSensitivity`. -/
lemma averageSensitivity_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (f : (ι → Bool) → α) :
    averageSensitivity f = cubeExpect (fun x ↦ (pointwiseSensitivity f x : ℝ)) :=
  rfl

/-- Normalized sum representation of `BooleanFunction.averageSensitivity`:
$\mathrm{as}(f) = 2^{-|\iota|} \sum_x s(f, x)$. -/
lemma averageSensitivity_eq_sum_div {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) :
    averageSensitivity f =
      (∑ x : ι → Bool, (pointwiseSensitivity f x : ℝ)) / (2 : ℝ) ^ Fintype.card ι := by
  rw [averageSensitivity_def, cubeExpect_def, univ_boolCube_eq_pi]

/-- Integer-power representation of `BooleanFunction.averageSensitivity`:
$\mathrm{as}(f) = 2^{-|\iota|} \sum_x s(f, x)$. -/
lemma averageSensitivity_eq_two_pow_neg_mul_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    averageSensitivity f =
      (2 : ℝ) ^ (-(Fintype.card ι : ℤ)) * ∑ x : ι → Bool, (pointwiseSensitivity f x : ℝ) := by
  rw [averageSensitivity_eq_sum_div, div_eq_mul_inv, mul_comm, zpow_neg, zpow_natCast]

/-- Average sensitivity is always nonnegative. -/
lemma averageSensitivity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) :
    0 ≤ averageSensitivity f :=
  cubeExpect_nonneg fun x ↦ Nat.cast_nonneg (pointwiseSensitivity f x)

/-- Average sensitivity is bounded above by global Boolean sensitivity:
$\mathrm{as}(f) \le s(f)$. -/
theorem averageSensitivity_le_booleanSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    averageSensitivity f ≤ (booleanSensitivity f : ℝ) :=
  (cubeExpect_mono fun x ↦
    Nat.cast_le.mpr (pointwiseSensitivity_le_booleanSensitivity f x)).trans_eq
    (cubeExpect_const _)

/-- Average sensitivity is bounded above by the dimension $|\iota|$. -/
theorem averageSensitivity_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [DecidableEq α] (f : (ι → Bool) → α) :
    averageSensitivity f ≤ (Fintype.card ι : ℝ) :=
  (averageSensitivity_le_booleanSensitivity f).trans (Nat.cast_le.mpr (booleanSensitivity_le f))

/-- Constant functions have zero average sensitivity. -/
@[simp]
lemma averageSensitivity_const {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (c : α) :
    averageSensitivity (fun _ : ι → Bool ↦ c) = 0 := by
  simp [averageSensitivity_def]

/-- The global parity function `BooleanFunction.parity` on $\iota \to \mathrm{Bool}$ has average
sensitivity equal to the dimension $|\iota|$. -/
@[simp]
theorem averageSensitivity_parity {ι : Type*} [Fintype ι] [DecidableEq ι] :
    averageSensitivity (parity : (ι → Bool) → Bool) = (Fintype.card ι : ℝ) := by
  simp [averageSensitivity_def, pointwiseSensitivity_parity]

/-- For every Boolean predicate $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$, average
sensitivity equals the total Walsh--Fourier influence of its $\pm 1$-encoding
$x \mapsto \sigma(f(x))$. -/
theorem averageSensitivity_eq_totalInf_boolSign_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    averageSensitivity f = totalInf (fun x ↦ CommunicationComplexity.boolSign (f x)) :=
  (totalInf_boolSign_comp f).symm

/-- **Sensitive-Edge Counting Identity**: the sum of pointwise sensitivities over the hypercube
equals twice the number of undirected sensitive hypercube edges, counted via the endpoint
satisfying $x_i = \mathrm{true}$. -/
theorem sum_pointwiseSensitivity_eq_two_mul_sum_card_filter {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    ∑ x : ι → Bool, pointwiseSensitivity f x =
      2 * ∑ i : ι,
        (Finset.univ.filter (fun x : ι → Bool ↦ x i = true ∧ f x ≠ f (flipCoord i x))).card := by
  have hrow : ∀ x : ι → Bool,
      pointwiseSensitivity f x = ∑ i : ι, if f x ≠ f (flipCoord i x) then 1 else 0 := fun x ↦ by
    rw [pointwiseSensitivity_def, sensitiveCoords_def, Finset.card_filter]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hcol : ∀ i : ι,
      (∑ x : ι → Bool, if f x ≠ f (flipCoord i x) then 1 else 0) =
        2 * (Finset.univ.filter
          (fun x : ι → Bool ↦ x i = true ∧ f x ≠ f (flipCoord i x))).card := fun i ↦ by
    rw [← Finset.card_filter]
    let T := Finset.univ.filter (fun x : ι → Bool ↦ x i = true ∧ f x ≠ f (flipCoord i x))
    let F := Finset.univ.filter (fun x : ι → Bool ↦ x i = false ∧ f x ≠ f (flipCoord i x))
    have hdisj : Disjoint T F := by
      rw [Finset.disjoint_left]
      intro x hxT hxF
      have h1 : x i = true := (Finset.mem_filter.mp hxT).2.1
      have h0 : x i = false := (Finset.mem_filter.mp hxF).2.1
      rw [h1] at h0
      exact Bool.false_ne_true h0.symm
    have hunion : T ∪ F = Finset.univ.filter (fun x : ι → Bool ↦ f x ≠ f (flipCoord i x)) := by
      ext x
      simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hxi : x i <;> simp
    have hcard_eq : F.card = T.card := by
      refine Finset.card_bij (fun x _ ↦ flipCoord i x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨_, hxi, hne⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp [hxi]
        · rw [flipCoord_flipCoord]
          exact hne.symm
      · intro x₁ _ x₂ _ hEq
        exact (flipCoordEquiv i).injective hEq
      · intro y hy
        obtain ⟨_, hyi, hne⟩ := Finset.mem_filter.mp hy
        refine ⟨flipCoord i y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          flipCoord_flipCoord i y⟩
        · simp [hyi]
        · rw [flipCoord_flipCoord]
          exact hne.symm
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    ring
  simp_rw [hcol, ← Finset.mul_sum]

/-- Sensitive-edge formula for average sensitivity:
$\mathrm{as}(f) = 2^{1 - |\iota|} \sum_{i \in \iota} |\{x \mid x_i = \mathrm{true},\;
f(x) \ne f(x^{\oplus i})\}|$. -/
theorem averageSensitivity_eq_two_pow_one_sub_mul_sum_card_filter {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Type*} [DecidableEq α] (f : (ι → Bool) → α) :
    averageSensitivity f =
      (2 : ℝ) ^ (1 - (Fintype.card ι : ℤ)) *
        ∑ i : ι,
          ((Finset.univ.filter
            (fun x : ι → Bool ↦ x i = true ∧ f x ≠ f (flipCoord i x))).card : ℝ) := by
  have hsum : (∑ x : ι → Bool, (pointwiseSensitivity f x : ℝ)) =
      2 * ∑ i : ι, ((Finset.univ.filter
        (fun x : ι → Bool ↦ x i = true ∧ f x ≠ f (flipCoord i x))).card : ℝ) := by
    exact_mod_cast sum_pointwiseSensitivity_eq_two_mul_sum_card_filter f
  rw [averageSensitivity_eq_two_pow_neg_mul_sum, hsum, ← mul_assoc,
    show (2 : ℝ) ^ (-(Fintype.card ι : ℤ)) * 2 =
      (2 : ℝ) ^ (-(Fintype.card ι : ℤ)) * (2 : ℝ) ^ (1 : ℤ) by rw [zpow_one],
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show -(Fintype.card ι : ℤ) + 1 = 1 - (Fintype.card ι : ℤ) by ring]

/-- Average sensitivity of the Boolean disjunction `BooleanFunction.orBool` on
$\iota \to \mathrm{Bool}$ equals $|\iota| \cdot 2^{1 - |\iota|}$. -/
theorem averageSensitivity_orBool {ι : Type*} [Fintype ι] [DecidableEq ι] :
    averageSensitivity (orBool : (ι → Bool) → Bool) =
      (2 : ℝ) ^ (1 - (Fintype.card ι : ℤ)) * (Fintype.card ι : ℝ) := by
  rw [averageSensitivity_eq_two_pow_one_sub_mul_sum_card_filter]
  congr 1
  have hcoord : ∀ i : ι,
      Finset.univ.filter
          (fun x : ι → Bool ↦ x i = true ∧ orBool x ≠ orBool (flipCoord i x)) =
        {fun j ↦ decide (j = i)} := fun i ↦ by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hxi, hne⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · have hx_true : orBool x = true := orBool_eq_true_of_eq_true hxi
      have hflip_false : orBool (flipCoord i x) = false := by
        rw [hx_true] at hne
        exact Bool.eq_false_iff.mpr (fun h ↦ hne h.symm)
      have hcoord_false := orBool_eq_false_iff.mp hflip_false
      ext j
      by_cases hj : j = i
      · subst hj; simp [hxi]
      · have hjf := hcoord_false j
        rw [flipCoord_of_ne x hj] at hjf
        simp [hj, hjf]
    · subst hEq
      have hxi : (fun j : ι ↦ decide (j = i)) i = true := by simp
      have hx_true : orBool (fun j : ι ↦ decide (j = i)) = true := orBool_eq_true_of_eq_true hxi
      have hflip_false : orBool (flipCoord i (fun j : ι ↦ decide (j = i))) = false := by
        rw [orBool_eq_false_iff]
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [flipCoord_of_ne _ hj, hj]
      rw [hx_true, hflip_false]
      exact ⟨hxi, Bool.false_ne_true.symm⟩
  simp_rw [hcoord, Finset.card_singleton, Nat.cast_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

end AverageSensitivity

/-! ### Dictator Formulas and Non-Vacuity / Separation Witnesses -/

section Witnesses

/-- The singleton `{i}` is a certificate for the $i$-th coordinate dictatorship $x \mapsto x_i$
at every input $x$. -/
lemma isCertificate_eval_coord {ι : Type*} (i : ι) (x : ι → Bool) :
    IsCertificate (fun y : ι → Bool ↦ y i) x {i} :=
  fun _ hy ↦ hy i (Finset.mem_singleton_self i)

/-- Every coordinate dictatorship $x \mapsto x_i$ has pointwise sensitivity $1$ at every input. -/
lemma pointwiseSensitivity_eval_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : ι → Bool) :
    pointwiseSensitivity (fun y : ι → Bool ↦ y i) x = 1 := by
  have hsens : sensitiveCoords (fun y : ι → Bool ↦ y i) x = {i} := by
    ext j
    simp only [mem_sensitiveCoords_iff, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, flipCoord_of_ne x (Ne.symm hj)]
  rw [pointwiseSensitivity_def, hsens, Finset.card_singleton]

/-- Every coordinate dictatorship $x \mapsto x_i$ has pointwise certificate complexity $1$ at every
input. -/
lemma pointwiseCertificateComplexity_eval_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : ι → Bool) :
    pointwiseCertificateComplexity (fun y : ι → Bool ↦ y i) x = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using pointwiseCertificateComplexity_le_of_isCertificate (isCertificate_eval_coord i x)
  · exact (pointwiseSensitivity_eval_coord i x).symm.trans_le
      (pointwiseSensitivity_le_pointwiseCertificateComplexity _ x)

/-- Every coordinate dictatorship $x \mapsto x_i$ on a finite index type has global certificate
complexity $1$. -/
theorem certificateComplexity_eval_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    certificateComplexity (fun y : ι → Bool ↦ y i) = 1 := by
  obtain ⟨x, hx⟩ := exists_pointwiseCertificateComplexity_eq_certificateComplexity
    (fun y : ι → Bool ↦ y i)
  rw [← hx, pointwiseCertificateComplexity_eval_coord]

/-- Every coordinate dictatorship $x \mapsto x_i$ on a finite index type has average sensitivity
$1$. -/
theorem averageSensitivity_eval_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    averageSensitivity (fun y : ι → Bool ↦ y i) = 1 := by
  simp [averageSensitivity_def, pointwiseSensitivity_eval_coord]

/-- Non-vacuity witness on $\mathrm{Fin}\,2 \to \mathrm{Bool}$: `BooleanFunction.orBool` attains
certificate complexity $2$. -/
theorem exists_certificateComplexity_fin_two_eq_two :
    ∃ f : (Fin 2 → Bool) → Bool, certificateComplexity f = 2 :=
  ⟨orBool, by simp⟩

/-- Negative/separation witness on $\mathrm{Fin}\,2 \to \mathrm{Bool}$: constant functions have
certificate complexity $0$. -/
theorem exists_certificateComplexity_fin_two_eq_zero :
    ∃ f : (Fin 2 → Bool) → Bool, certificateComplexity f = 0 :=
  ⟨fun _ ↦ false, certificateComplexity_const false⟩

/-- Intermediate witness on $\mathrm{Fin}\,2 \to \mathrm{Bool}$: the first-coordinate dictatorship
$x \mapsto x_0$ simultaneously has certificate complexity $1$ and average sensitivity $1$. -/
theorem exists_certificateComplexity_fin_two_eq_one :
    ∃ f : (Fin 2 → Bool) → Bool, certificateComplexity f = 1 ∧ averageSensitivity f = 1 :=
  ⟨fun x ↦ x 0, certificateComplexity_eval_coord 0, averageSensitivity_eval_coord 0⟩

/-- Negative witness for `BooleanFunction.IsCertificate` on $\mathrm{Fin}\,2 \to \mathrm{Bool}$:
there exists a subset $S \subseteq \mathrm{Fin}\,2$ failing to certify `BooleanFunction.orBool` at
the all-`false` input. -/
theorem exists_not_isCertificate_fin_two :
    ∃ S : Finset (Fin 2), ¬ IsCertificate (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ false) S := by
  refine ⟨{0}, fun h ↦ ?_⟩
  have heq : orBool (flipCoord 1 (fun _ : Fin 2 ↦ false)) = orBool (fun _ : Fin 2 ↦ false) := by
    refine h (flipCoord 1 (fun _ : Fin 2 ↦ false)) fun i hi ↦ ?_
    rw [Finset.mem_singleton.mp hi]
    exact flipCoord_of_ne (fun _ ↦ false) (by decide)
  have h1 : orBool (flipCoord 1 (fun _ : Fin 2 ↦ false)) = true :=
    orBool_eq_true_of_eq_true (i := 1) (by simp)
  rw [h1, orBool_false] at heq
  exact Bool.false_ne_true heq.symm

end Witnesses

end BooleanFunction
