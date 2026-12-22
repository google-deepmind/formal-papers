module

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

/-!
# Empirical Distributions, Permutation Fibers, and Symmetric Conditioning

This module formalizes empirical state counts (`PaperLib.ProbabilityTheory.empiricalCount`),
empirical probability distributions (`PaperLib.ProbabilityTheory.empiricalDist`) and empirical
probability mass functions (`PaperLib.ProbabilityTheory.empiricalPMF`) of finite $n$-agent state
profiles $x : \mathrm{Fin}\,n \to \alpha$, the finite subtype
`PaperLib.ProbabilityTheory.EmpiricalPMF α n` of $n$-agent empirical measures with its permutation
fibers (`PaperLib.ProbabilityTheory.EmpiricalPMF.fiber`), product-measure permutation invariance
(`PaperLib.ProbabilityTheory.prodPMF_map_perm`), type-preserving fiber permutations on dependent
profiles (`PaperLib.ProbabilityTheory.exists_typePreserving_perm_of_empiricalPMF_eq`), and
permutation-invariant conditional expectation and empirical-transition invariance theorems
(`PaperLib.ProbabilityTheory.sum_ite_eq_of_perm_invariant`,
`PaperLib.ProbabilityTheory.sum_fiber_cost_eq_uniform_avg`,
`PaperLib.ProbabilityTheory.map_empiricalPMF_step_eq_of_perm`,
`PaperLib.ProbabilityTheory.sum_fiber_next_empiricalPMF_eq`).

## Main declarations

- `PaperLib.ProbabilityTheory.empiricalCount`, `PaperLib.ProbabilityTheory.sum_empiricalCount`,
  `PaperLib.ProbabilityTheory.empiricalCount_comp_perm`,
  `PaperLib.ProbabilityTheory.empiricalCount_eq_zero_iff`: coordinate multiplicity counts of
  $x : \mathrm{Fin}\,n \to \alpha$, total sum $n$, permutation invariance, and support-absence
  characterization.
- `PaperLib.ProbabilityTheory.empiricalDist`,
  `PaperLib.ProbabilityTheory.isProbDist_empiricalDist`,
  `PaperLib.ProbabilityTheory.empiricalPMF`,
  `PaperLib.ProbabilityTheory.toReal_empiricalPMF_apply`,
  `PaperLib.ProbabilityTheory.empiricalPMF_comp_perm`,
  `PaperLib.ProbabilityTheory.empiricalPMF_eq_iff`,
  `PaperLib.ProbabilityTheory.exists_perm_of_empiricalPMF_eq`: empirical distributions, `PMF`
  construction, count characterization, and fiber permutation equivalence.
- `PaperLib.ProbabilityTheory.EmpiricalPMF`, `PaperLib.ProbabilityTheory.toEmpiricalPMF`,
  `PaperLib.ProbabilityTheory.instFintypeEmpiricalPMF`,
  `PaperLib.ProbabilityTheory.instNonemptyEmpiricalPMF`,
  `PaperLib.ProbabilityTheory.EmpiricalPMF.eval`, `PaperLib.ProbabilityTheory.EmpiricalPMF.rep`,
  `PaperLib.ProbabilityTheory.empiricalPMF_rep`, `PaperLib.ProbabilityTheory.EmpiricalPMF.count`,
  `PaperLib.ProbabilityTheory.EmpiricalPMF.count_eq_empiricalCount`,
  `PaperLib.ProbabilityTheory.EmpiricalPMF.eval_eq_count_div`,
  `PaperLib.ProbabilityTheory.EmpiricalPMF.fiber`, `PaperLib.ProbabilityTheory.mem_fiber_iff`,
  `PaperLib.ProbabilityTheory.fiber_nonempty`: finite subtype of $n$-agent empirical measures,
  canonical representatives, integer counts, and nonempty permutation fibers.
- `PaperLib.ProbabilityTheory.prodPMF_map_perm`,
  `PaperLib.ProbabilityTheory.exists_typePreserving_perm_of_empiricalPMF_eq`: permutation
  invariance of independent product `PMF`s with equal type marginals and type-preserving fiber
  permutations for multi-type profiles.
- `PaperLib.ProbabilityTheory.sum_ite_eq_of_perm_invariant`,
  `PaperLib.ProbabilityTheory.sum_fiber_cost_eq_uniform_avg`,
  `PaperLib.ProbabilityTheory.map_empiricalPMF_step_eq_of_perm`,
  `PaperLib.ProbabilityTheory.sum_fiber_next_empiricalPMF_eq`: fiber-pointwise invariance, uniform
  fiber averaging of conditional expectations, and single-step next-empirical-measure invariance.

## References

* Jalal Arabneydi, Aditya Mahajan, *Team Optimal Control of Coupled Major-Minor Subsystems with
  Mean-Field Sharing*, arXiv:2012.02401 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section EmpiricalCountsAndPMF

/-- Empirical multiplicity count $\sum_{i=1}^n \mathbf{1}_{x_i = a}$ of value $a \in \alpha$ in
a finite profile $x : \mathrm{Fin}\,n \to \alpha$. -/
def empiricalCount {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun i ↦ x i = a)).card

/-- Unfolding formula for `PaperLib.ProbabilityTheory.empiricalCount`. -/
lemma empiricalCount_def {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empiricalCount x a = (Finset.univ.filter (fun i ↦ x i = a)).card := by
  rfl

/-- Over any finite type $\alpha$, the empirical counts of $x : \mathrm{Fin}\,n \to \alpha$ sum
to $n$. -/
lemma sum_empiricalCount {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    ∑ a : α, empiricalCount x a = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset α)) (fun _ _ ↦ Finset.mem_univ _)
  simpa only [empiricalCount_def, Finset.card_univ, Fintype.card_fin] using h.symm

/-- Precomposing $x : \mathrm{Fin}\,n \to \alpha$ with a permutation $\sigma$ of
$\mathrm{Fin}\,n$ preserves every empirical multiplicity count. -/
lemma empiricalCount_comp_perm {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (σ : Equiv.Perm (Fin n)) (a : α) :
    empiricalCount (x ∘ σ) a = empiricalCount x a := by
  simp only [empiricalCount_def, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp (σ : Fin n ≃ Fin n) (fun i ↦ if x i = a then 1 else 0)

/-- An element $a \in \alpha$ has empirical count $0$ in $x : \mathrm{Fin}\,n \to \alpha$ if and
only if no coordinate of $x$ equals $a$. -/
lemma empiricalCount_eq_zero_iff {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empiricalCount x a = 0 ↔ ∀ i : Fin n, x i ≠ a := by
  simp [empiricalCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Real-valued empirical frequency $a \mapsto \mathrm{count}(x, a) / n$ of a profile
$x : \mathrm{Fin}\,n \to \alpha$. -/
noncomputable def empiricalDist {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (a : α) : ℝ :=
  (empiricalCount x a : ℝ) / n

/-- Unfolding formula for `PaperLib.ProbabilityTheory.empiricalDist`. -/
lemma empiricalDist_def {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    empiricalDist x = fun a ↦ (empiricalCount x a : ℝ) / n := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.empiricalDist`. -/
@[grind =]
lemma empiricalDist_apply {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empiricalDist x a = (empiricalCount x a : ℝ) / n := by
  rfl

/-- Every value of `PaperLib.ProbabilityTheory.empiricalDist` is nonnegative. -/
lemma empiricalDist_nonneg {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    0 ≤ empiricalDist x a := by
  rw [empiricalDist_apply]
  positivity

/-- For $n \ne 0$ and a finite type $\alpha$, the empirical frequencies of $x : \mathrm{Fin}\,n \to
\alpha$ sum to $1$. -/
lemma sum_empiricalDist {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) :
    ∑ a : α, empiricalDist x a = 1 := by
  simp_rw [empiricalDist_apply, ← Finset.sum_div, ← Nat.cast_sum, sum_empiricalCount]
  exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))

/-- For $n \ne 0$ and a finite type $\alpha$, `PaperLib.ProbabilityTheory.empiricalDist x` is a
finite probability distribution on $\alpha$. -/
lemma isProbDist_empiricalDist {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) :
    IsProbDist (empiricalDist x) :=
  isProbDist_iff.mpr ⟨empiricalDist_nonneg x, sum_empiricalDist x⟩

/-- Empirical probability mass function $\frac{1}{n} \sum_{i=1}^n \delta_{x_i}$ of a profile
$x : \mathrm{Fin}\,n \to \alpha$ for $n \ne 0$. -/
noncomputable def empiricalPMF {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) : PMF α :=
  (isProbDist_empiricalDist x).toPMF

/-- Unfolding formula for `PaperLib.ProbabilityTheory.empiricalPMF`. -/
lemma empiricalPMF_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) :
    empiricalPMF x = (isProbDist_empiricalDist x).toPMF := by
  rfl

/-- Pointwise `ENNReal` evaluation of `PaperLib.ProbabilityTheory.empiricalPMF`. -/
@[grind =]
lemma empiricalPMF_apply {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) (a : α) :
    empiricalPMF x a = ENNReal.ofReal (empiricalDist x a) :=
  (isProbDist_empiricalDist x).toPMF_apply a

/-- Real-valued pointwise evaluation of `PaperLib.ProbabilityTheory.empiricalPMF` recovers
`PaperLib.ProbabilityTheory.empiricalDist`. -/
@[simp, grind =]
lemma toReal_empiricalPMF_apply {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) (a : α) :
    (empiricalPMF x a).toReal = empiricalDist x a :=
  (isProbDist_empiricalDist x).toReal_toPMF_apply a

/-- Permuting the coordinates of $x : \mathrm{Fin}\,n \to \alpha$ leaves
`PaperLib.ProbabilityTheory.empiricalPMF x` unchanged. -/
lemma empiricalPMF_comp_perm {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    empiricalPMF (x ∘ σ) = empiricalPMF x := by
  ext a
  simp only [empiricalPMF_apply, empiricalDist_apply, empiricalCount_comp_perm]

/-- Two profiles $x, y : \mathrm{Fin}\,n \to \alpha$ induce the same empirical `PMF` if and only
if they have identical multiplicity counts at every $a \in \alpha$. -/
lemma empiricalPMF_eq_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    {x y : Fin n → α} :
    empiricalPMF x = empiricalPMF y ↔ ∀ a : α, empiricalCount x a = empiricalCount y a := by
  refine ⟨fun h a ↦ ?_, fun h ↦ by ext a; simp only [empiricalPMF_apply, empiricalDist_apply, h a]⟩
  have hreal : (empiricalPMF x a).toReal = (empiricalPMF y a).toReal :=
    congr_arg (fun p : PMF α ↦ (p a).toReal) h
  rw [toReal_empiricalPMF_apply, toReal_empiricalPMF_apply,
    empiricalDist_apply, empiricalDist_apply] at hreal
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact Nat.cast_injective ((div_left_inj₀ hn).mp hreal)

/-- If two profiles $x, y : \mathrm{Fin}\,n \to \alpha$ have equal empirical `PMF`s, then there
exists a coordinate permutation $\sigma$ of $\mathrm{Fin}\,n$ satisfying $y = x \circ \sigma$. -/
lemma exists_perm_of_empiricalPMF_eq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    {x y : Fin n → α} (h : empiricalPMF x = empiricalPMF y) :
    ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  have hcnt : ∀ a : α, empiricalCount x a = empiricalCount y a := empiricalPMF_eq_iff.mp h
  have hcard : ∀ a : α,
      Fintype.card {i : Fin n // y i = a} = Fintype.card {i : Fin n // x i = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (hcnt a).symm
  let eFib : ∀ a : α, {i : Fin n // y i = a} ≃ {i : Fin n // x i = a} :=
    fun a ↦ Fintype.equivOfCardEq (hcard a)
  let eY : Fin n ≃ Σ a : α, {i : Fin n // y i = a} :=
    { toFun := fun i ↦ ⟨y i, ⟨i, rfl⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨a, ⟨i, hi⟩⟩ ↦ by subst hi; rfl }
  let eX : Fin n ≃ Σ a : α, {i : Fin n // x i = a} :=
    { toFun := fun i ↦ ⟨x i, ⟨i, rfl⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨a, ⟨i, hi⟩⟩ ↦ by subst hi; rfl }
  refine ⟨eY.trans ((Equiv.sigmaCongrRight eFib).trans eX.symm), funext fun i ↦ ?_⟩
  exact (eFib (y i) ⟨i, rfl⟩).property.symm

end EmpiricalCountsAndPMF

section EmpiricalPMFSubtype

/-- The finite subtype of $n$-agent empirical probability mass functions on a finite type $\alpha$,
consisting of all `PMF α` realized by some profile $x : \mathrm{Fin}\,n \to \alpha$. -/
abbrev EmpiricalPMF (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) [NeZero n] : Type _ :=
  {z : PMF α // ∃ x : Fin n → α, empiricalPMF x = z}

/-- Embed a finite profile $x : \mathrm{Fin}\,n \to \alpha$ into
`PaperLib.ProbabilityTheory.EmpiricalPMF α n` via its empirical `PMF`. -/
noncomputable def toEmpiricalPMF {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) : EmpiricalPMF α n :=
  ⟨empiricalPMF x, x, rfl⟩

/-- Unfolding formula for `PaperLib.ProbabilityTheory.toEmpiricalPMF`. -/
lemma toEmpiricalPMF_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) :
    toEmpiricalPMF x = ⟨empiricalPMF x, x, rfl⟩ := by
  rfl

/-- The underlying `PMF` of `PaperLib.ProbabilityTheory.toEmpiricalPMF x` is
`PaperLib.ProbabilityTheory.empiricalPMF x`. -/
@[simp, grind =]
lemma coe_toEmpiricalPMF {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) :
    (toEmpiricalPMF x).val = empiricalPMF x := by
  rfl

/-- Two profiles map to the same element of `PaperLib.ProbabilityTheory.EmpiricalPMF α n` if and
only if their empirical `PMF`s agree. -/
lemma toEmpiricalPMF_eq_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    {x y : Fin n → α} :
    toEmpiricalPMF x = toEmpiricalPMF y ↔ empiricalPMF x = empiricalPMF y :=
  Subtype.ext_iff

/-- Permuting coordinates preserves `PaperLib.ProbabilityTheory.toEmpiricalPMF`. -/
lemma toEmpiricalPMF_comp_perm {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    toEmpiricalPMF (x ∘ σ) = toEmpiricalPMF x :=
  Subtype.ext (empiricalPMF_comp_perm x σ)

/-- Fintype instance on `PaperLib.ProbabilityTheory.EmpiricalPMF α n` induced by the finite space of
profiles $\mathrm{Fin}\,n \to \alpha$. -/
noncomputable instance instFintypeEmpiricalPMF (α : Type*) [Fintype α] [DecidableEq α]
    (n : ℕ) [NeZero n] : Fintype (EmpiricalPMF α n) :=
  let _ : DecidableEq (EmpiricalPMF α n) := Classical.typeDecidableEq _
  Fintype.ofSurjective (toEmpiricalPMF (α := α) (n := n)) fun z ↦ by
    obtain ⟨x, hx⟩ := z.property
    exact ⟨x, Subtype.ext hx⟩

/-- When $\alpha$ is nonempty, `PaperLib.ProbabilityTheory.EmpiricalPMF α n` is nonempty. -/
instance instNonemptyEmpiricalPMF (α : Type*) [Fintype α] [DecidableEq α]
    (n : ℕ) [NeZero n] [Nonempty α] : Nonempty (EmpiricalPMF α n) :=
  ⟨toEmpiricalPMF (fun _ ↦ Classical.arbitrary α)⟩

/-- Real-valued probability mass evaluation $(z(a)).\mathrm{toReal}$ of an empirical `PMF`
$z \in \mathrm{EmpiricalPMF}\,\alpha\,n$. -/
noncomputable def EmpiricalPMF.eval {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) (a : α) : ℝ :=
  (z.val a).toReal

/-- Unfolding formula for `PaperLib.ProbabilityTheory.EmpiricalPMF.eval`. -/
lemma EmpiricalPMF.eval_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) (a : α) :
    z.eval a = (z.val a).toReal := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.EmpiricalPMF.eval`. -/
@[grind =]
lemma EmpiricalPMF.eval_apply {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) (a : α) :
    z.eval a = (z.val a).toReal := by
  rfl

/-- A chosen representative profile $x : \mathrm{Fin}\,n \to \alpha$ realizing
$z \in \mathrm{EmpiricalPMF}\,\alpha\,n$. -/
noncomputable def EmpiricalPMF.rep {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) : Fin n → α :=
  z.property.choose

/-- Unfolding formula for `PaperLib.ProbabilityTheory.EmpiricalPMF.rep`. -/
lemma EmpiricalPMF.rep_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) :
    z.rep = z.property.choose := by
  rfl

/-- The chosen representative `z.rep` realizes `z.1`. -/
@[simp, grind =]
lemma empiricalPMF_rep {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) :
    empiricalPMF z.rep = z.val :=
  z.property.choose_spec

/-- Embedding `z.rep` back into `PaperLib.ProbabilityTheory.EmpiricalPMF α n` recovers `z`. -/
@[simp, grind =]
lemma toEmpiricalPMF_rep {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) :
    toEmpiricalPMF z.rep = z :=
  Subtype.ext (empiricalPMF_rep z)

/-- Integer multiplicity count $n z(a) \in \mathbb{N}$ of value $a \in \alpha$ under
$z \in \mathrm{EmpiricalPMF}\,\alpha\,n$. -/
noncomputable def EmpiricalPMF.count {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) (a : α) : ℕ :=
  empiricalCount z.rep a

/-- Unfolding formula for `PaperLib.ProbabilityTheory.EmpiricalPMF.count`. -/
lemma EmpiricalPMF.count_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) (a : α) :
    z.count a = empiricalCount z.rep a := by
  rfl

/-- For any profile $x : \mathrm{Fin}\,n \to \alpha$ realizing $z$, `z.count a` agrees with
`empiricalCount x a`. -/
lemma EmpiricalPMF.count_eq_empiricalCount {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    [NeZero n] {z : EmpiricalPMF α n} {x : Fin n → α} (hx : empiricalPMF x = z.val) (a : α) :
    z.count a = empiricalCount x a :=
  empiricalPMF_eq_iff.mp ((empiricalPMF_rep z).trans hx.symm) a

/-- Evaluating `count` on `toEmpiricalPMF x` recovers `empiricalCount x`. -/
@[simp, grind =]
lemma EmpiricalPMF.count_toEmpiricalPMF {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) (a : α) :
    (toEmpiricalPMF x).count a = empiricalCount x a :=
  EmpiricalPMF.count_eq_empiricalCount rfl a

/-- Real-valued probability evaluation `z.eval a` equals `(z.count a : ℝ) / n`. -/
lemma EmpiricalPMF.eval_eq_count_div {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) (a : α) :
    z.eval a = (z.count a : ℝ) / n := by
  rw [EmpiricalPMF.eval_apply, ← empiricalPMF_rep z, toReal_empiricalPMF_apply,
    empiricalDist_apply, EmpiricalPMF.count_def]

/-- The permutation fiber $\{x : \mathrm{Fin}\,n \to \alpha \mid \mathrm{empiricalPMF}(x) =
z.1\}$ of all profiles realizing $z \in \mathrm{EmpiricalPMF}\,\alpha\,n$. -/
noncomputable def EmpiricalPMF.fiber {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) : Finset (Fin n → α) :=
  let _ : DecidablePred (fun x : Fin n → α ↦ empiricalPMF x = z.val) := Classical.decPred _
  Finset.univ.filter (fun x ↦ empiricalPMF x = z.val)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.EmpiricalPMF.fiber`. -/
lemma EmpiricalPMF.fiber_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) :
    z.fiber =
      @Finset.filter (Fin n → α) (fun x ↦ empiricalPMF x = z.val) (Classical.decPred _)
        Finset.univ := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.EmpiricalPMF.fiber`. -/
@[simp, grind =]
lemma mem_fiber_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) (x : Fin n → α) :
    x ∈ z.fiber ↔ empiricalPMF x = z.val := by
  simp [EmpiricalPMF.fiber_def]

/-- Every empirical `PMF` has a nonempty fiber in $\mathrm{Fin}\,n \to \alpha$. -/
lemma fiber_nonempty {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (z : EmpiricalPMF α n) :
    z.fiber.Nonempty :=
  ⟨z.rep, (mem_fiber_iff z z.rep).mpr (empiricalPMF_rep z)⟩

end EmpiricalPMFSubtype

section ProductSymmetryAndMultiType

/-- A coordinate permutation $\sigma$ preserving the factor laws $P_{\sigma(i)} = P_i$ leaves the
independent product `PMF` `ProbabilityTheory.prodPMF P` invariant under coordinate pushforward
$\omega \mapsto \omega \circ \sigma$. -/
theorem prodPMF_map_perm {Ω : Type*} [Fintype Ω] {n : ℕ} (P : Fin n → PMF Ω)
    (σ : Equiv.Perm (Fin n)) (hP : ∀ i, P (σ i) = P i) :
    (prodPMF P).map (fun ω ↦ ω ∘ σ) = prodPMF P := by
  classical
  ext ω'
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (ω' ∘ σ.symm)]
  · have hcomp : (ω' ∘ σ.symm) ∘ σ = ω' := by
      ext i
      simp
    simp only [hcomp, ↓reduceIte, prodPMF_apply]
    refine (Equiv.prod_comp σ (fun i ↦ P i (ω' (σ.symm i)))).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hP i, σ.symm_apply_apply]
  · intro ω _ hne
    refine ite_eq_right fun heq ↦ hne ?_
    ext i
    have hsi : ω' (σ.symm i) = ω (σ (σ.symm i)) := congr_fun heq (σ.symm i)
    simpa only [Equiv.apply_symm_apply, Function.comp_apply] using hsi.symm
  · simp

/-- For multi-type augmented profiles $x, y : \mathrm{Fin}\,n \to \Sigma \theta, X(\theta)$ with
prescribed type assignment $\tau : \mathrm{Fin}\,n \to \Theta$, equal empirical `PMF`s imply the
existence of a type-preserving coordinate permutation $\sigma$ satisfying
$\tau \circ \sigma = \tau$ and $y = x \circ \sigma$. -/
lemma exists_typePreserving_perm_of_empiricalPMF_eq {Θ : Type*} {X : Θ → Type*}
    [Fintype (Σ θ, X θ)] [DecidableEq (Σ θ, X θ)] {n : ℕ} [NeZero n]
    (τ : Fin n → Θ) {x y : Fin n → Σ θ, X θ}
    (hx : ∀ i, (x i).1 = τ i) (hy : ∀ i, (y i).1 = τ i)
    (h : empiricalPMF x = empiricalPMF y) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, τ (σ i) = τ i) ∧ y = x ∘ σ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalPMF_eq h
  refine ⟨σ, fun i ↦ ?_, hσ⟩
  have hi : (y i).1 = (x (σ i)).1 := congr_arg Sigma.fst (congr_fun hσ i)
  rw [← hx (σ i), ← hy i, hi]

end ProductSymmetryAndMultiType

section ConditionalFiberInvariance

/-- Under a permutation-invariant probability space $( \Omega, \mu )$ with invariant observation
$\mathrm{obs}$ and equivariant state profile $\mathrm{state}$ acting transitively via
$P_{\mathrm{perm}}$ on each admissible empirical fiber, any two admissible profiles $x, y$ with
the same empirical `PMF` receive equal conditional probability mass given
$\mathrm{obs}(\omega) = s$. -/
theorem sum_ite_eq_of_perm_invariant {Ω S α : Type*} [Fintype Ω] [DecidableEq S]
    [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (μ : PMF Ω) (obs : Ω → S) (state : Ω → Fin n → α)
    (admissible : (Fin n → α) → Prop) (Pperm : Equiv.Perm (Fin n) → Prop)
    (hinv : ∀ σ, Pperm σ → ∃ π : Ω ≃ Ω,
      μ.map π = μ ∧ (∀ ω, obs (π ω) = obs ω) ∧ (∀ ω, state (π ω) = state ω ∘ σ))
    (hperm : ∀ x y, admissible x → admissible y → empiricalPMF x = empiricalPMF y →
      ∃ σ, Pperm σ ∧ y = x ∘ σ)
    (s : S) {x y : Fin n → α} (hx : admissible x) (hy : admissible y)
    (hxy : empiricalPMF x = empiricalPMF y) :
    (∑ ω : Ω, if obs ω = s ∧ state ω = x then (μ ω).toReal else 0) =
      ∑ ω : Ω, if obs ω = s ∧ state ω = y then (μ ω).toReal else 0 := by
  obtain ⟨σ, hPσ, hyx⟩ := hperm x y hx hy hxy
  obtain ⟨π, hμ, hobs, hstate⟩ := hinv σ hPσ
  have hμ_apply : ∀ ω : Ω, μ (π ω) = μ ω := by
    intro ω
    have hmap : (μ.map π) (π ω) = μ ω := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ω]
      · simp
      · intro ω' _ hne
        exact ite_eq_right fun heq ↦ hne (π.injective heq.symm)
      · simp
    rw [← hmap, hμ]
  have hcomp_eq : ∀ ω : Ω, state ω ∘ σ = x ∘ σ ↔ state ω = x := by
    intro ω
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩
    have hsi := congr_fun h (σ.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hsi
  calc
    (∑ ω : Ω, if obs ω = s ∧ state ω = x then (μ ω).toReal else 0)
        = ∑ ω : Ω, if obs (π ω) = s ∧ state (π ω) = y then (μ (π ω)).toReal else 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [hobs ω, hstate ω, hyx, hcomp_eq ω, hμ_apply ω]
    _ = ∑ ω : Ω, if obs ω = s ∧ state ω = y then (μ ω).toReal else 0 :=
      π.sum_comp (fun ω ↦ if obs ω = s ∧ state ω = y then (μ ω).toReal else 0)

/-- When $\mathrm{obs}(\omega) = s$ determines the empirical `PMF` $z$ of an admissible
$\mathrm{state}(\omega)$ under the permutation-invariant setup of
`PaperLib.ProbabilityTheory.sum_ite_eq_of_perm_invariant`, the conditional sum of any cost
$\ell(\mathrm{state}(\omega))$ factors as the conditional mass times the uniform average of $\ell$
over the admissible empirical fiber. -/
theorem sum_fiber_cost_eq_uniform_avg {Ω S α : Type*} [Fintype Ω] [DecidableEq S]
    [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (μ : PMF Ω) (obs : Ω → S) (state : Ω → Fin n → α)
    (admissible : (Fin n → α) → Prop) [DecidablePred admissible]
    (Pperm : Equiv.Perm (Fin n) → Prop)
    (hadm_state : ∀ ω, admissible (state ω))
    (hinv : ∀ σ, Pperm σ → ∃ π : Ω ≃ Ω,
      μ.map π = μ ∧ (∀ ω, obs (π ω) = obs ω) ∧ (∀ ω, state (π ω) = state ω ∘ σ))
    (hperm : ∀ x y, admissible x → admissible y → empiricalPMF x = empiricalPMF y →
      ∃ σ, Pperm σ ∧ y = x ∘ σ)
    (s : S) (z : EmpiricalPMF α n)
    (hobs : ∀ ω, obs ω = s → empiricalPMF (state ω) = z.val)
    (hfib : (z.fiber.filter admissible).Nonempty) (ℓ : (Fin n → α) → ℝ) :
    (∑ ω : Ω, if obs ω = s then (μ ω).toReal * ℓ (state ω) else 0) =
      (∑ ω : Ω, if obs ω = s then (μ ω).toReal else 0) *
        ((∑ x ∈ z.fiber.filter admissible, ℓ x) / ((z.fiber.filter admissible).card : ℝ)) := by
  let F : Finset (Fin n → α) := z.fiber.filter admissible
  let c : (Fin n → α) → ℝ := fun x ↦ ∑ ω : Ω, if obs ω = s ∧ state ω = x then (μ ω).toReal else 0
  have hsum_expand : ∀ (f : (Fin n → α) → ℝ),
      (∑ ω : Ω, if obs ω = s then (μ ω).toReal * f (state ω) else 0) =
        ∑ x ∈ F, c x * f x := by
    intro f
    have hsplit : ∀ ω : Ω, (if obs ω = s then (μ ω).toReal * f (state ω) else 0) =
        ∑ x ∈ F, if obs ω = s ∧ state ω = x then (μ ω).toReal * f x else 0 := by
      intro ω
      by_cases hs : obs ω = s
      · have hmem : state ω ∈ F := Finset.mem_filter.mpr
          ⟨(mem_fiber_iff z (state ω)).mpr (hobs ω hs), hadm_state ω⟩
        rw [ite_eq_left hs, Finset.sum_eq_single (state ω)]
        · simp [hs]
        · intro x _ hxne
          simp [Ne.symm hxne]
        · intro hnot
          exact absurd hmem hnot
      · rw [ite_eq_right hs]
        exact (Finset.sum_eq_zero fun x _ ↦ by simp [hs]).symm
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hite : ∀ ω : Ω, (if obs ω = s ∧ state ω = x then (μ ω).toReal * f x else 0) =
        (if obs ω = s ∧ state ω = x then (μ ω).toReal else 0) * f x := by
      intro ω
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_mul]
    rfl
  have hc_const : ∀ x ∈ F, ∀ y ∈ F, c x = c y := by
    intro x hx y hy
    have hxm := Finset.mem_filter.mp hx
    have hym := Finset.mem_filter.mp hy
    exact sum_ite_eq_of_perm_invariant μ obs state admissible Pperm hinv hperm s
      hxm.2 hym.2 (((mem_fiber_iff z x).mp hxm.1).trans ((mem_fiber_iff z y).mp hym.1).symm)
  have hmass : ∑ x ∈ F, c x = ∑ ω : Ω, if obs ω = s then (μ ω).toReal else 0 := by
    simpa only [mul_one] using (hsum_expand (fun _ ↦ 1)).symm
  have hc_val : ∀ x ∈ F,
      c x = (∑ ω : Ω, if obs ω = s then (μ ω).toReal else 0) / (F.card : ℝ) := by
    intro x hx
    have hsum_x : ∑ y ∈ F, c y = (F.card : ℝ) * c x := by
      rw [Finset.sum_congr rfl (fun y hy ↦ (hc_const x hx y hy).symm), Finset.sum_const,
        nsmul_eq_mul]
    rw [hmass] at hsum_x
    have hcard_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos hfib).ne'
    exact eq_div_of_mul_eq hcard_ne (mul_comm (c x) (F.card : ℝ) ▸ hsum_x.symm)
  rw [hsum_expand ℓ]
  calc
    ∑ x ∈ F, c x * ℓ x
        = ∑ x ∈ F, ((∑ ω : Ω, if obs ω = s then (μ ω).toReal else 0) / (F.card : ℝ)) * ℓ x :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hc_val x hx]
    _ = ((∑ ω : Ω, if obs ω = s then (μ ω).toReal else 0) / (F.card : ℝ)) * ∑ x ∈ F, ℓ x :=
      (Finset.mul_sum F ℓ _).symm
    _ = (∑ ω : Ω, if obs ω = s then (μ ω).toReal else 0) * ((∑ x ∈ F, ℓ x) / (F.card : ℝ)) := by
      ring

/-- Under a permutation-invariant noise distribution $P_W$ on $\mathrm{Fin}\,n \to W$ and a
homogeneous coordinatewise transition map $\mathrm{step} : \alpha \to W \to \beta$, profiles $x, y$
related by a symmetry permutation $\sigma \in P_{\mathrm{perm}}$ induce the same pushforward law
on the next-step empirical `PMF`. -/
theorem map_empiricalPMF_step_eq_of_perm {α W β : Type*} [Fintype β] [DecidableEq β]
    {n : ℕ} [NeZero n] (P_W : PMF (Fin n → W)) (Pperm : Equiv.Perm (Fin n) → Prop)
    (hPW : ∀ σ, Pperm σ → P_W.map (· ∘ σ) = P_W) (step : α → W → β)
    {x y : Fin n → α} (hxy : ∃ σ, Pperm σ ∧ y = x ∘ σ) :
    P_W.map (fun w ↦ empiricalPMF (fun i ↦ step (x i) (w i))) =
      P_W.map (fun w ↦ empiricalPMF (fun i ↦ step (y i) (w i))) := by
  obtain ⟨σ, hPσ, hyx⟩ := hxy
  conv_rhs => rw [← hPW σ hPσ, PMF.map_comp]
  refine congr_arg (fun f ↦ P_W.map f) (funext fun w ↦ ?_)
  have hcomp : (fun i ↦ step (y i) ((w ∘ σ) i)) = (fun i ↦ step (x i) (w i)) ∘ σ := by
    ext i
    simp [hyx]
  rw [Function.comp_apply, hcomp, empiricalPMF_comp_perm]

/-- Under the permutation-invariant setup of
`PaperLib.ProbabilityTheory.sum_fiber_cost_eq_uniform_avg` with permutation-invariant noise law
$P_W$, the conditional expected transition probability to any
next empirical `PMF` $z'$ factors as the conditional mass times the single-profile transition
probability evaluated at any admissible fiber representative $x_0$. -/
theorem sum_fiber_next_empiricalPMF_eq {Ω S α W β : Type*} [Fintype Ω] [DecidableEq S]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {n : ℕ} [NeZero n]
    (μ : PMF Ω) (obs : Ω → S) (state : Ω → Fin n → α)
    (admissible : (Fin n → α) → Prop) [DecidablePred admissible]
    (Pperm : Equiv.Perm (Fin n) → Prop)
    (hadm_state : ∀ ω, admissible (state ω))
    (hinv : ∀ σ, Pperm σ → ∃ π : Ω ≃ Ω,
      μ.map π = μ ∧ (∀ ω, obs (π ω) = obs ω) ∧ (∀ ω, state (π ω) = state ω ∘ σ))
    (hperm : ∀ x y, admissible x → admissible y → empiricalPMF x = empiricalPMF y →
      ∃ σ, Pperm σ ∧ y = x ∘ σ)
    (P_W : PMF (Fin n → W)) (hPW : ∀ σ, Pperm σ → P_W.map (· ∘ σ) = P_W)
    (step : α → W → β) (s : S) (z : EmpiricalPMF α n) (z' : PMF β)
    (hobs : ∀ ω, obs ω = s → empiricalPMF (state ω) = z.val)
    {x₀ : Fin n → α} (hx₀ : x₀ ∈ z.fiber.filter admissible) :
    (∑ ω : Ω, if obs ω = s then (μ ω).toReal *
        (P_W.map (fun w ↦ empiricalPMF (fun i ↦ step (state ω i) (w i))) z').toReal else 0) =
      (∑ ω : Ω, if obs ω = s then (μ ω).toReal else 0) *
        (P_W.map (fun w ↦ empiricalPMF (fun i ↦ step (x₀ i) (w i))) z').toReal := by
  let ℓ : (Fin n → α) → ℝ :=
    fun x ↦ (P_W.map (fun w ↦ empiricalPMF (fun i ↦ step (x i) (w i))) z').toReal
  let F : Finset (Fin n → α) := z.fiber.filter admissible
  have hfib : F.Nonempty := ⟨x₀, hx₀⟩
  rw [sum_fiber_cost_eq_uniform_avg μ obs state admissible Pperm hadm_state hinv hperm s
    z hobs hfib ℓ]
  have hx₀m := Finset.mem_filter.mp hx₀
  have hℓ : ∀ x ∈ F, ℓ x = ℓ x₀ := by
    intro x hx
    have hxm := Finset.mem_filter.mp hx
    have hmap : P_W.map (fun w ↦ empiricalPMF (fun i ↦ step (x i) (w i))) =
        P_W.map (fun w ↦ empiricalPMF (fun i ↦ step (x₀ i) (w i))) :=
      (map_empiricalPMF_step_eq_of_perm P_W Pperm hPW step
        (hperm x₀ x hx₀m.2 hxm.2 (((mem_fiber_iff z x₀).mp hx₀m.1).trans
          ((mem_fiber_iff z x).mp hxm.1).symm))).symm
    exact congr_arg (fun p : PMF (PMF β) ↦ (p z').toReal) hmap
  have hcard_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos hfib).ne'
  have havg : (∑ x ∈ F, ℓ x) / (F.card : ℝ) = ℓ x₀ := by
    rw [Finset.sum_congr rfl hℓ, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_ne]
  rw [havg]

end ConditionalFiberInvariance

section Witnesses

/-- Non-vacuity witness on $\mathrm{Fin}\,2$: there exist two distinct profiles in the same
empirical `PMF` fiber differing by `Equiv.swap 0 1`. -/
lemma exists_ne_mem_fiber_fin_two :
    ∃ (z : EmpiricalPMF (Fin 2) 2) (x y : Fin 2 → Fin 2),
      x ∈ z.fiber ∧ y ∈ z.fiber ∧ x ≠ y ∧ y = x ∘ Equiv.swap 0 1 := by
  let x : Fin 2 → Fin 2 := id
  let y : Fin 2 → Fin 2 := x ∘ Equiv.swap 0 1
  refine ⟨toEmpiricalPMF x, x, y, ?_, ?_, ?_, rfl⟩
  · exact (mem_fiber_iff (toEmpiricalPMF x) x).mpr rfl
  · exact (mem_fiber_iff (toEmpiricalPMF x) y).mpr (empiricalPMF_comp_perm x (Equiv.swap 0 1))
  · intro heq
    have h0 : x 0 = y 0 := congr_fun heq 0
    simp [x, y] at h0

/-- Sharpness witness on $\mathrm{Fin}\,2$: there exist two profiles in $\mathrm{Fin}\,2 \to
\mathrm{Fin}\,2$ with distinct empirical `PMF`s. -/
lemma exists_empiricalPMF_ne_fin_two :
    ∃ x y : Fin 2 → Fin 2, empiricalPMF x ≠ empiricalPMF y := by
  refine ⟨fun _ ↦ 0, id, fun heq ↦ ?_⟩
  have h0 := (empiricalPMF_eq_iff.mp heq) 0
  have h1 : empiricalCount (fun _ : Fin 2 ↦ (0 : Fin 2)) 0 = 2 := by decide
  have h2 : empiricalCount (id : Fin 2 → Fin 2) 0 = 1 := by decide
  omega

/-- Non-vacuity witness for `PaperLib.ProbabilityTheory.sum_fiber_cost_eq_uniform_avg` on
$\mathrm{Fin}\,2$: under a non-uniform binary product law with prior $(1/3, 2/3)$ and an
asymmetric cost taking values
$1$ and $3$ on the two-point fiber where $0$ occurs once, all hypotheses hold jointly and the
conditional cost sum evaluates to $8 / 9$. -/
lemma exists_sum_fiber_cost_eq_uniform_avg_fin_two :
    ∃ (μ : PMF (Fin 2 → Fin 2)) (obs : (Fin 2 → Fin 2) → ℕ)
      (state : (Fin 2 → Fin 2) → Fin 2 → Fin 2) (z : EmpiricalPMF (Fin 2) 2)
      (ℓ : (Fin 2 → Fin 2) → ℝ),
      (∀ ω, obs ω = 1 → empiricalPMF (state ω) = z.val) ∧
      (∑ ω : Fin 2 → Fin 2, if obs ω = 1 then (μ ω).toReal * ℓ (state ω) else 0) =
        (∑ ω : Fin 2 → Fin 2, if obs ω = 1 then (μ ω).toReal else 0) *
          ((∑ x ∈ z.fiber, ℓ x) / (z.fiber.card : ℝ)) ∧
      (∑ ω : Fin 2 → Fin 2, if obs ω = 1 then (μ ω).toReal * ℓ (state ω) else 0) = 8 / 9 := by
  have hp : IsProbDist (binaryPrior (1 / 3 : ℝ)) :=
    isProbDist_binaryPrior (by norm_num) (by norm_num)
  let p0 : PMF (Fin 2) := hp.toPMF
  let μ : PMF (Fin 2 → Fin 2) := prodPMF (fun _ : Fin 2 ↦ p0)
  let obs : (Fin 2 → Fin 2) → ℕ := fun ω ↦ empiricalCount ω 0
  let x₀ : Fin 2 → Fin 2 := id
  let z : EmpiricalPMF (Fin 2) 2 := toEmpiricalPMF x₀
  let ℓ : (Fin 2 → Fin 2) → ℝ := fun x ↦ if x 0 = 0 then 1 else 3
  have hobs : ∀ ω, obs ω = 1 → empiricalPMF (id ω) = z.val := by
    intro ω h1
    refine empiricalPMF_eq_iff.mpr fun a ↦ ?_
    have hsumω : empiricalCount ω 0 + empiricalCount ω 1 = 2 := by
      simpa [Fin.sum_univ_two] using sum_empiricalCount ω
    have hx0 : empiricalCount x₀ 0 = 1 := by decide
    have hx1 : empiricalCount x₀ 1 = 1 := by decide
    fin_cases a
    · exact h1.trans hx0.symm
    · simp only [Fin.isValue, Fin.mk_one, id_eq]
      dsimp [obs] at h1
      omega
  have hinv : ∀ σ : Equiv.Perm (Fin 2), True → ∃ π : (Fin 2 → Fin 2) ≃ (Fin 2 → Fin 2),
      μ.map π = μ ∧ (∀ ω, obs (π ω) = obs ω) ∧ (∀ ω, id (π ω) = id ω ∘ σ) := by
    intro σ _
    let π : (Fin 2 → Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun ω ↦ ω ∘ σ
        invFun := fun ω ↦ ω ∘ σ.symm
        left_inv := fun ω ↦ by ext i; simp
        right_inv := fun ω ↦ by ext i; simp }
    refine ⟨π, prodPMF_map_perm (fun _ : Fin 2 ↦ p0) σ (fun _ ↦ rfl), ?_, fun _ ↦ rfl⟩
    intro ω
    exact empiricalCount_comp_perm ω σ 0
  have hperm : ∀ x y : Fin 2 → Fin 2, True → True → empiricalPMF x = empiricalPMF y →
      ∃ σ : Equiv.Perm (Fin 2), True ∧ y = x ∘ σ := by
    intro x y _ _ hxy
    obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalPMF_eq hxy
    exact ⟨σ, trivial, hσ⟩
  have hfib : (z.fiber.filter (fun _ ↦ True)).Nonempty := by
    simpa only [Finset.filter_true] using fiber_nonempty z
  have hmain := sum_fiber_cost_eq_uniform_avg μ obs id (fun _ ↦ True) (fun _ ↦ True)
    (fun _ ↦ trivial) hinv hperm 1 z hobs hfib ℓ
  simp only [Finset.filter_true] at hmain
  have heval : (∑ ω : Fin 2 → Fin 2, if obs ω = 1 then (μ ω).toReal * ℓ (id ω) else 0) =
      8 / 9 := by
    have hμ0 : (p0 0).toReal = 1 / 3 := by
      simp [p0]
    have hμ1 : (p0 1).toReal = 2 / 3 := by
      rw [hp.toReal_toPMF_apply 1, binaryPrior_one]
      norm_num
    have htoReal : ∀ ω : Fin 2 → Fin 2, (μ ω).toReal = (p0 (ω 0)).toReal * (p0 (ω 1)).toReal := by
      intro ω
      simp [μ, Fin.prod_univ_two]
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun ω ↦ (ω 0, ω 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun ω ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h00 : obs (e.symm (0, 0)) = 2 := by decide
    have h01 : obs (e.symm (0, 1)) = 1 := by decide
    have h10 : obs (e.symm (1, 0)) = 1 := by decide
    have h11 : obs (e.symm (1, 1)) = 0 := by decide
    have he01_0 : e.symm (0, 1) 0 = 0 := by rfl
    have he01_1 : e.symm (0, 1) 1 = 1 := by rfl
    have he10_0 : e.symm (1, 0) 0 = 1 := by rfl
    have he10_1 : e.symm (1, 0) 1 = 0 := by rfl
    simp_rw [htoReal]
    rw [h00, h01, h10, h11]
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, id_eq]
    dsimp only [ℓ]
    rw [he01_0, he01_1, he10_0, he10_1, hμ0, hμ1]
    norm_num
  exact ⟨μ, obs, id, z, ℓ, hobs, hmain, heval⟩

end Witnesses

end PaperLib.ProbabilityTheory
