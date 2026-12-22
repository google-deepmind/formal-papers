module

public import TauCeti.Analysis.Convex.L1Ball

import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Hypercube Sign Vectors, Norm Unit-Ball Domains, and Online Prefix Discrepancy

This module develops the foundational objects, unit-ball vector domains, and infimum attainment
theorems for combinatorial and geometric discrepancy theory over finite coordinate spaces.

1. **Hypercube sign vectors (`Discrepancy.IsSignVector`, `Discrepancy.SignVec`)**: pointwise
   magnitude and square characterizations (`Discrepancy.isSignVector_tfae`), $\ell_\infty$/$\ell_1$/
   $\ell_2$ norms, the Boolean parameterization `Discrepancy.signVecOfBool`, the bijection
   `Discrepancy.signVecEquiv` to $\alpha \to \mathrm{Bool}$ of cardinality $2^{|\alpha|}$, and the
   finite-choice infimum attainment theorem `Discrepancy.exists_forall_le_sInf_of_finite`.
2. **Beck--Fiala and Komlós domains (`TauCeti.l1Ball`, `Discrepancy.komlosBall`)**: cross-exponent
   norm bounds (`Discrepancy.sum_sq_le_sq_sum_abs`, `Discrepancy.norm_toLp_two_le_norm_toLp_one`,
   `Discrepancy.norm_le_norm_toLp_two`, `Discrepancy.norm_le_norm_toLp_one`,
   `Discrepancy.norm_toLp_one_le_sqrt_card_mul_norm_toLp_two`), convexity and
   compactness of `Discrepancy.komlosBall`, strict domain inclusion
   (`Discrepancy.l1Ball_subset_komlosBall`, `Discrepancy.exists_mem_komlosBall_notMem_l1Ball`),
   zero-extension stability, and sequence predicates `Discrepancy.IsBeckFialaSeq` and
   `Discrepancy.IsKomlosSeq`.
3. **Classical and online prefix discrepancy (`Discrepancy.HasDiscrepancyAtMost`,
   `Discrepancy.HasPrefixDiscrepancyAtMost`, `Discrepancy.prefixDiscrepancy`)**: domain-wide bounds
   `Discrepancy.IsPrefixDiscrepancyBound`, Beck--Fiala and Komlós specializations
   (`Discrepancy.IsBeckFialaBound`, `Discrepancy.IsPrefixBeckFialaBound`,
   `Discrepancy.IsPrefixKomlosBound`, `Discrepancy.prefixBeckFialaDiscrepancy`,
   `Discrepancy.prefixKomlosDiscrepancy`), unconditional attainment, horizon/dimension monotonicity,
   and non-trivial witnesses on $\mathbb{R}^2$.

## Main declarations

- `Discrepancy.IsSignVector`, `Discrepancy.SignVec`, `Discrepancy.signVecOfBool`,
  `Discrepancy.signVecEquiv`, `Discrepancy.instFintypeSignVec`, `Discrepancy.card_signVec`:
  sign vectors in $\{-1, 1\}^\alpha$, Boolean equivalence, and cardinality $2^{|\alpha|}$.
- `Discrepancy.exists_forall_le_sInf_of_finite`: finite-choice infimum attainment for real bounds.
- `Discrepancy.komlosBall`, `Discrepancy.l1Ball_subset_komlosBall`,
  `Discrepancy.exists_mem_komlosBall_notMem_l1Ball`, `Discrepancy.IsBeckFialaSeq`,
  `Discrepancy.IsKomlosSeq`: Euclidean unit ball, strict $\ell_1 \subsetneq \ell_2$ separation, and
  unit-ball vector sequences.
- `Discrepancy.HasDiscrepancyAtMost`, `Discrepancy.HasPrefixDiscrepancyAtMost`,
  `Discrepancy.IsPrefixDiscrepancyBound`, `Discrepancy.prefixDiscrepancy`: classical and online
  prefix discrepancy predicates and optimal domain prefix discrepancy.
- `Discrepancy.IsBeckFialaBound`, `Discrepancy.IsPrefixBeckFialaBound`,
  `Discrepancy.IsPrefixKomlosBound`, `Discrepancy.prefixBeckFialaDiscrepancy`,
  `Discrepancy.prefixKomlosDiscrepancy`: Beck--Fiala and Komlós bounds and optimal discrepancies.
-/

@[expose] public section

namespace Discrepancy

/-! ### Section 1: Hypercube Sign Vectors and Finite Infimum Attainment -/

section SignVectors

variable {α β : Type*}

/-- A vector $\varepsilon : \alpha \to \mathbb{R}$ is a hypercube sign vector if every coordinate
equals $1$ or $-1$. -/
def IsSignVector (ε : α → ℝ) : Prop := ∀ j, ε j = 1 ∨ ε j = -1

/-- Explicit definitional formula for `Discrepancy.IsSignVector`. -/
lemma isSignVector_def (ε : α → ℝ) : IsSignVector ε = (∀ j, ε j = 1 ∨ ε j = -1) := rfl

/-- Pointwise characterization of `Discrepancy.IsSignVector`. -/
@[simp, grind =] lemma isSignVector_iff {ε : α → ℝ} :
    IsSignVector ε ↔ ∀ j, ε j = 1 ∨ ε j = -1 := Iff.rfl

/-- Every coordinate of a sign vector has absolute value $1$. -/
lemma IsSignVector.abs_eq_one {ε : α → ℝ} (hε : IsSignVector ε) (j : α) : |ε j| = 1 := by
  rcases hε j with h | h <;> simp [h]

/-- Multiplying a real scalar by a sign-vector coordinate preserves its absolute value. -/
lemma IsSignVector.abs_mul {ε : α → ℝ} (hε : IsSignVector ε) (j : α) (x : ℝ) :
    |ε j * x| = |x| := by rw [_root_.abs_mul, hε.abs_eq_one j, one_mul]

/-- A real vector is a sign vector if and only if every coordinate has absolute value $1$. -/
lemma isSignVector_iff_abs_eq_one {ε : α → ℝ} : IsSignVector ε ↔ ∀ j, |ε j| = 1 :=
  ⟨fun h j ↦ h.abs_eq_one j, fun h j ↦ (abs_eq zero_le_one).mp (h j)⟩

/-- Every coordinate of a sign vector squares to $1$. -/
lemma IsSignVector.sq_eq_one {ε : α → ℝ} (hε : IsSignVector ε) (j : α) : (ε j) ^ 2 = 1 := by
  rcases hε j with h | h <;> simp [h]

/-- A real vector is a sign vector if and only if every coordinate squares to $1$. -/
lemma isSignVector_iff_sq_eq_one {ε : α → ℝ} : IsSignVector ε ↔ ∀ j, (ε j) ^ 2 = 1 :=
  ⟨fun h j ↦ h.sq_eq_one j, fun h j ↦ sq_eq_one_iff.mp (h j)⟩

/-- Three-way equivalence of `IsSignVector ε`, `|ε j| = 1`, and `(ε j) ^ 2 = 1`. -/
lemma isSignVector_tfae (ε : α → ℝ) :
    [IsSignVector ε, ∀ j, |ε j| = 1, ∀ j, (ε j) ^ 2 = 1].TFAE := by
  tfae_have 1 ↔ 2 := isSignVector_iff_abs_eq_one
  tfae_have 1 ↔ 3 := isSignVector_iff_sq_eq_one
  tfae_finish

/-- Negating a sign vector produces a sign vector. -/
lemma IsSignVector.neg {ε : α → ℝ} (hε : IsSignVector ε) : IsSignVector (-ε) := fun j ↦ by
  rcases hε j with h | h <;> simp [h]

/-- Negating a vector preserves `Discrepancy.IsSignVector`. -/
lemma isSignVector_neg_iff {ε : α → ℝ} : IsSignVector (-ε) ↔ IsSignVector ε :=
  ⟨fun h ↦ neg_neg ε ▸ h.neg, IsSignVector.neg⟩

/-- Precomposing a sign vector with any map preserves `Discrepancy.IsSignVector`. -/
lemma IsSignVector.comp {ε : β → ℝ} (hε : IsSignVector ε) (f : α → β) : IsSignVector (ε ∘ f) :=
  fun a ↦ hε (f a)

/-- Reindexing along an equivalence preserves `Discrepancy.IsSignVector`. -/
lemma isSignVector_comp_equiv_iff (e : α ≃ β) {ε : β → ℝ} :
    IsSignVector (ε ∘ e) ↔ IsSignVector ε :=
  ⟨fun h b ↦ by simpa using h (e.symm b), fun h ↦ h.comp e⟩

/-- Every sign vector lies in the unit hypercube $[-1, 1]^\alpha$. -/
lemma IsSignVector.mem_Icc_neg_one_one {ε : α → ℝ} (hε : IsSignVector ε) :
    ε ∈ Set.Icc (-1 : α → ℝ) 1 :=
  Set.mem_Icc.mpr ⟨fun j ↦ (abs_le.mp (hε.abs_eq_one j).le).1,
    fun j ↦ (abs_le.mp (hε.abs_eq_one j).le).2⟩

/-- On a nonempty finite index type, every sign vector has supremum norm $1$. -/
lemma IsSignVector.norm_eq_one [Fintype α] [Nonempty α] {ε : α → ℝ} (hε : IsSignVector ε) :
    ‖ε‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_) ?_
  · rw [Real.norm_eq_abs, hε.abs_eq_one j]
  · obtain ⟨j⟩ := ‹Nonempty α›
    simpa [Real.norm_eq_abs, hε.abs_eq_one j] using norm_le_pi_norm ε j

/-- On a finite index type $\alpha$, every sign vector has $\ell_1$ norm $|\alpha|$. -/
lemma IsSignVector.norm_toLp_one [Fintype α] {ε : α → ℝ} (hε : IsSignVector ε) :
    ‖WithLp.toLp 1 ε‖ = Fintype.card α := by
  simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs, hε.abs_eq_one]

/-- On a finite index type $\alpha$, every sign vector has $\ell_2$ norm $\sqrt{|\alpha|}$. -/
lemma IsSignVector.norm_toLp_two [Fintype α] {ε : α → ℝ} (hε : IsSignVector ε) :
    ‖WithLp.toLp 2 ε‖ = √(Fintype.card α) := by
  simp [PiLp.norm_eq_of_L2, Real.norm_eq_abs, hε.abs_eq_one]

variable (α) in
/-- The constant vector $1$ on $\alpha$ is a hypercube sign vector. -/
lemma isSignVector_const_one : IsSignVector (fun _ : α ↦ (1 : ℝ)) := fun _ ↦ Or.inl rfl

variable (α) in
/-- The constant vector $-1$ on $\alpha$ is a hypercube sign vector. -/
lemma isSignVector_const_neg_one : IsSignVector (fun _ : α ↦ (-1 : ℝ)) := fun _ ↦ Or.inr rfl

variable (α) in
/-- Every index type $\alpha$ admits at least one hypercube sign vector. -/
lemma exists_isSignVector : ∃ ε : α → ℝ, IsSignVector ε := ⟨fun _ ↦ 1, isSignVector_const_one α⟩

/-- Every nontrivial index type admits a non-constant sign vector taking both $1$ and $-1$. -/
lemma exists_ne_const_isSignVector [Nontrivial α] :
    ∃ ε : α → ℝ, IsSignVector ε ∧ ∃ i j : α, ε i ≠ ε j := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  refine ⟨fun x ↦ if x = i then 1 else -1, fun x ↦ ?_, i, j, by norm_num [hij.symm]⟩
  by_cases hx : x = i <;> simp [hx]

/-- On any nonempty index type $\alpha$, the zero vector is not a hypercube sign vector. -/
lemma not_isSignVector_zero [Nonempty α] : ¬ IsSignVector (0 : α → ℝ) :=
  fun h ↦ by simpa using h.abs_eq_one (Classical.arbitrary α)

/-- On any nonempty index type $\alpha$, the constant vector $2$ is not a hypercube sign vector. -/
lemma not_isSignVector_const_two [Nonempty α] : ¬ IsSignVector (fun _ : α ↦ (2 : ℝ)) := by
  intro h; have h1 := h.abs_eq_one (Classical.arbitrary α); norm_num at h1

/-- Every nontrivial index type admits a nonzero vector that is not a hypercube sign vector. -/
lemma exists_ne_zero_not_isSignVector [Nontrivial α] :
    ∃ ε : α → ℝ, ε ≠ 0 ∧ ¬ IsSignVector ε :=
  ⟨fun _ ↦ 2, fun h ↦ two_ne_zero (congr_fun h (Classical.arbitrary α)), not_isSignVector_const_two⟩

/-- Sign vector from $b : \alpha \to \mathrm{Bool}$, sending `true` to $1$ and `false` to $-1$. -/
def signVecOfBool (b : α → Bool) (j : α) : ℝ := if b j then 1 else -1

/-- Function-level definitional formula for `Discrepancy.signVecOfBool`. -/
lemma signVecOfBool_def (b : α → Bool) : signVecOfBool b = fun j ↦ if b j then 1 else -1 := rfl

/-- Pointwise evaluation formula for `Discrepancy.signVecOfBool`. -/
@[simp, grind =] lemma signVecOfBool_apply (b : α → Bool) (j : α) :
    signVecOfBool b j = if b j then 1 else -1 := rfl

/-- Every vector constructed by `Discrepancy.signVecOfBool` is a sign vector. -/
lemma isSignVector_signVecOfBool (b : α → Bool) : IsSignVector (signVecOfBool b) := fun j ↦ by
  cases hb : b j <;> simp [hb]

/-- Every sign vector arises as `Discrepancy.signVecOfBool` of a Boolean tuple. -/
lemma exists_bool_eq_signVecOfBool {ε : α → ℝ} (hε : IsSignVector ε) :
    ∃ b : α → Bool, ε = signVecOfBool b := by
  classical
  refine ⟨fun j ↦ decide (ε j = 1), funext fun j ↦ ?_⟩
  rcases hε j with h | h <;> simp [h]

/-- The bundled subtype of hypercube sign vectors on $\alpha$. -/
abbrev SignVec (α : Type*) := {ε : α → ℝ // IsSignVector ε}

/-- Canonical equivalence between $\alpha \to \mathrm{Bool}$ and `Discrepancy.SignVec α`. -/
noncomputable def signVecEquiv : (α → Bool) ≃ SignVec α where
  toFun b := ⟨signVecOfBool b, isSignVector_signVecOfBool b⟩
  invFun ε j := @decide (ε.val j = 1) (Classical.propDecidable _)
  left_inv b := by ext j; cases hb : b j <;> norm_num [signVecOfBool, hb]
  right_inv ε := Subtype.ext <| funext fun j ↦ by
    rcases ε.property j with h | h <;> norm_num [signVecOfBool, h]

/-- Explicit definitional formula for `Discrepancy.signVecEquiv`. -/
lemma signVecEquiv_def (b : α → Bool) :
    signVecEquiv b = ⟨signVecOfBool b, isSignVector_signVecOfBool b⟩ := rfl

/-- Coercing `Discrepancy.signVecEquiv b` to $\alpha \to \mathbb{R}$ gives `signVecOfBool b`. -/
@[simp, grind =] lemma signVecEquiv_coe (b : α → Bool) :
    (signVecEquiv b : α → ℝ) = signVecOfBool b := rfl

/-- Pointwise evaluation of the underlying vector of `Discrepancy.signVecEquiv b`. -/
lemma signVecEquiv_apply_coe (b : α → Bool) (j : α) :
    (signVecEquiv b : α → ℝ) j = if b j then 1 else -1 := rfl

/-- Inverse evaluation of `Discrepancy.signVecEquiv`, testing whether each coordinate equals $1$. -/
@[simp] lemma signVecEquiv_symm_apply (ε : SignVec α) (j : α) [Decidable (ε.val j = 1)] :
    signVecEquiv.symm ε j = decide (ε.val j = 1) := by dsimp [signVecEquiv]; congr!

/-- Finite type structure on `Discrepancy.SignVec α` induced via `Discrepancy.signVecEquiv`. -/
@[instance_reducible]
noncomputable def instFintypeSignVec (α : Type*) [Fintype α] : Fintype (SignVec α) := by
  classical exact Fintype.ofEquiv (α → Bool) signVecEquiv
attribute [scoped instance] instFintypeSignVec

/-- Over a finite index type $\alpha$, there are $2^{|\alpha|}$ hypercube sign vectors. -/
@[simp] lemma card_signVec (α : Type*) [Fintype α] :
    Fintype.card (SignVec α) = 2 ^ Fintype.card α := by
  classical simpa using Fintype.card_congr (signVecEquiv (α := α)).symm

/-- Finite-choice infimum attainment: if $\alpha$ is nonempty and finite, $S \subseteq \mathbb{R}$
is nonempty and bounded below, and for every $C \in S$ some $a \in \alpha$ satisfies
$\forall x, B(a, x) \le C$, then some $a \in \alpha$ has $\forall x, B(a, x) \le \inf S$. -/
theorem exists_forall_le_sInf_of_finite [Finite α] [Nonempty α]
    (B : α → β → ℝ) {S : Set ℝ} (hBdd : BddBelow S) (hS : S.Nonempty)
    (h : ∀ C ∈ S, ∃ a : α, ∀ x : β, B a x ≤ C) : ∃ a : α, ∀ x : β, B a x ≤ sInf S := by
  cases nonempty_fintype α
  by_contra! hno
  choose f hf using hno
  let C₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun a ↦ B a (f a))
  have hlt : sInf S < C₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hf a
  obtain ⟨C, hCS, hCC₁⟩ := (csInf_lt_iff hBdd hS).mp hlt
  obtain ⟨a, ha⟩ := h C hCS
  have hle : C₁ ≤ B a (f a) := Finset.inf'_le (fun a' ↦ B a' (f a')) (Finset.mem_univ a)
  linarith [ha (f a)]
end SignVectors
/-! ### Section 2: Beck--Fiala (`TauCeti.l1Ball`) and Komlós (`komlosBall`) Domains -/

section Domains

variable {ι : Type*} [Fintype ι]

/-- Membership in `TauCeti.l1Ball` is equivalent to having `PiLp 1` norm at most $1$. -/
lemma mem_l1Ball_iff_norm_toLp_le_one {v : ι → ℝ} :
    v ∈ TauCeti.l1Ball ι ↔ ‖WithLp.toLp 1 v‖ ≤ 1 := by simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs]

/-- The zero vector belongs to `TauCeti.l1Ball`. -/
lemma zero_mem_l1Ball : (0 : ι → ℝ) ∈ TauCeti.l1Ball ι := by simp

/-- Every coordinate of a vector in `TauCeti.l1Ball` has absolute value at most $1$. -/
lemma abs_le_one_of_mem_l1Ball {v : ι → ℝ} (hv : v ∈ TauCeti.l1Ball ι) (i : ι) : |v i| ≤ 1 :=
  (Finset.single_le_sum (f := fun j ↦ |v j|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)).trans ((TauCeti.mem_l1Ball ι v).mp hv)

/-- Every vector in `TauCeti.l1Ball` lies in $[-1, 1]^\iota$. -/
lemma mem_Icc_neg_one_one_of_mem_l1Ball {v : ι → ℝ} (hv : v ∈ TauCeti.l1Ball ι) :
    v ∈ Set.Icc (-1 : ι → ℝ) 1 :=
  Set.mem_Icc.mpr ⟨fun i ↦ (abs_le.mp (abs_le_one_of_mem_l1Ball hv i)).1,
    fun i ↦ (abs_le.mp (abs_le_one_of_mem_l1Ball hv i)).2⟩

/-- Sum of squares bounded by squared $\ell_1$ sum: $\sum_i v_i^2 \le (\sum_i |v_i|)^2$. -/
lemma sum_sq_le_sq_sum_abs (v : ι → ℝ) : ∑ i, (v i) ^ 2 ≤ (∑ i, |v i|) ^ 2 :=
  calc
    ∑ i, (v i) ^ 2 = ∑ i, |v i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs (v i)).symm
    _ ≤ (∑ i, |v i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)

/-- Cross-exponent monotonicity from $\ell_1$ to $\ell_2$: $\|v\|_2 \le \|v\|_1$. -/
lemma norm_toLp_two_le_norm_toLp_one (v : ι → ℝ) : ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 1 v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L1,
    ← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i))]
  exact Real.sqrt_le_sqrt (by simpa only [Real.norm_eq_abs, sq_abs] using sum_sq_le_sq_sum_abs v)

/-- The supremum norm on $\iota \to \mathbb{R}$ is bounded above by the $\ell_2$ norm. -/
lemma norm_le_norm_toLp_two (v : ι → ℝ) : ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  simpa only [dist_zero_right, WithLp.ofLp_toLp, WithLp.ofLp_zero] using
    PiLp.dist_ofLp_le (WithLp.toLp 2 v) 0

/-- The supremum norm on $\iota \to \mathbb{R}$ is bounded above by the $\ell_1$ norm. -/
lemma norm_le_norm_toLp_one (v : ι → ℝ) : ‖v‖ ≤ ‖WithLp.toLp 1 v‖ :=
  (norm_le_norm_toLp_two v).trans (norm_toLp_two_le_norm_toLp_one v)

/-- Cauchy--Schwarz cross-norm bound $\|v\|_1 \le \sqrt{|\iota|}\,\|v\|_2$. -/
lemma norm_toLp_one_le_sqrt_card_mul_norm_toLp_two (v : ι → ℝ) :
    ‖WithLp.toLp 1 v‖ ≤ √(Fintype.card ι) * ‖WithLp.toLp 2 v‖ := by
  simpa only [PiLp.norm_eq_of_L1, WithLp.ofLp_toLp] using
    PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 v)

variable (ι) in
/-- Closed $\ell_2$ unit ball $\{v : \iota \to \mathbb{R} \mid \sum_i v_i^2 \le 1\}$. -/
def komlosBall : Set (ι → ℝ) := {v | ∑ i, (v i) ^ 2 ≤ 1}

variable (ι) in
/-- Explicit definitional formula for `Discrepancy.komlosBall`. -/
lemma komlosBall_def : komlosBall ι = {v | ∑ i, (v i) ^ 2 ≤ 1} := rfl

/-- Membership characterization of `Discrepancy.komlosBall`. -/
@[simp, grind =] lemma mem_komlosBall_iff {v : ι → ℝ} :
    v ∈ komlosBall ι ↔ ∑ i, (v i) ^ 2 ≤ 1 := Iff.rfl

/-- Membership in `Discrepancy.komlosBall` is equivalent to having `PiLp 2` norm at most $1$. -/
lemma mem_komlosBall_iff_norm_toLp_le_one {v : ι → ℝ} :
    v ∈ komlosBall ι ↔ ‖WithLp.toLp 2 v‖ ≤ 1 := by
  simp [PiLp.norm_eq_of_L2, Real.norm_eq_abs, Real.sqrt_le_one]

variable (ι) in
/-- `Discrepancy.komlosBall` as the `WithLp.toLp 2` preimage of the unit `EuclideanSpace` ball. -/
lemma komlosBall_eq_preimage_closedBall :
    komlosBall ι = WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  ext v; simp [Metric.mem_closedBall, dist_zero_right, ← mem_komlosBall_iff_norm_toLp_le_one]

variable (ι) in
/-- The Komlós unit ball is convex. -/
theorem convex_komlosBall : Convex ℝ (komlosBall ι) := by
  rw [komlosBall_eq_preimage_closedBall]
  exact (convex_closedBall _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap

variable (ι) in
/-- The Komlós unit ball is compact in the product topology. -/
theorem isCompact_komlosBall : IsCompact (komlosBall ι) := by
  rw [komlosBall_eq_preimage_closedBall]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall _ _)

variable (ι) in
/-- The Komlós unit ball is closed. -/
theorem isClosed_komlosBall : IsClosed (komlosBall ι) := (isCompact_komlosBall ι).isClosed

/-- The Komlós unit ball is invariant under negation. -/
lemma neg_mem_komlosBall {v : ι → ℝ} : -v ∈ komlosBall ι ↔ v ∈ komlosBall ι := by simp

/-- The zero vector belongs to the Komlós unit ball. -/
lemma zero_mem_komlosBall : (0 : ι → ℝ) ∈ komlosBall ι := by simp

/-- Every coordinate of a vector in `Discrepancy.komlosBall` has square at most $1$. -/
lemma sq_le_one_of_mem_komlosBall {v : ι → ℝ} (hv : v ∈ komlosBall ι) (i : ι) : (v i) ^ 2 ≤ 1 :=
  (Finset.single_le_sum (f := fun j ↦ (v j) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)).trans (mem_komlosBall_iff.mp hv)

/-- Every coordinate of a vector in `Discrepancy.komlosBall` has absolute value at most $1$. -/
lemma abs_le_one_of_mem_komlosBall {v : ι → ℝ} (hv : v ∈ komlosBall ι) (i : ι) : |v i| ≤ 1 := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (sq_le_one_of_mem_komlosBall hv i)

/-- Every vector in `Discrepancy.komlosBall` lies in $[-1, 1]^\iota$. -/
lemma mem_Icc_neg_one_one_of_mem_komlosBall {v : ι → ℝ} (hv : v ∈ komlosBall ι) :
    v ∈ Set.Icc (-1 : ι → ℝ) 1 :=
  Set.mem_Icc.mpr ⟨fun i ↦ (abs_le.mp (abs_le_one_of_mem_komlosBall hv i)).1,
    fun i ↦ (abs_le.mp (abs_le_one_of_mem_komlosBall hv i)).2⟩

variable (ι) in
/-- The Beck--Fiala $\ell_1$ unit ball is contained in the Komlós $\ell_2$ unit ball. -/
theorem l1Ball_subset_komlosBall : TauCeti.l1Ball ι ⊆ komlosBall ι :=
  fun v hv ↦ mem_komlosBall_iff_norm_toLp_le_one.mpr
    ((norm_toLp_two_le_norm_toLp_one v).trans (mem_l1Ball_iff_norm_toLp_le_one.mp hv))

/-- A single-coordinate vector $c e_i$ with $|c| \le 1$ belongs to `TauCeti.l1Ball`. -/
lemma single_mem_l1Ball [DecidableEq ι] (i : ι) {c : ℝ} (hc : |c| ≤ 1) :
    Pi.single i c ∈ TauCeti.l1Ball ι := by
  rw [TauCeti.mem_l1Ball, Fintype.sum_eq_single i]
  · simpa using hc
  · intro j hji; simp [Pi.single_eq_of_ne hji]

/-- A single-coordinate vector $c e_i$ with $|c| \le 1$ belongs to `Discrepancy.komlosBall`. -/
lemma single_mem_komlosBall [DecidableEq ι] (i : ι) {c : ℝ} (hc : |c| ≤ 1) :
    Pi.single i c ∈ komlosBall ι := l1Ball_subset_komlosBall ι (single_mem_l1Ball i hc)

/-- Strict separation of `TauCeti.l1Ball` and `Discrepancy.komlosBall` in dimension at least two:
placing $1 / \sqrt{2}$ on two distinct coordinates produces a vector of $\ell_2$ norm $1$ and
$\ell_1$ norm $\sqrt{2} > 1$. -/
theorem exists_mem_komlosBall_notMem_l1Ball [Nontrivial ι] :
    ∃ v : ι → ℝ, v ∈ komlosBall ι ∧ v ∉ TauCeti.l1Ball ι := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let s : Finset ι := {i, j}
  have hcard : s.card = 2 := Finset.card_pair hij
  let v : ι → ℝ := fun k ↦ if k ∈ s then 1 / √2 else 0
  refine ⟨v, ?_, ?_⟩
  · rw [mem_komlosBall_iff]
    have hsum : ∑ k : ι, (v k) ^ 2 = ∑ _k ∈ s, (1 / √2 : ℝ) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [v, hk]
      · intro k _ hks; simp [v, hks]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [TauCeti.mem_l1Ball, not_le]
    have hsum : ∑ k : ι, |v k| = ∑ _k ∈ s, (1 / √2 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [v, hk]
      · intro k _ hks; simp [v, hks]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
    have hlt : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [mul_one_div, lt_div_iff₀ (by positivity), one_mul]
    exact hlt

private lemma sum_comp_extend_zero {κ : Type*} [Fintype κ] {e : ι → κ} (he : Function.Injective e)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) (v : ι → ℝ) :
    ∑ y : κ, f (Function.extend e v 0 y) = ∑ i : ι, f (v i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [he.extend_apply]
  · intro y _ hy
    rw [Function.extend_apply' _ _ _ (by simpa using hy), Pi.zero_apply, hf0]

/-- Zero-extension along an injection preserves membership in `TauCeti.l1Ball`. -/
lemma extend_mem_l1Ball {κ : Type*} [Fintype κ] {e : ι → κ} (he : Function.Injective e)
    {v : ι → ℝ} (hv : v ∈ TauCeti.l1Ball ι) : Function.extend e v 0 ∈ TauCeti.l1Ball κ := by
  rw [TauCeti.mem_l1Ball, sum_comp_extend_zero he abs abs_zero]
  exact (TauCeti.mem_l1Ball ι v).mp hv

/-- Zero-extension along an injection preserves membership in `Discrepancy.komlosBall`. -/
lemma extend_mem_komlosBall {κ : Type*} [Fintype κ] {e : ι → κ} (he : Function.Injective e)
    {v : ι → ℝ} (hv : v ∈ komlosBall ι) : Function.extend e v 0 ∈ komlosBall κ := by
  rw [mem_komlosBall_iff, sum_comp_extend_zero he (fun x ↦ x ^ 2) (by norm_num)]
  exact mem_komlosBall_iff.mp hv

section Sequences

variable {n : ℕ}

/-- A sequence $v : \mathrm{Fin}\,n \to \iota \to \mathbb{R}$ of vectors in `TauCeti.l1Ball ι`. -/
def IsBeckFialaSeq (v : Fin n → ι → ℝ) : Prop := ∀ j, v j ∈ TauCeti.l1Ball ι

/-- Explicit definitional formula for `Discrepancy.IsBeckFialaSeq`. -/
lemma isBeckFialaSeq_def (v : Fin n → ι → ℝ) :
    IsBeckFialaSeq v = (∀ j, v j ∈ TauCeti.l1Ball ι) := rfl

/-- Characterization of `Discrepancy.IsBeckFialaSeq`. -/
@[simp, grind =] lemma isBeckFialaSeq_iff {v : Fin n → ι → ℝ} :
    IsBeckFialaSeq v ↔ ∀ j, v j ∈ TauCeti.l1Ball ι := Iff.rfl

/-- Characterization of `Discrepancy.IsBeckFialaSeq` via `PiLp 1` norms. -/
lemma isBeckFialaSeq_iff_norm_toLp_le_one {v : Fin n → ι → ℝ} :
    IsBeckFialaSeq v ↔ ∀ j, ‖WithLp.toLp 1 (v j)‖ ≤ 1 :=
  forall_congr' fun _ ↦ mem_l1Ball_iff_norm_toLp_le_one

/-- Every term of a Beck--Fiala sequence lies in $[-1, 1]^\iota$. -/
lemma IsBeckFialaSeq.mem_Icc_neg_one_one {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) (j : Fin n) :
    v j ∈ Set.Icc (-1 : ι → ℝ) 1 := mem_Icc_neg_one_one_of_mem_l1Ball (hv j)

/-- The zero vector sequence is a Beck--Fiala sequence. -/
lemma isBeckFialaSeq_zero : IsBeckFialaSeq (0 : Fin n → ι → ℝ) := fun _ ↦ zero_mem_l1Ball

/-- A sequence $v : \mathrm{Fin}\,n \to \iota \to \mathbb{R}$ of vectors in `komlosBall ι`. -/
def IsKomlosSeq (v : Fin n → ι → ℝ) : Prop := ∀ j, v j ∈ komlosBall ι

/-- Explicit definitional formula for `Discrepancy.IsKomlosSeq`. -/
lemma isKomlosSeq_def (v : Fin n → ι → ℝ) : IsKomlosSeq v = (∀ j, v j ∈ komlosBall ι) := rfl

/-- Characterization of `Discrepancy.IsKomlosSeq`. -/
@[simp, grind =] lemma isKomlosSeq_iff {v : Fin n → ι → ℝ} :
    IsKomlosSeq v ↔ ∀ j, v j ∈ komlosBall ι := Iff.rfl

/-- Characterization of `Discrepancy.IsKomlosSeq` via Euclidean (`PiLp 2`) norms. -/
lemma isKomlosSeq_iff_norm_toLp_le_one {v : Fin n → ι → ℝ} :
    IsKomlosSeq v ↔ ∀ j, ‖WithLp.toLp 2 (v j)‖ ≤ 1 :=
  forall_congr' fun _ ↦ mem_komlosBall_iff_norm_toLp_le_one

/-- Every Beck--Fiala sequence is a Komlós sequence. -/
lemma IsBeckFialaSeq.isKomlosSeq {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) : IsKomlosSeq v :=
  fun j ↦ l1Ball_subset_komlosBall ι (hv j)

/-- Every entry of a Komlós sequence has square at most $1$. -/
lemma IsKomlosSeq.sq_le_one {v : Fin n → ι → ℝ} (hv : IsKomlosSeq v) (j : Fin n) (i : ι) :
    (v j i) ^ 2 ≤ 1 := sq_le_one_of_mem_komlosBall (hv j) i

/-- Every entry of a Komlós sequence has absolute value at most $1$. -/
lemma IsKomlosSeq.abs_le_one {v : Fin n → ι → ℝ} (hv : IsKomlosSeq v) (j : Fin n) (i : ι) :
    |v j i| ≤ 1 := abs_le_one_of_mem_komlosBall (hv j) i

/-- The zero vector sequence is a Komlós sequence. -/
lemma isKomlosSeq_zero : IsKomlosSeq (0 : Fin n → ι → ℝ) := fun _ ↦ zero_mem_komlosBall

/-- Non-vacuity witness: for $n > 0$ and nontrivial $\iota$, there exists a nonzero Beck--Fiala
sequence. -/
lemma exists_ne_zero_isBeckFialaSeq [NeZero n] [Nontrivial ι] :
    ∃ v : Fin n → ι → ℝ, v ≠ 0 ∧ IsBeckFialaSeq v := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨fun _ ↦ Pi.single i₀ 1, fun h ↦ ?_, fun _ ↦ single_mem_l1Ball i₀ (by norm_num)⟩
  have h1 : (Pi.single i₀ (1 : ℝ) : ι → ℝ) i₀ = 0 := congr_fun (congr_fun h ⟨0, NeZero.pos n⟩) i₀
  simp at h1

/-- Non-vacuity witness: for $n > 0$ and nontrivial $\iota$, there exists a nonzero Komlós
sequence. -/
lemma exists_ne_zero_isKomlosSeq [NeZero n] [Nontrivial ι] :
    ∃ v : Fin n → ι → ℝ, v ≠ 0 ∧ IsKomlosSeq v :=
  let ⟨v, hv0, hv⟩ := exists_ne_zero_isBeckFialaSeq (n := n) (ι := ι)
  ⟨v, hv0, hv.isKomlosSeq⟩

/-- Non-tautology witness: for $n > 0$ and nontrivial $\iota$, there exists a nonzero vector
sequence that is not a Komlós sequence. -/
lemma exists_ne_zero_not_isKomlosSeq [NeZero n] [Nontrivial ι] :
    ∃ v : Fin n → ι → ℝ, v ≠ 0 ∧ ¬ IsKomlosSeq v := by
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨fun _ _ ↦ 2,
    fun h ↦ two_ne_zero (congr_fun (congr_fun h ⟨0, NeZero.pos n⟩) i₀), fun hv ↦ ?_⟩
  have h1 := hv.abs_le_one ⟨0, NeZero.pos n⟩ i₀
  norm_num at h1

/-- Non-tautology witness: for $n > 0$ and nontrivial $\iota$, there exists a nonzero vector
sequence that is not a Beck--Fiala sequence. -/
lemma exists_ne_zero_not_isBeckFialaSeq [NeZero n] [Nontrivial ι] :
    ∃ v : Fin n → ι → ℝ, v ≠ 0 ∧ ¬ IsBeckFialaSeq v :=
  let ⟨v, hv0, hv⟩ := exists_ne_zero_not_isKomlosSeq (n := n) (ι := ι)
  ⟨v, hv0, mt IsBeckFialaSeq.isKomlosSeq hv⟩

/-- Existence of a Komlós sequence not in `IsBeckFialaSeq` for $n > 0$ and nontrivial $\iota$. -/
lemma exists_isKomlosSeq_not_isBeckFialaSeq [NeZero n] [Nontrivial ι] :
    ∃ v : Fin n → ι → ℝ, IsKomlosSeq v ∧ ¬ IsBeckFialaSeq v :=
  let ⟨u, huK, huBF⟩ := exists_mem_komlosBall_notMem_l1Ball (ι := ι)
  ⟨fun _ ↦ u, fun _ ↦ huK, fun h ↦ huBF (h ⟨0, NeZero.pos n⟩)⟩
end Sequences
end Domains
/-! ### Section 3: Classical and Online Prefix Discrepancy & Optimal Domain Discrepancies -/

section DiscrepancyBounds

section General

variable {n n₁ n₂ : ℕ} {ι : Type*}

/-- A sequence $v : \mathrm{Fin}\,n \to \iota \to \mathbb{R}$ has classical discrepancy at most $C$
if there exists $\varepsilon \in \{-1, 1\}^n$ with $|\sum_j \varepsilon_j v_{j,i}| \le C$ for all
$i \in \iota$. -/
def HasDiscrepancyAtMost (v : Fin n → ι → ℝ) (C : ℝ) : Prop :=
  ∃ ε : Fin n → ℝ, IsSignVector ε ∧ ∀ i : ι, |∑ j : Fin n, ε j * v j i| ≤ C

/-- Explicit definitional formula for `Discrepancy.HasDiscrepancyAtMost`. -/
lemma hasDiscrepancyAtMost_def (v : Fin n → ι → ℝ) (C : ℝ) :
    HasDiscrepancyAtMost v C =
      (∃ ε : Fin n → ℝ, IsSignVector ε ∧ ∀ i : ι, |∑ j : Fin n, ε j * v j i| ≤ C) := rfl

/-- Characterization of `Discrepancy.HasDiscrepancyAtMost`. -/
@[simp, grind =] lemma hasDiscrepancyAtMost_iff {v : Fin n → ι → ℝ} {C : ℝ} :
    HasDiscrepancyAtMost v C ↔
      ∃ ε : Fin n → ℝ, IsSignVector ε ∧ ∀ i : ι, |∑ j : Fin n, ε j * v j i| ≤ C := Iff.rfl

/-- Supremum-norm characterization of `Discrepancy.HasDiscrepancyAtMost` for $C \ge 0$. -/
lemma hasDiscrepancyAtMost_iff_norm_le [Fintype ι] {v : Fin n → ι → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    HasDiscrepancyAtMost v C ↔
      ∃ ε : Fin n → ℝ, IsSignVector ε ∧ ‖∑ j : Fin n, ε j • v j‖ ≤ C := by
  simp only [hasDiscrepancyAtMost_iff, pi_norm_le_iff_of_nonneg hC, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]

/-- Monotonicity of `Discrepancy.HasDiscrepancyAtMost` in the discrepancy bound $C$. -/
lemma HasDiscrepancyAtMost.mono {v : Fin n → ι → ℝ} {C₁ C₂ : ℝ}
    (h : HasDiscrepancyAtMost v C₁) (hC : C₁ ≤ C₂) : HasDiscrepancyAtMost v C₂ :=
  let ⟨ε, hε, hbound⟩ := h
  ⟨ε, hε, fun i ↦ (hbound i).trans hC⟩

/-- Over a nonempty coordinate type, any classical discrepancy bound is nonnegative. -/
lemma HasDiscrepancyAtMost.nonneg [Nonempty ι] {v : Fin n → ι → ℝ} {C : ℝ}
    (h : HasDiscrepancyAtMost v C) : 0 ≤ C :=
  let ⟨_, _, hbound⟩ := h
  (abs_nonneg _).trans (hbound (Classical.arbitrary ι))

variable (n ι) in
/-- The zero vector sequence has classical discrepancy at most $0$. -/
lemma hasDiscrepancyAtMost_zero : HasDiscrepancyAtMost (0 : Fin n → ι → ℝ) 0 :=
  ⟨fun _ ↦ 1, isSignVector_const_one (Fin n), fun _ ↦ by simp⟩

/-- Closure of `Discrepancy.HasDiscrepancyAtMost` under `sInf` of nonempty bounded-below sets. -/
theorem hasDiscrepancyAtMost_sInf (v : Fin n → ι → ℝ) {S : Set ℝ}
    (hBdd : BddBelow S) (hS : S.Nonempty) (h : ∀ C ∈ S, HasDiscrepancyAtMost v C) :
    HasDiscrepancyAtMost v (sInf S) := by
  obtain ⟨b, hb⟩ := exists_forall_le_sInf_of_finite
    (fun (b : Fin n → Bool) (i : ι) ↦ |∑ j : Fin n, signVecOfBool b j * v j i|)
    hBdd hS fun C hCS ↦ by
      obtain ⟨ε, hε, hC⟩ := h C hCS
      obtain ⟨b, rfl⟩ := exists_bool_eq_signVecOfBool hε
      exact ⟨b, hC⟩
  exact ⟨signVecOfBool b, isSignVector_signVecOfBool b, hb⟩

/-- A sequence $v : \mathrm{Fin}\,n \to \iota \to \mathbb{R}$ has prefix discrepancy at most $C$ if
there exists $\varepsilon \in \{-1, 1\}^n$ with $|\sum_{j \le k} \varepsilon_j v_{j,i}| \le C$ for
every prefix $k \in \mathrm{Fin}\,n$ and coordinate $i \in \iota$. -/
def HasPrefixDiscrepancyAtMost (v : Fin n → ι → ℝ) (C : ℝ) : Prop :=
  ∃ ε : Fin n → ℝ, IsSignVector ε ∧
    ∀ (k : Fin n) (i : ι), |∑ j ∈ Finset.Iic k, ε j * v j i| ≤ C

/-- Explicit definitional formula for `Discrepancy.HasPrefixDiscrepancyAtMost`. -/
lemma hasPrefixDiscrepancyAtMost_def (v : Fin n → ι → ℝ) (C : ℝ) :
    HasPrefixDiscrepancyAtMost v C =
      (∃ ε : Fin n → ℝ, IsSignVector ε ∧
        ∀ (k : Fin n) (i : ι), |∑ j ∈ Finset.Iic k, ε j * v j i| ≤ C) := rfl

/-- Characterization of `Discrepancy.HasPrefixDiscrepancyAtMost`. -/
@[simp, grind =] lemma hasPrefixDiscrepancyAtMost_iff {v : Fin n → ι → ℝ} {C : ℝ} :
    HasPrefixDiscrepancyAtMost v C ↔
      ∃ ε : Fin n → ℝ, IsSignVector ε ∧
        ∀ (k : Fin n) (i : ι), |∑ j ∈ Finset.Iic k, ε j * v j i| ≤ C := Iff.rfl

/-- Supremum-norm characterization of `Discrepancy.HasPrefixDiscrepancyAtMost` for $C \ge 0$. -/
lemma hasPrefixDiscrepancyAtMost_iff_norm_le [Fintype ι] {v : Fin n → ι → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    HasPrefixDiscrepancyAtMost v C ↔
      ∃ ε : Fin n → ℝ, IsSignVector ε ∧ ∀ k : Fin n, ‖∑ j ∈ Finset.Iic k, ε j • v j‖ ≤ C := by
  simp only [hasPrefixDiscrepancyAtMost_iff, pi_norm_le_iff_of_nonneg hC, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]

/-- For $n > 0$, prefix discrepancy at most $C$ implies classical discrepancy at most $C$. -/
lemma HasPrefixDiscrepancyAtMost.hasDiscrepancyAtMost [NeZero n] {v : Fin n → ι → ℝ} {C : ℝ}
    (h : HasPrefixDiscrepancyAtMost v C) : HasDiscrepancyAtMost v C := by
  obtain ⟨ε, hε, hbound⟩ := h
  let ktop : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hIic : Finset.Iic ktop = Finset.univ := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, ktop]
    exact Nat.le_sub_one_of_lt j.isLt
  exact ⟨ε, hε, fun i ↦ hIic ▸ hbound ktop i⟩

/-- Monotonicity of `Discrepancy.HasPrefixDiscrepancyAtMost` in the discrepancy bound $C$. -/
lemma HasPrefixDiscrepancyAtMost.mono {v : Fin n → ι → ℝ} {C₁ C₂ : ℝ}
    (h : HasPrefixDiscrepancyAtMost v C₁) (hC : C₁ ≤ C₂) : HasPrefixDiscrepancyAtMost v C₂ :=
  let ⟨ε, hε, hbound⟩ := h
  ⟨ε, hε, fun k i ↦ (hbound k i).trans hC⟩

/-- When $n > 0$ and $\iota$ is nonempty, any prefix discrepancy bound is nonnegative. -/
lemma HasPrefixDiscrepancyAtMost.nonneg [NeZero n] [Nonempty ι] {v : Fin n → ι → ℝ} {C : ℝ}
    (h : HasPrefixDiscrepancyAtMost v C) : 0 ≤ C := h.hasDiscrepancyAtMost.nonneg

variable (n ι) in
/-- The zero vector sequence has prefix discrepancy at most $0$. -/
lemma hasPrefixDiscrepancyAtMost_zero : HasPrefixDiscrepancyAtMost (0 : Fin n → ι → ℝ) 0 :=
  ⟨fun _ ↦ 1, isSignVector_const_one (Fin n), fun _ _ ↦ by simp⟩

/-- Closure of `HasPrefixDiscrepancyAtMost` under `sInf` of nonempty bounded-below sets. -/
theorem hasPrefixDiscrepancyAtMost_sInf (v : Fin n → ι → ℝ) {S : Set ℝ}
    (hBdd : BddBelow S) (hS : S.Nonempty) (h : ∀ C ∈ S, HasPrefixDiscrepancyAtMost v C) :
    HasPrefixDiscrepancyAtMost v (sInf S) := by
  obtain ⟨b, hb⟩ := exists_forall_le_sInf_of_finite
    (fun (b : Fin n → Bool) (p : Fin n × ι) ↦
      |∑ j ∈ Finset.Iic p.1, signVecOfBool b j * v j p.2|)
    hBdd hS fun C hCS ↦ by
      obtain ⟨ε, hε, hC⟩ := h C hCS
      obtain ⟨b, rfl⟩ := exists_bool_eq_signVecOfBool hε
      exact ⟨b, fun p ↦ hC p.1 p.2⟩
  exact ⟨signVecOfBool b, isSignVector_signVecOfBool b, fun k i ↦ hb (k, i)⟩

/-- Triangle bound $|\sum_{j \le k} \varepsilon_j v_{j,i}| \le \sum_{j \le k} |v_{j,i}|$. -/
lemma abs_signedPrefixSum_le_sum_abs {ε : Fin n → ℝ} (hε : IsSignVector ε)
    (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) :
    |∑ j ∈ Finset.Iic k, ε j * v j i| ≤ ∑ j ∈ Finset.Iic k, |v j i| :=
  (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ hε.abs_mul j (v j i))

/-- A real number $C$ is a prefix discrepancy bound for domain $D \subseteq (\iota \to \mathbb{R})$
and horizon $n$ if every sequence $v_1, \dots, v_n \in D$ has prefix discrepancy at most $C$. -/
def IsPrefixDiscrepancyBound (D : Set (ι → ℝ)) (n : ℕ) (C : ℝ) : Prop :=
  ∀ v : Fin n → ι → ℝ, (∀ j, v j ∈ D) → HasPrefixDiscrepancyAtMost v C

/-- Explicit definitional formula for `Discrepancy.IsPrefixDiscrepancyBound`. -/
lemma isPrefixDiscrepancyBound_def (D : Set (ι → ℝ)) (n : ℕ) (C : ℝ) :
    IsPrefixDiscrepancyBound D n C =
      (∀ v : Fin n → ι → ℝ, (∀ j, v j ∈ D) → HasPrefixDiscrepancyAtMost v C) := rfl

/-- Characterization of `Discrepancy.IsPrefixDiscrepancyBound`. -/
@[simp, grind =] lemma isPrefixDiscrepancyBound_iff {D : Set (ι → ℝ)} {C : ℝ} :
    IsPrefixDiscrepancyBound D n C ↔
      ∀ v : Fin n → ι → ℝ, (∀ j, v j ∈ D) → HasPrefixDiscrepancyAtMost v C := Iff.rfl

/-- Monotonicity of `Discrepancy.IsPrefixDiscrepancyBound` in the discrepancy bound $C$. -/
lemma IsPrefixDiscrepancyBound.mono {D : Set (ι → ℝ)} {C₁ C₂ : ℝ}
    (h : IsPrefixDiscrepancyBound D n C₁) (hC : C₁ ≤ C₂) : IsPrefixDiscrepancyBound D n C₂ :=
  fun v hv ↦ (h v hv).mono hC

/-- Antitonicity of `Discrepancy.IsPrefixDiscrepancyBound` in the domain $D$. -/
lemma IsPrefixDiscrepancyBound.anti_domain {D₁ D₂ : Set (ι → ℝ)} (hD : D₁ ⊆ D₂) {C : ℝ}
    (h : IsPrefixDiscrepancyBound D₂ n C) : IsPrefixDiscrepancyBound D₁ n C :=
  fun v hv ↦ h v fun j ↦ hD (hv j)

/-- Zero-extension transfer for `Discrepancy.IsPrefixDiscrepancyBound` along an injection. -/
lemma IsPrefixDiscrepancyBound.anti_domain_extend {κ : Type*} {D₁ : Set (ι → ℝ)}
    {D₂ : Set (κ → ℝ)} {e : ι → κ} (he : Function.Injective e)
    (hD : ∀ w ∈ D₁, Function.extend e w 0 ∈ D₂) {C : ℝ}
    (h : IsPrefixDiscrepancyBound D₂ n C) : IsPrefixDiscrepancyBound D₁ n C := by
  intro v hv
  let v' : Fin n → κ → ℝ := fun j ↦ Function.extend e (v j) 0
  obtain ⟨ε, hε, hbound⟩ := h v' fun j ↦ hD (v j) (hv j)
  refine ⟨ε, hε, fun k i ↦ ?_⟩
  have heq : (∑ j ∈ Finset.Iic k, ε j * v j i) = ∑ j ∈ Finset.Iic k, ε j * v' j (e i) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [v', he.extend_apply]
  rw [heq]; exact hbound k (e i)

/-- Antitonicity of `Discrepancy.IsPrefixDiscrepancyBound` in the horizon $n$ when $0 \in D$. -/
lemma IsPrefixDiscrepancyBound.anti_left {D : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ D)
    (hn : n₁ ≤ n₂) {C : ℝ} (h : IsPrefixDiscrepancyBound D n₂ C) :
    IsPrefixDiscrepancyBound D n₁ C := by
  intro v hv
  let v' : Fin n₂ → ι → ℝ := fun j ↦ if hj : j.val < n₁ then v ⟨j.val, hj⟩ else 0
  have hv' : ∀ j, v' j ∈ D := fun j ↦ by
    dsimp only [v']; split_ifs with hj
    · exact hv ⟨j.val, hj⟩
    · exact h0
  obtain ⟨ε, hε, hbound⟩ := h v' hv'
  let e : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb hn
  refine ⟨ε ∘ e, hε.comp e, fun k i ↦ ?_⟩
  have hmap : Finset.Iic (e k) = (Finset.Iic k).map e := by
    ext j
    simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_map, Fin.coe_castLEEmb, Fin.val_castLE, e]
    exact ⟨fun hjk ↦ ⟨⟨j.val, Nat.lt_of_le_of_lt hjk k.isLt⟩, hjk, Fin.ext rfl⟩,
      by rintro ⟨a, hak, rfl⟩; exact hak⟩
  have hsum : (∑ j ∈ Finset.Iic k, (ε ∘ e) j * v j i) = ∑ j ∈ Finset.Iic (e k), ε j * v' j i := by
    rw [hmap, Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [v', e, j.isLt]
  rw [hsum]; exact hbound (e k) i

/-- Nonnegativity of prefix discrepancy bounds when $n > 0$ and $\iota, D$ are nonempty. -/
lemma IsPrefixDiscrepancyBound.nonneg [NeZero n] [Nonempty ι] {D : Set (ι → ℝ)}
    (hD : D.Nonempty) {C : ℝ} (h : IsPrefixDiscrepancyBound D n C) : 0 ≤ C :=
  let ⟨v₀, hv₀⟩ := hD
  (h (fun _ ↦ v₀) fun _ ↦ hv₀).nonneg

/-- The optimal prefix discrepancy of a domain $D \subseteq (\iota \to \mathbb{R})$ at horizon $n$,
defined as the infimum of all nonnegative prefix discrepancy bounds for $(D, n)$. -/
noncomputable def prefixDiscrepancy (D : Set (ι → ℝ)) (n : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ IsPrefixDiscrepancyBound D n C}

/-- Explicit definitional formula for `Discrepancy.prefixDiscrepancy`. -/
lemma prefixDiscrepancy_def (D : Set (ι → ℝ)) (n : ℕ) :
    prefixDiscrepancy D n = sInf {C : ℝ | 0 ≤ C ∧ IsPrefixDiscrepancyBound D n C} := rfl

/-- The set of nonnegative prefix discrepancy bounds for $(D, n)$ is bounded below by $0$. -/
lemma bddBelow_isPrefixDiscrepancyBound (D : Set (ι → ℝ)) (n : ℕ) :
    BddBelow {C : ℝ | 0 ≤ C ∧ IsPrefixDiscrepancyBound D n C} := ⟨0, fun _ hC ↦ hC.1⟩

/-- Infimum attainment for `Discrepancy.prefixDiscrepancy`: whenever $(D, n)$ admits at least one
nonnegative prefix discrepancy bound, `prefixDiscrepancy D n` is itself a valid prefix discrepancy
bound. -/
theorem isPrefixDiscrepancyBound_prefixDiscrepancy {D : Set (ι → ℝ)}
    (h : ∃ C ≥ 0, IsPrefixDiscrepancyBound D n C) :
    IsPrefixDiscrepancyBound D n (prefixDiscrepancy D n) := by
  obtain ⟨C₀, hC₀, hbound₀⟩ := h
  exact fun v hv ↦ hasPrefixDiscrepancyAtMost_sInf v
    (bddBelow_isPrefixDiscrepancyBound D n) ⟨C₀, hC₀, hbound₀⟩ fun _ hC ↦ hC.2 v hv

/-- `Discrepancy.prefixDiscrepancy` is always nonnegative. -/
lemma prefixDiscrepancy_nonneg (D : Set (ι → ℝ)) (n : ℕ) : 0 ≤ prefixDiscrepancy D n :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Any nonnegative prefix discrepancy bound $C$ dominates `Discrepancy.prefixDiscrepancy`. -/
lemma prefixDiscrepancy_le_of_isPrefixDiscrepancyBound {D : Set (ι → ℝ)} {C : ℝ}
    (hC : 0 ≤ C) (h : IsPrefixDiscrepancyBound D n C) : prefixDiscrepancy D n ≤ C :=
  csInf_le (bddBelow_isPrefixDiscrepancyBound D n) ⟨hC, h⟩

/-- Horizon monotonicity of `Discrepancy.prefixDiscrepancy` when $0 \in D$. -/
lemma prefixDiscrepancy_mono_left {D : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ D) (hn : n₁ ≤ n₂)
    (h : ∃ C ≥ 0, IsPrefixDiscrepancyBound D n₂ C) :
    prefixDiscrepancy D n₁ ≤ prefixDiscrepancy D n₂ :=
  prefixDiscrepancy_le_of_isPrefixDiscrepancyBound (prefixDiscrepancy_nonneg D n₂)
    ((isPrefixDiscrepancyBound_prefixDiscrepancy h).anti_left h0 hn)
end General
section BeckFialaAndKomlos

variable {n n₁ n₂ m m₁ m₂ : ℕ}

/-- Classical Beck--Fiala discrepancy bound for horizon $n$ and dimension $m$. -/
def IsBeckFialaBound (n m : ℕ) (C : ℝ) : Prop :=
  ∀ v : Fin n → Fin m → ℝ, IsBeckFialaSeq v → HasDiscrepancyAtMost v C

/-- Explicit definitional formula for `Discrepancy.IsBeckFialaBound`. -/
lemma isBeckFialaBound_def (n m : ℕ) (C : ℝ) :
    IsBeckFialaBound n m C =
      (∀ v : Fin n → Fin m → ℝ, IsBeckFialaSeq v → HasDiscrepancyAtMost v C) := rfl

/-- Characterization of `Discrepancy.IsBeckFialaBound`. -/
@[simp, grind =] lemma isBeckFialaBound_iff {C : ℝ} :
    IsBeckFialaBound n m C ↔
      ∀ v : Fin n → Fin m → ℝ, IsBeckFialaSeq v → HasDiscrepancyAtMost v C := Iff.rfl

/-- Monotonicity of `Discrepancy.IsBeckFialaBound` in the discrepancy bound $C$. -/
lemma IsBeckFialaBound.mono {C₁ C₂ : ℝ} (h : IsBeckFialaBound n m C₁) (hC : C₁ ≤ C₂) :
    IsBeckFialaBound n m C₂ := fun v hv ↦ (h v hv).mono hC

/-- Prefix Beck--Fiala discrepancy bound for horizon $n$ and dimension $m$. -/
def IsPrefixBeckFialaBound (n m : ℕ) (C : ℝ) : Prop :=
  ∀ v : Fin n → Fin m → ℝ, IsBeckFialaSeq v → HasPrefixDiscrepancyAtMost v C

/-- Explicit definitional formula for `Discrepancy.IsPrefixBeckFialaBound`. -/
lemma isPrefixBeckFialaBound_def (n m : ℕ) (C : ℝ) :
    IsPrefixBeckFialaBound n m C =
      (∀ v : Fin n → Fin m → ℝ, IsBeckFialaSeq v → HasPrefixDiscrepancyAtMost v C) := rfl

/-- Characterization of `Discrepancy.IsPrefixBeckFialaBound`. -/
@[simp, grind =] lemma isPrefixBeckFialaBound_iff {C : ℝ} :
    IsPrefixBeckFialaBound n m C ↔
      ∀ v : Fin n → Fin m → ℝ, IsBeckFialaSeq v → HasPrefixDiscrepancyAtMost v C := Iff.rfl

/-- When $n > 0$, every prefix Beck--Fiala bound is also a classical Beck--Fiala bound. -/
lemma IsPrefixBeckFialaBound.isBeckFialaBound [NeZero n] {C : ℝ}
    (h : IsPrefixBeckFialaBound n m C) : IsBeckFialaBound n m C :=
  fun v hv ↦ (h v hv).hasDiscrepancyAtMost

/-- `Discrepancy.IsPrefixBeckFialaBound n m C` coincides with `IsPrefixDiscrepancyBound` on
`TauCeti.l1Ball (Fin m)`. -/
lemma isPrefixBeckFialaBound_iff_isPrefixDiscrepancyBound {C : ℝ} :
    IsPrefixBeckFialaBound n m C ↔ IsPrefixDiscrepancyBound (TauCeti.l1Ball (Fin m)) n C := Iff.rfl

/-- Monotonicity of `Discrepancy.IsPrefixBeckFialaBound` in the discrepancy bound $C$. -/
lemma IsPrefixBeckFialaBound.mono {C₁ C₂ : ℝ} (h : IsPrefixBeckFialaBound n m C₁) (hC : C₁ ≤ C₂) :
    IsPrefixBeckFialaBound n m C₂ := fun v hv ↦ (h v hv).mono hC

/-- Antitonicity of `Discrepancy.IsPrefixBeckFialaBound` in the horizon $n$. -/
lemma IsPrefixBeckFialaBound.anti_left (hn : n₁ ≤ n₂) {C : ℝ}
    (h : IsPrefixBeckFialaBound n₂ m C) : IsPrefixBeckFialaBound n₁ m C :=
  IsPrefixDiscrepancyBound.anti_left zero_mem_l1Ball hn h

/-- Antitonicity of `Discrepancy.IsPrefixBeckFialaBound` in the dimension $m$. -/
lemma IsPrefixBeckFialaBound.anti_right (hm : m₁ ≤ m₂) {C : ℝ}
    (h : IsPrefixBeckFialaBound n m₂ C) : IsPrefixBeckFialaBound n m₁ C :=
  IsPrefixDiscrepancyBound.anti_domain_extend (Fin.castLE_injective hm)
    (fun _ hw ↦ extend_mem_l1Ball (Fin.castLE_injective hm) hw) h

/-- Prefix Komlós discrepancy bound for horizon $n$ and dimension $m$. -/
def IsPrefixKomlosBound (n m : ℕ) (C : ℝ) : Prop :=
  ∀ v : Fin n → Fin m → ℝ, IsKomlosSeq v → HasPrefixDiscrepancyAtMost v C

/-- Explicit definitional formula for `Discrepancy.IsPrefixKomlosBound`. -/
lemma isPrefixKomlosBound_def (n m : ℕ) (C : ℝ) :
    IsPrefixKomlosBound n m C =
      (∀ v : Fin n → Fin m → ℝ, IsKomlosSeq v → HasPrefixDiscrepancyAtMost v C) := rfl

/-- Characterization of `Discrepancy.IsPrefixKomlosBound`. -/
@[simp, grind =] lemma isPrefixKomlosBound_iff {C : ℝ} :
    IsPrefixKomlosBound n m C ↔
      ∀ v : Fin n → Fin m → ℝ, IsKomlosSeq v → HasPrefixDiscrepancyAtMost v C := Iff.rfl

/-- `Discrepancy.IsPrefixKomlosBound n m C` coincides with `IsPrefixDiscrepancyBound` on
`Discrepancy.komlosBall (Fin m)`. -/
lemma isPrefixKomlosBound_iff_isPrefixDiscrepancyBound {C : ℝ} :
    IsPrefixKomlosBound n m C ↔ IsPrefixDiscrepancyBound (komlosBall (Fin m)) n C := Iff.rfl

/-- Every prefix Komlós discrepancy bound is also a prefix Beck--Fiala discrepancy bound. -/
lemma IsPrefixKomlosBound.isPrefixBeckFialaBound {C : ℝ} (h : IsPrefixKomlosBound n m C) :
    IsPrefixBeckFialaBound n m C := fun v hv ↦ h v hv.isKomlosSeq

/-- Monotonicity of `Discrepancy.IsPrefixKomlosBound` in the discrepancy bound $C$. -/
lemma IsPrefixKomlosBound.mono {C₁ C₂ : ℝ} (h : IsPrefixKomlosBound n m C₁) (hC : C₁ ≤ C₂) :
    IsPrefixKomlosBound n m C₂ := fun v hv ↦ (h v hv).mono hC

/-- Antitonicity of `Discrepancy.IsPrefixKomlosBound` in the horizon $n$. -/
lemma IsPrefixKomlosBound.anti_left (hn : n₁ ≤ n₂) {C : ℝ}
    (h : IsPrefixKomlosBound n₂ m C) : IsPrefixKomlosBound n₁ m C :=
  IsPrefixDiscrepancyBound.anti_left zero_mem_komlosBall hn h

/-- Antitonicity of `Discrepancy.IsPrefixKomlosBound` in the dimension $m$. -/
lemma IsPrefixKomlosBound.anti_right (hm : m₁ ≤ m₂) {C : ℝ}
    (h : IsPrefixKomlosBound n m₂ C) : IsPrefixKomlosBound n m₁ C :=
  IsPrefixDiscrepancyBound.anti_domain_extend (Fin.castLE_injective hm)
    (fun _ hw ↦ extend_mem_komlosBall (Fin.castLE_injective hm) hw) h

/-- The optimal prefix Beck--Fiala discrepancy for horizon $n$ and dimension $m$. -/
noncomputable def prefixBeckFialaDiscrepancy (n m : ℕ) : ℝ :=
  prefixDiscrepancy (TauCeti.l1Ball (Fin m)) n

/-- Explicit definitional formula for `Discrepancy.prefixBeckFialaDiscrepancy`. -/
lemma prefixBeckFialaDiscrepancy_def (n m : ℕ) :
    prefixBeckFialaDiscrepancy n m = prefixDiscrepancy (TauCeti.l1Ball (Fin m)) n := rfl

/-- The optimal prefix Komlós discrepancy for horizon $n$ and dimension $m$. -/
noncomputable def prefixKomlosDiscrepancy (n m : ℕ) : ℝ :=
  prefixDiscrepancy (komlosBall (Fin m)) n

/-- Explicit definitional formula for `Discrepancy.prefixKomlosDiscrepancy`. -/
lemma prefixKomlosDiscrepancy_def (n m : ℕ) :
    prefixKomlosDiscrepancy n m = prefixDiscrepancy (komlosBall (Fin m)) n := rfl

/-- Triangle-inequality bound: the horizon $n$ is always a valid prefix Komlós bound. -/
lemma isPrefixKomlosBound_natCast (n m : ℕ) : IsPrefixKomlosBound n m n := by
  intro v hv
  refine ⟨fun _ ↦ 1, isSignVector_const_one (Fin n), fun k i ↦ ?_⟩
  calc
    |∑ j ∈ Finset.Iic k, (1 : ℝ) * v j i|
      ≤ ∑ j ∈ Finset.Iic k, |v j i| :=
        abs_signedPrefixSum_le_sum_abs (isSignVector_const_one (Fin n)) v k i
    _ ≤ ∑ _j ∈ Finset.Iic k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hv.abs_le_one j i
    _ = ((Finset.Iic k).card : ℝ) := by simp
    _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by
        exact_mod_cast Finset.card_le_univ (Finset.Iic k)
    _ = n := by simp

/-- The horizon $n$ is always a valid prefix Beck--Fiala discrepancy bound. -/
lemma isPrefixBeckFialaBound_natCast (n m : ℕ) : IsPrefixBeckFialaBound n m n :=
  (isPrefixKomlosBound_natCast n m).isPrefixBeckFialaBound

/-- The horizon $n$ is always a valid classical Beck--Fiala discrepancy bound. -/
lemma isBeckFialaBound_natCast (n m : ℕ) : IsBeckFialaBound n m n := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro _ _; simp
  · have : NeZero n := ⟨hn⟩
    exact (isPrefixBeckFialaBound_natCast n m).isBeckFialaBound

/-- Infimum attainment: `prefixBeckFialaDiscrepancy n m` is a valid prefix Beck--Fiala bound. -/
theorem isPrefixBeckFialaBound_prefixBeckFialaDiscrepancy (n m : ℕ) :
    IsPrefixBeckFialaBound n m (prefixBeckFialaDiscrepancy n m) :=
  isPrefixDiscrepancyBound_prefixDiscrepancy
    ⟨n, Nat.cast_nonneg n, isPrefixBeckFialaBound_natCast n m⟩

/-- Infimum attainment: `prefixKomlosDiscrepancy n m` is a valid prefix Komlós bound. -/
theorem isPrefixKomlosBound_prefixKomlosDiscrepancy (n m : ℕ) :
    IsPrefixKomlosBound n m (prefixKomlosDiscrepancy n m) :=
  isPrefixDiscrepancyBound_prefixDiscrepancy
    ⟨n, Nat.cast_nonneg n, isPrefixKomlosBound_natCast n m⟩

/-- `Discrepancy.prefixBeckFialaDiscrepancy` is always nonnegative. -/
lemma prefixBeckFialaDiscrepancy_nonneg (n m : ℕ) : 0 ≤ prefixBeckFialaDiscrepancy n m :=
  prefixDiscrepancy_nonneg (TauCeti.l1Ball (Fin m)) n

/-- `Discrepancy.prefixKomlosDiscrepancy` is always nonnegative. -/
lemma prefixKomlosDiscrepancy_nonneg (n m : ℕ) : 0 ≤ prefixKomlosDiscrepancy n m :=
  prefixDiscrepancy_nonneg (komlosBall (Fin m)) n

/-- Any nonnegative prefix Beck--Fiala bound $C$ dominates
`Discrepancy.prefixBeckFialaDiscrepancy`. -/
lemma prefixBeckFialaDiscrepancy_le_of_isPrefixBeckFialaBound {C : ℝ} (hC : 0 ≤ C)
    (h : IsPrefixBeckFialaBound n m C) : prefixBeckFialaDiscrepancy n m ≤ C :=
  prefixDiscrepancy_le_of_isPrefixDiscrepancyBound hC h

/-- Any nonnegative prefix Komlós bound $C$ dominates `Discrepancy.prefixKomlosDiscrepancy`. -/
lemma prefixKomlosDiscrepancy_le_of_isPrefixKomlosBound {C : ℝ} (hC : 0 ≤ C)
    (h : IsPrefixKomlosBound n m C) : prefixKomlosDiscrepancy n m ≤ C :=
  prefixDiscrepancy_le_of_isPrefixDiscrepancyBound hC h

/-- Optimal prefix Beck--Fiala discrepancy never exceeds optimal prefix Komlós discrepancy. -/
theorem prefixBeckFialaDiscrepancy_le_prefixKomlosDiscrepancy (n m : ℕ) :
    prefixBeckFialaDiscrepancy n m ≤ prefixKomlosDiscrepancy n m :=
  prefixBeckFialaDiscrepancy_le_of_isPrefixBeckFialaBound (prefixKomlosDiscrepancy_nonneg n m)
    (isPrefixKomlosBound_prefixKomlosDiscrepancy n m).isPrefixBeckFialaBound

/-- Optimal prefix Komlós discrepancy is at most the horizon $n$. -/
lemma prefixKomlosDiscrepancy_le_natCast (n m : ℕ) : prefixKomlosDiscrepancy n m ≤ n :=
  prefixKomlosDiscrepancy_le_of_isPrefixKomlosBound (Nat.cast_nonneg n)
    (isPrefixKomlosBound_natCast n m)

/-- Optimal prefix Beck--Fiala discrepancy is at most the horizon $n$. -/
lemma prefixBeckFialaDiscrepancy_le_natCast (n m : ℕ) : prefixBeckFialaDiscrepancy n m ≤ n :=
  (prefixBeckFialaDiscrepancy_le_prefixKomlosDiscrepancy n m).trans
    (prefixKomlosDiscrepancy_le_natCast n m)

/-- Monotonicity of `Discrepancy.prefixBeckFialaDiscrepancy` in the horizon $n$. -/
lemma prefixBeckFialaDiscrepancy_mono_left (hn : n₁ ≤ n₂) (m : ℕ) :
    prefixBeckFialaDiscrepancy n₁ m ≤ prefixBeckFialaDiscrepancy n₂ m :=
  prefixBeckFialaDiscrepancy_le_of_isPrefixBeckFialaBound
    (prefixBeckFialaDiscrepancy_nonneg n₂ m)
    ((isPrefixBeckFialaBound_prefixBeckFialaDiscrepancy n₂ m).anti_left hn)

/-- Monotonicity of `Discrepancy.prefixBeckFialaDiscrepancy` in the ambient dimension $m$. -/
lemma prefixBeckFialaDiscrepancy_mono_right (n : ℕ) (hm : m₁ ≤ m₂) :
    prefixBeckFialaDiscrepancy n m₁ ≤ prefixBeckFialaDiscrepancy n m₂ :=
  prefixBeckFialaDiscrepancy_le_of_isPrefixBeckFialaBound
    (prefixBeckFialaDiscrepancy_nonneg n m₂)
    ((isPrefixBeckFialaBound_prefixBeckFialaDiscrepancy n m₂).anti_right hm)

/-- Joint monotonicity of `Discrepancy.prefixBeckFialaDiscrepancy` in horizon and dimension. -/
lemma prefixBeckFialaDiscrepancy_mono (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    prefixBeckFialaDiscrepancy n₁ m₁ ≤ prefixBeckFialaDiscrepancy n₂ m₂ :=
  (prefixBeckFialaDiscrepancy_mono_left hn m₁).trans (prefixBeckFialaDiscrepancy_mono_right n₂ hm)

/-- Monotonicity of `Discrepancy.prefixKomlosDiscrepancy` in the horizon $n$. -/
lemma prefixKomlosDiscrepancy_mono_left (hn : n₁ ≤ n₂) (m : ℕ) :
    prefixKomlosDiscrepancy n₁ m ≤ prefixKomlosDiscrepancy n₂ m :=
  prefixKomlosDiscrepancy_le_of_isPrefixKomlosBound (prefixKomlosDiscrepancy_nonneg n₂ m)
    ((isPrefixKomlosBound_prefixKomlosDiscrepancy n₂ m).anti_left hn)

/-- Monotonicity of `Discrepancy.prefixKomlosDiscrepancy` in the ambient dimension $m$. -/
lemma prefixKomlosDiscrepancy_mono_right (n : ℕ) (hm : m₁ ≤ m₂) :
    prefixKomlosDiscrepancy n m₁ ≤ prefixKomlosDiscrepancy n m₂ :=
  prefixKomlosDiscrepancy_le_of_isPrefixKomlosBound (prefixKomlosDiscrepancy_nonneg n m₂)
    ((isPrefixKomlosBound_prefixKomlosDiscrepancy n m₂).anti_right hm)

/-- Joint monotonicity of `Discrepancy.prefixKomlosDiscrepancy` in horizon and dimension. -/
lemma prefixKomlosDiscrepancy_mono (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    prefixKomlosDiscrepancy n₁ m₁ ≤ prefixKomlosDiscrepancy n₂ m₂ :=
  (prefixKomlosDiscrepancy_mono_left hn m₁).trans (prefixKomlosDiscrepancy_mono_right n₂ hm)

/-! #### Non-Vacuity and Non-Tautology Witnesses on $\mathrm{Fin}\,2$ -/

/-- Non-vacuity witness on $(\mathbb{R}^2)^2$: there exists a nonzero vector sequence with prefix
discrepancy at most $1$. -/
lemma exists_ne_zero_hasPrefixDiscrepancyAtMost :
    ∃ v : Fin 2 → Fin 2 → ℝ, v ≠ 0 ∧ HasPrefixDiscrepancyAtMost v 1 := by
  let v : Fin 2 → Fin 2 → ℝ := fun j i ↦ if j = i then 1 else 0
  refine ⟨v, fun h ↦ one_ne_zero (α := ℝ) (by simpa [v] using congr_fun (congr_fun h 0) 0),
    fun _ ↦ 1, isSignVector_const_one (Fin 2), fun k i ↦ ?_⟩
  calc
    |∑ j ∈ Finset.Iic k, (1 : ℝ) * v j i|
      ≤ ∑ j ∈ Finset.Iic k, |v j i| :=
        abs_signedPrefixSum_le_sum_abs (isSignVector_const_one (Fin 2)) v k i
    _ ≤ ∑ j : Fin 2, |v j i| := Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (v j i)
    _ ≤ 1 := by fin_cases i <;> norm_num [v, Fin.sum_univ_two]

/-- Non-vacuity witness on $(\mathbb{R}^2)^2$: there exists a nonzero vector sequence with
classical discrepancy at most $1$. -/
lemma exists_ne_zero_hasDiscrepancyAtMost :
    ∃ v : Fin 2 → Fin 2 → ℝ, v ≠ 0 ∧ HasDiscrepancyAtMost v 1 :=
  let ⟨v, hv0, hv⟩ := exists_ne_zero_hasPrefixDiscrepancyAtMost
  ⟨v, hv0, hv.hasDiscrepancyAtMost⟩

/-- Non-tautology witness on $(\mathbb{R}^2)^2$: there exists a nonzero vector sequence failing to
have classical discrepancy at most $1$. -/
lemma exists_ne_zero_not_hasDiscrepancyAtMost :
    ∃ v : Fin 2 → Fin 2 → ℝ, v ≠ 0 ∧ ¬ HasDiscrepancyAtMost v 1 := by
  refine ⟨fun j i ↦ if j = 0 ∧ i = 0 then 2 else 0,
    fun h ↦ two_ne_zero (by simpa using congr_fun (congr_fun h 0) 0), ?_⟩
  rintro ⟨ε, hε, hbound⟩
  have h0 := hbound 0
  simp only [Fin.sum_univ_two, Fin.isValue, and_self, ↓reduceIte, one_ne_zero, false_and,
    mul_zero, add_zero, hε.abs_mul 0 2] at h0
  norm_num at h0

/-- Non-tautology witness on $(\mathbb{R}^2)^2$: there exists a nonzero vector sequence failing to
have prefix discrepancy at most $1$. -/
lemma exists_ne_zero_not_hasPrefixDiscrepancyAtMost :
    ∃ v : Fin 2 → Fin 2 → ℝ, v ≠ 0 ∧ ¬ HasPrefixDiscrepancyAtMost v 1 :=
  let ⟨v, hv0, hv⟩ := exists_ne_zero_not_hasDiscrepancyAtMost
  ⟨v, hv0, mt HasPrefixDiscrepancyAtMost.hasDiscrepancyAtMost hv⟩

private lemma exists_isBeckFialaSeq_abs_sum_eq_one :
    ∃ v : Fin 2 → Fin 2 → ℝ, IsBeckFialaSeq v ∧
      ∀ ε : Fin 2 → ℝ, IsSignVector ε → |∑ j : Fin 2, ε j * v j 0| = 1 := by
  let v : Fin 2 → Fin 2 → ℝ := fun j ↦ if j = 0 then Pi.single 0 1 else 0
  refine ⟨v, fun j ↦ ?_, fun ε hε ↦ ?_⟩
  · dsimp only [v]; split_ifs
    · exact single_mem_l1Ball 0 (by norm_num)
    · exact zero_mem_l1Ball
  · simp [Fin.sum_univ_two, v, hε.abs_eq_one 0]

/-- Non-tautology witness on $(\mathbb{R}^2)^2$: $1 / 2$ is not a classical Beck--Fiala
discrepancy bound for $(2, 2)$. -/
lemma not_isBeckFialaBound_half : ¬ IsBeckFialaBound 2 2 (1 / 2) := by
  intro h
  obtain ⟨v, hv, hsum⟩ := exists_isBeckFialaSeq_abs_sum_eq_one
  obtain ⟨ε, hε, hbound⟩ := h v hv
  have h0 := hbound 0
  rw [hsum ε hε] at h0
  norm_num at h0

/-- Non-tautology witness on $(\mathbb{R}^2)^2$: $1 / 2$ is not a prefix Beck--Fiala discrepancy
bound for $(2, 2)$. -/
lemma not_isPrefixBeckFialaBound_half : ¬ IsPrefixBeckFialaBound 2 2 (1 / 2) :=
  mt IsPrefixBeckFialaBound.isBeckFialaBound not_isBeckFialaBound_half

/-- Non-tautology witness on $(\mathbb{R}^2)^2$: $1 / 2$ is not a prefix Komlós discrepancy bound
for $(2, 2)$. -/
lemma not_isPrefixKomlosBound_half : ¬ IsPrefixKomlosBound 2 2 (1 / 2) :=
  mt IsPrefixKomlosBound.isPrefixBeckFialaBound not_isPrefixBeckFialaBound_half

/-- Non-vacuity witness on $(\mathbb{R}^2)^2$: $2$ is a valid prefix discrepancy bound for
`Discrepancy.komlosBall (Fin 2)` at horizon $2$. -/
lemma isPrefixDiscrepancyBound_komlosBall_two :
    IsPrefixDiscrepancyBound (komlosBall (Fin 2)) 2 2 := by
  simpa [isPrefixKomlosBound_iff_isPrefixDiscrepancyBound] using
    isPrefixKomlosBound_natCast 2 2

/-- Non-tautology witness on $(\mathbb{R}^2)^2$: $1 / 2$ is not a prefix discrepancy bound for
`Discrepancy.komlosBall (Fin 2)` at horizon $2$. -/
lemma not_isPrefixDiscrepancyBound_komlosBall_half :
    ¬ IsPrefixDiscrepancyBound (komlosBall (Fin 2)) 2 (1 / 2) :=
  not_isPrefixKomlosBound_half

/-- Lower bound $1 \le \mathrm{prefixBeckFialaDiscrepancy}(2, 2)$ on $(\mathbb{R}^2)^2$. -/
lemma one_le_prefixBeckFialaDiscrepancy_two : 1 ≤ prefixBeckFialaDiscrepancy 2 2 := by
  obtain ⟨v, hv, hsum⟩ := exists_isBeckFialaSeq_abs_sum_eq_one
  obtain ⟨ε, hε, hbound⟩ :=
    (isPrefixBeckFialaBound_prefixBeckFialaDiscrepancy 2 2 v hv).hasDiscrepancyAtMost
  simpa only [hsum ε hε] using hbound 0
end BeckFialaAndKomlos
end DiscrepancyBounds
end Discrepancy
