module

public import PaperLib.Combinatorics.Derangements.CycleClassification
public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-!
# Unordered Two-Cycles, Setwise-Fixed Pairs, and Partial Involution Bounds

This module develops the combinatorics of unordered $2$-cycles (disjoint transposition factors),
setwise-fixed unordered pairs, and the joint stratification of finite symmetric groups by
fixed-point count and $2$-cycle count:

1. **Two-cycle point sets and unordered $2$-cycles**: Over a finite type $\alpha$, we define
   `Equiv.Perm.twoCyclePointFinset`, `Equiv.Perm.twoCycleFinset`, and
   `Equiv.Perm.unorderedTwoCycleCount`, establish disjointness from `Equiv.Perm.fixedPointFinset`,
   prove invariance under inversion, conjugation, and `Equiv.permCongr`, evaluate at $1$ and
   `Equiv.swap`, and prove $2 \, c_2(\tau) = |\mathrm{Fix}_2^{\mathrm{pt}}(\tau)|$,
   $\mathrm{fix}(\tau) + 2 \, c_2(\tau) \le |\alpha|$ (equality iff $\tau^2 = 1$), additivity across
   disjoint permutations, and `τ.unorderedTwoCycleCount = τ.cycleType.count 2`.
2. **Setwise-fixed unordered pairs and exact decomposition**: We define
   `Equiv.Perm.fixedPairFinset` and `Equiv.Perm.fixedPairCount`, relate `fixedPairFinset` to
   setwise-fixed edges of `(⊤ : SimpleGraph α)`, establish invariance and the upper bound
   $\binom{|\alpha|}{2}$, and prove the disjoint decomposition of `τ.fixedPairFinset` into
   pointwise-fixed pairs and unordered $2$-cycles, yielding
   `τ.fixedPairCount = τ.fixedPointCount.choose 2 + τ.unorderedTwoCycleCount`.
3. **Joint fixed-point and $2$-cycle enumeration bounds**: We define
   `Equiv.Perm.fixedTwoCycleFinset` parameterizing permutations with $f$ fixed points and $t$
   disjoint $2$-cycles, establish fiberwise partition identities and vanishing when
   $|\alpha| < f + 2 t$ or $|\alpha| - (f + 2 t) \in \{1, 2\}$, and construct an explicit injection
   proving `(fixedTwoCycleFinset α f t).card * (f.factorial * 2 ^ t * t.factorial) ≤
   (Fintype.card α).factorial` (with exact equality whenever $f + 2 t = |\alpha|$).
4. **Degree-four evaluations and sharpness/strictness witnesses**: On `Fin 4`, we compute
   `fixedPointCount`, `unorderedTwoCycleCount`, and `fixedPairCount` on `1`, `Equiv.swap 0 1`,
   `Equiv.Perm.fin4DoubleSwap`, and `finRotate 4`, provide non-vacuity and non-tautology witnesses,
   and exhibit both sharpness ($f + 2 t = 4$) and strictness ($f + 2 t < 4$) of the factorial
   overcounting inequality.

## Main declarations

- `Equiv.Perm.twoCyclePointFinset`, `Equiv.Perm.twoCycleFinset`,
  `Equiv.Perm.unorderedTwoCycleCount`, `Equiv.Perm.two_mul_unorderedTwoCycleCount`,
  `Equiv.Perm.fixedPointCount_add_two_mul_unorderedTwoCycleCount_le_card`,
  `Equiv.Perm.unorderedTwoCycleCount_eq_count_cycleType`,
  `Equiv.Perm.fixedPointCount_add_two_mul_unorderedTwoCycleCount_eq_card_iff`.
- `Equiv.Perm.fixedPairFinset`, `Equiv.Perm.fixedPairCount`,
  `Equiv.Perm.fixedPairFinset_eq_filter_edgeFinset_top`, `Equiv.Perm.fixedPairFinset_eq_union`,
  `Equiv.Perm.fixedPairCount_eq_choose_add_unorderedTwoCycleCount`.
- `Equiv.Perm.fixedTwoCycleFinset`, `Equiv.Perm.sum_card_fixedTwoCycleFinset`,
  `Equiv.Perm.fixedTwoCycleFinset_eq_empty_of_add_one_eq_card`,
  `Equiv.Perm.fixedTwoCycleFinset_eq_empty_of_add_two_eq_card`,
  `Equiv.Perm.card_fixedTwoCycleFinset_mul_le_factorial`,
  `Equiv.Perm.card_fixedTwoCycleFinset_le_factorial_div_rat`,
  `Equiv.Perm.card_fixedTwoCycleFinset_le_factorial_div_real`,
  `Equiv.Perm.card_fixedTwoCycleFinset_mul_eq_factorial`.

## References

* Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei Yan, *The sharp threshold for rainbow stackings of
  random edge‐colourings*, arXiv:2606.31376 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-! ### 1. Unordered Two-Cycles and Two-Cycle Point Sets -/

private lemma conj_eq_permCongr {α : Type*} (σ τ : Perm α) : σ * τ * σ⁻¹ = σ.permCongr τ := by
  ext x; simp [mul_apply]

section TwoCycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite set of points $\{x \in \alpha \mid \tau(x) \neq x \wedge \tau(\tau(x)) = x\}$ moved
by $2$-cycles of a permutation $\tau \in \mathrm{Perm}(\alpha)$. -/
def twoCyclePointFinset (τ : Perm α) : Finset α :=
  Finset.univ.filter (fun x ↦ τ x ≠ x ∧ τ (τ x) = x)

/-- Definitional unfolding of `Equiv.Perm.twoCyclePointFinset`. -/
theorem twoCyclePointFinset_def (τ : Perm α) :
    τ.twoCyclePointFinset = Finset.univ.filter (fun x ↦ τ x ≠ x ∧ τ (τ x) = x) := rfl

/-- An element $x \in \alpha$ belongs to `τ.twoCyclePointFinset` if and only if $\tau(x) \neq x$
and $\tau(\tau(x)) = x$. -/
@[simp, grind =]
theorem mem_twoCyclePointFinset_iff {τ : Perm α} {x : α} :
    x ∈ τ.twoCyclePointFinset ↔ τ x ≠ x ∧ τ (τ x) = x := by simp [twoCyclePointFinset_def]

/-- Applying $\tau$ preserves membership in `τ.twoCyclePointFinset`. -/
theorem apply_mem_twoCyclePointFinset_iff {τ : Perm α} {x : α} :
    τ x ∈ τ.twoCyclePointFinset ↔ x ∈ τ.twoCyclePointFinset := by
  simp only [mem_twoCyclePointFinset_iff, τ.injective.ne_iff, τ.injective.eq_iff]

/-- Every point of `τ.twoCyclePointFinset` lies in `τ.support`. -/
theorem twoCyclePointFinset_subset_support (τ : Perm α) :
    τ.twoCyclePointFinset ⊆ τ.supportFinset := fun _ hx ↦
  mem_supportFinset_iff.mpr (mem_twoCyclePointFinset_iff.mp hx).1

/-- The fixed-point finset `τ.fixedPointFinset` and `τ.twoCyclePointFinset` are disjoint. -/
theorem disjoint_fixedPointFinset_twoCyclePointFinset (τ : Perm α) :
    _root_.Disjoint τ.fixedPointFinset τ.twoCyclePointFinset :=
  _root_.Disjoint.mono_right (twoCyclePointFinset_subset_support τ)
    (disjoint_fixedPointFinset_support τ)

variable (α) in
/-- The identity permutation $1 \in \mathrm{Perm}(\alpha)$ has no $2$-cycle points. -/
@[simp]
theorem twoCyclePointFinset_one : (1 : Perm α).twoCyclePointFinset = ∅ := by ext x; simp

/-- For distinct $a, b \in \alpha$, the $2$-cycle points of `Equiv.swap a b` are $\{a, b\}$. -/
theorem twoCyclePointFinset_swap {a b : α} (hab : a ≠ b) :
    (Equiv.swap a b).twoCyclePointFinset = {a, b} := by
  ext x
  simp only [mem_twoCyclePointFinset_iff, swap_apply_self, and_true, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hxa : x = a
  · subst hxa; simp [hab.symm]
  · by_cases hxb : x = b
    · subst hxb; simp [hab]
    · simp [swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]

/-- Inversion preserves `twoCyclePointFinset`. -/
@[simp]
theorem twoCyclePointFinset_inv (τ : Perm α) :
    τ⁻¹.twoCyclePointFinset = τ.twoCyclePointFinset := by
  ext x
  have hfix : τ⁻¹ x = x ↔ τ x = x := by
    rw [← mem_fixedPointFinset_iff, fixedPointFinset_inv, mem_fixedPointFinset_iff]
  simp only [mem_twoCyclePointFinset_iff, ne_eq, hfix]
  exact ⟨fun ⟨hne, hsq⟩ ↦ ⟨hne, by simpa using (congrArg (fun z ↦ τ (τ z)) hsq).symm⟩,
    fun ⟨hne, hsq⟩ ↦ ⟨hne, by simpa using (congrArg (fun z ↦ τ⁻¹ (τ⁻¹ z)) hsq).symm⟩⟩

/-- The finite set of unordered $2$-cycles of a permutation $\tau \in \mathrm{Perm}(\alpha)$,
represented as non-diagonal unordered pairs $e \in \mathrm{Sym}^2(\alpha)$ setwise fixed by $\tau$
with no fixed endpoints. -/
def twoCycleFinset (τ : Perm α) : Finset (Sym2 α) :=
  Finset.univ.filter (fun e ↦ ¬ e.IsDiag ∧ e.map τ = e ∧ ∀ x ∈ e, τ x ≠ x)

/-- Definitional unfolding of `Equiv.Perm.twoCycleFinset`. -/
theorem twoCycleFinset_def (τ : Perm α) :
    τ.twoCycleFinset =
      Finset.univ.filter (fun e ↦ ¬ e.IsDiag ∧ e.map τ = e ∧ ∀ x ∈ e, τ x ≠ x) := rfl

/-- Membership in `Equiv.Perm.twoCycleFinset`. -/
@[simp, grind =]
theorem mem_twoCycleFinset_iff {τ : Perm α} {e : Sym2 α} :
    e ∈ τ.twoCycleFinset ↔ ¬ e.IsDiag ∧ e.map τ = e ∧ ∀ x ∈ e, τ x ≠ x := by
  simp [twoCycleFinset_def]

/-- An unordered pair `s(x, y)` belongs to `τ.twoCycleFinset` if and only if $x \neq y$,
$\tau(x) = y$, and $\tau(y) = x$. -/
theorem mk_mem_twoCycleFinset_iff {τ : Perm α} {x y : α} :
    s(x, y) ∈ τ.twoCycleFinset ↔ x ≠ y ∧ τ x = y ∧ τ y = x := by
  rw [mem_twoCycleFinset_iff, Sym2.mk_isDiag_iff, Sym2.map_mk, Sym2.eq_iff, Sym2.forall_mem_pair]
  refine ⟨?_, fun ⟨hne, hxy, hyx⟩ ↦ ⟨hne, Or.inr ⟨hxy, hyx⟩, hxy ▸ hne.symm, hyx ▸ hne⟩⟩
  rintro ⟨hne, (⟨hx, _⟩ | ⟨hxy, hyx⟩), hnx, _⟩
  · exact False.elim (hnx hx)
  · exact ⟨hne, hxy, hyx⟩

/-- For any $x \in \alpha$, `s(x, τ x)` belongs to `τ.twoCycleFinset` if and only if
$x \in \tau.\mathrm{twoCyclePointFinset}$. -/
theorem mk_apply_mem_twoCycleFinset_iff {τ : Perm α} {x : α} :
    s(x, τ x) ∈ τ.twoCycleFinset ↔ x ∈ τ.twoCyclePointFinset := by
  rw [mk_mem_twoCycleFinset_iff, mem_twoCyclePointFinset_iff]
  exact ⟨fun ⟨hne, _, hsq⟩ ↦ ⟨hne.symm, hsq⟩, fun ⟨hne, hsq⟩ ↦ ⟨hne.symm, rfl, hsq⟩⟩

/-- The number of disjoint $2$-cycles in the cycle decomposition of
$\tau \in \mathrm{Perm}(\alpha)$. -/
def unorderedTwoCycleCount (τ : Perm α) : ℕ := τ.twoCycleFinset.card

/-- Definitional unfolding of `Equiv.Perm.unorderedTwoCycleCount`. -/
theorem unorderedTwoCycleCount_def (τ : Perm α) : τ.unorderedTwoCycleCount =
    τ.twoCycleFinset.card := rfl

variable (α) in
/-- The identity permutation $1 \in \mathrm{Perm}(\alpha)$ has no unordered $2$-cycles. -/
@[simp]
theorem twoCycleFinset_one : (1 : Perm α).twoCycleFinset = ∅ := by
  ext e
  refine Sym2.ind (fun x y ↦ ?_) e
  rw [mk_mem_twoCycleFinset_iff]
  simp +contextual

variable (α) in
/-- The identity permutation $1 \in \mathrm{Perm}(\alpha)$ has $2$-cycle count $0$. -/
@[simp]
theorem unorderedTwoCycleCount_one : (1 : Perm α).unorderedTwoCycleCount = 0 := by
  rw [unorderedTwoCycleCount_def, twoCycleFinset_one, Finset.card_empty]

/-- For distinct elements $a, b \in \alpha$, the unique unordered $2$-cycle of `Equiv.swap a b` is
`s(a, b)`. -/
@[simp]
theorem twoCycleFinset_swap {a b : α} (hab : a ≠ b) :
    (Equiv.swap a b).twoCycleFinset = {s(a, b)} := by
  ext e
  refine Sym2.ind (fun x y ↦ ?_) e
  rw [mk_mem_twoCycleFinset_iff, Finset.mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ⟨hne, hxy, _⟩
    by_cases hxa : x = a
    · subst hxa; rw [swap_apply_left] at hxy; exact Or.inl ⟨rfl, hxy.symm⟩
    · by_cases hxb : x = b
      · subst hxb; rw [swap_apply_right] at hxy; exact Or.inr ⟨rfl, hxy.symm⟩
      · rw [swap_apply_of_ne_of_ne hxa hxb] at hxy; exact False.elim (hne hxy)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hab, swap_apply_left x y, swap_apply_right x y⟩
    · exact ⟨hab.symm, swap_apply_right y x, swap_apply_left y x⟩

/-- For distinct elements $a, b \in \alpha$, `Equiv.swap a b` has $2$-cycle count $1$. -/
@[simp]
theorem unorderedTwoCycleCount_swap {a b : α} (hab : a ≠ b) :
    (Equiv.swap a b).unorderedTwoCycleCount = 1 := by
  rw [unorderedTwoCycleCount_def, twoCycleFinset_swap hab, Finset.card_singleton]

/-- Group inversion preserves `twoCycleFinset`. -/
@[simp]
theorem twoCycleFinset_inv (τ : Perm α) :
    τ⁻¹.twoCycleFinset = τ.twoCycleFinset := by
  ext e
  refine Sym2.ind (fun x y ↦ ?_) e
  rw [mk_mem_twoCycleFinset_iff, mk_mem_twoCycleFinset_iff]
  exact ⟨fun ⟨hne, hxy, hyx⟩ ↦ ⟨hne, by simpa using (congrArg (⇑τ) hyx).symm,
      by simpa using (congrArg (⇑τ) hxy).symm⟩,
    fun ⟨hne, hxy, hyx⟩ ↦ ⟨hne, by simpa using (congrArg (⇑τ⁻¹) hyx).symm,
      by simpa using (congrArg (⇑τ⁻¹) hxy).symm⟩⟩

/-- Group inversion preserves `unorderedTwoCycleCount`. -/
@[simp]
theorem unorderedTwoCycleCount_inv (τ : Perm α) : τ⁻¹.unorderedTwoCycleCount =
    τ.unorderedTwoCycleCount := by
  rw [unorderedTwoCycleCount_def, twoCycleFinset_inv, ← unorderedTwoCycleCount_def]

/-- Double-counting the endpoints of unordered $2$-cycles yields
`2 * τ.unorderedTwoCycleCount = τ.twoCyclePointFinset.card`. -/
theorem two_mul_unorderedTwoCycleCount (τ : Perm α) :
    2 * τ.unorderedTwoCycleCount = τ.twoCyclePointFinset.card := by
  have hmap : Set.MapsTo (fun x : α ↦ s(x, τ x)) τ.twoCyclePointFinset τ.twoCycleFinset :=
    fun _ hx ↦ mk_apply_mem_twoCycleFinset_iff.mpr hx
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  have hfib : ∀ e ∈ τ.twoCycleFinset,
      (τ.twoCyclePointFinset.filter (fun x : α ↦ s(x, τ x) = e)).card = 2 := by
    intro e he
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    obtain ⟨hne, hab₁, hab₂⟩ := mk_mem_twoCycleFinset_iff.mp hab
    have hset : τ.twoCyclePointFinset.filter (fun x : α ↦ s(x, τ x) = s(a, b)) = {a, b} := by
      ext x
      simp only [Finset.mem_filter, mem_twoCyclePointFinset_iff, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ha ↦ Or.inl ha.1) (fun hb ↦ Or.inr hb.1), ?_⟩
      rintro (rfl | rfl)
      · exact ⟨⟨hab₁ ▸ hne.symm, by rw [hab₁, hab₂]⟩, Or.inl ⟨rfl, hab₁⟩⟩
      · exact ⟨⟨hab₂ ▸ hne, by rw [hab₂, hab₁]⟩, Or.inr ⟨rfl, hab₂⟩⟩
    rw [hset, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm,
    ← unorderedTwoCycleCount_def] at hsum
  exact hsum.symm

/-- For every permutation $\tau \in \mathrm{Perm}(\alpha)$, the fixed points and $2$-cycle points
satisfy $\mathrm{fix}(\tau) + 2 \, c_2(\tau) \le |\alpha|$. -/
theorem fixedPointCount_add_two_mul_unorderedTwoCycleCount_le_card (τ : Perm α) :
    τ.fixedPointCount + 2 * τ.unorderedTwoCycleCount ≤ Fintype.card α := by
  rw [fixedPointCount_def, two_mul_unorderedTwoCycleCount,
    ← Finset.card_union_of_disjoint (disjoint_fixedPointFinset_twoCyclePointFinset τ)]
  exact Finset.card_le_univ _

/-- Disjoint permutations have additive `twoCyclePointFinset`s via disjoint union. -/
theorem Disjoint.twoCyclePointFinset_mul {σ τ : Perm α} (h : Disjoint σ τ) :
    (σ * τ).twoCyclePointFinset = σ.twoCyclePointFinset ∪ τ.twoCyclePointFinset := by
  ext x
  simp only [mem_twoCyclePointFinset_iff, Finset.mem_union]
  by_cases hxσ : σ x = x
  · by_cases hxτ : τ x = x
    · simp [mul_apply, hxσ, hxτ]
    · have hτmem : τ x ∈ τ.supportFinset :=
        apply_mem_supportFinset.mpr (mem_supportFinset_iff.mpr hxτ)
      have hστx : σ (τ x) = τ x := notMem_supportFinset_iff.mp
        (Finset.disjoint_right.mp h.disjoint_supportFinset hτmem)
      have hσττx : σ (τ (τ x)) = τ (τ x) := notMem_supportFinset_iff.mp
        (Finset.disjoint_right.mp h.disjoint_supportFinset (apply_mem_supportFinset.mpr hτmem))
      simp [mul_apply, hxσ, hxτ, hστx, hσττx]
  · have hσmem : x ∈ σ.supportFinset := mem_supportFinset_iff.mpr hxσ
    have hτx : τ x = x :=
        notMem_supportFinset_iff.mp (Finset.disjoint_left.mp h.disjoint_supportFinset hσmem)
    have hτσx : τ (σ x) = σ x := notMem_supportFinset_iff.mp
      (Finset.disjoint_left.mp h.disjoint_supportFinset (apply_mem_supportFinset.mpr hσmem))
    simp [mul_apply, hxσ, hτx, hτσx]

/-- Disjoint permutations have additive $2$-cycle counts. -/
theorem Disjoint.unorderedTwoCycleCount_mul {σ τ : Perm α} (h : Disjoint σ τ) :
    (σ * τ).unorderedTwoCycleCount = σ.unorderedTwoCycleCount + τ.unorderedTwoCycleCount := by
  have hdisj : _root_.Disjoint σ.twoCyclePointFinset τ.twoCyclePointFinset :=
    _root_.Disjoint.mono (twoCyclePointFinset_subset_support σ)
      (twoCyclePointFinset_subset_support τ) h.disjoint_supportFinset
  have hcard : 2 * (σ * τ).unorderedTwoCycleCount =
    2 * (σ.unorderedTwoCycleCount + τ.unorderedTwoCycleCount) := by
    rw [two_mul_unorderedTwoCycleCount, h.twoCyclePointFinset_mul,
      Finset.card_union_of_disjoint hdisj,
      ← two_mul_unorderedTwoCycleCount, ← two_mul_unorderedTwoCycleCount, mul_add]
  omega

private lemma unorderedTwoCycleCount_of_isCycle {σ : Perm α} (hσ : σ.IsCycle) :
    σ.unorderedTwoCycleCount = σ.cycleType.count 2 := by
  rw [hσ.cycleType]
  by_cases h2 : σ.supportFinset.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := card_supportFinset_eq_two.mp h2
    rw [unorderedTwoCycleCount_swap hab, h2, Multiset.count_singleton_self]
  · rw [Multiset.count_singleton, ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h.symm)]
    suffices hemp : σ.twoCyclePointFinset = ∅ by
      have h0 : 2 * σ.unorderedTwoCycleCount = 0 := by
        rw [two_mul_unorderedTwoCycleCount, hemp, Finset.card_empty]
      omega
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hne, hsq⟩ := mem_twoCyclePointFinset_iff.mp hx
    have hsub : σ.supportFinset ⊆ {x, σ x} := fun y hy ↦ by
      obtain ⟨k, rfl⟩ := hσ.exists_pow_eq hne (mem_supportFinset_iff.mp hy)
      have hpow : ∀ m : ℕ, (σ ^ m) x = x ∨ (σ ^ m) x = σ x := fun m ↦ by
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', mul_apply]
          exact ih.elim (fun hm ↦ Or.inr (congrArg (⇑σ) hm))
            (fun hm ↦ Or.inl ((congrArg (⇑σ) hm).trans hsq))
      simpa using hpow k
    exact h2 (Nat.le_antisymm
      ((Finset.card_le_card hsub).trans
          (Finset.card_insert_le x {σ x})) hσ.two_le_card_supportFinset)

/-- The $2$-cycle count `τ.unorderedTwoCycleCount` equals `τ.cycleType.count 2`, the multiplicity
of $2$ in the cycle type of $\tau$. -/
theorem unorderedTwoCycleCount_eq_count_cycleType (τ : Perm α) :
    τ.unorderedTwoCycleCount = τ.cycleType.count 2 := by
  induction τ using cycle_induction_on with
  | base_one => simp
  | base_cycles σ hσ => exact unorderedTwoCycleCount_of_isCycle hσ
  | induction_disjoint σ π hd _ hσ hπ =>
    rw [hd.unorderedTwoCycleCount_mul, hd.cycleType_mul, Multiset.count_add, hσ, hπ]

/-- A permutation $\tau \in \mathrm{Perm}(\alpha)$ satisfies
$\mathrm{fix}(\tau) + 2 \, c_2(\tau) = |\alpha|$ if and only if $\tau^2 = 1$. -/
theorem fixedPointCount_add_two_mul_unorderedTwoCycleCount_eq_card_iff (τ : Perm α) :
    τ.fixedPointCount + 2 * τ.unorderedTwoCycleCount = Fintype.card α ↔ τ ^ 2 = 1 := by
  rw [fixedPointCount_def, two_mul_unorderedTwoCycleCount,
    ← Finset.card_union_of_disjoint (disjoint_fixedPointFinset_twoCyclePointFinset τ),
    Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · ext x
    simp only [sq, mul_apply, one_apply]
    rcases Finset.mem_union.mp (h x) with hx | hx
    · rw [mem_fixedPointFinset_iff.mp hx, mem_fixedPointFinset_iff.mp hx]
    · exact (mem_twoCyclePointFinset_iff.mp hx).2
  · rw [Finset.mem_union, mem_fixedPointFinset_iff, mem_twoCyclePointFinset_iff]
    by_cases hx : τ x = x
    · exact Or.inl hx
    · exact Or.inr ⟨hx, by simpa [sq, mul_apply] using DFunLike.congr_fun h x⟩

end TwoCycles

section TwoCyclesPermCongr

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Transporting a permutation along an equivalence $e : \alpha \simeq \beta$ via `Equiv.permCongr`
maps `twoCyclePointFinset` by `e.toEmbedding`. -/
theorem twoCyclePointFinset_permCongr (e : α ≃ β) (τ : Perm α) :
    (e.permCongr τ).twoCyclePointFinset = τ.twoCyclePointFinset.map e.toEmbedding := by
  ext y
  simp only [mem_twoCyclePointFinset_iff, permCongr_apply, Finset.mem_map_equiv]
  exact ⟨fun ⟨hne, hsq⟩ ↦ ⟨fun h ↦ hne (by simp [h]), e.injective (by simpa using hsq)⟩,
    fun ⟨hne, hsq⟩ ↦ ⟨fun h ↦ hne (e.injective (by simpa using h)), by simp [hsq]⟩⟩

/-- Transporting a permutation along $e : \alpha \simeq \beta$ via `Equiv.permCongr` maps
`twoCycleFinset` by `e.toEmbedding.sym2Map`. -/
theorem twoCycleFinset_permCongr (e : α ≃ β) (τ : Perm α) :
    (e.permCongr τ).twoCycleFinset = τ.twoCycleFinset.map e.toEmbedding.sym2Map := by
  ext p
  refine Sym2.ind (fun x y ↦ ?_) p
  rw [mk_mem_twoCycleFinset_iff, Finset.mem_map]
  constructor
  · rintro ⟨hne, hxy, hyx⟩
    refine ⟨s(e.symm x, e.symm y), ?_, by simp⟩
    rw [mk_mem_twoCycleFinset_iff]
    exact ⟨e.symm.injective.ne hne, e.injective (by simpa [permCongr_apply] using hxy),
      e.injective (by simpa [permCongr_apply] using hyx)⟩
  · rintro ⟨q, hq, hmap⟩
    refine Sym2.ind (fun u v huv hmap ↦ ?_) q hq hmap
    rw [mk_mem_twoCycleFinset_iff] at huv
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, coe_toEmbedding, Sym2.eq_iff] at hmap
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e.injective.ne huv.1, by simp [permCongr_apply, huv.2.1],
        by simp [permCongr_apply, huv.2.2]⟩
    · exact ⟨e.injective.ne huv.1.symm, by simp [permCongr_apply, huv.2.2],
        by simp [permCongr_apply, huv.2.1]⟩

/-- `Equiv.permCongr` preserves `unorderedTwoCycleCount`. -/
@[simp]
theorem unorderedTwoCycleCount_permCongr (e : α ≃ β) (τ : Perm α) :
    (e.permCongr τ).unorderedTwoCycleCount = τ.unorderedTwoCycleCount := by
  rw [unorderedTwoCycleCount_def, twoCycleFinset_permCongr, Finset.card_map,
    ← unorderedTwoCycleCount_def]

end TwoCyclesPermCongr

section TwoCyclesConj

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Conjugating $\tau \in \mathrm{Perm}(\alpha)$ by $\sigma \in \mathrm{Perm}(\alpha)$ maps
`τ.twoCyclePointFinset` by $\sigma$. -/
theorem twoCyclePointFinset_conj (σ τ : Perm α) :
    (σ * τ * σ⁻¹).twoCyclePointFinset = τ.twoCyclePointFinset.map σ.toEmbedding := by
  rw [conj_eq_permCongr, twoCyclePointFinset_permCongr]

/-- Conjugating $\tau \in \mathrm{Perm}(\alpha)$ by $\sigma \in \mathrm{Perm}(\alpha)$ maps
`τ.twoCycleFinset` via `σ.toEmbedding.sym2Map`. -/
theorem twoCycleFinset_conj (σ τ : Perm α) :
    (σ * τ * σ⁻¹).twoCycleFinset = τ.twoCycleFinset.map σ.toEmbedding.sym2Map := by
  rw [conj_eq_permCongr, twoCycleFinset_permCongr]

/-- Conjugation preserves `unorderedTwoCycleCount`. -/
@[simp]
theorem unorderedTwoCycleCount_conj (σ τ : Perm α) :
    (σ * τ * σ⁻¹).unorderedTwoCycleCount = τ.unorderedTwoCycleCount := by
  rw [conj_eq_permCongr, unorderedTwoCycleCount_permCongr]

end TwoCyclesConj

/-! ### 2. Setwise-Fixed Unordered Pairs and Exact Decomposition -/

section FixedPairs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite set of non-diagonal unordered pairs $e \in \mathrm{Sym}^2(\alpha)$ fixed setwise by a
permutation $\tau \in \mathrm{Perm}(\alpha)$ (`e.map τ = e`). -/
def fixedPairFinset (τ : Perm α) : Finset (Sym2 α) :=
  Finset.univ.filter (fun e ↦ ¬ e.IsDiag ∧ e.map τ = e)

/-- Definitional unfolding of `Equiv.Perm.fixedPairFinset`. -/
theorem fixedPairFinset_def (τ : Perm α) :
    τ.fixedPairFinset = Finset.univ.filter (fun e ↦ ¬ e.IsDiag ∧ e.map τ = e) := rfl

/-- Membership in `Equiv.Perm.fixedPairFinset`. -/
@[simp, grind =]
theorem mem_fixedPairFinset_iff {τ : Perm α} {e : Sym2 α} :
    e ∈ τ.fixedPairFinset ↔ ¬ e.IsDiag ∧ e.map τ = e := by simp [fixedPairFinset_def]

/-- An unordered pair `s(x, y)` belongs to `τ.fixedPairFinset` if and only if $x \neq y$ and $\tau$
either fixes both $x$ and $y$ or swaps $x$ and $y$. -/
theorem mk_mem_fixedPairFinset_iff {τ : Perm α} {x y : α} :
    s(x, y) ∈ τ.fixedPairFinset ↔
      x ≠ y ∧ ((τ x = x ∧ τ y = y) ∨ (τ x = y ∧ τ y = x)) := by
  rw [mem_fixedPairFinset_iff, Sym2.mk_isDiag_iff, Sym2.map_mk, Sym2.eq_iff]

/-- `τ.fixedPairFinset` equals the edges of `(⊤ : SimpleGraph α)` fixed setwise by $\tau$. -/
theorem fixedPairFinset_eq_filter_edgeFinset_top (τ : Perm α) :
    τ.fixedPairFinset = (⊤ : SimpleGraph α).edgeFinset.filter (fun e ↦ e.map τ = e) := by
  ext e; simp

/-- The number of non-diagonal unordered pairs in $\mathrm{Sym}^2(\alpha)$ fixed setwise by
$\tau$. -/
def fixedPairCount (τ : Perm α) : ℕ := τ.fixedPairFinset.card

/-- Definitional unfolding of `Equiv.Perm.fixedPairCount`. -/
theorem fixedPairCount_def (τ : Perm α) : τ.fixedPairCount = τ.fixedPairFinset.card := rfl

variable (α) in
/-- Every edge of `(⊤ : SimpleGraph α)` is fixed setwise by the identity permutation $1$. -/
theorem fixedPairFinset_one :
    (1 : Perm α).fixedPairFinset = (⊤ : SimpleGraph α).edgeFinset := by
  rw [fixedPairFinset_eq_filter_edgeFinset_top, Finset.filter_eq_self]
  exact fun e _ ↦ Sym2.ind (fun _ _ ↦ rfl) e

variable (α) in
/-- The identity permutation $1 \in \mathrm{Perm}(\alpha)$ fixes all $\binom{|\alpha|}{2}$ unordered
pairs setwise. -/
@[simp]
theorem fixedPairCount_one :
    (1 : Perm α).fixedPairCount = (Fintype.card α).choose 2 := by
  rw [fixedPairCount_def, fixedPairFinset_one, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- Group inversion preserves `fixedPairFinset`. -/
@[simp]
theorem fixedPairFinset_inv (τ : Perm α) :
    τ⁻¹.fixedPairFinset = τ.fixedPairFinset := by
  ext e
  refine Sym2.ind (fun x y ↦ ?_) e
  rw [mk_mem_fixedPairFinset_iff, mk_mem_fixedPairFinset_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (⟨hx, hy⟩ | ⟨hxy, hyx⟩)
    · exact Or.inl ⟨by simpa using (congrArg (⇑τ) hx).symm,
        by simpa using (congrArg (⇑τ) hy).symm⟩
    · exact Or.inr ⟨by simpa using (congrArg (⇑τ) hyx).symm,
        by simpa using (congrArg (⇑τ) hxy).symm⟩
  · rintro (⟨hx, hy⟩ | ⟨hxy, hyx⟩)
    · exact Or.inl ⟨by simpa using (congrArg (⇑τ⁻¹) hx).symm,
        by simpa using (congrArg (⇑τ⁻¹) hy).symm⟩
    · exact Or.inr ⟨by simpa using (congrArg (⇑τ⁻¹) hyx).symm,
        by simpa using (congrArg (⇑τ⁻¹) hxy).symm⟩

/-- Group inversion preserves `fixedPairCount`. -/
@[simp]
theorem fixedPairCount_inv (τ : Perm α) : τ⁻¹.fixedPairCount = τ.fixedPairCount := by
  rw [fixedPairCount_def, fixedPairFinset_inv, ← fixedPairCount_def]

/-- Every permutation $\tau \in \mathrm{Perm}(\alpha)$ fixes at most $\binom{|\alpha|}{2}$
unordered pairs setwise. -/
theorem fixedPairCount_le_choose_two (τ : Perm α) :
    τ.fixedPairCount ≤ (Fintype.card α).choose 2 := by
  rw [fixedPairCount_def, fixedPairFinset_eq_filter_edgeFinset_top,
    ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := α)]
  exact Finset.card_filter_le _ _

/-- Pointwise-fixed non-diagonal pairs and unordered $2$-cycles of $\tau$ are disjoint. -/
theorem disjoint_filter_fixedPointFinset_twoCycleFinset (τ : Perm α) :
    _root_.Disjoint
      (Finset.univ.filter (fun e : Sym2 α ↦ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ τ.fixedPointFinset))
      τ.twoCycleFinset := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  refine Sym2.ind (fun a b h₁ h₂ ↦ ?_) e he₁ he₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fixedPointFinset_iff] at h₁
  exact (mem_twoCycleFinset_iff.mp h₂).2.2 a (Sym2.mem_mk_left a b) (h₁.2 a (Sym2.mem_mk_left a b))

/-- Exact setwise-fixed pair decomposition: `τ.fixedPairFinset` is the union of the pointwise-fixed
non-diagonal pairs and `τ.twoCycleFinset`. -/
theorem fixedPairFinset_eq_union (τ : Perm α) :
    τ.fixedPairFinset =
      Finset.univ.filter (fun e : Sym2 α ↦ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ τ.fixedPointFinset) ∪
        τ.twoCycleFinset := by
  ext e
  refine Sym2.ind (fun a b ↦ ?_) e
  rw [mk_mem_fixedPairFinset_iff, Finset.mem_union, Finset.mem_filter, mk_mem_twoCycleFinset_iff]
  simp only [Finset.mem_univ, true_and, Sym2.mk_isDiag_iff, Sym2.forall_mem_pair,
    mem_fixedPointFinset_iff]
  tauto

/-- The number of non-diagonal unordered pairs whose endpoints both lie in `τ.fixedPointFinset`
equals `τ.fixedPointCount.choose 2`. -/
theorem card_filter_not_isDiag_mem_fixedPointFinset (τ : Perm α) :
    (Finset.univ.filter (fun e : Sym2 α ↦ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ τ.fixedPointFinset)).card =
      τ.fixedPointCount.choose 2 := by
  have heq :
      Finset.univ.filter (fun e : Sym2 α ↦ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ τ.fixedPointFinset) =
        τ.fixedPointFinset.sym2.filter (fun e ↦ ¬ e.IsDiag) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sym2_iff]
    exact and_comm
  rw [heq, Finset.sym2_eq_image, Sym2.filter_image_mk_not_isDiag, Sym2.card_image_offDiag,
    fixedPointCount_def]

/-- Every unordered $2$-cycle of $\tau$ is a setwise-fixed unordered pair of $\tau$. -/
theorem twoCycleFinset_subset_fixedPairFinset (τ : Perm α) :
    τ.twoCycleFinset ⊆ τ.fixedPairFinset := by
  rw [fixedPairFinset_eq_union]; exact Finset.subset_union_right

/-- The $2$-cycle count of $\tau$ is at most its setwise-fixed pair count. -/
theorem unorderedTwoCycleCount_le_fixedPairCount (τ : Perm α) :
    τ.unorderedTwoCycleCount ≤ τ.fixedPairCount :=
  Finset.card_le_card (twoCycleFinset_subset_fixedPairFinset τ)

/-- Exact fixed-pair decomposition formula: for any finite type $\alpha$ and $\tau \in
\mathrm{Perm}(\alpha)$, `τ.fixedPairCount =
  τ.fixedPointCount.choose 2 + τ.unorderedTwoCycleCount`. -/
theorem fixedPairCount_eq_choose_add_unorderedTwoCycleCount (τ : Perm α) :
    τ.fixedPairCount = τ.fixedPointCount.choose 2 + τ.unorderedTwoCycleCount := by
  rw [fixedPairCount_def, fixedPairFinset_eq_union,
    Finset.card_union_of_disjoint (disjoint_filter_fixedPointFinset_twoCycleFinset τ),
    card_filter_not_isDiag_mem_fixedPointFinset, unorderedTwoCycleCount_def]

/-- For any derangement $\tau \in \mathrm{derangements}(\alpha)$, setwise-fixed unordered pairs
coincide in count with unordered $2$-cycles. -/
theorem fixedPairCount_eq_unorderedTwoCycleCount_of_mem_derangements {τ : Perm α}
    (hτ : τ ∈ derangements α) :
    τ.fixedPairCount = τ.unorderedTwoCycleCount := by
  rw [fixedPairCount_eq_choose_add_unorderedTwoCycleCount,
    mem_derangements_iff_fixedPointCount_eq_zero.mp hτ, Nat.choose_zero_succ, zero_add]

end FixedPairs

section FixedPairsPermCongr

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Transporting $\tau \in \mathrm{Perm}(\alpha)$ along $e : \alpha \simeq \beta$ via
`Equiv.permCongr` maps `fixedPairFinset` by `e.toEmbedding.sym2Map`. -/
theorem fixedPairFinset_permCongr (e : α ≃ β) (τ : Perm α) :
    (e.permCongr τ).fixedPairFinset = τ.fixedPairFinset.map e.toEmbedding.sym2Map := by
  ext p
  refine Sym2.ind (fun x y ↦ ?_) p
  rw [mk_mem_fixedPairFinset_iff, Finset.mem_map]
  constructor
  · rintro ⟨hne, hcases⟩
    refine ⟨s(e.symm x, e.symm y), ?_, by simp⟩
    rw [mk_mem_fixedPairFinset_iff]
    refine ⟨e.symm.injective.ne hne, ?_⟩
    rcases hcases with ⟨hx, hy⟩ | ⟨hxy, hyx⟩
    · exact Or.inl ⟨e.injective (by simpa [permCongr_apply] using hx),
        e.injective (by simpa [permCongr_apply] using hy)⟩
    · exact Or.inr ⟨e.injective (by simpa [permCongr_apply] using hxy),
        e.injective (by simpa [permCongr_apply] using hyx)⟩
  · rintro ⟨q, hq, hmap⟩
    refine Sym2.ind (fun u v huv hmap ↦ ?_) q hq hmap
    rw [mk_mem_fixedPairFinset_iff] at huv
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, coe_toEmbedding, Sym2.eq_iff] at hmap
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨e.injective.ne huv.1, ?_⟩
      rcases huv.2 with ⟨hu, hv⟩ | ⟨huv', hvu'⟩
      · exact Or.inl ⟨by simp [permCongr_apply, hu], by simp [permCongr_apply, hv]⟩
      · exact Or.inr ⟨by simp [permCongr_apply, huv'], by simp [permCongr_apply, hvu']⟩
    · refine ⟨e.injective.ne huv.1.symm, ?_⟩
      rcases huv.2 with ⟨hu, hv⟩ | ⟨huv', hvu'⟩
      · exact Or.inl ⟨by simp [permCongr_apply, hv], by simp [permCongr_apply, hu]⟩
      · exact Or.inr ⟨by simp [permCongr_apply, hvu'], by simp [permCongr_apply, huv']⟩

/-- `Equiv.permCongr` preserves `fixedPairCount`. -/
@[simp]
theorem fixedPairCount_permCongr (e : α ≃ β) (τ : Perm α) :
    (e.permCongr τ).fixedPairCount = τ.fixedPairCount := by
  rw [fixedPairCount_def, fixedPairFinset_permCongr, Finset.card_map, ← fixedPairCount_def]

end FixedPairsPermCongr

section FixedPairsConj

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Conjugating $\tau \in \mathrm{Perm}(\alpha)$ by $\sigma \in \mathrm{Perm}(\alpha)$ maps
`τ.fixedPairFinset` by `σ.toEmbedding.sym2Map`. -/
theorem fixedPairFinset_conj (σ τ : Perm α) :
    (σ * τ * σ⁻¹).fixedPairFinset = τ.fixedPairFinset.map σ.toEmbedding.sym2Map := by
  rw [conj_eq_permCongr, fixedPairFinset_permCongr]

/-- Conjugation preserves `fixedPairCount`. -/
@[simp]
theorem fixedPairCount_conj (σ τ : Perm α) :
    (σ * τ * σ⁻¹).fixedPairCount = τ.fixedPairCount := by
  rw [conj_eq_permCongr, fixedPairCount_permCongr]

end FixedPairsConj

/-! ### 3. Fixed-Point and Transposition-Count Enumeration Bounds -/

section FixedTwoCycleStrata

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (α) in
/-- The finite set of permutations in $\mathrm{Perm}(\alpha)$ having exactly $f$ fixed points and
$t$ disjoint $2$-cycles. -/
def fixedTwoCycleFinset (f t : ℕ) : Finset (Perm α) :=
  Finset.univ.filter (fun τ : Perm α ↦ τ.fixedPointCount = f ∧ τ.unorderedTwoCycleCount = t)

variable (α) in
/-- Definitional unfolding of `Equiv.Perm.fixedTwoCycleFinset`. -/
theorem fixedTwoCycleFinset_def (f t : ℕ) :
    fixedTwoCycleFinset α f t =
      Finset.univ.filter (fun τ : Perm α ↦ τ.fixedPointCount = f ∧ τ.unorderedTwoCycleCount = t) :=
        rfl

/-- Membership in `Equiv.Perm.fixedTwoCycleFinset`. -/
@[simp, grind =]
theorem mem_fixedTwoCycleFinset_iff {τ : Perm α} {f t : ℕ} :
    τ ∈ fixedTwoCycleFinset α f t ↔ τ.fixedPointCount = f ∧ τ.unorderedTwoCycleCount = t := by
  simp [fixedTwoCycleFinset_def]

/-- If $|\alpha| < f + 2 t$, then `fixedTwoCycleFinset α f t` is empty. -/
theorem fixedTwoCycleFinset_eq_empty_of_lt {f t : ℕ} (h : Fintype.card α < f + 2 * t) :
    fixedTwoCycleFinset α f t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro τ hτ
  obtain ⟨hf, ht⟩ := mem_fixedTwoCycleFinset_iff.mp hτ
  have hle := fixedPointCount_add_two_mul_unorderedTwoCycleCount_le_card τ
  omega

/-- If $|\alpha| < f + 2 t$, then `(fixedTwoCycleFinset α f t).card = 0`. -/
theorem card_fixedTwoCycleFinset_eq_zero_of_lt {f t : ℕ} (h : Fintype.card α < f + 2 * t) :
    (fixedTwoCycleFinset α f t).card = 0 := by
  rw [fixedTwoCycleFinset_eq_empty_of_lt h, Finset.card_empty]

variable (α) in
/-- Summing `(fixedTwoCycleFinset α f t).card` over $0 \le t \le |\alpha| / 2$ recovers the
rencontre cardinality `(rencontres α f).card`. -/
theorem sum_card_fixedTwoCycleFinset_eq_card_rencontres (f : ℕ) :
    ∑ t ∈ Finset.range (Fintype.card α / 2 + 1), (fixedTwoCycleFinset α f t).card =
      (rencontres α f).card := by
  have hmap : Set.MapsTo (fun τ : Perm α ↦ τ.unorderedTwoCycleCount)
      (rencontres α f) (Finset.range (Fintype.card α / 2 + 1)) := fun τ _ ↦ by
    dsimp only
    have hle := fixedPointCount_add_two_mul_unorderedTwoCycleCount_le_card τ
    exact Finset.mem_range_succ_iff.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg Finset.card ?_
  ext τ; simp

variable (α) in
/-- Partitioning $\mathrm{Perm}(\alpha)$ by `(fixedPointCount, unorderedTwoCycleCount)` shows
that the cardinalities of `fixedTwoCycleFinset α f t` sum to $|\alpha|!$. -/
theorem sum_card_fixedTwoCycleFinset :
    ∑ f ∈ Finset.range (Fintype.card α + 1),
      ∑ t ∈ Finset.range (Fintype.card α / 2 + 1), (fixedTwoCycleFinset α f t).card =
      (Fintype.card α).factorial := by
  simp_rw [sum_card_fixedTwoCycleFinset_eq_card_rencontres]
  exact sum_card_rencontres α

private lemma fixedTwoCycleFinset_eq_empty_of_between {f t : ℕ}
    (h₁ : f + 2 * t < Fintype.card α) (h₂ : Fintype.card α < f + 2 * t + 3) :
    fixedTwoCycleFinset α f t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro τ hτ
  obtain ⟨hf, ht⟩ := mem_fixedTwoCycleFinset_iff.mp hτ
  set R := (τ.fixedPointFinset ∪ τ.twoCyclePointFinset)ᶜ
  have hunion : (τ.fixedPointFinset ∪ τ.twoCyclePointFinset).card = f + 2 * t := by
    rw [Finset.card_union_of_disjoint (disjoint_fixedPointFinset_twoCyclePointFinset τ),
      ← fixedPointCount_def, ← two_mul_unorderedTwoCycleCount, hf, ht]
  have hsum : R.card + (τ.fixedPointFinset ∪ τ.twoCyclePointFinset).card = Fintype.card α :=
    Finset.card_compl_add_card _
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have hmem : ∀ y ∈ R, τ y ∈ R := fun y hy ↦ by
    simp only [R, Finset.mem_compl, Finset.mem_union, mem_fixedPointFinset_iff,
      apply_mem_twoCyclePointFinset_iff, τ.injective.eq_iff] at hy ⊢
    exact hy
  have hx0 : x ∉ τ.fixedPointFinset ∧ x ∉ τ.twoCyclePointFinset := by
    simpa [R, Finset.mem_compl, Finset.mem_union] using hx
  have hne1 : τ x ≠ x := by simpa using hx0.1
  have hne2 : τ (τ x) ≠ x := fun hsq ↦ hx0.2 (mem_twoCyclePointFinset_iff.mpr ⟨hne1, hsq⟩)
  have hsub : ({x, τ x, τ (τ x)} : Finset α) ⊆ R := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hmem x hx
      · exact Finset.mem_singleton.mp hz ▸ hmem (τ x) (hmem x hx)
  have hcard3 : ({x, τ x, τ (τ x)} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (τ.injective.ne hne1).symm]
    simp [hne1.symm, hne2.symm]
  have hge : 3 ≤ R.card := hcard3 ▸ Finset.card_le_card hsub
  omega

/-- Remainder-one vanishing: if $f + 2 t + 1 = |\alpha|$, then `fixedTwoCycleFinset α f t = ∅`. -/
theorem fixedTwoCycleFinset_eq_empty_of_add_one_eq_card {f t : ℕ}
    (h : f + 2 * t + 1 = Fintype.card α) :
    fixedTwoCycleFinset α f t = ∅ :=
  fixedTwoCycleFinset_eq_empty_of_between (by omega) (by omega)

/-- Remainder-two vanishing: if $f + 2 t + 2 = |\alpha|$, then `fixedTwoCycleFinset α f t = ∅`. -/
theorem fixedTwoCycleFinset_eq_empty_of_add_two_eq_card {f t : ℕ}
    (h : f + 2 * t + 2 = Fintype.card α) :
    fixedTwoCycleFinset α f t = ∅ :=
  fixedTwoCycleFinset_eq_empty_of_between (by omega) (by omega)

/-- Cardinality form of remainder-one vanishing: if $f + 2 t + 1 = |\alpha|$, then
`(fixedTwoCycleFinset α f t).card = 0`. -/
theorem card_fixedTwoCycleFinset_eq_zero_of_add_one_eq_card {f t : ℕ}
    (h : f + 2 * t + 1 = Fintype.card α) :
    (fixedTwoCycleFinset α f t).card = 0 := by
  rw [fixedTwoCycleFinset_eq_empty_of_add_one_eq_card h, Finset.card_empty]

/-- Cardinality form of remainder-two vanishing: if $f + 2 t + 2 = |\alpha|$, then
`(fixedTwoCycleFinset α f t).card = 0`. -/
theorem card_fixedTwoCycleFinset_eq_zero_of_add_two_eq_card {f t : ℕ}
    (h : f + 2 * t + 2 = Fintype.card α) :
    (fixedTwoCycleFinset α f t).card = 0 := by
  rw [fixedTwoCycleFinset_eq_empty_of_add_two_eq_card h, Finset.card_empty]

end FixedTwoCycleStrata

section FixedTwoCycleCongr

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private lemma fixedPointCount_permCongr (e : α ≃ β) (τ : Perm α) :
    (e.permCongr τ).fixedPointCount = τ.fixedPointCount := by
  have heq : (e.permCongr τ).fixedPointFinset = τ.fixedPointFinset.map e.toEmbedding := by
    ext y
    simp only [mem_fixedPointFinset_iff, permCongr_apply, Finset.mem_map_equiv]
    exact ⟨fun h ↦ e.injective (by simpa using h), fun h ↦ by simp [h]⟩
  rw [fixedPointCount_def, heq, Finset.card_map, ← fixedPointCount_def]

/-- Any equivalence $e : \alpha \simeq \beta$ between finite types preserves the cardinality of
`fixedTwoCycleFinset`. -/
theorem card_fixedTwoCycleFinset_congr (e : α ≃ β) (f t : ℕ) :
    (fixedTwoCycleFinset α f t).card = (fixedTwoCycleFinset β f t).card := by
  have himg : (fixedTwoCycleFinset α f t).map e.permCongr.toEmbedding =
      fixedTwoCycleFinset β f t := by
    ext σ
    simp only [Finset.mem_map_equiv, mem_fixedTwoCycleFinset_iff]
    change (e.symm.permCongr σ).fixedPointCount = f ∧
      (e.symm.permCongr σ).unorderedTwoCycleCount = t ↔ _
    rw [fixedPointCount_permCongr, unorderedTwoCycleCount_permCongr]
  rw [← himg, Finset.card_map]

end FixedTwoCycleCongr

section FactorialInjection

private def lowerTwoCycleFinset {n : ℕ} (τ : Perm (Fin n)) : Finset (Fin n) :=
  τ.twoCyclePointFinset.filter (fun x ↦ x < τ x)

@[simp]
private lemma mem_lowerTwoCycleFinset_iff {n : ℕ} {τ : Perm (Fin n)} {x : Fin n} :
    x ∈ lowerTwoCycleFinset τ ↔ x ∈ τ.twoCyclePointFinset ∧ x < τ x := Finset.mem_filter

private lemma card_lowerTwoCycleFinset {n : ℕ} (τ : Perm (Fin n)) :
    (lowerTwoCycleFinset τ).card = τ.unorderedTwoCycleCount := by
  let U : Finset (Fin n) := τ.twoCyclePointFinset.filter (fun x ↦ τ x < x)
  have hdisj : _root_.Disjoint (lowerTwoCycleFinset τ) U :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      lt_asymm (mem_lowerTwoCycleFinset_iff.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hunion : lowerTwoCycleFinset τ ∪ U = τ.twoCyclePointFinset := by
    ext x
    simp only [Finset.mem_union, mem_lowerTwoCycleFinset_iff, U, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    rcases lt_or_gt_of_ne (mem_twoCyclePointFinset_iff.mp hx).1.symm with hlt | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr ⟨hx, hgt⟩
  have hcardU : (lowerTwoCycleFinset τ).card = U.card := by
    refine Finset.card_bij (fun x _ ↦ τ x) ?_ (fun _ _ _ _ h ↦ τ.injective h) ?_
    · intro x hx
      obtain ⟨hxT, hlt⟩ := mem_lowerTwoCycleFinset_iff.mp hx
      exact Finset.mem_filter.mpr ⟨apply_mem_twoCyclePointFinset_iff.mpr hxT,
        by rwa [(mem_twoCyclePointFinset_iff.mp hxT).2]⟩
    · intro y hy
      obtain ⟨hyT, hgt⟩ := Finset.mem_filter.mp hy
      have hsq := (mem_twoCyclePointFinset_iff.mp hyT).2
      exact ⟨τ y, mem_lowerTwoCycleFinset_iff.mpr
        ⟨apply_mem_twoCyclePointFinset_iff.mpr hyT, by rwa [hsq]⟩, hsq⟩
  have h2 : 2 * (lowerTwoCycleFinset τ).card = 2 * τ.unorderedTwoCycleCount := by
    rw [two_mul_unorderedTwoCycleCount, ← hunion, Finset.card_union_of_disjoint hdisj, ← hcardU,
      two_mul]
  omega

private def remFinset {n : ℕ} (τ : Perm (Fin n)) : Finset (Fin n) :=
  (τ.fixedPointFinset ∪ τ.twoCyclePointFinset)ᶜ

private lemma apply_mem_remFinset_iff {n : ℕ} {τ : Perm (Fin n)} {x : Fin n} :
    τ x ∈ remFinset τ ↔ x ∈ remFinset τ := by simp [remFinset, τ.injective.eq_iff]

private abbrev EncodeDom (n f t : ℕ) : Type :=
  Fin f ⊕ (Fin t × Bool) ⊕ Fin (n - (f + 2 * t))

private abbrev EncodeTuple (n f t : ℕ) : Type :=
  fixedTwoCycleFinset (Fin n) f t × Perm (Fin f) × (Fin t → Bool) × Perm (Fin t)

private lemma card_encodeDom {n f t : ℕ} (hft : f + 2 * t ≤ n) :
    Fintype.card (EncodeDom n f t) = n := by
  simp only [EncodeDom, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

private lemma card_fixed_of_mem {n f t : ℕ} {τ : Perm (Fin n)}
    (hτ : τ ∈ fixedTwoCycleFinset (Fin n) f t) : τ.fixedPointFinset.card = f :=
  (fixedPointCount_def τ).symm.trans (mem_fixedTwoCycleFinset_iff.mp hτ).1

private lemma card_lower_of_mem {n f t : ℕ} {τ : Perm (Fin n)}
    (hτ : τ ∈ fixedTwoCycleFinset (Fin n) f t) : (lowerTwoCycleFinset τ).card = t :=
  (card_lowerTwoCycleFinset τ).trans (mem_fixedTwoCycleFinset_iff.mp hτ).2

private lemma card_rem_of_mem {n f t : ℕ} {τ : Perm (Fin n)}
    (hτ : τ ∈ fixedTwoCycleFinset (Fin n) f t) : (remFinset τ).card = n - (f + 2 * t) := by
  obtain ⟨hf, ht⟩ := mem_fixedTwoCycleFinset_iff.mp hτ
  rw [remFinset, Finset.card_compl, Fintype.card_fin,
    Finset.card_union_of_disjoint (disjoint_fixedPointFinset_twoCyclePointFinset τ),
    ← fixedPointCount_def, ← two_mul_unorderedTwoCycleCount, hf, ht]

private def encodeDomFun {n f t : ℕ} (q : EncodeTuple n f t) : EncodeDom n f t → Fin n
  | Sum.inl i => ((q.1.val.fixedPointFinset.orderIsoOfFin (card_fixed_of_mem q.1.property))
      (q.2.1 i)).val
  | Sum.inr (Sum.inl (j, b)) =>
      let u := (((lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property))
        (q.2.2.2 j)).val
      if b != q.2.2.1 j then q.1.val u else u
  | Sum.inr (Sum.inr k) =>
      q.1.val (((remFinset q.1.val).orderIsoOfFin (card_rem_of_mem q.1.property) k).val)

private lemma encodeDomFun_mem_fixed {n f t : ℕ} (q : EncodeTuple n f t) (i : Fin f) :
    encodeDomFun q (Sum.inl i) ∈ q.1.val.fixedPointFinset :=
  ((q.1.val.fixedPointFinset.orderIsoOfFin (card_fixed_of_mem q.1.property)) (q.2.1 i)).property

private lemma encodeDomFun_mem_twoCycle {n f t : ℕ} (q : EncodeTuple n f t) (j : Fin t)
    (b : Bool) : encodeDomFun q (Sum.inr (Sum.inl (j, b))) ∈ q.1.val.twoCyclePointFinset := by
  dsimp only [encodeDomFun]
  set u := ((lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property))
      (q.2.2.2 j)
  have hu : u.val ∈ q.1.val.twoCyclePointFinset := (mem_lowerTwoCycleFinset_iff.mp u.property).1
  cases b != q.2.2.1 j
  · exact hu
  · exact apply_mem_twoCyclePointFinset_iff.mpr hu

private lemma encodeDomFun_mem_rem {n f t : ℕ} (q : EncodeTuple n f t)
    (k : Fin (n - (f + 2 * t))) : encodeDomFun q (Sum.inr (Sum.inr k)) ∈ remFinset q.1.val :=
  apply_mem_remFinset_iff.mpr (((remFinset q.1.val).orderIsoOfFin
      (card_rem_of_mem q.1.property) k).property)

private lemma encodeDomFun_injective {n f t : ℕ} (q : EncodeTuple n f t) :
    Function.Injective (encodeDomFun q) := by
  have hdisjFT := disjoint_fixedPointFinset_twoCyclePointFinset q.1.val
  rintro (i₁ | ⟨j₁, b₁⟩ | k₁) (i₂ | ⟨j₂, b₂⟩ | k₂) h
  · dsimp only [encodeDomFun] at h
    exact congrArg Sum.inl (q.2.1.injective ((OrderIso.injective _) (Subtype.ext h)))
  · exact False.elim (Finset.disjoint_left.mp hdisjFT
      (encodeDomFun_mem_fixed q i₁) (h ▸ encodeDomFun_mem_twoCycle q j₂ b₂))
  · exact False.elim ((Finset.mem_compl.mp (h ▸ encodeDomFun_mem_rem q k₂))
      (Finset.mem_union_left _ (encodeDomFun_mem_fixed q i₁)))
  · exact False.elim (Finset.disjoint_left.mp hdisjFT
      (h ▸ encodeDomFun_mem_fixed q i₂) (encodeDomFun_mem_twoCycle q j₁ b₁))
  · dsimp only [encodeDomFun] at h
    set oL := (lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property)
    set u₁ := oL (q.2.2.2 j₁); set u₂ := oL (q.2.2.2 j₂)
    have hu₁ := mem_lowerTwoCycleFinset_iff.mp u₁.property
    have hu₂ := mem_lowerTwoCycleFinset_iff.mp u₂.property
    have hsq₁ := (mem_twoCyclePointFinset_iff.mp hu₁.1).2
    have hsq₂ := (mem_twoCyclePointFinset_iff.mp hu₂.1).2
    have hu_eq : u₁.val = u₂.val := by
      rcases hc₁ : (b₁ != q.2.2.1 j₁) with _ | _ <;>
        rcases hc₂ : (b₂ != q.2.2.1 j₂) with _ | _ <;>
        simp only [hc₁, hc₂, Bool.false_eq_true, ↓reduceIte] at h
      · exact h
      · have hτ : q.1.val u₁.val = u₂.val := by simpa [hsq₂] using congrArg (⇑q.1.val) h
        exact False.elim (lt_asymm hu₁.2 (hτ ▸ h ▸ hu₂.2))
      · have hτ : u₁.val = q.1.val u₂.val := by simpa [hsq₁] using congrArg (⇑q.1.val) h
        exact False.elim (lt_asymm hu₁.2 (h ▸ hτ ▸ hu₂.2))
      · exact q.1.val.injective h
    have hj_eq : j₁ = j₂ := q.2.2.2.injective (oL.injective (Subtype.ext hu_eq))
    subst hj_eq
    change (if (b₁ != q.2.2.1 j₁) = true then q.1.val u₁.val else u₁.val) =
      (if (b₂ != q.2.2.1 j₁) = true then q.1.val u₁.val else u₁.val) at h
    have hne_u : u₁.val ≠ q.1.val u₁.val := ne_of_lt hu₁.2
    have hb_eq : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> rcases hε : q.2.2.1 j₁ with _ | _ <;> simp_all
    rw [hb_eq]
  · exact False.elim ((Finset.mem_compl.mp (h ▸ encodeDomFun_mem_rem q k₂))
      (Finset.mem_union_right _ (encodeDomFun_mem_twoCycle q j₁ b₁)))
  · exact False.elim ((Finset.mem_compl.mp (encodeDomFun_mem_rem q k₁))
      (Finset.mem_union_left _ (h ▸ encodeDomFun_mem_fixed q i₂)))
  · exact False.elim ((Finset.mem_compl.mp (encodeDomFun_mem_rem q k₁))
      (Finset.mem_union_right _ (h ▸ encodeDomFun_mem_twoCycle q j₂ b₂)))
  · dsimp only [encodeDomFun] at h
    exact congrArg (Sum.inr ∘ Sum.inr) ((OrderIso.injective _) (Subtype.ext (q.1.val.injective h)))

private noncomputable def encodeDom {n f t : ℕ} (hft : f + 2 * t ≤ n) (q : EncodeTuple n f t) :
    EncodeDom n f t ≃ Fin n :=
  Equiv.ofBijective (encodeDomFun q) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨encodeDomFun_injective q, (card_encodeDom hft).trans (Fintype.card_fin n).symm⟩)

@[simp]
private lemma encodeDom_apply {n f t : ℕ} (hft : f + 2 * t ≤ n) (q : EncodeTuple n f t)
    (z : EncodeDom n f t) : encodeDom hft q z = encodeDomFun q z := rfl

private lemma min_encodeDom_twoCycle {n f t : ℕ} (hft : f + 2 * t ≤ n) (q : EncodeTuple n f t)
    (j : Fin t) :
    min (encodeDom hft q (Sum.inr (Sum.inl (j, false))))
        (encodeDom hft q (Sum.inr (Sum.inl (j, true)))) =
      (((lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property))
          (q.2.2.2 j)).val := by
  simp only [encodeDom_apply, encodeDomFun]
  set u := ((lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property))
      (q.2.2.2 j)
  have hlt : u.val < q.1.val u.val := (mem_lowerTwoCycleFinset_iff.mp u.property).2
  by_cases hε : q.2.2.1 j = true
  · rw [hε]; simp [min_eq_right (le_of_lt hlt)]
  · rw [Bool.eq_false_iff.mpr hε]; simp [min_eq_left (le_of_lt hlt)]

private lemma decide_lt_encodeDom_twoCycle {n f t : ℕ} (hft : f + 2 * t ≤ n)
    (q : EncodeTuple n f t) (j : Fin t) :
    decide (encodeDom hft q (Sum.inr (Sum.inl (j, true))) <
      encodeDom hft q (Sum.inr (Sum.inl (j, false)))) = q.2.2.1 j := by
  set u := ((lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property))
      (q.2.2.2 j)
  have hlt : u.val < q.1.val u.val := (mem_lowerTwoCycleFinset_iff.mp u.property).2
  by_cases hε : q.2.2.1 j = true
  · refine (decide_eq_true ?_).trans hε.symm
    simp only [encodeDom_apply, encodeDomFun, hε, bne_self_eq_false, Bool.bne_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    exact hlt
  · have hεf : q.2.2.1 j = false := Bool.eq_false_iff.mpr hε
    refine (decide_eq_false ?_).trans hεf.symm
    simp only [encodeDom_apply, encodeDomFun, hεf, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
    exact not_lt_of_gt hlt

private lemma image_fixed_encodeDom {n f t : ℕ} (hft : f + 2 * t ≤ n) (q : EncodeTuple n f t) :
    Finset.univ.image (fun i : Fin f ↦ encodeDom hft q (Sum.inl i)) = q.1.val.fixedPointFinset := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, encodeDom_apply, encodeDomFun]
  set oF := q.1.val.fixedPointFinset.orderIsoOfFin (card_fixed_of_mem q.1.property)
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (oF (q.2.1 i)).property, fun hx ↦ ⟨q.2.1⁻¹ (oF.symm ⟨x, hx⟩),
    by simp only [coe_inv, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]⟩⟩

private lemma image_min_twoCycle_encodeDom {n f t : ℕ} (hft : f + 2 * t ≤ n)
    (q : EncodeTuple n f t) :
    Finset.univ.image (fun j : Fin t ↦ min (encodeDom hft q (Sum.inr (Sum.inl (j, false))))
      (encodeDom hft q (Sum.inr (Sum.inl (j, true))))) = lowerTwoCycleFinset q.1.val := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, min_encodeDom_twoCycle]
  set oL := (lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property)
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (oL (q.2.2.2 j)).property, fun hx ↦ ⟨q.2.2.2⁻¹ (oL.symm ⟨x, hx⟩),
    by simp only [coe_inv, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]⟩⟩

private lemma image_twoCycle_encodeDom {n f t : ℕ} (hft : f + 2 * t ≤ n) (q : EncodeTuple n f t) :
    Finset.univ.image (fun p : Fin t × Bool ↦ encodeDom hft q (Sum.inr (Sum.inl p))) =
      q.1.val.twoCyclePointFinset := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨j, b⟩, hjb⟩ ↦ hjb ▸ encodeDomFun_mem_twoCycle q j b, fun hx ↦ ?_⟩
  set oL := (lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property)
  obtain ⟨hne, hsq⟩ := mem_twoCyclePointFinset_iff.mp hx
  rcases lt_or_gt_of_ne hne.symm with hlt | hgt
  · have hxL : x ∈ lowerTwoCycleFinset q.1.val := mem_lowerTwoCycleFinset_iff.mpr ⟨hx, hlt⟩
    let j := q.2.2.2⁻¹ (oL.symm ⟨x, hxL⟩)
    have ho : (oL (q.2.2.2 j)).val = x := by
      simp only [j, coe_inv, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
    refine ⟨(j, q.2.2.1 j), ?_⟩
    simp only [encodeDom_apply, encodeDomFun, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ho
  · have hτxL : q.1.val x ∈ lowerTwoCycleFinset q.1.val :=
      mem_lowerTwoCycleFinset_iff.mpr ⟨apply_mem_twoCyclePointFinset_iff.mpr hx, by rwa [hsq]⟩
    let j := q.2.2.2⁻¹ (oL.symm ⟨q.1.val x, hτxL⟩)
    have ho : (oL (q.2.2.2 j)).val = q.1.val x := by
      simp only [j, coe_inv, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
    have hb : ((!q.2.2.1 j) != q.2.2.1 j) = true := by cases q.2.2.1 j <;> rfl
    refine ⟨(j, !q.2.2.1 j), ?_⟩
    simp only [encodeDom_apply, encodeDomFun, hb, ↓reduceIte]
    exact (congrArg (⇑q.1.val) ho).trans hsq

private lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} {k : ℕ}
    (hs : s₁ = s₂) (h₁ : s₁.card = k) (h₂ : s₂.card = k) (i : Fin k) :
    ((s₁.orderIsoOfFin h₁) i).val = ((s₂.orderIsoOfFin h₂) i).val := by subst hs; rfl

private lemma encodeDom_injective {n f t : ℕ} (hft : f + 2 * t ≤ n) :
    Function.Injective (encodeDom hft) := by
  rintro ⟨⟨τ₁, hτ₁⟩, πF₁, ε₁, πT₁⟩ ⟨⟨τ₂, hτ₂⟩, πF₂, ε₂, πT₂⟩ heq
  set q₁ : EncodeTuple n f t := (⟨τ₁, hτ₁⟩, πF₁, ε₁, πT₁)
  set q₂ : EncodeTuple n f t := (⟨τ₂, hτ₂⟩, πF₂, ε₂, πT₂)
  have hF_eq : τ₁.fixedPointFinset = τ₂.fixedPointFinset := by
    rw [← image_fixed_encodeDom hft q₁, ← image_fixed_encodeDom hft q₂, heq]
  have hL_eq : lowerTwoCycleFinset τ₁ = lowerTwoCycleFinset τ₂ := by
    rw [← image_min_twoCycle_encodeDom hft q₁, ← image_min_twoCycle_encodeDom hft q₂, heq]
  have hT_eq : τ₁.twoCyclePointFinset = τ₂.twoCyclePointFinset := by
    rw [← image_twoCycle_encodeDom hft q₁, ← image_twoCycle_encodeDom hft q₂, heq]
  have hR_eq : remFinset τ₁ = remFinset τ₂ := by simp only [remFinset, hF_eq, hT_eq]
  have hπF : πF₁ = πF₂ := Equiv.ext fun i ↦ by
    have hi : encodeDom hft q₁ (Sum.inl i) = encodeDom hft q₂ (Sum.inl i) := by rw [heq]
    simp only [encodeDom_apply, encodeDomFun] at hi
    change ((τ₁.fixedPointFinset.orderIsoOfFin (card_fixed_of_mem hτ₁)) (πF₁ i)).val =
      ((τ₂.fixedPointFinset.orderIsoOfFin (card_fixed_of_mem hτ₂)) (πF₂ i)).val at hi
    rw [orderIsoOfFin_val_congr hF_eq (card_fixed_of_mem hτ₁) (card_fixed_of_mem hτ₂)] at hi
    exact (OrderIso.injective _) (Subtype.ext hi)
  have hε : ε₁ = ε₂ := funext fun j ↦ by
    have hd₁ := decide_lt_encodeDom_twoCycle hft q₁ j
    have hd₂ := decide_lt_encodeDom_twoCycle hft q₂ j
    change _ = ε₁ j at hd₁; change _ = ε₂ j at hd₂; rw [← hd₁, ← hd₂, heq]
  have hπT : πT₁ = πT₂ := Equiv.ext fun j ↦ by
    have hj : min (encodeDom hft q₁ (Sum.inr (Sum.inl (j, false))))
        (encodeDom hft q₁ (Sum.inr (Sum.inl (j, true)))) =
      min (encodeDom hft q₂ (Sum.inr (Sum.inl (j, false))))
        (encodeDom hft q₂ (Sum.inr (Sum.inl (j, true)))) := by rw [heq]
    rw [min_encodeDom_twoCycle hft q₁ j, min_encodeDom_twoCycle hft q₂ j] at hj
    change (((lowerTwoCycleFinset τ₁).orderIsoOfFin (card_lower_of_mem hτ₁)) (πT₁ j)).val =
      (((lowerTwoCycleFinset τ₂).orderIsoOfFin (card_lower_of_mem hτ₂)) (πT₂ j)).val at hj
    rw [orderIsoOfFin_val_congr hL_eq (card_lower_of_mem hτ₁) (card_lower_of_mem hτ₂)] at hj
    exact (OrderIso.injective _) (Subtype.ext hj)
  have hτ : τ₁ = τ₂ := Equiv.ext fun x ↦ by
    by_cases hxF : x ∈ τ₁.fixedPointFinset
    · rw [mem_fixedPointFinset_iff.mp hxF, mem_fixedPointFinset_iff.mp (hF_eq ▸ hxF)]
    · by_cases hxT : x ∈ τ₁.twoCyclePointFinset
      · have hx_im := (image_twoCycle_encodeDom hft q₁).symm ▸ hxT
        rw [Finset.mem_image] at hx_im; obtain ⟨⟨j, b⟩, -, rfl⟩ := hx_im
        have hswap : ∀ q : EncodeTuple n f t,
            q.1.val (encodeDom hft q (Sum.inr (Sum.inl (j, b)))) =
              encodeDom hft q (Sum.inr (Sum.inl (j, !b))) := fun q ↦ by
          simp only [encodeDom_apply, encodeDomFun]
          set u := ((lowerTwoCycleFinset q.1.val).orderIsoOfFin (card_lower_of_mem q.1.property))
            (q.2.2.2 j)
          have hsq := (mem_twoCyclePointFinset_iff.mp
              (mem_lowerTwoCycleFinset_iff.mp u.property).1).2
          cases b <;> cases q.2.2.1 j <;> simp [hsq]
        have h1 : τ₁ (encodeDom hft q₁ (Sum.inr (Sum.inl (j, b)))) =
            encodeDom hft q₁ (Sum.inr (Sum.inl (j, !b))) := hswap q₁
        have h2 : τ₂ (encodeDom hft q₂ (Sum.inr (Sum.inl (j, b)))) =
            encodeDom hft q₂ (Sum.inr (Sum.inl (j, !b))) := hswap q₂
        rw [h1, heq, ← h2]
      · have hxR : x ∈ remFinset τ₁ :=
          Finset.mem_compl.mpr fun hu ↦ (Finset.mem_union.mp hu).elim hxF hxT
        set oR₁ := (remFinset τ₁).orderIsoOfFin (card_rem_of_mem hτ₁)
        let k := oR₁.symm ⟨x, hxR⟩
        have hx_eq : (oR₁ k).val = x := congrArg Subtype.val (oR₁.apply_symm_apply ⟨x, hxR⟩)
        have hk : encodeDom hft q₁ (Sum.inr (Sum.inr k)) =
            encodeDom hft q₂ (Sum.inr (Sum.inr k)) := by rw [heq]
        simp only [encodeDom_apply, encodeDomFun] at hk
        change τ₁ (oR₁ k).val =
            τ₂ (((remFinset τ₂).orderIsoOfFin (card_rem_of_mem hτ₂)) k).val at hk
        have hx_eq₂ : (((remFinset τ₂).orderIsoOfFin (card_rem_of_mem hτ₂)) k).val = x := by
          rw [← orderIsoOfFin_val_congr hR_eq (card_rem_of_mem hτ₁) (card_rem_of_mem hτ₂), hx_eq]
        exact (congrArg (⇑τ₁) hx_eq.symm).trans (hk.trans (congrArg (⇑τ₂) hx_eq₂))
  exact Prod.ext (Subtype.ext hτ) (Prod.ext hπF (Prod.ext hε hπT))

private def domModelPerm (n f t : ℕ) : Perm (EncodeDom n f t) where
  toFun | Sum.inl i => Sum.inl i | Sum.inr (Sum.inl (j, b)) => Sum.inr (Sum.inl (j, !b))
        | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
  invFun | Sum.inl i => Sum.inl i | Sum.inr (Sum.inl (j, b)) => Sum.inr (Sum.inl (j, !b))
         | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
  left_inv := by rintro (i | ⟨j, b⟩ | k) <;> simp
  right_inv := by rintro (i | ⟨j, b⟩ | k) <;> simp

private lemma domModelPerm_mem_fixedTwoCycleFinset {n f t : ℕ} (hft : f + 2 * t = n) :
    domModelPerm n f t ∈ fixedTwoCycleFinset (EncodeDom n f t) f t := by
  have hF : (domModelPerm n f t).fixedPointFinset =
      (Finset.univ : Finset (Fin f)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z; simp only [mem_fixedPointFinset_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    rcases z with i | ⟨j, b⟩ | k
    · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ rfl⟩
    · simp only [domModelPerm, coe_fn_mk, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
      exact ⟨fun hb ↦ False.elim (Bool.not_ne_self b hb),
        fun ⟨_, hi⟩ ↦ False.elim (Sum.inl_ne_inr hi)⟩
    · exact False.elim (by have := k.isLt; omega)
  have hFcard : (domModelPerm n f t).fixedPointCount = f := by
    rw [fixedPointCount_def, hF, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsq : domModelPerm n f t ^ 2 = 1 := by
    ext z; rcases z with i | ⟨j, b⟩ | k <;> simp [sq, mul_apply, domModelPerm]
  have hsum := (fixedPointCount_add_two_mul_unorderedTwoCycleCount_eq_card_iff
    (domModelPerm n f t)).mpr hsq
  rw [card_encodeDom (le_of_eq hft), hFcard] at hsum
  exact mem_fixedTwoCycleFinset_iff.mpr ⟨hFcard, by omega⟩

private lemma encodeDom_surjective {n f t : ℕ} (hft : f + 2 * t = n) :
    Function.Surjective (encodeDom (le_of_eq hft)) := by
  intro g
  let τ : Perm (Fin n) := g.permCongr (domModelPerm n f t)
  have hτ : τ ∈ fixedTwoCycleFinset (Fin n) f t := by
    rw [mem_fixedTwoCycleFinset_iff, fixedPointCount_permCongr, unorderedTwoCycleCount_permCongr]
    exact mem_fixedTwoCycleFinset_iff.mp (domModelPerm_mem_fixedTwoCycleFinset hft)
  set oF := τ.fixedPointFinset.orderIsoOfFin (card_fixed_of_mem hτ)
  have hgF : ∀ i : Fin f, g (Sum.inl i) ∈ τ.fixedPointFinset := fun i ↦ by
    rw [mem_fixedPointFinset_iff]; simp [τ, permCongr_apply, domModelPerm]
  let fF : Fin f → Fin f := fun i ↦ oF.symm ⟨g (Sum.inl i), hgF i⟩
  have hfF_inj : Function.Injective fF := fun i₁ i₂ h ↦
    Sum.inl_injective (g.injective (by simpa [fF] using congrArg (fun x ↦ (oF x : Fin n)) h))
  let πF : Perm (Fin f) := Equiv.ofBijective fF (Finite.injective_iff_bijective.mp hfF_inj)
  set oL := (lowerTwoCycleFinset τ).orderIsoOfFin (card_lower_of_mem hτ)
  have hgT : ∀ j : Fin t,
      let p := g (Sum.inr (Sum.inl (j, false))); let q := g (Sum.inr (Sum.inl (j, true)))
      τ p = q ∧ τ q = p ∧ p ≠ q := fun j ↦
    ⟨by simp [τ, permCongr_apply, domModelPerm], by simp [τ, permCongr_apply, domModelPerm],
      g.injective.ne (by simp)⟩
  have hminL : ∀ j : Fin t,
      min (g (Sum.inr (Sum.inl (j, false)))) (g (Sum.inr (Sum.inl (j, true)))) ∈
        lowerTwoCycleFinset τ := fun j ↦ by
    obtain ⟨hpq, hqp, hne⟩ := hgT j
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt)]; exact mem_lowerTwoCycleFinset_iff.mpr
        ⟨mem_twoCyclePointFinset_iff.mpr ⟨hpq ▸ hne.symm, by rw [hpq, hqp]⟩, hpq ▸ hlt⟩
    · rw [min_eq_right (le_of_lt hgt)]; exact mem_lowerTwoCycleFinset_iff.mpr
        ⟨mem_twoCyclePointFinset_iff.mpr ⟨hqp ▸ hne, by rw [hqp, hpq]⟩, hqp ▸ hgt⟩
  let fT : Fin t → Fin t := fun j ↦
    oL.symm ⟨min (g (Sum.inr (Sum.inl (j, false)))) (g (Sum.inr (Sum.inl (j, true)))), hminL j⟩
  have hfT_inj : Function.Injective fT := fun j₁ j₂ h ↦ by
    have h1 : min (g (Sum.inr (Sum.inl (j₁, false)))) (g (Sum.inr (Sum.inl (j₁, true)))) =
        min (g (Sum.inr (Sum.inl (j₂, false)))) (g (Sum.inr (Sum.inl (j₂, true)))) := by
      simpa [fT] using congrArg (fun x ↦ (oL x : Fin n)) h
    have hset : ∀ j : Fin t,
        ({min (g (Sum.inr (Sum.inl (j, false)))) (g (Sum.inr (Sum.inl (j, true)))),
          τ (min (g (Sum.inr (Sum.inl (j, false)))) (g (Sum.inr (Sum.inl (j, true)))))} :
          Finset (Fin n)) =
        {g (Sum.inr (Sum.inl (j, false))), g (Sum.inr (Sum.inl (j, true)))} := fun j ↦ by
      obtain ⟨hpq, hqp, hne⟩ := hgT j
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left (le_of_lt hlt), hpq]
      · rw [min_eq_right (le_of_lt hgt), hqp, Finset.pair_comm]
    have hmem₁ : g (Sum.inr (Sum.inl (j₁, false))) ∈
        ({g (Sum.inr (Sum.inl (j₂, false))), g (Sum.inr (Sum.inl (j₂, true)))} :
        Finset (Fin n)) := by
      rw [← hset j₂, ← h1, hset j₁]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, g.injective.eq_iff, Sum.inr.injEq,
      Sum.inl.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false, or_false] at hmem₁
    exact hmem₁.1
  let πT : Perm (Fin t) := Equiv.ofBijective fT (Finite.injective_iff_bijective.mp hfT_inj)
  let ε : Fin t → Bool := fun j ↦
    decide (g (Sum.inr (Sum.inl (j, true))) < g (Sum.inr (Sum.inl (j, false))))
  refine ⟨(⟨τ, hτ⟩, πF, ε, πT), Equiv.ext fun z ↦ ?_⟩
  rcases z with i | ⟨j, b⟩ | k
  · simp only [encodeDom_apply, encodeDomFun]
    exact congrArg Subtype.val (oF.apply_symm_apply ⟨g (Sum.inl i), hgF i⟩)
  · simp only [encodeDom_apply, encodeDomFun]
    have hu : (oL (πT j)).val =
        min (g (Sum.inr (Sum.inl (j, false)))) (g (Sum.inr (Sum.inl (j, true)))) :=
      congrArg Subtype.val (oL.apply_symm_apply _)
    change (if (b != ε j) = true then τ (oL (πT j)).val else (oL (πT j)).val) =
      g (Sum.inr (Sum.inl (j, b)))
    rw [hu]; obtain ⟨hpq, hqp, hne⟩ := hgT j
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hε : ε j = false := decide_eq_false (not_lt_of_gt hlt)
      simp only [hε]; rw [min_eq_left (le_of_lt hlt)]; cases b <;> simp [hpq]
    · have hε : ε j = true := decide_eq_true hgt
      simp only [hε]; rw [min_eq_right (le_of_lt hgt)]; cases b <;> simp [hqp]
  · exact False.elim (by have := k.isLt; omega)

private lemma card_equiv_encodeDom {n f t : ℕ} (hft : f + 2 * t ≤ n) :
    Fintype.card (EncodeDom n f t ≃ Fin n) = n.factorial := by
  have eDom : EncodeDom n f t ≃ Fin n :=
    Fintype.equivOfCardEq ((card_encodeDom hft).trans (Fintype.card_fin n).symm)
  rw [Fintype.card_congr (Equiv.equivCongr eDom (Equiv.refl (Fin n))), Fintype.card_perm,
    Fintype.card_fin]

private lemma card_fixedTwoCycleFinset_fin_mul_le_factorial (n f t : ℕ) :
    (fixedTwoCycleFinset (Fin n) f t).card * (f.factorial * 2 ^ t * t.factorial) ≤
      n.factorial := by
  by_cases hft : f + 2 * t ≤ n
  · have hle := Fintype.card_le_of_injective (encodeDom hft) (encodeDom_injective hft)
    rw [card_equiv_encodeDom hft] at hle
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool] at hle
    simpa [mul_assoc] using hle
  · rw [card_fixedTwoCycleFinset_eq_zero_of_lt (by simp; omega), zero_mul]
    exact Nat.zero_le _

private lemma card_fixedTwoCycleFinset_fin_mul_eq_factorial {n f t : ℕ} (hft : f + 2 * t = n) :
    (fixedTwoCycleFinset (Fin n) f t).card * (f.factorial * 2 ^ t * t.factorial) =
      n.factorial := by
  have hbij : Function.Bijective (encodeDom (le_of_eq hft)) :=
    ⟨encodeDom_injective (le_of_eq hft), encodeDom_surjective hft⟩
  have heq := Fintype.card_of_bijective hbij
  rw [card_equiv_encodeDom (le_of_eq hft)] at heq
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool] at heq
  simpa [mul_assoc] using heq

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (α) in
/-- Factorial overcounting bound for permutations with $f$ fixed points and $t$ disjoint
$2$-cycles: `|(fixedTwoCycleFinset α f t)| * (f! * 2^t * t!) ≤ |α|!`. -/
theorem card_fixedTwoCycleFinset_mul_le_factorial (f t : ℕ) :
    (fixedTwoCycleFinset α f t).card * (f.factorial * 2 ^ t * t.factorial) ≤
      (Fintype.card α).factorial := by
  rw [card_fixedTwoCycleFinset_congr (Fintype.equivFin α) f t]
  exact card_fixedTwoCycleFinset_fin_mul_le_factorial (Fintype.card α) f t

private lemma denom_pos (f t : ℕ) : 0 < f.factorial * 2 ^ t * t.factorial :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos f) (by positivity)) (Nat.factorial_pos t)

variable (α) in
/-- Rational division form of the factorial overcounting bound for `fixedTwoCycleFinset`. -/
theorem card_fixedTwoCycleFinset_le_factorial_div_rat (f t : ℕ) :
    ((fixedTwoCycleFinset α f t).card : ℚ) ≤
      ((Fintype.card α).factorial : ℚ) / (f.factorial * 2 ^ t * t.factorial : ℚ) := by
  rw [le_div_iff₀ (by exact_mod_cast denom_pos f t)]
  exact_mod_cast card_fixedTwoCycleFinset_mul_le_factorial α f t

variable (α) in
/-- Real division form of the factorial overcounting bound for `fixedTwoCycleFinset`. -/
theorem card_fixedTwoCycleFinset_le_factorial_div_real (f t : ℕ) :
    ((fixedTwoCycleFinset α f t).card : ℝ) ≤
      ((Fintype.card α).factorial : ℝ) / (f.factorial * 2 ^ t * t.factorial : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast denom_pos f t)]
  exact_mod_cast card_fixedTwoCycleFinset_mul_le_factorial α f t

/-- Exact involution stratum count: whenever $f + 2 t = |\alpha|$, `fixedTwoCycleFinset α f t`
consists of the involutions in $\mathrm{Perm}(\alpha)$ with $f$ fixed points and $t$ disjoint
transpositions, and satisfies `|(fixedTwoCycleFinset α f t)| * (f! * 2^t * t!) = |α|!`. -/
theorem card_fixedTwoCycleFinset_mul_eq_factorial {f t : ℕ} (h : f + 2 * t = Fintype.card α) :
    (fixedTwoCycleFinset α f t).card * (f.factorial * 2 ^ t * t.factorial) =
      (Fintype.card α).factorial := by
  rw [card_fixedTwoCycleFinset_congr (Fintype.equivFin α) f t]
  exact card_fixedTwoCycleFinset_fin_mul_eq_factorial h

/-- Rational division form of the exact involution stratum count when $f + 2 t = |\alpha|$. -/
theorem card_fixedTwoCycleFinset_eq_factorial_div_rat {f t : ℕ}
    (h : f + 2 * t = Fintype.card α) :
    ((fixedTwoCycleFinset α f t).card : ℚ) =
      ((Fintype.card α).factorial : ℚ) / (f.factorial * 2 ^ t * t.factorial : ℚ) := by
  rw [eq_div_iff (by exact_mod_cast (denom_pos f t).ne')]
  exact_mod_cast card_fixedTwoCycleFinset_mul_eq_factorial h

/-- Real division form of the exact involution stratum count when $f + 2 t = |\alpha|$. -/
theorem card_fixedTwoCycleFinset_eq_factorial_div_real {f t : ℕ}
    (h : f + 2 * t = Fintype.card α) :
    ((fixedTwoCycleFinset α f t).card : ℝ) =
      ((Fintype.card α).factorial : ℝ) / (f.factorial * 2 ^ t * t.factorial : ℝ) := by
  rw [eq_div_iff (by exact_mod_cast (denom_pos f t).ne')]
  exact_mod_cast card_fixedTwoCycleFinset_mul_eq_factorial h

end FactorialInjection

/-! ### 4. Degree-Four Evaluations, Witnesses, and Sharpness vs Strictness -/

section Fin4

/-- Non-vacuity witness: on `Fin 4`, `0` belongs to `(Equiv.swap 0 1).twoCyclePointFinset`. -/
theorem exists_mem_twoCyclePointFinset :
    ∃ x : Fin 4, x ∈ (Equiv.swap (0 : Fin 4) 1).twoCyclePointFinset := ⟨0, by decide⟩

/-- Non-tautology witness: `2 ∉ (Equiv.swap 0 1).twoCyclePointFinset` on `Fin 4`. -/
theorem exists_notMem_twoCyclePointFinset :
    ∃ x : Fin 4, x ∉ (Equiv.swap (0 : Fin 4) 1).twoCyclePointFinset := ⟨2, by decide⟩

/-- Non-vacuity witness: `s(0, 1)` belongs to `(Equiv.swap 0 1).twoCycleFinset` on `Fin 4`. -/
theorem exists_mem_twoCycleFinset :
    ∃ e : Sym2 (Fin 4), e ∈ (Equiv.swap (0 : Fin 4) 1).twoCycleFinset := ⟨s(0, 1), by simp⟩

/-- Non-tautology witness: `s(2, 3) ∉ (Equiv.swap 0 1).twoCycleFinset` on `Fin 4`. -/
theorem exists_notMem_twoCycleFinset :
    ∃ e : Sym2 (Fin 4), e ∉ (Equiv.swap (0 : Fin 4) 1).twoCycleFinset :=
  ⟨s(2, 3), by rw [twoCycleFinset_swap (by decide)]; decide⟩

/-- Non-vacuity witness: `s(2, 3)` belongs to `(Equiv.swap 0 1).fixedPairFinset` on `Fin 4`. -/
theorem exists_mem_fixedPairFinset :
    ∃ e : Sym2 (Fin 4), e ∈ (Equiv.swap (0 : Fin 4) 1).fixedPairFinset :=
  ⟨s(2, 3), by rw [mk_mem_fixedPairFinset_iff]; decide⟩

/-- Non-tautology witness: `s(0, 2) ∉ (Equiv.swap 0 1).fixedPairFinset` on `Fin 4`. -/
theorem exists_notMem_fixedPairFinset :
    ∃ e : Sym2 (Fin 4), e ∉ (Equiv.swap (0 : Fin 4) 1).fixedPairFinset :=
  ⟨s(0, 2), by rw [mk_mem_fixedPairFinset_iff]; decide⟩

/-- Non-vacuity witness: `Equiv.swap 0 1` belongs to `fixedTwoCycleFinset (Fin 4) 2 1`. -/
theorem exists_mem_fixedTwoCycleFinset :
    ∃ τ : Perm (Fin 4), τ ∈ fixedTwoCycleFinset (Fin 4) 2 1 :=
  ⟨Equiv.swap 0 1, by rw [mem_fixedTwoCycleFinset_iff]; decide⟩

/-- Non-tautology witness: `finRotate 4` does not belong to `fixedTwoCycleFinset (Fin 4) 2 1`. -/
theorem exists_notMem_fixedTwoCycleFinset :
    ∃ τ : Perm (Fin 4), τ ∉ fixedTwoCycleFinset (Fin 4) 2 1 :=
  ⟨finRotate 4, by rw [mem_fixedTwoCycleFinset_iff]; decide⟩

/-- On `Fin 4`, `(1 : Perm (Fin 4))` has $4$ fixed points. -/
theorem fixedPointCount_one_fin4 : (1 : Perm (Fin 4)).fixedPointCount = 4 := by simp

/-- On `Fin 4`, `(1 : Perm (Fin 4))` has $0$ unordered $2$-cycles. -/
theorem unorderedTwoCycleCount_one_fin4 : (1 : Perm (Fin 4)).unorderedTwoCycleCount = 0 := by simp

/-- On `Fin 4`, `(1 : Perm (Fin 4))` fixes all $6$ unordered pairs setwise. -/
theorem fixedPairCount_one_fin4 : (1 : Perm (Fin 4)).fixedPairCount = 6 := by
  rw [fixedPairCount_one, Fintype.card_fin]; decide

/-- On `Fin 4`, `Equiv.swap 0 1` has $2$ fixed points. -/
theorem fixedPointCount_swap_zero_one_fin4 :
    (Equiv.swap (0 : Fin 4) 1).fixedPointCount = 2 := by decide

/-- On `Fin 4`, `Equiv.swap 0 1` has $1$ unordered $2$-cycle. -/
theorem unorderedTwoCycleCount_swap_zero_one_fin4 :
    (Equiv.swap (0 : Fin 4) 1).unorderedTwoCycleCount = 1 := unorderedTwoCycleCount_swap (by decide)

/-- On `Fin 4`, `Equiv.swap 0 1` fixes $2$ unordered pairs setwise (`s(0, 1)` and `s(2, 3)`). -/
theorem fixedPairCount_swap_zero_one_fin4 :
    (Equiv.swap (0 : Fin 4) 1).fixedPairCount = 2 := by
  rw [fixedPairCount_eq_choose_add_unorderedTwoCycleCount, fixedPointCount_swap_zero_one_fin4,
    unorderedTwoCycleCount_swap_zero_one_fin4]
  rfl

/-- On `Fin 4`, `Equiv.Perm.fin4DoubleSwap` has $0$ fixed points. -/
theorem fixedPointCount_fin4DoubleSwap : fin4DoubleSwap.fixedPointCount = 0 :=
  mem_derangements_iff_fixedPointCount_eq_zero.mp fin4DoubleSwap_mem_derangements

/-- On `Fin 4`, `Equiv.Perm.fin4DoubleSwap` has $2$ unordered $2$-cycles. -/
theorem unorderedTwoCycleCount_fin4DoubleSwap : fin4DoubleSwap.unorderedTwoCycleCount = 2 := by
  rw [unorderedTwoCycleCount_eq_count_cycleType, cycleType_fin4DoubleSwap]; decide

/-- On `Fin 4`, `Equiv.Perm.fin4DoubleSwap` fixes $2$ unordered pairs setwise. -/
theorem fixedPairCount_fin4DoubleSwap : fin4DoubleSwap.fixedPairCount = 2 := by
  rw [fixedPairCount_eq_unorderedTwoCycleCount_of_mem_derangements fin4DoubleSwap_mem_derangements,
    unorderedTwoCycleCount_fin4DoubleSwap]

/-- On `Fin 4`, `finRotate 4` has $0$ fixed points. -/
theorem fixedPointCount_finRotate_four : (finRotate 4).fixedPointCount = 0 :=
  mem_derangements_iff_fixedPointCount_eq_zero.mp finRotate_four_mem_derangements

/-- On `Fin 4`, `finRotate 4` has $0$ unordered $2$-cycles. -/
theorem unorderedTwoCycleCount_finRotate_four : (finRotate 4).unorderedTwoCycleCount = 0 := by
  rw [unorderedTwoCycleCount_eq_count_cycleType, cycleType_finRotate]; decide

/-- On `Fin 4`, `finRotate 4` fixes $0$ unordered pairs setwise. -/
theorem fixedPairCount_finRotate_four : (finRotate 4).fixedPairCount = 0 := by
  rw [fixedPairCount_eq_unorderedTwoCycleCount_of_mem_derangements finRotate_four_mem_derangements,
    unorderedTwoCycleCount_finRotate_four]

/-- There is $1$ permutation of `Fin 4` with $f = 4$ fixed points and $t = 0$ two-cycles. -/
theorem card_fixedTwoCycleFinset_fin4_four_zero : (fixedTwoCycleFinset (Fin 4) 4 0).card = 1 := by
  have h := card_fixedTwoCycleFinset_mul_eq_factorial (α := Fin 4) (f := 4) (t := 0) (by decide)
  rw [Fintype.card_fin] at h; norm_num [Nat.factorial] at h; exact h

/-- There are $6$ permutations of `Fin 4` with $f = 2$ fixed points and $t = 1$ two-cycle. -/
theorem card_fixedTwoCycleFinset_fin4_two_one : (fixedTwoCycleFinset (Fin 4) 2 1).card = 6 := by
  have h := card_fixedTwoCycleFinset_mul_eq_factorial (α := Fin 4) (f := 2) (t := 1) (by decide)
  rw [Fintype.card_fin] at h; norm_num [Nat.factorial] at h; omega

/-- There are $3$ permutations of `Fin 4` with $f = 0$ fixed points and $t = 2$ two-cycles. -/
theorem card_fixedTwoCycleFinset_fin4_zero_two : (fixedTwoCycleFinset (Fin 4) 0 2).card = 3 := by
  have h := card_fixedTwoCycleFinset_mul_eq_factorial (α := Fin 4) (f := 0) (t := 2) (by decide)
  rw [Fintype.card_fin] at h; norm_num [Nat.factorial] at h; omega

/-- There are $8$ permutations of `Fin 4` with $f = 1$ fixed point and $t = 0$ two-cycles (the
$3$-cycles). -/
theorem card_fixedTwoCycleFinset_fin4_one_zero :
    (fixedTwoCycleFinset (Fin 4) 1 0).card = 8 := by decide

/-- There are $6$ permutations of `Fin 4` with $f = 0$ fixed points and $t = 0$ two-cycles (the
$4$-cycles). -/
theorem card_fixedTwoCycleFinset_fin4_zero_zero :
    (fixedTwoCycleFinset (Fin 4) 0 0).card = 6 := by decide

/-- Sharpness witness on `Fin 4`: at $(f, t) = (2, 1)$ (where $f + 2 t = 4$),
`card_fixedTwoCycleFinset_mul_le_factorial` holds with equality ($6 \cdot 4 = 24 = 4!$). -/
theorem card_fixedTwoCycleFinset_mul_eq_factorial_fin4_two_one :
    (fixedTwoCycleFinset (Fin 4) 2 1).card * (Nat.factorial 2 * 2 ^ 1 * Nat.factorial 1) =
      (Fintype.card (Fin 4)).factorial := card_fixedTwoCycleFinset_mul_eq_factorial (by decide)

/-- Strictness witness on `Fin 4`: at $(f, t) = (1, 0)$ ($3$-cycles, $f + 2 t = 1 < 4$),
`card_fixedTwoCycleFinset_mul_le_factorial` is strict ($8 < 24$). -/
theorem card_fixedTwoCycleFinset_mul_lt_factorial_fin4_one_zero :
    (fixedTwoCycleFinset (Fin 4) 1 0).card * (Nat.factorial 1 * 2 ^ 0 * Nat.factorial 0) <
      (Fintype.card (Fin 4)).factorial := by
  rw [card_fixedTwoCycleFinset_fin4_one_zero, Fintype.card_fin]; decide

/-- Strictness witness on `Fin 4`: at $(f, t) = (0, 0)$ ($4$-cycles, $f + 2 t = 0 < 4$),
`card_fixedTwoCycleFinset_mul_le_factorial` is strict ($6 < 24$). -/
theorem card_fixedTwoCycleFinset_mul_lt_factorial_fin4_zero_zero :
    (fixedTwoCycleFinset (Fin 4) 0 0).card * (Nat.factorial 0 * 2 ^ 0 * Nat.factorial 0) <
      (Fintype.card (Fin 4)).factorial := by
  rw [card_fixedTwoCycleFinset_fin4_zero_zero, Fintype.card_fin]; decide

end Fin4

end Equiv.Perm
