module

public import PaperLib.NumberTheory.BracketingCover.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Alternating Box Differences, Vitali Variation, and Hardy--Krause Variation

Foundational theory of multidimensional alternating box differences $\Delta(f; a, b)$, coordinate
face restrictions, tensor partitions of $[0, 1]^\iota$, Vitali variation $V^{(\iota)}(f)$, and
Hardy--Krause variation $V_{\mathrm{HK}}(f)$ on the unit cube $[0, 1]^\iota$, proved under
standard Lean axioms.

## Main declarations

* `NumberTheory.Discrepancy.alternatingDiff`, `NumberTheory.Discrepancy.faceRestrict`:
  multidimensional alternating box differences $\Delta(f; a, b)$ over an arbitrary finite index
  type `ι`, coordinatewise splitting and subgrid telescoping, product factorization, face
  restrictions to coordinate subsets, and face expansions relative to the top corner $1$.
* `NumberTheory.Discrepancy.UnitGrid`, `NumberTheory.Discrepancy.gridLo`,
  `NumberTheory.Discrepancy.gridHi`, `NumberTheory.Discrepancy.gridMesh`,
  `NumberTheory.Discrepancy.gridVariation`:
  strictly increasing finite partitions of $[0, 1]$, tensor-grid cells and mesh, and grid
  variation sums.
* `NumberTheory.Discrepancy.vitaliVariation`, `NumberTheory.Discrepancy.hardyKrauseVariation`:
  `ℝ≥0∞`-valued Vitali variation and Hardy--Krause variation, subbox additivity bound, uniform
  oscillation bound $|f(x) - f(1)| \le V_{\mathrm{HK}}(f)$, equivalence with Mathlib's
  `eVariationOn` on $[0, 1]$ in dimension $1$, and exact evaluation on $\prod_i x_i$.

## References

* Jasmin Fiedler, Michael Gnewuch, Christian Weiß, *New Bounds for the Extreme and the Star
  Discrepancy of Double-Infinite Matrices*, arXiv:2305.04686 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Set
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Alternating Box Differences and Face Restrictions -/

section AlternatingDiff

private def alternatingDiffOn {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s \ t).card * f (fun i ↦ if i ∈ t then b i else a i)

private lemma alternatingDiffOn_empty {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) : alternatingDiffOn ∅ f a b = f a := by
  simp [alternatingDiffOn]

private lemma alternatingDiffOn_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∉ s) (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    alternatingDiffOn (insert i₀ s) f a b =
      alternatingDiffOn s (fun x ↦ f (Function.update x i₀ (b i₀))) a b -
        alternatingDiffOn s (fun x ↦ f (Function.update x i₀ (a i₀))) a b := by
  have hdisj : Disjoint s.powerset (s.powerset.image (insert i₀)) :=
    Finset.disjoint_left.mpr fun t ht himg ↦ by
      rcases Finset.mem_image.mp himg with ⟨t', _, rfl⟩
      exact hi₀ (Finset.mem_powerset.mp ht (Finset.mem_insert_self i₀ t'))
  have hinj : Set.InjOn (insert i₀) (s.powerset : Set (Finset ι)) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have h1 : i₀ ∉ t₁ := fun hi ↦ hi₀ (Finset.mem_powerset.mp ht₁ hi)
    have h2 : i₀ ∉ t₂ := fun hi ↦ hi₀ (Finset.mem_powerset.mp ht₂ hi)
    rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h]
  simp only [alternatingDiffOn, Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image hinj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  conv_lhs => rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hi₀t : i₀ ∉ t := fun hi ↦ hi₀ (Finset.mem_powerset.mp ht hi)
    have hsdiff : insert i₀ s \ insert i₀ t = s \ t := by
      ext i; by_cases hi : i = i₀ <;> simp [hi, hi₀, hi₀t]
    have hpt : (fun i ↦ if i ∈ insert i₀ t then b i else a i) =
        Function.update (fun i ↦ if i ∈ t then b i else a i) i₀ (b i₀) := by
      ext i; by_cases hi : i = i₀ <;> simp [hi]
    rw [hsdiff, hpt]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hi₀t : i₀ ∉ t := fun hi ↦ hi₀ (Finset.mem_powerset.mp ht hi)
    have hsdiff : insert i₀ s \ t = insert i₀ (s \ t) := by
      ext i; by_cases hi : i = i₀ <;> simp [hi, hi₀t]
    have hcard : (insert i₀ s \ t).card = (s \ t).card + 1 := by
      rw [hsdiff, Finset.card_insert_of_notMem (by simp [hi₀])]
    have hpt : (fun i ↦ if i ∈ t then b i else a i) =
        Function.update (fun i ↦ if i ∈ t then b i else a i) i₀ (a i₀) := by
      ext i; by_cases hi : i = i₀ <;> simp [hi, hi₀t]
    rw [hcard, pow_succ, ← hpt]; ring

private lemma alternatingDiffOn_congr_fun {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : (ι → ℝ) → ℝ} {a b : ι → ℝ}
    (h : ∀ t ⊆ s, f (fun i ↦ if i ∈ t then b i else a i) =
      g (fun i ↦ if i ∈ t then b i else a i)) :
    alternatingDiffOn s f a b = alternatingDiffOn s g a b :=
  Finset.sum_congr rfl fun t ht ↦ by rw [h t (Finset.mem_powerset.mp ht)]

private lemma alternatingDiffOn_union {ι : Type*} [DecidableEq ι] {u w : Finset ι}
    (hd : Disjoint u w) (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    alternatingDiffOn (u ∪ w) f a b =
      alternatingDiffOn w
        (fun y ↦ alternatingDiffOn u (fun x ↦ f (fun i ↦ if i ∈ u then x i else y i)) a b)
        a b := by
  induction w using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.union_empty, alternatingDiffOn_empty]
    refine alternatingDiffOn_congr_fun fun t ht ↦ ?_
    congr 1; ext i; by_cases hiu : i ∈ u
    · simp [hiu]
    · have hit : i ∉ t := fun h ↦ hiu (ht h)
      simp [hiu, hit]
  | insert i₀ w hi₀ ih =>
    have hi₀u : i₀ ∉ u := Finset.disjoint_right.mp hd (Finset.mem_insert_self i₀ w)
    have hdw : Disjoint u w := Disjoint.mono_right (Finset.subset_insert i₀ w) hd
    rw [Finset.union_insert, alternatingDiffOn_insert (by simp [hi₀u, hi₀]),
      ih hdw, ih hdw, alternatingDiffOn_insert hi₀]
    congr 1 <;> refine alternatingDiffOn_congr_fun fun t _ ↦
      alternatingDiffOn_congr_fun fun t' _ ↦ by
        congr 1; ext i; by_cases hi : i = i₀ <;> simp [hi, hi₀u]

private lemma sum_alternatingDiffOn_powerset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    ∑ u ∈ s.powerset, alternatingDiffOn u f a b = f (fun i ↦ if i ∈ s then b i else a i) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [alternatingDiffOn_empty]
  | insert i₀ s hi₀ ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert i₀)) :=
      Finset.disjoint_left.mpr fun t ht himg ↦ by
        rcases Finset.mem_image.mp himg with ⟨t', _, rfl⟩
        exact hi₀ (Finset.mem_powerset.mp ht (Finset.mem_insert_self i₀ t'))
    have hinj : Set.InjOn (insert i₀) (s.powerset : Set (Finset ι)) := fun t₁ ht₁ t₂ ht₂ h ↦ by
      have h1 : i₀ ∉ t₁ := fun hi ↦ hi₀ (Finset.mem_powerset.mp ht₁ hi)
      have h2 : i₀ ∉ t₂ := fun hi ↦ hi₀ (Finset.mem_powerset.mp ht₂ hi)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hstep : ∑ u ∈ s.powerset, alternatingDiffOn (insert i₀ u) f a b =
        (∑ u ∈ s.powerset, alternatingDiffOn u (fun x ↦ f (Function.update x i₀ (b i₀))) a b) -
          ∑ u ∈ s.powerset, alternatingDiffOn u f a b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hi₀u : i₀ ∉ u := fun hi ↦ hi₀ (Finset.mem_powerset.mp hu hi)
      rw [alternatingDiffOn_insert hi₀u]
      congr 1
      refine alternatingDiffOn_congr_fun fun t ht ↦ ?_
      have hi₀t : i₀ ∉ t := fun hi ↦ hi₀u (ht hi)
      congr 1; ext i; by_cases hi : i = i₀ <;> simp [hi, hi₀t]
    rw [hstep, add_sub_cancel, ih]
    congr 1; ext i; by_cases hi : i = i₀ <;> simp [hi]

/-- Alternating box difference
$\Delta(f; a, b) = \sum_{s \subseteq \iota} (-1)^{|\iota \setminus s|}
f(i \mapsto b_i \text{ if } i \in s \text{ else } a_i)$
over an arbitrary finite index type `ι`. -/
def alternatingDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) : ℝ :=
  alternatingDiffOn Finset.univ f a b

theorem alternatingDiff_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    alternatingDiff f a b =
      ∑ s : Finset ι,
        (-1 : ℝ) ^ (Finset.univ \ s).card * f (fun i ↦ if i ∈ s then b i else a i) := by
  rw [alternatingDiff, alternatingDiffOn, Finset.powerset_univ]

/-- When the index type `ι` is empty, `alternatingDiff f a b` evaluates `f` at `a`. -/
theorem alternatingDiff_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) : alternatingDiff f a b = f a := by
  rw [alternatingDiff, Finset.univ_eq_empty, alternatingDiffOn_empty]

/-- In dimension $0$, `alternatingDiff f a b = f 0`. -/
@[simp, grind =] theorem alternatingDiff_zero (f : (Fin 0 → ℝ) → ℝ) (a b : Fin 0 → ℝ) :
    alternatingDiff f a b = f 0 := by
  rw [alternatingDiff_of_isEmpty]; congr 1; ext i; exact Fin.elim0 i

/-- In dimension $1$, `alternatingDiff f a b = f b - f a`. -/
@[simp, grind =] theorem alternatingDiff_one (f : (Fin 1 → ℝ) → ℝ) (a b : Fin 1 → ℝ) :
    alternatingDiff f a b = f b - f a := by
  have huniv : (Finset.univ : Finset (Fin 1)) = insert 0 ∅ := rfl
  rw [alternatingDiff, huniv, alternatingDiffOn_insert (Finset.notMem_empty 0),
    alternatingDiffOn_empty, alternatingDiffOn_empty]
  congr 2 <;> (ext i; fin_cases i; simp)

/-- Reindexing coordinates along an equivalence `e : ι' ≃ ι` preserves `alternatingDiff`. -/
theorem alternatingDiff_comp_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    alternatingDiff (fun x : ι' → ℝ ↦ f (x ∘ e.symm)) (a ∘ e) (b ∘ e) =
      alternatingDiff f a b := by
  rw [alternatingDiff_def, alternatingDiff_def]
  let eF : Finset ι' ≃ Finset ι :=
    { toFun := fun s ↦ s.map e.toEmbedding
      invFun := fun s ↦ s.map e.symm.toEmbedding
      left_inv := fun s ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  refine Fintype.sum_equiv eF _ _ fun s ↦ ?_
  have hmem : ∀ (s : Finset ι') (i : ι), i ∈ eF s ↔ e.symm i ∈ s := fun s i ↦ by
    simp [eF]
  have hcard : (Finset.univ \ s).card = (Finset.univ \ eF s).card := by
    rw [← Finset.card_map e.toEmbedding]
    congr 1; ext i; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, hmem]
    exact ⟨fun ⟨j, hj, hje⟩ ↦ by rwa [← hje, e.symm_apply_apply],
      fun hi ↦ ⟨e.symm i, hi, e.apply_symm_apply i⟩⟩
  rw [hcard]; congr 2; ext i
  simp only [Function.comp_def, hmem]
  by_cases h : e.symm i ∈ s <;> simp [h]

/-- `alternatingDiff` is additive in `f`. -/
theorem alternatingDiff_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    alternatingDiff (fun x ↦ f x + g x) a b = alternatingDiff f a b + alternatingDiff g a b := by
  simp only [alternatingDiff_def, mul_add, Finset.sum_add_distrib]

/-- `alternatingDiff` respects scalar multiplication in `f`. -/
theorem alternatingDiff_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    alternatingDiff (fun x ↦ c * f x) a b = c * alternatingDiff f a b := by
  simp only [alternatingDiff_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `alternatingDiff` of the zero function is `0`. -/
@[simp, grind =] theorem alternatingDiff_zero_fun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) : alternatingDiff (0 : (ι → ℝ) → ℝ) a b = 0 := by
  simp [alternatingDiff_def]

/-- `alternatingDiff` depends only on the values of `f` on box corners. -/
theorem alternatingDiff_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} {a b : ι → ℝ}
    (h : ∀ x : ι → ℝ, (∀ i, x i = a i ∨ x i = b i) → f x = g x) :
    alternatingDiff f a b = alternatingDiff g a b :=
  alternatingDiffOn_congr_fun fun _ _ ↦ h _ fun i ↦ by split_ifs <;> simp

/-- For a separable product $f(x) = \prod_{i \in \iota} g_i(x_i)$, the alternating difference
factors as $\Delta(f; a, b) = \prod_{i \in \iota} (g_i(b_i) - g_i(a_i))$. -/
theorem alternatingDiff_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ → ℝ) (a b : ι → ℝ) :
    alternatingDiff (fun x ↦ ∏ i : ι, g i (x i)) a b = ∏ i : ι, (g i (b i) - g i (a i)) := by
  have hmain : ∀ s : Finset ι,
      alternatingDiffOn s (fun x ↦ ∏ i ∈ s, g i (x i)) a b =
        ∏ i ∈ s, (g i (b i) - g i (a i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [alternatingDiffOn_empty]
    | insert i₀ s hi₀ ih =>
      rw [alternatingDiffOn_insert hi₀, Finset.prod_insert hi₀]
      have h1 : ∀ c : ℝ,
          alternatingDiffOn s (fun x ↦ ∏ i ∈ insert i₀ s, g i (Function.update x i₀ c i)) a b =
          g i₀ c * alternatingDiffOn s (fun x ↦ ∏ i ∈ s, g i (x i)) a b := fun c ↦ by
        rw [show g i₀ c * alternatingDiffOn s (fun x ↦ ∏ i ∈ s, g i (x i)) a b =
            alternatingDiffOn s (fun x ↦ g i₀ c * ∏ i ∈ s, g i (x i)) a b by
          simp only [alternatingDiffOn, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        refine alternatingDiffOn_congr_fun fun t _ ↦ ?_
        rw [Finset.prod_insert hi₀, Function.update_self]
        congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hi₀)]
      rw [h1 (b i₀), h1 (a i₀), ih]; ring
  exact hmain Finset.univ

/-- Swapping `a` and `b` multiplies `alternatingDiff` by $(-1)^{|\iota|}$. -/
theorem alternatingDiff_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    alternatingDiff f b a = (-1 : ℝ) ^ Fintype.card ι * alternatingDiff f a b := by
  rw [alternatingDiff_def, alternatingDiff_def, Finset.mul_sum]
  let inv : Finset ι ≃ Finset ι :=
    { toFun := fun s ↦ Finset.univ \ s
      invFun := fun s ↦ Finset.univ \ s
      left_inv := fun s ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  rw [← inv.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpt : (fun i ↦ if i ∈ Finset.univ \ s then a i else b i) =
      fun i ↦ if i ∈ s then b i else a i := by
    ext i; by_cases hi : i ∈ s <;> simp [hi]
  have hcard : (Finset.univ \ (Finset.univ \ s)).card + (Finset.univ \ s).card =
      Fintype.card ι := by
    rw [show Finset.univ \ (Finset.univ \ s) = s by ext i; simp, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  have hpow : (-1 : ℝ) ^ (Finset.univ \ (Finset.univ \ s)).card =
      (-1 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ (Finset.univ \ s).card := by
    rw [← pow_add, ← hcard, add_assoc, ← two_mul, pow_add, pow_mul]; norm_num
  simp only [inv, Equiv.coe_fn_mk, hpt, hpow, mul_assoc]

private lemma alternatingDiffOn_peel {ι : Type*} [DecidableEq ι] {s : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ s) (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    alternatingDiffOn s f a b =
      alternatingDiffOn (s.erase i₀) (fun x ↦ f (Function.update x i₀ (b i₀))) a b -
        alternatingDiffOn (s.erase i₀) (fun x ↦ f (Function.update x i₀ (a i₀))) a b := by
  conv_lhs => rw [← Finset.insert_erase hi₀]
  exact alternatingDiffOn_insert (Finset.notMem_erase i₀ s) f a b

/-- If $a_{i_0} = b_{i_0}$ for some coordinate $i_0$, then `alternatingDiff f a b = 0`. -/
theorem alternatingDiff_eq_zero_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) {a b : ι → ℝ} {i₀ : ι} (h : a i₀ = b i₀) :
    alternatingDiff f a b = 0 := by
  rw [alternatingDiff, alternatingDiffOn_peel (Finset.mem_univ i₀), h, sub_self]

/-- If `f` does not depend on coordinate $i_0$, then `alternatingDiff f a b = 0`. -/
theorem alternatingDiff_eq_zero_of_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {i₀ : ι}
    (h : ∀ x y : ι → ℝ, (∀ i, i ≠ i₀ → x i = y i) → f x = f y) (a b : ι → ℝ) :
    alternatingDiff f a b = 0 := by
  rw [alternatingDiff, alternatingDiffOn_peel (Finset.mem_univ i₀)]
  have heq : (fun x ↦ f (Function.update x i₀ (b i₀))) =
      fun x ↦ f (Function.update x i₀ (a i₀)) := by
    ext x; exact h _ _ fun i hi ↦ by simp [Function.update_of_ne hi]
  rw [heq, sub_self]

/-- For a nonempty index type, the alternating difference of any constant function is `0`. -/
@[simp] theorem alternatingDiff_const {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : ℝ) (a b : ι → ℝ) : alternatingDiff (fun _ ↦ c) a b = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact alternatingDiff_eq_zero_of_indep (i₀ := i₀) (fun _ _ _ ↦ rfl) a b

/-- Splitting coordinate $i_0$ at an arbitrary value $c \in \mathbb{R}$ splits
`alternatingDiff` additively. -/
theorem alternatingDiff_split_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) (i₀ : ι) (c : ℝ) :
    alternatingDiff f a b =
      alternatingDiff f a (Function.update b i₀ c) +
        alternatingDiff f (Function.update a i₀ c) b := by
  simp only [alternatingDiff, alternatingDiffOn_peel (Finset.mem_univ i₀), Function.update_self]
  have h1 : ∀ t : ℝ,
      alternatingDiffOn (Finset.univ.erase i₀) (fun x ↦ f (Function.update x i₀ t)) a
        (Function.update b i₀ c) =
      alternatingDiffOn (Finset.univ.erase i₀) (fun x ↦ f (Function.update x i₀ t)) a b :=
    fun t ↦ Finset.sum_congr rfl fun s _ ↦ congrArg _ (congrArg f <| by
      ext i; by_cases hi : i = i₀
      · subst hi; simp
      · simp [Function.update_of_ne hi])
  have h2 : ∀ t : ℝ,
      alternatingDiffOn (Finset.univ.erase i₀) (fun x ↦ f (Function.update x i₀ t))
        (Function.update a i₀ c) b =
      alternatingDiffOn (Finset.univ.erase i₀) (fun x ↦ f (Function.update x i₀ t)) a b :=
    fun t ↦ Finset.sum_congr rfl fun s _ ↦ congrArg _ (congrArg f <| by
      ext i; by_cases hi : i = i₀
      · subst hi; simp
      · simp [Function.update_of_ne hi])
  simp_rw [h1, h2]; ring

private lemma alternatingDiff_split_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) (i₀ : ι) :
    ∀ (m : ℕ) (q : Fin (m + 1) → ℝ), q 0 = a i₀ → q (Fin.last m) = b i₀ →
      alternatingDiff f a b =
        ∑ k : Fin m,
          alternatingDiff f (Function.update a i₀ (q k.castSucc))
            (Function.update b i₀ (q k.succ)) := by
  intro m
  induction m generalizing b with
  | zero =>
    intro q h0 h1
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact alternatingDiff_eq_zero_of_eq f (h0.symm.trans h1)
  | succ m ih =>
    intro q h0 h1
    let c : ℝ := q (Fin.last m).castSucc
    rw [alternatingDiff_split_coord f a b i₀ c, Fin.sum_univ_castSucc]
    congr 1
    · have ih' := ih (Function.update b i₀ c) (fun j ↦ q j.castSucc)
        (by simpa using h0) (by simp [c])
      rw [ih']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Function.update_idem, Fin.castSucc_succ]
    · have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [hlast, h1, Function.update_eq_self]

/-- Multidimensional telescoping of `alternatingDiff` over an arbitrary coordinatewise subgrid
connecting `a` to `b`. -/
theorem alternatingDiff_eq_sum_subgrid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) (m : ι → ℕ)
    (p : ∀ i : ι, Fin (m i + 1) → ℝ)
    (h0 : ∀ i, p i 0 = a i) (h1 : ∀ i, p i (Fin.last (m i)) = b i) :
    alternatingDiff f a b =
      ∑ cell : ∀ i : ι, Fin (m i),
        alternatingDiff f (fun i ↦ p i (cell i).castSucc) (fun i ↦ p i (cell i).succ) := by
  have hmain : ∀ (s : Finset ι) (a' b' : ι → ℝ),
      (∀ i ∈ s, p i 0 = a' i ∧ p i (Fin.last (m i)) = b' i) →
      alternatingDiff f a' b' =
        ∑ cell : (i : s) → Fin (m i.val),
          alternatingDiff f
            (fun i ↦ if h : i ∈ s then p i (cell ⟨i, h⟩).castSucc else a' i)
            (fun i ↦ if h : i ∈ s then p i (cell ⟨i, h⟩).succ else b' i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro a' b' _
      have : Unique ((i : (∅ : Finset ι)) → Fin (m i.val)) :=
        ⟨⟨fun i ↦ (Finset.notMem_empty i.val i.property).elim⟩,
          fun x ↦ by ext i; exact (Finset.notMem_empty i.val i.property).elim⟩
      rw [Fintype.sum_unique]; simp
    · intro i₀ s hi₀ ih a' b' hend
      have hi₀_end := hend i₀ (Finset.mem_insert_self i₀ s)
      rw [alternatingDiff_split_chain f a' b' i₀ (m i₀) (p i₀) hi₀_end.1 hi₀_end.2]
      have step : ∀ k : Fin (m i₀),
          alternatingDiff f (Function.update a' i₀ (p i₀ k.castSucc))
            (Function.update b' i₀ (p i₀ k.succ)) =
          ∑ cell : (i : s) → Fin (m i.val),
            alternatingDiff f
              (fun i ↦ if h : i ∈ s then p i (cell ⟨i, h⟩).castSucc
                else Function.update a' i₀ (p i₀ k.castSucc) i)
              (fun i ↦ if h : i ∈ s then p i (cell ⟨i, h⟩).succ
                else Function.update b' i₀ (p i₀ k.succ) i) := fun k ↦
        ih _ _ fun i hi ↦ by
          have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
          simpa [Function.update_of_ne hne] using hend i (Finset.mem_insert_of_mem hi)
      simp_rw [step]
      rw [← Fintype.sum_prod_type']
      let e : Fin (m i₀) × ((i : s) → Fin (m i.val)) ≃
          ((i : (insert i₀ s : Finset ι)) → Fin (m i.val)) :=
        { toFun := fun ⟨k, c⟩ ⟨i, hi⟩ ↦
            if h : i = i₀ then h ▸ k else c ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
          invFun := fun c ↦
            (c ⟨i₀, Finset.mem_insert_self i₀ s⟩, fun ⟨i, hi⟩ ↦ c ⟨i, Finset.mem_insert_of_mem hi⟩)
          left_inv := fun ⟨k, c⟩ ↦ by
            ext
            · simp
            · rename_i i
              have hne : i.val ≠ i₀ := fun heq ↦ hi₀ (heq ▸ i.property)
              simp only [hne, ↓reduceDIte]
          right_inv := fun c ↦ by
            ext ⟨i, hi⟩
            by_cases h : i = i₀
            · subst h; simp
            · simp [h] }
      refine Fintype.sum_equiv e _ _ fun ⟨k, c⟩ ↦ ?_
      congr 1 <;> (ext i; by_cases h1 : i = i₀)
      · subst h1; simp [e, hi₀]
      · by_cases h2 : i ∈ s <;> simp [e, h1, h2]
      · subst h1; simp [e, hi₀]
      · by_cases h2 : i ∈ s <;> simp [e, h1, h2]
  rw [hmain Finset.univ a b fun i _ ↦ ⟨h0 i, h1 i⟩]
  let e : ((i : (Finset.univ : Finset ι)) → Fin (m i.val)) ≃ (∀ i : ι, Fin (m i)) :=
    { toFun := fun c i ↦ c ⟨i, Finset.mem_univ i⟩
      invFun := fun c i ↦ c i.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun c ↦ ?_
  simp [e]

private def faceSlice {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι)
    (c : ι → ℝ) : (u → ℝ) → ℝ :=
  fun y ↦ f (fun i ↦ if h : i ∈ u then y ⟨i, h⟩ else c i)

/-- Restriction of $f \colon \mathbb{R}^\iota \to \mathbb{R}$ to the coordinate face indexed by
$u \subseteq \iota$, setting all coordinates outside $u$ to $1$. -/
def faceRestrict {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι) :
    (u → ℝ) → ℝ :=
  faceSlice f u 1

theorem faceRestrict_def {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι) :
    faceRestrict f u = fun y ↦ f (fun i ↦ if h : i ∈ u then y ⟨i, h⟩ else 1) := by
  rfl

@[simp, grind =] theorem faceRestrict_apply {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (u : Finset ι) (y : u → ℝ) :
    faceRestrict f u y = f (fun i ↦ if h : i ∈ u then y ⟨i, h⟩ else 1) := by
  rfl

private lemma alternatingDiff_faceSlice_eq_on {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (u : Finset ι) (a b : ι → ℝ) :
    alternatingDiff (faceSlice f u a) (fun i : u ↦ a i.val) (fun i : u ↦ b i.val) =
      alternatingDiffOn u f a b := by
  rw [alternatingDiff_def, alternatingDiffOn]
  let e : Finset u ≃ {t : Finset ι // t ∈ u.powerset} :=
    { toFun := fun s ↦ ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩,
        Finset.mem_powerset.mpr fun i hi ↦ by
          rcases Finset.mem_map.mp hi with ⟨⟨j, hj⟩, _, rfl⟩; exact hj⟩
      invFun := fun ⟨t, _⟩ ↦ Finset.univ.filter fun i : u ↦ i.val ∈ t
      left_inv := fun s ↦ by ext ⟨i, hi⟩; simp
      right_inv := fun ⟨t, ht⟩ ↦ by
        ext i; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨j, _, hj, hji⟩ ↦ hji ▸ hj,
          fun hi ↦ ⟨i, Finset.mem_powerset.mp ht hi, hi, rfl⟩⟩ }
  rw [← Finset.sum_coe_sort u.powerset]
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  have hmem : ∀ (s : Finset u) (i : ι), i ∈ (e s).val ↔ ∃ h : i ∈ u, ⟨i, h⟩ ∈ s := fun s i ↦ by
    simp [e]
  have hcard : (Finset.univ \ s).card = (u \ (e s).val).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext i
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, hmem]
    exact ⟨fun ⟨j, hj, hjn, hji⟩ ↦ ⟨hji ▸ hj, fun ⟨_, hk⟩ ↦ hjn (by subst hji; exact hk)⟩,
      fun ⟨hiu, hin⟩ ↦ ⟨i, hiu, fun h ↦ hin ⟨hiu, h⟩, rfl⟩⟩
  rw [hcard]; congr 1; dsimp only [faceSlice]; congr 1; ext i
  by_cases hiu : i ∈ u
  · by_cases his : ⟨i, hiu⟩ ∈ s <;> simp [hiu, his, hmem]
  · simp [hiu, hmem]

private lemma sub_eq_sum_nonempty_alternatingDiff_faceSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    f b - f a =
      ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        alternatingDiff (faceSlice f u a) (fun i : u ↦ a i.val) (fun i : u ↦ b i.val) := by
  have h := sum_alternatingDiffOn_powerset (Finset.univ : Finset ι) f a b
  simp only [Finset.powerset_univ, Finset.mem_univ, ↓reduceIte] at h
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Finset ι ↦ u.Nonempty)] at h
  have hemp : (Finset.univ : Finset (Finset ι)).filter (fun u ↦ ¬ u.Nonempty) = {∅} := by
    ext u; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hemp, Finset.sum_singleton, alternatingDiffOn_empty] at h
  simp_rw [alternatingDiff_faceSlice_eq_on]
  linarith

/-- Backward face expansion relative to the top corner $1 \in \mathbb{R}^\iota$:
$f(a) = f(1) + \sum_{\emptyset \ne u \subseteq \iota} (-1)^{|u|}
\Delta(\mathrm{faceRestrict}\,f\,u; a|_u, 1|_u)$. -/
theorem eq_one_add_sum_alternatingDiff_faceRestrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a : ι → ℝ) :
    f a = f 1 +
      ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        (-1 : ℝ) ^ u.card *
          alternatingDiff (faceRestrict f u) (fun i : u ↦ a i.val) (fun _ : u ↦ 1) := by
  have h := sub_eq_sum_nonempty_alternatingDiff_faceSlice f 1 a
  have hswap : ∀ u : Finset ι,
      alternatingDiff (faceRestrict f u) (fun _ : u ↦ 1) (fun i : u ↦ a i.val) =
        (-1 : ℝ) ^ u.card *
          alternatingDiff (faceRestrict f u) (fun i : u ↦ a i.val) (fun _ : u ↦ 1) := fun u ↦ by
    simpa [Fintype.card_coe] using
      alternatingDiff_swap (faceRestrict f u) (fun i : u ↦ a i.val) (fun _ : u ↦ 1)
  change f a - f 1 = ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
    alternatingDiff (faceRestrict f u) (fun _ : u ↦ 1) (fun i : u ↦ a i.val) at h
  simp_rw [hswap] at h
  linarith

private lemma alternatingDiff_faceSlice_eq_sum_faceRestrict {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι) (a z : ι → ℝ) :
    alternatingDiff (faceSlice f u a) (fun i : u ↦ a i.val) (fun i : u ↦ z i.val) =
      ∑ w ∈ (Finset.univ \ u).powerset,
        (-1 : ℝ) ^ w.card *
          alternatingDiff (faceRestrict f (u ∪ w))
            (fun i : (u ∪ w : Finset ι) ↦ a i.val)
            (fun i : (u ∪ w : Finset ι) ↦ if i.val ∈ u then z i.val else 1) := by
  rw [alternatingDiff_faceSlice_eq_on]
  let g : (ι → ℝ) → ℝ := fun y ↦
    alternatingDiffOn u (fun x ↦ f (fun i ↦ if i ∈ u then x i else y i)) a z
  have hga : alternatingDiffOn u f a z =
      g (fun i ↦ if i ∈ Finset.univ \ u then a i else (1 : ι → ℝ) i) := by
    dsimp only [g]; refine alternatingDiffOn_congr_fun fun t ht ↦ ?_
    congr 1; ext i; by_cases hiu : i ∈ u
    · simp [hiu]
    · have hit : i ∉ t := fun h ↦ hiu (ht h)
      simp [hiu, hit]
  rw [hga, ← sum_alternatingDiffOn_powerset (Finset.univ \ u) g 1 a]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hdisj : Disjoint u w :=
    Disjoint.mono_right (Finset.mem_powerset.mp hw) Finset.disjoint_sdiff
  have hswap : alternatingDiffOn w g 1 a = (-1 : ℝ) ^ w.card *
      alternatingDiffOn w (fun y ↦ g (fun i ↦ if i ∈ w then y i else 1)) a 1 := by
    have h1 : alternatingDiffOn w g 1 a =
        alternatingDiff (faceSlice g w 1) (fun i : w ↦ (1 : ι → ℝ) i.val) (fun i : w ↦ a i.val) :=
      (alternatingDiff_faceSlice_eq_on g w 1 a).symm
    rw [h1, alternatingDiff_swap]
    have h2 : alternatingDiff (faceSlice g w 1) (fun i : w ↦ a i.val) (fun i : w ↦ (1 : ι →
        ℝ) i.val) =
        alternatingDiffOn w (fun y ↦ g (fun i ↦ if i ∈ w then y i else 1)) a 1 := by
      have hfs : faceSlice g w 1 =
          faceSlice (fun y ↦ g (fun i ↦ if i ∈ w then y i else 1)) w a := by
        ext y; simp only [faceSlice]; congr 1; ext i; by_cases hi : i ∈ w <;> simp [hi]
      rw [hfs]; exact alternatingDiff_faceSlice_eq_on _ w a 1
    simpa [Fintype.card_coe] using congrArg ((-1 : ℝ) ^ w.card * ·) h2
  rw [hswap]; congr 1
  let b' : ι → ℝ := fun i ↦ if i ∈ u then z i else 1
  have hface : alternatingDiff (faceRestrict f (u ∪ w))
      (fun i : (u ∪ w : Finset ι) ↦ a i.val) (fun i : (u ∪ w : Finset ι) ↦ b' i.val) =
      alternatingDiffOn (u ∪ w) (fun x ↦ f (fun i ↦ if i ∈ u ∪ w then x i else 1)) a b' := by
    have hfs : faceRestrict f (u ∪ w) =
        faceSlice (fun x ↦ f (fun i ↦ if i ∈ u ∪ w then x i else 1)) (u ∪ w) a := by
      ext y; simp only [faceRestrict, faceSlice]; congr 1; ext i
      by_cases hi : i ∈ u ∪ w <;> simp [hi]
    rw [hfs]; exact alternatingDiff_faceSlice_eq_on _ (u ∪ w) a b'
  rw [hface, alternatingDiffOn_union hdisj]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htu : Disjoint u t := Disjoint.mono_right (Finset.mem_powerset.mp ht) hdisj
  congr 1; dsimp only [g]
  refine Finset.sum_congr rfl fun t' _ ↦ congrArg _ (congrArg f <| by
    ext i
    by_cases hiu : i ∈ u
    · simp [hiu, b']
    · by_cases hiw : i ∈ w
      · simp [hiu, hiw, b']
      · simp [hiu, hiw])

/-- Expansion of a two-point difference $f(b) - f(a)$ in terms of alternating differences of
top-anchored coordinate face restrictions `faceRestrict f (u ∪ w)`. -/
theorem sub_eq_sum_alternatingDiff_faceRestrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    f b - f a =
      ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        ∑ w ∈ (Finset.univ \ u).powerset,
          (-1 : ℝ) ^ w.card *
            alternatingDiff (faceRestrict f (u ∪ w))
              (fun i : (u ∪ w : Finset ι) ↦ a i.val)
              (fun i : (u ∪ w : Finset ι) ↦ if i.val ∈ u then b i.val else 1) := by
  rw [sub_eq_sum_nonempty_alternatingDiff_faceSlice f a b]
  exact Finset.sum_congr rfl fun u _ ↦ alternatingDiff_faceSlice_eq_sum_faceRestrict f u a b

end AlternatingDiff

/-! ### 2. Unit Grids, Vitali Variation, and Hardy--Krause Variation -/

section Variation

/-- A strictly increasing finite partition $0 = t_0 < t_1 < \dots < t_m = 1$ ($m \ge 1$) of the
unit interval $[0, 1]$. -/
structure UnitGrid where
  /-- Number of subintervals $m \ge 1$. -/
  len : ℕ
  /-- Positivity $1 \le m$. -/
  one_le_len : 1 ≤ len
  /-- Strictly increasing grid nodes $t_0, \dots, t_m \in [0, 1]$. -/
  pts : Fin (len + 1) → ℝ
  /-- Strict monotonicity of grid nodes. -/
  strictMono : StrictMono pts
  /-- Left endpoint $t_0 = 0$. -/
  zero_eq : pts 0 = 0
  /-- Right endpoint $t_m = 1$. -/
  last_eq : pts (Fin.last len) = 1

namespace UnitGrid

/-- The coarsest partition $0 < 1$ of $[0, 1]$ with a single subinterval. -/
def unit : UnitGrid where
  len := 1
  one_le_len := le_rfl
  pts := ![0, 1]
  strictMono := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  zero_eq := rfl
  last_eq := rfl

instance instInhabitedUnitGrid : Inhabited UnitGrid := ⟨unit⟩

/-- Every grid node lies in $[0, 1]$. -/
theorem pts_mem_Icc (G : UnitGrid) (j : Fin (G.len + 1)) : G.pts j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨G.zero_eq ▸ G.strictMono.monotone (Fin.zero_le j),
   G.last_eq ▸ G.strictMono.monotone (Fin.le_last j)⟩

/-- Every subinterval $[t_k, t_{k+1}]$ has positive length. -/
theorem castSucc_lt_succ (G : UnitGrid) (k : Fin G.len) : G.pts k.castSucc < G.pts k.succ :=
  G.strictMono (Fin.castSucc_lt_succ (i := k))

/-- Every left subinterval endpoint lies in $[0, 1)$. -/
theorem castSucc_mem_Ico (G : UnitGrid) (k : Fin G.len) :
    G.pts k.castSucc ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨(G.pts_mem_Icc k.castSucc).1, G.last_eq ▸ G.strictMono (Fin.castSucc_lt_last k)⟩

/-- Every right subinterval endpoint lies in $(0, 1]$. -/
theorem succ_mem_Ioc (G : UnitGrid) (k : Fin G.len) :
    G.pts k.succ ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨G.zero_eq ▸ G.strictMono (Fin.succ_pos k), (G.pts_mem_Icc k.succ).2⟩

/-- Length of subinterval $k$ is at most $1$. -/
theorem sub_le_one (G : UnitGrid) (k : Fin G.len) : G.pts k.succ - G.pts k.castSucc ≤ 1 := by
  linarith [(G.pts_mem_Icc k.castSucc).1, (G.pts_mem_Icc k.succ).2]

/-- The subinterval lengths of a `UnitGrid` sum to $1$. -/
theorem sum_sub_eq_one (G : UnitGrid) :
    ∑ k : Fin G.len, (G.pts k.succ - G.pts k.castSucc) = 1 := by
  have htel : ∀ (m : ℕ) (p : Fin (m + 1) → ℝ),
      ∑ k : Fin m, (p k.succ - p k.castSucc) = p (Fin.last m) - p 0 := fun m ↦ by
    induction m with
    | zero => intro p; simp
    | succ m ih =>
      intro p; rw [Fin.sum_univ_castSucc]
      simp_rw [← Fin.castSucc_succ]
      rw [ih (fun j ↦ p j.castSucc)]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [hlast]; simp only [Fin.castSucc_zero]; ring
  rw [htel G.len G.pts, G.last_eq, G.zero_eq, sub_zero]

/-- Construct a `UnitGrid` whose nodes are `S ∪ {0, 1}` in strictly increasing order, for any
finite subset `S ⊆ [0, 1]`. -/
noncomputable def ofFinset (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1) : UnitGrid := by
  classical
  let T : Finset ℝ := insert 0 (insert 1 S)
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self 0 _
  have h1T : (1 : ℝ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 S)
  have h2 : 2 ≤ T.card := by
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ T := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0T
      · exact Finset.mem_singleton.mp hx' ▸ h1T
    exact (by norm_num : 2 = ({(0 : ℝ), 1} : Finset ℝ).card).trans_le (Finset.card_le_card hsub)
  have hcard : T.card = (T.card - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  let emb : Fin ((T.card - 1) + 1) ↪o ℝ := T.orderEmbOfFin hcard
  have hT_Icc : ∀ t ∈ T, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp ht' with rfl | ht''
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hS t ht''
  refine
    { len := T.card - 1
      one_le_len := by omega
      pts := emb
      strictMono := emb.strictMono
      zero_eq := ?_
      last_eq := ?_ }
  · have hmem : emb 0 ∈ T := Finset.orderEmbOfFin_mem T hcard 0
    have hle0 : (0 : ℝ) ≤ emb 0 := (hT_Icc _ hmem).1
    have h0rng : (0 : ℝ) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin T hcard]; exact h0T
    rcases h0rng with ⟨j, hj⟩
    exact le_antisymm (hj ▸ emb.monotone (Fin.zero_le j)) hle0
  · have hmem : emb (Fin.last (T.card - 1)) ∈ T := Finset.orderEmbOfFin_mem T hcard _
    have hle1 : emb (Fin.last (T.card - 1)) ≤ 1 := (hT_Icc _ hmem).2
    have h1rng : (1 : ℝ) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin T hcard]; exact h1T
    rcases h1rng with ⟨j, hj⟩
    exact le_antisymm hle1 (hj ▸ emb.monotone (Fin.le_last j))

/-- Every element of `S` appears as a node of `UnitGrid.ofFinset S hS`. -/
theorem exists_pts_ofFinset_eq {S : Finset ℝ} (hS : ∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ S) : ∃ j, (ofFinset S hS).pts j = t := by
  classical
  have hmem : t ∈ insert (0 : ℝ) (insert 1 S) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
  have hrng : t ∈ Set.range (ofFinset S hS).pts := by
    dsimp only [ofFinset]
    rw [Finset.range_orderEmbOfFin]
    exact hmem
  exact hrng

end UnitGrid

/-- Lower-left corner of a tensor-grid cell. -/
def gridLo {ι : Type*} (G : ι → UnitGrid) (cell : ∀ i : ι, Fin (G i).len) (i : ι) : ℝ :=
  (G i).pts (cell i).castSucc

theorem gridLo_def {ι : Type*} (G : ι → UnitGrid) (cell : ∀ i : ι, Fin (G i).len) :
    gridLo G cell = fun i ↦ (G i).pts (cell i).castSucc := by rfl

@[simp, grind =] theorem gridLo_apply {ι : Type*} (G : ι → UnitGrid)
    (cell : ∀ i : ι, Fin (G i).len) (i : ι) :
    gridLo G cell i = (G i).pts (cell i).castSucc := by rfl

/-- Upper-right corner of a tensor-grid cell. -/
def gridHi {ι : Type*} (G : ι → UnitGrid) (cell : ∀ i : ι, Fin (G i).len) (i : ι) : ℝ :=
  (G i).pts (cell i).succ

theorem gridHi_def {ι : Type*} (G : ι → UnitGrid) (cell : ∀ i : ι, Fin (G i).len) :
    gridHi G cell = fun i ↦ (G i).pts (cell i).succ := by rfl

@[simp, grind =] theorem gridHi_apply {ι : Type*} (G : ι → UnitGrid)
    (cell : ∀ i : ι, Fin (G i).len) (i : ι) :
    gridHi G cell i = (G i).pts (cell i).succ := by rfl

/-- Maximum subinterval length across all coordinates of a finite tensor grid (and `0` when
`ι` is empty). -/
noncomputable def gridMesh {ι : Type*} [Fintype ι] (G : ι → UnitGrid) : ℝ := by
  classical
  exact (insert (0 : ℝ) (Finset.univ.biUnion fun i : ι ↦
    Finset.univ.image fun k : Fin (G i).len ↦ (G i).pts k.succ - (G i).pts k.castSucc)).sup'
    (Finset.insert_nonempty 0 _) id

theorem gridMesh_nonneg {ι : Type*} [Fintype ι] (G : ι → UnitGrid) : 0 ≤ gridMesh G := by
  classical
  dsimp only [gridMesh]
  exact Finset.le_sup' id (Finset.mem_insert_self 0 _)

theorem sub_le_gridMesh {ι : Type*} [Fintype ι] (G : ι → UnitGrid)
    (i : ι) (k : Fin (G i).len) : (G i).pts k.succ - (G i).pts k.castSucc ≤ gridMesh G := by
  classical
  dsimp only [gridMesh]
  refine Finset.le_sup' id (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩

theorem gridMesh_le {ι : Type*} [Fintype ι] {G : ι → UnitGrid} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (i : ι) (k : Fin (G i).len), (G i).pts k.succ - (G i).pts k.castSucc ≤ r) :
    gridMesh G ≤ r := by
  classical
  dsimp only [gridMesh]
  refine Finset.sup'_le _ _ fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hr
  · rcases Finset.mem_biUnion.mp hx' with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    exact h i k

/-- Variation of `f` on a tensor grid `G : ι → UnitGrid`:
$\sum_{\text{cell}} |\Delta(f; \mathrm{gridLo}\,G\,\text{cell}, \mathrm{gridHi}\,G\,\text{cell})|$.
-/
def gridVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (G : ι → UnitGrid) : ℝ :=
  ∑ cell : ∀ i : ι, Fin (G i).len, |alternatingDiff f (gridLo G cell) (gridHi G cell)|

theorem gridVariation_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (G : ι → UnitGrid) :
    gridVariation f G =
      ∑ cell : ∀ i : ι, Fin (G i).len, |alternatingDiff f (gridLo G cell) (gridHi G cell)| := by
  rfl

theorem gridVariation_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (G : ι → UnitGrid) : 0 ≤ gridVariation f G :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Vitali variation $V^{(\iota)}(f) \in [0, \infty]$ of $f \colon \mathbb{R}^\iota \to \mathbb{R}$
on $[0, 1]^\iota$, defined as the supremum of `gridVariation f G` over all tensor grids `G`. -/
noncomputable def vitaliVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ G : ι → UnitGrid, ENNReal.ofReal (gridVariation f G)

theorem vitaliVariation_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) :
    vitaliVariation f = ⨆ G : ι → UnitGrid, ENNReal.ofReal (gridVariation f G) := by rfl

/-- Hardy--Krause variation $V_{\mathrm{HK}}(f) \in [0, \infty]$ of
$f \colon \mathbb{R}^\iota \to \mathbb{R}$ on $[0, 1]^\iota$, defined as the sum of the Vitali
variations of all nonempty coordinate face restrictions `faceRestrict f u`. -/
noncomputable def hardyKrauseVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
    vitaliVariation (faceRestrict f u)

theorem hardyKrauseVariation_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) :
    hardyKrauseVariation f =
      ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        vitaliVariation (faceRestrict f u) := by rfl

theorem ofReal_gridVariation_le_vitaliVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (G : ι → UnitGrid) :
    ENNReal.ofReal (gridVariation f G) ≤ vitaliVariation f := by
  rw [vitaliVariation_def]
  exact le_iSup (fun G : ι → UnitGrid ↦ ENNReal.ofReal (gridVariation f G)) G

theorem gridVariation_le_vitaliVariation_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : vitaliVariation f ≠ ⊤) (G : ι → UnitGrid) :
    gridVariation f G ≤ (vitaliVariation f).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hf]; exact ofReal_gridVariation_le_vitaliVariation f G

theorem vitaliVariation_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {C : ℝ} (h : ∀ G : ι → UnitGrid, gridVariation f G ≤ C) :
    vitaliVariation f ≤ ENNReal.ofReal C := by
  rw [vitaliVariation_def]; exact iSup_le fun G ↦ ENNReal.ofReal_le_ofReal (h G)

theorem gridVariation_comp_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (f : (ι → ℝ) → ℝ) (G : ι' → UnitGrid) :
    gridVariation (fun x : ι' → ℝ ↦ f (x ∘ e.symm)) G = gridVariation f (G ∘ e.symm) := by
  rw [gridVariation_def, gridVariation_def]
  let eC : (∀ j : ι', Fin (G j).len) ≃ (∀ i : ι, Fin (G (e.symm i)).len) :=
    { toFun := fun c i ↦ c (e.symm i)
      invFun := fun c j ↦ Fin.cast (by rw [e.symm_apply_apply]) (c (e j))
      left_inv := fun c ↦ by
        ext j; simp only [Fin.val_cast]
        have h := e.symm_apply_apply j; revert h; generalize e.symm (e j) = j'; rintro rfl; rfl
      right_inv := fun c ↦ by
        ext i; simp only [Fin.val_cast]
        have h := e.apply_symm_apply i; revert h; generalize e (e.symm i) = i'; rintro rfl; rfl }
  refine Fintype.sum_equiv eC _ _ fun c ↦ ?_
  have hdiff := alternatingDiff_comp_equiv e f (gridLo (G ∘ e.symm) (eC c))
    (gridHi (G ∘ e.symm) (eC c))
  rw [← hdiff]; congr 2
  · ext j; simp only [gridLo_apply, Function.comp_def, eC, Equiv.coe_fn_mk]
    have h := e.symm_apply_apply j; revert h; generalize e.symm (e j) = j'; rintro rfl; rfl
  · ext j; simp only [gridHi_apply, Function.comp_def, eC, Equiv.coe_fn_mk]
    have h := e.symm_apply_apply j; revert h; generalize e.symm (e j) = j'; rintro rfl; rfl

/-- Reindexing coordinates along an equivalence preserves `vitaliVariation`. -/
theorem vitaliVariation_comp_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (f : (ι → ℝ) → ℝ) :
    vitaliVariation (fun x : ι' → ℝ ↦ f (x ∘ e.symm)) = vitaliVariation f := by
  refine le_antisymm ?_ ?_
  · rw [vitaliVariation_def]; refine iSup_le fun G ↦ ?_
    rw [gridVariation_comp_equiv e f G]; exact ofReal_gridVariation_le_vitaliVariation f _
  · rw [vitaliVariation_def]; refine iSup_le fun G ↦ ?_
    have heq : G = (G ∘ e) ∘ e.symm := by ext i; simp
    rw [heq, ← gridVariation_comp_equiv e f (G ∘ e)]
    exact ofReal_gridVariation_le_vitaliVariation _ _

/-- Vitali variation of a constant function vanishes in positive dimension. -/
@[simp] theorem vitaliVariation_const {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : ℝ) : vitaliVariation (fun _ : ι → ℝ ↦ c) = 0 := by
  rw [vitaliVariation_def]
  refine le_antisymm (iSup_le fun G ↦ ?_) bot_le
  simp [gridVariation_def]

/-- Vitali variation of the zero function is `0`. -/
@[simp, grind =] theorem vitaliVariation_zero_fun {ι : Type*} [Fintype ι] [DecidableEq ι] :
    vitaliVariation (0 : (ι → ℝ) → ℝ) = 0 := by
  rw [vitaliVariation_def]; refine le_antisymm (iSup_le fun G ↦ ?_) bot_le
  simp [gridVariation_def]

theorem vitaliVariation_faceRestrict_le_hardyKrauseVariation {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → ℝ) → ℝ) {u : Finset ι} (hu : u.Nonempty) :
    vitaliVariation (faceRestrict f u) ≤ hardyKrauseVariation f := by
  rw [hardyKrauseVariation_def]
  exact Finset.single_le_sum (f := fun v ↦ vitaliVariation (faceRestrict f v))
    (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

theorem vitaliVariation_faceRestrict_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : hardyKrauseVariation f ≠ ⊤) {u : Finset ι} (hu : u.Nonempty) :
    vitaliVariation (faceRestrict f u) ≠ ⊤ :=
  ne_top_of_le_ne_top hf (vitaliVariation_faceRestrict_le_hardyKrauseVariation f hu)

theorem hardyKrauseVariation_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : hardyKrauseVariation f ≠ ⊤) :
    (hardyKrauseVariation f).toReal =
      ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        (vitaliVariation (faceRestrict f u)).toReal := by
  rw [hardyKrauseVariation_def, ENNReal.toReal_sum]
  intro u hu; exact vitaliVariation_faceRestrict_ne_top hf (Finset.mem_filter.mp hu).2

theorem vitaliVariation_faceRestrict_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) : vitaliVariation (faceRestrict f Finset.univ) = vitaliVariation f := by
  let e : (Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfun : faceRestrict f Finset.univ = fun x ↦ f (x ∘ e.symm) := by
    ext x; simp [faceRestrict_apply, e]; rfl
  rw [hfun]; exact vitaliVariation_comp_equiv e f

theorem vitaliVariation_le_hardyKrauseVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (f : (ι → ℝ) → ℝ) : vitaliVariation f ≤ hardyKrauseVariation f := by
  rw [← vitaliVariation_faceRestrict_univ]
  exact vitaliVariation_faceRestrict_le_hardyKrauseVariation f Finset.univ_nonempty

/-- Hardy--Krause variation of any constant function is `0`. -/
@[simp] theorem hardyKrauseVariation_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    hardyKrauseVariation (fun _ : ι → ℝ ↦ c) = 0 := by
  rw [hardyKrauseVariation_def]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have : Nonempty u := Finset.Nonempty.coe_sort (Finset.mem_filter.mp hu).2
  exact vitaliVariation_const c

/-- In dimension $0$, Hardy--Krause variation is identically `0`. -/
@[simp, grind =] theorem hardyKrauseVariation_zero (f : (Fin 0 → ℝ) → ℝ) :
    hardyKrauseVariation f = 0 := by
  rw [hardyKrauseVariation_def]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rcases (Finset.mem_filter.mp hu).2 with ⟨i, _⟩
  exact Fin.elim0 i

/-- In dimension $1$, Hardy--Krause variation coincides with Vitali variation. -/
theorem hardyKrauseVariation_fin_one (f : (Fin 1 → ℝ) → ℝ) :
    hardyKrauseVariation f = vitaliVariation f := by
  rw [hardyKrauseVariation_def]
  have hfilt : (Finset.univ : Finset (Finset (Fin 1))).filter Finset.Nonempty = {Finset.univ} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hu ↦ Finset.eq_univ_of_forall fun i ↦ ?_, fun h ↦ h ▸ Finset.univ_nonempty⟩
    rcases hu with ⟨j, hj⟩; rwa [Subsingleton.elim i j]
  rw [hfilt, Finset.sum_singleton, vitaliVariation_faceRestrict_univ]

/-- Grid variation of a separable product factors into the product of 1D grid variations. -/
theorem gridVariation_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ → ℝ) (G : ι → UnitGrid) :
    gridVariation (fun x ↦ ∏ i : ι, g i (x i)) G =
      ∏ i : ι, ∑ k : Fin (G i).len, |g i ((G i).pts k.succ) - g i ((G i).pts k.castSucc)| := by
  rw [gridVariation_def, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun cell _ ↦ ?_
  rw [alternatingDiff_prod, Finset.abs_prod]
  rfl

/-- Master subbox inequality: any finite family of subboxes aligned to a tensor grid `G` whose
grid-cell interiors do not overlap has total `|alternatingDiff|` bounded by `gridVariation f G`. -/
theorem sum_abs_alternatingDiff_subboxes_le_gridVariation {ι α : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → ℝ) → ℝ) (G : ι → UnitGrid) (s : Finset α)
    (a b : α → ι → ℝ)
    (hle : ∀ k ∈ s, ∀ i, a k i ≤ b k i)
    (hnodeA : ∀ k ∈ s, ∀ i, ∃ j, (G i).pts j = a k i)
    (hnodeB : ∀ k ∈ s, ∀ i, ∃ j, (G i).pts j = b k i)
    (hdisj : ∀ k₁ ∈ s, ∀ k₂ ∈ s, k₁ ≠ k₂ → ∀ cell : ∀ i : ι, Fin (G i).len,
      ¬ ((∀ i, a k₁ i ≤ gridLo G cell i ∧ gridHi G cell i ≤ b k₁ i) ∧
         (∀ i, a k₂ i ≤ gridLo G cell i ∧ gridHi G cell i ≤ b k₂ i))) :
    ∑ k ∈ s, |alternatingDiff f (a k) (b k)| ≤ gridVariation f G := by
  classical
  let subcells (k : α) : Finset (∀ i : ι, Fin (G i).len) :=
    Finset.univ.filter fun cell ↦ ∀ i, a k i ≤ gridLo G cell i ∧ gridHi G cell i ≤ b k i
  have hsingle : ∀ k ∈ s, |alternatingDiff f (a k) (b k)| ≤
      ∑ cell ∈ subcells k, |alternatingDiff f (gridLo G cell) (gridHi G cell)| := fun k hk ↦ by
    by_cases hlt : ∀ i, a k i < b k i
    · choose jA hjA using hnodeA k hk
      choose jB hjB using hnodeB k hk
      have hjlt : ∀ i, (jA i).val < (jB i).val := fun i ↦
        (G i).strictMono.lt_iff_lt.mp (by rw [hjA i, hjB i]; exact hlt i)
      let p : ∀ i : ι, Fin (((jB i).val - (jA i).val) + 1) → ℝ := fun i r ↦
        (G i).pts ⟨(jA i).val + r.val, by
          have := (jB i).isLt; have := r.isLt; have := hjlt i; omega⟩
      have h0 : ∀ i, p i 0 = a k i := fun i ↦ by
        rw [← hjA i]; dsimp only [p]; congr 1
      have h1 : ∀ i, p i (Fin.last ((jB i).val - (jA i).val)) = b k i := fun i ↦ by
        rw [← hjB i]; dsimp only [p]; congr 1; exact Fin.ext (Nat.add_sub_cancel' (hjlt i).le)
      rw [alternatingDiff_eq_sum_subgrid f (a k) (b k) (fun i ↦ (jB i).val - (jA i).val) p h0 h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      let emb : (∀ i : ι, Fin ((jB i).val - (jA i).val)) ↪ (∀ i : ι, Fin (G i).len) :=
        ⟨fun c i ↦ ⟨(jA i).val + (c i).val, by
            have := (jB i).isLt; have := (c i).isLt; have := hjlt i; omega⟩,
         fun c₁ c₂ heq ↦ by
          ext i; have hval := congrArg Fin.val (congrFun heq i); dsimp only at hval; omega⟩
      have hmap : ∑ c : ∀ i : ι, Fin ((jB i).val - (jA i).val),
          |alternatingDiff f (fun i ↦ p i (c i).castSucc) (fun i ↦ p i (c i).succ)| =
          ∑ cell ∈ Finset.univ.map emb, |alternatingDiff f (gridLo G cell) (gridHi G cell)| := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        congr 2
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun cell hc ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
      rcases Finset.mem_map.mp hc with ⟨c, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      constructor
      · rw [← hjA i, gridLo_apply]
        exact (G i).strictMono.monotone (by change (jA i).val ≤ (jA i).val + (c i).val; omega)
      · rw [← hjB i, gridHi_apply]
        exact (G i).strictMono.monotone (by
          change (jA i).val + (c i).val + 1 ≤ (jB i).val; have := (c i).isLt; have := hjlt i; omega)
    · push Not at hlt; rcases hlt with ⟨i₀, hi₀⟩
      rw [alternatingDiff_eq_zero_of_eq f (le_antisymm (hle k hk i₀) hi₀), abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpair : (s : Set α).PairwiseDisjoint subcells := fun k₁ hk₁ k₂ hk₂ hne ↦
    Finset.disjoint_left.mpr fun cell h₁ h₂ ↦
      hdisj k₁ hk₁ k₂ hk₂ hne cell ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
  calc ∑ k ∈ s, |alternatingDiff f (a k) (b k)|
      ≤ ∑ k ∈ s, ∑ cell ∈ subcells k, |alternatingDiff f (gridLo G cell) (gridHi G cell)| :=
        Finset.sum_le_sum hsingle
    _ = ∑ cell ∈ s.biUnion subcells, |alternatingDiff f (gridLo G cell) (gridHi G cell)| :=
        (Finset.sum_biUnion hpair).symm
    _ ≤ gridVariation f G :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _)

/-- Any single subbox $[a, b] \subseteq [0, 1]^\iota$ has $|\Delta(f; a, b)| \le V^{(\iota)}(f)$.
-/
theorem ofReal_abs_alternatingDiff_le_vitaliVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) {a b : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hab : ∀ i, a i ≤ b i) :
    ENNReal.ofReal |alternatingDiff f a b| ≤ vitaliVariation f := by
  let G : ι → UnitGrid := fun i ↦
    UnitGrid.ofFinset {a i, b i} fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ha i
      · exact Finset.mem_singleton.mp ht' ▸ hb i
  have hle := sum_abs_alternatingDiff_subboxes_le_gridVariation f G ({()} : Finset Unit)
    (fun _ ↦ a) (fun _ ↦ b) (fun _ _ ↦ hab)
    (fun _ _ i ↦ UnitGrid.exists_pts_ofFinset_eq _ (Finset.mem_insert_self _ _))
    (fun _ _ i ↦ UnitGrid.exists_pts_ofFinset_eq _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (fun _ _ _ _ hne _ _ ↦ (hne rfl).elim)
  simp only [Finset.sum_singleton] at hle
  exact (ENNReal.ofReal_le_ofReal hle).trans (ofReal_gridVariation_le_vitaliVariation f G)

/-- Uniform oscillation bound: if $V_{\mathrm{HK}}(f) < \infty$, then
$|f(x) - f(1)| \le V_{\mathrm{HK}}(f)$ for every $x \in [0, 1]^\iota$. -/
theorem abs_sub_one_le_hardyKrauseVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : hardyKrauseVariation f ≠ ⊤) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |f x - f 1| ≤ (hardyKrauseVariation f).toReal := by
  have hexp := eq_one_add_sum_alternatingDiff_faceRestrict f x
  rw [show f x - f 1 = ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
      (-1 : ℝ) ^ u.card * alternatingDiff (faceRestrict f u) (fun i : u ↦ x i.val) (fun _ : u ↦ 1)
    by linarith, hardyKrauseVariation_toReal hf]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← ENNReal.ofReal_le_iff_le_toReal
      (vitaliVariation_faceRestrict_ne_top hf (Finset.mem_filter.mp hu).2)]
  exact ofReal_abs_alternatingDiff_le_vitaliVariation (faceRestrict f u)
    (fun i ↦ hx i.val) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun i ↦ (hx i.val).2)

/-- In dimension $1$, `vitaliVariation` coincides with Mathlib's `eVariationOn` on $[0, 1]$. -/
theorem vitaliVariation_fin_one_eq_eVariationOn (g : ℝ → ℝ) :
    vitaliVariation (fun x : Fin 1 → ℝ ↦ g (x 0)) = eVariationOn g (Set.Icc (0 : ℝ) 1) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [vitaliVariation_def]; refine iSup_le fun G ↦ ?_
    let H : UnitGrid := G 0
    have hsum : gridVariation (fun x : Fin 1 → ℝ ↦ g (x 0)) G =
        ∑ k : Fin H.len, |g (H.pts k.succ) - g (H.pts k.castSucc)| := by
      rw [gridVariation_def]
      let e : (∀ i : Fin 1, Fin (G i).len) ≃ Fin H.len :=
        ⟨fun c ↦ c 0, fun k i ↦ Subsingleton.elim i 0 ▸ k,
         fun c ↦ by ext i; rw [Subsingleton.elim i 0], fun _ ↦ rfl⟩
      refine Fintype.sum_equiv e _ _ fun c ↦ ?_
      rw [alternatingDiff_one]; rfl
    have hofReal : ENNReal.ofReal (gridVariation (fun x : Fin 1 → ℝ ↦ g (x 0)) G) =
        ∑ k : Fin H.len, ENNReal.ofReal |g (H.pts k.succ) - g (H.pts k.castSucc)| := by
      rw [hsum]; exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
    rw [hofReal, eVariationOn]
    let u : ℕ → ℝ := fun k ↦ if h : k ≤ H.len then H.pts ⟨k, Nat.lt_succ_of_le h⟩ else 1
    have hu_mono : Monotone u := fun i j hij ↦ by
      dsimp only [u]; split_ifs with hi hj
      · exact H.strictMono.monotone (by exact hij)
      · exact (H.pts_mem_Icc _).2
      · omega
      · exact le_rfl
    have hu_mem : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      dsimp only [u]; split_ifs with hk
      · exact H.pts_mem_Icc _
      · exact ⟨zero_le_one, le_rfl⟩
    let p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} :=
      (H.len, ⟨u, hu_mono, hu_mem⟩)
    refine le_trans ?_ (le_iSup
      (fun q : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} ↦
        ∑ i ∈ Finset.range q.1, edist (g (q.2.val (i + 1))) (g (q.2.val i))) p)
    have hrng : ∑ k : Fin H.len, ENNReal.ofReal |g (H.pts k.succ) - g (H.pts k.castSucc)| =
        ∑ k ∈ Finset.range H.len, edist (g (u (k + 1))) (g (u k)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ edist (g (u (k + 1))) (g (u k))) H.len]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [edist_dist, Real.dist_eq]; congr 2; dsimp only [u]
      simp [k.isLt.le, Nat.succ_le_of_lt k.isLt]; rfl
    exact le_of_eq hrng
  · rw [eVariationOn]; refine iSup_le fun ⟨n, ⟨u, hu_mono, hu_mem⟩⟩ ↦ ?_
    let S : Finset ℝ := (Finset.range (n + 1)).image u
    have hS : ∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩; exact hu_mem k
    let H : UnitGrid := UnitGrid.ofFinset S hS
    have hle := sum_abs_alternatingDiff_subboxes_le_gridVariation
      (fun x : Fin 1 → ℝ ↦ g (x 0)) (fun _ ↦ H) (Finset.range n)
      (fun k _ ↦ u k) (fun k _ ↦ u (k + 1))
      (fun k _ _ ↦ hu_mono (Nat.le_succ k))
      (fun k hk _ ↦ UnitGrid.exists_pts_ofFinset_eq hS
        (Finset.mem_image_of_mem u (Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))))
      (fun k hk _ ↦ UnitGrid.exists_pts_ofFinset_eq hS
        (Finset.mem_image_of_mem u (Finset.mem_range.mpr
          (Nat.succ_lt_succ (Finset.mem_range.mp hk)))))
      (fun k₁ _ k₂ _ hne cell ⟨h₁, h₂⟩ ↦ by
        simp only [gridLo_apply, gridHi_apply] at h₁ h₂
        have hlt := H.castSucc_lt_succ (cell 0)
        rcases lt_or_gt_of_ne hne with h12 | h21
        · have := hu_mono (Nat.succ_le_of_lt h12); linarith [(h₁ 0).2, (h₂ 0).1]
        · have := hu_mono (Nat.succ_le_of_lt h21); linarith [(h₂ 0).2, (h₁ 0).1])
    have heq : ∑ k ∈ Finset.range n, edist (g (u (k + 1))) (g (u k)) =
        ENNReal.ofReal (∑ k ∈ Finset.range n,
          |alternatingDiff (fun x : Fin 1 → ℝ ↦ g (x 0)) (fun _ ↦ u k) (fun _ ↦ u (k + 1))|) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [alternatingDiff_one, edist_dist, Real.dist_eq]
    rw [heq]
    exact (ENNReal.ofReal_le_ofReal hle).trans (ofReal_gridVariation_le_vitaliVariation _ _)

/-- In dimension $1$, `hardyKrauseVariation` coincides with Mathlib's `eVariationOn` on $[0, 1]$.
-/
theorem hardyKrauseVariation_fin_one_eq_eVariationOn (g : ℝ → ℝ) :
    hardyKrauseVariation (fun x : Fin 1 → ℝ ↦ g (x 0)) = eVariationOn g (Set.Icc (0 : ℝ) 1) := by
  rw [hardyKrauseVariation_fin_one, vitaliVariation_fin_one_eq_eVariationOn]

/-- The product function $x \mapsto \prod_{i=1}^d x_i$ has Vitali variation $1$ and
Hardy--Krause variation $2^d - 1$ on $[0, 1]^d$. -/
theorem vitaliVariation_cornerVolume (d : ℕ) :
    vitaliVariation (BracketingCover.cornerVolume (d := d)) = 1 := by
  have hgrid : ∀ G : Fin d → UnitGrid,
      gridVariation (BracketingCover.cornerVolume (d := d)) G = 1 := fun G ↦ by
    have hfun : BracketingCover.cornerVolume (d := d) = fun x ↦ ∏ i : Fin d, id (x i) := rfl
    rw [hfun, gridVariation_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have habs : ∀ k : Fin (G i).len,
        |(G i).pts k.succ - (G i).pts k.castSucc| = (G i).pts k.succ - (G i).pts k.castSucc :=
      fun k ↦ abs_of_pos (sub_pos.mpr ((G i).castSucc_lt_succ k))
    simpa [habs] using (G i).sum_sub_eq_one
  rw [vitaliVariation_def]
  simp_rw [hgrid, ENNReal.ofReal_one, ciSup_const]

theorem hardyKrauseVariation_cornerVolume (d : ℕ) :
    hardyKrauseVariation (BracketingCover.cornerVolume (d := d)) = (2 ^ d - 1 : ℕ) := by
  rw [hardyKrauseVariation_def]
  have hterm : ∀ u : Finset (Fin d),
      vitaliVariation (faceRestrict (BracketingCover.cornerVolume (d := d)) u) = 1 := fun u ↦ by
    have hgrid : ∀ G : u → UnitGrid,
        gridVariation (faceRestrict (BracketingCover.cornerVolume (d := d)) u) G = 1 := fun G ↦ by
      have hfun : faceRestrict (BracketingCover.cornerVolume (d := d)) u =
          fun y ↦ ∏ i : u, id (y i) := by
        ext y; rw [faceRestrict_apply, BracketingCover.cornerVolume_def]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ u)]
        have h1 : ∏ i ∈ Finset.univ.filter (· ∈ u), (if h : i ∈ u then y ⟨i, h⟩ else 1) =
            ∏ i : u, y i := by
          rw [show Finset.univ.filter (· ∈ u) = u by ext i; simp, ← Finset.prod_coe_sort u]
          exact Finset.prod_congr rfl fun i _ ↦ by simp
        have h2 : ∏ i ∈ Finset.univ.filter (· ∉ u), (if h : i ∈ u then y ⟨i, h⟩ else 1) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        rw [h1, h2, mul_one]; rfl
      rw [hfun, gridVariation_prod]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have habs : ∀ k : Fin (G i).len,
          |(G i).pts k.succ - (G i).pts k.castSucc| = (G i).pts k.succ - (G i).pts k.castSucc :=
        fun k ↦ abs_of_pos (sub_pos.mpr ((G i).castSucc_lt_succ k))
      simpa [habs] using (G i).sum_sub_eq_one
    rw [vitaliVariation_def]; simp_rw [hgrid, ENNReal.ofReal_one, ciSup_const]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hEq : (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty =
      Finset.univ.erase ∅ := by
    ext u; simp [Finset.ne_empty_iff_nonempty]
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

end Variation

end NumberTheory.Discrepancy
