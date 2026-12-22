module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Calculus of Limit Inferior and Limit Superior for Bounded Functions

This module develops boundedness, coboundedness, interval sandwich bounds, negation duality,
constant-sum complementarity, binary, mixed, and finite-sum superadditivity and subadditivity,
nonnegative product bounds, signed constant scaling, and scaling by convergent factors for
`Filter.liminf` and `Filter.limsup` along a non-bot filter. Primary results are formulated in
terms of `Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` in their natural order-topological
or ordered-group generality, accompanied by corollaries for functions eventually taking values in
closed intervals `Set.Icc a b`.

## Main declarations

- `Filter.isBoundedUnder_le_of_eventually_mem_Icc`,
  `Filter.isBoundedUnder_ge_of_eventually_mem_Icc`,
  `Filter.isCoboundedUnder_le_of_eventually_mem_Icc`,
  `Filter.isCoboundedUnder_ge_of_eventually_mem_Icc`,
  `Filter.le_liminf_of_eventually_mem_Icc`, `Filter.limsup_le_of_eventually_mem_Icc`,
  `Filter.liminf_le_limsup_of_eventually_mem_Icc`: boundedness, coboundedness, and sandwich
  bounds $a \le \liminf_l f \le \limsup_l f \le b$ for functions eventually valued in $[a, b]$.
- `Filter.liminf_neg`, `Filter.limsup_neg`, `Filter.liminf_neg_eq_neg_limsup`,
  `Filter.limsup_neg_eq_neg_liminf`, `Filter.liminf_add_limsup_eq_of_eventually_add_eq`:
  negation duality and constant-sum complementarity in ordered topological abelian groups.
- `Filter.sum_liminf_le_liminf_sum`, `Filter.limsup_sum_le_sum_limsup`,
  `Filter.liminf_add_le_liminf_add_limsup`, `Filter.liminf_add_limsup_le_limsup_add`,
  `Filter.le_limsup_add_of_eventually_mem_Icc`: finite-sum superadditivity and subadditivity and
  mixed-sum inequalities under `Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder`.
- `Filter.liminf_const_mul_of_nonneg`, `Filter.limsup_const_mul_of_nonneg`,
  `Filter.liminf_const_mul_of_nonpos`, `Filter.limsup_const_mul_of_nonpos`,
  `Filter.liminf_mul_const_of_nonneg`, `Filter.limsup_mul_const_of_nonneg`,
  `Filter.liminf_mul_const_of_nonpos`, `Filter.limsup_mul_const_of_nonpos`: signed left and right
  constant multiplication laws.
- `Filter.limsup_mul_of_tendsto_of_nonneg`, `Filter.liminf_mul_of_tendsto_of_nonneg`,
  `Filter.limsup_mul_of_tendsto_of_nonpos`, `Filter.liminf_mul_of_tendsto_of_nonpos`,
  `Filter.limsup_mul_of_tendsto_right_of_nonneg`, `Filter.liminf_mul_of_tendsto_right_of_nonneg`,
  `Filter.limsup_mul_of_tendsto_right_of_nonpos`, `Filter.liminf_mul_of_tendsto_right_of_nonpos`:
  scaling of `Filter.limsup` and `Filter.liminf` of an eventually bounded function by a
  convergent factor with nonnegative or nonpositive limit.
- `Filter.exists_liminf_lt_limsup_mul_of_tendsto_nonpos_real`: non-vacuity witness on
  $\mathbb{N} \to \mathbb{R}$ along `Filter.atTop` exhibiting strict oscillation and reversal of
  `Filter.liminf` and `Filter.limsup` under a non-constant negative-limit factor.

## References

* Grahame Erskine, Terry Griggs, Jozef Širáň, *Fragments in symmetric configurations with block
  size 3*, arXiv:2108.06795 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PreorderBounds

namespace Filter

variable {α R : Type*} [Preorder R] {l : Filter α} {f : α → R} {a b : R}

/-- If a function $f$ into a preordered type eventually takes values in $[a, b]$ along a filter
$l$, then $f$ is bounded above along $l$. -/
lemma isBoundedUnder_le_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    l.IsBoundedUnder (· ≤ ·) f :=
  isBoundedUnder_of_eventually_le (hf.mono fun _ hx ↦ hx.2)

/-- If a function $f$ into a preordered type eventually takes values in $[a, b]$ along a filter
$l$, then $f$ is bounded below along $l$. -/
lemma isBoundedUnder_ge_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    l.IsBoundedUnder (· ≥ ·) f :=
  isBoundedUnder_of_eventually_ge (hf.mono fun _ hx ↦ hx.1)

/-- If a function $f$ into a preordered type eventually takes values in $[a, b]$ along a non-bot
filter $l$, then $f$ is cobounded above along $l$. -/
lemma isCoboundedUnder_le_of_eventually_mem_Icc [l.NeBot] (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    l.IsCoboundedUnder (· ≤ ·) f :=
  (isBoundedUnder_ge_of_eventually_mem_Icc hf).isCoboundedUnder_le

/-- If a function $f$ into a preordered type eventually takes values in $[a, b]$ along a non-bot
filter $l$, then $f$ is cobounded below along $l$. -/
lemma isCoboundedUnder_ge_of_eventually_mem_Icc [l.NeBot] (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    l.IsCoboundedUnder (· ≥ ·) f :=
  (isBoundedUnder_le_of_eventually_mem_Icc hf).isCoboundedUnder_ge

end Filter

end PreorderBounds

section ConditionallyCompleteIntervalBounds

namespace Filter

variable {α R : Type*} [ConditionallyCompleteLinearOrder R] {l : Filter α} [l.NeBot]
  {f g : α → R} {a b a₁ b₁ a₂ b₂ : R}

/-- In a conditionally complete linear order, if $f(x) \in [a, b]$ eventually along a non-bot
filter $l$, then $a \le \liminf_{x \to l} f(x)$. -/
lemma le_liminf_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    a ≤ liminf f l :=
  le_liminf_of_le (isCoboundedUnder_ge_of_eventually_mem_Icc hf) (hf.mono fun _ hx ↦ hx.1)

/-- In a conditionally complete linear order, if $f(x) \in [a, b]$ eventually along a non-bot
filter $l$, then $\limsup_{x \to l} f(x) \le b$. -/
lemma limsup_le_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    limsup f l ≤ b :=
  limsup_le_of_le (isCoboundedUnder_le_of_eventually_mem_Icc hf) (hf.mono fun _ hx ↦ hx.2)

/-- In a conditionally complete linear order, if $f(x) \in [a, b]$ eventually along a non-bot
filter $l$, then $\liminf_{x \to l} f(x) \le \limsup_{x \to l} f(x)$. -/
lemma liminf_le_limsup_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    liminf f l ≤ limsup f l :=
  liminf_le_limsup (isBoundedUnder_le_of_eventually_mem_Icc hf)
    (isBoundedUnder_ge_of_eventually_mem_Icc hf)

/-- In a conditionally complete linear order, if $f(x) \in [a_1, b_1]$, $g(x) \in [a_2, b_2]$, and
$f(x) \le g(x)$ eventually along a non-bot filter $l$, then
$\liminf_{x \to l} f(x) \le \liminf_{x \to l} g(x)$. -/
theorem liminf_le_liminf_of_eventually_le_of_mem_Icc
    (hf : ∀ᶠ x in l, f x ∈ Set.Icc a₁ b₁) (hg : ∀ᶠ x in l, g x ∈ Set.Icc a₂ b₂)
    (hfg : f ≤ᶠ[l] g) : liminf f l ≤ liminf g l :=
  liminf_le_liminf hfg (isBoundedUnder_ge_of_eventually_mem_Icc hf)
    (isCoboundedUnder_ge_of_eventually_mem_Icc hg)

/-- In a conditionally complete linear order, if $f(x) \in [a_1, b_1]$, $g(x) \in [a_2, b_2]$, and
$f(x) \le g(x)$ eventually along a non-bot filter $l$, then
$\limsup_{x \to l} f(x) \le \limsup_{x \to l} g(x)$. -/
theorem limsup_le_limsup_of_eventually_le_of_mem_Icc
    (hf : ∀ᶠ x in l, f x ∈ Set.Icc a₁ b₁) (hg : ∀ᶠ x in l, g x ∈ Set.Icc a₂ b₂)
    (hfg : f ≤ᶠ[l] g) : limsup f l ≤ limsup g l :=
  limsup_le_limsup hfg (isCoboundedUnder_le_of_eventually_mem_Icc hf)
    (isBoundedUnder_le_of_eventually_mem_Icc hg)

end Filter

end ConditionallyCompleteIntervalBounds

section OrderedAddCommGroupCobounded

namespace Filter

variable {α R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
  {l : Filter α} {f : α → R}

/-- In an ordered abelian group, $-f$ is cobounded above along $l$ if and only if $f$ is cobounded
below along $l$. -/
lemma isCoboundedUnder_le_neg :
    l.IsCoboundedUnder (· ≤ ·) (-f) ↔ l.IsCoboundedUnder (· ≥ ·) f := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨-a, fun x hx ↦ ?_⟩, fun ⟨a, ha⟩ ↦ ⟨-a, fun x hx ↦ ?_⟩⟩
  · rw [eventually_map] at hx
    exact ge_iff_le.mpr (le_neg.mp (ha (-x) (eventually_map.mpr
      (hx.mono fun _ hy ↦ neg_le_neg (ge_iff_le.mp hy)))))
  · rw [eventually_map] at hx
    exact neg_le.mp (ge_iff_le.mp (ha (-x) (eventually_map.mpr
      (hx.mono fun _ hy ↦ ge_iff_le.mpr (neg_le.mp hy)))))

/-- In an ordered abelian group, $-f$ is cobounded below along $l$ if and only if $f$ is cobounded
above along $l$. -/
lemma isCoboundedUnder_ge_neg :
    l.IsCoboundedUnder (· ≥ ·) (-f) ↔ l.IsCoboundedUnder (· ≤ ·) f := by
  simpa only [neg_neg] using (isCoboundedUnder_le_neg (l := l) (f := -f)).symm

end Filter

end OrderedAddCommGroupCobounded

section OrderedAddCommGroupDuality

namespace Filter

variable {α R : Type*} [AddCommGroup R] [ConditionallyCompleteLinearOrder R]
  [IsOrderedAddMonoid R] [TopologicalSpace R] [OrderTopology R]
  {l : Filter α} [l.NeBot] {f g : α → R} {a b c : R}

/-- In a conditionally complete linearly ordered abelian group with the order topology, if $f$ is
bounded above and cobounded above along a non-bot filter $l$, then
$\liminf_l (-f) = -\limsup_l f$. -/
theorem liminf_neg (hb : l.IsBoundedUnder (· ≤ ·) f) (hc : l.IsCoboundedUnder (· ≤ ·) f) :
    liminf (-f) l = -limsup f l :=
  (Antitone.map_limsSup_of_continuousAt (F := l.map f) (f := fun x : R ↦ -x)
    (fun _ _ h ↦ neg_le_neg h) continuous_neg.continuousAt hb hc).symm

/-- In a conditionally complete linearly ordered abelian group with the order topology, if $f$ is
bounded below and cobounded below along a non-bot filter $l$, then
$\limsup_l (-f) = -\liminf_l f$. -/
theorem limsup_neg (hb : l.IsBoundedUnder (· ≥ ·) f) (hc : l.IsCoboundedUnder (· ≥ ·) f) :
    limsup (-f) l = -liminf f l :=
  (Antitone.map_limsInf_of_continuousAt (F := l.map f) (f := fun x : R ↦ -x)
    (fun _ _ h ↦ neg_le_neg h) continuous_neg.continuousAt hc hb).symm

/-- Pointwise-lambda form of negation duality: if $f$ is bounded above and cobounded above along a
non-bot filter $l$, then $\liminf_{x \to l} (-f(x)) = -\limsup_{x \to l} f(x)$. -/
theorem liminf_neg_eq_neg_limsup (hb : l.IsBoundedUnder (· ≤ ·) f)
    (hc : l.IsCoboundedUnder (· ≤ ·) f) : liminf (fun x ↦ -f x) l = -limsup f l :=
  liminf_neg hb hc

/-- Pointwise-lambda form of negation duality: if $f$ is bounded below and cobounded below along a
non-bot filter $l$, then $\limsup_{x \to l} (-f(x)) = -\liminf_{x \to l} f(x)$. -/
theorem limsup_neg_eq_neg_liminf (hb : l.IsBoundedUnder (· ≥ ·) f)
    (hc : l.IsCoboundedUnder (· ≥ ·) f) : limsup (fun x ↦ -f x) l = -liminf f l :=
  limsup_neg hb hc

/-- If $f(x) \in [a, b]$ eventually along a non-bot filter $l$, then
$\liminf_{x \to l} (-f(x)) = -\limsup_{x \to l} f(x)$. -/
theorem liminf_neg_eq_neg_limsup_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    liminf (fun x ↦ -f x) l = -limsup f l :=
  liminf_neg (isBoundedUnder_le_of_eventually_mem_Icc hf)
    (isCoboundedUnder_le_of_eventually_mem_Icc hf)

/-- If $f(x) \in [a, b]$ eventually along a non-bot filter $l$, then
$\limsup_{x \to l} (-f(x)) = -\liminf_{x \to l} f(x)$. -/
theorem limsup_neg_eq_neg_liminf_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b) :
    limsup (fun x ↦ -f x) l = -liminf f l :=
  limsup_neg (isBoundedUnder_ge_of_eventually_mem_Icc hf)
    (isCoboundedUnder_ge_of_eventually_mem_Icc hf)

/-- Constant-sum complementarity: in a conditionally complete linearly ordered abelian group with
the order topology, if $f$ is bounded below and cobounded below along a non-bot filter $l$ and
$f(x) + g(x) = c$ eventually along $l$, then
$\liminf_{x \to l} f(x) + \limsup_{x \to l} g(x) = c$. -/
theorem liminf_add_limsup_eq_of_eventually_add_eq (hb : l.IsBoundedUnder (· ≥ ·) f)
    (hc : l.IsCoboundedUnder (· ≥ ·) f) (hfg : ∀ᶠ x in l, f x + g x = c) :
    liminf f l + limsup g l = c := by
  have hg_eq : g =ᶠ[l] fun x ↦ c + (-f) x :=
    hfg.mono fun x hx ↦ eq_add_neg_of_add_eq (by simpa only [add_comm] using hx)
  rw [limsup_congr hg_eq,
    limsup_const_add l (-f) c (isBoundedUnder_le_neg.mpr hb) (isCoboundedUnder_le_neg.mpr hc),
    limsup_neg hb hc, add_left_comm, add_neg_cancel, add_zero]

/-- If $f(x) \in [a, b]$ and $f(x) + g(x) = c$ eventually along a non-bot filter $l$, then
$\liminf_{x \to l} f(x) + \limsup_{x \to l} g(x) = c$. -/
theorem liminf_add_limsup_eq_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a b)
    (hfg : ∀ᶠ x in l, f x + g x = c) :
    liminf f l + limsup g l = c :=
  liminf_add_limsup_eq_of_eventually_add_eq (isBoundedUnder_ge_of_eventually_mem_Icc hf)
    (isCoboundedUnder_ge_of_eventually_mem_Icc hf) hfg

end Filter

end OrderedAddCommGroupDuality

section DenselyOrderedFinsetSumBounds

namespace Filter

open Finset

variable {α R : Type*} [AddCommGroup R] [ConditionallyCompleteLinearOrder R] [DenselyOrdered R]
  [IsOrderedAddMonoid R] {l : Filter α} [l.NeBot]

/-- Finite-sum superadditivity of `Filter.liminf`: for a finite index set $I$ and functions $f_i$
bounded above and below along a non-bot filter $l$,
$\sum_{i \in I} \liminf_{x \to l} f_i(x) \le \liminf_{x \to l} \bigl(\sum_{i \in I} f_i(x)\bigr)$.
-/
theorem sum_liminf_le_liminf_sum {ι : Type*} (I : Finset ι) {f : ι → α → R}
    (hb_ge : ∀ i ∈ I, l.IsBoundedUnder (· ≥ ·) (f i))
    (hb_le : ∀ i ∈ I, l.IsBoundedUnder (· ≤ ·) (f i)) :
    ∑ i ∈ I, liminf (f i) l ≤ liminf (fun x ↦ ∑ i ∈ I, f i x) l := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [liminf_const]
  | @insert j s hj ih =>
      have hs_ge : l.IsBoundedUnder (· ≥ ·) (∑ i ∈ s, f i) :=
        isBoundedUnder_ge_sum s fun i hi ↦ hb_ge i (mem_insert_of_mem hi)
      have hs_le : l.IsBoundedUnder (· ≤ ·) (∑ i ∈ s, f i) :=
        isBoundedUnder_le_sum s fun i hi ↦ hb_le i (mem_insert_of_mem hi)
      have h_eq : (fun x ↦ ∑ i ∈ insert j s, f i x) = f j + ∑ i ∈ s, f i :=
        funext fun x ↦ by rw [sum_insert hj, Pi.add_apply, Finset.sum_apply]
      have h_sub : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i :=
        funext fun x ↦ (Finset.sum_apply x s f).symm
      rw [h_eq, sum_insert hj]
      refine (add_le_add_right (ih (fun i hi ↦ hb_ge i (mem_insert_of_mem hi))
        (fun i hi ↦ hb_le i (mem_insert_of_mem hi))) _).trans ?_
      rw [h_sub]
      exact le_liminf_add (hb_ge j (mem_insert_self j s)) (hb_le j (mem_insert_self j s))
        hs_ge hs_le.isCoboundedUnder_ge

/-- Finite-sum subadditivity of `Filter.limsup`: for a finite index set $I$ and functions $f_i$
bounded above and below along a non-bot filter $l$,
$\limsup_{x \to l} \bigl(\sum_{i \in I} f_i(x)\bigr) \le \sum_{i \in I} \limsup_{x \to l} f_i(x)$.
-/
theorem limsup_sum_le_sum_limsup {ι : Type*} (I : Finset ι) {f : ι → α → R}
    (hb_ge : ∀ i ∈ I, l.IsBoundedUnder (· ≥ ·) (f i))
    (hb_le : ∀ i ∈ I, l.IsBoundedUnder (· ≤ ·) (f i)) :
    limsup (fun x ↦ ∑ i ∈ I, f i x) l ≤ ∑ i ∈ I, limsup (f i) l := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [limsup_const]
  | @insert j s hj ih =>
      have hs_ge : l.IsBoundedUnder (· ≥ ·) (∑ i ∈ s, f i) :=
        isBoundedUnder_ge_sum s fun i hi ↦ hb_ge i (mem_insert_of_mem hi)
      have hs_le : l.IsBoundedUnder (· ≤ ·) (∑ i ∈ s, f i) :=
        isBoundedUnder_le_sum s fun i hi ↦ hb_le i (mem_insert_of_mem hi)
      have h_eq : (fun x ↦ ∑ i ∈ insert j s, f i x) = f j + ∑ i ∈ s, f i :=
        funext fun x ↦ by rw [sum_insert hj, Pi.add_apply, Finset.sum_apply]
      have h_sub : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i :=
        funext fun x ↦ (Finset.sum_apply x s f).symm
      rw [h_eq, sum_insert hj]
      refine (limsup_add_le (hb_ge j (mem_insert_self j s)) (hb_le j (mem_insert_self j s))
        hs_ge.isCoboundedUnder_le hs_le).trans ?_
      rw [← h_sub]
      exact add_le_add_right (ih (fun i hi ↦ hb_ge i (mem_insert_of_mem hi))
        (fun i hi ↦ hb_le i (mem_insert_of_mem hi))) _

/-- For a finite index set $I$ and functions $f_i$ eventually taking values in $[a_i, b_i]$ along
a non-bot filter $l$,
$\sum_{i \in I} \liminf_{x \to l} f_i(x) \le \liminf_{x \to l} \bigl(\sum_{i \in I} f_i(x)\bigr)$.
-/
theorem sum_liminf_le_liminf_sum_of_eventually_mem_Icc {ι : Type*} (I : Finset ι) {f : ι → α → R}
    {a b : ι → R} (hf : ∀ i ∈ I, ∀ᶠ x in l, f i x ∈ Set.Icc (a i) (b i)) :
    ∑ i ∈ I, liminf (f i) l ≤ liminf (fun x ↦ ∑ i ∈ I, f i x) l :=
  sum_liminf_le_liminf_sum I (fun i hi ↦ isBoundedUnder_ge_of_eventually_mem_Icc (hf i hi))
    fun i hi ↦ isBoundedUnder_le_of_eventually_mem_Icc (hf i hi)

/-- For a finite index set $I$ and functions $f_i$ eventually taking values in $[a_i, b_i]$ along
a non-bot filter $l$,
$\limsup_{x \to l} \bigl(\sum_{i \in I} f_i(x)\bigr) \le \sum_{i \in I} \limsup_{x \to l} f_i(x)$.
-/
theorem limsup_sum_le_sum_limsup_of_eventually_mem_Icc {ι : Type*} (I : Finset ι) {f : ι → α → R}
    {a b : ι → R} (hf : ∀ i ∈ I, ∀ᶠ x in l, f i x ∈ Set.Icc (a i) (b i)) :
    limsup (fun x ↦ ∑ i ∈ I, f i x) l ≤ ∑ i ∈ I, limsup (f i) l :=
  limsup_sum_le_sum_limsup I (fun i hi ↦ isBoundedUnder_ge_of_eventually_mem_Icc (hf i hi))
    fun i hi ↦ isBoundedUnder_le_of_eventually_mem_Icc (hf i hi)

end Filter

end DenselyOrderedFinsetSumBounds

section DenselyOrderedSumBounds

namespace Filter

variable {α R : Type*} [AddCommGroup R] [ConditionallyCompleteLinearOrder R] [DenselyOrdered R]
  [IsOrderedAddMonoid R] {l : Filter α} [l.NeBot] {f g : α → R} {a₁ b₁ a₂ b₂ : R}

/-- Upper mixed-sum inequality: if $g$ is bounded below and above along $l$ and $f$ is bounded
below and cobounded below along $l$, then
$\liminf_{x \to l} (f(x) + g(x)) \le \liminf_{x \to l} f(x) + \limsup_{x \to l} g(x)$. -/
theorem liminf_add_le_liminf_add_limsup
    (hf_ge : l.IsBoundedUnder (· ≥ ·) f) (hf_cobdd : l.IsCoboundedUnder (· ≥ ·) f)
    (hg_ge : l.IsBoundedUnder (· ≥ ·) g) (hg_le : l.IsBoundedUnder (· ≤ ·) g) :
    liminf (fun x ↦ f x + g x) l ≤ liminf f l + limsup g l := by
  have hcomm : (fun x ↦ f x + g x) = g + f := funext fun x ↦ add_comm (f x) (g x)
  rw [hcomm, add_comm (liminf f l)]
  exact liminf_add_le hg_ge hg_le hf_ge hf_cobdd

/-- Lower mixed-sum inequality: if $f$ is bounded above and below along $l$ and $g$ is bounded
above and cobounded above along $l$, then
$\liminf_{x \to l} f(x) + \limsup_{x \to l} g(x) \le \limsup_{x \to l} (f(x) + g(x))$. -/
theorem liminf_add_limsup_le_limsup_add
    (hf_le : l.IsBoundedUnder (· ≤ ·) f) (hf_ge : l.IsBoundedUnder (· ≥ ·) f)
    (hg_le : l.IsBoundedUnder (· ≤ ·) g) (hg_cobdd : l.IsCoboundedUnder (· ≤ ·) g) :
    liminf f l + limsup g l ≤ limsup (fun x ↦ f x + g x) l := by
  have hcomm : (fun x ↦ f x + g x) = g + f := funext fun x ↦ add_comm (f x) (g x)
  rw [hcomm, add_comm (liminf f l)]
  exact le_limsup_add hg_le hg_cobdd hf_le hf_ge

/-- If $f(x) \in [a_1, b_1]$ and $g(x) \in [a_2, b_2]$ eventually along a non-bot filter $l$, then
$\liminf_{x \to l} f(x) + \liminf_{x \to l} g(x) \le \liminf_{x \to l} (f(x) + g(x))$. -/
theorem le_liminf_add_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a₁ b₁)
    (hg : ∀ᶠ x in l, g x ∈ Set.Icc a₂ b₂) :
    liminf f l + liminf g l ≤ liminf (fun x ↦ f x + g x) l :=
  le_liminf_add (isBoundedUnder_ge_of_eventually_mem_Icc hf)
    (isBoundedUnder_le_of_eventually_mem_Icc hf)
    (isBoundedUnder_ge_of_eventually_mem_Icc hg)
    (isCoboundedUnder_ge_of_eventually_mem_Icc hg)

/-- If $f(x) \in [a_1, b_1]$ and $g(x) \in [a_2, b_2]$ eventually along a non-bot filter $l$, then
$\limsup_{x \to l} (f(x) + g(x)) \le \limsup_{x \to l} f(x) + \limsup_{x \to l} g(x)$. -/
theorem limsup_add_le_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a₁ b₁)
    (hg : ∀ᶠ x in l, g x ∈ Set.Icc a₂ b₂) :
    limsup (fun x ↦ f x + g x) l ≤ limsup f l + limsup g l :=
  limsup_add_le (isBoundedUnder_ge_of_eventually_mem_Icc hf)
    (isBoundedUnder_le_of_eventually_mem_Icc hf)
    (isCoboundedUnder_le_of_eventually_mem_Icc hg)
    (isBoundedUnder_le_of_eventually_mem_Icc hg)

/-- If $f(x) \in [a_1, b_1]$ and $g(x) \in [a_2, b_2]$ eventually along a non-bot filter $l$, then
$\limsup_{x \to l} f(x) + \liminf_{x \to l} g(x) \le \limsup_{x \to l} (f(x) + g(x))$. -/
theorem le_limsup_add_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc a₁ b₁)
    (hg : ∀ᶠ x in l, g x ∈ Set.Icc a₂ b₂) :
    limsup f l + liminf g l ≤ limsup (fun x ↦ f x + g x) l :=
  le_limsup_add (isBoundedUnder_le_of_eventually_mem_Icc hf)
    (isCoboundedUnder_le_of_eventually_mem_Icc hf)
    (isBoundedUnder_le_of_eventually_mem_Icc hg)
    (isBoundedUnder_ge_of_eventually_mem_Icc hg)

/-- If $f(x) \in [a_1, b_1]$ and $g(x) \in [a_2, b_2]$ eventually along a non-bot filter $l$, then
$\liminf_{x \to l} (f(x) + g(x)) \le \liminf_{x \to l} f(x) + \limsup_{x \to l} g(x)$. -/
theorem liminf_add_le_liminf_add_limsup_of_eventually_mem_Icc
    (hf : ∀ᶠ x in l, f x ∈ Set.Icc a₁ b₁) (hg : ∀ᶠ x in l, g x ∈ Set.Icc a₂ b₂) :
    liminf (fun x ↦ f x + g x) l ≤ liminf f l + limsup g l :=
  liminf_add_le_liminf_add_limsup (isBoundedUnder_ge_of_eventually_mem_Icc hf)
    (isCoboundedUnder_ge_of_eventually_mem_Icc hf)
    (isBoundedUnder_ge_of_eventually_mem_Icc hg)
    (isBoundedUnder_le_of_eventually_mem_Icc hg)

/-- If $f(x) \in [a_1, b_1]$ and $g(x) \in [a_2, b_2]$ eventually along a non-bot filter $l$, then
$\liminf_{x \to l} f(x) + \limsup_{x \to l} g(x) \le \limsup_{x \to l} (f(x) + g(x))$. -/
theorem liminf_add_limsup_le_limsup_add_of_eventually_mem_Icc
    (hf : ∀ᶠ x in l, f x ∈ Set.Icc a₁ b₁) (hg : ∀ᶠ x in l, g x ∈ Set.Icc a₂ b₂) :
    liminf f l + limsup g l ≤ limsup (fun x ↦ f x + g x) l :=
  liminf_add_limsup_le_limsup_add (isBoundedUnder_le_of_eventually_mem_Icc hf)
    (isBoundedUnder_ge_of_eventually_mem_Icc hf)
    (isBoundedUnder_le_of_eventually_mem_Icc hg)
    (isCoboundedUnder_le_of_eventually_mem_Icc hg)

end Filter

end DenselyOrderedSumBounds

section RealMulScaling

namespace Filter

open Topology

variable {α : Type*} {l : Filter α}

private lemma eventually_abs_le_of_isBoundedUnder {g : α → ℝ}
    (hb_le : l.IsBoundedUnder (· ≤ ·) g) (hb_ge : l.IsBoundedUnder (· ≥ ·) g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in l, |g x| ≤ M := by
  rcases hb_le with ⟨b, hb⟩
  rcases hb_ge with ⟨a, ha⟩
  rw [eventually_map] at hb ha
  refine ⟨max (|a|) (|b|), (abs_nonneg a).trans (le_max_left _ _), ?_⟩
  filter_upwards [ha, hb] with x hxa hxb
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hxa),
    hxb.trans ((le_abs_self b).trans (le_max_right _ _))⟩

private lemma tendsto_sub_mul_zero_of_isBoundedUnder {f g : α → ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 c)) (hb_le : l.IsBoundedUnder (· ≤ ·) g)
    (hb_ge : l.IsBoundedUnder (· ≥ ·) g) :
    Tendsto (fun x ↦ (f x - c) * g x) l (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := eventually_abs_le_of_isBoundedUnder hb_le hb_ge
  have hsub_abs : Tendsto (fun x ↦ |f x - c|) l (𝓝 0) := by
    have hsub : Tendsto (fun x ↦ f x - c) l (𝓝 0) := by
      simpa only [sub_self] using hf.sub (tendsto_const_nhds (x := c))
    simpa only [abs_zero, Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hsub
  have h_hi : Tendsto (fun x ↦ |f x - c| * M) l (𝓝 0) := by
    simpa only [zero_mul] using hsub_abs.mul_const M
  have h_lo : Tendsto (fun x ↦ -(|f x - c| * M)) l (𝓝 0) := by
    simpa only [neg_zero] using h_hi.neg
  have h_abs_prod : ∀ᶠ x in l, |(f x - c) * g x| ≤ |f x - c| * M := by
    filter_upwards [hM] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi
    (h_abs_prod.mono fun _ hx ↦ (abs_le.mp hx).1)
    (h_abs_prod.mono fun _ hx ↦ (abs_le.mp hx).2)

private lemma isBoundedUnder_le_mul_of_tendsto {f g : α → ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 c)) (hb_le : l.IsBoundedUnder (· ≤ ·) g)
    (hb_ge : l.IsBoundedUnder (· ≥ ·) g) :
    l.IsBoundedUnder (· ≤ ·) (fun x ↦ f x * g x) := by
  obtain ⟨M, hM0, hM⟩ := eventually_abs_le_of_isBoundedUnder hb_le hb_ge
  have hf_abs : ∀ᶠ x in l, |f x| ≤ |c| + 1 :=
    ((continuous_abs.tendsto c).comp hf).eventually (ge_mem_nhds (lt_add_one |c|))
  refine isBoundedUnder_of_eventually_le (a := (|c| + 1) * M) ?_
  filter_upwards [hf_abs, hM] with x hfx hgx
  exact (le_abs_self _).trans ((abs_mul (f x) (g x)).le.trans
    (mul_le_mul hfx hgx (abs_nonneg _) (by positivity)))

private lemma isBoundedUnder_ge_mul_of_tendsto {f g : α → ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 c)) (hb_le : l.IsBoundedUnder (· ≤ ·) g)
    (hb_ge : l.IsBoundedUnder (· ≥ ·) g) :
    l.IsBoundedUnder (· ≥ ·) (fun x ↦ f x * g x) := by
  simpa only [isBoundedUnder_le_neg, neg_mul] using
    isBoundedUnder_le_mul_of_tendsto hf.neg hb_le hb_ge

variable [l.NeBot] {f g : α → ℝ} {a b B₁ B₂ c : ℝ}

/-- If $f(x) \in [0, B_1]$ and $g(x) \in [0, B_2]$ eventually along a non-bot filter $l$, then
$\bigl(\liminf_{x \to l} f(x)\bigr)\bigl(\liminf_{x \to l} g(x)\bigr) \le
\liminf_{x \to l} \bigl(f(x) g(x)\bigr)$. -/
theorem le_liminf_mul_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc 0 B₁)
    (hg : ∀ᶠ x in l, g x ∈ Set.Icc 0 B₂) :
    liminf f l * liminf g l ≤ liminf (fun x ↦ f x * g x) l :=
  le_liminf_mul (hf.mono fun _ hx ↦ hx.1)
    (isBoundedUnder_le_of_eventually_mem_Icc hf) (hg.mono fun _ hx ↦ hx.1)
    (isCoboundedUnder_ge_of_eventually_mem_Icc hg)

/-- If $f(x) \in [0, B_1]$ and $g(x) \in [0, B_2]$ eventually along a non-bot filter $l$, then
$\limsup_{x \to l} \bigl(f(x) g(x)\bigr) \le
\bigl(\limsup_{x \to l} f(x)\bigr)\bigl(\limsup_{x \to l} g(x)\bigr)$. -/
theorem limsup_mul_le_of_eventually_mem_Icc (hf : ∀ᶠ x in l, f x ∈ Set.Icc 0 B₁)
    (hg : ∀ᶠ x in l, g x ∈ Set.Icc 0 B₂) :
    limsup (fun x ↦ f x * g x) l ≤ limsup f l * limsup g l :=
  limsup_mul_le (hf.mono fun _ hx ↦ hx.1).frequently
    (isBoundedUnder_le_of_eventually_mem_Icc hf) (hg.mono fun _ hx ↦ hx.1)
    (isBoundedUnder_le_of_eventually_mem_Icc hg)

/-- Let $l$ be a non-bot filter and $c \ge 0$. If $f : \alpha \to \mathbb{R}$ is bounded below and
cobounded below along $l$, then $\liminf_{x \to l} (c f(x)) = c \liminf_{x \to l} f(x)$. -/
theorem liminf_const_mul_of_nonneg (hc0 : 0 ≤ c)
    (hb : l.IsBoundedUnder (· ≥ ·) f) (hc : l.IsCoboundedUnder (· ≥ ·) f) :
    liminf (fun x ↦ c * f x) l = c * liminf f l :=
  (Monotone.map_limsInf_of_continuousAt (F := l.map f) (f := fun x : ℝ ↦ c * x)
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc0) (continuous_const_mul c).continuousAt hc hb).symm

/-- Let $l$ be a non-bot filter and $c \ge 0$. If $f : \alpha \to \mathbb{R}$ is bounded above and
cobounded above along $l$, then $\limsup_{x \to l} (c f(x)) = c \limsup_{x \to l} f(x)$. -/
theorem limsup_const_mul_of_nonneg (hc0 : 0 ≤ c)
    (hb : l.IsBoundedUnder (· ≤ ·) f) (hc : l.IsCoboundedUnder (· ≤ ·) f) :
    limsup (fun x ↦ c * f x) l = c * limsup f l :=
  (Monotone.map_limsSup_of_continuousAt (F := l.map f) (f := fun x : ℝ ↦ c * x)
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc0) (continuous_const_mul c).continuousAt hb hc).symm

/-- Let $l$ be a non-bot filter and $c \le 0$. If $f : \alpha \to \mathbb{R}$ is bounded above and
cobounded above along $l$, then $\liminf_{x \to l} (c f(x)) = c \limsup_{x \to l} f(x)$. -/
theorem liminf_const_mul_of_nonpos (hc0 : c ≤ 0)
    (hb : l.IsBoundedUnder (· ≤ ·) f) (hc : l.IsCoboundedUnder (· ≤ ·) f) :
    liminf (fun x ↦ c * f x) l = c * limsup f l :=
  (Antitone.map_limsSup_of_continuousAt (F := l.map f) (f := fun x : ℝ ↦ c * x)
    (fun _ _ h ↦ mul_le_mul_of_nonpos_left h hc0) (continuous_const_mul c).continuousAt hb hc).symm

/-- Let $l$ be a non-bot filter and $c \le 0$. If $f : \alpha \to \mathbb{R}$ is bounded below and
cobounded below along $l$, then $\limsup_{x \to l} (c f(x)) = c \liminf_{x \to l} f(x)$. -/
theorem limsup_const_mul_of_nonpos (hc0 : c ≤ 0)
    (hb : l.IsBoundedUnder (· ≥ ·) f) (hc : l.IsCoboundedUnder (· ≥ ·) f) :
    limsup (fun x ↦ c * f x) l = c * liminf f l :=
  (Antitone.map_limsInf_of_continuousAt (F := l.map f) (f := fun x : ℝ ↦ c * x)
    (fun _ _ h ↦ mul_le_mul_of_nonpos_left h hc0) (continuous_const_mul c).continuousAt hc hb).symm

/-- Let $l$ be a non-bot filter and $c \ge 0$. If $f : \alpha \to \mathbb{R}$ is bounded below and
cobounded below along $l$, then $\liminf_{x \to l} (f(x) c) = (\liminf_{x \to l} f(x)) c$. -/
theorem liminf_mul_const_of_nonneg (hc0 : 0 ≤ c)
    (hb : l.IsBoundedUnder (· ≥ ·) f) (hc : l.IsCoboundedUnder (· ≥ ·) f) :
    liminf (fun x ↦ f x * c) l = liminf f l * c := by
  simpa only [mul_comm] using liminf_const_mul_of_nonneg hc0 hb hc

/-- Let $l$ be a non-bot filter and $c \ge 0$. If $f : \alpha \to \mathbb{R}$ is bounded above and
cobounded above along $l$, then $\limsup_{x \to l} (f(x) c) = (\limsup_{x \to l} f(x)) c$. -/
theorem limsup_mul_const_of_nonneg (hc0 : 0 ≤ c)
    (hb : l.IsBoundedUnder (· ≤ ·) f) (hc : l.IsCoboundedUnder (· ≤ ·) f) :
    limsup (fun x ↦ f x * c) l = limsup f l * c := by
  simpa only [mul_comm] using limsup_const_mul_of_nonneg hc0 hb hc

/-- Let $l$ be a non-bot filter and $c \le 0$. If $f : \alpha \to \mathbb{R}$ is bounded above and
cobounded above along $l$, then $\liminf_{x \to l} (f(x) c) = (\limsup_{x \to l} f(x)) c$. -/
theorem liminf_mul_const_of_nonpos (hc0 : c ≤ 0)
    (hb : l.IsBoundedUnder (· ≤ ·) f) (hc : l.IsCoboundedUnder (· ≤ ·) f) :
    liminf (fun x ↦ f x * c) l = limsup f l * c := by
  simpa only [mul_comm] using liminf_const_mul_of_nonpos hc0 hb hc

/-- Let $l$ be a non-bot filter and $c \le 0$. If $f : \alpha \to \mathbb{R}$ is bounded below and
cobounded below along $l$, then $\limsup_{x \to l} (f(x) c) = (\liminf_{x \to l} f(x)) c$. -/
theorem limsup_mul_const_of_nonpos (hc0 : c ≤ 0)
    (hb : l.IsBoundedUnder (· ≥ ·) f) (hc : l.IsCoboundedUnder (· ≥ ·) f) :
    limsup (fun x ↦ f x * c) l = liminf f l * c := by
  simpa only [mul_comm] using limsup_const_mul_of_nonpos hc0 hb hc

/-- Let $l$ be a non-bot filter. If $f(x) \to c \ge 0$ along $l$ and $g : \alpha \to \mathbb{R}$ is
bounded above and below along $l$, then
$\limsup_{x \to l} (f(x) g(x)) = c \limsup_{x \to l} g(x)$. -/
theorem limsup_mul_of_tendsto_of_nonneg (hf : Tendsto f l (𝓝 c)) (hc0 : 0 ≤ c)
    (hb_le : l.IsBoundedUnder (· ≤ ·) g) (hb_ge : l.IsBoundedUnder (· ≥ ·) g) :
    limsup (fun x ↦ f x * g x) l = c * limsup g l := by
  have h_diff := tendsto_sub_mul_zero_of_isBoundedUnder hf hb_le hb_ge
  have h_neg : Tendsto (fun x ↦ -((f x - c) * g x)) l (𝓝 0) := by
    simpa only [neg_zero] using h_diff.neg
  have h_fg_le := isBoundedUnder_le_mul_of_tendsto hf hb_le hb_ge
  have h_fg_ge := isBoundedUnder_ge_mul_of_tendsto hf hb_le hb_ge
  have h_cg_le := isBoundedUnder_le_mul_of_tendsto (tendsto_const_nhds (x := c)) hb_le hb_ge
  have h_cg_ge := isBoundedUnder_ge_mul_of_tendsto (tendsto_const_nhds (x := c)) hb_le hb_ge
  have h_eq1 : (fun x ↦ f x * g x) = (fun x ↦ (f x - c) * g x) + fun x ↦ c * g x :=
    funext fun x ↦ by dsimp only [Pi.add_apply]; ring
  have h_eq2 : (fun x ↦ c * g x) = (fun x ↦ -((f x - c) * g x)) + fun x ↦ f x * g x :=
    funext fun x ↦ by dsimp only [Pi.add_apply]; ring
  refine le_antisymm ?_ ?_
  · calc
      limsup (fun x ↦ f x * g x) l ≤
          limsup (fun x ↦ (f x - c) * g x) l + limsup (fun x ↦ c * g x) l := by
        rw [h_eq1]
        exact limsup_add_le h_diff.isBoundedUnder_ge h_diff.isBoundedUnder_le
          h_cg_ge.isCoboundedUnder_le h_cg_le
      _ = c * limsup g l := by
        rw [h_diff.limsup_eq, zero_add,
          limsup_const_mul_of_nonneg hc0 hb_le hb_ge.isCoboundedUnder_le]
  · calc
      c * limsup g l = limsup (fun x ↦ c * g x) l :=
        (limsup_const_mul_of_nonneg hc0 hb_le hb_ge.isCoboundedUnder_le).symm
      _ ≤ limsup (fun x ↦ -((f x - c) * g x)) l + limsup (fun x ↦ f x * g x) l := by
        rw [h_eq2]
        exact limsup_add_le h_neg.isBoundedUnder_ge h_neg.isBoundedUnder_le
          h_fg_ge.isCoboundedUnder_le h_fg_le
      _ = limsup (fun x ↦ f x * g x) l := by rw [h_neg.limsup_eq, zero_add]

/-- Let $l$ be a non-bot filter. If $f(x) \to c \ge 0$ along $l$ and $g : \alpha \to \mathbb{R}$ is
bounded above and below along $l$, then
$\liminf_{x \to l} (f(x) g(x)) = c \liminf_{x \to l} g(x)$. -/
theorem liminf_mul_of_tendsto_of_nonneg (hf : Tendsto f l (𝓝 c)) (hc0 : 0 ≤ c)
    (hb_le : l.IsBoundedUnder (· ≤ ·) g) (hb_ge : l.IsBoundedUnder (· ≥ ·) g) :
    liminf (fun x ↦ f x * g x) l = c * liminf g l := by
  have h_eq : (fun x ↦ f x * g x) = -fun x ↦ f x * -g x :=
    funext fun x ↦ by dsimp only [Pi.neg_apply]; ring
  rw [h_eq, liminf_neg (isBoundedUnder_le_mul_of_tendsto hf (isBoundedUnder_le_neg.mpr hb_ge)
      (isBoundedUnder_ge_neg.mpr hb_le))
    (isBoundedUnder_ge_mul_of_tendsto hf (isBoundedUnder_le_neg.mpr hb_ge)
      (isBoundedUnder_ge_neg.mpr hb_le)).isCoboundedUnder_le,
    limsup_mul_of_tendsto_of_nonneg hf hc0 (isBoundedUnder_le_neg.mpr hb_ge)
      (isBoundedUnder_ge_neg.mpr hb_le),
    limsup_neg_eq_neg_liminf hb_ge hb_le.isCoboundedUnder_ge, mul_neg, neg_neg]

/-- Let $l$ be a non-bot filter. If $f(x) \to c \le 0$ along $l$ and $g : \alpha \to \mathbb{R}$ is
bounded above and below along $l$, then
$\limsup_{x \to l} (f(x) g(x)) = c \liminf_{x \to l} g(x)$. -/
theorem limsup_mul_of_tendsto_of_nonpos (hf : Tendsto f l (𝓝 c)) (hc0 : c ≤ 0)
    (hb_le : l.IsBoundedUnder (· ≤ ·) g) (hb_ge : l.IsBoundedUnder (· ≥ ·) g) :
    limsup (fun x ↦ f x * g x) l = c * liminf g l := by
  have h_eq : (fun x ↦ f x * g x) = -fun x ↦ -f x * g x :=
    funext fun x ↦ by dsimp only [Pi.neg_apply]; ring
  rw [h_eq, limsup_neg (isBoundedUnder_ge_mul_of_tendsto hf.neg hb_le hb_ge)
      (isBoundedUnder_le_mul_of_tendsto hf.neg hb_le hb_ge).isCoboundedUnder_ge,
    liminf_mul_of_tendsto_of_nonneg hf.neg (neg_nonneg.mpr hc0) hb_le hb_ge, neg_mul, neg_neg]

/-- Let $l$ be a non-bot filter. If $f(x) \to c \le 0$ along $l$ and $g : \alpha \to \mathbb{R}$ is
bounded above and below along $l$, then
$\liminf_{x \to l} (f(x) g(x)) = c \limsup_{x \to l} g(x)$. -/
theorem liminf_mul_of_tendsto_of_nonpos (hf : Tendsto f l (𝓝 c)) (hc0 : c ≤ 0)
    (hb_le : l.IsBoundedUnder (· ≤ ·) g) (hb_ge : l.IsBoundedUnder (· ≥ ·) g) :
    liminf (fun x ↦ f x * g x) l = c * limsup g l := by
  have h_eq : (fun x ↦ f x * g x) = -fun x ↦ -f x * g x :=
    funext fun x ↦ by dsimp only [Pi.neg_apply]; ring
  rw [h_eq, liminf_neg (isBoundedUnder_le_mul_of_tendsto hf.neg hb_le hb_ge)
      (isBoundedUnder_ge_mul_of_tendsto hf.neg hb_le hb_ge).isCoboundedUnder_le,
    limsup_mul_of_tendsto_of_nonneg hf.neg (neg_nonneg.mpr hc0) hb_le hb_ge, neg_mul, neg_neg]

/-- Let $l$ be a non-bot filter. If $f : \alpha \to \mathbb{R}$ is bounded above and below along
$l$ and $g(x) \to c \ge 0$ along $l$, then
$\limsup_{x \to l} (f(x) g(x)) = (\limsup_{x \to l} f(x)) c$. -/
theorem limsup_mul_of_tendsto_right_of_nonneg (hb_le : l.IsBoundedUnder (· ≤ ·) f)
    (hb_ge : l.IsBoundedUnder (· ≥ ·) f) (hg : Tendsto g l (𝓝 c)) (hc0 : 0 ≤ c) :
    limsup (fun x ↦ f x * g x) l = limsup f l * c := by
  simpa only [mul_comm] using limsup_mul_of_tendsto_of_nonneg hg hc0 hb_le hb_ge

/-- Let $l$ be a non-bot filter. If $f : \alpha \to \mathbb{R}$ is bounded above and below along
$l$ and $g(x) \to c \ge 0$ along $l$, then
$\liminf_{x \to l} (f(x) g(x)) = (\liminf_{x \to l} f(x)) c$. -/
theorem liminf_mul_of_tendsto_right_of_nonneg (hb_le : l.IsBoundedUnder (· ≤ ·) f)
    (hb_ge : l.IsBoundedUnder (· ≥ ·) f) (hg : Tendsto g l (𝓝 c)) (hc0 : 0 ≤ c) :
    liminf (fun x ↦ f x * g x) l = liminf f l * c := by
  simpa only [mul_comm] using liminf_mul_of_tendsto_of_nonneg hg hc0 hb_le hb_ge

/-- Let $l$ be a non-bot filter. If $f : \alpha \to \mathbb{R}$ is bounded above and below along
$l$ and $g(x) \to c \le 0$ along $l$, then
$\limsup_{x \to l} (f(x) g(x)) = (\liminf_{x \to l} f(x)) c$. -/
theorem limsup_mul_of_tendsto_right_of_nonpos (hb_le : l.IsBoundedUnder (· ≤ ·) f)
    (hb_ge : l.IsBoundedUnder (· ≥ ·) f) (hg : Tendsto g l (𝓝 c)) (hc0 : c ≤ 0) :
    limsup (fun x ↦ f x * g x) l = liminf f l * c := by
  simpa only [mul_comm] using limsup_mul_of_tendsto_of_nonpos hg hc0 hb_le hb_ge

/-- Let $l$ be a non-bot filter. If $f : \alpha \to \mathbb{R}$ is bounded above and below along
$l$ and $g(x) \to c \le 0$ along $l$, then
$\liminf_{x \to l} (f(x) g(x)) = (\limsup_{x \to l} f(x)) c$. -/
theorem liminf_mul_of_tendsto_right_of_nonpos (hb_le : l.IsBoundedUnder (· ≤ ·) f)
    (hb_ge : l.IsBoundedUnder (· ≥ ·) f) (hg : Tendsto g l (𝓝 c)) (hc0 : c ≤ 0) :
    liminf (fun x ↦ f x * g x) l = limsup f l * c := by
  simpa only [mul_comm] using liminf_mul_of_tendsto_of_nonpos hg hc0 hb_le hb_ge

/-- Let $l$ be a non-bot filter. If $f(x) \to c \ge 0$ along $l$ and $g(x) \in [a, b]$ eventually
along $l$, then $\limsup_{x \to l} (f(x) g(x)) = c \limsup_{x \to l} g(x)$. -/
theorem limsup_mul_of_tendsto_of_eventually_mem_Icc (hf : Tendsto f l (𝓝 c)) (hc0 : 0 ≤ c)
    (hg : ∀ᶠ x in l, g x ∈ Set.Icc a b) :
    limsup (fun x ↦ f x * g x) l = c * limsup g l :=
  limsup_mul_of_tendsto_of_nonneg hf hc0 (isBoundedUnder_le_of_eventually_mem_Icc hg)
    (isBoundedUnder_ge_of_eventually_mem_Icc hg)

/-- Let $l$ be a non-bot filter. If $f(x) \to c \ge 0$ along $l$ and $g(x) \in [a, b]$ eventually
along $l$, then $\liminf_{x \to l} (f(x) g(x)) = c \liminf_{x \to l} g(x)$. -/
theorem liminf_mul_of_tendsto_of_eventually_mem_Icc (hf : Tendsto f l (𝓝 c)) (hc0 : 0 ≤ c)
    (hg : ∀ᶠ x in l, g x ∈ Set.Icc a b) :
    liminf (fun x ↦ f x * g x) l = c * liminf g l :=
  liminf_mul_of_tendsto_of_nonneg hf hc0 (isBoundedUnder_le_of_eventually_mem_Icc hg)
    (isBoundedUnder_ge_of_eventually_mem_Icc hg)

/-- Let $l$ be a non-bot filter. If $f(x) \to c \le 0$ along $l$ and $g(x) \in [a, b]$ eventually
along $l$, then $\limsup_{x \to l} (f(x) g(x)) = c \liminf_{x \to l} g(x)$. -/
theorem limsup_mul_of_tendsto_of_nonpos_of_eventually_mem_Icc (hf : Tendsto f l (𝓝 c))
    (hc0 : c ≤ 0) (hg : ∀ᶠ x in l, g x ∈ Set.Icc a b) :
    limsup (fun x ↦ f x * g x) l = c * liminf g l :=
  limsup_mul_of_tendsto_of_nonpos hf hc0 (isBoundedUnder_le_of_eventually_mem_Icc hg)
    (isBoundedUnder_ge_of_eventually_mem_Icc hg)

/-- Let $l$ be a non-bot filter. If $f(x) \to c \le 0$ along $l$ and $g(x) \in [a, b]$ eventually
along $l$, then $\liminf_{x \to l} (f(x) g(x)) = c \limsup_{x \to l} g(x)$. -/
theorem liminf_mul_of_tendsto_of_nonpos_of_eventually_mem_Icc (hf : Tendsto f l (𝓝 c))
    (hc0 : c ≤ 0) (hg : ∀ᶠ x in l, g x ∈ Set.Icc a b) :
    liminf (fun x ↦ f x * g x) l = c * limsup g l :=
  liminf_mul_of_tendsto_of_nonpos hf hc0 (isBoundedUnder_le_of_eventually_mem_Icc hg)
    (isBoundedUnder_ge_of_eventually_mem_Icc hg)

/-- Non-vacuity witness on $\mathbb{N} \to \mathbb{R}$ along `Filter.atTop`: the oscillating
sequence $g(n) = (-1)^n \in [-1, 1]$ satisfies $\liminf g = -1 < 1 = \limsup g$, and scaling by
the non-constant sequence $f(n) = -2 + (n + 1)^{-1} \to -2 \le 0$ yields
$\liminf(f g) = -2 < 2 = \limsup(f g)$. -/
theorem exists_liminf_lt_limsup_mul_of_tendsto_nonpos_real :
    ∃ f g : ℕ → ℝ, f 0 ≠ -2 ∧ Tendsto f atTop (𝓝 (-2)) ∧
      (∀ n, g n ∈ Set.Icc (-1 : ℝ) 1) ∧ liminf g atTop = -1 ∧ limsup g atTop = 1 ∧
      liminf (fun n ↦ f n * g n) atTop = -2 ∧ limsup (fun n ↦ f n * g n) atTop = 2 := by
  let f : ℕ → ℝ := fun n ↦ -2 + ((n + 1 : ℕ) : ℝ)⁻¹
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  have hf : Tendsto f atTop (𝓝 (-2)) := by
    have h_cast : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop :=
      tendsto_atTop.2 fun b ↦
        let ⟨n, hn⟩ := exists_nat_ge b
        eventually_atTop.2 ⟨n, fun _ hm ↦ hn.trans (Nat.cast_le.2 hm)⟩
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (h_cast.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
    simpa only [add_zero] using (tendsto_const_nhds (x := (-2 : ℝ))).add h0
  have hg_mem : ∀ n : ℕ, g n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦
    abs_le.mp (by dsimp only [g]; rw [abs_pow, abs_neg, abs_one, one_pow])
  have hg_ev : ∀ᶠ n : ℕ in atTop, g n ∈ Set.Icc (-1 : ℝ) 1 := Eventually.of_forall hg_mem
  have hg_inf : liminf g atTop = -1 := by
    refine le_antisymm ?_ (le_liminf_of_eventually_mem_Icc hg_ev)
    refine liminf_le_of_frequently_le (frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, ?_⟩)
      (isBoundedUnder_ge_of_eventually_mem_Icc hg_ev)
    dsimp only [g]
    rw [pow_add, pow_mul]
    norm_num
  have hg_sup : limsup g atTop = 1 := by
    refine le_antisymm (limsup_le_of_eventually_mem_Icc hg_ev) ?_
    refine le_limsup_of_frequently_le (frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, ?_⟩)
      (isBoundedUnder_le_of_eventually_mem_Icc hg_ev)
    dsimp only [g]
    rw [pow_mul]
    norm_num
  refine ⟨f, g, ?_, hf, hg_mem, hg_inf, hg_sup, ?_, ?_⟩
  · dsimp only [f]
    norm_num
  · rw [liminf_mul_of_tendsto_of_nonpos_of_eventually_mem_Icc hf (by norm_num) hg_ev, hg_sup]
    norm_num
  · rw [limsup_mul_of_tendsto_of_nonpos_of_eventually_mem_Icc hf (by norm_num) hg_ev, hg_inf]
    norm_num

end Filter

end RealMulScaling
