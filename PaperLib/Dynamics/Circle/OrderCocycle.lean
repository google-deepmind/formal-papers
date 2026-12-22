module

public import PaperLib.Dynamics.Circle.MonotoneMap
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Circle Quotient Metric, Orientation-Preserving Homeomorphisms, and Circular Order Cocycles

Metric, topological, and order-theoretic foundations of circle homeomorphisms on `UnitAddCircle`
and integer-valued circular order $2$-cocycles, with dense rotation criteria and bridges to
`CircularOrder`, `AddCircle.instCircularOrder`, `Order.Circular.CircleOrderEquiv`, and `Homeomorph`.

## Main declarations
- `UnitAddCircle.isLeast_dist_coe`, `UnitAddCircle.dist_coe_eq_min`,
  `UnitAddCircle.denseRange_zsmul_coe_iff`: quotient metric and dense irrational rotation orbits.
- `Dynamics.IsPositivelyOrientedTriple`, `Dynamics.IsCyclicallyOrderedTuple`, `Dynamics.circleIcc`,
  `Dynamics.circleIoo`, `Dynamics.IsOrientationPreservingCircleHomeo`, `Dynamics.circleSqMap`:
  cyclic orientation, circle arcs, and linear/nonlinear orientation-preserving homeomorphisms.
- `Dynamics.isPositivelyOrientedTriple_iff_sbtw`, `UnitAddCircle.instCircularOrder_eq`,
  `Dynamics.IsOrientationPreservingCircleHomeo.circleOrderEquiv`: circular-order bridges.
- `Order.Circular.IsCircularOrderCocycle`, `Order.Circular.IsLeftInvariantCircularOrder`,
  `Order.Circular.circularOrderCocycle`, `Order.Circular.circularOrderCocycle_circularOrder`,
  `Order.Circular.circularOrder_circularOrderCocycle`: circular order $2$-cocycles and bijection.

## References

* Eduardo Garibaldi, Irene Inoquio-Renteria, *A Ruelle–Perron–Frobenius theorem for expanding
  circle maps with an indifferent fixed point*, arXiv:2111.12882 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace UnitAddCircle
open Set
/-- For all $x, y \in \mathbb{R}$ and $k \in \mathbb{Z}$, $d(e(x), e(y)) \le |x + k - y|$. -/
theorem dist_coe_le_abs_add_int_sub (x y : ℝ) (k : ℤ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x + k - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  simpa only [Int.cast_neg, sub_neg_eq_add, sub_add_eq_add_sub] using round_le (x - y) (-k)

/-- Canonical quotient projection $\mathbb{R} \to \mathbb{S}$ is uniformly continuous. -/
theorem uniformContinuous_coe : UniformContinuous ((↑) : ℝ → UnitAddCircle) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).uniformContinuous
  simpa only [NNReal.coe_one, one_mul, Int.cast_zero, add_zero, Real.dist_eq] using
    dist_coe_le_abs_add_int_sub x y 0

/-- Two reals have equal projections in `UnitAddCircle` iff their difference is in $\mathbb{Z}$. -/
theorem coe_eq_coe_iff_exists_int_sub (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ k : ℤ, x - y = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]; simp only [zsmul_one, eq_comm]

/-- Projection to `UnitAddCircle` is injective on $S \subseteq \mathbb{R}$ of diameter $< 1$. -/
theorem injOn_coe_of_abs_sub_lt_one {S : Set ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, |x - y| < 1) : InjOn ((↑) : ℝ → UnitAddCircle) S := by
  intro x hx y hy hxy; obtain ⟨k, hk⟩ := (coe_eq_coe_iff_exists_int_sub x y).mp hxy
  have hlt := abs_lt.mp (hk ▸ hS x hx y hy)
  have h1 : (-1 : ℤ) < k := by exact_mod_cast hlt.1
  have h2 : k < (1 : ℤ) := by exact_mod_cast hlt.2
  linarith [hk, (by exact_mod_cast (by omega : k = 0) : (k : ℝ) = 0)]

/-- Projection to `UnitAddCircle` is injective on every half-open interval $[a, a + 1)$. -/
theorem injOn_coe_Ico (a : ℝ) : InjOn ((↑) : ℝ → UnitAddCircle) (Ico a (a + 1)) :=
  injOn_coe_of_abs_sub_lt_one fun _ hx _ hy ↦
    abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- Projection to `UnitAddCircle` is injective on $[a, b]$ whenever $b - a < 1$. -/
theorem injOn_coe_Icc {a b : ℝ} (hab : b - a < 1) :
    InjOn ((↑) : ℝ → UnitAddCircle) (Icc a b) :=
  injOn_coe_of_abs_sub_lt_one fun _ hx _ hy ↦
    abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- Fractional-part formula for `AddCircle.equivIco` on the fundamental domain $[a, a + 1)$. -/
theorem coe_equivIco_coe_apply (a x : ℝ) :
    (AddCircle.equivIco (1 : ℝ) a (x : UnitAddCircle) : ℝ) = a + Int.fract (x - a) := by
  have hmem : a + Int.fract (x - a) ∈ Ico a (a + 1) :=
    ⟨by linarith [Int.fract_nonneg (x - a)], by linarith [Int.fract_lt_one (x - a)]⟩
  have hlin : a + Int.fract (x - a) = x + (-⌊x - a⌋ : ℤ) := by rw [Int.fract]; push_cast; ring
  rw [← AddCircle.equivIco_coe_of_mem hmem]; congr 1; rw [hlin]; simp

/-- `AddCircle.equivIco` gives the unique real representative in $[a, a + 1)$ lifting $z$. -/
theorem eq_equivIco_iff {a y : ℝ} {z : UnitAddCircle} :
    y = (AddCircle.equivIco (1 : ℝ) a z : ℝ) ↔ y ∈ Ico a (a + 1) ∧ (y : UnitAddCircle) = z :=
  ⟨by rintro rfl; exact ⟨(AddCircle.equivIco (1 : ℝ) a z).property, AddCircle.coe_equivIco⟩,
    by rintro ⟨hy, rfl⟩; exact (AddCircle.equivIco_coe_of_mem hy).symm⟩

/-- Distance $d(e(x), e(y))$ equals $|x - y - k|$ for $k = \mathrm{round}(x - y) \in \mathbb{Z}$. -/
theorem exists_int_dist_coe_eq_abs_sub (x y : ℝ) :
    ∃ k : ℤ, dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y - k| :=
  ⟨round (x - y), by rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]⟩

/-- Quotient metric characterization: $d(x, y) = \min\{|x' - y'| : e(x') = x,\, e(y') = y\}$. -/
theorem isLeast_dist_coe (x y : UnitAddCircle) :
    IsLeast {r : ℝ | ∃ x' y' : ℝ, (x' : UnitAddCircle) = x ∧ (y' : UnitAddCircle) = y ∧
      r = |x' - y'|} (dist x y) := by
  induction x using QuotientAddGroup.induction_on with | H x₀ =>
  induction y using QuotientAddGroup.induction_on with | H y₀ =>
  refine ⟨let ⟨k, hk⟩ := exists_int_dist_coe_eq_abs_sub x₀ y₀
    ⟨x₀, y₀ + k, rfl, by simp, by rw [hk]; congr 1; ring⟩, ?_⟩
  rintro r ⟨x', y', hx', hy', rfl⟩
  obtain ⟨k₁, hk₁⟩ := (coe_eq_coe_iff_exists_int_sub x' x₀).mp hx'
  obtain ⟨k₂, hk₂⟩ := (coe_eq_coe_iff_exists_int_sub y' y₀).mp hy'
  have hdiff : x' - y' = x₀ + (k₁ - k₂ : ℤ) - y₀ := by push_cast; linarith
  exact hdiff ▸ dist_coe_le_abs_add_int_sub x₀ y₀ (k₁ - k₂)

/-- Explicit quotient metric on $[0, 1)$: $d(e(x), e(y)) = \min(|x - y|, 1 - |x - y|)$. -/
theorem dist_coe_eq_min {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = min |x - y| (1 - |x - y|) := by
  refine le_antisymm (le_min (by simpa using dist_coe_le_abs_add_int_sub x y 0) ?_) ?_
  · rcases le_total y x with hle | hle
    · refine (dist_coe_le_abs_add_int_sub x y (-1)).trans_eq ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos] <;> push_cast <;> linarith [hx.2, hy.1]
    · refine (dist_coe_le_abs_add_int_sub x y 1).trans_eq ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg] <;> push_cast <;> linarith [hx.1, hy.2]
  · obtain ⟨k, hk⟩ := exists_int_dist_coe_eq_abs_sub x y; rw [hk]
    rcases lt_trichotomy k 0 with hk' | rfl | hk'
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk'
      exact (min_le_right _ _).trans (by cases abs_cases (x - y) <;> cases abs_cases (x - y - k) <;>
        linarith [hx.1, hx.2, hy.1, hy.2])
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
      exact (min_le_right _ _).trans (by cases abs_cases (x - y) <;> cases abs_cases (x - y - k) <;>
        linarith [hx.1, hx.2, hy.1, hy.2])

/-- Piecewise quotient metric on $[0, 1)$: $|x - y|$ if $|x - y| \le 1/2$, else $1 - |x - y|$. -/
theorem dist_coe_eq_ite {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) =
      if |x - y| ≤ 1 / 2 then |x - y| else 1 - |x - y| := by
  rw [dist_coe_eq_min hx hy]; split_ifs with h <;>
    [exact min_eq_left (by linarith); exact min_eq_right (by linarith)]

/-- Kronecker criterion: $n \mapsto n \cdot e(\alpha)$ is dense iff $\alpha$ is irrational. -/
theorem denseRange_zsmul_coe_iff {α : ℝ} :
    DenseRange (fun n : ℤ ↦ n • (α : UnitAddCircle)) ↔ Irrational α := by
  simpa using AddCircle.denseRange_zsmul_coe_iff (a := α) (p := 1)

/-- Positive witness: the integer orbit of $e(\sqrt{2})$ is dense in `UnitAddCircle`. -/
theorem denseRange_zsmul_coe_sqrt_two :
    DenseRange (fun n : ℤ ↦ n • ((√2 : ℝ) : UnitAddCircle)) :=
  denseRange_zsmul_coe_iff.mpr irrational_sqrt_two

/-- Negative witness: the integer orbit of $e(1/2)$ is not dense in `UnitAddCircle`. -/
theorem not_denseRange_zsmul_coe_half :
    ¬ DenseRange (fun n : ℤ ↦ n • ((1 / 2 : ℝ) : UnitAddCircle)) := by
  rw [denseRange_zsmul_coe_iff]; exact fun h ↦ h ⟨1 / 2, by norm_num⟩

end UnitAddCircle

namespace Order.Circular
section CircularOrderBridges
/-- In any `CircularOrder`, `btw a b c` holds iff two entries coincide or `sbtw a b c` holds. -/
theorem btw_iff_eq_or_sbtw {S : Type*} [CircularOrder S] (a b c : S) :
    btw a b c ↔ a = b ∨ b = c ∨ c = a ∨ sbtw a b c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hab : a = b; · exact Or.inl hab
    by_cases hbc : b = c; · exact Or.inr (Or.inl hbc)
    by_cases hca : c = a; · exact Or.inr (Or.inr (Or.inl hca))
    exact Or.inr (Or.inr (Or.inr (sbtw_iff_btw_and_ne.mpr ⟨h, hab, hbc, hca⟩)))
  · rintro (rfl | rfl | rfl | hs)
    exacts [btw_refl_left _ _, btw_refl_right _ _, btw_refl_left_right _ _,
      (sbtw_iff_btw_not_btw.mp hs).1]

/-- A bijection between circularly ordered sets preserves `btw` iff it preserves `sbtw`. -/
theorem preservesCyclicOrder_bijective_iff {S₁ S₂ : Type*} [CircularOrder S₁] [CircularOrder S₂]
    {f : S₁ → S₂} (hf : Function.Bijective f) :
    PreservesCyclicOrder f ↔ ∀ x y z : S₁, sbtw x y z → sbtw (f x) (f y) (f z) := by
  rw [preservesCyclicOrder_iff]; refine ⟨fun h x y z hs ↦ ?_, fun h a b c habc ↦ ?_⟩
  · rcases sbtw_iff_btw_and_ne.mp hs with ⟨habc, hab, hbc, hca⟩
    exact sbtw_iff_btw_and_ne.mpr
      ⟨h habc, hf.injective.ne hab, hf.injective.ne hbc, hf.injective.ne hca⟩
  · rcases (btw_iff_eq_or_sbtw a b c).mp habc with rfl | rfl | rfl | hs
    exacts [btw_refl_left _ _, btw_refl_right _ _, btw_refl_left_right _ _, (h a b c hs).btw]

/-- Two `CircularOrder` structures with identical `btw` and `sbtw` predicates coincide. -/
theorem circularOrder_eq_of_btw_sbtw {α : Type*} (c₁ c₂ : CircularOrder α)
    (hb : ∀ x y z : α, @Btw.btw α c₁.toBtw x y z ↔ @Btw.btw α c₂.toBtw x y z)
    (hs : ∀ x y z : α, @SBtw.sbtw α c₁.toSBtw x y z ↔ @SBtw.sbtw α c₂.toSBtw x y z) :
    c₁ = c₂ := by
  rcases c₁ with @⟨@⟨@⟨⟨b₁⟩, ⟨s₁⟩, _, _, _, _⟩, _⟩, _⟩
  rcases c₂ with @⟨@⟨@⟨⟨b₂⟩, ⟨s₂⟩, _, _, _, _⟩, _⟩, _⟩
  have hb' : b₁ = b₂ := funext fun x ↦ funext fun y ↦ funext fun z ↦ propext (hb x y z)
  have hs' : s₁ = s₂ := funext fun x ↦ funext fun y ↦ funext fun z ↦ propext (hs x y z)
  subst hb' hs'; rfl

end CircularOrderBridges
end Order.Circular

namespace Dynamics
open Function Set
/-- Triple $(x_1, x_2, x_3)$ on `UnitAddCircle` admitting real lifts $a < b < c < a + 1$. -/
def IsPositivelyOrientedTriple (x₁ x₂ x₃ : UnitAddCircle) : Prop :=
  ∃ a b c : ℝ, (a : UnitAddCircle) = x₁ ∧ (b : UnitAddCircle) = x₂ ∧ (c : UnitAddCircle) = x₃ ∧
    a < b ∧ b < c ∧ c < a + 1

/-- Definitional equality for `IsPositivelyOrientedTriple`. -/
lemma isPositivelyOrientedTriple_def (x₁ x₂ x₃ : UnitAddCircle) :
    IsPositivelyOrientedTriple x₁ x₂ x₃ = (∃ a b c : ℝ, (a : UnitAddCircle) = x₁ ∧
      (b : UnitAddCircle) = x₂ ∧ (c : UnitAddCircle) = x₃ ∧ a < b ∧ b < c ∧ c < a + 1) := rfl

/-- Characterization of `IsPositivelyOrientedTriple` by ordered real lifts in `[a, a + 1)`. -/
@[simp, grind =] lemma isPositivelyOrientedTriple_iff (x₁ x₂ x₃ : UnitAddCircle) :
    IsPositivelyOrientedTriple x₁ x₂ x₃ ↔ ∃ a b c : ℝ, (a : UnitAddCircle) = x₁ ∧
      (b : UnitAddCircle) = x₂ ∧ (c : UnitAddCircle) = x₃ ∧ a < b ∧ b < c ∧ c < a + 1 := Iff.rfl

/-- Positive witness: $(e(0), e(1/4), e(1/2))$ on `UnitAddCircle` is positively oriented. -/
theorem isPositivelyOrientedTriple_zero_quarter_half :
    IsPositivelyOrientedTriple ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)
      ((1 / 2 : ℝ) : UnitAddCircle) :=
  ⟨0, 1 / 4, 1 / 2, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩

/-- Negative witness: no degenerate triple $(x, x, y)$ is positively oriented. -/
theorem not_isPositivelyOrientedTriple_self (x y : UnitAddCircle) :
    ¬ IsPositivelyOrientedTriple x x y := by
  rintro ⟨a, b, _, rfl, hab_eq, _, hab, _, hbc⟩
  have hba : |b - a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have heq : b = a := UnitAddCircle.injOn_coe_of_abs_sub_lt_one (S := {a, b})
    (by rintro u (rfl | rfl) v (rfl | rfl) <;>
      [simp; simpa [abs_sub_comm] using hba; exact hba; simp]) (by simp) (by simp) hab_eq
  linarith

/-- Positive orientation on `UnitAddCircle` is invariant under cyclic permutation. -/
theorem IsPositivelyOrientedTriple.cyclic_perm {x₁ x₂ x₃ : UnitAddCircle}
    (h : IsPositivelyOrientedTriple x₁ x₂ x₃) : IsPositivelyOrientedTriple x₂ x₃ x₁ := by
  rcases h with ⟨a, b, c, rfl, rfl, rfl, hab, hbc, hca⟩
  exact ⟨b, c, a + 1, rfl, rfl, AddCircle.coe_add_period 1 a, hbc, hca, by linarith⟩

/-- $(n + 1)$-tuple on `UnitAddCircle` admitting strictly increasing lifts in $[a_0, a_0 + 1)$. -/
def IsCyclicallyOrderedTuple {n : ℕ} (x : Fin (n + 1) → UnitAddCircle) : Prop :=
  ∃ a : Fin (n + 1) → ℝ,
    (∀ i, (a i : UnitAddCircle) = x i) ∧ StrictMono a ∧ a (Fin.last n) < a 0 + 1

/-- Definitional equality for `IsCyclicallyOrderedTuple`. -/
lemma isCyclicallyOrderedTuple_def {n : ℕ} (x : Fin (n + 1) → UnitAddCircle) :
    IsCyclicallyOrderedTuple x = (∃ a : Fin (n + 1) → ℝ,
      (∀ i, (a i : UnitAddCircle) = x i) ∧ StrictMono a ∧ a (Fin.last n) < a 0 + 1) := rfl

/-- Characterization of `IsCyclicallyOrderedTuple` by strictly increasing real lifts. -/
@[simp, grind =] lemma isCyclicallyOrderedTuple_iff {n : ℕ} (x : Fin (n + 1) → UnitAddCircle) :
    IsCyclicallyOrderedTuple x ↔ ∃ a : Fin (n + 1) → ℝ,
      (∀ i, (a i : UnitAddCircle) = x i) ∧ StrictMono a ∧ a (Fin.last n) < a 0 + 1 := Iff.rfl

/-- $(x_1, x_2, x_3)$ is positively oriented iff $![x_1, x_2, x_3]$ is cyclically ordered. -/
theorem isPositivelyOrientedTriple_iff_isCyclicallyOrderedTuple (x₁ x₂ x₃ : UnitAddCircle) :
    IsPositivelyOrientedTriple x₁ x₂ x₃ ↔ IsCyclicallyOrderedTuple ![x₁, x₂, x₃] := by
  refine ⟨fun ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩ ↦ ⟨![a, b, c], fun i ↦ ?_,
    fun i j hij ↦ ?_, hca⟩, fun ⟨a, hp, hm, hlt⟩ ↦
      ⟨a 0, a 1, a 2, hp 0, hp 1, hp 2, hm (by decide), hm (by decide), hlt⟩⟩
  · fin_cases i; exacts [ha, hb, hc]
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hab | exact hab.trans hbc | exact hbc

/-- Positive witness: $(e(0), e(1/4), e(1/2))$ on `UnitAddCircle` is cyclically ordered. -/
theorem isCyclicallyOrderedTuple_zero_quarter_half :
    IsCyclicallyOrderedTuple ![((0 : ℝ) : UnitAddCircle), ((1 / 4 : ℝ) : UnitAddCircle),
      ((1 / 2 : ℝ) : UnitAddCircle)] :=
  (isPositivelyOrientedTriple_iff_isCyclicallyOrderedTuple _ _ _).mp
    isPositivelyOrientedTriple_zero_quarter_half

/-- Negative witness: no constant $(n + 2)$-tuple on `UnitAddCircle` is cyclically ordered. -/
theorem not_isCyclicallyOrderedTuple_const {n : ℕ} (z : UnitAddCircle) :
    ¬ IsCyclicallyOrderedTuple (Function.const (Fin (n + 2)) z) := by
  rintro ⟨a, ha_proj, ha_mono, ha_lt⟩
  have h1_le : a 1 ≤ a (Fin.last (n + 1)) := ha_mono.monotone (Fin.le_last 1)
  have hlt : a 0 < a 1 := ha_mono Fin.zero_lt_one
  have habs : |a 1 - a 0| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have heq : a 1 = a 0 := UnitAddCircle.injOn_coe_of_abs_sub_lt_one (S := {a 0, a 1})
    (by rintro u (rfl | rfl) v (rfl | rfl) <;>
      [simp; simpa [abs_sub_comm] using habs; exact habs; simp])
    (by simp) (by simp) ((ha_proj 1).trans (ha_proj 0).symm)
  linarith

/-- Cyclic tuple metric sum inequality: $\sum_{j=0}^{n-1} d(x_j, x_{j+1}) + d(x_n, x_0) \le 1$. -/
theorem IsCyclicallyOrderedTuple.sum_dist_le_one {n : ℕ} {x : Fin (n + 1) → UnitAddCircle}
    (hx : IsCyclicallyOrderedTuple x) :
    (∑ j : Fin n, dist (x j.castSucc) (x j.succ)) + dist (x (Fin.last n)) (x 0) ≤ 1 := by
  rcases hx with ⟨a, ha_proj, ha_mono, ha_lt⟩
  have hstep (j : Fin n) : dist (x j.castSucc) (x j.succ) ≤ a j.succ - a j.castSucc := by
    rw [← ha_proj j.castSucc, ← ha_proj j.succ, dist_comm]
    have hle : a j.castSucc ≤ a j.succ := ha_mono.monotone (Fin.castSucc_le_succ j)
    simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using
      UnitAddCircle.dist_coe_le_abs_add_int_sub (a j.succ) (a j.castSucc) 0
  have hlast : dist (x (Fin.last n)) (x 0) ≤ a 0 + 1 - a (Fin.last n) := by
    rw [← ha_proj (Fin.last n), ← ha_proj 0, dist_comm]
    have h := UnitAddCircle.dist_coe_le_abs_add_int_sub (a 0) (a (Fin.last n)) 1
    push_cast at h; rwa [abs_of_nonneg (by linarith)] at h
  have htel {k : ℕ} (b : Fin (k + 1) → ℝ) :
      (∑ j : Fin k, (b j.succ - b j.castSucc)) = b (Fin.last k) - b 0 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, (Finset.sum_congr rfl fun _ _ ↦ by rfl :
        (∑ i : Fin m, (b i.castSucc.succ - b i.castSucc.castSucc)) =
          ∑ i : Fin m, ((b ∘ Fin.castSucc) i.succ - (b ∘ Fin.castSucc) i.castSucc)),
        ih (b ∘ Fin.castSucc)]
      simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_last]; ring
  linarith [htel a, Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hstep j]

/-- Closed circle arc $[a, b]_{\mathbb{S}} = e([a, b])$ on `UnitAddCircle`. -/
def circleIcc (a b : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Icc a b

/-- Definitional equality for `circleIcc`. -/
lemma circleIcc_def (a b : ℝ) : circleIcc a b = ((↑) : ℝ → UnitAddCircle) '' Icc a b := rfl

/-- Membership criterion for the closed circle arc `circleIcc a b`. -/
@[simp, grind =] lemma mem_circleIcc_iff (a b : ℝ) (z : UnitAddCircle) :
    z ∈ circleIcc a b ↔ ∃ x ∈ Icc a b, (x : UnitAddCircle) = z := Iff.rfl

/-- Open circle arc $(a, b)_{\mathbb{S}} = e((a, b))$ on `UnitAddCircle`. -/
def circleIoo (a b : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo a b

/-- Definitional equality for `circleIoo`. -/
lemma circleIoo_def (a b : ℝ) : circleIoo a b = ((↑) : ℝ → UnitAddCircle) '' Ioo a b := rfl

/-- Membership criterion for the open circle arc `circleIoo a b`. -/
@[simp, grind =] lemma mem_circleIoo_iff (a b : ℝ) (z : UnitAddCircle) :
    z ∈ circleIoo a b ↔ ∃ x ∈ Ioo a b, (x : UnitAddCircle) = z := Iff.rfl

/-- Every closed circle arc $[a, b]_{\mathbb{S}}$ on `UnitAddCircle` is compact. -/
theorem isCompact_circleIcc (a b : ℝ) : IsCompact (circleIcc a b) :=
  isCompact_Icc.image (AddCircle.continuous_mk' 1)

/-- Whenever $b - a \ge 1$, the closed circle arc $[a, b]_{\mathbb{S}}$ covers `UnitAddCircle`. -/
theorem circleIcc_eq_univ_of_one_le {a b : ℝ} (hab : 1 ≤ b - a) : circleIcc a b = univ :=
  eq_univ_iff_forall.mpr fun z ↦ QuotientAddGroup.induction_on z fun x ↦
    ⟨x - ⌊x - a⌋, ⟨by linarith [Int.floor_le (x - a)], by linarith [Int.lt_floor_add_one (x - a)]⟩,
      by simp [sub_eq_add_neg]⟩

/-- Continuous bijection $f : \mathbb{S} \to \mathbb{S}$ preserving positively oriented triples. -/
def IsOrientationPreservingCircleHomeo (f : UnitAddCircle → UnitAddCircle) : Prop :=
  Continuous f ∧ Bijective f ∧ ∀ x₁ x₂ x₃ : UnitAddCircle,
    IsPositivelyOrientedTriple x₁ x₂ x₃ → IsPositivelyOrientedTriple (f x₁) (f x₂) (f x₃)

/-- Definitional equality for `IsOrientationPreservingCircleHomeo`. -/
lemma isOrientationPreservingCircleHomeo_def (f : UnitAddCircle → UnitAddCircle) :
    IsOrientationPreservingCircleHomeo f = (Continuous f ∧ Bijective f ∧
      ∀ x₁ x₂ x₃ : UnitAddCircle, IsPositivelyOrientedTriple x₁ x₂ x₃ →
        IsPositivelyOrientedTriple (f x₁) (f x₂) (f x₃)) := rfl

/-- Characterization of `IsOrientationPreservingCircleHomeo` by continuity, bijectivity, and
preservation of positive triples. -/
@[simp, grind =] lemma isOrientationPreservingCircleHomeo_iff (f : UnitAddCircle → UnitAddCircle) :
    IsOrientationPreservingCircleHomeo f ↔ Continuous f ∧ Bijective f ∧
      ∀ x₁ x₂ x₃ : UnitAddCircle, IsPositivelyOrientedTriple x₁ x₂ x₃ →
        IsPositivelyOrientedTriple (f x₁) (f x₂) (f x₃) := Iff.rfl

/-- Canonical upgrade of an orientation-preserving circle homeomorphism to `≃ₜ`. -/
noncomputable def IsOrientationPreservingCircleHomeo.toHomeomorph {f}
    (hf : IsOrientationPreservingCircleHomeo f) : UnitAddCircle ≃ₜ UnitAddCircle :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf.2.1) hf.1

/-- Definitional equality for `IsOrientationPreservingCircleHomeo.toHomeomorph`. -/
lemma IsOrientationPreservingCircleHomeo.toHomeomorph_def {f}
    (hf : IsOrientationPreservingCircleHomeo f) :
    hf.toHomeomorph = Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf.2.1) hf.1 :=
  rfl

/-- Coercion of `hf.toHomeomorph` to a function recovers `f`. -/
@[simp, grind =] lemma IsOrientationPreservingCircleHomeo.coe_toHomeomorph {f}
    (hf : IsOrientationPreservingCircleHomeo f) : ⇑hf.toHomeomorph = f := rfl

/-- The identity map on `UnitAddCircle` is an orientation-preserving circle homeomorphism. -/
theorem isOrientationPreservingCircleHomeo_id : IsOrientationPreservingCircleHomeo id :=
  ⟨continuous_id, bijective_id, fun _ _ _ h ↦ h⟩

/-- Orientation-preserving circle homeomorphisms are closed under composition. -/
theorem IsOrientationPreservingCircleHomeo.comp {f g : UnitAddCircle → UnitAddCircle}
    (hf : IsOrientationPreservingCircleHomeo f) (hg : IsOrientationPreservingCircleHomeo g) :
    IsOrientationPreservingCircleHomeo (f ∘ g) :=
  ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1, fun x₁ x₂ x₃ h ↦ hf.2.2 _ _ _ (hg.2.2 x₁ x₂ x₃ h)⟩

/-- Negative witness: the constant map to $0$ on `UnitAddCircle` is not orientation-preserving. -/
theorem not_isOrientationPreservingCircleHomeo_const_zero :
    ¬ IsOrientationPreservingCircleHomeo (Function.const UnitAddCircle (0 : UnitAddCircle)) :=
  fun h ↦ by
    have h0 : ((1 / 2 : ℝ) : UnitAddCircle) = (0 : ℝ) := h.2.1.injective rfl
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (1 / 2) 0).mp h0
    have : (0 : ℤ) < k := by exact_mod_cast (by linarith [hk] : (0 : ℝ) < k)
    have : k < (1 : ℤ) := by exact_mod_cast (by linarith [hk] : (k : ℝ) < 1)
    omega

/-- Every rigid rotation $z \mapsto c + z$ on `UnitAddCircle` preserves cyclic orientation. -/
theorem isOrientationPreservingCircleHomeo_addLeft (c : UnitAddCircle) :
    IsOrientationPreservingCircleHomeo (fun z ↦ c + z) := by
  refine ⟨continuous_const.add continuous_id, (Equiv.addLeft c).bijective, fun x₁ x₂ x₃ h ↦ ?_⟩
  induction c using QuotientAddGroup.induction_on with | H r =>
  rcases h with ⟨a, b, d, rfl, rfl, rfl, hab, hbd, hda⟩
  exact ⟨r + a, r + b, r + d, AddCircle.coe_add 1 r a, AddCircle.coe_add 1 r b,
    AddCircle.coe_add 1 r d, by linarith, by linarith, by linarith⟩

/-- Nonlinear circle map on `UnitAddCircle` induced by $x \mapsto e(x^2)$ on $[0, 1)$. -/
noncomputable def circleSqMap : UnitAddCircle → UnitAddCircle :=
  AddCircle.liftIco 1 0 (fun x : ℝ ↦ ((x ^ 2 : ℝ) : UnitAddCircle))

/-- Definitional equality for `circleSqMap`. -/
lemma circleSqMap_def : circleSqMap = AddCircle.liftIco 1 0 (fun x : ℝ ↦ ↑(x ^ 2)) := rfl

/-- Evaluation of `circleSqMap` on `x ∈ [0, 1)` equals `((x ^ 2 : ℝ) : UnitAddCircle)`. -/
@[simp, grind =] lemma circleSqMap_coe {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    circleSqMap (x : UnitAddCircle) = ((x ^ 2 : ℝ) : UnitAddCircle) :=
  AddCircle.liftIco_zero_coe_apply hx

/-- Inverse nonlinear circle map on `UnitAddCircle` induced by $y \mapsto e(\sqrt{y})$. -/
noncomputable def circleSqrtMap : UnitAddCircle → UnitAddCircle :=
  AddCircle.liftIco 1 0 (fun x : ℝ ↦ ((Real.sqrt x : ℝ) : UnitAddCircle))

/-- Definitional equality for `circleSqrtMap`. -/
lemma circleSqrtMap_def : circleSqrtMap = AddCircle.liftIco 1 0 (fun x : ℝ ↦ ↑(√x)) := rfl

/-- Evaluation of `circleSqrtMap` on `x ∈ [0, 1)` equals `((Real.sqrt x : ℝ) : UnitAddCircle)`. -/
@[simp, grind =] lemma circleSqrtMap_coe {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    circleSqrtMap (x : UnitAddCircle) = ((Real.sqrt x : ℝ) : UnitAddCircle) :=
  AddCircle.liftIco_zero_coe_apply hx

/-- `circleSqMap` is distinct from the identity map on `UnitAddCircle` ($e(1/2) \mapsto e(1/4)$). -/
theorem circleSqMap_ne_id : circleSqMap ≠ id := fun h ↦ by
  have hhalf := congr_fun h ((1 / 2 : ℝ) : UnitAddCircle)
  rw [circleSqMap_coe ⟨by norm_num, by norm_num⟩, id,
    UnitAddCircle.coe_eq_coe_iff_exists_int_sub] at hhalf
  rcases hhalf with ⟨k, hk⟩
  have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hk] : (-1 : ℝ) < (k : ℝ))
  have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hk] : (k : ℝ) < (1 : ℝ))
  linarith [hk, (by exact_mod_cast (by omega : k = 0) : (k : ℝ) = 0)]

/-- The nonlinear map `circleSqMap` is an orientation-preserving circle homeomorphism. -/
theorem isOrientationPreservingCircleHomeo_circleSqMap :
    IsOrientationPreservingCircleHomeo circleSqMap := by
  have hcont : Continuous circleSqMap :=
    AddCircle.liftIco_zero_continuous (by simp [AddCircle.coe_period])
      ((AddCircle.continuous_mk' 1).comp (continuous_pow 2)).continuousOn
  have hbij : Bijective circleSqMap := by
    refine Function.bijective_iff_has_inverse.mpr ⟨circleSqrtMap, fun z ↦ ?_, fun z ↦ ?_⟩
    · set x : ℝ := (AddCircle.equivIco 1 0 z : ℝ)
      have hx : x ∈ Ico (0 : ℝ) 1 := by simpa [x] using (AddCircle.equivIco 1 0 z).property
      rw [← AddCircle.coe_equivIco (p := 1) (a := 0) (y := z), circleSqMap_coe hx,
        circleSqrtMap_coe ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩, Real.sqrt_sq hx.1]
    · set y : ℝ := (AddCircle.equivIco 1 0 z : ℝ)
      have hy : y ∈ Ico (0 : ℝ) 1 := by simpa [y] using (AddCircle.equivIco 1 0 z).property
      rw [← AddCircle.coe_equivIco (p := 1) (a := 0) (y := z), circleSqrtMap_coe hy,
        circleSqMap_coe ⟨Real.sqrt_nonneg y, by rw [Real.sqrt_lt' zero_lt_one]; linarith [hy.2]⟩,
        Real.sq_sqrt hy.1]
  refine ⟨hcont, hbij, fun x₁ x₂ x₃ h ↦ ?_⟩
  rcases h with ⟨a, b, d, rfl, rfl, rfl, hab, hbd, hda⟩
  set k : ℤ := ⌊a⌋
  have ha : a - k ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le a), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)⟩
  have hcoe (r : ℝ) (m : ℤ) : ((r - m : ℝ) : UnitAddCircle) = (r : UnitAddCircle) :=
    (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (r - m) r).mpr ⟨-m, by push_cast; ring⟩
  rcases lt_or_ge (d - k) 1 with hd1 | hd1
  · rw [← hcoe a k, ← hcoe b k, ← hcoe d k, circleSqMap_coe ha,
      circleSqMap_coe ⟨by linarith [ha.1], by linarith⟩, circleSqMap_coe ⟨by linarith [ha.1], hd1⟩]
    exact ⟨(a - k) ^ 2, (b - k) ^ 2, (d - k) ^ 2, rfl, rfl, rfl,
      by nlinarith [ha.1], by nlinarith [ha.1], by nlinarith [ha.1]⟩
  · rcases lt_or_ge (b - k) 1 with hb1 | hb1
    · rw [← hcoe a k, ← hcoe b k, ← hcoe d (k + 1), circleSqMap_coe ha,
        circleSqMap_coe ⟨by linarith [ha.1], hb1⟩,
        circleSqMap_coe ⟨by push_cast; linarith, by push_cast; linarith [ha.2]⟩]
      exact ⟨(a - k) ^ 2, (b - k) ^ 2, (d - (k + 1 : ℤ)) ^ 2 + 1, rfl, rfl,
        AddCircle.coe_add_period 1 _, by nlinarith [ha.1],
        by push_cast; nlinarith [ha.1, hb1], by push_cast; nlinarith [ha.1, ha.2]⟩
    · rw [← hcoe a k, ← hcoe b (k + 1), ← hcoe d (k + 1), circleSqMap_coe ha,
        circleSqMap_coe ⟨by push_cast; linarith, by push_cast; linarith [ha.2]⟩,
        circleSqMap_coe ⟨by push_cast; linarith, by push_cast; linarith [ha.2]⟩]
      exact ⟨(a - k) ^ 2, (b - (k + 1 : ℤ)) ^ 2 + 1, (d - (k + 1 : ℤ)) ^ 2 + 1,
        rfl, AddCircle.coe_add_period 1 _, AddCircle.coe_add_period 1 _,
        by push_cast; nlinarith [ha.1, ha.2], by push_cast; nlinarith [hb1],
        by push_cast; nlinarith [ha.1, ha.2]⟩

/-- Positive orientation on `UnitAddCircle` agrees with quotient `sbtw`. -/
theorem isPositivelyOrientedTriple_iff_sbtw (x y z : UnitAddCircle) :
    IsPositivelyOrientedTriple x y z ↔ sbtw x y z := by
  constructor
  · rintro ⟨a, b, c, rfl, rfl, rfl, hab, hbc, hca⟩
    rw [sbtw_iff_btw_not_btw, QuotientAddGroup.btw_coe_iff,
      (toIcoMod_eq_self zero_lt_one).mpr ⟨hab.le, hbc.trans hca⟩,
      (toIocMod_eq_self zero_lt_one).mpr ⟨hab.trans hbc, hca.le⟩]
    refine ⟨hbc.le, ?_⟩
    rw [← AddCircle.coe_add_period 1 a, ← AddCircle.coe_add_period 1 b,
      QuotientAddGroup.btw_coe_iff,
      (toIcoMod_eq_self zero_lt_one).mpr ⟨by linarith, by linarith⟩,
      (toIocMod_eq_self zero_lt_one).mpr ⟨hca, by linarith⟩]
    linarith
  · induction x using QuotientAddGroup.induction_on with | H x₀ =>
    induction y using QuotientAddGroup.induction_on with | H y₀ =>
    induction z using QuotientAddGroup.induction_on with | H z₀ =>
    intro hs; obtain ⟨hbtw, hnot⟩ := sbtw_iff_btw_not_btw.mp hs
    have hle := QuotientAddGroup.btw_coe_iff.mp hbtw
    set b := toIcoMod zero_lt_one x₀ y₀; set c := toIocMod zero_lt_one x₀ z₀
    have hb_mem : b ∈ Ico x₀ (x₀ + 1) := toIcoMod_mem_Ico zero_lt_one x₀ y₀
    have hc_mem : c ∈ Ioc x₀ (x₀ + 1) := toIocMod_mem_Ioc zero_lt_one x₀ z₀
    have hb_coe : (b : UnitAddCircle) = (y₀ : UnitAddCircle) :=
      (UnitAddCircle.coe_eq_coe_iff_exists_int_sub b y₀).mpr
        ⟨-toIcoDiv zero_lt_one x₀ y₀, by simp [b, toIcoMod_sub_self]⟩
    have hc_coe : (c : UnitAddCircle) = (z₀ : UnitAddCircle) :=
      (UnitAddCircle.coe_eq_coe_iff_exists_int_sub c z₀).mpr
        ⟨-toIocDiv zero_lt_one x₀ z₀, by simp [c, toIocMod_sub_self]⟩
    have hab : x₀ < b := lt_of_le_of_ne hb_mem.1 fun h ↦ hnot (hb_coe ▸ h ▸ btw_refl_right _ _)
    have hbc : b < c := lt_of_le_of_ne hle fun h ↦ hnot (hb_coe ▸ hc_coe ▸ h ▸ btw_refl_left _ _)
    have hca : c < x₀ + 1 := lt_of_le_of_ne hc_mem.2 fun h ↦ hnot (by
      rw [← hc_coe, h, AddCircle.coe_add_period]; exact btw_refl_left_right _ _)
    exact ⟨x₀, b, c, rfl, hb_coe, hc_coe, hab, hbc, hca⟩

attribute [local instance] LinearOrder.toCircularOrder in
private lemma addCircle_instCircularOrder_sbtw_iff (x y z : UnitAddCircle) :
    @SBtw.sbtw UnitAddCircle AddCircle.instCircularOrder.toSBtw x y z ↔
      sbtw (AddCircle.equivIco (1 : ℝ) 0 x) (AddCircle.equivIco (1 : ℝ) 0 y)
        (AddCircle.equivIco (1 : ℝ) 0 z) := Iff.rfl

attribute [local instance] LinearOrder.toCircularOrder in
private lemma isPositivelyOrientedTriple_of_addCircle_sbtw {x y z : UnitAddCircle}
    (h : @SBtw.sbtw UnitAddCircle AddCircle.instCircularOrder.toSBtw x y z) :
    IsPositivelyOrientedTriple x y z := by
  rw [addCircle_instCircularOrder_sbtw_iff, sbtw_iff] at h
  have hstep {p q r : UnitAddCircle}
      (h1 : AddCircle.equivIco (1 : ℝ) 0 p < AddCircle.equivIco (1 : ℝ) 0 q)
      (h2 : AddCircle.equivIco (1 : ℝ) 0 q < AddCircle.equivIco (1 : ℝ) 0 r) :
      IsPositivelyOrientedTriple p q r :=
    ⟨_, _, _, AddCircle.coe_equivIco, AddCircle.coe_equivIco, AddCircle.coe_equivIco,
      h1, h2, by linarith [(AddCircle.equivIco (1 : ℝ) 0 p).property.1,
        (AddCircle.equivIco (1 : ℝ) 0 r).property.2]⟩
  rcases h with ⟨huv, hvw⟩ | ⟨hvw, hwu⟩ | ⟨hwu, huv⟩
  exacts [hstep huv hvw, (hstep hvw hwu).cyclic_perm.cyclic_perm, (hstep hwu huv).cyclic_perm]

attribute [local instance] LinearOrder.toCircularOrder in
/-- Positive orientation on `UnitAddCircle` agrees with `sbtw` in `AddCircle.instCircularOrder`. -/
theorem isPositivelyOrientedTriple_iff_addCircle_sbtw (x y z : UnitAddCircle) :
    IsPositivelyOrientedTriple x y z ↔
      @SBtw.sbtw UnitAddCircle AddCircle.instCircularOrder.toSBtw x y z := by
  refine ⟨fun h ↦ ?_, isPositivelyOrientedTriple_of_addCircle_sbtw⟩
  have hs := (isPositivelyOrientedTriple_iff_sbtw x y z).mp h
  rcases Order.Circular.sbtw_iff_btw_and_ne.mp hs with ⟨_, hxy, hyz, hzx⟩
  by_contra hnot; rw [addCircle_instCircularOrder_sbtw_iff] at hnot
  have hcba : btw (AddCircle.equivIco (1 : ℝ) 0 z) (AddCircle.equivIco (1 : ℝ) 0 y)
      (AddCircle.equivIco (1 : ℝ) 0 x) := btw_iff_not_sbtw.mpr hnot
  have hscba : @SBtw.sbtw UnitAddCircle AddCircle.instCircularOrder.toSBtw z y x := by
    rw [addCircle_instCircularOrder_sbtw_iff]
    exact Order.Circular.sbtw_iff_btw_and_ne.mpr
      ⟨hcba, (AddCircle.equivIco 1 0).injective.ne hyz.symm,
        (AddCircle.equivIco 1 0).injective.ne hxy.symm,
        (AddCircle.equivIco 1 0).injective.ne hzx.symm⟩
  exact sbtw_asymm hs ((isPositivelyOrientedTriple_iff_sbtw z y x).mp
    (isPositivelyOrientedTriple_of_addCircle_sbtw hscba))

/-- `IsOrientationPreservingCircleHomeo f` iff continuous, bijective, and cyclic-preserving. -/
theorem isOrientationPreservingCircleHomeo_iff_preservesCyclicOrder
    (f : UnitAddCircle → UnitAddCircle) :
    IsOrientationPreservingCircleHomeo f ↔
      Continuous f ∧ Bijective f ∧ Order.Circular.PreservesCyclicOrder f := by
  refine and_congr_right fun _ ↦ and_congr_right fun hbij ↦ ?_
  rw [Order.Circular.preservesCyclicOrder_bijective_iff hbij]
  exact ⟨fun h x y z hs ↦ (isPositivelyOrientedTriple_iff_sbtw _ _ _).mp
    (h x y z ((isPositivelyOrientedTriple_iff_sbtw x y z).mpr hs)),
    fun h x y z hp ↦ (isPositivelyOrientedTriple_iff_sbtw _ _ _).mpr
      (h x y z ((isPositivelyOrientedTriple_iff_sbtw x y z).mp hp))⟩

/-- Every orientation-preserving circle homeomorphism preserves cyclic order on `UnitAddCircle`. -/
theorem IsOrientationPreservingCircleHomeo.preservesCyclicOrder {f}
    (hf : IsOrientationPreservingCircleHomeo f) : Order.Circular.PreservesCyclicOrder f :=
  ((isOrientationPreservingCircleHomeo_iff_preservesCyclicOrder f).mp hf).2.2

/-- `CircleOrderEquiv` induced by an orientation-preserving circle homeomorphism. -/
noncomputable def IsOrientationPreservingCircleHomeo.circleOrderEquiv {f}
    (hf : IsOrientationPreservingCircleHomeo f) :
    Order.Circular.CircleOrderEquiv UnitAddCircle UnitAddCircle :=
  Order.Circular.CircleOrderEquiv.ofPreservesCyclicOrder (Equiv.ofBijective f hf.2.1)
    hf.preservesCyclicOrder

/-- Definitional equality for `IsOrientationPreservingCircleHomeo.circleOrderEquiv`. -/
lemma IsOrientationPreservingCircleHomeo.circleOrderEquiv_def {f}
    (hf : IsOrientationPreservingCircleHomeo f) : hf.circleOrderEquiv =
      Order.Circular.CircleOrderEquiv.ofPreservesCyclicOrder (Equiv.ofBijective f hf.2.1)
        hf.preservesCyclicOrder := rfl

/-- Forward evaluation of `hf.circleOrderEquiv` agrees with `f`. -/
@[simp, grind =] lemma IsOrientationPreservingCircleHomeo.coe_circleOrderEquiv {f}
    (hf : IsOrientationPreservingCircleHomeo f) (x : UnitAddCircle) : hf.circleOrderEquiv x = f x :=
  rfl

/-- Inverse evaluation of `hf.circleOrderEquiv` agrees with `(Equiv.ofBijective f hf.2.1).symm`. -/
@[simp, grind =] lemma IsOrientationPreservingCircleHomeo.circleOrderEquiv_symm_apply {f}
    (hf : IsOrientationPreservingCircleHomeo f) (y : UnitAddCircle) :
    hf.circleOrderEquiv.symm y = (Equiv.ofBijective f hf.2.1).symm y := rfl

end Dynamics

/-- `AddCircle.instCircularOrder` on `UnitAddCircle` equals `QuotientAddGroup.circularOrder`. -/
theorem UnitAddCircle.instCircularOrder_eq :
    AddCircle.instCircularOrder (p := (1 : ℝ)) = QuotientAddGroup.circularOrder := by
  have hsbtw (x y z : UnitAddCircle) :
      @SBtw.sbtw UnitAddCircle AddCircle.instCircularOrder.toSBtw x y z ↔ sbtw x y z :=
    (Dynamics.isPositivelyOrientedTriple_iff_addCircle_sbtw x y z).symm.trans
      (Dynamics.isPositivelyOrientedTriple_iff_sbtw x y z)
  refine Order.Circular.circularOrder_eq_of_btw_sbtw _ _ (fun x y z ↦ ?_) hsbtw
  let c₁ : CircularOrder UnitAddCircle := AddCircle.instCircularOrder
  exact (@btw_iff_not_sbtw UnitAddCircle c₁ x y z).trans
    ((not_congr (hsbtw z y x)).trans
      (@btw_iff_not_sbtw UnitAddCircle QuotientAddGroup.circularOrder x y z).symm)

namespace Order.Circular
section CircularOrderCocycles
variable {G : Type*}
/-- Thick $n$-tuple diagonal $\Delta_n(G) = \{x \in G^n \mid \exists i \ne j,\ x_i = x_j\}$. -/
def tupleDiag (n : ℕ) (G : Type*) : Set (Fin n → G) := {x | ∃ i j : Fin n, i ≠ j ∧ x i = x j}

/-- Definitional equality for `tupleDiag`. -/
lemma tupleDiag_def (n : ℕ) (G : Type*) : tupleDiag n G = {x | ∃ i j, i ≠ j ∧ x i = x j} := rfl

/-- Membership criterion for the thick $n$-tuple diagonal `tupleDiag n G`. -/
@[simp, grind =] lemma mem_tupleDiag_iff {n : ℕ} {x : Fin n → G} :
    x ∈ tupleDiag n G ↔ ∃ i j, i ≠ j ∧ x i = x j := Iff.rfl

/-- A $2$-tuple $(a, b) \in G^2$ belongs to $\Delta_2(G)$ iff $(a, b) \in \mathrm{diagonal}(G)$. -/
theorem mem_tupleDiag_two_iff {a b : G} : ![a, b] ∈ tupleDiag 2 G ↔ (a, b) ∈ Set.diagonal G := by
  rw [mem_tupleDiag_iff, Set.mem_diagonal_iff]
  refine ⟨fun ⟨i, j, hij, heq⟩ ↦ ?_, fun hab ↦ ⟨0, 1, by decide, hab⟩⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact heq | exact heq.symm

/-- Triple thick diagonal $\Delta_3(G) = \{(x, y, z) : x = y \lor y = z \lor x = z\}$. -/
def tripleDiag (G : Type*) : Set (G × G × G) := {t | t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2}

/-- Definitional equality for `tripleDiag`. -/
lemma tripleDiag_def (G : Type*) :
    tripleDiag G = {t | t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2} := rfl

/-- Membership criterion for the triple thick diagonal `tripleDiag G`. -/
@[simp, grind =] lemma mem_tripleDiag_iff {t : G × G × G} :
    t ∈ tripleDiag G ↔ t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2 := Iff.rfl

/-- A $3$-tuple $(x, y, z)$ belongs to $\Delta_3(G)$ iff $(x, y, z) \in \mathrm{tripleDiag}(G)$. -/
theorem mem_tupleDiag_three_iff {x y z : G} :
    ![x, y, z] ∈ tupleDiag 3 G ↔ (x, y, z) ∈ tripleDiag G := by
  rw [mem_tupleDiag_iff, mem_tripleDiag_iff]; refine ⟨fun ⟨i, j, hij, heq⟩ ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · rintro (h | h | h); exacts [⟨0, 1, by decide, h⟩, ⟨1, 2, by decide, h⟩, ⟨0, 2, by decide, h⟩]

/-- Circular order cocycle $\varphi : G^3 \to \{-1, 0, 1\}$ vanishing on `tripleDiag G`. -/
def IsCircularOrderCocycle (φ : G × G × G → ℤ) : Prop :=
  (∀ t : G × G × G, φ t = -1 ∨ φ t = 0 ∨ φ t = 1) ∧
    (∀ t : G × G × G, φ t = 0 ↔ t ∈ tripleDiag G) ∧
    (∀ g₀ g₁ g₂ g₃ : G, φ (g₁, g₂, g₃) - φ (g₀, g₂, g₃) + φ (g₀, g₁, g₃) - φ (g₀, g₁, g₂) = 0)

/-- Definitional equality for `IsCircularOrderCocycle`. -/
lemma isCircularOrderCocycle_def (φ : G × G × G → ℤ) :
    IsCircularOrderCocycle φ = ((∀ t : G × G × G, φ t = -1 ∨ φ t = 0 ∨ φ t = 1) ∧
      (∀ t : G × G × G, φ t = 0 ↔ t ∈ tripleDiag G) ∧
      (∀ g₀ g₁ g₂ g₃ : G,
        φ (g₁, g₂, g₃) - φ (g₀, g₂, g₃) + φ (g₀, g₁, g₃) - φ (g₀, g₁, g₂) = 0)) := rfl

/-- Characterization of `IsCircularOrderCocycle` by values in `{-1, 0, 1}`, diagonal vanishing,
and the $2$-cocycle identity. -/
@[simp, grind =] lemma isCircularOrderCocycle_iff {φ : G × G × G → ℤ} :
    IsCircularOrderCocycle φ ↔ (∀ t : G × G × G, φ t = -1 ∨ φ t = 0 ∨ φ t = 1) ∧
      (∀ t : G × G × G, φ t = 0 ↔ t ∈ tripleDiag G) ∧
      (∀ g₀ g₁ g₂ g₃ : G,
        φ (g₁, g₂, g₃) - φ (g₀, g₂, g₃) + φ (g₀, g₁, g₃) - φ (g₀, g₁, g₂) = 0) := Iff.rfl

/-- Every value of a circular order cocycle $\varphi$ belongs to $\{-1, 0, 1\}$. -/
theorem IsCircularOrderCocycle.val_cases {φ : G × G × G → ℤ} (hφ : IsCircularOrderCocycle φ)
    (t : G × G × G) : φ t = -1 ∨ φ t = 0 ∨ φ t = 1 := hφ.1 t

/-- A circular order cocycle $\varphi$ vanishes on $t \in G^3$ iff $t \in \Delta_3(G)$. -/
theorem IsCircularOrderCocycle.eq_zero_iff {φ : G × G × G → ℤ} (hφ : IsCircularOrderCocycle φ)
    (t : G × G × G) : φ t = 0 ↔ t ∈ tripleDiag G := hφ.2.1 t

/-- The homogeneous $2$-cocycle identity for a circular order cocycle $\varphi$ on $G$. -/
theorem IsCircularOrderCocycle.cocycle {φ : G × G × G → ℤ} (hφ : IsCircularOrderCocycle φ)
    (g₀ g₁ g₂ g₃ : G) :
    φ (g₁, g₂, g₃) - φ (g₀, g₂, g₃) + φ (g₀, g₁, g₃) - φ (g₀, g₁, g₂) = 0 := hφ.2.2 g₀ g₁ g₂ g₃

/-- Circular order cocycle $\varphi$ on $G$ invariant under left multiplication. -/
def IsLeftInvariantCircularOrder [Mul G] (φ : G × G × G → ℤ) : Prop :=
  IsCircularOrderCocycle φ ∧ ∀ h g₀ g₁ g₂ : G, φ (g₀, g₁, g₂) = φ (h * g₀, h * g₁, h * g₂)

/-- Definitional equality for `IsLeftInvariantCircularOrder`. -/
lemma isLeftInvariantCircularOrder_def [Mul G] (φ : G × G × G → ℤ) :
    IsLeftInvariantCircularOrder φ = (IsCircularOrderCocycle φ ∧
      ∀ h g₀ g₁ g₂ : G, φ (g₀, g₁, g₂) = φ (h * g₀, h * g₁, h * g₂)) := rfl

/-- Characterization of `IsLeftInvariantCircularOrder` via cocycle axioms and left invariance. -/
@[simp, grind =] lemma isLeftInvariantCircularOrder_iff [Mul G] {φ : G × G × G → ℤ} :
    IsLeftInvariantCircularOrder φ ↔ IsCircularOrderCocycle φ ∧
      ∀ h g₀ g₁ g₂ : G, φ (g₀, g₁, g₂) = φ (h * g₀, h * g₁, h * g₂) := Iff.rfl

/-- Every left-invariant circular order on $G$ is a circular order cocycle. -/
theorem IsLeftInvariantCircularOrder.isCircularOrderCocycle [Mul G] {φ : G × G × G → ℤ}
    (hφ : IsLeftInvariantCircularOrder φ) : IsCircularOrderCocycle φ := hφ.1

/-- Left-multiplication invariance of a left-invariant circular order $\varphi$ on $G$. -/
theorem IsLeftInvariantCircularOrder.map_mul_left [Mul G] {φ : G × G × G → ℤ}
    (hφ : IsLeftInvariantCircularOrder φ) (h g₀ g₁ g₂ : G) :
    φ (h * g₀, h * g₁, h * g₂) = φ (g₀, g₁, g₂) := (hφ.2 h g₀ g₁ g₂).symm

/-- Negative witness: on `[Nonempty G]`, the constant map $1$ is not a circular order cocycle. -/
theorem not_isCircularOrderCocycle_const_one [Nonempty G] :
    ¬ IsCircularOrderCocycle (Function.const (G × G × G) (1 : ℤ)) := by
  intro h; obtain ⟨g⟩ := ‹Nonempty G›
  have h0 : (1 : ℤ) = 0 := (h.eq_zero_iff (g, g, g)).mpr (Or.inl rfl); omega

/-- Antisymmetry of difference signs: $\mathrm{sgn}(a - b) = -\mathrm{sgn}(b - a)$. -/
theorem sign_sub_swap [DecidableLT ℝ] (a b : ℝ) :
    (SignType.sign (a - b) : ℤ) = -(SignType.sign (b - a) : ℤ) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [sign_neg (sub_neg.mpr hlt), sign_pos (sub_pos.mpr hlt)]; rfl
  · simp
  · rw [sign_pos (sub_pos.mpr hgt), sign_neg (sub_neg.mpr hgt)]; rfl

/-- Coboundary law for $\mathrm{sgn}((t_2 - t_1)(t_3 - t_2)(t_3 - t_1))$ on $\mathbb{R}$. -/
theorem sign_mul_sub_cocycle [DecidableLT ℝ] (t₁ t₂ t₃ : ℝ) :
    (SignType.sign ((t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁)) : ℤ) =
      (SignType.sign (t₃ - t₂) : ℤ) - (SignType.sign (t₃ - t₁) : ℤ) +
        (SignType.sign (t₂ - t₁) : ℤ) := by
  have hp {x y : ℝ} (h : x < y) := sub_pos.mpr h; have hn {x y : ℝ} (h : y < x) := sub_neg.mpr h
  rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
  · rcases lt_trichotomy t₂ t₃ with h23 | rfl | h32
    · rw [sign_pos (mul_pos (mul_pos (hp h12) (hp h23)) (hp (h12.trans h23))), sign_pos (hp h23),
        sign_pos (hp (h12.trans h23)), sign_pos (hp h12)]; rfl
    · simp
    · rcases lt_trichotomy t₁ t₃ with h13 | rfl | h31
      · rw [sign_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hp h12) (hn h32)) (hp h13)),
          sign_neg (hn h32), sign_pos (hp h13), sign_pos (hp h12)]; rfl
      · simp [sign_sub_swap t₁ t₂]
      · rw [sign_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (hp h12) (hn h32)) (hn h31)),
          sign_neg (hn h32), sign_neg (hn h31), sign_pos (hp h12)]; rfl
  · simp
  · rcases lt_trichotomy t₂ t₃ with h23 | rfl | h32
    · rcases lt_trichotomy t₁ t₃ with h13 | rfl | h31
      · rw [sign_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hn h21) (hp h23)) (hp h13)),
          sign_pos (hp h23), sign_pos (hp h13), sign_neg (hn h21)]; rfl
      · simp [sign_sub_swap t₁ t₂]
      · rw [sign_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (hn h21) (hp h23)) (hn h31)),
          sign_pos (hp h23), sign_neg (hn h31), sign_neg (hn h21)]; rfl
    · simp
    · rw [sign_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (hn h21) (hn h32))
        (hn (h32.trans h21))), sign_neg (hn h32), sign_neg (hn (h32.trans h21)), sign_neg (hn h21)]
      rfl

/-- Linear circular order $\varphi_{\mathbb{R}}(x, y, z) = \mathrm{sgn}((y - x)(z - y)(z - x))$. -/
noncomputable def linearCircularOrder (t : ℝ × ℝ × ℝ) : ℤ :=
  (@SignType.sign ℝ _ _ (Classical.decRel _) ((t.2.1 - t.1) * (t.2.2 - t.2.1) * (t.2.2 - t.1)) : ℤ)

/-- Definitional equality for `linearCircularOrder`. -/
lemma linearCircularOrder_def (t : ℝ × ℝ × ℝ) :
    linearCircularOrder t = (@SignType.sign ℝ _ _ (Classical.decRel _)
      ((t.2.1 - t.1) * (t.2.2 - t.2.1) * (t.2.2 - t.1)) : ℤ) := rfl

/-- Evaluation of `linearCircularOrder` using an arbitrary `[DecidableLT ℝ]` instance. -/
@[simp, grind =] lemma linearCircularOrder_apply [DecidableLT ℝ] (t : ℝ × ℝ × ℝ) :
    linearCircularOrder t =
      (SignType.sign ((t.2.1 - t.1) * (t.2.2 - t.2.1) * (t.2.2 - t.1)) : ℤ) := by
  rw [linearCircularOrder_def]; congr 3; exact Subsingleton.elim _ _

/-- `linearCircularOrder` is a circular order cocycle on $\mathbb{R}$. -/
theorem isCircularOrderCocycle_linearCircularOrder :
    IsCircularOrderCocycle linearCircularOrder := by
  classical
  refine ⟨fun ⟨x, y, z⟩ ↦ ?_, fun ⟨x, y, z⟩ ↦ ?_, fun g₀ g₁ g₂ g₃ ↦ by
    simp only [linearCircularOrder_apply, sign_mul_sub_cocycle]; ring⟩
  · rcases lt_trichotomy ((y - x) * (z - y) * (z - x)) 0 with hn | heq | hp <;>
      [exact Or.inl (by rw [linearCircularOrder_apply, sign_neg hn]; rfl);
      exact Or.inr (Or.inl (by rw [linearCircularOrder_apply, heq, sign_zero]; rfl));
      exact Or.inr (Or.inr (by rw [linearCircularOrder_apply, sign_pos hp]; rfl))]
  · rw [linearCircularOrder_apply, mem_tripleDiag_iff]; dsimp only; constructor
    · intro h0; rcases lt_trichotomy ((y - x) * (z - y) * (z - x)) 0 with hn | heq | hp
      · rw [sign_neg hn] at h0; norm_num at h0
      · rcases mul_eq_zero.mp heq with h12 | h13
        · exact (mul_eq_zero.mp h12).imp (fun h ↦ (sub_eq_zero.mp h).symm)
            (fun h ↦ Or.inl (sub_eq_zero.mp h).symm)
        · exact Or.inr (Or.inr (sub_eq_zero.mp h13).symm)
      · rw [sign_pos hp] at h0; norm_num at h0
    · rintro (rfl | rfl | rfl) <;> simp

/-- Positive witness: on `Multiplicative ℝ`, `linearCircularOrder` is left-invariant. -/
theorem isLeftInvariantCircularOrder_multiplicative_real :
    IsLeftInvariantCircularOrder (fun t : Multiplicative ℝ × Multiplicative ℝ × Multiplicative ℝ ↦
      linearCircularOrder (t.1.toAdd, t.2.1.toAdd, t.2.2.toAdd)) := by
  classical
  refine ⟨⟨fun t ↦ isCircularOrderCocycle_linearCircularOrder.val_cases _, fun ⟨x, y, z⟩ ↦ ?_,
    fun g₀ g₁ g₂ g₃ ↦ isCircularOrderCocycle_linearCircularOrder.cocycle _ _ _ _⟩,
    fun h g₀ g₁ g₂ ↦ by simp [toAdd_mul]⟩
  rw [isCircularOrderCocycle_linearCircularOrder.eq_zero_iff]
  simp [tripleDiag_def, Multiplicative.toAdd.injective.eq_iff]

/-- Pullback of `linearCircularOrder` on `Multiplicative ℝ` along $(0\;1)$ on $\mathbb{R}$. -/
noncomputable def swapZeroOneCircularOrder
    (t : Multiplicative ℝ × Multiplicative ℝ × Multiplicative ℝ) : ℤ :=
  linearCircularOrder (@Equiv.swap ℝ (Classical.decEq ℝ) 0 1 t.1.toAdd,
    @Equiv.swap ℝ (Classical.decEq ℝ) 0 1 t.2.1.toAdd,
    @Equiv.swap ℝ (Classical.decEq ℝ) 0 1 t.2.2.toAdd)

/-- Definitional equality for `swapZeroOneCircularOrder`. -/
lemma swapZeroOneCircularOrder_def
    (t : Multiplicative ℝ × Multiplicative ℝ × Multiplicative ℝ) :
    swapZeroOneCircularOrder t =
      linearCircularOrder (@Equiv.swap ℝ (Classical.decEq ℝ) 0 1 t.1.toAdd,
        @Equiv.swap ℝ (Classical.decEq ℝ) 0 1 t.2.1.toAdd,
        @Equiv.swap ℝ (Classical.decEq ℝ) 0 1 t.2.2.toAdd) := rfl

/-- Evaluation of `swapZeroOneCircularOrder` using an arbitrary `[DecidableEq ℝ]` instance. -/
@[simp, grind =] lemma swapZeroOneCircularOrder_apply [DecidableEq ℝ]
    (t : Multiplicative ℝ × Multiplicative ℝ × Multiplicative ℝ) :
    swapZeroOneCircularOrder t =
      linearCircularOrder (Equiv.swap 0 1 t.1.toAdd, Equiv.swap 0 1 t.2.1.toAdd,
        Equiv.swap 0 1 t.2.2.toAdd) := by
  rw [swapZeroOneCircularOrder_def, Subsingleton.elim (Classical.decEq ℝ) ‹DecidableEq ℝ›]

/-- `swapZeroOneCircularOrder` is a circular order cocycle on `Multiplicative ℝ`. -/
theorem isCircularOrderCocycle_swapZeroOneCircularOrder :
    IsCircularOrderCocycle swapZeroOneCircularOrder := by
  classical
  refine ⟨fun _ ↦ isCircularOrderCocycle_linearCircularOrder.val_cases _, fun ⟨_, _, _⟩ ↦ ?_,
    fun _ _ _ _ ↦ isCircularOrderCocycle_linearCircularOrder.cocycle _ _ _ _⟩
  rw [swapZeroOneCircularOrder_apply, isCircularOrderCocycle_linearCircularOrder.eq_zero_iff]
  simp [tripleDiag_def, (Equiv.swap (0 : ℝ) 1).injective.eq_iff,
    Multiplicative.toAdd.injective.eq_iff]

/-- Negative witness: `swapZeroOneCircularOrder` on `Multiplicative ℝ` is not left-invariant. -/
theorem not_isLeftInvariantCircularOrder_swapZeroOneCircularOrder :
    ¬ IsLeftInvariantCircularOrder swapZeroOneCircularOrder := by
  classical
  rintro ⟨_, hinv⟩; have h := hinv (.ofAdd 2) (.ofAdd 0) (.ofAdd 1) (.ofAdd 2)
  simp only [swapZeroOneCircularOrder_apply, toAdd_mul, toAdd_ofAdd, add_zero] at h
  have h21 : (2 : ℝ) + 1 = 3 := by norm_num
  have h22 : (2 : ℝ) + 2 = 4 := by norm_num
  rw [h21, h22, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 1),
    Equiv.swap_apply_of_ne_of_ne (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 1),
    Equiv.swap_apply_of_ne_of_ne (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 1),
    linearCircularOrder_apply, linearCircularOrder_apply,
    sign_neg (by norm_num), sign_pos (by norm_num)] at h
  norm_num at h

/-- Antisymmetry of a circular order cocycle in its first two arguments. -/
theorem IsCircularOrderCocycle.swap_fst_snd {φ : G × G × G → ℤ} (hφ : IsCircularOrderCocycle φ)
    (x y z : G) : φ (y, x, z) = -φ (x, y, z) := by
  have h1 := hφ.cocycle x x y z; have h2 := hφ.cocycle y x y z
  have hx : φ (x, x, z) = 0 := (hφ.eq_zero_iff _).mpr (Or.inl rfl)
  have hx2 : φ (x, x, y) = 0 := (hφ.eq_zero_iff _).mpr (Or.inl rfl)
  have hy : φ (y, y, z) = 0 := (hφ.eq_zero_iff _).mpr (Or.inl rfl)
  have hy2 : φ (y, x, y) = 0 := (hφ.eq_zero_iff _).mpr (Or.inr (Or.inr rfl)); omega

/-- Antisymmetry of a circular order cocycle in its last two arguments. -/
theorem IsCircularOrderCocycle.swap_snd_thd {φ : G × G × G → ℤ} (hφ : IsCircularOrderCocycle φ)
    (x y z : G) : φ (x, z, y) = -φ (x, y, z) := by
  have h1 := hφ.cocycle x y z y; have h2 := hφ.cocycle x z y z
  have hy : φ (y, z, y) = 0 := (hφ.eq_zero_iff _).mpr (Or.inr (Or.inr rfl))
  have hy2 : φ (x, y, y) = 0 := (hφ.eq_zero_iff _).mpr (Or.inr (Or.inl rfl))
  have hz : φ (z, y, z) = 0 := (hφ.eq_zero_iff _).mpr (Or.inr (Or.inr rfl))
  have hz2 : φ (x, z, z) = 0 := (hφ.eq_zero_iff _).mpr (Or.inr (Or.inl rfl)); omega

/-- Cyclic invariance of a circular order cocycle: $\varphi(y, z, x) = \varphi(x, y, z)$. -/
theorem IsCircularOrderCocycle.cyclic {φ : G × G × G → ℤ} (hφ : IsCircularOrderCocycle φ)
    (x y z : G) : φ (y, z, x) = φ (x, y, z) := by
  rw [hφ.swap_snd_thd y x z, hφ.swap_fst_snd x y z, neg_neg]

/-- Reversal antisymmetry of a circular order cocycle: $\varphi(z, y, x) = -\varphi(x, y, z)$. -/
theorem IsCircularOrderCocycle.reverse {φ : G × G × G → ℤ} (hφ : IsCircularOrderCocycle φ)
    (x y z : G) : φ (z, y, x) = -φ (x, y, z) := by
  rw [hφ.swap_fst_snd y z x, hφ.cyclic x y z]

/-- Betweenness `CircularOrder` canonically induced by a circular order cocycle $\varphi$. -/
@[instance_reducible] def IsCircularOrderCocycle.circularOrder {φ : G × G × G → ℤ}
    (hφ : IsCircularOrderCocycle φ) : CircularOrder G where
  btw a b c := φ (a, b, c) ≥ 0
  sbtw a b c := φ (a, b, c) = 1
  btw_refl a := by rw [(hφ.eq_zero_iff (a, a, a)).mpr (Or.inl rfl)]
  btw_cyclic_left {a b c} habc := by rw [hφ.cyclic a b c]; exact habc
  sbtw_iff_btw_not_btw {a b c} := by
    rcases hφ.val_cases (a, b, c) with h | h | h <;> have hr := hφ.reverse a b c <;> omega
  sbtw_trans_left {a b c d} habc hbdcs := by
    have hbcd : φ (b, c, d) = -1 := by have h := hφ.swap_snd_thd b d c; omega
    have hc := hφ.cocycle a b c d
    rcases hφ.val_cases (a, c, d) with h1 | h1 | h1 <;>
      rcases hφ.val_cases (a, b, d) with h2 | h2 | h2 <;>
      have hs := hφ.swap_snd_thd a d c <;> omega
  btw_antisymm {a b c} habc hcba := by
    have h0 : φ (a, b, c) = 0 := by have hr := hφ.reverse a b c; omega
    rcases (hφ.eq_zero_iff (a, b, c)).mp h0 with hab | hbc | hac
    exacts [Or.inl hab, Or.inr (Or.inl hbc), Or.inr (Or.inr hac.symm)]
  btw_total a b c := by have hr := hφ.reverse a b c; omega

variable (G) in
/-- Sign orientation $2$-cocycle $\Phi_G : G^3 \to \{-1, 0, 1\}$ of `[CircularOrder G]`. -/
noncomputable def circularOrderCocycle [CircularOrder G] (t : G × G × G) : ℤ :=
  have := Classical.propDecidable
  if sbtw t.1 t.2.1 t.2.2 then 1 else if sbtw t.2.2 t.2.1 t.1 then -1 else 0

/-- Definitional equality for `circularOrderCocycle`. -/
lemma circularOrderCocycle_def [CircularOrder G] (t : G × G × G) :
    circularOrderCocycle G t =
      (have := Classical.propDecidable
        if sbtw t.1 t.2.1 t.2.2 then 1 else if sbtw t.2.2 t.2.1 t.1 then -1 else 0) := rfl

/-- `circularOrderCocycle G (x, y, z) = 1` iff `sbtw x y z`. -/
theorem circularOrderCocycle_eq_one_iff [CircularOrder G] {x y z : G} :
    circularOrderCocycle G (x, y, z) = 1 ↔ sbtw x y z := by
  classical simp only [circularOrderCocycle_def]; split_ifs with h1 <;> simp [h1]

/-- `circularOrderCocycle G (x, y, z) = -1` iff `sbtw z y x`. -/
theorem circularOrderCocycle_eq_neg_one_iff [CircularOrder G] {x y z : G} :
    circularOrderCocycle G (x, y, z) = -1 ↔ sbtw z y x := by
  classical simp only [circularOrderCocycle_def]; split_ifs with h1 h2
  exacts [⟨by rintro ⟨⟩, fun h2 ↦ absurd h2 (sbtw_asymm h1)⟩, by simp [h2], by simp [h2]]

/-- `circularOrderCocycle G (x, y, z) = 0` iff $(x, y, z) \in \Delta_3(G)$. -/
theorem circularOrderCocycle_eq_zero_iff [CircularOrder G] {x y z : G} :
    circularOrderCocycle G (x, y, z) = 0 ↔ (x, y, z) ∈ tripleDiag G := by
  classical simp only [circularOrderCocycle_def, mem_tripleDiag_iff]; split_ifs with h1 h2
  · refine ⟨by rintro ⟨⟩, ?_⟩; rintro (rfl | rfl | rfl)
    exacts [absurd h1 sbtw_irrefl_left, absurd h1 sbtw_irrefl_right,
      absurd h1 sbtw_irrefl_left_right]
  · refine ⟨by rintro ⟨⟩, ?_⟩; rintro (rfl | rfl | rfl)
    exacts [absurd h2 sbtw_irrefl_right, absurd h2 sbtw_irrefl_left,
      absurd h2 sbtw_irrefl_left_right]
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩; rcases btw_total x y z with hbtw | hbtw
    · rcases (btw_iff_eq_or_sbtw x y z).mp hbtw with rfl | rfl | rfl | hs
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd hs h1]
    · rcases (btw_iff_eq_or_sbtw z y x).mp hbtw with rfl | rfl | rfl | hs
      exacts [Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), absurd hs h2]

/-- Cyclic invariance of `circularOrderCocycle`. -/
theorem circularOrderCocycle_cyclic [CircularOrder G] (x y z : G) :
    circularOrderCocycle G (y, z, x) = circularOrderCocycle G (x, y, z) := by
  classical
  simp only [circularOrderCocycle_def, (⟨sbtw_cyclic_right, sbtw_cyclic_left⟩ : sbtw y z x ↔ _),
    (⟨sbtw_cyclic_left, sbtw_cyclic_right⟩ : sbtw x z y ↔ _)]

/-- Antisymmetry of `circularOrderCocycle` in its last two arguments. -/
theorem circularOrderCocycle_swap_snd_thd [CircularOrder G] (x y z : G) :
    circularOrderCocycle G (x, z, y) = -circularOrderCocycle G (x, y, z) := by
  classical
  have h1 : sbtw x z y ↔ sbtw z y x := ⟨sbtw_cyclic_left, sbtw_cyclic_right⟩
  have h2 : sbtw y z x ↔ sbtw x y z := ⟨sbtw_cyclic_right, sbtw_cyclic_left⟩
  simp only [circularOrderCocycle_def, h1, h2]; split_ifs with ha hb
  exacts [absurd hb (sbtw_asymm ha), rfl, rfl, rfl]

/-- Antisymmetry of `circularOrderCocycle` in its first two arguments. -/
theorem circularOrderCocycle_swap_fst_snd [CircularOrder G] (x y z : G) :
    circularOrderCocycle G (y, x, z) = -circularOrderCocycle G (x, y, z) := by
  rw [← circularOrderCocycle_cyclic y x z, circularOrderCocycle_swap_snd_thd x y z]

private lemma sbtw_or_sbtw_of_ne [CircularOrder G] {a b c : G}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : sbtw a b c ∨ sbtw c b a := by
  rcases btw_total a b c with h | h
  · rcases (btw_iff_eq_or_sbtw a b c).mp h with rfl | rfl | rfl | hs
    exacts [absurd rfl hab, absurd rfl hbc, absurd rfl hca, Or.inl hs]
  · rcases (btw_iff_eq_or_sbtw c b a).mp h with rfl | rfl | rfl | hs
    exacts [absurd rfl hbc.symm, absurd rfl hab.symm, absurd rfl hca.symm, Or.inr hs]

private lemma circularOrderCocycle_coboundary_of_sbtw [CircularOrder G] {g₀ u v : G}
    (h0uv : sbtw g₀ u v) (g₃ : G) :
    circularOrderCocycle G (u, v, g₃) - circularOrderCocycle G (g₀, v, g₃) +
      circularOrderCocycle G (g₀, u, g₃) - circularOrderCocycle G (g₀, u, v) = 0 := by
  have φ0uv : circularOrderCocycle G (g₀, u, v) = 1 := circularOrderCocycle_eq_one_iff.mpr h0uv
  have hz := @circularOrderCocycle_eq_zero_iff G _
  by_cases h30 : g₃ = g₀
  · subst h30; rw [circularOrderCocycle_cyclic, φ0uv, hz.mpr (by simp), hz.mpr (by simp)]; omega
  by_cases h3u : g₃ = u
  · subst h3u; rw [hz.mpr (Or.inr (Or.inr rfl)), circularOrderCocycle_swap_snd_thd, φ0uv,
      hz.mpr (Or.inr (Or.inl rfl))]; omega
  by_cases h3v : g₃ = v
  · subst h3v; rw [hz.mpr (by simp), hz.mpr (by simp)]; omega
  have h0u : g₀ ≠ u := fun e ↦ sbtw_irrefl_left (e ▸ h0uv)
  have huv : u ≠ v := fun e ↦ sbtw_irrefl_right (e ▸ h0uv)
  have h0v : g₀ ≠ v := fun e ↦ sbtw_irrefl_left_right (e ▸ h0uv)
  rcases sbtw_or_sbtw_of_ne h0u (Ne.symm h3u) h30 with h0u3 | h3u0
  · rcases sbtw_or_sbtw_of_ne huv (Ne.symm h3v) h3u with huv3 | h3vu
    · have h0v3 : sbtw g₀ v g₃ := sbtw_trans_left h0u3 huv3
      rw [circularOrderCocycle_eq_one_iff.mpr huv3, circularOrderCocycle_eq_one_iff.mpr h0v3,
        circularOrderCocycle_eq_one_iff.mpr h0u3, φ0uv]; omega
    · rcases sbtw_or_sbtw_of_ne h0v (Ne.symm h3v) h30 with h0v3 | h3v0
      · exfalso
        exact sbtw_asymm h3vu (sbtw_cyclic_left (sbtw_trans_left (sbtw_cyclic_right h0v3) h0uv))
      · rw [circularOrderCocycle_eq_neg_one_iff.mpr h3vu,
          circularOrderCocycle_eq_neg_one_iff.mpr h3v0,
          circularOrderCocycle_eq_one_iff.mpr h0u3, φ0uv]; omega
  · have huv3 : sbtw u v g₃ := sbtw_trans_right (sbtw_cyclic_left h0uv) (sbtw_cyclic_left h3u0)
    have h3v0 : sbtw g₃ v g₀ := sbtw_cyclic_left (sbtw_trans_right (sbtw_cyclic_right h3u0) h0uv)
    rw [circularOrderCocycle_eq_one_iff.mpr huv3, circularOrderCocycle_eq_neg_one_iff.mpr h3v0,
      circularOrderCocycle_eq_neg_one_iff.mpr h3u0, φ0uv]; omega

/-- The sign cocycle `circularOrderCocycle G` satisfies `IsCircularOrderCocycle`. -/
theorem isCircularOrderCocycle_circularOrderCocycle (G : Type*) [CircularOrder G] :
    IsCircularOrderCocycle (circularOrderCocycle G) := by
  refine ⟨fun ⟨x, y, z⟩ ↦ by classical simp only [circularOrderCocycle_def]; split_ifs <;> omega,
    fun ⟨x, y, z⟩ ↦ circularOrderCocycle_eq_zero_iff, fun g₀ g₁ g₂ g₃ ↦ ?_⟩
  have hz := @circularOrderCocycle_eq_zero_iff G _
  by_cases h01 : g₀ = g₁
  · subst h01; rw [hz.mpr (Or.inl rfl), hz.mpr (Or.inl rfl)]; omega
  by_cases h12 : g₁ = g₂
  · subst h12; rw [hz.mpr (Or.inl rfl), hz.mpr (Or.inr (Or.inl rfl))]; omega
  by_cases h02 : g₀ = g₂
  · subst h02; rw [hz.mpr (Or.inl rfl), hz.mpr (Or.inr (Or.inr rfl)),
      circularOrderCocycle_swap_fst_snd]; omega
  rcases sbtw_or_sbtw_of_ne h01 h12 (Ne.symm h02) with h012 | h210
  · exact circularOrderCocycle_coboundary_of_sbtw h012 g₃
  · have hc := circularOrderCocycle_coboundary_of_sbtw (sbtw_cyclic_right h210) g₃
    rw [circularOrderCocycle_swap_fst_snd g₁ g₂ g₃,
      circularOrderCocycle_swap_snd_thd g₀ g₁ g₂] at hc; omega

/-- Round-trip identity: the sign cocycle of `hφ.circularOrder` equals $\varphi$. -/
@[simp] theorem circularOrderCocycle_circularOrder {φ : G × G × G → ℤ}
    (hφ : IsCircularOrderCocycle φ) : @circularOrderCocycle G hφ.circularOrder = φ := by
  funext ⟨x, y, z⟩
  rcases hφ.val_cases (x, y, z) with hn | h0 | hp
  · have hr : @SBtw.sbtw G hφ.circularOrder.toSBtw z y x := by
      have h := hφ.reverse x y z; exact (by omega : φ (z, y, x) = 1)
    rw [hn, (@circularOrderCocycle_eq_neg_one_iff G hφ.circularOrder x y z).mpr hr]
  · have hs : @circularOrderCocycle G hφ.circularOrder (x, y, z) = 0 :=
      (@circularOrderCocycle_eq_zero_iff G hφ.circularOrder x y z).mpr ((hφ.eq_zero_iff _).mp h0)
    rw [h0, hs]
  · have hs : @SBtw.sbtw G hφ.circularOrder.toSBtw x y z := hp
    rw [hp, (@circularOrderCocycle_eq_one_iff G hφ.circularOrder x y z).mpr hs]

/-- Round-trip identity: `(isCircularOrderCocycle_circularOrderCocycle G).circularOrder = inst`. -/
@[simp] theorem circularOrder_circularOrderCocycle (G : Type*) [inst : CircularOrder G] :
    (isCircularOrderCocycle_circularOrderCocycle G).circularOrder = inst := by
  refine circularOrder_eq_of_btw_sbtw _ _ (fun x y z ↦ ?_)
    (fun x y z ↦ @circularOrderCocycle_eq_one_iff G inst x y z)
  let c₁ : CircularOrder G := (isCircularOrderCocycle_circularOrderCocycle G).circularOrder
  have hs : @SBtw.sbtw G c₁.toSBtw z y x ↔ @SBtw.sbtw G inst.toSBtw z y x :=
    @circularOrderCocycle_eq_one_iff G inst z y x
  exact (@btw_iff_not_sbtw G c₁ x y z).trans
    ((not_congr hs).trans (@btw_iff_not_sbtw G inst x y z).symm)

/-- `circularOrderCocycle G` is left-invariant iff left multiplication preserves `sbtw`. -/
theorem isLeftInvariantCircularOrder_circularOrderCocycle_iff [Mul G] [CircularOrder G] :
    IsLeftInvariantCircularOrder (circularOrderCocycle G) ↔
      ∀ h x y z : G, sbtw (h * x) (h * y) (h * z) ↔ sbtw x y z := by
  refine ⟨fun hφ h x y z ↦ ?_,
    fun hinv ↦ ⟨isCircularOrderCocycle_circularOrderCocycle G, fun h x y z ↦ ?_⟩⟩
  · rw [← circularOrderCocycle_eq_one_iff, ← circularOrderCocycle_eq_one_iff, hφ.map_mul_left]
  · classical simp only [circularOrderCocycle_def, hinv h x y z, hinv h z y x]

end CircularOrderCocycles
end Order.Circular
