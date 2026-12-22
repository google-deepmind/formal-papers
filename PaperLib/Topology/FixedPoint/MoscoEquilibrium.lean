/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.KyFanEquilibrium

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Mosco's Equilibrium Alternative

This module formalizes Mosco's mixed equilibrium alternative in arbitrary real topological vector
spaces, coupling two real-valued bifunctions $h \le g$ on a nonempty compact convex set $K$ with an
extended-real convex lower semicontinuous potential $\varphi : E \to \mathrm{EReal}$ via the
Knaster–Kuratowski–Mazurkiewicz intersection theorem on the effective domain
$K \cap \{x \mid \varphi(x) \ne \top\}$. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `FixedPoint.moscoLevelSet`: Mosco sublevel correspondence
  $F_{K, \varphi, g, a}(y) = \{x \in K \mid \varphi(x) + (a - g(x, y)) \le \varphi(y)\}$.

## Main results

- `FixedPoint.isClosed_preimage_moscoLevelSet`, `FixedPoint.isKKMMapOn_moscoLevelSet`: subspace
  closedness and the KKM covering property on $K \cap \{x \mid \varphi(x) \ne \top\}$.
- `FixedPoint.mosco_equilibrium_alternative_on`, `FixedPoint.mosco_equilibrium_alternative`,
  `FixedPoint.mosco_equilibrium_alternative_toReal_on`,
  `FixedPoint.mosco_equilibrium_alternative_toReal`: Mosco's equilibrium alternative on $K$ in
  extended-real and finite `toReal` forms under restricted and global hypotheses on $\varphi$.
- `FixedPoint.exists_mosco_equilibrium_on`, `FixedPoint.exists_mosco_equilibrium`,
  `FixedPoint.exists_mosco_equilibrium_toReal_on`, `FixedPoint.exists_mosco_equilibrium_toReal`:
  unconditional Mosco equilibrium existence when $0 \le h(x, x)$ on
  $K \cap \{x \mid \varphi(x) \ne \top\}$.
- `FixedPoint.mosco_equilibrium_alternative_of_eq_top_compl`,
  `FixedPoint.exists_mosco_equilibrium_of_eq_top_compl`: global-$E$ test-variable quantification
  when $\varphi(y) = \top$ outside $K$.
- `FixedPoint.exists_mosco_equilibrium_Icc_indicator`,
  `FixedPoint.not_mosco_equilibrium_global_without_domain_subset`: positive interval benchmark
  witness and sharpness counterexample refuting global-$E$ quantification when
  $D(\varphi) \not\subseteq K$.

## References

- B. Knaster, C. Kuratowski, and S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für
  n-dimensionale Simplexe* (1929), Fundamenta Mathematicae **14**, 132–137,
  doi:10.4064/fm-14-1-132-137.
- K. Fan, *A minimax inequality and applications* (1972), in *Inequalities III*, 103–113,
  Zbl 0302.49019.
- U. Mosco, *Implicit variational problems and quasi-variational inequalities* (1976), in
  *Nonlinear Operators and the Calculus of Variations*, Lecture Notes in Mathematics **543**,
  Springer, 83–156, doi:10.1007/BFb0079943.
- K. C. Border, *Fixed Point Theorems with Applications to Economics and Game Theory* (1985),
  Cambridge University Press, ISBN 9780521265645, doi:10.1017/cbo9780511625756.
- A. Granas and J. Dugundji, *Fixed Point Theory* (2003), Springer, ISBN 9781441918055,
  doi:10.1007/978-0-387-21593-8.
* Yunru Bai, Nicușor Costea, Shengda Zeng, *Existence results for variational-hemivariational
  inequality systems with nonlinear couplings*, arXiv:2207.07076 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace FixedPoint

section MoscoLevelSet

variable {E : Type*}

/-- Given a subset $K \subseteq E$, a potential $\varphi : E \to \mathrm{EReal}$, a bifunction
$g : E \to E \to \mathbb{R}$, and a scalar $a \in \mathbb{R}$, the Mosco sublevel set on $K$ at
$y \in E$ is
$F_{K, \varphi, g, a}(y) := \{x \in K \mid \varphi(x) + (a - g(x, y)) \le \varphi(y)\}$. -/
@[expose]
def moscoLevelSet (K : Set E) (φ : E → EReal) (g : E → E → ℝ) (a : ℝ) (y : E) : Set E :=
  {x : E | x ∈ K ∧ φ x + ((a - g x y : ℝ) : EReal) ≤ φ y}

/-- Definitional unfolding of `moscoLevelSet`. -/
lemma moscoLevelSet_def (K : Set E) (φ : E → EReal) (g : E → E → ℝ) (a : ℝ) (y : E) :
    moscoLevelSet K φ g a y = {x : E | x ∈ K ∧ φ x + ((a - g x y : ℝ) : EReal) ≤ φ y} :=
  rfl

/-- A point $x \in E$ belongs to `moscoLevelSet` on $K$ at $y$ if and only if $x \in K$ and
$\varphi(x) + (a - g(x, y)) \le \varphi(y)$. -/
@[simp, grind =]
lemma mem_moscoLevelSet_iff {K : Set E} {φ : E → EReal} {g : E → E → ℝ} {a : ℝ} {y x : E} :
    x ∈ moscoLevelSet K φ g a y ↔ x ∈ K ∧ φ x + ((a - g x y : ℝ) : EReal) ≤ φ y :=
  Iff.rfl

/-- Every Mosco sublevel set `moscoLevelSet` on $K$ is contained in $K$. -/
lemma moscoLevelSet_subset (K : Set E) (φ : E → EReal) (g : E → E → ℝ) (a : ℝ) (y : E) :
    moscoLevelSet K φ g a y ⊆ K :=
  fun _ hx ↦ hx.1

/-- Intersecting `moscoLevelSet` on $K$ with $K$ leaves it unchanged. -/
@[simp]
lemma moscoLevelSet_inter_self (K : Set E) (φ : E → EReal) (g : E → E → ℝ) (a : ℝ) (y : E) :
    moscoLevelSet K φ g a y ∩ K = moscoLevelSet K φ g a y :=
  Set.inter_eq_self_of_subset_left (moscoLevelSet_subset K φ g a y)

/-- When $\varphi(x_0)$ is finite ($\varphi(x_0) \ne \bot$ and $\varphi(x_0) \ne \top$) and
$\varphi(y) \ne \bot$, the extended-real inequality $a \le b + \varphi(y) - \varphi(x_0)$ is
equivalent to $a \le b + (\varphi(y)).\mathrm{toReal} - (\varphi(x_0)).\mathrm{toReal}$ whenever
$\varphi(y) \ne \top$. -/
lemma le_coe_add_sub_ereal_iff_toReal {φ : E → EReal} {x₀ y : E} {b a : ℝ}
    (hx₀_bot : φ x₀ ≠ ⊥) (hx₀_top : φ x₀ ≠ ⊤) (hy_bot : φ y ≠ ⊥) :
    (a : EReal) ≤ (b : EReal) + φ y - φ x₀ ↔
      (φ y ≠ ⊤ → a ≤ b + (φ y).toReal - (φ x₀).toReal) := by
  have hx₀_eq : φ x₀ = ((φ x₀).toReal : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
  by_cases hy_top : φ y = ⊤
  · rw [hx₀_eq, hy_top, EReal.coe_add_top, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
    simp
  · have hy_eq : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
    rw [hx₀_eq, hy_eq, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact ⟨fun h _ ↦ h, fun h ↦ h (EReal.coe_ne_top _)⟩

/-- If $\varphi : E \to \mathrm{EReal}$ is lower semicontinuous on $K \subseteq E$ and
$x \mapsto g(x, y)$ is upper semicontinuous on $K$, then `moscoLevelSet` at $y$ has closed preimage
in the subspace $K$. -/
lemma isClosed_preimage_moscoLevelSet [TopologicalSpace E] {K : Set E} {φ : E → EReal}
    {g : E → E → ℝ} {a : ℝ} {y : E} (hlsc : LowerSemicontinuousOn φ K)
    (husc : UpperSemicontinuousOn (fun x ↦ g x y) K) :
    IsClosed (((↑) : K → E) ⁻¹' moscoLevelSet K φ g a y) := by
  have hsub : LowerSemicontinuousOn (fun x ↦ ((a - g x y : ℝ) : EReal)) K :=
    (continuous_coe_real_ereal.comp
      (continuous_const.sub continuous_id)).comp_upperSemicontinuousOn_antitone husc
      fun _ _ h ↦ EReal.coe_le_coe_iff.mpr (sub_le_sub_left h a)
  have hsum : LowerSemicontinuousOn (fun x ↦ φ x + ((a - g x y : ℝ) : EReal)) K :=
    hlsc.add' hsub fun _ _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have heq : ((↑) : K → E) ⁻¹' moscoLevelSet K φ g a y =
      (K.domRestrict (fun x ↦ φ x + ((a - g x y : ℝ) : EReal))) ⁻¹' Set.Iic (φ y) := by
    ext x
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.property, hx⟩⟩
  rw [heq]
  exact (lowerSemicontinuous_restrict_iff.mpr hsum).isClosed_preimage (φ y)

/-- KKM covering property for Mosco sublevel sets: let $E$ be a real module, $K \subseteq E$,
$\varphi : E \to \mathrm{EReal}$ satisfy $\varphi(x) \ne \bot$ on $K$ with convex restricted real
epigraph $\{(x, r) \in E \times \mathbb{R} \mid x \in K \land \varphi(x) \le r\}$, and let
$g, h : E \to E \to \mathbb{R}$ and $a \in \mathbb{R}$ satisfy $h(x, y) \le g(x, y)$ on $K$,
convexity of $y \mapsto h(x, y)$ on $K$ for all $x \in K$, and $a \le h(x, x)$ for all
$x \in K \cap \{x \mid \varphi(x) \ne \top\}$. Then `moscoLevelSet` is a KKM map on
$K \cap \{x \mid \varphi(x) \ne \top\}$. -/
theorem isKKMMapOn_moscoLevelSet [AddCommGroup E] [Module ℝ E] {K : Set E} {φ : E → EReal}
    {g h : E → E → ℝ} {a : ℝ} (hbot : ∀ x ∈ K, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | p.1 ∈ K ∧ φ p.1 ≤ (p.2 : EReal)})
    (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y)
    (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (hdiag : ∀ x ∈ K, φ x ≠ ⊤ → a ≤ h x x) :
    IsKKMMapOn (K ∩ {x | φ x ≠ ⊤}) (moscoLevelSet K φ g a) := by
  rw [isKKMMapOn_iff_finset]
  intro A hAX₀ _ z hz
  obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hz
  set z₀ : E := ∑ y ∈ A, w y • y
  -- Step 1: Show `z₀ ∈ K ∩ {x | φ x ≠ ⊤}` by convexity of the restricted epigraph.
  have hepi_mem : ∀ y ∈ A, (y, (φ y).toReal) ∈
      {p : E × ℝ | p.1 ∈ K ∧ φ p.1 ≤ (p.2 : EReal)} := fun y hy ↦
    ⟨(hAX₀ hy).1, EReal.le_coe_toReal (hAX₀ hy).2⟩
  have hcomb := hφ_conv.sum_mem hw₀ hw₁ hepi_mem
  have hcomb_eq : ∑ y ∈ A, w y • (y, (φ y).toReal) = (z₀, ∑ y ∈ A, w y * (φ y).toReal) := by
    ext <;> simp [z₀, Prod.fst_sum, Prod.snd_sum]
  rw [hcomb_eq] at hcomb
  rcases hcomb with ⟨hz₀K, hφz₀_le⟩
  have hz₀_top : φ z₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hφz₀_le
  have hz₀_bot : φ z₀ ≠ ⊥ := hbot z₀ hz₀K
  have hφz₀_real : (φ z₀).toReal ≤ ∑ y ∈ A, w y * (φ y).toReal := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hz₀_top hz₀_bot]
  -- Step 2: Suppose `z₀` avoids every `moscoLevelSet K φ g a y` for `y ∈ A`.
  by_contra hz₀_notMem
  have hlt_all : ∀ y ∈ A, h z₀ y + (φ y).toReal < (φ z₀).toReal + a := by
    intro y hyA
    have hy_notMem : z₀ ∉ moscoLevelSet K φ g a y := fun hmem ↦
      hz₀_notMem (Set.mem_biUnion hyA hmem)
    rw [mem_moscoLevelSet_iff, not_and, not_le] at hy_notMem
    have hlt_ereal := hy_notMem hz₀K
    have hyK : y ∈ K := (hAX₀ hyA).1
    have hy_top : φ y ≠ ⊤ := (hAX₀ hyA).2
    rw [← EReal.coe_toReal hy_top (hbot y hyK), ← EReal.coe_toReal hz₀_top hz₀_bot,
      ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt_ereal
    linarith [hgh z₀ hz₀K y hyK]
  -- Step 3: Average the strict inequalities against Jensen's inequality for `h z₀`.
  obtain ⟨y₁, hy₁A, hwy₁_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hw₁.trans_ne one_ne_zero)
  have hwy₁_pos : 0 < w y₁ := lt_of_le_of_ne (hw₀ y₁ hy₁A) (Ne.symm hwy₁_ne)
  have hsum_lt : ∑ y ∈ A, w y * (h z₀ y + (φ y).toReal) <
      ∑ y ∈ A, w y * ((φ z₀).toReal + a) :=
    Finset.sum_lt_sum
      (fun y hy ↦ mul_le_mul_of_nonneg_left (hlt_all y hy).le (hw₀ y hy))
      ⟨y₁, hy₁A, mul_lt_mul_of_pos_left (hlt_all y₁ hy₁A) hwy₁_pos⟩
  have hsum_rhs : ∑ y ∈ A, w y * ((φ z₀).toReal + a) = (φ z₀).toReal + a := by
    rw [← Finset.sum_mul, hw₁, one_mul]
  have hjensen : h z₀ z₀ ≤ ∑ y ∈ A, w y * h z₀ y := by
    simpa [z₀, smul_eq_mul] using
      (hconv z₀ hz₀K).map_sum_le hw₀ hw₁ fun y hy ↦ (hAX₀ hy).1
  have hsplit : ∑ y ∈ A, w y * (h z₀ y + (φ y).toReal) =
      (∑ y ∈ A, w y * h z₀ y) + ∑ y ∈ A, w y * (φ y).toReal := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  linarith [hdiag z₀ hz₀K hz₀_top]

private lemma convex_restricted_epigraph_of_convex [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {φ : E → EReal} (hK_conv : Convex ℝ K)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | p.1 ∈ K ∧ φ p.1 ≤ (p.2 : EReal)} :=
  fun _ hp _ hq _ _ ha hb hab ↦ ⟨hK_conv hp.1 hq.1 ha hb hab, hφ_conv hp.2 hq.2 ha hb hab⟩

end MoscoLevelSet

section MoscoEquilibriumAlternative

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Mosco's equilibrium alternative on $K$**: let $K$ be a nonempty, compact, and convex subset of
a real topological vector space $E$, let $\varphi : E \to \mathrm{EReal}$ satisfy
$\varphi(x) \ne \bot$ on $K$, convexity of the restricted real epigraph
$\{(x, r) \in E \times \mathbb{R} \mid x \in K \land \varphi(x) \le r\}$, lower semicontinuity on
$K$, and $(K \cap \{x \mid \varphi(x) \ne \top\}) \ne \emptyset$, and let
$g, h : E \to E \to \mathbb{R}$ satisfy $h(x, y) \le g(x, y)$ on $K$, convexity of
$y \mapsto h(x, y)$ on $K$ for each $x \in K$, and upper semicontinuity of $x \mapsto g(x, y)$ on
$K$ for each $y \in K$. Then for every $a \in \mathbb{R}$, either there exists
$x_0 \in K$ with $\varphi(x_0) \ne \top$ such that
$a \le g(x_0, y) + \varphi(y) - \varphi(x_0)$ for all $y \in K$, or there exists $y_0 \in K$ with
$\varphi(y_0) \ne \top$ and $h(y_0, y_0) < a$. -/
theorem mosco_equilibrium_alternative_on {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hbot : ∀ x ∈ K, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | p.1 ∈ K ∧ φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuousOn φ K) (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty)
    (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y) (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K) (a : ℝ) :
    (∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧ ∀ y ∈ K, (a : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀) ∨
      (∃ y₀ ∈ K, φ y₀ ≠ ⊤ ∧ h y₀ y₀ < a) := by
  by_cases hdiag : ∃ y₀ ∈ K, φ y₀ ≠ ⊤ ∧ h y₀ y₀ < a
  · exact Or.inr hdiag
  · left
    have hdiag' : ∀ x ∈ K, φ x ≠ ⊤ → a ≤ h x x := fun x hxK hx_top ↦
      le_of_not_gt fun hlt ↦ hdiag ⟨x, hxK, hx_top, hlt⟩
    have hKKM := isKKMMapOn_moscoLevelSet hbot hφ_conv hgh hconv hdiag'
    obtain ⟨x₀, hx₀K, hx₀F⟩ := hKKM.exists_mem_forall_mem_of_isCompact Set.inter_subset_left
      hK_ne hK_comp hK_conv fun y hy ↦ isClosed_preimage_moscoLevelSet hlsc (husc y hy.1)
    rcases hdom with ⟨y₁, hy₁K, hy₁_top⟩
    have hx₀_le_y₁ := (hx₀F y₁ ⟨hy₁K, hy₁_top⟩).2
    have hx₀_top : φ x₀ ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_add_coe, top_le_iff] at hx₀_le_y₁
      exact hy₁_top hx₀_le_y₁
    have hx₀_bot : φ x₀ ≠ ⊥ := hbot x₀ hx₀K
    refine ⟨x₀, hx₀K, hx₀_top, fun y hyK ↦ ?_⟩
    rw [le_coe_add_sub_ereal_iff_toReal hx₀_bot hx₀_top (hbot y hyK)]
    intro hy_top
    have hmem := (hx₀F y ⟨hyK, hy_top⟩).2
    rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_toReal hy_top (hbot y hyK),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hmem
    linarith

/-- Mosco's equilibrium alternative on $K$ under global properness, epigraph convexity, and lower
semicontinuity hypotheses on $\varphi : E \to \mathrm{EReal}$. -/
theorem mosco_equilibrium_alternative {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hbot : ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty) (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y)
    (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K) (a : ℝ) :
    (∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧ ∀ y ∈ K, (a : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀) ∨
      (∃ y₀ ∈ K, φ y₀ ≠ ⊤ ∧ h y₀ y₀ < a) :=
  mosco_equilibrium_alternative_on hK_ne hK_comp hK_conv (fun x _ ↦ hbot x)
    (convex_restricted_epigraph_of_convex hK_conv hφ_conv) (hlsc.lowerSemicontinuousOn K) hdom
    hgh hconv husc a

/-- Finite `toReal` form of Mosco's equilibrium alternative on $K$: under the hypotheses of
`mosco_equilibrium_alternative_on`, for every $a \in \mathbb{R}$, either there exists $x_0 \in K$
with $\varphi(x_0) \ne \top$ such that
$a \le g(x_0, y) + (\varphi(y)).\mathrm{toReal} - (\varphi(x_0)).\mathrm{toReal}$ whenever
$y \in K$ and $\varphi(y) \ne \top$, or there exists $y_0 \in K$ with $\varphi(y_0) \ne \top$ and
$h(y_0, y_0) < a$. -/
theorem mosco_equilibrium_alternative_toReal_on {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hbot : ∀ x ∈ K, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | p.1 ∈ K ∧ φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuousOn φ K) (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty)
    (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y) (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K) (a : ℝ) :
    (∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧
        ∀ y ∈ K, φ y ≠ ⊤ → a ≤ g x₀ y + (φ y).toReal - (φ x₀).toReal) ∨
      (∃ y₀ ∈ K, φ y₀ ≠ ⊤ ∧ h y₀ y₀ < a) := by
  refine (mosco_equilibrium_alternative_on hK_ne hK_comp hK_conv hbot hφ_conv hlsc hdom
    hgh hconv husc a).imp ?_ id
  rintro ⟨x₀, hx₀K, hx₀_top, hall⟩
  exact ⟨x₀, hx₀K, hx₀_top, fun y hyK ↦
    (le_coe_add_sub_ereal_iff_toReal (hbot x₀ hx₀K) hx₀_top (hbot y hyK)).mp (hall y hyK)⟩

/-- Finite `toReal` form of Mosco's equilibrium alternative on $K$ under global properness,
epigraph convexity, and lower semicontinuity hypotheses on $\varphi$. -/
theorem mosco_equilibrium_alternative_toReal {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hbot : ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty) (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y)
    (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K) (a : ℝ) :
    (∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧
        ∀ y ∈ K, φ y ≠ ⊤ → a ≤ g x₀ y + (φ y).toReal - (φ x₀).toReal) ∨
      (∃ y₀ ∈ K, φ y₀ ≠ ⊤ ∧ h y₀ y₀ < a) :=
  mosco_equilibrium_alternative_toReal_on hK_ne hK_comp hK_conv (fun x _ ↦ hbot x)
    (convex_restricted_epigraph_of_convex hK_conv hφ_conv) (hlsc.lowerSemicontinuousOn K) hdom
    hgh hconv husc a

/-- Mosco equilibrium existence on $K$ under nonnegative diagonal ($a = 0$): when
$0 \le h(x, x)$ for every $x \in K$ with $\varphi(x) \ne \top$, there exists $x_0 \in K$ with
$\varphi(x_0) \ne \top$ satisfying $0 \le g(x_0, y) + \varphi(y) - \varphi(x_0)$ for all
$y \in K$. -/
theorem exists_mosco_equilibrium_on {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hbot : ∀ x ∈ K, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | p.1 ∈ K ∧ φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuousOn φ K) (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty)
    (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y) (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K)
    (hdiag : ∀ x ∈ K, φ x ≠ ⊤ → 0 ≤ h x x) :
    ∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧ ∀ y ∈ K, (0 : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀ := by
  rcases mosco_equilibrium_alternative_on hK_ne hK_comp hK_conv hbot hφ_conv hlsc hdom
    hgh hconv husc 0 with h | ⟨y₀, hy₀K, hy₀_top, hlt⟩
  · exact h
  · exact False.elim ((not_lt_of_ge (hdiag y₀ hy₀K hy₀_top)) hlt)

/-- Mosco equilibrium existence on $K$ under global hypotheses on $\varphi$ and nonnegative
diagonal $0 \le h(x, x)$ on $K \cap \{x \mid \varphi(x) \ne \top\}$. -/
theorem exists_mosco_equilibrium {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hbot : ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty) (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y)
    (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K)
    (hdiag : ∀ x ∈ K, φ x ≠ ⊤ → 0 ≤ h x x) :
    ∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧ ∀ y ∈ K, (0 : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀ :=
  exists_mosco_equilibrium_on hK_ne hK_comp hK_conv (fun x _ ↦ hbot x)
    (convex_restricted_epigraph_of_convex hK_conv hφ_conv) (hlsc.lowerSemicontinuousOn K) hdom
    hgh hconv husc hdiag

/-- Finite `toReal` form of Mosco equilibrium existence on $K$ under nonnegative diagonal: when
$0 \le h(x, x)$ for every $x \in K$ with $\varphi(x) \ne \top$, there exists $x_0 \in K$ with
$\varphi(x_0) \ne \top$ such that
$0 \le g(x_0, y) + (\varphi(y)).\mathrm{toReal} - (\varphi(x_0)).\mathrm{toReal}$ for all
$y \in K$ with $\varphi(y) \ne \top$. -/
theorem exists_mosco_equilibrium_toReal_on {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hbot : ∀ x ∈ K, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | p.1 ∈ K ∧ φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuousOn φ K) (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty)
    (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y) (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K)
    (hdiag : ∀ x ∈ K, φ x ≠ ⊤ → 0 ≤ h x x) :
    ∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧
      ∀ y ∈ K, φ y ≠ ⊤ → 0 ≤ g x₀ y + (φ y).toReal - (φ x₀).toReal := by
  rcases mosco_equilibrium_alternative_toReal_on hK_ne hK_comp hK_conv hbot hφ_conv hlsc hdom
    hgh hconv husc 0 with h | ⟨y₀, hy₀K, hy₀_top, hlt⟩
  · exact h
  · exact False.elim ((not_lt_of_ge (hdiag y₀ hy₀K hy₀_top)) hlt)

/-- Finite `toReal` form of Mosco equilibrium existence on $K$ under global hypotheses on
$\varphi$ and nonnegative diagonal $0 \le h(x, x)$ on $K \cap \{x \mid \varphi(x) \ne \top\}$. -/
theorem exists_mosco_equilibrium_toReal {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hbot : ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty) (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y)
    (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K)
    (hdiag : ∀ x ∈ K, φ x ≠ ⊤ → 0 ≤ h x x) :
    ∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧
      ∀ y ∈ K, φ y ≠ ⊤ → 0 ≤ g x₀ y + (φ y).toReal - (φ x₀).toReal :=
  exists_mosco_equilibrium_toReal_on hK_ne hK_comp hK_conv (fun x _ ↦ hbot x)
    (convex_restricted_epigraph_of_convex hK_conv hφ_conv) (hlsc.lowerSemicontinuousOn K) hdom
    hgh hconv husc hdiag

/-- Global-$E$ specialization of Mosco's equilibrium alternative when the effective domain of
$\varphi$ is contained in $K$ ($\varphi(y) = \top$ for all $y \notin K$): for every
$a \in \mathbb{R}$, either there exists $x_0 \in K$ with $\varphi(x_0) \ne \top$ such that
$a \le g(x_0, y) + \varphi(y) - \varphi(x_0)$ holds for **all** $y \in E$, or there exists
$y_0 \in K$ with $\varphi(y_0) \ne \top$ and $h(y_0, y_0) < a$. -/
theorem mosco_equilibrium_alternative_of_eq_top_compl {K : Set E} {φ : E → EReal}
    {g h : E → E → ℝ} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hbot : ∀ x, φ x ≠ ⊥) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty)
    (hcompl : ∀ y, y ∉ K → φ y = ⊤) (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y)
    (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K) (a : ℝ) :
    (∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧ ∀ y : E, (a : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀) ∨
      (∃ y₀ ∈ K, φ y₀ ≠ ⊤ ∧ h y₀ y₀ < a) := by
  refine (mosco_equilibrium_alternative hK_ne hK_comp hK_conv hbot hφ_conv hlsc hdom
    hgh hconv husc a).imp ?_ id
  rintro ⟨x₀, hx₀K, hx₀_top, hall⟩
  refine ⟨x₀, hx₀K, hx₀_top, fun y ↦ ?_⟩
  by_cases hyK : y ∈ K
  · exact hall y hyK
  · rw [(le_coe_add_sub_ereal_iff_toReal (hbot x₀) hx₀_top (hbot y))]
    exact fun hy_top ↦ False.elim (hy_top (hcompl y hyK))

/-- Global-$E$ Mosco equilibrium existence when $\varphi(y) = \top$ outside $K$ and
$0 \le h(x, x)$ on $K \cap \{x \mid \varphi(x) \ne \top\}$: there exists $x_0 \in K$ with
$\varphi(x_0) \ne \top$ such that $0 \le g(x_0, y) + \varphi(y) - \varphi(x_0)$ for all $y \in E$.
-/
theorem exists_mosco_equilibrium_of_eq_top_compl {K : Set E} {φ : E → EReal}
    {g h : E → E → ℝ} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hbot : ∀ x, φ x ≠ ⊥) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hdom : (K ∩ {x | φ x ≠ ⊤}).Nonempty)
    (hcompl : ∀ y, y ∉ K → φ y = ⊤) (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y)
    (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K)
    (hdiag : ∀ x ∈ K, φ x ≠ ⊤ → 0 ≤ h x x) :
    ∃ x₀ ∈ K, φ x₀ ≠ ⊤ ∧ ∀ y : E, (0 : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀ := by
  rcases mosco_equilibrium_alternative_of_eq_top_compl hK_ne hK_comp hK_conv hbot hφ_conv hlsc
    hdom hcompl hgh hconv husc 0 with h | ⟨y₀, hy₀K, hy₀_top, hlt⟩
  · exact h
  · exact False.elim ((not_lt_of_ge (hdiag y₀ hy₀K hy₀_top)) hlt)

end MoscoEquilibriumAlternative

section IntervalWitnesses

/-- Positive benchmark witness on $[0, 1] \subseteq \mathbb{R}$: for the proper convex lower
semicontinuous indicator-linear potential $\varphi_1(x) = x + I_{[0, 1]}(x)$ (equal to $x$ on
$[0, 1]$ and $\top$ off $[0, 1]$) and $g(x, y) = h(x, y) = y - x$,
`exists_mosco_equilibrium_of_eq_top_compl` produces an equilibrium point $x_0 \in [0, 1]$
satisfying $0 \le g(x_0, y) + \varphi_1(y) - \varphi_1(x_0)$ for all $y \in \mathbb{R}$. -/
theorem exists_mosco_equilibrium_Icc_indicator :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) 1,
      (x₀ : EReal) + (Set.Icc (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) x₀ ≠ ⊤ ∧
      ∀ y : ℝ, (0 : EReal) ≤ ((y - x₀ : ℝ) : EReal) +
        ((y : EReal) + (Set.Icc (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) y) -
        ((x₀ : EReal) + (Set.Icc (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) x₀) := by
  let K : Set ℝ := Set.Icc 0 1
  let φ₁ : ℝ → EReal := fun x ↦ (x : EReal) + Kᶜ.indicator (fun _ ↦ (⊤ : EReal)) x
  have hmem : ∀ {x : ℝ}, x ∈ K → φ₁ x = (x : EReal) := fun hx ↦ by simp [φ₁, hx]
  have hnotMem : ∀ {x : ℝ}, x ∉ K → φ₁ x = ⊤ := fun hx ↦ by simp [φ₁, hx]
  have hbot : ∀ x : ℝ, φ₁ x ≠ ⊥ := fun x ↦ by
    by_cases hx : x ∈ K
    · rw [hmem hx]; exact EReal.coe_ne_bot x
    · rw [hnotMem hx]; exact top_ne_bot
  have hφ_conv : Convex ℝ {p : ℝ × ℝ | φ₁ p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    have hx₁K : x₁ ∈ K := by
      by_contra h
      exact EReal.coe_ne_top r₁ (top_le_iff.mp (hnotMem h ▸ hx₁))
    have hx₂K : x₂ ∈ K := by
      by_contra h
      exact EReal.coe_ne_top r₂ (top_le_iff.mp (hnotMem h ▸ hx₂))
    rw [hmem hx₁K, EReal.coe_le_coe_iff] at hx₁
    rw [hmem hx₂K, EReal.coe_le_coe_iff] at hx₂
    have hcombK : a * x₁ + b * x₂ ∈ K := (convex_Icc 0 1) hx₁K hx₂K ha hb hab
    change φ₁ (a * x₁ + b * x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    rw [hmem hcombK, EReal.coe_le_coe_iff]
    nlinarith
  have hlsc : LowerSemicontinuous φ₁ :=
    continuous_coe_real_ereal.lowerSemicontinuous.add'
      (isClosed_Icc.isOpen_compl.lowerSemicontinuous_indicator le_top) fun x ↦
        EReal.continuousAt_add (.inl (EReal.coe_ne_top x)) (.inl (EReal.coe_ne_bot x))
  have hdom : (K ∩ {x : ℝ | φ₁ x ≠ ⊤}).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, by
      rw [Set.mem_ofPred_eq, hmem (Set.left_mem_Icc.mpr zero_le_one)]
      exact EReal.coe_ne_top 0⟩
  have hconv : ∀ x ∈ K, ConvexOn ℝ K (fun y ↦ y - x) := fun x _ ↦
    (convexOn_id (convex_Icc 0 1)).sub (concaveOn_const x (convex_Icc 0 1))
  have husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ y - x) K := fun y _ ↦
    (continuous_const.sub continuous_id).continuousOn.upperSemicontinuousOn
  exact exists_mosco_equilibrium_of_eq_top_compl
    (Set.nonempty_Icc.mpr zero_le_one) isCompact_Icc (convex_Icc 0 1) hbot hφ_conv hlsc hdom
    (fun _ hy ↦ hnotMem hy) (fun _ _ _ _ ↦ le_rfl) hconv husc (fun _ _ _ ↦ by simp)

/-- Sharpness of restricting $y \in K$ when $D(\varphi) \not\subseteq K$: on $E = \mathbb{R}$ and
$K = [0, 1]$ with $\varphi \equiv 0$, $g(x, y) = y - x$, $h(x, y) = y - x$, and $a = 0$, all global
convexity and semicontinuity hypotheses hold and $\neg(h(y, y) < 0)$ for every $y \in \mathbb{R}$,
yet no $x_0 \in [0, 1]$ satisfies $0 \le g(x_0, y) + \varphi(y) - \varphi(x_0)$ for all
$y \in \mathbb{R}$ (refuted at $y = -1$). -/
theorem not_mosco_equilibrium_global_without_domain_subset :
    (Set.Icc (0 : ℝ) 1).Nonempty ∧ IsCompact (Set.Icc (0 : ℝ) 1) ∧
      Convex ℝ (Set.Icc (0 : ℝ) 1) ∧
      (∀ _ : ℝ, (0 : EReal) ≠ ⊥) ∧
      Convex ℝ {p : ℝ × ℝ | (0 : EReal) ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fun _ : ℝ ↦ (0 : EReal)) ∧
      (Set.Icc (0 : ℝ) 1 ∩ {x : ℝ | (fun _ : ℝ ↦ (0 : EReal)) x ≠ ⊤}).Nonempty ∧
      (∀ x y : ℝ, y - x ≤ y - x) ∧
      (∀ x : ℝ, ConvexOn ℝ Set.univ (fun y : ℝ ↦ y - x)) ∧
      (∀ y : ℝ, UpperSemicontinuous (fun x : ℝ ↦ y - x)) ∧
      (∀ y : ℝ, ¬ y - y < 0) ∧
      ¬ ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ,
        (0 : EReal) ≤ ((y - x₀ : ℝ) : EReal) + (0 : EReal) - (0 : EReal) := by
  refine ⟨Set.nonempty_Icc.mpr zero_le_one, isCompact_Icc, convex_Icc 0 1,
    fun _ ↦ EReal.coe_ne_bot 0, ?_, lowerSemicontinuous_const,
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, EReal.coe_ne_top 0⟩,
    fun _ _ ↦ le_rfl,
    fun x ↦ (convexOn_id convex_univ).sub (concaveOn_const x convex_univ),
    fun _ ↦ (continuous_const.sub continuous_id).upperSemicontinuous,
    fun _ ↦ by simp, ?_⟩
  · have heq : {p : ℝ × ℝ | (0 : EReal) ≤ (p.2 : EReal)} = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨_, r⟩
      simp
    rw [heq]
    exact convex_univ.prod (convex_Ici 0)
  · rintro ⟨x₀, hx₀K, hall⟩
    have hm1 := hall (-1)
    simp only [sub_zero, add_zero, EReal.coe_nonneg] at hm1
    linarith [hx₀K.1]

end IntervalWitnesses

end FixedPoint
