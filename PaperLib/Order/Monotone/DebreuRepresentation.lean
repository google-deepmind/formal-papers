module

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Topology.UrysohnsLemma

/-!
# Total-Preorder Utilities, Perfect Separability, and Debreu's Representation Theorem

This module develops real-valued and $(0, 1)$-valued utility representations of total preorders,
countable bracketing and the Birkhoff--Milgram perfect-separability characterization, homogeneous
and heterogeneous strict-contour continuity predicates, monotone Urysohn separation, Debreu's
continuous utility representation theorem on arbitrary topological spaces, and the non-separability
of the lexicographic plane $\mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$ under standard Lean axioms.

## Main declarations

- `Order.unitOpenScale`, `Order.unitOpenScale_mem_Ioo`, `Order.strictMono_unitOpenScale`,
  `Order.unitOpenScale_injective`, `Order.continuous_unitOpenScale`: rescaling into $(0, 1)$.
- `Order.IsIsotonic`, `Order.IsRichterPelegUtility`, `Order.RepresentsTotalPreorder`,
  `Order.isRichterPelegUtility_le_iff_strictMono`,
  `Order.representsTotalPreorder_le_iff_strictMono`,
  `Order.RepresentsTotalPreorder.unitOpenScale_comp`: isotonic, Richter--Peleg, and full utilities.
- `Order.IsPerfectlySeparable`, `Order.exists_countable_bracket_of_real_map`,
  `Order.RepresentsTotalPreorder.isPerfectlySeparable`,
  `Order.exists_representsTotalPreorder_iff_isPerfectlySeparable`,
  `Order.exists_representsTotalPreorder_Ioo_iff_isPerfectlySeparable`,
  `Order.exists_strictMono_iff_isPerfectlySeparable`: Birkhoff--Milgram representation theorem.
- `Order.IsUpperSemicontinuousRel`, `Order.IsLowerSemicontinuousRel`,
  `Order.IsContinuousStrictRel`, `Order.IsLeftContinuousRel`, `Order.IsRightContinuousRel`,
  `Order.IsBicontinuousRel`, `Order.RepresentsTotalPreorder.isContinuousStrictRel_of_continuous`,
  `Order.exists_continuous_isIsotonic_Icc_zero_one`,
  `Order.exists_continuous_representsTotalPreorder_Ioo`,
  `Order.exists_continuous_representsTotalPreorder_Ioo_iff`,
  `Order.exists_continuous_strictMono_Ioo`: contour continuity and Debreu's utility theorem.
- `Order.not_isPerfectlySeparable_lex_real`,
  `Order.not_exists_representsTotalPreorder_lex_real`,
  `Order.not_exists_strictMono_lex_real`: lexicographic plane non-separability witnesses.

## References

* Asier Estevan Muguerza, *A new approach on distributed systems: orderings and
  representability*, arXiv:2306.16888 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### Open unit-interval rescaling and total-preorder utilities -/

section UnitOpenScale

/-- Canonical strictly increasing continuous rescaling from $\mathbb{R}$ into $(0, 1)$, defined by
$t \mapsto (t / (1 + |t|) + 1) / 2$. -/
noncomputable def unitOpenScale (t : ℝ) : ℝ := (t / (1 + |t|) + 1) / 2

lemma unitOpenScale_def (t : ℝ) : unitOpenScale t = (t / (1 + |t|) + 1) / 2 := by rfl

@[simp, grind =] lemma unitOpenScale_zero : unitOpenScale 0 = 1 / 2 := by
  rw [unitOpenScale_def]; norm_num

/-- Every real number is mapped by `Order.unitOpenScale` into the open unit interval $(0, 1)$. -/
theorem unitOpenScale_mem_Ioo (t : ℝ) : unitOpenScale t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 1 + |t| := by positivity
  have hlow : -1 < t / (1 + |t|) := (lt_div_iff₀ hden).mpr (by linarith [neg_abs_le t])
  have hhigh : t / (1 + |t|) < 1 := (div_lt_one hden).mpr (by linarith [le_abs_self t])
  exact ⟨by rw [unitOpenScale_def]; linarith, by rw [unitOpenScale_def]; linarith⟩

@[simp] lemma unitOpenScale_pos (t : ℝ) : 0 < unitOpenScale t := (unitOpenScale_mem_Ioo t).1

@[simp] lemma unitOpenScale_lt_one (t : ℝ) : unitOpenScale t < 1 := (unitOpenScale_mem_Ioo t).2

/-- `Order.unitOpenScale` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_unitOpenScale : StrictMono unitOpenScale := by
  intro a b hab
  have ha : 0 < 1 + |a| := by positivity
  have hb : 0 < 1 + |b| := by positivity
  have hfrac : a / (1 + |a|) < b / (1 + |b|) := by
    rw [div_lt_div_iff₀ ha hb]
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0, abs_of_nonneg (ha0.trans hab.le)]; linarith
    · rcases le_or_gt b 0 with hb0 | hb0
      · rw [abs_of_neg ha0, abs_of_nonpos hb0]; linarith
      · exact (mul_neg_of_neg_of_pos ha0 hb).trans (mul_pos hb0 ha)
  rw [unitOpenScale_def, unitOpenScale_def]; linarith

@[simp, grind =] lemma unitOpenScale_le_unitOpenScale_iff {a b : ℝ} :
    unitOpenScale a ≤ unitOpenScale b ↔ a ≤ b := strictMono_unitOpenScale.le_iff_le

@[simp, grind =] lemma unitOpenScale_lt_unitOpenScale_iff {a b : ℝ} :
    unitOpenScale a < unitOpenScale b ↔ a < b := strictMono_unitOpenScale.lt_iff_lt

/-- `Order.unitOpenScale` is injective on $\mathbb{R}$. -/
theorem unitOpenScale_injective : Function.Injective unitOpenScale :=
  strictMono_unitOpenScale.injective

/-- `Order.unitOpenScale` is continuous on $\mathbb{R}$. -/
theorem continuous_unitOpenScale : Continuous unitOpenScale := by
  rw [funext unitOpenScale_def]
  refine Continuous.div_const (Continuous.add ?_ continuous_const) 2
  exact Continuous.div continuous_id (continuous_const.add continuous_abs) fun t ↦ by positivity

end UnitOpenScale

section PreorderUtilities

variable {X : Type*}

/-- A real-valued map $u : X \to \mathbb{R}$ is isotonic for a binary relation $R$ on $X$ if
$R(x, y)$ implies $u(x) \le u(y)$ for all $x, y \in X$. -/
def IsIsotonic (R : X → X → Prop) (u : X → ℝ) : Prop := ∀ ⦃x y : X⦄, R x y → u x ≤ u y

lemma isIsotonic_def (R : X → X → Prop) (u : X → ℝ) :
    IsIsotonic R u = ∀ ⦃x y : X⦄, R x y → u x ≤ u y := by rfl

@[simp, grind =] lemma isIsotonic_iff {R : X → X → Prop} {u : X → ℝ} :
    IsIsotonic R u ↔ ∀ ⦃x y : X⦄, R x y → u x ≤ u y := Iff.rfl

lemma IsIsotonic.le_of_rel {R : X → X → Prop} {u : X → ℝ}
    (hu : IsIsotonic R u) {x y : X} (hxy : R x y) : u x ≤ u y := hu hxy

lemma IsIsotonic.const (R : X → X → Prop) (c : ℝ) : IsIsotonic R fun _ ↦ c := fun _ _ _ ↦ le_rfl

lemma IsIsotonic.add {R : X → X → Prop} {u v : X → ℝ}
    (hu : IsIsotonic R u) (hv : IsIsotonic R v) : IsIsotonic R (fun x ↦ u x + v x) :=
  fun _ _ hxy ↦ add_le_add (hu hxy) (hv hxy)

lemma IsIsotonic.comp_monotone {R : X → X → Prop} {u : X → ℝ} {φ : ℝ → ℝ}
    (hu : IsIsotonic R u) (hφ : Monotone φ) : IsIsotonic R (φ ∘ u) := fun _ _ hxy ↦ hφ (hu hxy)

@[simp high, grind =] lemma isIsotonic_le_iff_monotone [Preorder X] {u : X → ℝ} :
    IsIsotonic (· ≤ · : X → X → Prop) u ↔ Monotone u := Iff.rfl

/-- A real-valued map $u : X \to \mathbb{R}$ is a Richter--Peleg utility for a binary relation $R$
on $X$ if it is isotonic for $R$ and strictly increases across strict preference pairs
($R(x, y) \wedge \neg R(y, x) \implies u(x) < u(y)$). -/
def IsRichterPelegUtility (R : X → X → Prop) (u : X → ℝ) : Prop :=
  IsIsotonic R u ∧ ∀ ⦃x y : X⦄, R x y ∧ ¬ R y x → u x < u y

lemma isRichterPelegUtility_def (R : X → X → Prop) (u : X → ℝ) :
    IsRichterPelegUtility R u = (IsIsotonic R u ∧ ∀ ⦃x y : X⦄, R x y ∧ ¬ R y x → u x < u y) := by
  rfl

@[simp, grind =] lemma isRichterPelegUtility_iff {R : X → X → Prop} {u : X → ℝ} :
    IsRichterPelegUtility R u ↔ IsIsotonic R u ∧ ∀ ⦃x y : X⦄, R x y ∧ ¬ R y x → u x < u y :=
  Iff.rfl

lemma IsRichterPelegUtility.isIsotonic {R : X → X → Prop} {u : X → ℝ}
    (hu : IsRichterPelegUtility R u) : IsIsotonic R u := hu.1

lemma IsRichterPelegUtility.le_of_rel {R : X → X → Prop} {u : X → ℝ}
    (hu : IsRichterPelegUtility R u) {x y : X} (hxy : R x y) : u x ≤ u y := hu.1 hxy

lemma IsRichterPelegUtility.lt_of_strict {R : X → X → Prop} {u : X → ℝ}
    (hu : IsRichterPelegUtility R u) {x y : X} (hxy : R x y ∧ ¬ R y x) : u x < u y := hu.2 hxy

lemma IsRichterPelegUtility.eq_of_rel_of_rel {R : X → X → Prop} {u : X → ℝ}
    (hu : IsRichterPelegUtility R u) {x y : X} (hxy : R x y) (hyx : R y x) : u x = u y :=
  le_antisymm (hu.1 hxy) (hu.1 hyx)

lemma IsRichterPelegUtility.comp_strictMono {R : X → X → Prop} {u : X → ℝ} {φ : ℝ → ℝ}
    (hu : IsRichterPelegUtility R u) (hφ : StrictMono φ) : IsRichterPelegUtility R (φ ∘ u) :=
  ⟨hu.1.comp_monotone hφ.monotone, fun _ _ hxy ↦ hφ (hu.2 hxy)⟩

lemma IsRichterPelegUtility.unitOpenScale_comp {R : X → X → Prop} {u : X → ℝ}
    (hu : IsRichterPelegUtility R u) : IsRichterPelegUtility R (unitOpenScale ∘ u) :=
  hu.comp_strictMono strictMono_unitOpenScale

lemma IsRichterPelegUtility.add_isIsotonic {R : X → X → Prop} {u v : X → ℝ}
    (hu : IsRichterPelegUtility R u) (hv : IsIsotonic R v) :
    IsRichterPelegUtility R (fun x ↦ u x + v x) :=
  ⟨hu.1.add hv, fun _ _ hxy ↦ add_lt_add_of_lt_of_le (hu.2 hxy) (hv hxy.1)⟩

/-- On a partial order $X$, Richter--Peleg utilities for $(\cdot \le \cdot)$ are precisely strictly
monotone maps $X \to \mathbb{R}$. -/
theorem isRichterPelegUtility_le_iff_strictMono [PartialOrder X] {u : X → ℝ} :
    IsRichterPelegUtility (· ≤ · : X → X → Prop) u ↔ StrictMono u := by
  refine ⟨fun hu x y hxy ↦ hu.2 (lt_iff_le_not_ge.mp hxy), fun hu ↦ ⟨?_, ?_⟩⟩
  · intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (hu hlt).le
  · exact fun _ _ hxy ↦ hu (lt_iff_le_not_ge.mpr hxy)

/-- A real-valued function $u : X \to \mathbb{R}$ represents a binary relation $R$ as a total
preorder if $R(x, y) \iff u(x) \le u(y)$ for all $x, y \in X$. -/
def RepresentsTotalPreorder (R : X → X → Prop) (u : X → ℝ) : Prop := ∀ x y : X, R x y ↔ u x ≤ u y

lemma representsTotalPreorder_def (R : X → X → Prop) (u : X → ℝ) :
    RepresentsTotalPreorder R u = ∀ x y : X, R x y ↔ u x ≤ u y := by rfl

@[simp, grind =] lemma representsTotalPreorder_iff {R : X → X → Prop} {u : X → ℝ} :
    RepresentsTotalPreorder R u ↔ ∀ x y : X, R x y ↔ u x ≤ u y := Iff.rfl

lemma RepresentsTotalPreorder.rel_iff_le {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) {x y : X} : R x y ↔ u x ≤ u y := hu x y

lemma RepresentsTotalPreorder.isIsotonic {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) : IsIsotonic R u := fun x y ↦ (hu x y).mp

/-- On a total binary relation $R$, every Richter--Peleg utility represents $R$ as a total
preorder. -/
theorem IsRichterPelegUtility.representsTotalPreorder_of_stdTotal
    {R : X → X → Prop} [Std.Total R] {u : X → ℝ}
    (hu : IsRichterPelegUtility R u) : RepresentsTotalPreorder R u := by
  intro x y
  refine ⟨fun hxy ↦ hu.le_of_rel hxy, fun hle ↦ ?_⟩
  by_contra hxy
  exact not_lt_of_ge hle (hu.lt_of_strict ⟨(total_of R x y).resolve_left hxy, hxy⟩)

/-- Any binary relation admitting a real utility representation is a preorder. -/
theorem RepresentsTotalPreorder.isPreorder {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) : IsPreorder X R where
  refl x := (hu x x).mpr le_rfl
  trans x y z hxy hyz := (hu x z).mpr (((hu x y).mp hxy).trans ((hu y z).mp hyz))

/-- Any binary relation admitting a real utility representation is total. -/
theorem RepresentsTotalPreorder.stdTotal {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) : Std.Total R where
  total x y := (le_total (u x) (u y)).imp (hu x y).mpr (hu y x).mpr

/-- Under `Order.RepresentsTotalPreorder R u`, strict preference $R(x, y) \wedge \neg R(y, x)$ is
equivalent to $u(x) < u(y)$. -/
theorem RepresentsTotalPreorder.strict_iff {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) {x y : X} : R x y ∧ ¬ R y x ↔ u x < u y := by
  rw [hu x y, hu y x, lt_iff_le_not_ge]

/-- Under `Order.RepresentsTotalPreorder R u`, mutual preference $R(x, y) \wedge R(y, x)$ is
equivalent to $u(x) = u(y)$. -/
theorem RepresentsTotalPreorder.indiff_iff {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) {x y : X} : R x y ∧ R y x ↔ u x = u y := by
  rw [hu x y, hu y x, le_antisymm_iff]

/-- Every total-preorder utility representation is a Richter--Peleg utility. -/
theorem RepresentsTotalPreorder.isRichterPelegUtility {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) : IsRichterPelegUtility R u :=
  ⟨hu.isIsotonic, fun _ _ hxy ↦ hu.strict_iff.mp hxy⟩

/-- Post-composition with a strictly increasing map $\varphi : \mathbb{R} \to \mathbb{R}$ preserves
`Order.RepresentsTotalPreorder`. -/
theorem RepresentsTotalPreorder.comp_strictMono {R : X → X → Prop} {u : X → ℝ} {φ : ℝ → ℝ}
    (hu : RepresentsTotalPreorder R u) (hφ : StrictMono φ) :
    RepresentsTotalPreorder R (φ ∘ u) :=
  fun x y ↦ (hu x y).trans hφ.le_iff_le.symm

/-- Post-composing a total-preorder representation with `Order.unitOpenScale` produces an
equivalent $(0, 1)$-valued representation. -/
theorem RepresentsTotalPreorder.unitOpenScale_comp {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) : RepresentsTotalPreorder R (unitOpenScale ∘ u) :=
  hu.comp_strictMono strictMono_unitOpenScale

/-- On a linearly ordered type $X$, representing $(\cdot \le \cdot)$ as a total preorder is
equivalent to strict monotonicity of $u : X \to \mathbb{R}$. -/
theorem representsTotalPreorder_le_iff_strictMono [LinearOrder X] {u : X → ℝ} :
    RepresentsTotalPreorder (· ≤ · : X → X → Prop) u ↔ StrictMono u :=
  ⟨fun hu _ _ hxy ↦ hu.strict_iff.mp (lt_iff_le_not_ge.mp hxy), fun hu _ _ ↦ hu.le_iff_le.symm⟩

end PreorderUtilities

/-! ### Perfect separability and the Birkhoff--Milgram theorem -/

section BirkhoffMilgram

variable {X : Type*}

/-- A binary relation $R$ on $X$ is perfectly separable if there exists a countable subset
$D \subseteq X$ such that every strict pair $R(x, y) \wedge \neg R(y, x)$ admits $d \in D$ with
$R(x, d)$ and $R(d, y)$. -/
def IsPerfectlySeparable (R : X → X → Prop) : Prop :=
  ∃ D : Set X, D.Countable ∧ ∀ ⦃x y : X⦄, R x y ∧ ¬ R y x → ∃ d ∈ D, R x d ∧ R d y

lemma isPerfectlySeparable_def (R : X → X → Prop) :
    IsPerfectlySeparable R =
      ∃ D : Set X, D.Countable ∧ ∀ ⦃x y : X⦄, R x y ∧ ¬ R y x → ∃ d ∈ D, R x d ∧ R d y := by rfl

@[simp, grind =] lemma isPerfectlySeparable_iff {R : X → X → Prop} :
    IsPerfectlySeparable R ↔
      ∃ D : Set X, D.Countable ∧ ∀ ⦃x y : X⦄, R x y ∧ ¬ R y x → ∃ d ∈ D, R x d ∧ R d y := Iff.rfl

/-- Every reflexive relation on a countable carrier is perfectly separable. -/
lemma isPerfectlySeparable_of_countable [Countable X] (R : X → X → Prop) [Std.Refl R] :
    IsPerfectlySeparable R :=
  ⟨Set.univ, Set.countable_univ, fun x _ hxy ↦ ⟨x, Set.mem_univ x, refl_of R x, hxy.1⟩⟩

private lemma exists_countable_witness_set {ι α : Type*} [Countable ι] (P : ι → α → Prop) :
    ∃ S : Set α, S.Countable ∧ ∀ i : ι, (∃ a : α, P i a) → ∃ d ∈ S, P i d := by
  let f : {i : ι // ∃ a : α, P i a} → α := fun j ↦ j.property.choose
  exact ⟨Set.range f, Set.countable_range f, fun i hi ↦ ⟨f ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, hi.choose_spec⟩⟩

private lemma exists_countable_left_bracket_of_real_map (u : X → ℝ) :
    ∃ D : Set X, D.Countable ∧ ∀ x : X, ∀ t : ℝ, u x < t → ∃ d ∈ D, u x ≤ u d ∧ u d < t := by
  let P₁ : ℚ × ℚ → X → Prop := fun q z ↦ (q.1 : ℝ) < u z ∧ u z < (q.2 : ℝ)
  let P₂ : ℚ × ℚ → X → Prop := fun q z ↦
    ((q.1 : ℝ) < u z ∧ u z < (q.2 : ℝ)) ∧
      ∀ w : X, ((q.1 : ℝ) < u w ∧ u w < (q.2 : ℝ)) → u w ≤ u z
  obtain ⟨S₁, hS₁_cnt, hS₁⟩ := exists_countable_witness_set P₁
  obtain ⟨S₂, hS₂_cnt, hS₂⟩ := exists_countable_witness_set P₂
  refine ⟨S₁ ∪ S₂, hS₁_cnt.union hS₂_cnt, fun x t hxt ↦ ?_⟩
  by_cases hmid : ∃ z : X, u x < u z ∧ u z < t
  · obtain ⟨z, hxz, hzt⟩ := hmid
    obtain ⟨p, hxp, hpz⟩ := exists_rat_btwn hxz
    obtain ⟨q, hzq, hqt⟩ := exists_rat_btwn hzt
    obtain ⟨d, hd, hpd, hdq⟩ := hS₁ (p, q) ⟨z, hpz, hzq⟩
    exact ⟨d, Or.inl hd, (hxp.trans hpd).le, hdq.trans hqt⟩
  · push Not at hmid
    obtain ⟨p, hpx⟩ := exists_rat_lt (u x)
    obtain ⟨q, hxq, hqt⟩ := exists_rat_btwn hxt
    have hxP₂ : P₂ (p, q) x := ⟨⟨hpx, hxq⟩, fun w hw ↦ by
      by_contra hlt
      exact not_lt.mpr (hmid w (not_le.mp hlt)) (hw.2.trans hqt)⟩
    obtain ⟨d, hd, ⟨_, hdq⟩, hmax⟩ := hS₂ (p, q) ⟨x, hxP₂⟩
    exact ⟨d, Or.inr hd, hmax x ⟨hpx, hxq⟩, hdq.trans hqt⟩

/-- For any real-valued map $u : X \to \mathbb{R}$, there exists a countable subset $D \subseteq X$
providing both left-closed brackets ($u(x) < t \implies \exists d \in D,\ u(x) \le u(d) < t$) and
right-closed brackets ($r < u(y) \implies \exists d \in D,\ r < u(d) \le u(y)$). -/
theorem exists_countable_bracket_of_real_map (u : X → ℝ) :
    ∃ D : Set X, D.Countable ∧
      (∀ x : X, ∀ t : ℝ, u x < t → ∃ d ∈ D, u x ≤ u d ∧ u d < t) ∧
      (∀ r : ℝ, ∀ y : X, r < u y → ∃ d ∈ D, r < u d ∧ u d ≤ u y) := by
  obtain ⟨D₁, hD₁_cnt, hD₁⟩ := exists_countable_left_bracket_of_real_map u
  obtain ⟨D₂, hD₂_cnt, hD₂⟩ := exists_countable_left_bracket_of_real_map (fun x ↦ -u x)
  refine ⟨D₁ ∪ D₂, hD₁_cnt.union hD₂_cnt, fun x t hxt ↦ ?_, fun r y hry ↦ ?_⟩
  · obtain ⟨d, hd, hxd, hdt⟩ := hD₁ x t hxt
    exact ⟨d, Or.inl hd, hxd, hdt⟩
  · obtain ⟨d, hd, hyd, hdr⟩ := hD₂ y (-r) (neg_lt_neg hry)
    exact ⟨d, Or.inr hd, neg_lt_neg_iff.mp hdr, neg_le_neg_iff.mp hyd⟩

/-- Every real-representable relation is perfectly separable. -/
theorem RepresentsTotalPreorder.isPerfectlySeparable {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsTotalPreorder R u) : IsPerfectlySeparable R := by
  obtain ⟨D, hD_cnt, hD_left, _⟩ := exists_countable_bracket_of_real_map u
  refine ⟨D, hD_cnt, fun x y hxy ↦ ?_⟩
  obtain ⟨d, hd, hxd, hdy⟩ := hD_left x (u y) (hu.strict_iff.mp hxy)
  exact ⟨d, hd, (hu x d).mpr hxd, (hu d y).mpr hdy.le⟩

/-- **Birkhoff--Milgram Utility Representation Theorem**: a total preorder $R$ on $X$ admits a
real-valued utility representation $u : X \to \mathbb{R}$ if and only if $R$ is perfectly
separable. -/
theorem exists_representsTotalPreorder_iff_isPerfectlySeparable (R : X → X → Prop)
    [IsPreorder X R] [Std.Total R] :
    (∃ u : X → ℝ, RepresentsTotalPreorder R u) ↔ IsPerfectlySeparable R := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu.isPerfectlySeparable, fun ⟨D, hD_cnt, hD_sep⟩ ↦ ?_⟩
  classical
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · refine ⟨fun _ ↦ 0, fun x y ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ ?_⟩⟩
    by_contra hxy
    obtain ⟨d, hd, _⟩ := hD_sep ⟨(total_of R x y).resolve_left hxy, hxy⟩
    exact hd
  · obtain ⟨d, rfl⟩ := hD_cnt.exists_eq_range hD_ne
    let w : ℕ → ℝ := fun n ↦ 1 / 2 / 2 ^ n
    have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by positivity
    have hw_sum : Summable w := summable_geometric_two' 1
    let g₁ : X → ℕ → ℝ := fun x n ↦ if R (d n) x ∧ ¬ R x (d n) then w n else 0
    let g₂ : X → ℕ → ℝ := fun x n ↦ if R (d n) x then w n else 0
    have hg₁_nn (x : X) (n : ℕ) : 0 ≤ g₁ x n := by simp only [g₁]; split_ifs <;> positivity
    have hg₂_nn (x : X) (n : ℕ) : 0 ≤ g₂ x n := by simp only [g₂]; split_ifs <;> positivity
    have hg₁_le (x : X) (n : ℕ) : g₁ x n ≤ w n := by
      simp only [g₁]; split_ifs; exacts [le_rfl, (hw_pos n).le]
    have hg₂_le (x : X) (n : ℕ) : g₂ x n ≤ w n := by
      simp only [g₂]; split_ifs; exacts [le_rfl, (hw_pos n).le]
    have hs₁ (x : X) : Summable (g₁ x) := .of_nonneg_of_le (hg₁_nn x) (hg₁_le x) hw_sum
    have hs₂ (x : X) : Summable (g₂ x) := .of_nonneg_of_le (hg₂_nn x) (hg₂_le x) hw_sum
    have hmono₁ {x y : X} (hxy : R x y) (n : ℕ) : g₁ x n ≤ g₁ y n := by
      simp only [g₁]; split_ifs with hx hy hy
      · exact le_rfl
      · exact False.elim (hy ⟨_root_.trans hx.1 hxy, fun hyd ↦ hx.2 (_root_.trans hxy hyd)⟩)
      · exact (hw_pos n).le
      · exact le_rfl
    have hmono₂ {x y : X} (hxy : R x y) (n : ℕ) : g₂ x n ≤ g₂ y n := by
      simp only [g₂]; split_ifs with hx hy hy
      · exact le_rfl
      · exact False.elim (hy (_root_.trans hx hxy))
      · exact (hw_pos n).le
      · exact le_rfl
    refine ⟨fun x ↦ ∑' n, g₁ x n + ∑' n, g₂ x n, fun x y ↦ ⟨fun hxy ↦ ?_, fun hle ↦ ?_⟩⟩
    · exact add_le_add ((hs₁ x).tsum_le_tsum (hmono₁ hxy) (hs₁ y))
        ((hs₂ x).tsum_le_tsum (hmono₂ hxy) (hs₂ y))
    · by_contra hxy
      have hyx : R y x := (total_of R x y).resolve_left hxy
      obtain ⟨_, ⟨n, rfl⟩, hyd, hdx⟩ := hD_sep ⟨hyx, hxy⟩
      by_cases hxd : R x (d n)
      · have hndy : ¬ R (d n) y := fun hdy ↦ hxy (_root_.trans hxd hdy)
        have hlt₂ : ∑' m, g₂ y m < ∑' m, g₂ x m :=
          Summable.tsum_lt_tsum_of_nonneg (i := n) (hg₂_nn y) (hmono₂ hyx)
            (by simp [g₂, hndy, hdx, hw_pos n]) (hs₂ x)
        have hle₁ : ∑' m, g₁ y m ≤ ∑' m, g₁ x m := (hs₁ y).tsum_le_tsum (hmono₁ hyx) (hs₁ x)
        linarith
      · have hlt₁ : ∑' m, g₁ y m < ∑' m, g₁ x m :=
          Summable.tsum_lt_tsum_of_nonneg (i := n) (hg₁_nn y) (hmono₁ hyx)
            (by simp [g₁, hyd, hdx, hxd, hw_pos n]) (hs₁ x)
        have hle₂ : ∑' m, g₂ y m ≤ ∑' m, g₂ x m := (hs₂ y).tsum_le_tsum (hmono₂ hyx) (hs₂ x)
        linarith

/-- Open-unit-interval $(0, 1)$-valued formulation of the Birkhoff--Milgram theorem. -/
theorem exists_representsTotalPreorder_Ioo_iff_isPerfectlySeparable (R : X → X → Prop)
    [IsPreorder X R] [Std.Total R] :
    (∃ u : X → ℝ, (∀ x, u x ∈ Set.Ioo (0 : ℝ) 1) ∧ RepresentsTotalPreorder R u) ↔
      IsPerfectlySeparable R := by
  rw [← exists_representsTotalPreorder_iff_isPerfectlySeparable R]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨unitOpenScale ∘ u, fun x ↦ unitOpenScale_mem_Ioo (u x), hu.unitOpenScale_comp⟩⟩

/-- Linear-order specialization of the Birkhoff--Milgram theorem: a linear order $X$ embeds
order-strictly into $\mathbb{R}$ if and only if $(\cdot \le \cdot)$ is perfectly separable. -/
theorem exists_strictMono_iff_isPerfectlySeparable [LinearOrder X] :
    (∃ u : X → ℝ, StrictMono u) ↔ IsPerfectlySeparable (· ≤ · : X → X → Prop) := by
  simp_rw [← representsTotalPreorder_le_iff_strictMono]
  exact exists_representsTotalPreorder_iff_isPerfectlySeparable (· ≤ ·)

end BirkhoffMilgram

/-! ### Contour semicontinuity and Debreu's continuous utility representation theorem -/

section ContourContinuity

/-- A homogeneous relation $r$ on a topological space $X$ is upper semicontinuous if every strict
lower contour set $\{y \in X \mid r(y, x)\}$ is open in $X$. -/
def IsUpperSemicontinuousRel {X : Type*} [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ x : X, IsOpen {y : X | r y x}

lemma isUpperSemicontinuousRel_def {X : Type*} [TopologicalSpace X] (r : X → X → Prop) :
    IsUpperSemicontinuousRel r = ∀ x : X, IsOpen {y : X | r y x} := by rfl

@[simp, grind =] lemma isUpperSemicontinuousRel_iff {X : Type*} [TopologicalSpace X]
    {r : X → X → Prop} : IsUpperSemicontinuousRel r ↔ ∀ x : X, IsOpen {y : X | r y x} := Iff.rfl

/-- A homogeneous relation $r$ on a topological space $X$ is lower semicontinuous if every strict
upper contour set $\{y \in X \mid r(x, y)\}$ is open in $X$. -/
def IsLowerSemicontinuousRel {X : Type*} [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ x : X, IsOpen {y : X | r x y}

lemma isLowerSemicontinuousRel_def {X : Type*} [TopologicalSpace X] (r : X → X → Prop) :
    IsLowerSemicontinuousRel r = ∀ x : X, IsOpen {y : X | r x y} := by rfl

@[simp, grind =] lemma isLowerSemicontinuousRel_iff {X : Type*} [TopologicalSpace X]
    {r : X → X → Prop} : IsLowerSemicontinuousRel r ↔ ∀ x : X, IsOpen {y : X | r x y} := Iff.rfl

/-- A homogeneous strict relation $r$ on a topological space $X$ is continuous if it is both upper
and lower semicontinuous. -/
def IsContinuousStrictRel {X : Type*} [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  IsUpperSemicontinuousRel r ∧ IsLowerSemicontinuousRel r

lemma isContinuousStrictRel_def {X : Type*} [TopologicalSpace X] (r : X → X → Prop) :
    IsContinuousStrictRel r = (IsUpperSemicontinuousRel r ∧ IsLowerSemicontinuousRel r) := by rfl

@[simp, grind =] lemma isContinuousStrictRel_iff {X : Type*} [TopologicalSpace X]
    {r : X → X → Prop} :
    IsContinuousStrictRel r ↔ IsUpperSemicontinuousRel r ∧ IsLowerSemicontinuousRel r := Iff.rfl

/-- A heterogeneous relation $r : A \to X \to \mathrm{Prop}$ is left-continuous
($\tau_A$-continuous) if $\{a \in A \mid r(a, x)\}$ is open in $A$ for every $x \in X$. -/
def IsLeftContinuousRel {A X : Type*} [TopologicalSpace A] (r : A → X → Prop) : Prop :=
  ∀ x : X, IsOpen {a : A | r a x}

lemma isLeftContinuousRel_def {A X : Type*} [TopologicalSpace A] (r : A → X → Prop) :
    IsLeftContinuousRel r = ∀ x : X, IsOpen {a : A | r a x} := by rfl

@[simp, grind =] lemma isLeftContinuousRel_iff {A X : Type*} [TopologicalSpace A]
    {r : A → X → Prop} : IsLeftContinuousRel r ↔ ∀ x : X, IsOpen {a : A | r a x} := Iff.rfl

/-- A heterogeneous relation $r : A \to X \to \mathrm{Prop}$ is right-continuous
($\tau_X$-continuous) if $\{x \in X \mid r(a, x)\}$ is open in $X$ for every $a \in A$. -/
def IsRightContinuousRel {A X : Type*} [TopologicalSpace X] (r : A → X → Prop) : Prop :=
  ∀ a : A, IsOpen {x : X | r a x}

lemma isRightContinuousRel_def {A X : Type*} [TopologicalSpace X] (r : A → X → Prop) :
    IsRightContinuousRel r = ∀ a : A, IsOpen {x : X | r a x} := by rfl

@[simp, grind =] lemma isRightContinuousRel_iff {A X : Type*} [TopologicalSpace X]
    {r : A → X → Prop} : IsRightContinuousRel r ↔ ∀ a : A, IsOpen {x : X | r a x} := Iff.rfl

/-- A heterogeneous relation $r : A \to X \to \mathrm{Prop}$ between topological spaces is
bicontinuous if it is both left-continuous on $A$ and right-continuous on $X$. -/
def IsBicontinuousRel {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (r : A → X → Prop) : Prop :=
  IsLeftContinuousRel r ∧ IsRightContinuousRel r

lemma isBicontinuousRel_def {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (r : A → X → Prop) :
    IsBicontinuousRel r = (IsLeftContinuousRel r ∧ IsRightContinuousRel r) := by rfl

@[simp, grind =] lemma isBicontinuousRel_iff {A X : Type*} [TopologicalSpace A]
    [TopologicalSpace X] {r : A → X → Prop} :
    IsBicontinuousRel r ↔ IsLeftContinuousRel r ∧ IsRightContinuousRel r := Iff.rfl

lemma isBicontinuousRel_iff_isContinuousStrictRel {X : Type*} [TopologicalSpace X]
    {r : X → X → Prop} : IsBicontinuousRel r ↔ IsContinuousStrictRel r := Iff.rfl

/-- Any heterogeneous relation represented as $r(a, x) \iff u(a) < v(x)$ with continuous $u$ is
left-continuous. -/
lemma isLeftContinuousRel_of_continuous_lt {A X : Type*} [TopologicalSpace A]
    {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (hu : Continuous u) (hrep : ∀ a x, r a x ↔ u a < v x) : IsLeftContinuousRel r := by
  intro x
  have hset : {a : A | r a x} = u ⁻¹' Set.Iio (v x) := Set.ext fun a ↦ hrep a x
  exact hset ▸ isOpen_Iio.preimage hu

/-- Any heterogeneous relation represented as $r(a, x) \iff u(a) < v(x)$ with continuous $v$ is
right-continuous. -/
lemma isRightContinuousRel_of_continuous_lt {A X : Type*} [TopologicalSpace X]
    {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (hv : Continuous v) (hrep : ∀ a x, r a x ↔ u a < v x) : IsRightContinuousRel r := by
  intro a
  have hset : {x : X | r a x} = v ⁻¹' Set.Ioi (u a) := Set.ext fun x ↦ hrep a x
  exact hset ▸ isOpen_Ioi.preimage hv

/-- Any heterogeneous relation represented as $r(a, x) \iff u(a) < v(x)$ by continuous maps $u, v$
is bicontinuous. -/
lemma isBicontinuousRel_of_continuous_lt {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hrep : ∀ a x, r a x ↔ u a < v x) :
    IsBicontinuousRel r :=
  ⟨isLeftContinuousRel_of_continuous_lt hu hrep, isRightContinuousRel_of_continuous_lt hv hrep⟩

end ContourContinuity

section DebreuTheorem

variable {X : Type*} [TopologicalSpace X]

/-- Necessity direction of Debreu's theorem: if $u : X \to \mathbb{R}$ is continuous and represents
$R$ as a total preorder, then the strict part of $R$ satisfies `Order.IsContinuousStrictRel`. -/
theorem RepresentsTotalPreorder.isContinuousStrictRel_of_continuous
    {R : X → X → Prop} {u : X → ℝ}
    (hu_rep : RepresentsTotalPreorder R u) (hu_cont : Continuous u) :
    IsContinuousStrictRel (fun x y ↦ R x y ∧ ¬ R y x) :=
  isBicontinuousRel_of_continuous_lt hu_cont hu_cont fun _ _ ↦ hu_rep.strict_iff

private lemma isClosed_le_left_of_total {R : X → X → Prop} [Std.Total R]
    (hlsc : IsLowerSemicontinuousRel (fun x y ↦ R x y ∧ ¬ R y x)) (a : X) :
    IsClosed {x : X | R x a} := by
  have hset : {x : X | R x a} = {x : X | R a x ∧ ¬ R x a}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_and, Classical.not_not]
    exact ⟨fun hxa _ ↦ hxa, fun h ↦ (total_of R x a).elim id h⟩
  exact hset ▸ (hlsc a).isClosed_compl

/-- **Monotone Urysohn Separation for Continuous Total Preorders**: on any topological space $X$
equipped with a total preorder $R$ whose strict contour sets are open, any strictly ordered pair
$R(a, b) \wedge \neg R(b, a)$ is separated by a continuous isotonic function $f : X \to [0, 1]$
taking the value $0$ on $\{x \mid R(x, a)\}$ and $1$ on $\{y \mid R(b, y)\}$. -/
theorem exists_continuous_isIsotonic_Icc_zero_one (R : X → X → Prop) [IsPreorder X R] [Std.Total R]
    (hcont : IsContinuousStrictRel (fun x y ↦ R x y ∧ ¬ R y x))
    {a b : X} (hab : R a b ∧ ¬ R b a) :
    ∃ f : X → ℝ, Continuous f ∧ IsIsotonic R f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, R x a → f x = 0) ∧ (∀ y, R b y → f y = 1) := by
  let S : X → X → Prop := fun x y ↦ R x y ∧ ¬ R y x
  have htrans_le_lt : ∀ {x y z : X}, R x y → S y z → S x z :=
    fun hxy hyz ↦ ⟨_root_.trans hxy hyz.1, fun hzx ↦ hyz.2 (_root_.trans hzx hxy)⟩
  let P : Set X → Set X → Prop := fun C U ↦
    ∃ a' b' : X, S a' b' ∧ C ⊆ {x : X | R x a'} ∧ U = {x : X | S x b'}
  let c : Urysohns.CU P :=
    { C := {x : X | R x a}
      U := {x : X | S x b}
      P_C_U := ⟨a, b, hab, Set.Subset.rfl, rfl⟩
      closed_C := isClosed_le_left_of_total hcont.2 a
      open_U := hcont.1 b
      subset := fun _ hxa ↦ htrans_le_lt hxa hab
      hP := by
        rintro c₀ _ _ ⟨a', b', hab', hc₀, rfl⟩ _ _
        by_cases hmid : ∃ z : X, S a' z ∧ S z b'
        · obtain ⟨z, haz, hzb⟩ := hmid
          let v : Set X := {x : X | S x z}
          have hv_cl : closure v ⊆ {x : X | R x z} :=
            (isClosed_le_left_of_total hcont.2 z).closure_subset_iff.mpr fun _ hx ↦ hx.1
          exact ⟨v, hcont.1 z, fun _ hx ↦ htrans_le_lt (hc₀ hx) haz,
            hv_cl.trans fun _ hxz ↦ htrans_le_lt hxz hzb,
            ⟨a', z, haz, hc₀, rfl⟩, ⟨z, b', hzb, hv_cl, rfl⟩⟩
        · push Not at hmid
          let v : Set X := {x : X | S x b'}
          have hv_sub : v ⊆ {x : X | R x a'} := fun x hxb ↦ by
            by_contra hxa
            exact hmid x ⟨(total_of R x a').resolve_left hxa, hxa⟩ hxb
          have hv_cl : closure v ⊆ {x : X | R x a'} :=
            (isClosed_le_left_of_total hcont.2 a').closure_subset_iff.mpr hv_sub
          exact ⟨v, hcont.1 b', fun _ hx ↦ htrans_le_lt (hc₀ hx) hab',
            hv_cl.trans fun _ hxa ↦ htrans_le_lt hxa hab',
            ⟨a', b', hab', hc₀, rfl⟩, ⟨a', b', hab', hv_cl, rfl⟩⟩ }
  have hmono_approx : ∀ (n : ℕ) (d : Urysohns.CU P), IsIsotonic R (d.approx n) := fun n ↦
    Nat.recOn n
      (fun d x y hxy ↦ by
        obtain ⟨_, b', _, _, hU⟩ := d.P_C_U
        by_cases hx : x ∈ d.Uᶜ
        · have hbx : R b' x := by
            rw [hU, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx
            by_contra hnbx
            exact hx ⟨(total_of R x b').resolve_right hnbx, hnbx⟩
          have hy : y ∈ d.Uᶜ := by
            rw [hU, Set.mem_compl_iff, Set.mem_ofPred_eq]
            exact fun hyb ↦ hyb.2 (_root_.trans hbx hxy)
          simp only [Urysohns.CU.approx, Set.indicator_of_mem hx,
            Set.indicator_of_mem hy, Pi.one_apply, le_rfl]
        · rw [Urysohns.CU.approx, Set.indicator_of_notMem hx]
          exact d.approx_nonneg 0 y)
      (fun _ ihn d _ _ hxy ↦ midpoint_le_midpoint (ihn d.left hxy) (ihn d.right hxy))
  have hmono_lim : IsIsotonic R c.lim :=
    fun _ _ hxy ↦ ciSup_mono (c.bddAbove_range_approx _) fun n ↦ hmono_approx n c hxy
  exact ⟨c.lim, c.continuous_lim, hmono_lim, c.lim_mem_Icc,
    fun x hxa ↦ c.lim_of_mem_C x hxa, fun y hby ↦ c.lim_of_notMem_U y fun hyb ↦ hyb.2 hby⟩

/-- **Debreu's Continuous Utility Representation Theorem**: on an arbitrary topological space $X$,
every representable total preorder $R$ whose strict contour sets are open admits a continuous
utility representation $w : X \to (0, 1)$. -/
theorem exists_continuous_representsTotalPreorder_Ioo (R : X → X → Prop)
    [IsPreorder X R] [Std.Total R]
    (hcont : IsContinuousStrictRel (fun x y ↦ R x y ∧ ¬ R y x))
    (hrep : ∃ u : X → ℝ, RepresentsTotalPreorder R u) :
    ∃ w : X → ℝ,
      Continuous w ∧ (∀ x, w x ∈ Set.Ioo (0 : ℝ) 1) ∧ RepresentsTotalPreorder R w := by
  obtain ⟨u₀, hu₀⟩ := hrep
  obtain ⟨D, hD_cnt, hD_left, hD_right⟩ := exists_countable_bracket_of_real_map u₀
  let K : Set (X × X) := {p : X × X | p.1 ∈ D ∧ p.2 ∈ D ∧ R p.1 p.2 ∧ ¬ R p.2 p.1}
  have hK_cnt : K.Countable := (hD_cnt.prod hD_cnt).mono fun _ hp ↦ Set.mem_prod.mpr ⟨hp.1, hp.2.1⟩
  have hsep : ∀ {x y : X}, R x y ∧ ¬ R y x → ∃ p ∈ K, R x p.1 ∧ R p.2 y := by
    intro x y hxy
    obtain ⟨a, haD, hxa, hay⟩ := hD_left x (u₀ y) (hu₀.strict_iff.mp hxy)
    obtain ⟨b, hbD, hab, hby⟩ := hD_right (u₀ a) y hay
    exact ⟨(a, b), ⟨haD, hbD, hu₀.strict_iff.mpr hab⟩, (hu₀ x a).mpr hxa, (hu₀ b y).mpr hby⟩
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨fun _ ↦ 1 / 2, continuous_const, fun _ ↦ by norm_num, fun x y ↦ ⟨fun _ ↦ le_rfl, ?_⟩⟩
    intro _
    by_contra hxy
    obtain ⟨p, hpK, _⟩ := hsep ⟨(total_of R x y).resolve_left hxy, hxy⟩
    rw [hK_emp] at hpK
    exact hpK
  · obtain ⟨p, hp_range⟩ := hK_cnt.exists_eq_range hK_ne
    have hp_mem : ∀ n : ℕ, p n ∈ K := fun n ↦ hp_range ▸ ⟨n, rfl⟩
    choose f hf_cont hf_iso hf_Icc hf_zero hf_one using fun n : ℕ ↦
      exists_continuous_isIsotonic_Icc_zero_one R hcont (hp_mem n).2.2
    let wt : ℕ → ℝ := fun n ↦ 1 / 2 / 2 ^ n
    have hwt_pos : ∀ n : ℕ, 0 < wt n := fun n ↦ by positivity
    have hwt_sum : Summable wt := summable_geometric_two' 1
    have hbound (n : ℕ) (x : X) : ‖f n x * wt n‖ ≤ wt n := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_Icc n x).1 (hwt_pos n).le)]
      exact mul_le_of_le_one_left (hwt_pos n).le (hf_Icc n x).2
    have hsum (x : X) : Summable fun n ↦ f n x * wt n :=
      hwt_sum.of_norm_bounded fun n ↦ hbound n x
    let φ : X → ℝ := fun x ↦ ∑' n : ℕ, f n x * wt n
    have hφ_cont : Continuous φ :=
      continuous_tsum (fun n ↦ (hf_cont n).mul continuous_const) hwt_sum hbound
    have hφ_rep : RepresentsTotalPreorder R φ := by
      intro x y
      refine ⟨fun hxy ↦ (hsum x).tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_right (hf_iso n hxy) (hwt_pos n).le) (hsum y), fun hle ↦ ?_⟩
      by_contra hxy
      have hyx : R y x := (total_of R x y).resolve_left hxy
      obtain ⟨q, hqK, hyq, hqx⟩ := hsep ⟨hyx, hxy⟩
      rw [hp_range] at hqK
      obtain ⟨n, rfl⟩ := hqK
      have hlt : φ y < φ x :=
        Summable.tsum_lt_tsum_of_nonneg (i := n)
          (fun m ↦ mul_nonneg (hf_Icc m y).1 (hwt_pos m).le)
          (fun m ↦ mul_le_mul_of_nonneg_right (hf_iso m hyx) (hwt_pos m).le)
          (by simp [hf_zero n y hyq, hf_one n x hqx, hwt_pos n])
          (hsum x)
      exact not_le_of_gt hlt hle
    exact ⟨unitOpenScale ∘ φ, continuous_unitOpenScale.comp hφ_cont,
      fun x ↦ unitOpenScale_mem_Ioo (φ x), hφ_rep.unitOpenScale_comp⟩

/-- Combined Debreu--Birkhoff--Milgram characterization: a total preorder $R$ on a topological
space $X$ admits a continuous $(0, 1)$-valued utility representation if and only if its strict
part has open contour sets and $R$ is perfectly separable. -/
theorem exists_continuous_representsTotalPreorder_Ioo_iff (R : X → X → Prop)
    [IsPreorder X R] [Std.Total R] :
    (∃ w : X → ℝ,
      Continuous w ∧ (∀ x, w x ∈ Set.Ioo (0 : ℝ) 1) ∧ RepresentsTotalPreorder R w) ↔
        IsContinuousStrictRel (fun x y ↦ R x y ∧ ¬ R y x) ∧ IsPerfectlySeparable R := by
  refine ⟨fun ⟨w, hw_cont, _, hw_rep⟩ ↦
    ⟨hw_rep.isContinuousStrictRel_of_continuous hw_cont, hw_rep.isPerfectlySeparable⟩,
    fun ⟨hcont, hsep⟩ ↦ exists_continuous_representsTotalPreorder_Ioo R hcont
      ((exists_representsTotalPreorder_iff_isPerfectlySeparable R).mpr hsep)⟩

/-- Linear-order specialization of Debreu's theorem: on a linearly ordered topological space $X$
whose strict intervals $\{y \mid y < x\}$ and $\{y \mid x < y\}$ are open, existence of any
strictly monotone map $X \to \mathbb{R}$ implies existence of a continuous strictly monotone map
$X \to (0, 1)$. -/
theorem exists_continuous_strictMono_Ioo [LinearOrder X]
    (hcont : IsContinuousStrictRel (· < · : X → X → Prop))
    (hrep : ∃ u : X → ℝ, StrictMono u) :
    ∃ w : X → ℝ, Continuous w ∧ (∀ x, w x ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono w := by
  have hcont' : IsContinuousStrictRel (fun x y : X ↦ x ≤ y ∧ ¬ y ≤ x) := by
    simpa only [← lt_iff_le_not_ge] using hcont
  obtain ⟨u, hu⟩ := hrep
  obtain ⟨w, hw_cont, hw_Ioo, hw_rep⟩ :=
    exists_continuous_representsTotalPreorder_Ioo (· ≤ ·) hcont'
      ⟨u, representsTotalPreorder_le_iff_strictMono.mpr hu⟩
  exact ⟨w, hw_cont, hw_Ioo, representsTotalPreorder_le_iff_strictMono.mp hw_rep⟩

end DebreuTheorem

/-! ### Non-separability of the lexicographic plane -/

section LexRealWitness

/-- The lexicographic plane $\mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$ is not perfectly
separable: its uncountable family of vertical jumps $(t, 0) <_{\mathrm{lex}} (t, 1)$ cannot be
separated by any countable subset. -/
theorem not_isPerfectlySeparable_lex_real :
    ¬ IsPerfectlySeparable (· ≤ · : ℝ ×ₗ ℝ → ℝ ×ₗ ℝ → Prop) := by
  rintro ⟨D, hD_cnt, hD_sep⟩
  have hsurj : (Set.univ : Set ℝ) ⊆ (fun p : ℝ ×ₗ ℝ ↦ (ofLex p).1) '' D := by
    intro t _
    have hlt : toLex (t, (0 : ℝ)) < toLex (t, (1 : ℝ)) := Prod.Lex.right t zero_lt_one
    obtain ⟨d, hdD, h1, h2⟩ := hD_sep (lt_iff_le_not_ge.mp hlt)
    have hle1 : t ≤ (ofLex d).1 := (Prod.Lex.le_iff.mp h1).elim le_of_lt fun h ↦ h.1.le
    have hle2 : (ofLex d).1 ≤ t := (Prod.Lex.le_iff.mp h2).elim le_of_lt fun h ↦ h.1.le
    exact ⟨d, hdD, le_antisymm hle2 hle1⟩
  exact Cardinal.not_countable_real ((hD_cnt.image _).mono hsurj)

/-- The lexicographic plane $\mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$ admits no real-valued
total-preorder utility representation. -/
theorem not_exists_representsTotalPreorder_lex_real :
    ¬ ∃ u : ℝ ×ₗ ℝ → ℝ, RepresentsTotalPreorder (· ≤ ·) u := by
  rw [exists_representsTotalPreorder_iff_isPerfectlySeparable]
  exact not_isPerfectlySeparable_lex_real

/-- The lexicographic plane $\mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$ admits no strictly
monotone real-valued function. -/
theorem not_exists_strictMono_lex_real :
    ¬ ∃ u : ℝ ×ₗ ℝ → ℝ, StrictMono u := by
  rw [exists_strictMono_iff_isPerfectlySeparable]
  exact not_isPerfectlySeparable_lex_real

end LexRealWitness

end Order
