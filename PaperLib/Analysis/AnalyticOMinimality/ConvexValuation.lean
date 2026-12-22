module

public import PaperLib.Analysis.AnalyticOMinimality.OrderedExpansionField
import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
import PaperLib.ModelTheory.Semantics.Locality

/-!
# Convex Valuation, Standard Part, and $\mathbb{R}_{\mathrm{an}}^*$ Substructures

This module develops the standard convex valuation and standard part on ordered expansion fields,
proves that every substructure of a model of `realExpansionTheory anStarFamily` is elementary
(making `T_an^*` universally axiomatizable and every model o-minimal), and proves the same-cut
adjunction embedding lemma `exists_embedding_adj_of_sameCut_anStar`.

## Main declarations

- `Real.IsBoundedVal`, `Real.IsInfinitesimal`, `Real.IsInfiniteVal`, `Real.ValDominated`,
  `Real.ValEquiv`, `Real.ValLt`, `Real.ValAsymp`, `Real.HasValIn`,
  `FirstOrder.Language.dmmStd`: convex valuation and standard part on ordered expansion fields.
- `Real.substructure_isElementary_anStar`, `Real.models_anStarTheory_of_universalConsequences`,
  `Real.isOMinimal_of_models_anStar`, `Real.finite_definable_subset_substructure_anStar`,
  `Real.exists_embedding_adj_of_sameCut_anStar`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure

universe w w'

/-! ### 2. Convex Valuation and Standard Part on Ordered Expansion Fields -/

namespace Real

section ConvexValuationDefs

variable {M : Type w} [LinearOrder M] [Field M]

/-- An element `x : M` is finitely bounded in the standard convex valuation (`v(x) ≥ 0`). -/
def IsBoundedVal (x : M) : Prop := ∃ n : ℕ, |x| ≤ (n : M)

lemma isBoundedVal_def (x : M) : IsBoundedVal x = (∃ n : ℕ, |x| ≤ (n : M)) := rfl

/-- An element `x : M` is infinitesimal in the standard convex valuation (`v(x) > 0`). -/
def IsInfinitesimal (x : M) : Prop := ∀ n : ℕ, 0 < n → (n : M) * |x| ≤ 1

lemma isInfinitesimal_def (x : M) :
    IsInfinitesimal x = (∀ n : ℕ, 0 < n → (n : M) * |x| ≤ 1) := rfl

/-- An element `x : M` is infinite in the standard convex valuation (`v(x) < 0`). -/
def IsInfiniteVal (x : M) : Prop := ∀ n : ℕ, (n : M) < |x|

lemma isInfiniteVal_def (x : M) : IsInfiniteVal x = (∀ n : ℕ, (n : M) < |x|) := rfl

/-- Valuation dominance `v(x) ≥ v(y)` (i.e. `|x| ≤ n * |y|` for some `n : ℕ`). -/
def ValDominated (x y : M) : Prop := ∃ n : ℕ, |x| ≤ (n : M) * |y|

lemma valDominated_def (x y : M) : ValDominated x y = (∃ n : ℕ, |x| ≤ (n : M) * |y|) := rfl

/-- Valuation equivalence `x ≍ y` (i.e. `v(x) = v(y)`). -/
def ValEquiv (x y : M) : Prop := ValDominated x y ∧ ValDominated y x

lemma valEquiv_def (x y : M) : ValEquiv x y = (ValDominated x y ∧ ValDominated y x) := rfl

/-- Strict valuation dominance `x ≪ y` (i.e. `y ≠ 0` and `n * |x| ≤ |y|` for all `n : ℕ`). -/
def ValLt (x y : M) : Prop := y ≠ 0 ∧ ∀ n : ℕ, (n : M) * |x| ≤ |y|

lemma valLt_def (x y : M) : ValLt x y = (y ≠ 0 ∧ ∀ n : ℕ, (n : M) * |x| ≤ |y|) := rfl

/-- Asymptotic equivalence `x ~ y` (i.e. `x ≠ 0`, `y ≠ 0`, and `x / y - 1` is infinitesimal). -/
def ValAsymp (x y : M) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ IsInfinitesimal (x / y - 1)

lemma valAsymp_def (x y : M) :
    ValAsymp x y = (x ≠ 0 ∧ y ≠ 0 ∧ IsInfinitesimal (x / y - 1)) := rfl

/-- Value-group membership `v(x) ∈ v(A×)`: `x ≍ a` for some nonzero `a ∈ A`. -/
def HasValIn (A : Set M) (x : M) : Prop := ∃ a ∈ A, a ≠ 0 ∧ ValEquiv x a

lemma hasValIn_def (A : Set M) (x : M) :
    HasValIn A x = (∃ a ∈ A, a ≠ 0 ∧ ValEquiv x a) := rfl

lemma isBoundedVal_neg {x : M} (hx : IsBoundedVal x) : IsBoundedVal (-x) := by
  rcases hx with ⟨n, hn⟩; exact ⟨n, by rwa [abs_neg]⟩

lemma isInfinitesimal_neg {x : M} (hx : IsInfinitesimal x) : IsInfinitesimal (-x) :=
  fun n hn ↦ by simpa only [abs_neg] using hx n hn

lemma isBoundedVal_of_isInfinitesimal {x : M} (hx : IsInfinitesimal x) : IsBoundedVal x :=
  ⟨1, by simpa only [Nat.cast_one, one_mul] using hx 1 Nat.one_pos⟩

lemma not_isBoundedVal_iff_isInfiniteVal {x : M} : ¬ IsBoundedVal x ↔ IsInfiniteVal x := by
  simp only [isBoundedVal_def, isInfiniteVal_def, not_exists, not_le]

lemma valDominated_refl (x : M) : ValDominated x x := ⟨1, by simp⟩

lemma valEquiv_refl (x : M) : ValEquiv x x := ⟨valDominated_refl x, valDominated_refl x⟩

lemma valEquiv_symm {x y : M} (h : ValEquiv x y) : ValEquiv y x := ⟨h.2, h.1⟩

end ConvexValuationDefs

section ConvexValuation

variable {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]

lemma isBoundedVal_zero : IsBoundedVal (0 : M) := ⟨0, by simp⟩

lemma isBoundedVal_one : IsBoundedVal (1 : M) := ⟨1, by simp⟩

lemma isBoundedVal_natCast (n : ℕ) : IsBoundedVal (n : M) := ⟨n, by simp⟩

lemma isBoundedVal_abs {x : M} (hx : IsBoundedVal x) : IsBoundedVal |x| := by
  rcases hx with ⟨n, hn⟩; exact ⟨n, by rwa [abs_abs]⟩

lemma isBoundedVal_add {x y : M} (hx : IsBoundedVal x) (hy : IsBoundedVal y) :
    IsBoundedVal (x + y) := by
  rcases hx with ⟨m, hm⟩; rcases hy with ⟨n, hn⟩
  refine ⟨m + n, (abs_add_le x y).trans ?_⟩
  rw [Nat.cast_add]; exact add_le_add hm hn

lemma isBoundedVal_sub {x y : M} (hx : IsBoundedVal x) (hy : IsBoundedVal y) :
    IsBoundedVal (x - y) := by
  rw [sub_eq_add_neg]; exact isBoundedVal_add hx (isBoundedVal_neg hy)

lemma isBoundedVal_mul {x y : M} (hx : IsBoundedVal x) (hy : IsBoundedVal y) :
    IsBoundedVal (x * y) := by
  rcases hx with ⟨m, hm⟩; rcases hy with ⟨n, hn⟩
  refine ⟨m * n, ?_⟩
  rw [abs_mul, Nat.cast_mul]
  exact mul_le_mul hm hn (abs_nonneg y) (Nat.cast_nonneg m)

lemma dmmInf_zero : IsInfinitesimal (0 : M) := fun _ _ ↦ by simp

lemma dmmInf_of_abs_le {x y : M} (hxy : |x| ≤ |y|) (hy : IsInfinitesimal y) :
    IsInfinitesimal x := fun n hn ↦
  (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n)).trans (hy n hn)

lemma dmmInf_add {x y : M} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x + y) := fun n hn ↦ by
  have h1 : ((2 * n : ℕ) : M) * |x| ≤ 1 := hx (2 * n) (by omega)
  have h2 : ((2 * n : ℕ) : M) * |y| ≤ 1 := hy (2 * n) (by omega)
  have h3 : (n : M) * |x + y| ≤ (n : M) * |x| + (n : M) * |y| := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le x y) (Nat.cast_nonneg n)
  push_cast at h1 h2
  linarith

lemma dmmInf_sub {x y : M} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x - y) := by
  rw [sub_eq_add_neg]; exact dmmInf_add hx (isInfinitesimal_neg hy)

lemma isInfinitesimal_mul_bounded {x y : M} (hx : IsInfinitesimal x) (hy : IsBoundedVal y) :
    IsInfinitesimal (x * y) := fun n hn ↦ by
  rcases hy with ⟨m, hm⟩
  have hpos : 0 < n * (m + 1) := Nat.mul_pos hn (Nat.succ_pos m)
  have h1 : ((n * (m + 1) : ℕ) : M) * |x| ≤ 1 := hx (n * (m + 1)) hpos
  have hle : (n : M) * |x * y| ≤ ((n * (m + 1) : ℕ) : M) * |x| := by
    rw [abs_mul, Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (hm.trans ?_) (abs_nonneg x)
    exact Nat.cast_le.mpr (Nat.le_succ m)
  exact hle.trans h1

lemma isInfinitesimal_iff_inv_isInfiniteVal {x : M} (hx : x ≠ 0) :
    IsInfinitesimal x ↔ IsInfiniteVal x⁻¹ := by
  constructor
  · intro h n
    have h1 := h (n + 1) (Nat.succ_pos n)
    have hxpos : 0 < |x| := abs_pos.mpr hx
    rw [abs_inv, inv_eq_one_div, lt_div_iff₀ hxpos]
    have hlt : (n : M) * |x| < ((n + 1 : ℕ) : M) * |x| := by
      push_cast; nlinarith
    exact lt_of_lt_of_le hlt h1
  · intro h n hn
    have h1 := h n
    have hxpos : 0 < |x| := abs_pos.mpr hx
    rw [abs_inv, inv_eq_one_div, lt_div_iff₀ hxpos] at h1
    exact h1.le

lemma valDominated_trans {x y z : M} (hxy : ValDominated x y) (hyz : ValDominated y z) :
    ValDominated x z := by
  rcases hxy with ⟨m, hm⟩; rcases hyz with ⟨n, hn⟩
  refine ⟨m * n, hm.trans ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m)

lemma valDominated_iff_div_isBoundedVal {x y : M} (hy : y ≠ 0) :
    ValDominated x y ↔ IsBoundedVal (x / y) := by
  simp only [valDominated_def, isBoundedVal_def, abs_div, div_le_iff₀ (abs_pos.mpr hy)]

lemma valLt_iff_div_isInfinitesimal {x y : M} :
    ValLt x y ↔ y ≠ 0 ∧ IsInfinitesimal (x / y) := by
  constructor
  · rintro ⟨hy, hall⟩
    refine ⟨hy, fun n hn ↦ ?_⟩
    rw [abs_div, mul_div_assoc', div_le_one (abs_pos.mpr hy)]
    exact hall n
  · rintro ⟨hy, hinf⟩
    refine ⟨hy, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 := hinf n hn
      rwa [abs_div, mul_div_assoc', div_le_one (abs_pos.mpr hy)] at h1

lemma valLt_iff_dominated_not_dominated {x y : M} :
    ValLt x y ↔ ValDominated x y ∧ ¬ ValDominated y x := by
  constructor
  · rintro ⟨hy, hall⟩
    refine ⟨⟨1, by simpa only [Nat.cast_one, one_mul] using hall 1⟩, ?_⟩
    rintro ⟨n, hn⟩
    have h1 := hall (n + 1)
    by_cases hx : x = 0
    · rw [hx, abs_zero, mul_zero] at hn
      exact (abs_pos.mpr hy).not_ge hn
    · have hxpos : 0 < |x| := abs_pos.mpr hx
      have hlt : (n : M) * |x| < ((n + 1 : ℕ) : M) * |x| := by push_cast; nlinarith
      linarith
  · rintro ⟨_, hnot⟩
    have hy : y ≠ 0 := by
      intro hy0; subst hy0; exact hnot ⟨0, by simp⟩
    refine ⟨hy, fun n ↦ ?_⟩
    by_contra hgt
    exact hnot ⟨n, (not_le.mp hgt).le⟩

lemma valEquiv_trans {x y z : M} (h1 : ValEquiv x y) (h2 : ValEquiv y z) : ValEquiv x z :=
  ⟨valDominated_trans h1.1 h2.1, valDominated_trans h2.2 h1.2⟩

lemma valEquiv_mul {x₁ y₁ x₂ y₂ : M} (h1 : ValEquiv x₁ y₁) (h2 : ValEquiv x₂ y₂) :
    ValEquiv (x₁ * x₂) (y₁ * y₂) := by
  have hd : ∀ {a b c d : M}, ValDominated a b → ValDominated c d →
      ValDominated (a * c) (b * d) := by
    rintro a b c d ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m * n, ?_⟩
    rw [abs_mul, abs_mul, Nat.cast_mul, show (m : M) * n * (|b| * |d|) =
      ((m : M) * |b|) * ((n : M) * |d|) by ring]
    exact mul_le_mul hm hn (abs_nonneg c) (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg b))
  exact ⟨hd h1.1 h2.1, hd h1.2 h2.2⟩

lemma valEquiv_inv {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) (h : ValEquiv x y) :
    ValEquiv x⁻¹ y⁻¹ := by
  have hd : ∀ {a b : M}, a ≠ 0 → b ≠ 0 → ValDominated a b → ValDominated b⁻¹ a⁻¹ := by
    rintro a b ha hb ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hha : 0 < |a| := abs_pos.mpr ha
    have hhb : 0 < |b| := abs_pos.mpr hb
    rw [abs_inv, abs_inv, inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hhb hha]
    simpa only [one_mul, mul_comm |b|] using hn
  exact ⟨hd hy hx h.2, hd hx hy h.1⟩

lemma valEquiv_div {x₁ y₁ x₂ y₂ : M} (hx₂ : x₂ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h1 : ValEquiv x₁ y₁) (h2 : ValEquiv x₂ y₂) : ValEquiv (x₁ / x₂) (y₁ / y₂) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact valEquiv_mul h1 (valEquiv_inv hx₂ hy₂ h2)

lemma valEquiv_abs_left (x : M) : ValEquiv |x| x :=
  ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩

lemma valEquiv_ne_zero {x y : M} (h : ValEquiv x y) (hx : x ≠ 0) : y ≠ 0 := by
  intro hy0; subst hy0
  rcases h.1 with ⟨n, hn⟩
  rw [abs_zero, mul_zero] at hn
  exact (abs_pos.mpr hx).not_ge hn

lemma valAsymp_refl {x : M} (hx : x ≠ 0) : ValAsymp x x :=
  ⟨hx, hx, by rw [div_self hx, sub_self]; exact dmmInf_zero⟩

lemma valAsymp_valEquiv {x y : M} (h : ValAsymp x y) : ValEquiv x y := by
  rcases h with ⟨hx, hy, hinf⟩
  have hhalf : |x / y - 1| ≤ (2 : M)⁻¹ := by
    have h2 := hinf 2 (by omega)
    rw [Nat.cast_ofNat] at h2
    rw [inv_eq_one_div, le_div_iff₀' (by positivity : (0 : M) < 2)]
    exact h2
  have hinv2 : (2 : M)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith [zero_lt_one' M]
  have h1 : |x / y| ≤ 2 := by
    have htri := abs_sub_abs_le_abs_sub (x / y) 1
    rw [abs_one] at htri
    linarith
  have h2 : (2 : M)⁻¹ ≤ |x / y| := by
    have htri := abs_sub_abs_le_abs_sub 1 (x / y)
    rw [abs_one, abs_sub_comm] at htri
    have hhalf2 : (2 : M)⁻¹ + (2 : M)⁻¹ = 1 := by field_simp; ring
    linarith
  refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩⟩
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hy)] at h1
    simpa only [Nat.cast_ofNat] using h1
  · rw [abs_div, le_div_iff₀ (abs_pos.mpr hy)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : M) ≤ 2 by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : M) ≠ 0), one_mul] at h3
    simpa only [Nat.cast_ofNat] using h3

lemma valAsymp_symm {x y : M} (h : ValAsymp x y) : ValAsymp y x := by
  rcases h with ⟨hx, hy, hinf⟩
  refine ⟨hy, hx, ?_⟩
  have heq : y / x - 1 = -(x / y - 1) * (y / x) := by field_simp; ring
  rw [heq]
  have hbd : IsBoundedVal (y / x) :=
    (valDominated_iff_div_isBoundedVal hx).mp (valAsymp_valEquiv ⟨hx, hy, hinf⟩).2
  exact isInfinitesimal_mul_bounded (isInfinitesimal_neg hinf) hbd

lemma valAsymp_trans {x y z : M} (h1 : ValAsymp x y) (h2 : ValAsymp y z) : ValAsymp x z := by
  rcases h1 with ⟨hx, hy, hinf1⟩
  rcases h2 with ⟨_, hz, hinf2⟩
  refine ⟨hx, hz, ?_⟩
  have heq : x / z - 1 = (x / y - 1) * (y / z) + (y / z - 1) := by field_simp; ring
  rw [heq]
  have hbd : IsBoundedVal (y / z) :=
    (valDominated_iff_div_isBoundedVal hz).mp (valAsymp_valEquiv ⟨hy, hz, hinf2⟩).1
  exact dmmInf_add (isInfinitesimal_mul_bounded hinf1 hbd) hinf2

lemma valAsymp_mul {x₁ y₁ x₂ y₂ : M} (h1 : ValAsymp x₁ y₁) (h2 : ValAsymp x₂ y₂) :
    ValAsymp (x₁ * x₂) (y₁ * y₂) := by
  rcases h1 with ⟨hx₁, hy₁, hinf1⟩
  rcases h2 with ⟨hx₂, hy₂, hinf2⟩
  refine ⟨mul_ne_zero hx₁ hx₂, mul_ne_zero hy₁ hy₂, ?_⟩
  have heq : (x₁ * x₂) / (y₁ * y₂) - 1 = (x₁ / y₁ - 1) * (x₂ / y₂) + (x₂ / y₂ - 1) := by
    field_simp; ring
  rw [heq]
  have hbd : IsBoundedVal (x₂ / y₂) :=
    (valDominated_iff_div_isBoundedVal hy₂).mp (valAsymp_valEquiv ⟨hx₂, hy₂, hinf2⟩).1
  exact dmmInf_add (isInfinitesimal_mul_bounded hinf1 hbd) hinf2

lemma valAsymp_inv {x y : M} (h : ValAsymp x y) : ValAsymp x⁻¹ y⁻¹ := by
  rcases valAsymp_symm h with ⟨hy, hx, hinf⟩
  refine ⟨inv_ne_zero hx, inv_ne_zero hy, ?_⟩
  simpa only [div_eq_mul_inv, inv_inv, mul_comm] using hinf

lemma valAsymp_div {x₁ y₁ x₂ y₂ : M} (h1 : ValAsymp x₁ y₁) (h2 : ValAsymp x₂ y₂) :
    ValAsymp (x₁ / x₂) (y₁ / y₂) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact valAsymp_mul h1 (valAsymp_inv h2)

lemma valAsymp_add_of_valLt {x y : M} (h : ValLt x y) : ValAsymp (y + x) y := by
  obtain ⟨hy, hinf⟩ := valLt_iff_div_isInfinitesimal.mp h
  have hxy : (y + x) / y - 1 = x / y := by field_simp; ring
  have hne : y + x ≠ 0 := by
    intro h0
    have hneg : x / y = -1 := by
      have : x = -y := eq_neg_of_add_eq_zero_right h0
      rw [this, neg_div, div_self hy]
    have h2 := hinf 2 (by omega)
    rw [hneg, abs_neg, abs_one, mul_one] at h2
    have h1 : (1 : M) < 2 := by linarith [zero_lt_one' M]
    exact h1.not_ge (by simpa only [Nat.cast_ofNat] using h2)
  exact ⟨hne, hy, hxy ▸ hinf⟩

lemma valAsymp_same_sign {x y : M} (h : ValAsymp x y) (hy : 0 < y) : 0 < x := by
  rcases h with ⟨_, _, hinf⟩
  have h2 := hinf 2 (by omega)
  have hle : |x / y - 1| ≤ (2 : M)⁻¹ := by
    rw [Nat.cast_ofNat] at h2
    rw [inv_eq_one_div, le_div_iff₀' (by positivity : (0 : M) < 2)]
    exact h2
  have hge : 1 - (2 : M)⁻¹ ≤ x / y := by linarith [(abs_le.mp hle).1]
  have hpos : (0 : M) < 1 - (2 : M)⁻¹ := by
    have : (2 : M)⁻¹ + (2 : M)⁻¹ = 1 := by field_simp; ring
    have : (0 : M) < (2 : M)⁻¹ := by positivity
    linarith
  exact (div_pos_iff_of_pos_right hy).mp (hpos.trans_le hge)

lemma valAsymp_pow {x y : M} (h : ValAsymp x y) (k : ℕ) : ValAsymp (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using valAsymp_refl (one_ne_zero (α := M))
  | succ k ih => simpa only [pow_succ] using valAsymp_mul ih h

lemma valAsymp_zpow {x y : M} (h : ValAsymp x y) (z : ℤ) : ValAsymp (x ^ z) (y ^ z) := by
  cases z with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using valAsymp_pow h k
  | negSucc k => simpa only [zpow_negSucc] using valAsymp_inv (valAsymp_pow h (k + 1))

lemma valLt_mul_left {x y z : M} (h : ValLt x y) (hz : z ≠ 0) : ValLt (z * x) (z * y) := by
  obtain ⟨hy, hinf⟩ := valLt_iff_div_isInfinitesimal.mp h
  rw [valLt_iff_div_isInfinitesimal]
  refine ⟨mul_ne_zero hz hy, ?_⟩
  simpa only [mul_div_mul_left _ _ hz] using hinf

lemma valLt_of_valEquiv_left {x x' y : M} (hx : ValEquiv x x') (h : ValLt x' y) : ValLt x y := by
  rw [valLt_iff_dominated_not_dominated] at h ⊢
  exact ⟨valDominated_trans hx.1 h.1, fun hdom ↦ h.2 (valDominated_trans hdom hx.1)⟩

lemma valLt_of_valEquiv_right {x y y' : M} (hy : ValEquiv y y') (h : ValLt x y) : ValLt x y' := by
  rw [valLt_iff_dominated_not_dominated] at h ⊢
  exact ⟨valDominated_trans h.1 hy.1, fun hdom ↦ h.2 (valDominated_trans hy.1 hdom)⟩

lemma valLt_trans {x y z : M} (h1 : ValLt x y) (h2 : ValLt y z) : ValLt x z := by
  rw [valLt_iff_dominated_not_dominated] at h1 h2 ⊢
  exact ⟨valDominated_trans h1.1 h2.1, fun hdom ↦ h2.2 (valDominated_trans hdom h1.1)⟩

lemma not_valLt_self (x : M) : ¬ ValLt x x := fun h ↦
  (valLt_iff_dominated_not_dominated.mp h).2 (valDominated_refl x)

lemma valEquiv_or_valLt (x y : M) :
    ValEquiv x y ∨ ValLt x y ∨ ValLt y x := by
  by_cases h1 : ValDominated x y
  · by_cases h2 : ValDominated y x
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl (valLt_iff_dominated_not_dominated.mpr ⟨h1, h2⟩))
  · right; right
    rw [valLt_iff_dominated_not_dominated]
    refine ⟨?_, h1⟩
    by_contra h2
    have hno : ∀ n : ℕ, (n : M) * |x| < |y| := fun n ↦
      lt_of_not_ge fun hle ↦ h2 ⟨n, hle⟩
    exact h1 ⟨1, by simpa only [Nat.cast_one, one_mul] using (hno 1).le⟩

end ConvexValuation

end Real

namespace FirstOrder.Language

/-- Standard part of a finitely bounded element of `M` in `ℝ`. -/
noncomputable def dmmStd (F : Real.FunctionFamily) {M : Type w}
    [LinearOrder M] [(realExpansion F).Structure M] (x : M) : ℝ :=
  sSup {r : ℝ | dmmEmbed F M r ≤ x}

lemma stdPart_def {F : Real.FunctionFamily} {M : Type w}
    [LinearOrder M] [(realExpansion F).Structure M] (x : M) :
    dmmStd F x = sSup {r : ℝ | dmmEmbed F M r ≤ x} := rfl

section StandardPartAndRpowValuation

variable {F : Real.FunctionFamily} {M : Type w}
  [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
  [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences]

lemma isInfinitesimal_iff_lt_realEmbed {x : M} :
    Real.IsInfinitesimal x ↔ ∀ r : ℝ, 0 < r → |x| < dmmEmbed F M r := by
  constructor
  · intro h r hr
    obtain ⟨n, hn⟩ := exists_nat_gt (r⁻¹)
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exfalso; linarith [inv_pos.mpr hr]
      · exact hpos
    have hnr : (1 : ℝ) < (n : ℝ) * r := by
      have h1 := mul_lt_mul_of_pos_right hn hr
      rwa [inv_mul_cancel₀ hr.ne'] at h1
    have hnrM : (1 : M) < (n : M) * dmmEmbed F M r := by
      have hle := (realEmbed_lt_iff (F := F) (M := M)).mpr hnr
      simpa only [realEmbed_one, realEmbed_mul, realEmbed_natCast] using hle
    have hinf := h n hn_pos
    have hlt : (n : M) * |x| < (n : M) * dmmEmbed F M r := hinf.trans_lt hnrM
    exact lt_of_mul_lt_mul_left hlt (Nat.cast_nonneg n)
  · intro h n hn
    have hr : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    have hlt := h (n : ℝ)⁻¹ hr
    rw [realEmbed_inv, realEmbed_natCast] at hlt
    have h1 := mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hn : (0 : M) < n)
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')] at h1
    exact h1.le

lemma isInfinitesimal_sub_realEmbed_stdPart {x : M} (hx : Real.IsBoundedVal x) :
    Real.IsInfinitesimal (x - dmmEmbed F M (dmmStd F x)) := by
  rcases hx with ⟨N, hN⟩
  let S : Set ℝ := {r : ℝ | dmmEmbed F M r ≤ x}
  have hS_ne : S.Nonempty := ⟨-(N : ℝ), by
    change dmmEmbed F M (-(N : ℝ)) ≤ x
    rw [realEmbed_neg, realEmbed_natCast]
    linarith [(abs_le.mp hN).1]⟩
  have hS_bdd : BddAbove S := ⟨(N : ℝ), fun r hr ↦ by
    have h1 : dmmEmbed F M r ≤ dmmEmbed F M (N : ℝ) := by
      rw [realEmbed_natCast]; exact hr.trans (abs_le.mp hN).2
    exact (realEmbed_le_iff (F := F) (M := M)).mp h1⟩
  rw [isInfinitesimal_iff_lt_realEmbed (F := F)]
  intro ε hε
  have hlt1 : dmmStd F x - ε / 2 < sSup S := by
    rw [stdPart_def]; linarith
  obtain ⟨r₁, hr₁S, hr₁gt⟩ := exists_lt_of_lt_csSup hS_ne hlt1
  have hr₂_not : dmmStd F x + ε / 2 ∉ S := fun hmem ↦ by
    have hle := le_csSup hS_bdd hmem
    rw [stdPart_def] at hle; linarith
  have hlow : dmmEmbed F M (dmmStd F x - ε) < x := by
    have h1 : dmmEmbed F M (dmmStd F x - ε) < dmmEmbed F M r₁ :=
      (realEmbed_lt_iff (F := F) (M := M)).mpr (by linarith)
    exact h1.trans_le hr₁S
  have hhigh : x < dmmEmbed F M (dmmStd F x + ε) := by
    have h1 : x < dmmEmbed F M (dmmStd F x + ε / 2) := lt_of_not_ge hr₂_not
    have h2 : dmmEmbed F M (dmmStd F x + ε / 2) < dmmEmbed F M (dmmStd F x + ε) :=
      (realEmbed_lt_iff (F := F) (M := M)).mpr (by linarith)
    exact h1.trans h2
  rw [realEmbed_sub] at hlow
  rw [realEmbed_add] at hhigh
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma stdPart_eq_of_isInfinitesimal_sub {x : M} {r : ℝ}
    (h : Real.IsInfinitesimal (x - dmmEmbed F M r)) : dmmStd F x = r := by
  have hx : Real.IsBoundedVal x := by
    obtain ⟨N, hN⟩ := exists_nat_gt |r|
    have hrbd : Real.IsBoundedVal (dmmEmbed F M r) := by
      refine ⟨N, ?_⟩
      have h1 := (realEmbed_le_iff (F := F) (M := M)).mpr (abs_le.mp hN.le).1
      have h2 := (realEmbed_le_iff (F := F) (M := M)).mpr (abs_le.mp hN.le).2
      rw [realEmbed_neg, realEmbed_natCast] at h1
      rw [realEmbed_natCast] at h2
      exact abs_le.mpr ⟨h1, h2⟩
    have := Real.isBoundedVal_add (Real.isBoundedVal_of_isInfinitesimal h) hrbd
    simpa only [sub_add_cancel] using this
  have hdiff : Real.IsInfinitesimal (dmmEmbed F M (dmmStd F x - r)) := by
    have h1 := Real.dmmInf_sub h (isInfinitesimal_sub_realEmbed_stdPart (F := F) hx)
    have heq : (x - dmmEmbed F M r) - (x - dmmEmbed F M (dmmStd F x)) =
        dmmEmbed F M (dmmStd F x - r) := by
      rw [realEmbed_sub]; ring
    rwa [heq] at h1
  by_contra hne
  have hpos : 0 < |dmmStd F x - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlt := (isInfinitesimal_iff_lt_realEmbed (F := F)).mp hdiff |dmmStd F x - r| hpos
  have habs : |dmmEmbed F M (dmmStd F x - r)| = dmmEmbed F M |dmmStd F x - r| := by
    rcases le_total 0 (dmmStd F x - r) with hs | hs
    · rw [abs_of_nonneg hs, abs_of_nonneg]
      rw [← realEmbed_zero (F := F) (M := M), realEmbed_le_iff]; exact hs
    · rw [abs_of_nonpos hs, realEmbed_neg, abs_of_nonpos]
      rw [← realEmbed_zero (F := F) (M := M), realEmbed_le_iff]; exact hs
  rw [habs] at hlt
  exact lt_irrefl _ hlt

@[simp] lemma stdPart_realEmbed (r : ℝ) : dmmStd F (dmmEmbed F M r) = r :=
  stdPart_eq_of_isInfinitesimal_sub (F := F) (by rw [sub_self]; exact Real.dmmInf_zero)

lemma valEquiv_iff_exists_realEmbed_valAsymp {x y : M} (hy : y ≠ 0) :
    Real.ValEquiv x y ↔ ∃ r : ℝ, r ≠ 0 ∧ Real.ValAsymp x (dmmEmbed F M r * y) := by
  constructor
  · intro h
    have hx : x ≠ 0 := Real.valEquiv_ne_zero (Real.valEquiv_symm h) hy
    have hbd : Real.IsBoundedVal (x / y) := (Real.valDominated_iff_div_isBoundedVal hy).mp h.1
    let r : ℝ := dmmStd F (x / y)
    have hinf : Real.IsInfinitesimal (x / y - dmmEmbed F M r) :=
      isInfinitesimal_sub_realEmbed_stdPart (F := F) hbd
    have hr : r ≠ 0 := by
      intro hr0
      rw [hr0, realEmbed_zero, sub_zero] at hinf
      have hlt : Real.ValLt x y := Real.valLt_iff_div_isInfinitesimal.mpr ⟨hy, hinf⟩
      exact (Real.valLt_iff_dominated_not_dominated.mp hlt).2 h.2
    have hrmul : dmmEmbed F M r * y ≠ 0 :=
      mul_ne_zero (fun h0 ↦ hr (realEmbed_injective (F := F) (h0.trans realEmbed_zero.symm))) hy
    refine ⟨r, hr, hx, hrmul, ?_⟩
    have heq : x / (dmmEmbed F M r * y) - 1 = (x / y - dmmEmbed F M r) * dmmEmbed F M r⁻¹ := by
      rw [realEmbed_inv]
      have hrM : dmmEmbed F M r ≠ 0 :=
        fun h0 ↦ hr (realEmbed_injective (F := F) (h0.trans realEmbed_zero.symm))
      field_simp
    rw [heq]
    have hr_bd : Real.IsBoundedVal (dmmEmbed F M r⁻¹) := by
      obtain ⟨N, hN⟩ := exists_nat_gt |r⁻¹|
      refine ⟨N, ?_⟩
      have h1 := (realEmbed_le_iff (F := F) (M := M)).mpr (abs_le.mp hN.le).1
      have h2 := (realEmbed_le_iff (F := F) (M := M)).mpr (abs_le.mp hN.le).2
      rw [realEmbed_neg, realEmbed_natCast] at h1
      rw [realEmbed_natCast] at h2
      exact abs_le.mpr ⟨h1, h2⟩
    exact Real.isInfinitesimal_mul_bounded hinf hr_bd
  · rintro ⟨r, hr, ha⟩
    have heq1 : Real.ValEquiv x (dmmEmbed F M r * y) := Real.valAsymp_valEquiv ha
    have hrM : Real.ValEquiv (dmmEmbed F M r) 1 := by
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt |r|
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt |r⁻¹|
      have hdom : ∀ s : ℝ, ∀ N : ℕ, |s| ≤ N → |dmmEmbed F M s| ≤ (N : M) := fun s N hN ↦ by
        have h1 := (realEmbed_le_iff (F := F) (M := M)).mpr (abs_le.mp hN).1
        have h2 := (realEmbed_le_iff (F := F) (M := M)).mpr (abs_le.mp hN).2
        rw [realEmbed_neg, realEmbed_natCast] at h1
        rw [realEmbed_natCast] at h2
        exact abs_le.mpr ⟨h1, h2⟩
      refine ⟨⟨N₁, by simpa only [abs_one, mul_one] using hdom r N₁ hN₁.le⟩,
        ⟨N₂, ?_⟩⟩
      have h2 := hdom r⁻¹ N₂ hN₂.le
      rw [realEmbed_inv, abs_inv] at h2
      have hrMne : dmmEmbed F M r ≠ 0 :=
        fun h0 ↦ hr (realEmbed_injective (F := F) (h0.trans realEmbed_zero.symm))
      have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (dmmEmbed F M r))
      rw [inv_mul_cancel₀ (abs_pos.mpr hrMne).ne'] at h3
      rwa [abs_one]
    have heq2 : Real.ValEquiv (dmmEmbed F M r * y) y := by
      simpa only [one_mul] using Real.valEquiv_mul hrM (Real.valEquiv_refl y)
    exact Real.valEquiv_trans heq1 heq2

lemma hasValIn_iff_exists_valAsymp (A : (realExpansion F).Substructure M) {x : M} :
    Real.HasValIn (A : Set M) x ↔ ∃ a ∈ A, a ≠ 0 ∧ Real.ValAsymp x a := by
  constructor
  · rintro ⟨a, haA, ha0, hveq⟩
    obtain ⟨r, hr0, ha⟩ := (valEquiv_iff_exists_realEmbed_valAsymp (F := F) ha0).mp hveq
    exact ⟨dmmEmbed F M r * a, substructure_mul_mem A (substructure_realEmbed_mem A r) haA,
      ha.2.1, ha⟩
  · rintro ⟨a, haA, ha0, ha⟩
    exact ⟨a, haA, ha0, Real.valAsymp_valEquiv ha⟩

lemma valAsymp_rootM (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1) (d : ℕ)
    {x y : M} (hx : 0 < x) (hy : 0 < y) (h : Real.ValAsymp x y) :
    Real.ValAsymp (rootM F hroot d x) (rootM F hroot d y) := by
  have hrx : 0 < rootM F hroot d x := rootM_pos hroot d hx
  have hry : 0 < rootM F hroot d y := rootM_pos hroot d hy
  refine ⟨hrx.ne', hry.ne', ?_⟩
  let u : M := rootM F hroot d x / rootM F hroot d y
  have hu_pos : 0 < u := div_pos hrx hry
  have hu_pow : u ^ (d + 1) = x / y := by
    rw [div_pow, rootM_pow hroot d hx, rootM_pow hroot d hy]
  have hgeom : u ^ (d + 1) - 1 = (u - 1) * ∑ i ∈ Finset.range (d + 1), u ^ i := by
    rw [mul_comm]; exact (geom_sum_mul u (d + 1)).symm
  have hsum_ge : (1 : M) ≤ ∑ i ∈ Finset.range (d + 1), u ^ i := by
    have h0 : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    have hnn : ∀ i ∈ Finset.range (d + 1), 0 ≤ u ^ i := fun i _ ↦ pow_nonneg hu_pos.le i
    have hsingle := Finset.single_le_sum hnn h0
    simpa only [pow_zero] using hsingle
  have hle : |u - 1| ≤ |x / y - 1| := by
    rw [← hu_pow, hgeom, abs_mul, abs_of_nonneg (zero_le_one.trans hsum_ge)]
    exact le_mul_of_one_le_right (abs_nonneg _) hsum_ge
  exact Real.dmmInf_of_abs_le hle h.2.2

lemma valAsymp_rpowM (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1)
    {x y : M} (hx : 0 < x) (hy : 0 < y) (h : Real.ValAsymp x y) (q : ℚ) :
    Real.ValAsymp (rpowM F hroot x q) (rpowM F hroot y q) := by
  rw [rpowM_def, rpowM_def]
  exact Real.valAsymp_zpow (valAsymp_rootM hroot (q.den - 1) hx hy h) q.num

lemma valEquiv_rpowM (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1)
    {x y : M} (hx : 0 < x) (hy : 0 < y) (h : Real.ValEquiv x y) (q : ℚ) :
    Real.ValEquiv (rpowM F hroot x q) (rpowM F hroot y q) := by
  obtain ⟨r, hr0, ha⟩ := (valEquiv_iff_exists_realEmbed_valAsymp (F := F) hy.ne').mp h
  have hrpos : 0 < r := by
    have hrmul : 0 < dmmEmbed F M r * y := Real.valAsymp_same_sign (Real.valAsymp_symm ha) hx
    have hrM : 0 < dmmEmbed F M r := (mul_pos_iff_of_pos_right hy).mp hrmul
    rw [← realEmbed_zero (F := F) (M := M), realEmbed_lt_iff] at hrM
    exact hrM
  have hrMpos : 0 < dmmEmbed F M r := by
    rw [← realEmbed_zero (F := F) (M := M), realEmbed_lt_iff]; exact hrpos
  have ha_rp := valAsymp_rpowM hroot hx (mul_pos hrMpos hy) ha q
  rw [rpowM_mul hroot hrMpos hy] at ha_rp
  have hreal_rp : rpowM F hroot (dmmEmbed F M r) q = dmmEmbed F M (r ^ (q : ℝ)) := by
    refine rpowM_eq_of_pow hroot hrMpos ?_ q ?_
    · rw [← realEmbed_zero (F := F) (M := M), realEmbed_lt_iff]
      exact Real.rpow_pos_of_pos hrpos _
    · simp only [← realEmbedRingHom_apply (F := F) (M := M), ← map_pow, ← map_zpow₀]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le, ← Real.rpow_intCast]
      congr 1
      rw [Rat.cast_def]
      have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      field_simp
  rw [hreal_rp] at ha_rp
  exact (valEquiv_iff_exists_realEmbed_valAsymp (F := F)
    (rpowM_pos hroot hy q).ne').mpr ⟨r ^ (q : ℝ), (Real.rpow_pos_of_pos hrpos _).ne', ha_rp⟩

end StandardPartAndRpowValuation

end FirstOrder.Language

/-! ### 3. Elementary Substructures, Universal Axiomatizability, and Same-Cut Adjunction for
$\mathbb{R}_{\mathrm{an}}^*$ -/

namespace Real

section AnStarSubstructures

private noncomputable abbrev L_anStar : Language := realExpansion anStarFamily

private noncomputable abbrev T_anStar : L_anStar.Theory := realExpansionTheory anStarFamily

private lemma anStarFamily_inv_mem : dmmInvFun ∈ anStarFamily 1 :=
  anInvFamily_subset_anStarFamily 1 (by simp [anInvFamily_def, invFunctionFamily_def])

private lemma anStarFamily_root_mem (d : ℕ) : rootUnaryFun d ∈ anStarFamily 1 := by
  simp [anStarFamily_def, rootFunctionFamily_def]

private lemma term_realize_snoc_subtype {M : Type w} [L_anStar.Structure M]
    (A : L_anStar.Substructure M) {n : ℕ} (t : L_anStar.Term (Fin n)) (x : Fin n → A) :
    t.realize (fun i ↦ (x i : M)) = ((t.realize x : A) : M) :=
  HomClass.realize_term A.subtype (t := t) (v := x)

/-- Every substructure of a model of `realExpansionTheory anStarFamily` is elementary. -/
theorem substructure_isElementary_anStar {M : Type w} [(realExpansion anStarFamily).Structure M]
    [hM : M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) : A.IsElementary := by
  refine A.isElementary_of_exists fun n φ x a ha ↦ ?_
  let φ' : L_anStar.Formula (Fin (n + 1)) :=
    φ.toFormula.relabel (Sum.elim Empty.elim id)
  obtain ⟨ψ, hψQF, hIff⟩ := hasQuantifierElimination_anStarFamily.exists_isQF φ'
  let S : Set (Fin (n + 1) → ℝ) := {z | ψ.Realize z Fin.elim0}
  have hS_qf : IsQFDefinableIn anStarFamily S := by
    rw [← realExpansion_isQFDefinable_iff_isQFDefinableIn (A := ∅)]
    rw [Set.empty_isQFDefinable_iff]
    exact ⟨ψ, hψQF, rfl⟩
  obtain ⟨N, ts, hts_term, hts_wit⟩ := exists_isTermFun_witness_anStar hS_qf
  choose τ hτ using fun i : Fin N ↦ isTermFun_iff_exists_term.mp (hts_term i)
  let ψ_bd : L_anStar.BoundedFormula Empty (n + 1) :=
    BoundedFormula.relabel (fun i : Fin (n + 1) ↦ Sum.inr i) ψ
  have hψ_bd_ℝ : ∀ (e : Empty → ℝ) (z : Fin (n + 1) → ℝ),
      ψ_bd.Realize e z ↔ ψ.Realize z Fin.elim0 := fun e z ↦ by
    simp only [ψ_bd, BoundedFormula.realize_relabel]
    exact iff_of_eq (congrArg (ψ.Realize z) (Subsingleton.elim _ _))
  have hψ_bd_M : ∀ (e : Empty → M) (z : Fin (n + 1) → M),
      ψ_bd.Realize e z ↔ ψ.Realize z Fin.elim0 := fun e z ↦ by
    simp only [ψ_bd, BoundedFormula.realize_relabel]
    exact iff_of_eq (congrArg (ψ.Realize z) (Subsingleton.elim _ _))
  let θ : Fin N → L_anStar.BoundedFormula Empty n := fun i ↦
    BoundedFormula.relabel id (ψ.subst
      (Fin.lastCases ((τ i).relabel Sum.inr) (fun j ↦ Term.var (Sum.inr j))))
  have hθ_ℝ : ∀ (i : Fin N) (e : Empty → ℝ) (v : Fin n → ℝ),
      (θ i).Realize e v ↔ ψ.Realize (Fin.snoc v ((τ i).realize v)) Fin.elim0 := fun i e v ↦ by
    simp only [θ, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
    refine iff_of_eq (congrArg₂ ψ.Realize ?_ (Subsingleton.elim _ _))
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Fin.lastCases_last, Fin.snoc_last, Term.realize_relabel]
      exact congrArg (τ i).realize (funext fun l ↦ by simp)
    · simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, Term.realize_var, Function.comp_apply,
        id_eq, Sum.elim_inr]
      rfl
  have hθ_M : ∀ (i : Fin N) (e : Empty → M) (v : Fin n → M),
      (θ i).Realize e v ↔ ψ.Realize (Fin.snoc v ((τ i).realize v)) Fin.elim0 := fun i e v ↦ by
    simp only [θ, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
    refine iff_of_eq (congrArg₂ ψ.Realize ?_ (Subsingleton.elim _ _))
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Fin.lastCases_last, Fin.snoc_last, Term.realize_relabel]
      exact congrArg (τ i).realize (funext fun l ↦ by simp)
    · simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, Term.realize_var, Function.comp_apply,
        id_eq, Sum.elim_inr]
      rfl
  let disj : L_anStar.BoundedFormula Empty n :=
    BoundedFormula.listSup ((List.finRange N).map θ)
  let σ : L_anStar.Sentence := (ψ_bd.ex ⟹ disj).alls
  have hσℝ : Sentence.Realize (M := ℝ) σ := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro v
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_ex]
    rintro ⟨y, hy⟩
    rw [hψ_bd_ℝ] at hy
    obtain ⟨i, hi⟩ := hts_wit v ⟨y, hy⟩
    rw [BoundedFormula.realize_listSup]
    refine ⟨θ i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    rw [hθ_ℝ i, hτ i v]
    exact hi
  have hσM : Sentence.Realize (M := M) σ := realize_of_sentence_real hσℝ
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hσM
  have hφ_iff_M : ∀ v : Fin (n + 1) → M,
      φ.Realize default v ↔ ψ.Realize v Fin.elim0 := by
    let σ_eq : L_anStar.Sentence := (φ ⇔ ψ_bd).alls
    have hσeqℝ : Sentence.Realize (M := ℝ) σ_eq := by
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      intro v
      rw [BoundedFormula.realize_iff, hψ_bd_ℝ]
      have hm := hIff (@Theory.ModelType.of L_anStar T_anStar ℝ _ ⟨fun _ h ↦ h⟩ _) v Fin.elim0
      have h1 : φ'.Realize v ↔ ψ.Realize v Fin.elim0 := BoundedFormula.realize_iff.mp hm
      have h2 : φ'.Realize v ↔ φ.Realize (fun e ↦ e.elim) v := by
        rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
        refine iff_of_eq (congrArg₂ φ.Realize (Subsingleton.elim _ _) (funext fun _ ↦ rfl))
      exact (iff_of_eq (congrArg₂ φ.Realize (Subsingleton.elim _ _) rfl)).trans
        (h2.symm.trans h1)
    have hσeqM : Sentence.Realize (M := M) σ_eq := realize_of_sentence_real hσeqℝ
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hσeqM
    intro v
    have hmv := BoundedFormula.realize_iff.mp (hσeqM v)
    rw [Subsingleton.elim (default : Empty → M) (fun e ↦ e.elim)] at hmv ⊢
    exact hmv.trans (hψ_bd_M _ v)
  have hMstep := hσM (fun i ↦ (x i : M))
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_ex] at hMstep
  have hexM : ∃ y : M, ψ_bd.Realize default (Fin.snoc (fun i ↦ (x i : M)) y) :=
    ⟨a, (hψ_bd_M _ _).mpr ((hφ_iff_M _).mp ha)⟩
  have hdisjM := hMstep hexM
  rw [BoundedFormula.realize_listSup] at hdisjM
  obtain ⟨_, hmem, hreal⟩ := hdisjM
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
  rw [hθ_M i] at hreal
  refine ⟨(τ i).realize x, (hφ_iff_M _).mpr ?_⟩
  rwa [← term_realize_snoc_subtype A (τ i) x]

/-- Universal axiomatizability of `realExpansionTheory anStarFamily`: every nonempty model of its
universal consequences in any universe models the full complete theory. -/
theorem models_anStarTheory_of_universalConsequences {M : Type w}
    [(realExpansion anStarFamily).Structure M]
    [M ⊨ (realExpansionTheory anStarFamily).universalConsequences] :
    M ⊨ realExpansionTheory anStarFamily := by
  have hMne : Nonempty M := nonempty_of_realExpansion anStarFamily M
  refine (Theory.models_of_universalConsequences_any_universe ?_ M).mpr ‹_›
  rw [← Theory.models_of_embedding_iff_universalConsequences,
    Theory.models_of_embedding_iff_forall_substructure]
  intro N _ _ hNT S _
  let E : L_anStar.ElementarySubstructure N := ⟨S, substructure_isElementary_anStar S⟩
  exact E.theory_model

/-- Every ordered-field model of `realExpansionTheory anStarFamily` is o-minimal. -/
theorem isOMinimal_of_models_anStar {M : Type w} [LinearOrder M]
    [(realExpansion anStarFamily).Structure M]
    [(realExpansion anStarFamily).OrderedStructure M]
    [hM : M ⊨ realExpansionTheory anStarFamily] :
    (realExpansion anStarFamily).IsOMinimal M :=
  isStronglyOMinimal_anStarFamily.isOMinimal_of_elementarilyEquivalent
    (elementarilyEquivalent_iff.mpr fun σ ↦
      ⟨realize_of_sentence_real, fun hMσ ↦ by
        by_contra hnot
        have hnotℝ : Sentence.Realize (M := ℝ) σ.not := hnot
        exact realize_of_sentence_real (M := M) hnotℝ hMσ⟩)

private lemma exists_orderEnum_of_finite {M : Type w} [LinearOrder M] {S : Set M}
    (hS : S.Finite) :
    ∃ (k : ℕ) (c : Fin k → M), StrictMono c ∧ S = Set.range c := by
  let s : Finset M := hS.toFinset
  refine ⟨s.card, fun i ↦ (s.orderEmbOfFin rfl i : M),
    fun i j hij ↦ (s.orderEmbOfFin rfl).strictMono hij, ?_⟩
  ext x
  simp only [Set.mem_range, s]
  constructor
  · intro hx
    have hmem : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hS.mem_toFinset.mpr hx
    rcases hmem with ⟨i, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact hS.mem_toFinset.mp (Finset.orderEmbOfFin_mem s rfl i)

/-- Every finite `A`-definable subset of a model `M ⊨ T_an^*` is contained in `A`. -/
theorem finite_definable_subset_substructure_anStar {M : Type w} [LinearOrder M]
    [(realExpansion anStarFamily).Structure M]
    [(realExpansion anStarFamily).OrderedStructure M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) {S : Set M}
    (hSdef : (A : Set M).Definable₁ (realExpansion anStarFamily) S) (hSfin : S.Finite) :
    S ⊆ (A : Set M) := by
  obtain ⟨k, c, hcMono, hcRange⟩ := exists_orderEnum_of_finite hSfin
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hSdef
  let sA : Finset (A : Set M) := φ.freeVarFinset.biUnion fun x ↦
    match x with | Sum.inl a => {a} | Sum.inr _ => ∅
  let m : ℕ := sA.card
  let eA : ↥sA ≃ Fin m := sA.equivFin
  let aParam : Fin m → A := fun j ↦ ⟨(eA.symm j).val.val, (eA.symm j).val.property⟩
  have hS_form : ∃ θ : L_anStar.Formula (Fin m ⊕ Fin 1),
      ∀ x : M, x ∈ S ↔ θ.Realize (Sum.elim (fun j ↦ (aParam j : M)) ![x]) := by
    let g : ((A : Set M) ⊕ Fin 1) → Fin m ⊕ Fin 1 := fun z ↦
      match z with
      | Sum.inl a => if h : a ∈ sA then Sum.inl (eA ⟨a, h⟩) else Sum.inr 0
      | Sum.inr _ => Sum.inr 0
    refine ⟨Formula.relabel g φ, fun x ↦ ?_⟩
    have hmem : x ∈ S ↔ φ.Realize (Sum.elim Subtype.val ![x]) := by
      change (![x] : Fin 1 → M) ∈ {v : Fin 1 → M | v 0 ∈ S} ↔ _
      rw [hφ]; rfl
    rw [hmem, Formula.realize_relabel]
    refine (Formula.realize_congr_freeVarSet fun z hz ↦ ?_).symm
    rw [← BoundedFormula.coe_freeVarFinset, Finset.mem_coe] at hz
    rcases z with a | j
    · have ha : a ∈ sA := Finset.mem_biUnion.mpr ⟨Sum.inl a, hz, Finset.mem_singleton_self a⟩
      simp only [g, ha, ↓reduceDIte, Function.comp_apply, Sum.elim_inl, aParam,
        Equiv.symm_apply_apply]
    · fin_cases j; rfl
  obtain ⟨θ, hθ⟩ := hS_form
  let E : L_anStar.ElementarySubstructure M := ⟨A, substructure_isElementary_anStar A⟩
  let strictList : List (L_anStar.BoundedFormula (Fin m) k) :=
    (List.finRange k).flatMap fun i ↦
      (List.finRange k).filterMap fun j ↦
        if i.val < j.val then
          some (BoundedFormula.rel (L := L_anStar) RealExpansionRel.leSym
              ![Term.var (Sum.inr i), Term.var (Sum.inr j)] ⊓
            ∼(Term.var (Sum.inr i) =' Term.var (Sum.inr j)))
        else none
  let fStrict : L_anStar.BoundedFormula (Fin m) k := BoundedFormula.listInf strictList
  let θ_var : L_anStar.BoundedFormula (Fin m) (k + 1) :=
    BoundedFormula.relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr (Fin.last k))) θ
  let disjEq : L_anStar.BoundedFormula (Fin m) (k + 1) :=
    BoundedFormula.listSup ((List.finRange k).map fun i ↦
      Term.var (Sum.inr (Fin.last k)) =' Term.var (Sum.inr i.castSucc))
  let body : L_anStar.BoundedFormula (Fin m) k :=
    fStrict ⊓ (θ_var ⇔ disjEq).all
  have hθ_var_real : ∀ (u : Fin k → M) (y : M),
      θ_var.Realize (fun j ↦ (aParam j : M)) (Fin.snoc u y) ↔ y ∈ S := fun u y ↦ by
    rw [hθ y]
    simp only [θ_var, BoundedFormula.realize_relabel]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize θ) ?_ (Subsingleton.elim _ _))
    ext (j | l)
    · simp only [Function.comp_apply, Sum.elim_inl]
    · fin_cases l
      simp only [Function.comp_apply, Sum.elim_inr, Fin.castAdd_zero, Fin.cast_refl, id_eq,
        Fin.snoc_last]
      rfl
  have hbodyM : ∀ u : Fin k → M,
      body.Realize (fun j ↦ (aParam j : M)) u ↔ StrictMono u ∧ S = Set.range u := by
    intro u
    simp only [body, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_iff]
    constructor
    · rintro ⟨hst, hiff⟩
      have hmono : StrictMono u := by
        intro i j hij
        rw [BoundedFormula.realize_listInf] at hst
        have hmem : (BoundedFormula.rel (L := L_anStar) RealExpansionRel.leSym
            ![Term.var (Sum.inr i), Term.var (Sum.inr j)] ⊓
            ∼(Term.var (Sum.inr i) =' Term.var (Sum.inr j)) :
            L_anStar.BoundedFormula (Fin m) k) ∈ strictList := by
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_filterMap]
          exact ⟨j, List.mem_finRange j, by simp [hij]⟩
        have hr := hst _ hmem
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hr
        have hle : u i ≤ u j := by
          have h1 := hr.1
          change RelMap (L := L_anStar) RealExpansionRel.leSym
            (fun l : Fin 2 ↦ Term.realize _ (![Term.var (Sum.inr i), Term.var (Sum.inr j)] l)) at h1
          have h2 : (fun l : Fin 2 ↦ Term.realize (Sum.elim (fun j ↦ (aParam j : M)) u)
              ((![Term.var (Sum.inr i), Term.var (Sum.inr j)] :
                Fin 2 → L_anStar.Term (Fin m ⊕ Fin k)) l)) = ![u i, u j] := by
            ext l; fin_cases l <;> rfl
          rw [h2, relMap_leSym_iff] at h1
          exact h1
        exact lt_of_le_of_ne hle hr.2
      refine ⟨hmono, Set.ext fun y ↦ ?_⟩
      have hy := hiff y
      have hdy : disjEq.Realize (fun j ↦ (aParam j : M)) (Fin.snoc u y) ↔ y ∈ Set.range u := by
        simp only [disjEq, BoundedFormula.realize_listSup, List.mem_map, List.mem_finRange,
          true_and, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, hri⟩
          simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
            Fin.snoc_last, Fin.snoc_castSucc] at hri
          exact ⟨i, hri.symm⟩
        · rintro ⟨i, rfl⟩
          refine ⟨_, ⟨i, rfl⟩, ?_⟩
          simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
            Fin.snoc_last, Fin.snoc_castSucc]
      exact (hθ_var_real u y).symm.trans (hy.trans hdy)
    · rintro ⟨hmono, hrange⟩
      refine ⟨?_, fun y ↦ ?_⟩
      · rw [BoundedFormula.realize_listInf]
        intro ψ hψ
        rw [List.mem_flatMap] at hψ
        obtain ⟨i, _, hψ⟩ := hψ
        rw [List.mem_filterMap] at hψ
        obtain ⟨j, _, hψ⟩ := hψ
        split_ifs at hψ with hij
        injection hψ with hψeq; subst hψeq
        have hlt : u i < u j := hmono hij
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
        refine ⟨?_, hlt.ne⟩
        change RelMap (L := L_anStar) RealExpansionRel.leSym _
        have h2 : (fun l : Fin 2 ↦ Term.realize (Sum.elim (fun j ↦ (aParam j : M)) u)
            ((![Term.var (Sum.inr i), Term.var (Sum.inr j)] :
              Fin 2 → L_anStar.Term (Fin m ⊕ Fin k)) l)) = ![u i, u j] := by
          ext l; fin_cases l <;> rfl
        rw [h2, relMap_leSym_iff]; exact hlt.le
      · have hdy : disjEq.Realize (fun j ↦ (aParam j : M)) (Fin.snoc u y) ↔ y ∈ Set.range u := by
          simp only [disjEq, BoundedFormula.realize_listSup, List.mem_map, List.mem_finRange,
            true_and, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, hri⟩
            simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
              Fin.snoc_last, Fin.snoc_castSucc] at hri
            exact ⟨i, hri.symm⟩
          · rintro ⟨i, rfl⟩
            refine ⟨_, ⟨i, rfl⟩, ?_⟩
            simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
              Fin.snoc_last, Fin.snoc_castSucc]
        exact (hθ_var_real u y).trans ((by rw [hrange] : y ∈ S ↔ y ∈ Set.range u).trans hdy.symm)
  have hexM : body.exs.Realize (fun j ↦ (aParam j : M)) := by
    rw [BoundedFormula.realize_exs]
    exact ⟨c, (hbodyM c).mpr ⟨hcMono, hcRange⟩⟩
  have hexE : body.exs.Realize aParam :=
    (E.subtype.map_formula body.exs aParam).mp hexM
  rw [BoundedFormula.realize_exs] at hexE
  obtain ⟨uA, huA⟩ := hexE
  have huM : body.Realize (fun j ↦ (aParam j : M)) (fun i ↦ (uA i : M)) :=
    (E.subtype.map_boundedFormula body aParam uA).mpr huA
  obtain ⟨_, hrangeA⟩ := (hbodyM (fun i ↦ (uA i : M))).mp huM
  intro y hy
  rw [hrangeA] at hy
  rcases hy with ⟨i, rfl⟩
  exact (uA i).property

private noncomputable def intervalFormula (m : ℕ) (hasLo hasHi : Bool) :
    L_anStar.BoundedFormula (Fin m ⊕ Fin 2) 1 :=
  (if hasLo then
    BoundedFormula.rel (L := L_anStar) RealExpansionRel.leSym
      ![Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inr 0)] ⊓
    ∼(Term.var (Sum.inl (Sum.inr 0)) =' Term.var (Sum.inr 0))
  else ⊤) ⊓
  (if hasHi then
    BoundedFormula.rel (L := L_anStar) RealExpansionRel.leSym
      ![Term.var (Sum.inr 0), Term.var (Sum.inl (Sum.inr 1))] ⊓
    ∼(Term.var (Sum.inr 0) =' Term.var (Sum.inl (Sum.inr 1)))
  else ⊤)

private lemma realize_intervalFormula {K : Type*} [LinearOrder K]
    [L_anStar.Structure K] [L_anStar.OrderedStructure K]
    {m : ℕ} (hasLo hasHi : Bool) (p : Fin m → K) (pLo pHi x : K) :
    (intervalFormula m hasLo hasHi).Realize (Sum.elim p ![pLo, pHi]) ![x] ↔
      ((hasLo → pLo < x) ∧ (hasHi → x < pHi)) := by
  simp only [intervalFormula, BoundedFormula.realize_inf]
  refine and_congr ?_ ?_
  · cases hasLo
    · simp
    · simp only [↓reduceIte, true_imp_iff, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero]
      have harg : (fun l : Fin 2 ↦ Term.realize (L := L_anStar)
          (Sum.elim (Sum.elim p ![pLo, pHi]) ![x])
          (![Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inr 0)] l)) = ![pLo, x] := by
        ext l; fin_cases l <;> rfl
      change RelMap (L := L_anStar) RealExpansionRel.leSym _ ∧ _ ↔ _
      rw [harg, relMap_leSym_iff, lt_iff_le_and_ne]
  · cases hasHi
    · simp
    · simp only [↓reduceIte, true_imp_iff, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have harg : (fun l : Fin 2 ↦ Term.realize (L := L_anStar)
          (Sum.elim (Sum.elim p ![pLo, pHi]) ![x])
          (![Term.var (Sum.inr 0), Term.var (Sum.inl (Sum.inr 1))] l)) = ![x, pHi] := by
        ext l; fin_cases l <;> rfl
      change RelMap (L := L_anStar) RealExpansionRel.leSym _ ∧ _ ↔ _
      rw [harg, relMap_leSym_iff, lt_iff_le_and_ne]

/-- **Same-Cut Adjunction Lemma for $\mathbb{R}_{\mathrm{an}}^*$**: given `M, N ⊨ T_an^*`,
a substructure `A ≤ M`, an embedding `f : A ↪[L_an^*] N`, and elements `b : M`, `b' : N` realizing
the same order cut over `A` vs `f(A)`, there is an embedding from `closure L (↑A ∪ {b})` to `N`
extending `f` and mapping `b ↦ b'`. -/
theorem exists_embedding_adj_of_sameCut_anStar
    {M : Type w} {N : Type w'}
    [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    [LinearOrder N]
    [(realExpansion anStarFamily).Structure N] [(realExpansion anStarFamily).OrderedStructure N]
    [N ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M)
    (f : A ↪[realExpansion anStarFamily] N)
    {b : M} {b' : N}
    (hcut_lt : ∀ a : A, (a : M) < b ↔ f a < b')
    (hcut_gt : ∀ a : A, b < (a : M) ↔ b' < f a) :
    ∃ g : Substructure.closure (realExpansion anStarFamily) ((A : Set M) ∪ {b}) ↪[
        realExpansion anStarFamily] N,
      (∀ a : A, g ⟨(a : M), Substructure.subset_closure (Or.inl a.property)⟩ = f a) ∧
      g ⟨b, Substructure.subset_closure (Or.inr rfl)⟩ = b' := by
  let E : L_anStar.ElementarySubstructure M := ⟨A, substructure_isElementary_anStar A⟩
  have hAT : A ⊨ T_anStar := E.theory_model
  have hAne : Nonempty A := substructure_nonempty A
  have hNne : Nonempty N := nonempty_of_realExpansion anStarFamily N
  let fe : A ↪ₑ[L_anStar] N :=
    hasQuantifierElimination_anStarFamily.elementaryEmbeddingOfEmbedding f
  let aM : A ⊕ Unit → M := Sum.elim (fun a : A ↦ (a : M)) (fun _ ↦ b)
  let aN : A ⊕ Unit → N := Sum.elim (fun a : A ↦ f a) (fun _ ↦ b')
  have hcut_eq : ∀ a : A, (a : M) = b ↔ f a = b' := fun a ↦ by
    constructor
    · intro hab
      rcases lt_trichotomy (f a) b' with h1 | h2 | h3
      · exact False.elim ((hcut_lt a).mpr h1 |>.ne hab)
      · exact h2
      · exact False.elim ((hcut_gt a).mpr h3 |>.ne' hab)
    · intro hfab
      rcases lt_trichotomy (a : M) b with h1 | h2 | h3
      · exact False.elim ((hcut_lt a).mp h1 |>.ne hfab)
      · exact h2
      · exact False.elim ((hcut_gt a).mp h3 |>.ne' hfab)
  have hqf : QFEquivalentOnTuples (L := L_anStar) aM aN := by
    intro φ _
    let sA : Finset A := φ.freeVarFinset.biUnion fun z ↦
      match z with | Sum.inl a => {a} | Sum.inr _ => ∅
    let m : ℕ := sA.card
    let eA : ↥sA ≃ Fin m := sA.equivFin
    let aParam : Fin m → A := fun j ↦ (eA.symm j).val
    let gRel : (A ⊕ Unit) → Fin m ⊕ Fin 1 := fun z ↦
      match z with
      | Sum.inl a => if h : a ∈ sA then Sum.inl (eA ⟨a, h⟩) else Sum.inr 0
      | Sum.inr _ => Sum.inr 0
    let ψ : L_anStar.Formula (Fin m ⊕ Fin 1) := Formula.relabel gRel φ
    have hψM : ∀ x : M,
        ψ.Realize (Sum.elim (fun j ↦ (aParam j : M)) ![x]) ↔
          φ.Realize (Sum.elim (fun a : A ↦ (a : M)) (fun _ ↦ x)) := fun x ↦ by
      simp only [ψ, Formula.realize_relabel]
      refine Formula.realize_congr_freeVarSet fun z hz ↦ ?_
      rw [← BoundedFormula.coe_freeVarFinset, Finset.mem_coe] at hz
      rcases z with a | u
      · have ha : a ∈ sA := Finset.mem_biUnion.mpr ⟨Sum.inl a, hz, Finset.mem_singleton_self a⟩
        simp only [gRel, ha, ↓reduceDIte, Function.comp_apply, Sum.elim_inl, aParam,
          Equiv.symm_apply_apply]
      · simp only [gRel, Function.comp_apply, Sum.elim_inr, Matrix.cons_val_zero]
    have hψN : ∀ y : N,
        ψ.Realize (Sum.elim (fun j ↦ f (aParam j)) ![y]) ↔
          φ.Realize (Sum.elim (fun a : A ↦ f a) (fun _ ↦ y)) := fun y ↦ by
      simp only [ψ, Formula.realize_relabel]
      refine Formula.realize_congr_freeVarSet fun z hz ↦ ?_
      rw [← BoundedFormula.coe_freeVarFinset, Finset.mem_coe] at hz
      rcases z with a | u
      · have ha : a ∈ sA := Finset.mem_biUnion.mpr ⟨Sum.inl a, hz, Finset.mem_singleton_self a⟩
        simp only [gRel, ha, ↓reduceDIte, Function.comp_apply, Sum.elim_inl, aParam,
          Equiv.symm_apply_apply]
      · simp only [gRel, Function.comp_apply, Sum.elim_inr, Matrix.cons_val_zero]
    rw [← hψM b, ← hψN b']
    let S : Set M := {x : M | ψ.Realize (Sum.elim (fun j ↦ (aParam j : M)) ![x])}
    have hS_def : (A : Set M).Definable₁ L_anStar S := by
      refine Set.definable_iff_exists_formula_sum.mpr
        ⟨Formula.relabel (Sum.elim (fun j ↦ Sum.inl ⟨(aParam j : M),
            (aParam j).property⟩) Sum.inr) ψ,
          ?_⟩
      ext v
      simp only [Set.mem_ofPred_eq, Formula.realize_relabel, S]
      refine iff_of_eq (congrArg ψ.Realize (funext fun idx ↦ ?_))
      rcases idx with j | l
      · simp only [Function.comp_apply, Sum.elim_inl]
      · fin_cases l; rfl
    have hOminM : L_anStar.IsOMinimal M := isOMinimal_of_models_anStar
    have hS_finU : S.IsFiniteUnionOfPointsAndIntervals :=
      hOminM.isFiniteUnionOfPointsAndIntervals_of_definable₁ (hS_def.mono (Set.subset_univ _))
    have hF_fin_def : ∀ [TopologicalSpace M] [OrderTopology M],
        (frontier S).Finite ∧ (A : Set M).Definable₁ L_anStar (frontier S) ∧
        frontier S ⊆ (A : Set M) := fun {_ _} ↦
      let hfin : (frontier S).Finite := hS_finU.finite_frontier
      let hdef : (A : Set M).Definable₁ L_anStar (frontier S) := definable₁_frontier hS_def
      ⟨hfin, hdef, finite_definable_subset_substructure_anStar A hdef hfin⟩
    let instTop : TopologicalSpace M := Preorder.topology M
    let instOT : @OrderTopology M instTop _ := ⟨rfl⟩
    obtain ⟨hF_fin, hF_def, hF_sub⟩ := @hF_fin_def instTop instOT
    by_cases hbA : ∃ a : A, (a : M) = b
    · rcases hbA with ⟨a₀, rfl⟩
      have hb' : f a₀ = b' := (hcut_eq a₀).mp rfl
      rw [← hb']
      have h1 := E.subtype.map_formula ψ (Sum.elim aParam ![a₀])
      have h2 := fe.map_formula ψ (Sum.elim aParam ![a₀])
      have hargM : E.subtype ∘ Sum.elim aParam ![a₀] =
          Sum.elim (fun j ↦ (aParam j : M)) ![(a₀ : M)] := by
        ext (j | l)
        · rfl
        · fin_cases l; rfl
      have hargN : (fe : A → N) ∘ Sum.elim aParam ![a₀] =
          Sum.elim (fun j ↦ f (aParam j)) ![f a₀] := by
        ext (j | l)
        · rfl
        · fin_cases l; rfl
      rw [hargM] at h1; rw [hargN] at h2
      exact h1.trans h2.symm
    · have hb_notF : b ∉ frontier S := fun hbf ↦ hbA ⟨⟨b, hF_sub hbf⟩, rfl⟩
      let Lset : Set M := {c ∈ frontier S | c < b}
      let Rset : Set M := {c ∈ frontier S | b < c}
      have hLfin : Lset.Finite := hF_fin.subset fun _ h ↦ h.1
      have hRfin : Rset.Finite := hF_fin.subset fun _ h ↦ h.1
      have hconst_on : ∀ (I : Set M), I.IsOpenIntervalOrRay → b ∈ I → Disjoint I (frontier S) →
          (∀ x ∈ I, x ∈ S) ∨ (∀ x ∈ I, x ∉ S) := by
        intro I hI hbI hdisj
        have hI_conv : ∀ {p q z : M}, p ∈ I → q ∈ I → p ≤ z → z ≤ q → z ∈ I := by
          intro p q z hp hq hpz hzq
          rcases Set.isOpenIntervalOrRay_iff.mp hI with
            rfl | rfl | ⟨u, rfl⟩ | ⟨l, rfl⟩ | ⟨l, u, rfl⟩
          · exact hp
          · trivial
          · exact lt_of_le_of_lt hzq hq
          · exact lt_of_lt_of_le hp hpz
          · exact ⟨lt_of_lt_of_le hp.1 hpz, lt_of_le_of_lt hzq hq.2⟩
        have hopenS : @IsOpen M instTop (I ∩ S) := by
          have heq : I ∩ S = I ∩ @interior M instTop S := by
            ext x
            refine ⟨fun ⟨hxI, hxS⟩ ↦ ⟨hxI, ?_⟩,
              fun ⟨hxI, hxInt⟩ ↦ ⟨hxI, interior_subset hxInt⟩⟩
            by_contra hni
            exact Set.disjoint_left.mp hdisj hxI ⟨subset_closure hxS, hni⟩
          rw [heq]; exact hI.isOpen.inter isOpen_interior
        have hopenSc : @IsOpen M instTop (I ∩ Sᶜ) := by
          have heq : I ∩ Sᶜ = I ∩ @interior M instTop Sᶜ := by
            ext x
            refine ⟨fun ⟨hxI, hxSc⟩ ↦ ⟨hxI, ?_⟩,
              fun ⟨hxI, hxInt⟩ ↦ ⟨hxI, interior_subset hxInt⟩⟩
            by_contra hni
            rw [@interior_compl M instTop] at hni
            exact Set.disjoint_left.mp hdisj hxI
              ⟨by simpa using hni, fun hint ↦ hxSc (interior_subset hint)⟩
          rw [heq]; exact hI.isOpen.inter isOpen_interior
        have hno_sep : ∀ x ∈ I, (b ∈ S ∧ x ∉ S) ∨ (b ∉ S ∧ x ∈ S) → False := by
          intro x hxI hsep
          let u : M := min b x
          let v : M := max b x
          have huv : u ≤ v := min_le_max
          have hIcc_sub : Set.Icc u v ⊆ I := fun z ⟨huz, hzv⟩ ↦ by
            change min b x ≤ z at huz; change z ≤ max b x at hzv
            rcases le_total b x with hbx | hxb
            · rw [min_eq_left hbx] at huz; rw [max_eq_right hbx] at hzv
              exact hI_conv hbI hxI huz hzv
            · rw [min_eq_right hxb] at huz; rw [max_eq_left hxb] at hzv
              exact hI_conv hxI hbI huz hzv
          have hb_in : b ∈ Set.Icc u v := ⟨min_le_left _ _, le_max_left _ _⟩
          have hx_in : x ∈ Set.Icc u v := ⟨min_le_right _ _, le_max_right _ _⟩
          have hS_univ : (Set.univ : Set M).Definable₁ L_anStar S :=
            hS_def.mono (Set.subset_univ _)
          have hIcc_def : (Set.univ : Set M).Definable₁ L_anStar (Set.Icc u v) :=
            L_anStar.definable₁_Icc_of_mem (Set.mem_univ u) (Set.mem_univ v)
          refine @not_exists_definable₁_open_partition_Icc L_anStar M _ _ _ _ _ hOminM
            instTop instOT u v huv ⟨Set.Icc u v ∩ S, Set.Icc u v ∩ Sᶜ,
              hIcc_def.inter hS_univ, hIcc_def.inter hS_univ.compl,
              Set.inter_subset_left, Set.inter_subset_left,
              hsep.elim (fun h ↦ ⟨b, hb_in, h.1⟩) (fun h ↦ ⟨x, hx_in, h.2⟩),
              hsep.elim (fun h ↦ ⟨x, hx_in, h.2⟩) (fun h ↦ ⟨b, hb_in, h.1⟩),
              Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2,
              Set.ext fun z ↦ ⟨fun hz ↦ (em (z ∈ S)).elim (fun h ↦ Or.inl ⟨hz, h⟩)
                (fun h ↦ Or.inr ⟨hz, h⟩), fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩,
              ?_, ?_⟩
          · refine isOpen_induced_iff.mpr ⟨I ∩ S, hopenS, Set.ext fun ⟨z, hz⟩ ↦ ?_⟩
            simp only [Set.mem_preimage, Set.mem_inter_iff]
            exact ⟨fun h ↦ ⟨hz, h.2⟩, fun h ↦ ⟨hIcc_sub hz, h.2⟩⟩
          · refine isOpen_induced_iff.mpr ⟨I ∩ Sᶜ, hopenSc, Set.ext fun ⟨z, hz⟩ ↦ ?_⟩
            simp only [Set.mem_preimage, Set.mem_inter_iff]
            exact ⟨fun h ↦ ⟨hz, h.2⟩, fun h ↦ ⟨hIcc_sub hz, h.2⟩⟩
        by_cases hbS : b ∈ S
        · exact Or.inl fun x hxI ↦ by_contra fun hxSc ↦ hno_sep x hxI (Or.inl ⟨hbS, hxSc⟩)
        · exact Or.inr fun x hxI hxS ↦ hno_sep x hxI (Or.inr ⟨hbS, hxS⟩)
      have htransfer_interval : ∀ (lo hi : Option A),
          (∀ a, lo = some a → (a : M) < b) →
          (∀ a, hi = some a → b < (a : M)) →
          (∀ c ∈ frontier S, (∀ a, lo = some a → (a : M) < c) →
            (∀ a, hi = some a → c < (a : M)) → False) →
          (ψ.Realize (Sum.elim (fun j ↦ (aParam j : M)) ![b]) ↔
            ψ.Realize (Sum.elim (fun j ↦ f (aParam j)) ![b'])) := by
        intro lo hi hlo hhi hnoF
        let I : Set M := {x : M | (∀ a, lo = some a → (a : M) < x) ∧
          (∀ a, hi = some a → x < (a : M))}
        have hI_ray : I.IsOpenIntervalOrRay := by
          cases lo with
          | none =>
            cases hi with
            | none =>
              have hIeq : I = Set.univ := Set.ext fun _ ↦ by simp [I]
              rw [hIeq]; exact .univ
            | some u =>
              have hIeq : I = Set.Iio (u : M) := Set.ext fun _ ↦ by simp [I]
              rw [hIeq]; exact .Iio (u : M)
          | some l =>
            cases hi with
            | none =>
              have hIeq : I = Set.Ioi (l : M) := Set.ext fun _ ↦ by simp [I]
              rw [hIeq]; exact .Ioi (l : M)
            | some u =>
              have hIeq : I = Set.Ioo (l : M) (u : M) := Set.ext fun _ ↦ by simp [I]
              rw [hIeq]; exact .Ioo (l : M) (u : M)
        have hbI : b ∈ I := ⟨hlo, hhi⟩
        have hdisj : Disjoint I (frontier S) := Set.disjoint_left.mpr fun c hcI hcF ↦
          hnoF c hcF hcI.1 hcI.2
        let χ : L_anStar.BoundedFormula (Fin m ⊕ Fin 2) 1 :=
          intervalFormula m lo.isSome hi.isSome
        let aLo : A := lo.getD ⟨0, substructure_zero_mem A⟩
        let aHi : A := hi.getD ⟨0, substructure_zero_mem A⟩
        let ψ_bd : L_anStar.BoundedFormula (Fin m ⊕ Fin 2) 1 :=
          BoundedFormula.relabel
            (Sum.elim (fun j ↦ Sum.inl (Sum.inl j)) (fun _ ↦ Sum.inr 0)) ψ
        have hψ_bd_M : ∀ (p : Fin m → M) (pLo pHi x : M),
            ψ_bd.Realize (Sum.elim p ![pLo, pHi]) ![x] ↔ ψ.Realize (Sum.elim p ![x]) := by
          intro p pLo pHi x
          simp only [ψ_bd, BoundedFormula.realize_relabel]
          refine iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) ?_ (Subsingleton.elim _ _))
          ext (j | l)
          · rfl
          · fin_cases l; rfl
        have hψ_bd_N : ∀ (p : Fin m → N) (pLo pHi x : N),
            ψ_bd.Realize (Sum.elim p ![pLo, pHi]) ![x] ↔ ψ.Realize (Sum.elim p ![x]) := by
          intro p pLo pHi x
          simp only [ψ_bd, BoundedFormula.realize_relabel]
          refine iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) ?_ (Subsingleton.elim _ _))
          ext (j | l)
          · rfl
          · fin_cases l; rfl
        have hsnocM : ∀ x : M, Fin.snoc Fin.elim0 x = ![x] := fun x ↦
          funext fun i ↦ by fin_cases i; rfl
        have hsnocN : ∀ y : N, Fin.snoc Fin.elim0 y = ![y] := fun y ↦
          funext fun i ↦ by fin_cases i; rfl
        have hb'_in : (lo.isSome → f aLo < b') ∧ (hi.isSome → b' < f aHi) := by
          refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
          · cases lo with
            | none => cases h1
            | some a => exact (hcut_lt a).mp (hlo a rfl)
          · cases hi with
            | none => cases h2
            | some a => exact (hcut_gt a).mp (hhi a rfl)
        rcases hconst_on I hI_ray hbI hdisj with hallS | hallSc
        · have hallM : (χ ⟹ ψ_bd).all.Realize
              (Sum.elim (fun j ↦ (aParam j : M)) ![(aLo : M), (aHi : M)]) Fin.elim0 := by
            rw [BoundedFormula.realize_all]
            intro x
            rw [BoundedFormula.realize_imp, hsnocM x, realize_intervalFormula, hψ_bd_M]
            intro ⟨hxLo, hxHi⟩
            refine hallS x ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
            · subst ha; exact hxLo rfl
            · subst ha; exact hxHi rfl
          have hallE : (χ ⟹ ψ_bd).all.Realize (Sum.elim aParam ![aLo, aHi]) Fin.elim0 := by
            have h1 := E.subtype.map_boundedFormula (χ ⟹ ψ_bd).all (Sum.elim aParam ![aLo, aHi])
              Fin.elim0
            have hargM : E.subtype ∘ Sum.elim aParam ![aLo, aHi] =
                Sum.elim (fun j ↦ (aParam j : M)) ![(aLo : M), (aHi : M)] := by
              ext (j | l)
              · rfl
              · fin_cases l <;> rfl
            rw [hargM, Subsingleton.elim (E.subtype ∘ Fin.elim0) Fin.elim0] at h1
            exact h1.mp hallM
          have hallN : (χ ⟹ ψ_bd).all.Realize
              (Sum.elim (fun j ↦ f (aParam j)) ![f aLo, f aHi]) Fin.elim0 := by
            have h2 := fe.map_boundedFormula (χ ⟹ ψ_bd).all (Sum.elim aParam ![aLo, aHi]) Fin.elim0
            have hargN : (fe : A → N) ∘ Sum.elim aParam ![aLo, aHi] =
                Sum.elim (fun j ↦ f (aParam j)) ![f aLo, f aHi] := by
              ext (j | l)
              · rfl
              · fin_cases l <;> rfl
            rw [hargN, Subsingleton.elim ((fe : A → N) ∘ Fin.elim0) Fin.elim0] at h2
            exact h2.mpr hallE
          rw [BoundedFormula.realize_all] at hallN
          have hb'N := hallN b'
          rw [BoundedFormula.realize_imp, hsnocN b', realize_intervalFormula, hψ_bd_N] at hb'N
          exact iff_of_true (hallS b hbI) (hb'N hb'_in)
        · have hallM : (χ ⟹ ∼ψ_bd).all.Realize
              (Sum.elim (fun j ↦ (aParam j : M)) ![(aLo : M), (aHi : M)]) Fin.elim0 := by
            rw [BoundedFormula.realize_all]
            intro x
            rw [BoundedFormula.realize_imp, BoundedFormula.realize_not, hsnocM x,
              realize_intervalFormula, hψ_bd_M]
            intro ⟨hxLo, hxHi⟩
            refine hallSc x ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
            · subst ha; exact hxLo rfl
            · subst ha; exact hxHi rfl
          have hallE : (χ ⟹ ∼ψ_bd).all.Realize (Sum.elim aParam ![aLo, aHi]) Fin.elim0 := by
            have h1 := E.subtype.map_boundedFormula (χ ⟹ ∼ψ_bd).all (Sum.elim aParam ![aLo, aHi])
              Fin.elim0
            have hargM : E.subtype ∘ Sum.elim aParam ![aLo, aHi] =
                Sum.elim (fun j ↦ (aParam j : M)) ![(aLo : M), (aHi : M)] := by
              ext (j | l)
              · rfl
              · fin_cases l <;> rfl
            rw [hargM, Subsingleton.elim (E.subtype ∘ Fin.elim0) Fin.elim0] at h1
            exact h1.mp hallM
          have hallN : (χ ⟹ ∼ψ_bd).all.Realize
              (Sum.elim (fun j ↦ f (aParam j)) ![f aLo, f aHi]) Fin.elim0 := by
            have h2 := fe.map_boundedFormula (χ ⟹ ∼ψ_bd).all (Sum.elim aParam ![aLo, aHi])
              Fin.elim0
            have hargN : (fe : A → N) ∘ Sum.elim aParam ![aLo, aHi] =
                Sum.elim (fun j ↦ f (aParam j)) ![f aLo, f aHi] := by
              ext (j | l)
              · rfl
              · fin_cases l <;> rfl
            rw [hargN, Subsingleton.elim ((fe : A → N) ∘ Fin.elim0) Fin.elim0] at h2
            exact h2.mpr hallE
          rw [BoundedFormula.realize_all] at hallN
          have hb'N := hallN b'
          rw [BoundedFormula.realize_imp, BoundedFormula.realize_not, hsnocN b',
            realize_intervalFormula, hψ_bd_N] at hb'N
          exact iff_of_false (hallSc b hbI) (hb'N hb'_in)
      by_cases hL : Lset.Nonempty
      · let mL : M := hLfin.toFinset.max' (hLfin.toFinset_nonempty.mpr hL)
        have hmL_mem : mL ∈ Lset := hLfin.mem_toFinset.mp (Finset.max'_mem _ _)
        let aL : A := ⟨mL, hF_sub hmL_mem.1⟩
        by_cases hR : Rset.Nonempty
        · let mR : M := hRfin.toFinset.min' (hRfin.toFinset_nonempty.mpr hR)
          have hmR_mem : mR ∈ Rset := hRfin.mem_toFinset.mp (Finset.min'_mem _ _)
          let aR : A := ⟨mR, hF_sub hmR_mem.1⟩
          refine htransfer_interval (some aL) (some aR)
            (fun a ha ↦ by injection ha with h; subst h; exact hmL_mem.2)
            (fun a ha ↦ by injection ha with h; subst h; exact hmR_mem.2)
            (fun c hcF hclo hchi ↦ ?_)
          rcases lt_trichotomy c b with hcb | rfl | hbc
          · exact (hclo aL rfl).not_ge (Finset.le_max' _ _ (hLfin.mem_toFinset.mpr ⟨hcF, hcb⟩))
          · exact hb_notF hcF
          · exact (hchi aR rfl).not_ge (Finset.min'_le _ _ (hRfin.mem_toFinset.mpr ⟨hcF, hbc⟩))
        · refine htransfer_interval (some aL) none
            (fun a ha ↦ by injection ha with h; subst h; exact hmL_mem.2)
            (fun _ ha ↦ by cases ha)
            (fun c hcF hclo _ ↦ ?_)
          rcases lt_trichotomy c b with hcb | rfl | hbc
          · exact (hclo aL rfl).not_ge (Finset.le_max' _ _ (hLfin.mem_toFinset.mpr ⟨hcF, hcb⟩))
          · exact hb_notF hcF
          · exact hR ⟨c, hcF, hbc⟩
      · by_cases hR : Rset.Nonempty
        · let mR : M := hRfin.toFinset.min' (hRfin.toFinset_nonempty.mpr hR)
          have hmR_mem : mR ∈ Rset := hRfin.mem_toFinset.mp (Finset.min'_mem _ _)
          let aR : A := ⟨mR, hF_sub hmR_mem.1⟩
          refine htransfer_interval none (some aR)
            (fun _ ha ↦ by cases ha)
            (fun a ha ↦ by injection ha with h; subst h; exact hmR_mem.2)
            (fun c hcF _ hchi ↦ ?_)
          rcases lt_trichotomy c b with hcb | rfl | hbc
          · exact hL ⟨c, hcF, hcb⟩
          · exact hb_notF hcF
          · exact (hchi aR rfl).not_ge (Finset.min'_le _ _ (hRfin.mem_toFinset.mpr ⟨hcF, hbc⟩))
        · refine htransfer_interval none none (fun _ ha ↦ by cases ha) (fun _ ha ↦ by cases ha)
            (fun c hcF _ _ ↦ ?_)
          rcases lt_trichotomy c b with hcb | rfl | hbc
          · exact hL ⟨c, hcF, hcb⟩
          · exact hb_notF hcF
          · exact hR ⟨c, hcF, hbc⟩
  have hrange : Set.range aM = (A : Set M) ∪ {b} := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, aM]
    constructor
    · rintro ⟨a | u, rfl⟩
      · exact Or.inl a.property
      · exact Or.inr rfl
    · rintro (hxA | rfl)
      · exact ⟨Sum.inl ⟨x, hxA⟩, rfl⟩
      · exact ⟨Sum.inr (), rfl⟩
  let e := hqf.closureRangeEquiv
  let eDom : Substructure.closure L_anStar ((A : Set M) ∪ {b}) ↪[L_anStar]
      Substructure.closure L_anStar (Set.range aM) :=
    Substructure.inclusion (le_of_eq (congrArg (Substructure.closure L_anStar) hrange.symm))
  let g : Substructure.closure L_anStar ((A : Set M) ∪ {b}) ↪[L_anStar] N :=
    ((Substructure.closure L_anStar (Set.range aN)).subtype.comp e.toEmbedding).comp eDom
  refine ⟨g, fun a ↦ ?_, ?_⟩
  · have h1 := congrArg Subtype.val (hqf.closureRangeEquiv_apply_range (Sum.inl a))
    have hinc : eDom ⟨(a : M), Substructure.subset_closure (Or.inl a.property)⟩ =
        ⟨aM (Sum.inl a), Substructure.subset_closure (Set.mem_range_self _)⟩ := Subtype.ext rfl
    change (e (eDom ⟨(a : M), Substructure.subset_closure (Or.inl a.property)⟩) : N) = f a
    rw [hinc]; exact h1
  · have h2 := congrArg Subtype.val (hqf.closureRangeEquiv_apply_range (Sum.inr ()))
    have hinc : eDom ⟨b, Substructure.subset_closure (Or.inr rfl)⟩ =
        ⟨aM (Sum.inr ()), Substructure.subset_closure (Set.mem_range_self _)⟩ := Subtype.ext rfl
    change (e (eDom ⟨b, Substructure.subset_closure (Or.inr rfl)⟩) : N) = b'
    rw [hinc]; exact h2

end AnStarSubstructures

end Real
