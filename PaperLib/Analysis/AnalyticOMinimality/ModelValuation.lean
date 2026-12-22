module

public import PaperLib.Analysis.AnalyticOMinimality.ModelField

/-!
# Archimedean Valuation and Cut Embeddings on $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Develops the Archimedean valuation (`AnBotBounded`, `AnBotInfinitesimal`, `AnBotArchLe`,
`AnBotArchEq`, `AnBotArchLt`), totalized standard part `anBotSt` (including compatibility with unary
restricted analytic functions on `[-1, 1]`), uniform o-minimal decomposition over substructures,
the interval extension lemma for non-valuative elements, and the 1-variable o-minimal cut
embedding lemma for models of `Real.anPowerBotTheory`.

## Main declarations

- `Real.AnBotBounded`, `Real.AnBotInfinitesimal`, `Real.AnBotArchLe`, `Real.AnBotArchEq`,
  `Real.AnBotArchLt`, `Real.anBotSt`: Archimedean valuation and standard part map.
- `Real.anBot_infinitesimal_restrictedAnalytic_one`: standard part compatibility with unary
  restricted analytic functions on `[-1, 1]`.
- `Real.anBotIntervalForm`, `Real.anBotIntervalSet`,
  `Real.anBot_definable_decomp_over_substructure`: uniform o-minimal decomposition over any
  `anPowerBotLang`-substructure.
- `Real.anBot_exists_open_interval_of_not_archEq`: interval extension around `b > 0` with
  value outside `v(A)`.
- `Real.anBot_oMinimal_cut_embedding`: extending `g : A ↪[anPowerBotLang] N` along a 1-variable
  order cut.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter Set

/-! ### 1. Archimedean Valuation and Standard Part -/

/-- Boundedness relative to `ℝ` in an `anPowerBotLang`-structure `N`. -/
def AnBotBounded {N : Type*} [anPowerBotLang.Structure N] (x : N) : Prop :=
  ∃ M : ℝ, mLe (mAbs x) (mConst M)

/-- Infinitesimality relative to `ℝ` in an `anPowerBotLang`-structure `N`. -/
def AnBotInfinitesimal {N : Type*} [anPowerBotLang.Structure N] (x : N) : Prop :=
  ∀ ε : ℝ, 0 < ε → mLt (mAbs x) (mConst ε)

/-- Archimedean valuation dominance `|x| ≤ M |y|` for some real `M > 0`. -/
def AnBotArchLe {N : Type*} [anPowerBotLang.Structure N] (x y : N) : Prop :=
  ∃ M : ℝ, 0 < M ∧ mLe (mAbs x) (mMul (mConst M) (mAbs y))

/-- Archimedean valuation equivalence `x ≍ y` (same Archimedean value). -/
def AnBotArchEq {N : Type*} [anPowerBotLang.Structure N] (x y : N) : Prop :=
  AnBotArchLe x y ∧ AnBotArchLe y x

/-- Strict Archimedean dominance `x ≺ y`: `M |x| < |y|` for all real `M > 0`. -/
def AnBotArchLt {N : Type*} [anPowerBotLang.Structure N] (x y : N) : Prop :=
  ∀ M : ℝ, 0 < M → mLt (mMul (mConst M) (mAbs x)) (mAbs y)

/-- Totalized standard part map `st : N → ℝ` on an `anPowerBotLang`-structure `N`. -/
noncomputable def anBotSt {N : Type*} [anPowerBotLang.Structure N] (x : N) : ℝ :=
  sSup {r : ℝ | mLe (mConst r) x}

lemma anBotArchEq_symm {N : Type*} [anPowerBotLang.Structure N] {x y : N}
    (h : AnBotArchEq x y) : AnBotArchEq y x := ⟨h.2, h.1⟩

section ValuationLemmas

variable {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]

lemma anBotArchLe_refl (x : N) : AnBotArchLe x x := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  refine ⟨1, zero_lt_one, ?_⟩
  change mAbs x ≤ (1 : N) * mAbs x
  rw [one_mul]

lemma anBotArchLe_trans {x y z : N} (hxy : AnBotArchLe x y) (hyz : AnBotArchLe y z) :
    AnBotArchLe x z := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  rcases hxy with ⟨M₁, hM₁, h₁⟩
  rcases hyz with ⟨M₂, hM₂, h₂⟩
  change mAbs x ≤ mConst M₁ * mAbs y at h₁
  change mAbs y ≤ mConst M₂ * mAbs z at h₂
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, ?_⟩
  change mAbs x ≤ mConst (M₁ * M₂) * mAbs z
  rw [mConst_mul]
  change mAbs x ≤ mConst M₁ * mConst M₂ * mAbs z
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ ((mConst_le_iff 0 M₁).mpr hM₁.le))

lemma anBotArchEq_refl (x : N) : AnBotArchEq x x :=
  ⟨anBotArchLe_refl x, anBotArchLe_refl x⟩

lemma anBotArchEq_trans {x y z : N} (hxy : AnBotArchEq x y) (hyz : AnBotArchEq y z) :
    AnBotArchEq x z :=
  ⟨anBotArchLe_trans hxy.1 hyz.1, anBotArchLe_trans hyz.2 hxy.2⟩

lemma anBotArchEq_abs (x : N) : AnBotArchEq x (mAbs x) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have habs : mAbs (mAbs x) = mAbs x := by rw [mAbs_eq_abs, mAbs_eq_abs, abs_abs]
  exact ⟨⟨1, zero_lt_one, by change mAbs x ≤ (1 : N) * mAbs (mAbs x); rw [one_mul, habs]⟩,
    ⟨1, zero_lt_one, by change mAbs (mAbs x) ≤ (1 : N) * mAbs x; rw [one_mul, habs]⟩⟩

lemma anBotArchEq_neg (x : N) : AnBotArchEq (mNeg x) x := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have habs : mAbs (mNeg x) = mAbs x := by
    rw [mAbs_eq_abs, mAbs_eq_abs]; exact abs_neg x
  exact ⟨⟨1, zero_lt_one, by change mAbs (mNeg x) ≤ (1 : N) * mAbs x; rw [one_mul, habs]⟩,
    ⟨1, zero_lt_one, by change mAbs x ≤ (1 : N) * mAbs (mNeg x); rw [one_mul, habs]⟩⟩

lemma anBotArchLe_mul {x₁ x₂ y₁ y₂ : N} (h₁ : AnBotArchLe x₁ y₁)
    (h₂ : AnBotArchLe x₂ y₂) : AnBotArchLe (mMul x₁ x₂) (mMul y₁ y₂) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  rcases h₁ with ⟨M₁, hM₁, hle₁⟩
  rcases h₂ with ⟨M₂, hM₂, hle₂⟩
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, ?_⟩
  change mAbs (x₁ * x₂) ≤ mConst (M₁ * M₂) * mAbs (y₁ * y₂)
  rw [mAbs_eq_abs, mAbs_eq_abs, abs_mul, abs_mul, mConst_mul]
  change |x₁| * |x₂| ≤ (mConst M₁ * mConst M₂) * (|y₁| * |y₂|)
  have hre : (mConst M₁ * mConst M₂) * (|y₁| * |y₂|) =
      (mConst M₁ * |y₁|) * (mConst M₂ * |y₂|) := by ring
  rw [hre]
  change mAbs x₁ ≤ mConst M₁ * mAbs y₁ at hle₁
  change mAbs x₂ ≤ mConst M₂ * mAbs y₂ at hle₂
  rw [mAbs_eq_abs, mAbs_eq_abs] at hle₁ hle₂
  have hM₁_nn : (0 : N) ≤ mConst M₁ := (mConst_le_iff 0 M₁).mpr hM₁.le
  exact mul_le_mul hle₁ hle₂ (abs_nonneg _) (mul_nonneg hM₁_nn (abs_nonneg _))

lemma anBotArchEq_mul {x₁ x₂ y₁ y₂ : N} (h₁ : AnBotArchEq x₁ y₁)
    (h₂ : AnBotArchEq x₂ y₂) : AnBotArchEq (mMul x₁ x₂) (mMul y₁ y₂) :=
  ⟨anBotArchLe_mul h₁.1 h₂.1, anBotArchLe_mul h₁.2 h₂.2⟩

lemma anBotArchEq_mConst_mul {r : ℝ} (hr : r ≠ 0) (x : N) :
    AnBotArchEq (mMul (mConst r) x) x := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have habs : 0 < |r| := abs_pos.mpr hr
  constructor
  · refine ⟨|r|, habs, ?_⟩
    change mAbs (mConst r * x) ≤ mConst |r| * mAbs x
    rw [mAbs_eq_abs, mAbs_eq_abs, abs_mul, mConst_abs, mAbs_eq_abs]
  · refine ⟨|r|⁻¹, inv_pos.mpr habs, ?_⟩
    change mAbs x ≤ mConst |r|⁻¹ * mAbs (mConst r * x)
    rw [mAbs_eq_abs, mAbs_eq_abs, abs_mul, mConst_inv, mConst_abs, mAbs_eq_abs]
    change |x| ≤ |mConst r|⁻¹ * (|mConst r| * |x|)
    rw [inv_mul_cancel_left₀ (by
      have hne : mConst (N := N) r ≠ 0 := fun h ↦ hr (mConst_injective h)
      exact abs_ne_zero.mpr hne)]

lemma anBotArchEq_inv {x y : N} (hx : x ≠ mConst 0) (hy : y ≠ mConst 0)
    (h : AnBotArchEq x y) : AnBotArchEq (mInv x) (mInv y) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hstep : ∀ {u v : N}, u ≠ 0 → v ≠ 0 → AnBotArchLe u v →
      AnBotArchLe (mInv v) (mInv u) := by
    intro u v hu hv ⟨M, hM, hle⟩
    refine ⟨M, hM, ?_⟩
    change mAbs v⁻¹ ≤ mConst M * mAbs u⁻¹
    change mAbs u ≤ mConst M * mAbs v at hle
    rw [mAbs_eq_abs, mAbs_eq_abs, abs_inv, abs_inv]
    rw [mAbs_eq_abs, mAbs_eq_abs] at hle
    have hupos : (0 : N) < |u| := abs_pos.mpr hu
    have hvpos : (0 : N) < |v| := abs_pos.mpr hv
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hvpos, div_mul_eq_mul_div,
      one_le_div hupos]
    exact hle
  exact ⟨hstep hy hx h.2, hstep hx hy h.1⟩

lemma anBotArchEq_mPow (q : ℚ) {x y : N} (hx : mLt (mConst 0) x) (hy : mLt (mConst 0) y)
    (h : AnBotArchEq x y) : AnBotArchEq (mPow q x) (mPow q y) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hpos_step : ∀ {r : ℚ}, 0 < r → ∀ {u v : N}, (0 : N) < u → (0 : N) < v →
      AnBotArchLe u v → AnBotArchLe (mPow r u) (mPow r v) := by
    intro r hr u v hu hv ⟨M, hM, hle⟩
    change mAbs u ≤ mConst M * mAbs v at hle
    rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hu, abs_of_pos hv] at hle
    refine ⟨M ^ (r : ℝ), Real.rpow_pos_of_pos hM _, ?_⟩
    change mAbs (mPow r u) ≤ mConst (M ^ (r : ℝ)) * mAbs (mPow r v)
    rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos (mPow_pos r hu), abs_of_pos (mPow_pos r hv)]
    rw [← mPow_mConst r hM]
    change mLe (mPow r u) (mMul (mPow r (mConst M)) (mPow r v))
    rw [← mPow_mul r ((mConst_lt_iff 0 M).mpr hM) hv]
    exact mPow_le_mPow_of_pos hr hu hle
  rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
  · have h1 : AnBotArchEq (mPow (-q) x) (mPow (-q) y) :=
      ⟨hpos_step (neg_pos.mpr hqneg) hx hy h.1, hpos_step (neg_pos.mpr hqneg) hy hx h.2⟩
    have h2 := anBotArchEq_inv (mPow_pos (-q) hx).2.symm (mPow_pos (-q) hy).2.symm h1
    have hq_eq : ∀ z : N, mLt (mConst 0) z → mPow q z = mInv (mPow (-q) z) := fun z hz ↦ by
      simpa using mPow_neg_exp (-q) hz
    rwa [hq_eq x hx, hq_eq y hy]
  · rw [mPow_zero hx, mPow_zero hy]; exact anBotArchEq_refl _
  · exact ⟨hpos_step hqpos hx hy h.1, hpos_step hqpos hy hx h.2⟩

lemma anBotArchEq_ne_zero {x y : N} (h : AnBotArchEq x y)
    (hy : y ≠ mConst 0) : x ≠ mConst 0 := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  intro hx
  rcases h.2 with ⟨M, _, hle⟩
  change mAbs y ≤ mConst M * mAbs x at hle
  rw [hx, mAbs_eq_abs, mAbs_eq_abs] at hle
  change |y| ≤ mConst M * |(0 : N)| at hle
  rw [abs_zero, mul_zero] at hle
  exact hy (abs_eq_zero.mp (le_antisymm hle (abs_nonneg y)))

lemma anBotArchLt_of_lt_not_archEq {x y : N} (hx : mLe (mConst 0) x) (hxy : mLt x y)
    (hne : ¬ AnBotArchEq y x) : AnBotArchLt x y := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  intro M hM
  change mConst M * mAbs x < mAbs y
  by_contra hge
  have hle : mAbs y ≤ mConst M * mAbs x := not_lt.mp hge
  apply hne
  refine ⟨⟨M, hM, hle⟩, ⟨1, zero_lt_one, ?_⟩⟩
  change mAbs x ≤ (1 : N) * mAbs y
  rw [one_mul, mAbs_eq_abs, mAbs_eq_abs, abs_of_nonneg hx, abs_of_pos (lt_of_le_of_lt hx hxy)]
  exact hxy.1

lemma anBotInfinitesimal_sub_st {x : N} (hx : AnBotBounded x) :
    AnBotInfinitesimal (mSub x (mConst (anBotSt x))) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  rcases hx with ⟨M, hM⟩
  change mAbs x ≤ mConst M at hM
  rw [mAbs_eq_abs, abs_le] at hM
  let S : Set ℝ := {r : ℝ | mLe (mConst r) x}
  have hSne : S.Nonempty := ⟨-M, by change mConst (-M) ≤ x; rw [mConst_neg]; exact hM.1⟩
  have hSbdd : BddAbove S := ⟨M, fun r hr ↦ (mConst_le_iff r M).mp (mLe_trans hr hM.2)⟩
  let s : ℝ := anBotSt x
  intro ε hε
  change mAbs (x - mConst s) < mConst ε
  rw [mAbs_eq_abs, abs_lt]
  constructor
  · have hlt : s - ε < s := by linarith
    obtain ⟨r, hrS, hlr⟩ := exists_lt_of_lt_csSup hSne hlt
    have hr_le : mConst (N := N) r ≤ x := hrS
    have hsr : mLt (mConst (N := N) (s - ε)) (mConst r) := (mConst_lt_iff _ _).mpr hlr
    change mConst (N := N) (s - ε) < mConst r at hsr
    rw [mConst_sub] at hsr
    change mConst (N := N) s - mConst ε < mConst r at hsr
    linarith
  · have hnot : ¬ (s + ε ∈ S) := fun hmem ↦ by
      have hle : s + ε ≤ s := le_csSup hSbdd hmem
      linarith
    have hlt : x < mConst (s + ε) := not_le.mp hnot
    rw [mConst_add] at hlt
    change x < mConst s + mConst ε at hlt
    linarith

lemma anBotSt_unique {x : N} {r : ℝ} (h : AnBotInfinitesimal (mSub x (mConst r))) :
    anBotSt x = r := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hx : AnBotBounded x := by
    have h1 := h 1 zero_lt_one
    change mAbs (x - mConst r) < mConst 1 at h1
    rw [mAbs_eq_abs, abs_lt] at h1
    change -(1 : N) < x - mConst r ∧ x - mConst r < (1 : N) at h1
    refine ⟨|r| + 1, ?_⟩
    change mAbs x ≤ mConst (|r| + 1)
    rw [mAbs_eq_abs, mConst_add, mConst_abs, mAbs_eq_abs]
    change |x| ≤ |mConst r| + 1
    have hneg := neg_abs_le (mConst (N := N) r)
    have hpos := le_abs_self (mConst (N := N) r)
    rw [abs_le]; constructor <;> linarith
  have h2 := anBotInfinitesimal_sub_st hx
  by_contra hne
  let ε : ℝ := |anBotSt x - r| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have ha := h ε hε
  have hb := h2 ε hε
  change mAbs (x - mConst r) < mConst ε at ha
  change mAbs (x - mConst (anBotSt x)) < mConst ε at hb
  rw [mAbs_eq_abs] at ha hb
  have hdiff : |mConst (N := N) (anBotSt x - r)| < mConst (2 * ε) := by
    rw [mConst_sub]
    change |mConst (N := N) (anBotSt x) - mConst r| < mConst (2 * ε)
    have htri : |mConst (N := N) (anBotSt x) - mConst r| ≤
        |x - mConst r| + |x - mConst (anBotSt x)| := by
      have : mConst (N := N) (anBotSt x) - mConst r =
          (x - mConst r) - (x - mConst (anBotSt x)) := by ring
      rw [this]; exact abs_sub _ _
    have h2ε : mConst (N := N) (2 * ε) = mConst ε + mConst ε := by
      rw [two_mul, mConst_add]; rfl
    linarith
  have hltN : mLt (mConst (N := N) |anBotSt x - r|) (mConst (2 * ε)) := by
    rw [mConst_abs]
    change mAbs (mConst (N := N) (anBotSt x - r)) < mConst (2 * ε)
    rw [mAbs_eq_abs]; exact hdiff
  have hlt_real : |anBotSt x - r| < 2 * ε := (mConst_lt_iff (N := N) _ _).mp hltN
  dsimp only [ε] at hlt_real
  linarith

@[simp] lemma anBotSt_mConst (r : ℝ) : anBotSt (mConst (N := N) r) = r :=
  anBotSt_unique fun ε hε ↦ by
    let _ : LinearOrder N := anPowerBotLinearOrder N
    let _ : Field N := anPowerBotField N
    have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
    have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
    change mAbs (mConst (N := N) r - mConst r) < mConst ε
    rw [sub_self, mAbs_eq_abs, abs_zero]
    exact (mConst_lt_iff 0 ε).mpr hε

lemma anBotSt_pos_of_archEq_one {x : N} (hx : mLt (mConst 0) x)
    (heq : AnBotArchEq x (mConst 1)) : 0 < anBotSt x := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  rcases heq.1 with ⟨M₁, _, hle₁⟩
  rcases heq.2 with ⟨M₂, hM₂, hle₂⟩
  have hxbdd : AnBotBounded x := ⟨M₁, by
    change mAbs x ≤ mConst M₁
    change mAbs x ≤ mConst M₁ * mAbs (mConst 1) at hle₁
    rw [mAbs_eq_abs, mAbs_eq_abs] at hle₁
    rw [mAbs_eq_abs]
    change |x| ≤ mConst M₁ * |(1 : N)| at hle₁
    rwa [abs_one, mul_one] at hle₁⟩
  change mAbs (mConst 1) ≤ mConst M₂ * mAbs x at hle₂
  rw [mAbs_eq_abs, mAbs_eq_abs] at hle₂
  change |(1 : N)| ≤ mConst M₂ * |x| at hle₂
  rw [abs_one, abs_of_pos hx] at hle₂
  have hlow : mConst M₂⁻¹ ≤ x := by
    rw [mConst_inv]
    change (mConst M₂)⁻¹ ≤ x
    have hM₂N : (0 : N) < mConst M₂ := (mConst_lt_iff 0 M₂).mpr hM₂
    exact (inv_le_iff_one_le_mul₀' hM₂N).mpr hle₂
  have hinf := anBotInfinitesimal_sub_st hxbdd
  have hhalf := hinf (M₂⁻¹ / 2) (half_pos (inv_pos.mpr hM₂))
  change mAbs (x - mConst (anBotSt x)) < mConst (M₂⁻¹ / 2) at hhalf
  rw [mAbs_eq_abs, abs_lt] at hhalf
  have hgt : mConst (N := N) (M₂⁻¹ / 2) < mConst (anBotSt x) := by
    have h1 : mConst (N := N) M₂⁻¹ = mConst (M₂⁻¹ / 2) + mConst (M₂⁻¹ / 2) := by
      change mConst M₂⁻¹ = mAdd (mConst (M₂⁻¹ / 2)) (mConst (M₂⁻¹ / 2))
      rw [← mConst_add, add_halves]
    linarith
  exact (inv_pos.mpr hM₂ |> half_pos).trans ((mConst_lt_iff (N := N) _ _).mp hgt)

lemma exists_pos_st_infinitesimal_of_archEq {x a : N} (hx : mLt (mConst 0) x)
    (ha : mLt (mConst 0) a) (heq : AnBotArchEq x a) :
    ∃ d : ℝ, 0 < d ∧ AnBotInfinitesimal (mSub (mDiv x (mMul (mConst d) a)) (mConst 1)) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  change (0 : N) < x at hx
  change (0 : N) < a at ha
  have hdiv_pos : (0 : N) < x / a := div_pos hx ha
  have hdiv_eq : AnBotArchEq (mDiv x a) (mConst 1) := by
    have h1 : AnBotArchEq (mMul x (mInv a)) (mMul a (mInv a)) :=
      anBotArchEq_mul heq (anBotArchEq_refl (mInv a))
    have h2 : mMul a (mInv a) = mConst 1 := mul_inv_cancel₀ ha.ne'
    rwa [h2] at h1
  let d : ℝ := anBotSt (mDiv x a)
  have hd : 0 < d := anBotSt_pos_of_archEq_one hdiv_pos hdiv_eq
  have hbdd : AnBotBounded (mDiv x a) := by
    rcases hdiv_eq.1 with ⟨M, _, hM⟩
    refine ⟨M, ?_⟩
    change mAbs (mDiv x a) ≤ mConst M
    change mAbs (mDiv x a) ≤ mConst M * mAbs (mConst 1) at hM
    rw [mAbs_eq_abs, mAbs_eq_abs] at hM
    rw [mAbs_eq_abs]
    change |mDiv x a| ≤ mConst M * |(1 : N)| at hM
    rwa [abs_one, mul_one] at hM
  have hinf := anBotInfinitesimal_sub_st hbdd
  refine ⟨d, hd, fun ε hε ↦ ?_⟩
  have hstep := hinf (d * ε) (mul_pos hd hε)
  change mAbs (x / a - mConst d) < mConst (d * ε) at hstep
  change mAbs (x / (mConst d * a) - 1) < mConst ε
  rw [mAbs_eq_abs] at hstep ⊢
  have hdN : (0 : N) < mConst d := (mConst_lt_iff 0 d).mpr hd
  have hrew : x / (mConst d * a) - 1 = (x / a - mConst d) / mConst d := by
    field_simp [ha.ne', hdN.ne']
  rw [hrew, abs_div, abs_of_pos hdN, div_lt_iff₀ hdN]
  rw [mConst_mul] at hstep
  change |x / a - mConst d| < mConst d * mConst ε at hstep
  linarith

/-- Standard part compatibility with unary restricted analytic functions on `[-1, 1]`. -/
theorem anBot_infinitesimal_restrictedAnalytic_one {g : (Fin 1 → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (unitCube 1)) {x : N}
    (hx_lo : mLe (mConst (-1)) x) (hx_hi : mLe x (mConst 1)) :
    let f : (Fin 1 → ℝ) → ℝ := (unitCube 1).indicator g
    let hf : f ∈ anPowerFamily ⊥ 1 :=
      Or.inl (indicator_unitCube_mem_restrictedAnalyticFamily hg)
    AnBotInfinitesimal (mSub
      (Structure.funMap (L := anPowerBotLang) (RealExpansionFunc.familySym f hf) ![x])
      (mConst (g ![anBotSt x]))) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  intro f hf
  have hx_lo' : mConst (N := N) (-1) ≤ x := hx_lo
  have hx_hi' : x ≤ mConst (N := N) 1 := hx_hi
  have hbdd : AnBotBounded x := ⟨1, by
    change mAbs x ≤ mConst 1
    rw [mAbs_eq_abs, abs_le]
    refine ⟨?_, hx_hi'⟩
    have hneg : mConst (N := N) (-1) = -mConst (N := N) 1 := mConst_neg 1
    rwa [hneg] at hx_lo'⟩
  let s : ℝ := anBotSt x
  have hs_lo : -1 ≤ s := by
    by_contra hlt
    have hinf := anBotInfinitesimal_sub_st hbdd ((-1 - s) / 2) (by linarith)
    change mAbs (x - mConst s) < mConst ((-1 - s) / 2) at hinf
    rw [mAbs_eq_abs, abs_lt] at hinf
    have h1 : mConst (N := N) (-1) = mConst s + mConst (-1 - s) := by
      change mConst (-1) = mAdd (mConst s) (mConst (-1 - s))
      rw [← mConst_add]; ring_nf
    have h2 : mConst (N := N) (-1 - s) = mConst ((-1 - s) / 2) + mConst ((-1 - s) / 2) := by
      change mConst (-1 - s) = mAdd (mConst ((-1 - s) / 2)) (mConst ((-1 - s) / 2))
      rw [← mConst_add, add_halves]
    linarith
  have hs_hi : s ≤ 1 := by
    by_contra hlt
    have hinf := anBotInfinitesimal_sub_st hbdd ((s - 1) / 2) (by linarith)
    change mAbs (x - mConst s) < mConst ((s - 1) / 2) at hinf
    rw [mAbs_eq_abs, abs_lt] at hinf
    have h1 : mConst (N := N) s = mConst 1 + mConst (s - 1) := by
      change mConst s = mAdd (mConst 1) (mConst (s - 1))
      rw [← mConst_add]; ring_nf
    have h2 : mConst (N := N) (s - 1) = mConst ((s - 1) / 2) + mConst ((s - 1) / 2) := by
      change mConst (s - 1) = mAdd (mConst ((s - 1) / 2)) (mConst ((s - 1) / 2))
      rw [← mConst_add, add_halves]
    linarith
  have hs_cube : ![s] ∈ unitCube 1 := by
    rw [mem_unitCube_iff]; intro i; fin_cases i; exact ⟨hs_lo, hs_hi⟩
  have hcont : ContinuousAt (fun t : ℝ ↦ g ![t]) s := by
    have h1 : ContinuousAt g ![s] := (hg ![s] hs_cube).continuousAt
    have h2 : Continuous (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i; exact continuous_id
    exact h1.comp (f := fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) h2.continuousAt
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let gTerm : anPowerBotLang.Term (Fin 1) :=
    Term.func (RealExpansionFunc.familySym f hf) ![Term.var 0]
  have htrans := anBot_transfer_forall (N := N)
    (((anBotLeForm (anBotConstTerm (-1)) (Term.var (0 : Fin 1)) ⊓
       anBotLeForm (Term.var 0) (anBotConstTerm 1)) ⊓
      (anBotLtForm (anBotSubTerm (Term.var 0) (anBotConstTerm s)) (anBotConstTerm δ) ⊓
       anBotLtForm (anBotConstTerm (-δ)) (anBotSubTerm (Term.var 0) (anBotConstTerm s)))).imp
      (anBotLtForm (anBotSubTerm gTerm (anBotConstTerm (g ![s]))) (anBotConstTerm ε) ⊓
       anBotLtForm (anBotConstTerm (-ε)) (anBotSubTerm gTerm (anBotConstTerm (g ![s])))))
    (fun v ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLeForm, realize_anBotLtForm,
        realize_anBotSubTerm, realize_anBotConstTerm, Term.realize_var, mLe_real, mLt_real,
        mSub_real, mConst_real]
      rintro ⟨⟨hlo, hhi⟩, ⟨hd1, hd2⟩⟩
      have hmem : ![v 0] ∈ unitCube 1 := by
        rw [mem_unitCube_iff]; intro i; fin_cases i; exact ⟨hlo, hhi⟩
      have hgval : gTerm.realize v = g ![v 0] := by
        change f (fun i ↦ Term.realize (L := anPowerBotLang) v (![Term.var 0] i)) = g ![v 0]
        have heq : (fun i : Fin 1 ↦ Term.realize (L := anPowerBotLang) v (![Term.var 0] i)) =
            ![v 0] := by ext i; fin_cases i; rfl
        rw [heq]; exact Set.indicator_of_mem hmem g
      rw [hgval]
      have hdist : dist (v 0) s < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      have hout := hδ_spec hdist
      rw [Real.dist_eq, abs_lt] at hout
      exact ⟨by linarith, by linarith⟩) ![x]
  simp only [Formula.realize_imp, Formula.realize_inf, realize_anBotLeForm, realize_anBotLtForm,
    realize_anBotSubTerm, realize_anBotConstTerm, Term.realize_var] at htrans
  have hinf := anBotInfinitesimal_sub_st hbdd δ hδ
  change mAbs (x - mConst s) < mConst δ at hinf
  rw [mAbs_eq_abs, abs_lt] at hinf
  have hpair := htrans ⟨⟨hx_lo, hx_hi⟩, ⟨hinf.2, by
    change mConst (-δ) < x - mConst s; rw [mConst_neg]; exact hinf.1⟩⟩
  have hgvalN : gTerm.realize ![x] =
      Structure.funMap (L := anPowerBotLang) (RealExpansionFunc.familySym f hf) ![x] := by
    change Structure.funMap (L := anPowerBotLang) (RealExpansionFunc.familySym f hf) _ = _
    congr 1; ext i; fin_cases i; rfl
  rw [hgvalN] at hpair
  change mAbs (Structure.funMap (L := anPowerBotLang) (RealExpansionFunc.familySym f hf) ![x] -
    mConst (g ![s])) < mConst ε
  rw [mAbs_eq_abs, abs_lt]
  refine ⟨?_, hpair.1⟩
  have hneg : mConst (N := N) (-ε) <
      Structure.funMap (L := anPowerBotLang) (RealExpansionFunc.familySym f hf) ![x] -
      mConst (g ![s]) := hpair.2
  rw [mConst_neg] at hneg
  exact hneg

end ValuationLemmas

/-! ### 2. O-Minimal Decomposition Over Substructures, Interval Extension, and Cut Embeddings -/

section OMinimalSubstructure

/-- First-order membership formula for the 5 interval/ray shapes (`∅`, `univ`, `Iio d`, `Ioi c`,
`Ioo c d`) in `anPowerBotLang`. -/
noncomputable def anBotIntervalForm {α : Type*} (y c d : anPowerBotLang.Term α) :
    Fin 5 → anPowerBotLang.Formula α
  | 0 => ⊥
  | 1 => ⊤
  | 2 => anBotLtForm y d
  | 3 => anBotLtForm c y
  | 4 => anBotLtForm c y ⊓ anBotLtForm y d

/-- Semantic set corresponding to `Real.anBotIntervalForm` in any `anPowerBotLang`-structure. -/
def anBotIntervalSet {N : Type*} [anPowerBotLang.Structure N] (c d : N) : Fin 5 → Set N
  | 0 => ∅
  | 1 => Set.univ
  | 2 => {y | mLt y d}
  | 3 => {y | mLt c y}
  | 4 => {y | mLt c y ∧ mLt y d}

@[simp] lemma realize_anBotIntervalForm {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (y c d : anPowerBotLang.Term α) (code : Fin 5) (v : α → N) :
    (anBotIntervalForm y c d code).Realize v ↔
      y.realize v ∈ anBotIntervalSet (c.realize v) (d.realize v) code := by
  fin_cases code <;> simp [anBotIntervalForm, anBotIntervalSet]

private lemma anBotIntervalSet_eq_openIntervalOrRay {N : Type*} [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] (I : Set N)
    (hI : @Set.IsOpenIntervalOrRay N (anPowerBotLinearOrder N) I) :
    ∃ (code : Fin 5) (c d : N), I = anBotIntervalSet c d code := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  rcases Set.isOpenIntervalOrRay_iff.mp hI with
    rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨0, mConst 0, mConst 0, rfl⟩
  · exact ⟨1, mConst 0, mConst 0, rfl⟩
  · exact ⟨2, mConst 0, b, rfl⟩
  · exact ⟨3, a, mConst 0, rfl⟩
  · exact ⟨4, a, b, rfl⟩

/-- **Uniform O-Minimal Decomposition over a Substructure**: for any substructure
`A : anPowerBotLang.Substructure M` of `M ⊨ anPowerBotTheory` and any formula `φ(a, y)` over `A`,
there exist finitely many points `p_i ∈ A` and endpoints `c_j, d_j ∈ A` with codes
`τ_j : Fin 5` such that in EVERY model `N ⊨ anPowerBotTheory` and EVERY embedding
`g : A ↪[anPowerBotLang] N`, `φ^N(g ∘ a, y)` holds iff `y = g(p_i)` or
`y ∈ anBotIntervalSet (g(c_j)) (g(d_j)) (τ_j)`. -/
theorem anBot_definable_decomp_over_substructure.{u, v} {M : Type u} [anPowerBotLang.Structure M]
    [M ⊨ anPowerBotTheory] (A : anPowerBotLang.Substructure M) {n : ℕ}
    (φ : anPowerBotLang.Formula (Fin n ⊕ Fin 1)) (a : Fin n → A) :
    ∃ (r k : ℕ) (p : Fin r → A) (c d : Fin k → A) (τ : Fin k → Fin 5),
      (∀ y : M, φ.Realize (Sum.elim (Subtype.val ∘ a) ![y]) ↔
        (∃ i : Fin r, y = (p i).val) ∨
        (∃ j : Fin k, y ∈ anBotIntervalSet (c j).val (d j).val (τ j))) ∧
      (∀ {N : Type v} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]
        (g : A ↪[anPowerBotLang] N) (y : N),
        φ.Realize (Sum.elim (g ∘ a) ![y]) ↔
          (∃ i : Fin r, y = g (p i)) ∨
          (∃ j : Fin k, y ∈ anBotIntervalSet (g (c j)) (g (d j)) (τ j))) := by
  have _ : (A : Type _) ⊨ anPowerBotTheory := anPowerBot_substructure_models A
  let _ : LinearOrder A := anPowerBotLinearOrder A
  have _ : anPowerBotLang.OrderedStructure A := anPowerBotOrderedStructure A
  have hOminA : anPowerBotLang.IsOMinimal A := anPowerBotIsOMinimal A
  let S_A : Set A := {y : A | φ.Realize (Sum.elim a ![y])}
  have hSA_def : (Set.univ : Set A).Definable₁ anPowerBotLang S_A := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    refine ⟨φ.relabel (Sum.map (fun i ↦ ⟨a i, trivial⟩) id), Set.ext fun v ↦ ?_⟩
    have hv : ![v 0] = v := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
    simp only [S_A, mem_ofPred_eq, Formula.realize_relabel, hv]
    exact Eq.to_iff (congrArg φ.Realize (funext fun x ↦ by rcases x with _ | _ <;> rfl))
  have hfupi := hOminA.isFiniteUnionOfPointsAndIntervals_of_definable₁ hSA_def
  obtain ⟨P, ℐ, hPfin, hℐfin, hℐopen, hSA_eq⟩ :=
    Set.isFiniteUnionOfPointsAndIntervals_iff.mp hfupi
  let _ : Fintype P := hPfin.fintype
  let _ : Fintype ℐ := hℐfin.fintype
  let eP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let eI : Fin (Fintype.card ℐ) ≃ ℐ := (Fintype.equivFin ℐ).symm
  let r : ℕ := Fintype.card P
  let k : ℕ := Fintype.card ℐ
  let p : Fin r → A := fun i ↦ (eP i).val
  choose τ c d hτcd using fun j : Fin k ↦
    anBotIntervalSet_eq_openIntervalOrRay (N := A) (eI j).val (hℐopen (eI j).val (eI j).property)
  let β := Fin n ⊕ (Fin r ⊕ (Fin k ⊕ Fin k))
  let ψ_body : anPowerBotLang.Formula (β ⊕ Fin 1) :=
    (φ.relabel (Sum.map (Sum.inl : Fin n → β) id)).iff
      ((Formula.iSup fun i : Fin r ↦
          (Term.var (Sum.inr (0 : Fin 1))).equal (Term.var (Sum.inl (Sum.inr (Sum.inl i))))) ⊔
       (Formula.iSup fun j : Fin k ↦
          anBotIntervalForm (Term.var (Sum.inr (0 : Fin 1)))
            (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))))
            (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) (τ j)))
  let ψ : anPowerBotLang.Formula β := ψ_body.iAlls (Fin 1)
  let wA : β → A := Sum.elim a (Sum.elim p (Sum.elim c d))
  have hψA : ψ.Realize wA := by
    rw [Formula.realize_iAlls]
    intro v
    simp only [ψ_body, Formula.realize_iff, Formula.realize_relabel, Formula.realize_sup,
      Formula.realize_iSup, Formula.realize_equal, realize_anBotIntervalForm, Term.realize_var]
    have hL : Sum.elim wA v ∘ Sum.map Sum.inl id = Sum.elim a ![v 0] := by
      ext x; rcases x with i | j
      · rfl
      · rw [Subsingleton.elim j 0]; rfl
    rw [hL]
    simp only [wA, Sum.elim_inl, Sum.elim_inr]
    have hmem : v 0 ∈ S_A ↔ v 0 ∈ P ∪ ⋃₀ ℐ := by rw [hSA_eq]
    change v 0 ∈ S_A ↔ _
    rw [hmem, mem_union, mem_sUnion]
    refine or_congr ⟨fun h ↦ ⟨eP.symm ⟨v 0, h⟩, by simp [p]⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ (eP i).property⟩ ⟨?_, ?_⟩
    · rintro ⟨I, hI, hvI⟩
      refine ⟨eI.symm ⟨I, hI⟩, ?_⟩
      have heq := hτcd (eI.symm ⟨I, hI⟩)
      simp only [Equiv.apply_symm_apply] at heq
      rw [← heq]; exact hvI
    · rintro ⟨j, hvj⟩
      refine ⟨(eI j).val, (eI j).property, ?_⟩
      rw [hτcd j]; exact hvj
  refine ⟨r, k, p, c, d, τ, fun y ↦ ?_, fun {N} _ _ g y ↦ ?_⟩
  · let Ael : anPowerBotLang.ElementarySubstructure M :=
      ⟨A, isElementary_substructure_anPower_bot A⟩
    have hψM : ψ.Realize (Subtype.val ∘ wA) :=
      (Ael.subtype.map_formula ψ wA).mpr hψA
    have hinst := (Formula.realize_iAlls.mp hψM) ![y]
    simp only [ψ_body, Formula.realize_iff, Formula.realize_relabel, Formula.realize_sup,
      Formula.realize_iSup, Formula.realize_equal, realize_anBotIntervalForm,
      Term.realize_var] at hinst
    have hL : Sum.elim (Subtype.val ∘ wA) ![y] ∘ Sum.map Sum.inl id =
        Sum.elim (Subtype.val ∘ a) ![y] := by
      ext x; rcases x with i | j
      · rfl
      · rw [Subsingleton.elim j 0]; rfl
    rw [hL] at hinst
    simpa only [wA, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero] using hinst
  · let ranEl : anPowerBotLang.ElementarySubstructure N :=
      ⟨g.toHom.range, isElementary_substructure_anPower_bot g.toHom.range⟩
    let e_iso : A ≃[anPowerBotLang] ranEl := g.equivRange
    have hψN : ψ.Realize (g ∘ wA) := by
      have h1 : ψ.Realize (e_iso ∘ wA) :=
        (StrongHomClass.realize_formula e_iso ψ).mpr hψA
      have h2 : ψ.Realize (ranEl.subtype ∘ e_iso ∘ wA) :=
        (ranEl.subtype.map_formula ψ (e_iso ∘ wA)).mpr h1
      have hcomp : ranEl.subtype ∘ e_iso ∘ wA = g ∘ wA := funext fun _ ↦ rfl
      rwa [hcomp] at h2
    have hinst := (Formula.realize_iAlls.mp hψN) ![y]
    simp only [ψ_body, Formula.realize_iff, Formula.realize_relabel, Formula.realize_sup,
      Formula.realize_iSup, Formula.realize_equal, realize_anBotIntervalForm,
      Term.realize_var] at hinst
    have hL : Sum.elim (g ∘ wA) ![y] ∘ Sum.map Sum.inl id = Sum.elim (g ∘ a) ![y] := by
      ext x; rcases x with i | j
      · rfl
      · rw [Subsingleton.elim j 0]; rfl
    rw [hL] at hinst
    simpa only [wA, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero] using hinst

/-- **Interval Extension Lemma**: if `b > 0` in `N ⊨ anPowerBotTheory` has Archimedean value not
in `A`, then every `A`-definable set containing `b` contains an `A`-definable open interval/ray
`anBotIntervalSet c d code` containing `[b / M, M * b]` for every real `M > 0`. -/
theorem anBot_exists_open_interval_of_not_archEq {N : Type*} [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] (A : anPowerBotLang.Substructure N) {b : N}
    (hb_pos : mLt (mConst 0) b) (hb_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq b a)
    {n : ℕ} (φ : anPowerBotLang.Formula (Fin n ⊕ Fin 1)) (a : Fin n → A)
    (hb_mem : φ.Realize (Sum.elim (Subtype.val ∘ a) ![b])) :
    ∃ (code : Fin 5) (c d : A),
      b ∈ anBotIntervalSet c.val d.val code ∧
      (∀ y ∈ anBotIntervalSet c.val d.val code, φ.Realize (Sum.elim (Subtype.val ∘ a) ![y])) ∧
      (∀ M : ℝ, 0 < M → ∀ y : N,
        mLe (mDiv b (mConst M)) y → mLe y (mMul (mConst M) b) →
          y ∈ anBotIntervalSet c.val d.val code) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  change (0 : N) < b at hb_pos
  obtain ⟨r, k, p, c, d, τ, hsub, _⟩ :=
    anBot_definable_decomp_over_substructure.{_, 0} A φ a
  have hdisj := (hsub b).mp hb_mem
  have hnot_pt : ¬ ∃ i : Fin r, b = (p i).val := by
    rintro ⟨i, hi⟩
    exact hb_val (p i).val (p i).property (hi ▸ hb_pos.ne') (hi ▸ anBotArchEq_refl b)
  obtain ⟨j, hbj⟩ := hdisj.resolve_left hnot_pt
  refine ⟨τ j, c j, d j, hbj, fun y hy ↦ (hsub y).mpr (Or.inr ⟨j, hy⟩), ?_⟩
  intro M hM y hlo hhi
  have hMpos : (0 : N) < mConst M := (mConst_lt_iff 0 M).mpr hM
  have hlt_lo : ∀ u : A, u.val < b → u.val < y := fun u hu ↦ by
    have hlt_div : u.val < b / mConst M := by
      rcases le_or_gt u.val 0 with hu0 | hupos
      · exact lt_of_le_of_lt hu0 (div_pos hb_pos hMpos)
      · have halt := anBotArchLt_of_lt_not_archEq hupos.le hu (hb_val u.val u.property hupos.ne')
        have hMlt := halt M hM
        change mConst M * mAbs u.val < mAbs b at hMlt
        rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hupos, abs_of_pos hb_pos] at hMlt
        exact (lt_div_iff₀ hMpos).mpr (by linarith)
    exact lt_of_lt_of_le hlt_div hlo
  have hlt_hi : ∀ u : A, b < u.val → y < u.val := fun u hu ↦ by
    have hupos : (0 : N) < u.val := hb_pos.trans hu
    have halt := anBotArchLt_of_lt_not_archEq hb_pos.le hu
      (fun heq ↦ hb_val u.val u.property hupos.ne' (anBotArchEq_symm heq))
    have hMlt := halt M hM
    change mConst M * mAbs b < mAbs u.val at hMlt
    rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hb_pos, abs_of_pos hupos] at hMlt
    exact lt_of_le_of_lt hhi hMlt
  generalize hτ : τ j = code
  rw [hτ] at hbj
  fin_cases code
  · exact hbj.elim
  · trivial
  · exact hlt_hi (d j) hbj
  · exact hlt_lo (c j) hbj
  · exact ⟨hlt_lo (c j) hbj.1, hlt_hi (d j) hbj.2⟩

/-- **Representation of Elements in a 1-Element Closure**: every element of
`Substructure.closure anPowerBotLang ((A : Set M) ∪ {b})` is the realization of a term in
`Fin n ⊕ Fin 1` evaluated on parameters from `A` and `b`. -/
lemma mem_closure_insert_iff_exists_term {M : Type*} [anPowerBotLang.Structure M]
    (A : anPowerBotLang.Substructure M) (b x : M) :
    x ∈ Substructure.closure anPowerBotLang ((A : Set M) ∪ {b}) ↔
      ∃ (n : ℕ) (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (a : Fin n → A),
        t.realize (Sum.elim (Subtype.val ∘ a) ![b]) = x := by
  constructor
  · intro hx
    refine Substructure.closure_induction
      (p := fun z ↦ ∃ (n : ℕ) (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (a : Fin n → A),
        t.realize (Sum.elim (Subtype.val ∘ a) ![b]) = z) hx ?_ ?_
    · rintro z (hzA | rfl)
      · exact ⟨1, Term.var (Sum.inl 0), ![⟨z, hzA⟩], rfl⟩
      · exact ⟨0, Term.var (Sum.inr 0), Fin.elim0, rfl⟩
    · intro k f xs ih
      choose ns ts as has using ih
      let Ntot : ℕ := ∑ i : Fin k, ns i
      let eSum : (Σ i : Fin k, Fin (ns i)) ≃ Fin Ntot :=
        Fintype.equivFinOfCardEq (by simp [Ntot])
      let aAll : Fin Ntot → A := fun idx ↦ as (eSum.symm idx).1 (eSum.symm idx).2
      let liftTerm : ∀ i : Fin k, anPowerBotLang.Term (Fin Ntot ⊕ Fin 1) := fun i ↦
        (ts i).relabel (Sum.map (fun j ↦ eSum ⟨i, j⟩) id)
      refine ⟨Ntot, Term.func f liftTerm, aAll, ?_⟩
      change Structure.funMap f (fun i ↦ (liftTerm i).realize _) = Structure.funMap f xs
      congr 1; ext i
      rw [Term.realize_relabel, ← has i]
      congr 1; ext (j | u)
      · dsimp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, aAll]
        rw [Equiv.symm_apply_apply]
      · rfl
  · rintro ⟨n, t, a, rfl⟩
    induction t with
    | var v =>
      rcases v with i | j
      · exact Substructure.subset_closure (Or.inl (a i).property)
      · rw [Subsingleton.elim j 0]; exact Substructure.subset_closure (Or.inr rfl)
    | func f ts ih =>
      exact (Substructure.closure anPowerBotLang ((A : Set M) ∪ {b})).fun_mem f _ ih

/-- **O-Minimal 1-Variable Cut Embedding Lemma**: if `M, N ⊨ anPowerBotTheory`,
`A : anPowerBotLang.Substructure M`, `g : A ↪[anPowerBotLang] N`, and `b : M, b' : N` realize the
exact same order cut over `A`, then `g` extends to an `anPowerBotLang`-embedding of
`Substructure.closure anPowerBotLang ((A : Set M) ∪ {b})` into `N` mapping `b ↦ b'`. -/
theorem anBot_oMinimal_cut_embedding {M N : Type*} [anPowerBotLang.Structure M]
    [anPowerBotLang.Structure N] [M ⊨ anPowerBotTheory] [N ⊨ anPowerBotTheory]
    (A : anPowerBotLang.Substructure M) (g : A ↪[anPowerBotLang] N) (b : M) (b' : N)
    (hcut_le : ∀ a : A, mLe a.val b ↔ mLe (g a) b')
    (hcut_ge : ∀ a : A, mLe b a.val ↔ mLe b' (g a)) :
    ∃ g' : ↥(Substructure.closure anPowerBotLang ((A : Set M) ∪ {b})) ↪[anPowerBotLang] N,
      (∀ a : A, g' ⟨a.val, Substructure.subset_closure (Or.inl a.property)⟩ = g a) ∧
      g' ⟨b, Substructure.subset_closure (Or.inr rfl)⟩ = b' := by
  let _ : LinearOrder M := anPowerBotLinearOrder M
  let _ : LinearOrder N := anPowerBotLinearOrder N
  have hcut_eq : ∀ a : A, b = a.val ↔ b' = g a := fun a ↦ by
    constructor
    · intro h
      exact le_antisymm ((hcut_ge a).mp (h ▸ mLe_refl b)) ((hcut_le a).mp (h ▸ mLe_refl b))
    · intro h
      exact le_antisymm ((hcut_ge a).mpr (h ▸ mLe_refl b')) ((hcut_le a).mpr (h ▸ mLe_refl b'))
  have hcut_lt : ∀ a : A, mLt b a.val ↔ mLt b' (g a) := fun a ↦
    and_congr (hcut_ge a) (not_congr (hcut_eq a))
  have hcut_gt : ∀ a : A, mLt a.val b ↔ mLt (g a) b' := fun a ↦
    and_congr (hcut_le a) (not_congr (by simpa only [eq_comm] using hcut_eq a))
  have hform : ∀ {n : ℕ} (φ : anPowerBotLang.Formula (Fin n ⊕ Fin 1)) (a : Fin n → A),
      φ.Realize (Sum.elim (Subtype.val ∘ a) ![b]) ↔ φ.Realize (Sum.elim (g ∘ a) ![b']) := by
    intro n φ a
    obtain ⟨r, k, p, c, d, τ, hM_dec, hN_dec⟩ :=
      anBot_definable_decomp_over_substructure A φ a
    rw [hM_dec b, hN_dec g b']
    refine or_congr (exists_congr fun i ↦ hcut_eq (p i)) (exists_congr fun j ↦ ?_)
    generalize τ j = code
    fin_cases code
    · exact Iff.rfl
    · exact Iff.rfl
    · exact hcut_lt (d j)
    · exact hcut_gt (c j)
    · exact and_congr (hcut_gt (c j)) (hcut_lt (d j))
  let B := Substructure.closure anPowerBotLang ((A : Set M) ∪ {b})
  have hrep : ∀ x : B,
      ∃ (n : ℕ) (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (a : Fin n → A),
        t.realize (Sum.elim (Subtype.val ∘ a) ![b]) = x.val := fun x ↦
    (mem_closure_insert_iff_exists_term A b x.val).mp x.property
  let fn : B → N := fun x ↦
    let n := (hrep x).choose
    let t := (hrep x).choose_spec.choose
    let a := (hrep x).choose_spec.choose_spec.choose
    t.realize (Sum.elim (g ∘ a) ![b'])
  have hfn_eq : ∀ (x : B) {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (a : Fin n → A),
      t.realize (Sum.elim (Subtype.val ∘ a) ![b]) = x.val →
      fn x = t.realize (Sum.elim (g ∘ a) ![b']) := by
    intro x n₂ t₂ a₂ ht₂
    let n₁ := (hrep x).choose
    let t₁ := (hrep x).choose_spec.choose
    let a₁ := (hrep x).choose_spec.choose_spec.choose
    have ht₁ : t₁.realize (Sum.elim (Subtype.val ∘ a₁) ![b]) = x.val :=
      (hrep x).choose_spec.choose_spec.choose_spec
    let t₁' : anPowerBotLang.Term (Fin (n₁ + n₂) ⊕ Fin 1) :=
      t₁.relabel (Sum.map (Fin.castAdd n₂) id)
    let t₂' : anPowerBotLang.Term (Fin (n₁ + n₂) ⊕ Fin 1) :=
      t₂.relabel (Sum.map (Fin.natAdd n₁) id)
    have hM_eq : (t₁'.equal t₂').Realize
        (Sum.elim (Subtype.val ∘ Fin.append a₁ a₂) ![b]) := by
      simp only [Formula.realize_equal, Term.realize_relabel, t₁', t₂']
      have h1 : Sum.elim (Subtype.val ∘ Fin.append a₁ a₂) ![b] ∘
          Sum.map (Fin.castAdd n₂) id = Sum.elim (Subtype.val ∘ a₁) ![b] := by
        ext (i | j)
        · exact congrArg Subtype.val (Fin.append_left a₁ a₂ i)
        · rfl
      have h2 : Sum.elim (Subtype.val ∘ Fin.append a₁ a₂) ![b] ∘
          Sum.map (Fin.natAdd n₁) id = Sum.elim (Subtype.val ∘ a₂) ![b] := by
        ext (i | j)
        · exact congrArg Subtype.val (Fin.append_right a₁ a₂ i)
        · rfl
      rw [h1, h2, ht₁, ht₂]
    have hN_eq := (hform (t₁'.equal t₂') (Fin.append a₁ a₂)).mp hM_eq
    simp only [Formula.realize_equal, Term.realize_relabel, t₁', t₂'] at hN_eq
    have h1 : Sum.elim (g ∘ Fin.append a₁ a₂) ![b'] ∘
        Sum.map (Fin.castAdd n₂) id = Sum.elim (g ∘ a₁) ![b'] := by
      ext (i | j)
      · exact congrArg g (Fin.append_left a₁ a₂ i)
      · rfl
    have h2 : Sum.elim (g ∘ Fin.append a₁ a₂) ![b'] ∘
        Sum.map (Fin.natAdd n₁) id = Sum.elim (g ∘ a₂) ![b'] := by
      ext (i | j)
      · exact congrArg g (Fin.append_right a₁ a₂ i)
      · rfl
    rw [h1, h2] at hN_eq
    exact hN_eq
  have hfn_inj : Function.Injective fn := by
    intro x₁ x₂ heq
    obtain ⟨n₁, t₁, a₁, ht₁⟩ := hrep x₁
    obtain ⟨n₂, t₂, a₂, ht₂⟩ := hrep x₂
    rw [hfn_eq x₁ t₁ a₁ ht₁, hfn_eq x₂ t₂ a₂ ht₂] at heq
    let t₁' : anPowerBotLang.Term (Fin (n₁ + n₂) ⊕ Fin 1) :=
      t₁.relabel (Sum.map (Fin.castAdd n₂) id)
    let t₂' : anPowerBotLang.Term (Fin (n₁ + n₂) ⊕ Fin 1) :=
      t₂.relabel (Sum.map (Fin.natAdd n₁) id)
    have hN_eq : (t₁'.equal t₂').Realize (Sum.elim (g ∘ Fin.append a₁ a₂) ![b']) := by
      simp only [Formula.realize_equal, Term.realize_relabel, t₁', t₂']
      have h1 : Sum.elim (g ∘ Fin.append a₁ a₂) ![b'] ∘
          Sum.map (Fin.castAdd n₂) id = Sum.elim (g ∘ a₁) ![b'] := by
        ext (i | j)
        · exact congrArg g (Fin.append_left a₁ a₂ i)
        · rfl
      have h2 : Sum.elim (g ∘ Fin.append a₁ a₂) ![b'] ∘
          Sum.map (Fin.natAdd n₁) id = Sum.elim (g ∘ a₂) ![b'] := by
        ext (i | j)
        · exact congrArg g (Fin.append_right a₁ a₂ i)
        · rfl
      rw [h1, h2]; exact heq
    have hM_eq := (hform (t₁'.equal t₂') (Fin.append a₁ a₂)).mpr hN_eq
    simp only [Formula.realize_equal, Term.realize_relabel, t₁', t₂'] at hM_eq
    have h1 : Sum.elim (Subtype.val ∘ Fin.append a₁ a₂) ![b] ∘
        Sum.map (Fin.castAdd n₂) id = Sum.elim (Subtype.val ∘ a₁) ![b] := by
      ext (i | j)
      · exact congrArg Subtype.val (Fin.append_left a₁ a₂ i)
      · rfl
    have h2 : Sum.elim (Subtype.val ∘ Fin.append a₁ a₂) ![b] ∘
        Sum.map (Fin.natAdd n₁) id = Sum.elim (Subtype.val ∘ a₂) ![b] := by
      ext (i | j)
      · exact congrArg Subtype.val (Fin.append_right a₁ a₂ i)
      · rfl
    rw [h1, h2, ht₁, ht₂] at hM_eq
    exact Subtype.ext hM_eq
  let g' : B ↪[anPowerBotLang] N :=
    { toFun := fn
      inj' := hfn_inj
      map_fun' := fun {k} f xs ↦ by
        choose ns ts as has using fun i : Fin k ↦ hrep (xs i)
        let Ntot : ℕ := ∑ i : Fin k, ns i
        let eSum : (Σ i : Fin k, Fin (ns i)) ≃ Fin Ntot :=
          Fintype.equivFinOfCardEq (by simp [Ntot])
        let aAll : Fin Ntot → A := fun idx ↦ as (eSum.symm idx).1 (eSum.symm idx).2
        let liftTerm : ∀ i : Fin k, anPowerBotLang.Term (Fin Ntot ⊕ Fin 1) := fun i ↦
          (ts i).relabel (Sum.map (fun j ↦ eSum ⟨i, j⟩) id)
        have hvalM : (Term.func f liftTerm).realize (Sum.elim (Subtype.val ∘ aAll) ![b]) =
            (Structure.funMap f xs).val := by
          change Structure.funMap f (fun i ↦ (liftTerm i).realize _) =
            Structure.funMap f (fun i ↦ (xs i).val)
          congr 1; ext i
          rw [Term.realize_relabel, ← has i]
          congr 1; ext (j | u)
          · dsimp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, aAll]
            rw [Equiv.symm_apply_apply]
          · rfl
        rw [hfn_eq (Structure.funMap f xs) (Term.func f liftTerm) aAll hvalM]
        change Structure.funMap f (fun i ↦ (liftTerm i).realize _) =
          Structure.funMap f (fun i ↦ fn (xs i))
        congr 1; ext i
        rw [hfn_eq (xs i) (ts i) (as i) (has i), Term.realize_relabel]
        congr 1; ext (j | u)
        · dsimp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, aAll]
          rw [Equiv.symm_apply_apply]
        · rfl
      map_rel' := fun {k} R xs ↦ by
        cases R
        obtain ⟨n₀, t₀, a₀, ht₀⟩ := hrep (xs 0)
        obtain ⟨n₁, t₁, a₁, ht₁⟩ := hrep (xs 1)
        let t₀' : anPowerBotLang.Term (Fin (n₀ + n₁) ⊕ Fin 1) :=
          t₀.relabel (Sum.map (Fin.castAdd n₁) id)
        let t₁' : anPowerBotLang.Term (Fin (n₀ + n₁) ⊕ Fin 1) :=
          t₁.relabel (Sum.map (Fin.natAdd n₀) id)
        have hM_le : (anBotLeForm t₀' t₁').Realize
            (Sum.elim (Subtype.val ∘ Fin.append a₀ a₁) ![b]) ↔
            Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym xs := by
          simp only [realize_anBotLeForm, Term.realize_relabel, t₀', t₁']
          have h0 : Sum.elim (Subtype.val ∘ Fin.append a₀ a₁) ![b] ∘
              Sum.map (Fin.castAdd n₁) id = Sum.elim (Subtype.val ∘ a₀) ![b] := by
            ext (i | j)
            · exact congrArg Subtype.val (Fin.append_left a₀ a₁ i)
            · rfl
          have h1 : Sum.elim (Subtype.val ∘ Fin.append a₀ a₁) ![b] ∘
              Sum.map (Fin.natAdd n₀) id = Sum.elim (Subtype.val ∘ a₁) ![b] := by
            ext (i | j)
            · exact congrArg Subtype.val (Fin.append_right a₀ a₁ i)
            · rfl
          rw [h0, h1, ht₀, ht₁]
          change Structure.RelMap (L := anPowerBotLang)
              RealExpansionRel.leSym ![(xs 0).val, (xs 1).val] ↔
            Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym (fun i ↦ (xs i).val)
          exact iff_of_eq (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl))
        have hN_le : (anBotLeForm t₀' t₁').Realize
            (Sum.elim (g ∘ Fin.append a₀ a₁) ![b']) ↔
            Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym (fn ∘ xs) := by
          simp only [realize_anBotLeForm, Term.realize_relabel, t₀', t₁']
          have h0 : Sum.elim (g ∘ Fin.append a₀ a₁) ![b'] ∘
              Sum.map (Fin.castAdd n₁) id = Sum.elim (g ∘ a₀) ![b'] := by
            ext (i | j)
            · exact congrArg g (Fin.append_left a₀ a₁ i)
            · rfl
          have h1 : Sum.elim (g ∘ Fin.append a₀ a₁) ![b'] ∘
              Sum.map (Fin.natAdd n₀) id = Sum.elim (g ∘ a₁) ![b'] := by
            ext (i | j)
            · exact congrArg g (Fin.append_right a₀ a₁ i)
            · rfl
          rw [h0, h1, ← hfn_eq (xs 0) t₀ a₀ ht₀, ← hfn_eq (xs 1) t₁ a₁ ht₁]
          change Structure.RelMap (L := anPowerBotLang)
              RealExpansionRel.leSym ![fn (xs 0), fn (xs 1)] ↔
            Structure.RelMap (L := anPowerBotLang) RealExpansionRel.leSym (fn ∘ xs)
          exact iff_of_eq (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl))
        have hiff := hform (anBotLeForm t₀' t₁') (Fin.append a₀ a₁)
        exact hN_le.symm.trans (hiff.symm.trans hM_le) }
  refine ⟨g', fun a ↦ ?_, ?_⟩
  · exact hfn_eq ⟨a.val, Substructure.subset_closure (Or.inl a.property)⟩
      (Term.var (Sum.inl 0)) ![a] rfl
  · exact hfn_eq ⟨b, Substructure.subset_closure (Or.inr rfl)⟩
      (Term.var (Sum.inr 0)) Fin.elim0 rfl

end OMinimalSubstructure

end Real

end
