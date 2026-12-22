module

public import PaperLib.Analysis.LipschitzSelection.Defs
public import PaperLib.Analysis.LipschitzSelection.Extension

/-!
# Finite-Cardinality Lipschitz Extension Constant

This module defines the `k`-point Lipschitz extension constant `Metric.cardLipschitzExtConst`
(`e_k(M, X)`) of an extended pseudometric space `M` into a real normed additive commutative group
`X` and establishes its foundational calculus (under standard Lean axioms):

1. **Definition and order characterizations**: `Metric.cardLipschitzExtConst`,
   `Metric.cardLipschitzExtConst_def`, `Metric.cardLipschitzExtConst_lt_iff`,
   `Metric.le_cardLipschitzExtConst_iff`, `Metric.cardLipschitzExtConst_le_iff`, and
   `Metric.cardLipschitzExtConst_le_of_forall_lipschitzWith`.
2. **Monotonicity and comparison with `lipschitzExtConst`**: `Metric.cardLipschitzExtConst_mono`,
   `Metric.cardLipschitzExtConst_le_lipschitzExtConst`, and
   `Metric.cardLipschitzExtConst_eq_lipschitzExtConst_of_fintype_le`.
3. **Degenerate, McShane–Whitney, and non-degenerate bounds**:
   `Metric.cardLipschitzExtConst_subsingleton_target`,
   `Metric.cardLipschitzExtConst_eq_zero_of_le_one`, `Metric.cardLipschitzExtConst_real_le_one`,
   `Metric.one_le_cardLipschitzExtConst`, and `Metric.cardLipschitzExtConst_real_eq_one`.
4. **Kirszbraun upper bound and three-point sharpness**:
   `Metric.cardLipschitzExtConst_innerProductSpace_le_one`,
   `Metric.cardLipschitzExtConst_innerProductSpace_eq_one`, and
   `Metric.one_lt_cardLipschitzExtConst_fin_two_supNorm` showing `1 < e_3(ℓ_∞^2, ℓ_2^2)`.

## Main declarations

* `Metric.cardLipschitzExtConst`, `Metric.cardLipschitzExtConst_def`,
  `Metric.cardLipschitzExtConst_lt_iff`, `Metric.le_cardLipschitzExtConst_iff`,
  `Metric.cardLipschitzExtConst_le_iff`,
  `Metric.cardLipschitzExtConst_le_of_forall_lipschitzWith`,
  `Metric.cardLipschitzExtConst_mono`, `Metric.cardLipschitzExtConst_le_lipschitzExtConst`,
  `Metric.cardLipschitzExtConst_eq_lipschitzExtConst_of_fintype_le`.
* `Metric.cardLipschitzExtConst_subsingleton_target`,
  `Metric.cardLipschitzExtConst_eq_zero_of_le_one`, `Metric.cardLipschitzExtConst_real_le_one`,
  `Metric.one_le_cardLipschitzExtConst`, `Metric.cardLipschitzExtConst_real_eq_one`.
* `Metric.cardLipschitzExtConst_innerProductSpace_le_one`,
  `Metric.cardLipschitzExtConst_innerProductSpace_eq_one`,
  `Metric.one_lt_cardLipschitzExtConst_fin_two_supNorm`.

## References

* Konstantin Makarychev, Yury Makarychev, *A Union of Euclidean Metric Spaces is Euclidean*,
  arXiv:1602.08426 (2016) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped NNReal ENNReal

namespace Metric

/-! ### 1. Definition, order characterizations, and monotonicity -/

section DefinitionAndAPI

/-- The **finite-cardinality Lipschitz extension constant** `e_k(M, X) ∈ ℝ≥0∞` of a normed
abelian group `X` with respect to an extended pseudometric space `M`: the infimum of all `lam > 0`
such that every finite subset `S ⊆ M` of cardinality at most `k` and every map `f : S → X` with
finite `lipschitzESeminorm f < ⊤` admits a global extension `g : M → X` satisfying
`lipschitzESeminorm g ≤ lam * lipschitzESeminorm f`. -/
noncomputable def cardLipschitzExtConst (k : ℕ) (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam)
    (_ : ∀ (S : Set M), S.Finite → S.ncard ≤ k → ∀ (f : S → X),
      lipschitzESeminorm f < ⊤ →
      ∃ g : M → X, (∀ x : S, g x.val = f x) ∧
        lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f), (lam : ℝ≥0∞)

/-- Definitional expansion of `Metric.cardLipschitzExtConst`. -/
theorem cardLipschitzExtConst_def (k : ℕ) (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] :
    cardLipschitzExtConst k M X =
      ⨅ (lam : ℝ≥0) (_ : 0 < lam)
        (_ : ∀ (S : Set M), S.Finite → S.ncard ≤ k → ∀ (f : S → X),
          lipschitzESeminorm f < ⊤ →
          ∃ g : M → X, (∀ x : S, g x.val = f x) ∧
            lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f), (lam : ℝ≥0∞) := by rfl

private lemma exists_edist_ne_top_iff {M : Type*} [PseudoEMetricSpace M] {S : Set M}
    {x y : M} (hxy : edist x y ≠ ⊤) :
    (∃ s : S, edist x s.val ≠ ⊤) ↔ (∃ s : S, edist y s.val ≠ ⊤) :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s, ((edist_triangle y x s.val).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(edist_comm y x ▸ hxy).lt_top, hs.lt_top⟩)).ne⟩,
   fun ⟨s, hs⟩ ↦ ⟨s, ((edist_triangle x y s.val).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hxy.lt_top, hs.lt_top⟩)).ne⟩⟩

private lemma exists_zero_lipschitzESeminorm_ext {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] {S : Set M} {f : S → X} (hf : lipschitzESeminorm f = 0) :
    ∃ g : M → X, (∀ x : S, g x.val = f x) ∧ lipschitzESeminorm g = 0 := by
  classical
  have hfin : ∀ x y : S, edist x y ≠ ⊤ → f x = f y := fun x y hxy ↦ by
    have hle := edist_le_lipschitzESeminorm_mul_edist (hf ▸ ENNReal.zero_ne_top) hxy
    rw [hf, zero_mul] at hle
    exact edist_eq_zero.mp (le_antisymm hle zero_le)
  let g : M → X := fun x ↦ if h : ∃ s : S, edist x s.val ≠ ⊤ then f h.choose else 0
  have hg_ext : ∀ x : S, g x.val = f x := fun x ↦ by
    have hx : ∃ s : S, edist x.val s.val ≠ ⊤ := ⟨x, by simp⟩
    dsimp only [g]; split_ifs
    exact hfin hx.choose x (by simpa [Subtype.edist_eq, edist_comm] using hx.choose_spec)
  have hg_lip : ∀ L : ℝ≥0, 0 < L → LipschitzWith L g := fun L hL x y ↦ by
    rcases eq_or_ne (edist x y) ⊤ with htop | hxy
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hL.ne')]; exact le_top
    · have heq : g x = g y := by
        by_cases hx : ∃ s : S, edist x s.val ≠ ⊤
        · have hy : ∃ s : S, edist y s.val ≠ ⊤ := (exists_edist_ne_top_iff hxy).mp hx
          dsimp only [g]; split_ifs
          refine hfin hx.choose hy.choose ?_
          have h1 : edist hx.choose.val x ≠ ⊤ := by rw [edist_comm]; exact hx.choose_spec
          have h2 : edist x hy.choose.val ≠ ⊤ := ((edist_triangle x y hy.choose.val).trans_lt
            (ENNReal.add_lt_top.mpr ⟨hxy.lt_top, hy.choose_spec.lt_top⟩)).ne
          exact ((edist_triangle hx.choose.val x hy.choose.val).trans_lt
            (ENNReal.add_lt_top.mpr ⟨h1.lt_top, h2.lt_top⟩)).ne
        · have hy : ¬ ∃ s : S, edist y s.val ≠ ⊤ := fun h ↦ hx ((exists_edist_ne_top_iff hxy).mpr h)
          dsimp only [g]; split_ifs; rfl
      rw [heq, edist_self]; exact zero_le
  refine ⟨g, hg_ext, nonpos_iff_eq_zero.mp ?_⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  exact lipschitzESeminorm_le_of_lipschitzWith (hg_lip ε hε)

variable {k : ℕ} {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]

/-- Strict upper-bound characterization of `Metric.cardLipschitzExtConst`. -/
theorem cardLipschitzExtConst_lt_iff {c : ℝ≥0∞} :
    cardLipschitzExtConst k M X < c ↔
      ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) < c ∧
        ∀ (S : Set M), S.Finite → S.ncard ≤ k → ∀ (f : S → X),
          lipschitzESeminorm f < ⊤ →
          ∃ g : M → X, (∀ x : S, g x.val = f x) ∧
            lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f := by
  rw [cardLipschitzExtConst_def]; simp only [iInf_lt_iff]
  exact ⟨fun ⟨lam, hpos, hext, hlt⟩ ↦ ⟨lam, hpos, hlt, hext⟩,
    fun ⟨lam, hpos, hlt, hext⟩ ↦ ⟨lam, hpos, hext, hlt⟩⟩

/-- Lower-bound characterization of `Metric.cardLipschitzExtConst`. -/
theorem le_cardLipschitzExtConst_iff {c : ℝ≥0∞} :
    c ≤ cardLipschitzExtConst k M X ↔
      ∀ lam : ℝ≥0, 0 < lam →
        (∀ (S : Set M), S.Finite → S.ncard ≤ k → ∀ (f : S → X),
          lipschitzESeminorm f < ⊤ →
          ∃ g : M → X, (∀ x : S, g x.val = f x) ∧
            lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f) →
        c ≤ (lam : ℝ≥0∞) := by
  rw [cardLipschitzExtConst_def]; simp only [le_iInf_iff]

/-- Upper-bound characterization of `Metric.cardLipschitzExtConst`. -/
theorem cardLipschitzExtConst_le_iff {c : ℝ≥0∞} :
    cardLipschitzExtConst k M X ≤ c ↔
      ∀ ε : ℝ≥0, 0 < ε → c ≠ ⊤ →
        ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) ≤ c + ε ∧
          ∀ (S : Set M), S.Finite → S.ncard ≤ k → ∀ (f : S → X),
            lipschitzESeminorm f < ⊤ →
            ∃ g : M → X, (∀ x : S, g x.val = f x) ∧
              lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f := by
  refine ⟨fun h ε hε hc ↦ ?_, fun h ↦ ENNReal.le_of_forall_pos_le_add fun ε hε hc ↦ ?_⟩
  · obtain ⟨lam, hpos, hlam_lt, hext⟩ := cardLipschitzExtConst_lt_iff.mp
      (h.trans_lt (ENNReal.lt_add_right hc (ENNReal.coe_ne_zero.mpr hε.ne')))
    exact ⟨lam, hpos, hlam_lt.le, hext⟩
  · obtain ⟨lam, hpos, hlam_le, hext⟩ := h ε hε hc.ne
    exact (iInf₂_le_of_le lam hpos (iInf_le _ hext)).trans hlam_le

/-- Direct upper bound on `Metric.cardLipschitzExtConst` from a finite-subset `LipschitzWith`
extension property. -/
theorem cardLipschitzExtConst_le_of_forall_lipschitzWith {lam : ℝ≥0} (hlam : 0 < lam)
    (hext : ∀ (S : Set M), S.Finite → S.ncard ≤ k → ∀ (c : ℝ≥0) (f : S → X),
      LipschitzWith c f →
      ∃ g : M → X, (∀ x : S, g x.val = f x) ∧ LipschitzWith (lam * c) g) :
    cardLipschitzExtConst k M X ≤ (lam : ℝ≥0∞) := by
  rw [cardLipschitzExtConst_def]
  refine iInf₂_le_of_le lam hlam (iInf_le _ fun S hSfin hScard f hf ↦ ?_)
  rcases eq_or_ne (lipschitzESeminorm f) 0 with h0 | hne0
  · obtain ⟨g, hg_ext, hg_zero⟩ := exists_zero_lipschitzESeminorm_ext h0
    exact ⟨g, hg_ext, by simp [h0, hg_zero]⟩
  · lift lipschitzESeminorm f to ℝ≥0 using hf.ne with c hc
    have hc_pos : 0 < c := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr (hc ▸ hne0))
    obtain ⟨g, hg_ext, hg_lip⟩ :=
      hext S hSfin hScard c f (lipschitzWith_of_lipschitzESeminorm_le hc_pos hc.symm.le)
    exact ⟨g, hg_ext, (lipschitzESeminorm_le_of_lipschitzWith hg_lip).trans_eq
      (by rw [ENNReal.coe_mul, hc])⟩

/-- Monotonicity of `Metric.cardLipschitzExtConst` in the cardinality bound `k`. -/
theorem cardLipschitzExtConst_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cardLipschitzExtConst k₁ M X ≤ cardLipschitzExtConst k₂ M X := by
  rw [le_cardLipschitzExtConst_iff]
  intro lam hlam hext
  rw [cardLipschitzExtConst_def]
  exact iInf₂_le_of_le lam hlam (iInf_le _ (fun S hSfin hScard ↦ hext S hSfin (hScard.trans hk)))

/-- For every cardinality bound `k`, `cardLipschitzExtConst k M X ≤ lipschitzExtConst M X`. -/
theorem cardLipschitzExtConst_le_lipschitzExtConst :
    cardLipschitzExtConst k M X ≤ lipschitzExtConst M X := by
  rw [le_lipschitzExtConst_iff]
  intro lam hlam hext
  rw [cardLipschitzExtConst_def]
  exact iInf₂_le_of_le lam hlam (iInf_le _ (fun S _ _ ↦ hext S))

/-- When `M` is finite of cardinality at most `k`, `cardLipschitzExtConst k M X` coincides with
`lipschitzExtConst M X`. -/
theorem cardLipschitzExtConst_eq_lipschitzExtConst_of_fintype_le [Fintype M]
    (hk : Fintype.card M ≤ k) :
    cardLipschitzExtConst k M X = lipschitzExtConst M X := by
  refine le_antisymm cardLipschitzExtConst_le_lipschitzExtConst ?_
  rw [le_cardLipschitzExtConst_iff]
  intro lam hlam hext
  rw [lipschitzExtConst_def]
  refine iInf₂_le_of_le lam hlam (iInf_le _ fun S ↦ ?_)
  exact hext S (Set.toFinite S) ((Set.ncard_le_ncard (Set.subset_univ S)
    (Set.toFinite Set.univ)).trans (by simpa [Set.ncard_univ] using hk))

end DefinitionAndAPI

/-! ### 2. Degenerate cases and non-degenerate lower bounds -/

section DegenerateAndLowerBounds

variable {k : ℕ} {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]

private lemma le_of_mul_le_mul_right_ennreal {a b : ℝ≥0∞} {c : ℝ≥0} (hc : 0 < c)
    (h : a * (c : ℝ≥0∞) ≤ b * (c : ℝ≥0∞)) : a ≤ b := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hcT : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  calc
    a = a * (c : ℝ≥0∞) / (c : ℝ≥0∞) := (ENNReal.mul_div_cancel_right hc0 hcT).symm
    _ ≤ b * (c : ℝ≥0∞) / (c : ℝ≥0∞) := ENNReal.div_le_div_right h (c : ℝ≥0∞)
    _ = b := ENNReal.mul_div_cancel_right hc0 hcT

/-- Every subsingleton target space `{0}` has `cardLipschitzExtConst k M X = 0`. -/
@[simp, grind =]
theorem cardLipschitzExtConst_subsingleton_target [Subsingleton X] :
    cardLipschitzExtConst k M X = 0 :=
  nonpos_iff_eq_zero.mp
    (cardLipschitzExtConst_le_lipschitzExtConst.trans lipschitzExtConst_subsingleton_target.le)

/-- For `k ≤ 1`, every subset of cardinality at most `1` supports only constant maps, so
`cardLipschitzExtConst k M X = 0`. -/
theorem cardLipschitzExtConst_eq_zero_of_le_one (hk : k ≤ 1) :
    cardLipschitzExtConst k M X = 0 := by
  classical
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  refine cardLipschitzExtConst_le_of_forall_lipschitzWith hε fun S hSfin hScard c f _ ↦ ?_
  have hsub : S.Subsingleton := (Set.ncard_le_one hSfin).mp (hScard.trans hk)
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨s₀, hs₀⟩
  · exact ⟨fun _ ↦ 0, fun x ↦ x.property.elim, fun _ _ ↦ by simp⟩
  · exact ⟨fun _ ↦ f ⟨s₀, hs₀⟩, fun x ↦ congrArg f (Subtype.ext (hsub x.property hs₀)).symm,
      fun _ _ ↦ by simp⟩

/-- McShane–Whitney upper bound `cardLipschitzExtConst k M ℝ ≤ 1`. -/
theorem cardLipschitzExtConst_real_le_one : cardLipschitzExtConst k M ℝ ≤ 1 :=
  cardLipschitzExtConst_le_lipschitzExtConst.trans lipschitzExtConst_real_le_one

/-- Non-degenerate lower bound: whenever `2 ≤ k`, `X` is nontrivial, and `M` has two points at
strictly positive finite extended distance, `1 ≤ cardLipschitzExtConst k M X`. -/
theorem one_le_cardLipschitzExtConst (hk : 2 ≤ k) [Nontrivial X]
    (hM : ∃ x y : M, 0 < edist x y ∧ edist x y < ⊤) :
    1 ≤ cardLipschitzExtConst k M X := by
  classical
  obtain ⟨x₀, y₀, hpos, hlt⟩ := hM
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hxy_ne : x₀ ≠ y₀ := fun h ↦ by simp [h] at hpos
  let S : Set M := {x₀, y₀}
  let f : S → X := fun z ↦ if z.val = x₀ then 0 else v
  lift edist x₀ y₀ to ℝ≥0 using hlt.ne with d hd
  have hd_pos : 0 < d := ENNReal.coe_pos.mp (hd ▸ hpos)
  have hv_pos : 0 < ‖v‖₊ := nnNorm_pos.mpr hv
  let K : ℝ≥0 := ‖v‖₊ / d
  have hK_pos : 0 < K := div_pos hv_pos hd_pos
  have hKd : (K : ℝ≥0∞) * (d : ℝ≥0∞) = (‖v‖₊ : ℝ≥0∞) := by
    norm_cast; exact div_mul_cancel₀ _ hd_pos.ne'
  have hf_lip : LipschitzWith K f := fun a b ↦ by
    rcases a.property with ha | ha <;> rcases b.property with hb | hb
    · simp [f, ha, hb]
    · rw [Set.mem_singleton_iff] at hb
      simp only [f, ha, hb, ↓reduceIte, hxy_ne.symm, edist_zero_left, Subtype.edist_eq, ← hd,
        hKd, le_refl]
    · rw [Set.mem_singleton_iff] at ha
      simp only [f, ha, hb, ↓reduceIte, hxy_ne.symm, edist_zero_right, eNorm_eq_nnNorm,
        Subtype.edist_eq, edist_comm y₀ x₀, ← hd, hKd, le_refl]
    · rw [Set.mem_singleton_iff] at ha hb
      simp only [f, ha, hb, ↓reduceIte, hxy_ne.symm, edist_self, zero_le]
  have hf_le : lipschitzESeminorm f ≤ K := lipschitzESeminorm_le_of_lipschitzWith hf_lip
  have hScard : S.ncard ≤ k := ((Set.ncard_insert_le x₀ {y₀}).trans (by simp)).trans hk
  let sx : S := ⟨x₀, Set.mem_insert x₀ {y₀}⟩
  let sy : S := ⟨y₀, Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀)⟩
  have hfin_xy : edist sx sy ≠ ⊤ := by rw [Subtype.edist_eq, ← hd]; exact ENNReal.coe_ne_top
  have hfx : f sx = 0 := by simp [f, sx]
  have hfy : f sy = v := by simp [f, sy, hxy_ne.symm]
  have hf_ge : (K : ℝ≥0∞) ≤ lipschitzESeminorm f := by
    have hpt :=
      edist_le_lipschitzESeminorm_mul_edist (hf_le.trans_lt ENNReal.coe_lt_top).ne hfin_xy
    rw [hfx, hfy, edist_zero_left, Subtype.edist_eq, ← hd, ← hKd] at hpt
    exact le_of_mul_le_mul_right_ennreal hd_pos hpt
  have hf_eq : lipschitzESeminorm f = K := le_antisymm hf_le hf_ge
  rw [le_cardLipschitzExtConst_iff]
  intro lam _ hext
  obtain ⟨g, hg_ext, hg_le⟩ := hext S (Set.toFinite S) hScard f (hf_eq ▸ ENNReal.coe_lt_top)
  have hg_fin : lipschitzESeminorm g ≠ ⊤ := ne_top_of_le_ne_top
    (hf_eq ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hg_le
  have hres : (K : ℝ≥0∞) ≤ lipschitzESeminorm g := by
    have hpt := edist_le_lipschitzESeminorm_mul_edist hg_fin
      (by simpa [Subtype.edist_eq] using hfin_xy)
    rw [hg_ext sx, hg_ext sy, hfx, hfy, edist_zero_left, ← hd, ← hKd] at hpt
    exact le_of_mul_le_mul_right_ennreal hd_pos hpt
  exact le_of_mul_le_mul_right_ennreal hK_pos
    (by rw [one_mul]; exact hres.trans (hf_eq ▸ hg_le))

/-- Exact evaluation `cardLipschitzExtConst k M ℝ = 1` when `2 ≤ k` and `M` has two points at
strictly positive finite extended distance. -/
theorem cardLipschitzExtConst_real_eq_one (hk : 2 ≤ k)
    (hM : ∃ x y : M, 0 < edist x y ∧ edist x y < ⊤) :
    cardLipschitzExtConst k M ℝ = 1 :=
  le_antisymm cardLipschitzExtConst_real_le_one (one_le_cardLipschitzExtConst hk hM)

end DegenerateAndLowerBounds

/-! ### 3. Kirszbraun upper bound and three-point sharpness -/

section KirszbraunAndSharpness

/-- Kirszbraun upper bound `cardLipschitzExtConst k E X ≤ 1` for any real inner product space `E`
and any real Hilbert space `X`. -/
theorem cardLipschitzExtConst_innerProductSpace_le_one {k : ℕ} {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    cardLipschitzExtConst k E X ≤ 1 :=
  cardLipschitzExtConst_le_lipschitzExtConst.trans lipschitzExtConst_innerProductSpace_le_one

/-- Exact Kirszbraun evaluation `cardLipschitzExtConst k E X = 1` when `2 ≤ k` and both `E` and
the real Hilbert space `X` are nontrivial. -/
theorem cardLipschitzExtConst_innerProductSpace_eq_one {k : ℕ} {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    (hk : 2 ≤ k) :
    cardLipschitzExtConst k E X = 1 := by
  refine le_antisymm cardLipschitzExtConst_innerProductSpace_le_one ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  exact one_le_cardLipschitzExtConst hk ⟨x, y, edist_pos.mpr hxy, edist_lt_top x y⟩

/-- Strict lower bound `1 < cardLipschitzExtConst 3 (Fin 2 → ℝ) (EuclideanSpace ℝ (Fin 2))` via
an isometric embedding of three equilateral points in `Fin 2 → ℝ` into `EuclideanSpace ℝ (Fin 2)`
whose `1`-Lipschitz extension to `0` fails by at least `2 / √3 > 1`. -/
theorem one_lt_cardLipschitzExtConst_fin_two_supNorm :
    1 < cardLipschitzExtConst 3 (Fin 2 → ℝ) (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let r : ℝ := √3
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_lt_two : r < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let x₀ : Fin 2 → ℝ := ![-r, -r]
  let x₁ : Fin 2 → ℝ := ![r, -r]
  let x₂ : Fin 2 → ℝ := ![0, r]
  let y₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
  let y₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, r]
  let y₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, -r]
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by have := congr_fun h 0; simp [x₀, x₁] at this; linarith
  have hx₀₂ : x₀ ≠ x₂ := fun h ↦ by have := congr_fun h 0; simp [x₀, x₂] at this; linarith
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by have := congr_fun h 0; simp [x₁, x₂] at this; linarith
  have hnorm_fin2 : ∀ a b : ℝ, ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := fun a b ↦
    le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).mpr
        fun i ↦ by fin_cases i <;> simp)
      (max_le (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0)
        (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1))
  have hdist_x : dist x₀ x₁ = 2 * r ∧ dist x₀ x₂ = 2 * r ∧ dist x₁ x₂ = 2 * r := by
    refine ⟨?_, ?_, ?_⟩
    · have : x₀ - x₁ = ![-(2 * r), 0] := by ext i; fin_cases i <;> simp [x₀, x₁]; ring
      rw [dist_eq_norm, this, hnorm_fin2, abs_zero, abs_neg, abs_of_pos (by linarith),
        max_eq_left (by linarith)]
    · have : x₀ - x₂ = ![-r, -(2 * r)] := by ext i; fin_cases i <;> simp [x₀, x₂]; ring
      rw [dist_eq_norm, this, hnorm_fin2, abs_neg, abs_neg, abs_of_pos hr_pos,
        abs_of_pos (by linarith), max_eq_right (by linarith)]
    · have : x₁ - x₂ = ![r, -(2 * r)] := by ext i; fin_cases i <;> simp [x₁, x₂]; ring
      rw [dist_eq_norm, this, hnorm_fin2, abs_neg, abs_of_pos hr_pos,
        abs_of_pos (by linarith), max_eq_right (by linarith)]
  have hsq : ∀ a b : EuclideanSpace ℝ (Fin 2),
      dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := fun a b ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hy_eq : ∀ a b : EuclideanSpace ℝ (Fin 2),
      dist a b ^ 2 = (2 * r) ^ 2 → dist a b = 2 * r := fun a b h ↦
    (sq_eq_sq₀ dist_nonneg (by linarith)).mp h
  have hdist_y : dist y₀ y₁ = 2 * r ∧ dist y₀ y₂ = 2 * r ∧ dist y₁ y₂ = 2 * r := by
    refine ⟨hy_eq y₀ y₁ ?_, hy_eq y₀ y₂ ?_, hy_eq y₁ y₂ ?_⟩ <;>
      · rw [hsq]; simp only [y₀, y₁, y₂, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; linarith [hr_sq]
  let S : Set (Fin 2 → ℝ) := {x₀, x₁, x₂}
  let f : S → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if x.val = x₀ then y₀ else if x.val = x₁ then y₁ else y₂
  have hf_lip : LipschitzWith 1 f := fun a b ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg, Subtype.dist_eq]
    have ha' := a.property
    have hb' := b.property
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
    rcases ha' with ha | ha | ha <;> rcases hb' with hb | hb | hb <;>
      simp only [f, ha, hb, ↓reduceIte, hx₀₁.symm, hx₀₂.symm, hx₁₂.symm, dist_self, le_refl]
    · rw [hdist_y.1, hdist_x.1]
    · rw [hdist_y.2.1, hdist_x.2.1]
    · rw [dist_comm, hdist_y.1, dist_comm, hdist_x.1]
    · rw [hdist_y.2.2, hdist_x.2.2]
    · rw [dist_comm, hdist_y.2.1, dist_comm, hdist_x.2.1]
    · rw [dist_comm, hdist_y.2.2, dist_comm, hdist_x.2.2]
  have hf_sem : lipschitzESeminorm f ≤ 1 := lipschitzESeminorm_le_of_lipschitzWith hf_lip
  have hScard : S.ncard ≤ 3 :=
    (Set.ncard_insert_le x₀ {x₁, x₂}).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le x₁ {x₂}).trans (by simp)))
  have hdx₀ : dist (0 : Fin 2 → ℝ) x₀ = r := by
    rw [dist_zero_left, hnorm_fin2, abs_neg, abs_of_pos hr_pos, max_self]
  have hdx₁ : dist (0 : Fin 2 → ℝ) x₁ = r := by
    rw [dist_zero_left, hnorm_fin2, abs_neg, abs_of_pos hr_pos, max_self]
  have hdx₂ : dist (0 : Fin 2 → ℝ) x₂ = r := by
    rw [dist_zero_left, hnorm_fin2, abs_zero, abs_of_pos hr_pos, max_eq_right hr_pos.le]
  have hlb : ENNReal.ofReal (2 / r) ≤
      cardLipschitzExtConst 3 (Fin 2 → ℝ) (EuclideanSpace ℝ (Fin 2)) := by
    rw [le_cardLipschitzExtConst_iff]
    intro lam hlam hext
    obtain ⟨g, hg_ext, hg_le⟩ :=
      hext S (Set.toFinite S) hScard f (hf_sem.trans_lt ENNReal.one_lt_top)
    have hg_lip : LipschitzWith lam g := lipschitzWith_of_lipschitzESeminorm_le hlam
      (hg_le.trans (by simpa using mul_le_mul_right hf_sem (lam : ℝ≥0∞)))
    let z : EuclideanSpace ℝ (Fin 2) := g 0
    have hg₀ : g x₀ = y₀ := by simpa [f] using hg_ext ⟨x₀, by simp [S]⟩
    have hg₁ : g x₁ = y₁ := by simpa [f, hx₀₁.symm] using hg_ext ⟨x₁, by simp [S]⟩
    have hg₂ : g x₂ = y₂ := by simpa [f, hx₀₂.symm, hx₁₂.symm] using hg_ext ⟨x₂, by simp [S]⟩
    have hz₀ : dist z y₀ ≤ (lam : ℝ) * r := by simpa [z, hg₀, hdx₀] using hg_lip.dist_le_mul 0 x₀
    have hz₁ : dist z y₁ ≤ (lam : ℝ) * r := by simpa [z, hg₁, hdx₁] using hg_lip.dist_le_mul 0 x₁
    have hz₂ : dist z y₂ ≤ (lam : ℝ) * r := by simpa [z, hg₂, hdx₂] using hg_lip.dist_le_mul 0 x₂
    have hsum_sq : dist z y₀ ^ 2 + dist z y₁ ^ 2 + dist z y₂ ^ 2 =
        3 * (z 0 ^ 2 + z 1 ^ 2) + 12 := by
      rw [hsq z y₀, hsq z y₁, hsq z y₂]
      simp only [y₀, y₁, y₂, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf; rw [hr_sq]; ring
    have hsq_le : ∀ w, dist z w ≤ (lam : ℝ) * r → dist z w ^ 2 ≤ 3 * (lam : ℝ) ^ 2 :=
      fun w hw ↦ by
        have h1 : dist z w ^ 2 ≤ ((lam : ℝ) * r) ^ 2 := pow_le_pow_left₀ dist_nonneg hw 2
        linarith [show ((lam : ℝ) * r) ^ 2 = 3 * (lam : ℝ) ^ 2 by rw [mul_pow, hr_sq]; ring]
    have h12 : (4 : ℝ) ≤ 3 * (lam : ℝ) ^ 2 := by
      linarith [hsum_sq, hsq_le y₀ hz₀, hsq_le y₁ hz₁, hsq_le y₂ hz₂,
        sq_nonneg (z 0), sq_nonneg (z 1)]
    have hlam_ge : 2 / r ≤ (lam : ℝ) := by
      rw [div_le_iff₀ hr_pos, mul_comm (lam : ℝ) r]
      refine (sq_le_sq₀ zero_le_two (mul_nonneg hr_pos.le (NNReal.coe_nonneg lam))).mp ?_
      linarith [show (r * (lam : ℝ)) ^ 2 = 3 * (lam : ℝ) ^ 2 by rw [mul_pow, hr_sq]]
    exact (ENNReal.ofReal_le_ofReal hlam_ge).trans_eq ENNReal.ofReal_coe_nnreal
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal (2 / r) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact (one_lt_div hr_pos).mpr hr_lt_two
  exact h1_lt.trans_le hlb

end KirszbraunAndSharpness

end Metric
