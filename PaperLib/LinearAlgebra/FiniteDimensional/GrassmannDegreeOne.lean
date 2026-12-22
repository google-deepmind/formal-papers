module

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannDuality

import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannBooleanBase
import PaperLib.LinearAlgebra.FiniteDimensional.Hsieh
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Classification of Degree-1 Boolean Functions on the Binary Grassmann Scheme

This module proves the Filmus–Ihringer (2019) classification of $\{0, 1\}$-valued functions in the
degree-$1$ inclusion subspace `GrassmannScheme.inclSubspace ℓ 1` over $\mathbb{F}_2$
(`GrassmannScheme.boolean_degree_one_classification`), building on the $(\ell, \dim V) = (2, 4)$
base case established in `PaperLib.LinearAlgebra.FiniteDimensional.GrassmannBooleanBase`:

- For all $\ell \ge 2$ and $\ell + 2 \le \dim_{\mathbb{F}_2} V$, every $\{0, 1\}$-valued function
  $f \in \mathrm{inclSubspace}\,\ell\,1$ coincides, up to Boolean complementation
  $f \mapsto \mathbf{1} - f$, with $0$, a point indicator $\mathbf{1}_{x \in A}$, a hyperplane
  indicator $\mathbf{1}_{A \le W}$, or a disjoint sum $\mathbf{1}_{x \in A} + \mathbf{1}_{A \le W}$
  with $x \notin W$.
- The induction on $\dim_{\mathbb{F}_2} V \ge 4$ splits between the codimension-two boundary
  $\ell + 2 = \dim V$ (transported via `GrassmannScheme.dualSpaceMap` to $\ell' = 2$) and the
  hyperplane-restriction regime $\ell + 3 \le \dim V$ (reconstructed via
  `GrassmannScheme.inclOpAdj_one_injective` and the pairwise distinctness of the eight canonical
  line-weight values).

## Main declarations

- `GrassmannScheme.boolean_degree_one_classification`

## References

* Yuval Filmus, Anqi Li, Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme*,
  arXiv:2608.11320 (2026) (source licensed under CC BY 4.0).
-/

open scoped Finset

namespace GrassmannScheme

/-! ### 1. Local binary geometry and arithmetic helpers -/

section LocalHelpers

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [left; right] <;> rfl

private lemma mem_span_singleton_zmod_two {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (x y : U) : y ∈ (ZMod 2 ∙ x) ↔ y = 0 ∨ y = x := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc; exact Or.inl hc.symm
    · rw [one_smul] at hc; exact Or.inr hc.symm
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private lemma zmod_two_add_self {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] (y : U) :
    y + y = 0 := by
  rw [← one_smul (ZMod 2) y, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

private lemma add_ne_zero_of_ne {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] {x y : U}
    (hxy : x ≠ y) : x + y ≠ 0 := by
  intro h
  apply hxy
  calc x = x + (y + y) := by rw [zmod_two_add_self, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [h, zero_add]

private noncomputable def lineOf {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (x : U) (hx : x ≠ 0) : Grassmannian (ZMod 2) 1 U :=
  ⟨ZMod 2 ∙ x, Module.Finite.of_finite, finrank_span_singleton hx⟩

@[simp]
private lemma lineOf_submodule {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (x : U) (hx : x ≠ 0) : (lineOf x hx).submodule = ZMod 2 ∙ x :=
  rfl

private lemma exists_nonzero_rep_line {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Finite U] (L : Grassmannian (ZMod 2) 1 U) :
    ∃ (x : U) (hx : x ≠ 0), L = lineOf x hx := by
  obtain ⟨x, hxL, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (L.submodule_ne_bot_of_one_le le_rfl)
  refine ⟨x, hx0, Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
    (by rw [finrank_span_singleton hx0, L.finrank_submodule])).symm⟩

private lemma natCast_qBinom (q n r : ℕ) :
    ((qBinom q n r : ℕ) : ℝ) = qBinom (q : ℝ) n r :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n r

end LocalHelpers

/-! ### 2. Inductive step and general Filmus–Ihringer classification -/

section InductiveClassification

private lemma weight_constants_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let a : ℝ := (qBinom 2 ℓ 1 : ℝ)⁻¹
    let b : ℝ := (2 : ℝ)⁻¹ ^ (ℓ - 1)
    0 < a ∧ a < b ∧ b ≤ 1 / 2 := by
  intro a b
  set k : ℝ := (2 : ℝ) ^ (ℓ - 1)
  have hk2 : (2 : ℝ) ≤ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (ℓ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb_eq : b = k⁻¹ := by
    dsimp [b, k]
    rw [inv_pow]
  have hq_nat : qBinom 2 ℓ 1 = 2 ^ ℓ - 1 := by
    have h := qBinom_one_right_mul_sub_one 2 ℓ
    simpa using h
  have hq_pow : (2 : ℝ) ^ ℓ = 2 * k := by
    dsimp [k]
    rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega]
  have hq_real : (qBinom (2 : ℝ) ℓ 1 : ℝ) = 2 * k - 1 := by
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by decide)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← natCast_qBinom, hq_nat, Nat.cast_sub h1,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hq_pow]
  have ha_eq : a = (2 * k - 1)⁻¹ := by
    dsimp [a]
    rw [hq_real]
  have ha_pos : 0 < a := by
    rw [ha_eq]
    exact inv_pos.mpr (by linarith)
  have ha_lt_b : a < b := by
    rw [ha_eq, hb_eq]
    exact (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)
  have hb_le : b ≤ 1 / 2 := by
    rw [hb_eq, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hk2
  exact ⟨ha_pos, ha_lt_b, hb_le⟩

private lemma exists_hyperplane_superset {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {S : Submodule (ZMod 2) V}
    (hS : Module.finrank (ZMod 2) S + 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ H : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V ∧ S ≤ H := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  have hadd := Submodule.finrank_add_eq_of_isCompl hC
  obtain ⟨C', hC'le, hC'dim⟩ :=
    Submodule.exists_le_and_finrank_eq C (h := Module.finrank (ZMod 2) C - 1) (Nat.sub_le _ _)
  refine ⟨S ⊔ C', ?_, le_sup_left⟩
  have hdisj : S ⊓ C' = ⊥ := le_bot_iff.mp (hC.inf_eq_bot ▸ inf_le_inf_left S hC'le)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S C'
  rw [hdisj, finrank_bot, add_zero, hC'dim] at hmod
  omega

private lemma finrank_span_singleton_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x : V) : Module.finrank (ZMod 2) (ZMod 2 ∙ x) ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; rw [Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
  · rw [finrank_span_singleton hx]

private lemma finrank_span_pair_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x y : V) :
    Module.finrank (ZMod 2) ↥((ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y)) ≤ 2 := by
  have hx := finrank_span_singleton_le_one x
  have hy := finrank_span_singleton_le_one y
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (ZMod 2 ∙ x) (ZMod 2 ∙ y)
  omega

private lemma finrank_span_triple_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (u v z : V) :
    Module.finrank (ZMod 2) ↥(((ZMod 2 ∙ u) ⊔ (ZMod 2 ∙ v)) ⊔ (ZMod 2 ∙ z)) ≤ 3 := by
  have huv := finrank_span_pair_le u v
  have hz := finrank_span_singleton_le_one z
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq ((ZMod 2 ∙ u) ⊔ (ZMod 2 ∙ v)) (ZMod 2 ∙ z)
  omega

private lemma exists_hyperplane_mem_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hV : 3 ≤ Module.finrank (ZMod 2) V) (x y : V) :
    ∃ H : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V ∧ x ∈ H ∧ y ∈ H := by
  have hle : Module.finrank (ZMod 2) ↥((ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y)) + 1 ≤
      Module.finrank (ZMod 2) V := by
    have := finrank_span_pair_le x y
    omega
  obtain ⟨H, hH_dim, hSH⟩ := exists_hyperplane_superset hle
  exact ⟨H, hH_dim, hSH (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)),
    hSH (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))⟩

private lemma exists_hyperplane_mem_three {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hV : 4 ≤ Module.finrank (ZMod 2) V) (u v z : V) :
    ∃ H : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V ∧ u ∈ H ∧ v ∈ H ∧ z ∈ H := by
  have hle : Module.finrank (ZMod 2) ↥(((ZMod 2 ∙ u) ⊔ (ZMod 2 ∙ v)) ⊔ (ZMod 2 ∙ z)) + 1 ≤
      Module.finrank (ZMod 2) V := by
    have := finrank_span_triple_le u v z
    omega
  obtain ⟨H, hH_dim, hSH⟩ := exists_hyperplane_superset hle
  exact ⟨H, hH_dim,
    hSH (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u))),
    hSH (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))),
    hSH (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))⟩

private lemma lineOf_map_subtype {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {H : Submodule (ZMod 2) V} {x : H} (hx : x ≠ 0) :
    (lineOf x hx).map H.subtype H.injective_subtype =
      lineOf (x : V) (fun h ↦ hx (Subtype.ext h)) := by
  apply Grassmannian.ext
  rw [Grassmannian.map_submodule, lineOf_submodule, lineOf_submodule,
    Submodule.map_span, Set.image_singleton]
  rfl

private lemma lineOf_le_iff {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    {x : U} (hx : x ≠ 0) (W : Submodule (ZMod 2) U) :
    (lineOf x hx).submodule ≤ W ↔ x ∈ W := by
  rw [lineOf_submodule]
  exact Submodule.span_singleton_le_iff_mem x W

private lemma inclOpAdj_restrict_hyperplane {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {H : Submodule (ZMod 2) V} [Fintype ↥H] {ℓ : ℕ}
    (w : Grassmannian (ZMod 2) 1 V → ℝ) :
    inclOpAdj (F := ZMod 2) (V := ↥H) 1 ℓ
        (WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
          w (L'.map H.subtype H.injective_subtype)) =
      WithLp.toLp 2 fun A' : Grassmannian (ZMod 2) ℓ ↥H ↦
        inclOpAdj (F := ZMod 2) (V := V) 1 ℓ (WithLp.toLp 2 w)
          (A'.map H.subtype H.injective_subtype) := by
  classical
  ext A'
  rw [inclOpAdj_apply_filter, PiLp.toLp_apply, inclOpAdj_apply_filter]
  refine Finset.sum_bij (fun L' _ ↦ L'.map H.subtype H.injective_subtype)
    (fun L' hL' ↦ ?_)
    (fun _ _ _ _ h ↦ Grassmannian.map_injective H.subtype H.injective_subtype h)
    (fun L hL ↦ ?_)
    (fun L' _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL' ⊢
    rw [Grassmannian.map_submodule, Grassmannian.map_submodule]
    exact Submodule.map_mono hL'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    obtain ⟨x, hxL, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (L.submodule_ne_bot_of_one_le le_rfl)
    have hxA : x ∈ (A'.map H.subtype H.injective_subtype).submodule := hL hxL
    rw [Grassmannian.map_submodule, Submodule.mem_map] at hxA
    obtain ⟨y, hyA', rfl⟩ := hxA
    have hy0 : y ≠ 0 := fun hy ↦ hx0 (by simp [hy])
    refine ⟨lineOf y hy0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [lineOf_submodule]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyA')
    · apply Grassmannian.ext
      rw [Grassmannian.map_submodule, lineOf_submodule, Submodule.map_span, Set.image_singleton]
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
        (by rw [finrank_span_singleton hx0, L.finrank_submodule])

private def HyperplanePos {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (w0 : V → ℝ) (b : ℝ) (H : Submodule (ZMod 2) V) : Prop :=
  (∀ y : H, y ≠ 0 → w0 (y : V) = 0) ∨
  (∃ y₀ : H, y₀ ≠ 0 ∧ w0 (y₀ : V) = 1 ∧ ∀ y : H, y ≠ 0 → y ≠ y₀ → w0 (y : V) = 0) ∨
  (∃ U : Submodule (ZMod 2) H,
    Module.finrank (ZMod 2) U + 1 = Module.finrank (ZMod 2) H ∧
    (∀ y : H, y ≠ 0 → y ∈ U → w0 (y : V) = 0) ∧
    (∀ y : H, y ≠ 0 → y ∉ U → w0 (y : V) = b)) ∨
  (∃ (y₀ : H) (U : Submodule (ZMod 2) H),
    Module.finrank (ZMod 2) U + 1 = Module.finrank (ZMod 2) H ∧ y₀ ∉ U ∧
    (∀ y : H, y ≠ 0 → y ∈ U → w0 (y : V) = 0) ∧
    w0 (y₀ : V) = b - 1 ∧
    (∀ y : H, y ≠ 0 → y ∉ U → y ≠ y₀ → w0 (y : V) = b))

private lemma hyperplanePos_mem_posSet {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {w0 : V → ℝ} {b : ℝ} {H : Submodule (ZMod 2) V} (hpos : HyperplanePos w0 b H)
    {y : H} (hy : y ≠ 0) :
    w0 (y : V) = 0 ∨ w0 (y : V) = 1 ∨ w0 (y : V) = b ∨ w0 (y : V) = b - 1 := by
  classical
  rcases hpos with h0 | ⟨y₀, -, h1, h0⟩ | ⟨U, -, hU0, hUb⟩ | ⟨y₀, U, -, -, hU0, hy₀, hUb⟩
  · exact Or.inl (h0 y hy)
  · by_cases hy0 : y = y₀
    · subst hy0; exact Or.inr (Or.inl h1)
    · exact Or.inl (h0 y hy hy0)
  · by_cases hyU : y ∈ U
    · exact Or.inl (hU0 y hy hyU)
    · exact Or.inr (Or.inr (Or.inl (hUb y hy hyU)))
  · by_cases hyU : y ∈ U
    · exact Or.inl (hU0 y hy hyU)
    · by_cases hy0 : y = y₀
      · subst hy0; exact Or.inr (Or.inr (Or.inr hy₀))
      · exact Or.inr (Or.inr (Or.inl (hUb y hy hyU hy0)))

private lemma pos_disjoint_neg {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hx_pos : x = 0 ∨ x = 1 ∨ x = b ∨ x = b - 1)
    (hx_neg : x = a ∨ x = a - 1 ∨ x = a - b ∨ x = 1 + a - b) : False := by
  rcases hx_pos with rfl | rfl | rfl | rfl <;>
    rcases hx_neg with h | h | h | h <;> linarith

private lemma classify_step_ih_on_hyperplane {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {H : Submodule (ZMod 2) V} [Fintype ↥H] (hℓH : ℓ + 2 ≤ Module.finrank (ZMod 2) ↥H)
    {f : Space (ZMod 2) V ℓ} (hf_bool : ∀ A, f A = 0 ∨ f A = 1)
    {w : Grassmannian (ZMod 2) 1 V → ℝ}
    (hw : inclOpAdj (F := ZMod 2) (V := V) 1 ℓ (WithLp.toLp 2 w) = f)
    (w0 : V → ℝ)
    (hw0_nz : ∀ {x : V} (hx : x ≠ 0), w0 x = w (lineOf x hx))
    (ihH :
      ∀ {f' : Space (ZMod 2) ↥H ℓ},
        (∀ A', f' A' = 0 ∨ f' A' = 1) → f' ∈ inclSubspace ℓ 1 →
        ∃ h' : Space (ZMod 2) ↥H ℓ,
          (h' = f' ∨ h' = WithLp.toLp 2 (fun L ↦ 1 - f' L)) ∧
          (h' = 0 ∨
            (∃ y : ↥H, y ≠ 0 ∧ h' = pointIndicator y ℓ) ∨
            (∃ U : Submodule (ZMod 2) ↥H,
              Module.finrank (ZMod 2) U + 1 = Module.finrank (ZMod 2) ↥H ∧
              h' = hyperplaneIndicator U ℓ) ∨
            (∃ (y : ↥H) (U : Submodule (ZMod 2) ↥H),
              Module.finrank (ZMod 2) U + 1 = Module.finrank (ZMod 2) ↥H ∧
              y ∉ U ∧
              h' = pointIndicator y ℓ + hyperplaneIndicator U ℓ))) :
    let a : ℝ := (qBinom 2 ℓ 1 : ℝ)⁻¹
    let b : ℝ := (2 : ℝ)⁻¹ ^ (ℓ - 1)
    HyperplanePos w0 b H ∨
      ∀ y : H, y ≠ 0 →
        w0 (y : V) = a ∨ w0 (y : V) = a - 1 ∨ w0 (y : V) = a - b ∨ w0 (y : V) = 1 + a - b := by
  classical
  intro a b
  let fH : Space (ZMod 2) ↥H ℓ :=
    WithLp.toLp 2 fun A' : Grassmannian (ZMod 2) ℓ ↥H ↦ f (A'.map H.subtype H.injective_subtype)
  let wH : Space (ZMod 2) ↥H 1 :=
    WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦ w (L'.map H.subtype H.injective_subtype)
  have hfH_bool : ∀ A', fH A' = 0 ∨ fH A' = 1 := fun A' ↦
    hf_bool (A'.map H.subtype H.injective_subtype)
  have hwH_eq : inclOpAdj (F := ZMod 2) (V := ↥H) 1 ℓ wH = fH := by
    dsimp only [wH, fH]
    rw [← hw]
    exact inclOpAdj_restrict_hyperplane w
  have hfH_deg : fH ∈ inclSubspace ℓ 1 := ⟨wH, hwH_eq⟩
  obtain ⟨hH, hhH_rel, hhH_form⟩ := ihH hfH_bool hfH_deg
  have hinj := inclOpAdj_one_injective (F := ZMod 2) (V := ↥H) (k := ℓ)
    (by omega) (by omega)
  have hones : inclOpAdj (F := ZMod 2) (V := ↥H) 1 ℓ
      (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 ↥H ↦ a) =
      WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ ↥H ↦ (1 : ℝ) := by
    simpa [a, ZMod.card 2] using ones_eq_inclOpAdj (F := ZMod 2) (V := ↥H) (by omega : 1 ≤ ℓ)
  have hwH_line {y : H} (hy : y ≠ 0) : wH (lineOf y hy) = w0 (y : V) := by
    have hyV : (y : V) ≠ 0 := fun h ↦ hy (Subtype.ext h)
    rw [hw0_nz hyV]
    change w ((lineOf y hy).map H.subtype H.injective_subtype) = w (lineOf (y : V) hyV)
    rw [lineOf_map_subtype hy]
  have hfH_sub (g : Space (ZMod 2) ↥H ℓ) (hg : g = WithLp.toLp 2 (fun L ↦ 1 - fH L)) :
      fH = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ ↥H ↦ (1 : ℝ)) - g := by
    ext A'
    have hev := congrArg (fun v : Space (ZMod 2) ↥H ℓ ↦ v A') hg
    change g A' = 1 - fH A' at hev
    change fH A' = 1 - g A'
    linarith
  rcases hhH_rel with rfl | hcomp
  · rcases hhH_form with h0 | ⟨y₀, hy₀, hpt⟩ | ⟨U, hU, hhyp⟩ | ⟨y₀, U, hU, hy₀U, hsum⟩
    · left; left
      have hw0 : wH = 0 := hinj (hwH_eq.trans (h0.trans (map_zero _).symm))
      intro y hy
      rw [← hwH_line hy, hw0, PiLp.zero_apply]
    · left; right; left
      have hwpt : wH = pointIndicator y₀ 1 :=
        hinj (hwH_eq.trans (hpt.trans (pointIndicator_eq_inclOpAdj hy₀ ℓ).symm))
      refine ⟨y₀, hy₀, ?_, fun y hy hyy₀ ↦ ?_⟩
      · rw [← hwH_line hy₀, hwpt,
          pointIndicator_apply_of_mem (Submodule.mem_span_singleton_self y₀)]
      · rw [← hwH_line hy, hwpt, pointIndicator_apply_of_notMem]
        rw [lineOf_submodule, mem_span_singleton_zmod_two]
        rintro (rfl | rfl) <;> [exact hy₀ rfl; exact hyy₀ rfl]
    · right
      have hhyp_pre : inclOpAdj (F := ZMod 2) (V := ↥H) 1 ℓ
          (WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
            if L'.submodule ≤ U then a else a - b) = hyperplaneIndicator U ℓ := by
        simpa [a, b, ZMod.card 2] using
          hyperplaneIndicator_eq_inclOpAdj (F := ZMod 2) (V := ↥H) hU (by omega : 1 ≤ ℓ)
      have hwU : wH = WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
          if L'.submodule ≤ U then a else a - b :=
        hinj (hwH_eq.trans (hhyp.trans hhyp_pre.symm))
      intro y hy
      rw [← hwH_line hy, hwU, PiLp.toLp_apply, lineOf_le_iff hy U]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · right
      have hy₀0 : y₀ ≠ 0 := fun h ↦ hy₀U (h ▸ U.zero_mem)
      have hhyp_pre : inclOpAdj (F := ZMod 2) (V := ↥H) 1 ℓ
          (WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
            if L'.submodule ≤ U then a else a - b) = hyperplaneIndicator U ℓ := by
        simpa [a, b, ZMod.card 2] using
          hyperplaneIndicator_eq_inclOpAdj (F := ZMod 2) (V := ↥H) hU (by omega : 1 ≤ ℓ)
      have hwsum : wH = pointIndicator y₀ 1 +
          WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
            if L'.submodule ≤ U then a else a - b := by
        refine hinj ?_
        rw [hwH_eq, hsum, map_add, pointIndicator_eq_inclOpAdj hy₀0 ℓ, hhyp_pre]
      intro y hy
      rw [← hwH_line hy, hwsum, PiLp.add_apply]
      dsimp only
      rw [lineOf_le_iff hy U, pointIndicator_apply_ite, lineOf_submodule,
        mem_span_singleton_zmod_two]
      by_cases hyU : y ∈ U <;> by_cases hyy₀ : y = y₀
      · exact absurd (hyy₀ ▸ hyU) hy₀U
      · simp [hyU, hy₀0, Ne.symm hyy₀]
      · subst hyy₀; simp [hyU, add_sub_assoc]
      · simp [hyU, hy₀0, Ne.symm hyy₀]
  · rcases hhH_form with h0 | ⟨y₀, hy₀, hpt⟩ | ⟨U, hU, hhyp⟩ | ⟨y₀, U, hU, hy₀U, hsum⟩
    · right
      have hf1 : fH = WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ ↥H ↦ (1 : ℝ) := by
        rw [hfH_sub 0 (h0.symm.trans hcomp), sub_zero]
      have hw1 : wH = WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 ↥H ↦ a :=
        hinj (hwH_eq.trans (hf1.trans hones.symm))
      intro y hy
      rw [← hwH_line hy, hw1, PiLp.toLp_apply]
      exact Or.inl rfl
    · right
      have hf1 : fH = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ ↥H ↦ (1 : ℝ)) -
          pointIndicator y₀ ℓ :=
        hfH_sub _ (hpt.symm.trans hcomp)
      have hwpt : wH = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 ↥H ↦ a) -
          pointIndicator y₀ 1 := by
        refine hinj ?_
        rw [hwH_eq, hf1, map_sub, hones, pointIndicator_eq_inclOpAdj hy₀ ℓ]
      intro y hy
      rw [← hwH_line hy, hwpt, PiLp.sub_apply, PiLp.toLp_apply, pointIndicator_apply_ite,
        lineOf_submodule, mem_span_singleton_zmod_two]
      by_cases hyy₀ : y = y₀
      · simp [hyy₀]
      · simp [hy₀, Ne.symm hyy₀]
    · left; right; right; left
      have hhyp_pre : inclOpAdj (F := ZMod 2) (V := ↥H) 1 ℓ
          (WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
            if L'.submodule ≤ U then a else a - b) = hyperplaneIndicator U ℓ := by
        simpa [a, b, ZMod.card 2] using
          hyperplaneIndicator_eq_inclOpAdj (F := ZMod 2) (V := ↥H) hU (by omega : 1 ≤ ℓ)
      have hf1 : fH = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ ↥H ↦ (1 : ℝ)) -
          hyperplaneIndicator U ℓ :=
        hfH_sub _ (hhyp.symm.trans hcomp)
      have hwU : wH = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 ↥H ↦ a) -
          WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
            if L'.submodule ≤ U then a else a - b := by
        refine hinj ?_
        rw [hwH_eq, hf1, map_sub, hones, hhyp_pre]
      refine ⟨U, hU, fun y hy hyU ↦ ?_, fun y hy hyU ↦ ?_⟩
      · rw [← hwH_line hy, hwU, PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply,
          lineOf_le_iff hy U]
        simp only [hyU, ↓reduceIte]; ring
      · rw [← hwH_line hy, hwU, PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply,
          lineOf_le_iff hy U]
        simp only [hyU, ↓reduceIte]; ring
    · left; right; right; right
      have hy₀0 : y₀ ≠ 0 := fun h ↦ hy₀U (h ▸ U.zero_mem)
      have hhyp_pre : inclOpAdj (F := ZMod 2) (V := ↥H) 1 ℓ
          (WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
            if L'.submodule ≤ U then a else a - b) = hyperplaneIndicator U ℓ := by
        simpa [a, b, ZMod.card 2] using
          hyperplaneIndicator_eq_inclOpAdj (F := ZMod 2) (V := ↥H) hU (by omega : 1 ≤ ℓ)
      have hf1 : fH = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ ↥H ↦ (1 : ℝ)) -
          (pointIndicator y₀ ℓ + hyperplaneIndicator U ℓ) :=
        hfH_sub _ (hsum.symm.trans hcomp)
      have hwsum : wH = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 ↥H ↦ a) -
          (pointIndicator y₀ 1 + WithLp.toLp 2 fun L' : Grassmannian (ZMod 2) 1 ↥H ↦
            if L'.submodule ≤ U then a else a - b) := by
        refine hinj ?_
        rw [hwH_eq, hf1, map_sub, map_add, hones, pointIndicator_eq_inclOpAdj hy₀0 ℓ, hhyp_pre]
      refine ⟨y₀, U, hU, hy₀U, fun y hy hyU ↦ ?_, ?_, fun y hy hyU hyy₀ ↦ ?_⟩
      · have hyy₀ : y ≠ y₀ := fun h ↦ hy₀U (h ▸ hyU)
        rw [← hwH_line hy, hwsum, PiLp.sub_apply, PiLp.add_apply]
        dsimp only
        rw [lineOf_le_iff hy U, pointIndicator_apply_ite, lineOf_submodule,
          mem_span_singleton_zmod_two]
        simp [hyU, hy₀0, Ne.symm hyy₀]
      · rw [← hwH_line hy₀0, hwsum, PiLp.sub_apply, PiLp.add_apply]
        dsimp only
        rw [lineOf_le_iff hy₀0 U, pointIndicator_apply_ite, lineOf_submodule,
          mem_span_singleton_zmod_two]
        simp [hy₀U]; ring
      · rw [← hwH_line hy, hwsum, PiLp.sub_apply, PiLp.add_apply]
        dsimp only
        rw [lineOf_le_iff hy U, pointIndicator_apply_ite, lineOf_submodule,
          mem_span_singleton_zmod_two]
        simp [hyU, hy₀0, Ne.symm hyy₀]

private lemma classify_of_pos_weights {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (hV : 5 ≤ Module.finrank (ZMod 2) V) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {f : Space (ZMod 2) V ℓ} {w : Grassmannian (ZMod 2) 1 V → ℝ}
    (hw : inclOpAdj (F := ZMod 2) (V := V) 1 ℓ (WithLp.toLp 2 w) = f)
    (w0 : V → ℝ) (hw0_zero : w0 0 = 0)
    (hw0_nz : ∀ {x : V} (hx : x ≠ 0), w0 x = w (lineOf x hx))
    (hpos : ∀ H : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V →
      HyperplanePos w0 ((2 : ℝ)⁻¹ ^ (ℓ - 1)) H)
    (hvals : ∀ x : V, ∀ hx : x ≠ 0,
      let b : ℝ := (2 : ℝ)⁻¹ ^ (ℓ - 1)
      w (lineOf x hx) = 0 ∨ w (lineOf x hx) = 1 ∨
        w (lineOf x hx) = b ∨ w (lineOf x hx) = b - 1) :
    ∃ h : Space (ZMod 2) V ℓ,
      (h = f ∨ h = WithLp.toLp 2 (fun L ↦ 1 - f L)) ∧
      (h = 0 ∨
        (∃ x : V, x ≠ 0 ∧ h = pointIndicator x ℓ) ∨
        (∃ W : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          h = hyperplaneIndicator W ℓ) ∨
        (∃ (x : V) (W : Submodule (ZMod 2) V),
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          x ∉ W ∧
          h = pointIndicator x ℓ + hyperplaneIndicator W ℓ)) := by
  classical
  set a : ℝ := (qBinom 2 ℓ 1 : ℝ)⁻¹
  set b : ℝ := (2 : ℝ)⁻¹ ^ (ℓ - 1)
  have ⟨ha_pos, ha_lt_b, hb_le⟩ := weight_constants_bounds hℓ
  have hb_pos : 0 < b := lt_trans ha_pos ha_lt_b
  have hb_lt_one : b < 1 := lt_of_le_of_lt hb_le (by norm_num)
  have hones : inclOpAdj (F := ZMod 2) (V := V) 1 ℓ
      (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 V ↦ a) =
      WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ V ↦ (1 : ℝ) := by
    simpa [a, ZMod.card 2] using ones_eq_inclOpAdj (F := ZMod 2) (V := V) (by omega : 1 ≤ ℓ)
  by_cases hhasb : ∃ z : V, z ≠ 0 ∧ (w0 z = b ∨ w0 z = b - 1)
  · obtain ⟨z, hz0, hzb⟩ := hhasb
    have hhyper_z {H : Submodule (ZMod 2) V}
        (hH : Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V) (hzH : z ∈ H) :
        ∃ U : Submodule (ZMod 2) H,
          Module.finrank (ZMod 2) U + 1 = Module.finrank (ZMod 2) H ∧
          (∀ t : H, t ≠ 0 → (w0 (t : V) = 0 ↔ t ∈ U)) ∧
          (∀ t : H, t ≠ 0 → w0 (t : V) = 0 ∨ w0 (t : V) = b ∨ w0 (t : V) = b - 1) := by
      let zH : H := ⟨z, hzH⟩
      have hzH0 : zH ≠ 0 := fun h ↦ hz0 (congrArg Subtype.val h)
      rcases hpos H hH with h0 | ⟨y₀, -, h1, h0⟩ | ⟨U, hU, hU0, hUb⟩ |
          ⟨y₀, U, hU, -, hU0, hy₀, hUb⟩
      · exfalso; have := h0 zH hzH0; rcases hzb with h | h <;> linarith
      · exfalso
        by_cases hzy : zH = y₀
        · have hz1 : w0 z = 1 := by rw [← hzy] at h1; exact h1
          rcases hzb with h | h <;> linarith
        · have := h0 zH hzH0 hzy; rcases hzb with h | h <;> linarith
      · refine ⟨U, hU, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · by_cases htU : t ∈ U
          · exact iff_of_true (hU0 t ht htU) htU
          · exact iff_of_false (by have := hUb t ht htU; linarith) htU
        · by_cases htU : t ∈ U
          · exact Or.inl (hU0 t ht htU)
          · exact Or.inr (Or.inl (hUb t ht htU))
      · refine ⟨U, hU, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · by_cases htU : t ∈ U
          · exact iff_of_true (hU0 t ht htU) htU
          · by_cases hty₀ : t = y₀
            · subst hty₀; exact iff_of_false (by linarith) htU
            · exact iff_of_false (by have := hUb t ht htU hty₀; linarith) htU
        · by_cases htU : t ∈ U
          · exact Or.inl (hU0 t ht htU)
          · by_cases hty₀ : t = y₀
            · subst hty₀; exact Or.inr (Or.inr hy₀)
            · exact Or.inr (Or.inl (hUb t ht htU hty₀))
    let W : Submodule (ZMod 2) V :=
      { carrier := {x : V | w0 x = 0}
        zero_mem' := hw0_zero
        add_mem' := fun {u v} hu hv ↦ by
          change w0 u = 0 at hu
          change w0 v = 0 at hv
          change w0 (u + v) = 0
          by_cases hu0 : u = 0; · subst hu0; simpa using hv
          by_cases hv0 : v = 0; · subst hv0; simpa using hu
          by_cases huv : u = v; · subst huv; rw [zmod_two_add_self]; exact hw0_zero
          have huv0 : u + v ≠ 0 := add_ne_zero_of_ne huv
          obtain ⟨H, hH_dim, huH, hvH, hzH⟩ := exists_hyperplane_mem_three (by omega) u v z
          obtain ⟨U, -, hU_iff, -⟩ := hhyper_z hH_dim hzH
          have huU : (⟨u, huH⟩ : H) ∈ U :=
            (hU_iff ⟨u, huH⟩ (fun h ↦ hu0 (congrArg Subtype.val h))).mp hu
          have hvU : (⟨v, hvH⟩ : H) ∈ U :=
            (hU_iff ⟨v, hvH⟩ (fun h ↦ hv0 (congrArg Subtype.val h))).mp hv
          have huvU : (⟨u + v, H.add_mem huH hvH⟩ : H) ∈ U := U.add_mem huU hvU
          exact (hU_iff ⟨u + v, H.add_mem huH hvH⟩
            (fun h ↦ huv0 (congrArg Subtype.val h))).mpr huvU
        smul_mem' := fun c x hx ↦ by
          change w0 x = 0 at hx
          change w0 (c • x) = 0
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · rw [zero_smul]; exact hw0_zero
          · rw [one_smul]; exact hx }
    have hzW : z ∉ W := by
      change w0 z ≠ 0
      rcases hzb with h | h <;> linarith
    have hnotW_add : ∀ x y : V, x ∉ W → y ∉ W → x + y ∈ W := by
      intro x y hxW hyW
      by_cases hxy : x = y
      · subst hxy; rw [zmod_two_add_self]; exact W.zero_mem
      have hx0 : x ≠ 0 := fun h ↦ hxW (h ▸ W.zero_mem)
      have hy0 : y ≠ 0 := fun h ↦ hyW (h ▸ W.zero_mem)
      have hxy0 : x + y ≠ 0 := add_ne_zero_of_ne hxy
      obtain ⟨H, hH_dim, hxH, hyH, hzH⟩ := exists_hyperplane_mem_three (by omega) x y z
      obtain ⟨U, hU_dim, hU_iff, -⟩ := hhyper_z hH_dim hzH
      let xH : H := ⟨x, hxH⟩
      let yH : H := ⟨y, hyH⟩
      have hxU : xH ∉ U := fun hxU ↦
        hxW ((hU_iff xH (fun h ↦ hx0 (congrArg Subtype.val h))).mpr hxU)
      have hyU : yH ∉ U := fun hyU ↦
        hyW ((hU_iff yH (fun h ↦ hy0 (congrArg Subtype.val h))).mpr hyU)
      have htop : U ⊔ (ZMod 2 ∙ xH) = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have hsup := Submodule.finrank_sup_span_singleton hxU
        rw [hsup, hU_dim])
      have hy_sup : yH ∈ U ⊔ (ZMod 2 ∙ xH) := htop ▸ Submodule.mem_top
      obtain ⟨u, huU, v, hvx, huv⟩ := Submodule.mem_sup.mp hy_sup
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvx
      have hc1 : c = 1 := by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · exfalso; apply hyU
          rw [← huv, zero_smul, add_zero]; exact huU
        · rfl
      rw [hc1, one_smul] at huv
      have hxyU : (⟨x + y, H.add_mem hxH hyH⟩ : H) ∈ U := by
        have hsum : xH + yH = u := by
          calc xH + yH = xH + (u + xH) := by rw [huv]
            _ = u + (xH + xH) := by abel
            _ = u := by rw [zmod_two_add_self, add_zero]
        change xH + yH ∈ U
        rw [hsum]
        exact huU
      exact (hU_iff ⟨x + y, H.add_mem hxH hyH⟩
        (fun h ↦ hxy0 (congrArg Subtype.val h))).mpr hxyU
    have hW_top : W ⊔ (ZMod 2 ∙ z) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      by_cases hvW : v ∈ W
      · exact Submodule.mem_sup_left hvW
      · have hvz : v + z ∈ W := hnotW_add v z hvW hzW
        have heq : (v + z) + z = v := by rw [add_assoc, zmod_two_add_self, add_zero]
        exact heq ▸ Submodule.add_mem _ (Submodule.mem_sup_left hvz)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
    have hW_dim : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V := by
      have hsup := Submodule.finrank_sup_span_singleton hzW
      rw [hW_top, finrank_top] at hsup
      omega
    have huniq_bsub1 : ∀ x₁ x₂ : V, x₁ ≠ 0 → x₂ ≠ 0 → w0 x₁ = b - 1 → w0 x₂ = b - 1 → x₁ = x₂ := by
      intro x₁ x₂ hx₁ hx₂ h1 h2
      obtain ⟨H, hH_dim, hx₁H, hx₂H⟩ := exists_hyperplane_mem_two (by omega) x₁ x₂
      let p₁ : H := ⟨x₁, hx₁H⟩
      let p₂ : H := ⟨x₂, hx₂H⟩
      have hp₁ : p₁ ≠ 0 := fun h ↦ hx₁ (congrArg Subtype.val h)
      have hp₂ : p₂ ≠ 0 := fun h ↦ hx₂ (congrArg Subtype.val h)
      rcases hpos H hH_dim with h0 | ⟨y₀, -, hy₀, h0⟩ | ⟨U, -, hU0, hUb⟩ |
          ⟨y₀, U, -, -, hU0, -, hUb⟩
      · exfalso; have := h0 p₁ hp₁; change w0 x₁ = 0 at this; linarith
      · exfalso
        by_cases hp1y : p₁ = y₀
        · have : w0 x₁ = 1 := by rw [← hp1y] at hy₀; exact hy₀
          linarith
        · have := h0 p₁ hp₁ hp1y; change w0 x₁ = 0 at this; linarith
      · exfalso
        by_cases hp1U : p₁ ∈ U
        · have := hU0 p₁ hp₁ hp1U; change w0 x₁ = 0 at this; linarith
        · have := hUb p₁ hp₁ hp1U; change w0 x₁ = b at this; linarith
      · have hp1_eq : p₁ = y₀ := by
          by_contra hne
          by_cases hp1U : p₁ ∈ U
          · have := hU0 p₁ hp₁ hp1U; change w0 x₁ = 0 at this; linarith
          · have := hUb p₁ hp₁ hp1U hne; change w0 x₁ = b at this; linarith
        have hp2_eq : p₂ = y₀ := by
          by_contra hne
          by_cases hp2U : p₂ ∈ U
          · have := hU0 p₂ hp₂ hp2U; change w0 x₂ = 0 at this; linarith
          · have := hUb p₂ hp₂ hp2U hne; change w0 x₂ = b at this; linarith
        exact congrArg Subtype.val (hp1_eq.trans hp2_eq.symm)
    have hhyp_pre : inclOpAdj (F := ZMod 2) (V := V) 1 ℓ
        (WithLp.toLp 2 fun L : Grassmannian (ZMod 2) 1 V ↦
          if L.submodule ≤ W then a else a - b) = hyperplaneIndicator W ℓ := by
      simpa [a, b, ZMod.card 2] using
        hyperplaneIndicator_eq_inclOpAdj (F := ZMod 2) (V := V) hW_dim (by omega : 1 ≤ ℓ)
    by_cases hhas_bsub1 : ∃ x₀ : V, x₀ ≠ 0 ∧ w0 x₀ = b - 1
    · obtain ⟨x₀, hx₀0, hx₀_val⟩ := hhas_bsub1
      have hx₀W : x₀ ∉ W := fun hx ↦ by
        have : w0 x₀ = 0 := hx
        linarith
      have hw_eq : WithLp.toLp 2 w =
          (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 V ↦ a) -
            (pointIndicator x₀ 1 + WithLp.toLp 2 fun L : Grassmannian (ZMod 2) 1 V ↦
              if L.submodule ≤ W then a else a - b) := by
        ext L
        obtain ⟨x, hx0, rfl⟩ := exists_nonzero_rep_line L
        rw [PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply]
        dsimp only
        rw [pointIndicator_apply_ite, lineOf_le_iff hx0 W, lineOf_submodule,
          mem_span_singleton_zmod_two, ← hw0_nz hx0]
        by_cases hxx₀ : x = x₀
        · subst hxx₀
          simp [hx₀W, hx₀_val]; ring
        · have hxW_iff : x ∈ W ↔ w0 x = 0 := Iff.rfl
          by_cases hxW : x ∈ W
          · simp [hxW, hx₀0, Ne.symm hxx₀, hxW_iff.mp hxW]
          · have hnot0 : w0 x ≠ 0 := mt hxW_iff.mpr hxW
            have hnotb1 : w0 x ≠ b - 1 := fun h ↦ hxx₀ (huniq_bsub1 x x₀ hx0 hx₀0 h hx₀_val)
            have hxb : w0 x = b := by
              rcases hvals x hx0 with h | h | h | h
              · exact absurd (hw0_nz hx0 ▸ h) hnot0
              · obtain ⟨H, hH_dim, hxH, hzH⟩ := exists_hyperplane_mem_two (by omega) x z
                obtain ⟨-, -, -, h3⟩ := hhyper_z hH_dim hzH
                rcases h3 ⟨x, hxH⟩ (fun h ↦ hx0 (congrArg Subtype.val h)) with h0 | hb' | hb1
                · exact absurd h0 hnot0
                · exact hb'
                · exact absurd hb1 hnotb1
              · exact hw0_nz hx0 ▸ h
              · exact absurd (hw0_nz hx0 ▸ h) hnotb1
            simp [hxW, hx₀0, Ne.symm hxx₀, hxb]
      have hf_eq : f = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ V ↦ (1 : ℝ)) -
          (pointIndicator x₀ ℓ + hyperplaneIndicator W ℓ) := by
        rw [← hw, hw_eq, map_sub, map_add, hones, pointIndicator_eq_inclOpAdj hx₀0 ℓ, hhyp_pre]
      refine ⟨WithLp.toLp 2 (fun L ↦ 1 - f L), Or.inr rfl, Or.inr (Or.inr (Or.inr ?_))⟩
      refine ⟨x₀, W, hW_dim, hx₀W, ?_⟩
      ext A
      have hev := congrArg (fun v : Space (ZMod 2) V ℓ ↦ v A) hf_eq
      change f A = 1 - (pointIndicator (F := ZMod 2) x₀ ℓ +
        hyperplaneIndicator (F := ZMod 2) W ℓ) A at hev
      change 1 - f A = (pointIndicator (F := ZMod 2) x₀ ℓ +
        hyperplaneIndicator (F := ZMod 2) W ℓ) A
      linarith
    · have hw_eq : WithLp.toLp 2 w =
          (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 V ↦ a) -
            WithLp.toLp 2 fun L : Grassmannian (ZMod 2) 1 V ↦
              if L.submodule ≤ W then a else a - b := by
        ext L
        obtain ⟨x, hx0, rfl⟩ := exists_nonzero_rep_line L
        rw [PiLp.toLp_apply, PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply,
          lineOf_le_iff hx0 W, ← hw0_nz hx0]
        have hxW_iff : x ∈ W ↔ w0 x = 0 := Iff.rfl
        by_cases hxW : x ∈ W
        · simp [hxW, hxW_iff.mp hxW]
        · have hnot0 : w0 x ≠ 0 := mt hxW_iff.mpr hxW
          have hnotb1 : w0 x ≠ b - 1 := fun h ↦ hhas_bsub1 ⟨x, hx0, h⟩
          have hxb : w0 x = b := by
            obtain ⟨H, hH_dim, hxH, hzH⟩ := exists_hyperplane_mem_two (by omega) x z
            obtain ⟨-, -, -, h3⟩ := hhyper_z hH_dim hzH
            rcases h3 ⟨x, hxH⟩ (fun h ↦ hx0 (congrArg Subtype.val h)) with h0 | hb' | hb1
            · exact absurd h0 hnot0
            · exact hb'
            · exact absurd hb1 hnotb1
          simp [hxW, hxb]
      have hf_eq : f = (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ V ↦ (1 : ℝ)) -
          hyperplaneIndicator W ℓ := by
        rw [← hw, hw_eq, map_sub, hones, hhyp_pre]
      refine ⟨WithLp.toLp 2 (fun L ↦ 1 - f L), Or.inr rfl, Or.inr (Or.inr (Or.inl ⟨W, hW_dim, ?_⟩))⟩
      ext A
      have hev := congrArg (fun v : Space (ZMod 2) V ℓ ↦ v A) hf_eq
      change f A = 1 - hyperplaneIndicator W ℓ A at hev
      change 1 - f A = hyperplaneIndicator W ℓ A
      linarith
  · have hw_01 : ∀ x : V, x ≠ 0 → w0 x = 0 ∨ w0 x = 1 := by
      intro x hx0
      rcases hvals x hx0 with h | h | h | h
      · exact Or.inl (hw0_nz hx0 ▸ h)
      · exact Or.inr (hw0_nz hx0 ▸ h)
      · exact absurd ⟨x, hx0, Or.inl (hw0_nz hx0 ▸ h)⟩ hhasb
      · exact absurd ⟨x, hx0, Or.inr (hw0_nz hx0 ▸ h)⟩ hhasb
    by_cases hnonzero : ∃ x₀ : V, x₀ ≠ 0 ∧ w0 x₀ ≠ 0
    · obtain ⟨x₀, hx₀0, hx₀_ne⟩ := hnonzero
      have hx₀_one : w0 x₀ = 1 := (hw_01 x₀ hx₀0).resolve_left hx₀_ne
      have hw_other : ∀ y : V, y ≠ 0 → y ≠ x₀ → w0 y = 0 := by
        intro y hy0 hyx₀
        obtain ⟨H, hH_dim, hx₀H, hyH⟩ := exists_hyperplane_mem_two (by omega) x₀ y
        let x₀H : H := ⟨x₀, hx₀H⟩
        let yH : H := ⟨y, hyH⟩
        have hx₀H0 : x₀H ≠ 0 := fun h ↦ hx₀0 (congrArg Subtype.val h)
        have hyH0 : yH ≠ 0 := fun h ↦ hy0 (congrArg Subtype.val h)
        have hyx₀H : yH ≠ x₀H := fun h ↦ hyx₀ (congrArg Subtype.val h)
        rcases hpos H hH_dim with h0 | ⟨y₀, -, hy₀1, h0⟩ | ⟨U, hU, -, hUb⟩ |
            ⟨y₀, U, hU, -, -, hy₀_val, hUb⟩
        · exfalso; exact hx₀_ne (h0 x₀H hx₀H0)
        · have hx₀_eq : x₀H = y₀ := by
            by_contra hne
            exact hx₀_ne (h0 x₀H hx₀H0 hne)
          exact h0 yH hyH0 (hx₀_eq ▸ hyx₀H)
        · exfalso
          have hU_lt : U < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
            rw [htop, finrank_top] at hU; omega
          obtain ⟨t, -, htU⟩ :=
            not_le_iff_exists_mem_notMem.mp (fun htop ↦ hU_lt.ne (top_unique htop))
          have ht0_H : t ≠ 0 := fun h ↦ htU (h ▸ U.zero_mem)
          have ht0 : (t : V) ≠ 0 := fun h ↦ ht0_H (Subtype.ext h)
          exact hhasb ⟨(t : V), ht0, Or.inl (hUb t ht0_H htU)⟩
        · exfalso
          have hU_lt : U < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
            rw [htop, finrank_top] at hU; omega
          obtain ⟨t, -, htU⟩ :=
            not_le_iff_exists_mem_notMem.mp (fun htop ↦ hU_lt.ne (top_unique htop))
          have ht0_H : t ≠ 0 := fun h ↦ htU (h ▸ U.zero_mem)
          have ht0 : (t : V) ≠ 0 := fun h ↦ ht0_H (Subtype.ext h)
          by_cases hty₀ : t = y₀
          · exact hhasb ⟨(t : V), ht0, Or.inr (hty₀ ▸ hy₀_val)⟩
          · exact hhasb ⟨(t : V), ht0, Or.inl (hUb t ht0_H htU hty₀)⟩
      have hw_eq : WithLp.toLp 2 w = pointIndicator x₀ 1 := by
        ext L
        obtain ⟨y, hy0, rfl⟩ := exists_nonzero_rep_line L
        rw [PiLp.toLp_apply, pointIndicator_apply_ite, lineOf_submodule,
          mem_span_singleton_zmod_two, ← hw0_nz hy0]
        by_cases hyx₀ : y = x₀
        · subst hyx₀; simp [hx₀_one]
        · simp [hx₀0, Ne.symm hyx₀, hw_other y hy0 hyx₀]
      refine ⟨f, Or.inl rfl, Or.inr (Or.inl ⟨x₀, hx₀0, ?_⟩)⟩
      rw [← hw, hw_eq, pointIndicator_eq_inclOpAdj hx₀0 ℓ]
    · push Not at hnonzero
      have hw_eq : WithLp.toLp 2 w = 0 := by
        ext L
        obtain ⟨x, hx0, rfl⟩ := exists_nonzero_rep_line L
        rw [PiLp.toLp_apply, PiLp.zero_apply, ← hw0_nz hx0]
        exact hnonzero x hx0
      refine ⟨f, Or.inl rfl, Or.inl ?_⟩
      rw [← hw, hw_eq, map_zero]

private lemma classification_of_finrank :
    ∀ n : ℕ, 4 ≤ n →
      ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V],
        Module.finrank (ZMod 2) V = n →
        ∀ {ℓ : ℕ}, 2 ≤ ℓ → ℓ + 2 ≤ n →
        ∀ {f : Space (ZMod 2) V ℓ},
          (∀ A, f A = 0 ∨ f A = 1) → f ∈ inclSubspace ℓ 1 →
          ∃ h : Space (ZMod 2) V ℓ,
            (h = f ∨ h = WithLp.toLp 2 (fun L ↦ 1 - f L)) ∧
            (h = 0 ∨
              (∃ x : V, x ≠ 0 ∧ h = pointIndicator x ℓ) ∨
              (∃ W : Submodule (ZMod 2) V,
                Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
                h = hyperplaneIndicator W ℓ) ∨
              (∃ (x : V) (W : Submodule (ZMod 2) V),
                Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
                x ∉ W ∧
                h = pointIndicator x ℓ + hyperplaneIndicator W ℓ)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro V _ _ _ hV ℓ hℓ hℓ4 f hf_bool hf_deg
    have hℓ2 : ℓ = 2 := by omega
    subst hℓ2
    exact boolean_degree_one_classification_finrank_four hV hf_bool hf_deg
  | succ m hm ih =>
    have hcodim_ge3 :
        ∀ {V : Type _} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V],
          Module.finrank (ZMod 2) V = m + 1 →
          ∀ {ℓ : ℕ}, 2 ≤ ℓ → ℓ + 3 ≤ m + 1 →
          ∀ {f : Space (ZMod 2) V ℓ},
            (∀ A, f A = 0 ∨ f A = 1) → f ∈ inclSubspace ℓ 1 →
            ∃ h : Space (ZMod 2) V ℓ,
              (h = f ∨ h = WithLp.toLp 2 (fun L ↦ 1 - f L)) ∧
              (h = 0 ∨
                (∃ x : V, x ≠ 0 ∧ h = pointIndicator x ℓ) ∨
                (∃ W : Submodule (ZMod 2) V,
                  Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
                  h = hyperplaneIndicator W ℓ) ∨
                (∃ (x : V) (W : Submodule (ZMod 2) V),
                  Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
                  x ∉ W ∧
                  h = pointIndicator x ℓ + hyperplaneIndicator W ℓ)) := by
      classical
      intro V _ _ _ hV ℓ hℓ hℓm f hf_bool hf_deg
      obtain ⟨w_lp, hw_lp⟩ := mem_inclSubspace_iff.mp hf_deg
      let w : Grassmannian (ZMod 2) 1 V → ℝ := fun L ↦ w_lp L
      have hw : inclOpAdj (F := ZMod 2) (V := V) 1 ℓ (WithLp.toLp 2 w) = f := by
        exact hw_lp
      let w0 : V → ℝ := fun x ↦ if hx : x = 0 then 0 else w (lineOf x hx)
      have hw0_zero : w0 0 = 0 := by simp only [w0, ↓reduceDIte]
      have hw0_nz {x : V} (hx : x ≠ 0) : w0 x = w (lineOf x hx) := by
        simp only [w0, hx, ↓reduceDIte]
      set a : ℝ := (qBinom 2 ℓ 1 : ℝ)⁻¹
      set b : ℝ := (2 : ℝ)⁻¹ ^ (ℓ - 1)
      have ⟨ha_pos, ha_lt_b, hb_le⟩ := weight_constants_bounds hℓ
      have hdich : ∀ H : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V →
          HyperplanePos w0 b H ∨
            ∀ y : H, y ≠ 0 →
              w0 (y : V) = a ∨ w0 (y : V) = a - 1 ∨ w0 (y : V) = a - b ∨
                w0 (y : V) = 1 + a - b := by
        intro H hH_dim
        let _ : Fintype ↥H := Subtype.fintype (· ∈ H)
        have hH_m : Module.finrank (ZMod 2) ↥H = m := by omega
        exact classify_step_ih_on_hyperplane hℓ (by omega) hf_bool hw w0 hw0_nz
          (fun hf'b hf'd ↦ ih hH_m hℓ (by omega) hf'b hf'd)
      have hall_dich : ∀ x : V, x ≠ 0 →
          (w0 x = 0 ∨ w0 x = 1 ∨ w0 x = b ∨ w0 x = b - 1) ∨
          (w0 x = a ∨ w0 x = a - 1 ∨ w0 x = a - b ∨ w0 x = 1 + a - b) := by
        intro x hx0
        obtain ⟨H, hH_dim, hxH, -⟩ := exists_hyperplane_mem_two (by omega) x x
        rcases hdich H hH_dim with hpos | hneg
        · exact Or.inl (hyperplanePos_mem_posSet hpos (y := ⟨x, hxH⟩)
            (fun h ↦ hx0 (congrArg Subtype.val h)))
        · exact Or.inr (hneg ⟨x, hxH⟩ (fun h ↦ hx0 (congrArg Subtype.val h)))
      have hV_pos : 0 < Module.finrank (ZMod 2) V := by omega
      have htop_ne : (⊤ : Submodule (ZMod 2) V) ≠ ⊥ := fun hbot ↦ by
        have := finrank_top (ZMod 2) V
        rw [hbot, finrank_bot] at this
        omega
      obtain ⟨x₁, -, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop_ne
      rcases hall_dich x₁ hx₁0 with hx₁_pos | hx₁_neg
      · have hvals : ∀ x : V, ∀ hx : x ≠ 0,
            w (lineOf x hx) = 0 ∨ w (lineOf x hx) = 1 ∨
              w (lineOf x hx) = b ∨ w (lineOf x hx) = b - 1 := by
          intro x hx0
          obtain ⟨H, hH_dim, hx₁H, hxH⟩ := exists_hyperplane_mem_two (by omega) x₁ x
          rcases hdich H hH_dim with hpos | hneg
          · rw [← hw0_nz hx0]
            exact hyperplanePos_mem_posSet hpos (y := ⟨x, hxH⟩)
              (fun h ↦ hx0 (congrArg Subtype.val h))
          · exfalso
            exact pos_disjoint_neg ha_pos ha_lt_b hb_le hx₁_pos
              (hneg ⟨x₁, hx₁H⟩ (fun h ↦ hx₁0 (congrArg Subtype.val h)))
        have hpos_all : ∀ H : Submodule (ZMod 2) V,
            Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V → HyperplanePos w0 b H := by
          intro H hH_dim
          rcases hdich H hH_dim with hpos | hneg
          · exact hpos
          · exfalso
            have hH_ne : H ≠ ⊥ := fun hbot ↦ by
              have : Module.finrank (ZMod 2) H = 0 := by rw [hbot, finrank_bot]
              omega
            obtain ⟨y, hyH, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_ne
            have hy_pos : w0 y = 0 ∨ w0 y = 1 ∨ w0 y = b ∨ w0 y = b - 1 := by
              rw [hw0_nz hy0]; exact hvals y hy0
            exact pos_disjoint_neg ha_pos ha_lt_b hb_le hy_pos
              (hneg ⟨y, hyH⟩ (fun h ↦ hy0 (congrArg Subtype.val h)))
        exact classify_of_pos_weights (by omega) hℓ hw w0 hw0_zero hw0_nz hpos_all hvals
      · let f' : Space (ZMod 2) V ℓ := WithLp.toLp 2 fun A ↦ 1 - f A
        let w' : Grassmannian (ZMod 2) 1 V → ℝ := fun L ↦ a - w L
        let w0' : V → ℝ := fun x ↦ if hx : x = 0 then 0 else w' (lineOf x hx)
        have hw0'_zero : w0' 0 = 0 := by simp only [w0', ↓reduceDIte]
        have hw0'_nz {x : V} (hx : x ≠ 0) : w0' x = w' (lineOf x hx) := by
          simp only [w0', hx, ↓reduceDIte]
        have hones : inclOpAdj (F := ZMod 2) (V := V) 1 ℓ
            (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 V ↦ a) =
            WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ V ↦ (1 : ℝ) := by
          simpa [a, ZMod.card 2] using ones_eq_inclOpAdj (F := ZMod 2) (V := V) (by omega : 1 ≤ ℓ)
        have hw' : inclOpAdj (F := ZMod 2) (V := V) 1 ℓ (WithLp.toLp 2 w') = f' := by
          have hw_sub : WithLp.toLp 2 w' =
              (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 V ↦ a) - WithLp.toLp 2 w := by
            ext L; rfl
          rw [hw_sub, map_sub, hones, hw]
          ext A; rfl
        have hf'_bool : ∀ A, f' A = 0 ∨ f' A = 1 := fun A ↦ by
          rcases hf_bool A with h0 | h1 <;> [right; left] <;> change 1 - f A = _ <;> linarith
        have hw'_vals : ∀ x : V, ∀ hx : x ≠ 0,
            w' (lineOf x hx) = 0 ∨ w' (lineOf x hx) = 1 ∨
              w' (lineOf x hx) = b ∨ w' (lineOf x hx) = b - 1 := by
          intro x hx0
          obtain ⟨H, hH_dim, hx₁H, hxH⟩ := exists_hyperplane_mem_two (by omega) x₁ x
          have hx_neg : w0 x = a ∨ w0 x = a - 1 ∨ w0 x = a - b ∨ w0 x = 1 + a - b := by
            rcases hdich H hH_dim with hpos | hneg
            · exfalso
              exact pos_disjoint_neg ha_pos ha_lt_b hb_le
                (hyperplanePos_mem_posSet hpos (y := ⟨x₁, hx₁H⟩)
                  (fun h ↦ hx₁0 (congrArg Subtype.val h))) hx₁_neg
            · exact hneg ⟨x, hxH⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
          dsimp only [w']
          rw [← hw0_nz hx0]
          rcases hx_neg with h | h | h | h
          · left; linarith
          · right; left; linarith
          · right; right; left; linarith
          · right; right; right; linarith
        have hdich' : ∀ H : Submodule (ZMod 2) V,
            Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V →
            HyperplanePos w0' b H ∨
              ∀ y : H, y ≠ 0 →
                w0' (y : V) = a ∨ w0' (y : V) = a - 1 ∨ w0' (y : V) = a - b ∨
                  w0' (y : V) = 1 + a - b := by
          intro H hH_dim
          let _ : Fintype ↥H := Subtype.fintype (· ∈ H)
          have hH_m : Module.finrank (ZMod 2) ↥H = m := by omega
          exact classify_step_ih_on_hyperplane hℓ (by omega) hf'_bool hw' w0' hw0'_nz
            (fun hf'b hf'd ↦ ih hH_m hℓ (by omega) hf'b hf'd)
        have hpos_all' : ∀ H : Submodule (ZMod 2) V,
            Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V →
            HyperplanePos w0' b H := by
          intro H hH_dim
          rcases hdich' H hH_dim with hpos | hneg
          · exact hpos
          · exfalso
            have hH_ne : H ≠ ⊥ := fun hbot ↦ by
              have : Module.finrank (ZMod 2) H = 0 := by rw [hbot, finrank_bot]
              omega
            obtain ⟨y, hyH, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_ne
            have hy_pos : w0' y = 0 ∨ w0' y = 1 ∨ w0' y = b ∨ w0' y = b - 1 := by
              rw [hw0'_nz hy0]; exact hw'_vals y hy0
            exact pos_disjoint_neg ha_pos ha_lt_b hb_le hy_pos
              (hneg ⟨y, hyH⟩ (fun h ↦ hy0 (congrArg Subtype.val h)))
        obtain ⟨h, hh_rel, hh_form⟩ :=
          classify_of_pos_weights (by omega) hℓ hw' w0' hw0'_zero hw0'_nz hpos_all' hw'_vals
        refine ⟨h, ?_, hh_form⟩
        rcases hh_rel with rfl | rfl
        · exact Or.inr rfl
        · left
          ext A
          change 1 - (1 - f A) = f A
          ring
    intro V _ _ _ hV ℓ hℓ hℓm f hf_bool hf_deg
    by_cases hℓ3 : ℓ + 3 ≤ m + 1
    · exact hcodim_ge3 hV hℓ hℓ3 hf_bool hf_deg
    · have hℓ_eq : ℓ + 2 = m + 1 := by omega
      classical
      let _ : Fintype (Module.Dual (ZMod 2) V) :=
        @Fintype.ofFinite _
          (Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) V → V → ZMod 2)
            DFunLike.coe_injective)
      have hV_dual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) V) = m + 1 := by
        rw [Subspace.dual_finrank_eq, hV]
      have hk_le : ℓ ≤ Module.finrank (ZMod 2) V := by omega
      have hℓ'_eq : Module.finrank (ZMod 2) V - ℓ = 2 := by omega
      let g : Space (ZMod 2) (Module.Dual (ZMod 2) V) (Module.finrank (ZMod 2) V - ℓ) :=
        dualSpaceMap ℓ hk_le f
      have hg_bool : ∀ B, g B = 0 ∨ g B = 1 :=
        (dualSpaceMap_zero_or_one_iff hk_le f).mpr hf_bool
      have hg_deg : g ∈ inclSubspace (Module.finrank (ZMod 2) V - ℓ) 1 :=
        dualSpaceMap_mem_inclSubspace_one (by omega : ℓ + 1 ≤ Module.finrank (ZMod 2) V) hf_deg
      obtain ⟨h', hh'_rel, hh'_form⟩ := hcodim_ge3 hV_dual (by omega) (by omega) hg_bool hg_deg
      refine ⟨(dualSpaceMap ℓ hk_le).symm h', ?_, ?_⟩
      · rcases hh'_rel with rfl | rfl
        · exact Or.inl ((dualSpaceMap ℓ hk_le).symm_apply_apply f)
        · right
          rw [dualSpaceMap_symm_one_sub, (dualSpaceMap ℓ hk_le).symm_apply_apply]
      · rcases hh'_form with rfl | ⟨φ, hφ0, rfl⟩ | ⟨Λ, hΛ, rfl⟩ | ⟨φ, Λ, hΛ, hφΛ, rfl⟩
        · exact Or.inl (map_zero _)
        · right; right; left
          obtain ⟨hW_dim, hmap⟩ := dualSpaceMap_symm_pointIndicator hk_le hφ0
          exact ⟨LinearMap.ker φ, hW_dim, hmap⟩
        · right; left
          obtain ⟨x, hx0, hmap⟩ := dualSpaceMap_symm_hyperplaneIndicator hk_le hΛ
          exact ⟨x, hx0, hmap⟩
        · right; right; right
          exact dualSpaceMap_symm_point_add_hyperplaneIndicator hk_le hΛ hφΛ

end InductiveClassification

end GrassmannScheme

public section

namespace GrassmannScheme

/-- **Filmus–Ihringer degree-$1$ Boolean classification on the binary Grassmann scheme**:
for every $\ell \ge 2$ and finite-dimensional $\mathbb{F}_2$-vector space $V$ with
$\ell + 2 \le \dim_{\mathbb{F}_2} V$, every $\{0, 1\}$-valued function $f$ in the degree-$1$
inclusion subspace `GrassmannScheme.inclSubspace ℓ 1` satisfies (up to replacing $f$ by its Boolean
complement $\mathbf{1} - f$) one of the four canonical forms: $0$, a point indicator
`pointIndicator x ℓ` ($x \ne 0$), a hyperplane indicator `hyperplaneIndicator W ℓ`
($\dim_{\mathbb{F}_2} W + 1 = \dim_{\mathbb{F}_2} V$), or a disjoint sum
`pointIndicator x ℓ + hyperplaneIndicator W ℓ` ($x \notin W$). -/
theorem boolean_degree_one_classification {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓn : ℓ + 2 ≤ Module.finrank (ZMod 2) V) {f : Space (ZMod 2) V ℓ}
    (hf_bool : ∀ A, f A = 0 ∨ f A = 1) (hf_deg : f ∈ inclSubspace ℓ 1) :
    ∃ h : Space (ZMod 2) V ℓ,
      (h = f ∨ h = WithLp.toLp 2 (fun L ↦ 1 - f L)) ∧
      (h = 0 ∨
        (∃ x : V, x ≠ 0 ∧ h = pointIndicator x ℓ) ∨
        (∃ W : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          h = hyperplaneIndicator W ℓ) ∨
        (∃ (x : V) (W : Submodule (ZMod 2) V),
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          x ∉ W ∧
          h = pointIndicator x ℓ + hyperplaneIndicator W ℓ)) :=
  classification_of_finrank (Module.finrank (ZMod 2) V) (by omega) rfl hℓ hℓn hf_bool hf_deg

end GrassmannScheme
