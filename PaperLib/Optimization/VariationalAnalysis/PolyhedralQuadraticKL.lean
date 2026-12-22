/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Finite Pointwise Infima and Polyhedral–Quadratic Łojasiewicz Exponents

Variational principles for local R-linear convergence (`θ = 1 / 2`) on nonconvex piecewise
polyhedral–quadratic programs (Luo–Tseng 1992; Li–Pong 2018):
1. **Finite pointwise infima**: `erealFinsetInf`, `erealActiveMinSet`, lower semicontinuity, active
   subdifferential inclusions, and transfer of `HasSubdiffLojasiewiczAt`.
2. **Self-adjoint quadratics on polyhedra and unions**: `selfAdjointQuad`, Carathéodory KKT slices,
   and `HasSubdiffLojasiewiczAt` with exponent `1 / 2` on convex polyhedra and finite unions.
3. **Witnesses**: `-‖x‖ ^ 2` on a nonconvex cross union in `EuclideanSpace ℝ (Fin 2)` vs failure of
   exponent `1 / 2` for `charIndicator (Set.Icc (-1) 1) + x ^ 4` on `ℝ`.

## Main declarations (`namespace VariationalAnalysis`)

- `erealFinsetInf`, `erealActiveMinSet`, `lowerSemicontinuous_erealFinsetInf`,
  `frechetSubdiff_erealFinsetInf_subset`, `limitingSubdiff_erealFinsetInf_subset`,
  `hasSubdiffLojasiewiczAt_erealFinsetInf`.
- `selfAdjointQuad`, `hasFDerivAt_selfAdjointQuad`, `hasGradientAt_selfAdjointQuad`,
  `selfAdjointQuad_sub_eq_taylor`, `selfAdjointQuad_sub_eq_half_inner_add`.
- `polyhedralActiveSlice`, `isConvexPolyhedron_polyhedralActiveSlice`, `polyhedralKKTSlice`,
  `exists_linearIndependent_kkt_of_mem_limitingSubdiff_halfspace`,
  `selfAdjointQuad_eq_of_mem_polyhedralKKTSlice`,
  `abs_selfAdjointQuad_sub_le_of_mem_polyhedralKKTSlice`.
- `charIndicator_add_coe_ne_bot`, `charIndicator_biUnion_add_eq_erealFinsetInf`,
  `lowerSemicontinuous_charIndicator_add_selfAdjointQuad`,
  `hasSubdiffLojasiewiczAt_charIndicator_polyhedron_add_selfAdjointQuad`,
  `isSubdiffKLFun_charIndicator_polyhedron_add_selfAdjointQuad`,
  `lowerSemicontinuous_charIndicator_biUnion_polyhedron_add_selfAdjointQuad`,
  `hasSubdiffLojasiewiczAt_charIndicator_biUnion_polyhedron_add_selfAdjointQuad`,
  `isSubdiffKLFun_charIndicator_biUnion_polyhedron_add_selfAdjointQuad`.
- `exists_nonconvex_biUnion_polyhedron_concave_quad_lojasiewicz_half`,
  `not_hasSubdiffLojasiewiczAt_charIndicator_Icc_add_pow_four_half`.

## References

* Kazuhiro Sato, Akiko Takeda, *Controllability maximization of large-scale systems using
  projected gradient method*, arXiv:2002.04262 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace VariationalAnalysis

private lemma exists_pos_le_finset {α : Type*} (s : Finset α) {a : ℝ} (ha : 0 < a)
    {f : α → ℝ} (hf : ∀ x ∈ s, 0 < f x) : ∃ m > (0 : ℝ), m ≤ a ∧ ∀ x ∈ s, m ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a, ha, le_rfl, by simp⟩
  | insert x s _ ih =>
    obtain ⟨m, hm, hma, hms⟩ := ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    refine ⟨min (f x) m, lt_min (hf x (Finset.mem_insert_self x s)) hm,
      (min_le_right _ _).trans hma, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hys
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hms y hys)

private lemma exists_add_pos_coe_lt_of_coe_lt {v : ℝ} {u : EReal} (h : (v : EReal) < u) :
    ∃ d > (0 : ℝ), ((v + d : ℝ) : EReal) < u := by
  by_cases htop : u = ⊤
  · exact ⟨1, zero_lt_one, htop ▸ EReal.coe_lt_top (v + 1)⟩
  · have hbot : u ≠ ⊥ := fun hb ↦ not_lt_bot (hb ▸ h)
    have hlt : v < u.toReal := by
      have h' := h; conv_rhs at h' => rw [← EReal.coe_toReal htop hbot]
      exact EReal.coe_lt_coe_iff.1 h'
    refine ⟨(u.toReal - v) / 2, by linarith, ?_⟩
    conv_rhs => rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.2 (by linarith)

/-! ### Finite Pointwise Infimum, Subdifferentials, and Łojasiewicz Exponents -/

section FiniteMinBasic

variable {ι E : Type*}

/-- The finite pointwise infimum `x ↦ inf_{i ∈ I} Φ i x` over `I : Finset ι`. -/
def erealFinsetInf (I : Finset ι) (Φ : ι → E → EReal) (x : E) : EReal := I.inf fun i ↦ Φ i x

/-- Definitional unfolding of `VariationalAnalysis.erealFinsetInf`. -/
theorem erealFinsetInf_def (I : Finset ι) (Φ : ι → E → EReal) (x : E) :
    erealFinsetInf I Φ x = I.inf fun i ↦ Φ i x := rfl

@[simp, grind =] theorem erealFinsetInf_empty (Φ : ι → E → EReal) (x : E) :
    erealFinsetInf ∅ Φ x = ⊤ := Finset.inf_empty

@[simp, grind =] theorem erealFinsetInf_singleton (i : ι) (Φ : ι → E → EReal) (x : E) :
    erealFinsetInf {i} Φ x = Φ i x := Finset.inf_singleton

/-- Every member `i ∈ I` bounds `erealFinsetInf I Φ x` from above. -/
theorem erealFinsetInf_le_of_mem {I : Finset ι} {Φ : ι → E → EReal} {i : ι} (hi : i ∈ I) (x : E) :
    erealFinsetInf I Φ x ≤ Φ i x := Finset.inf_le hi

/-- Lower-bound characterization of `erealFinsetInf`. -/
theorem le_erealFinsetInf_iff {I : Finset ι} {Φ : ι → E → EReal} {x : E} {a : EReal} :
    a ≤ erealFinsetInf I Φ x ↔ ∀ i ∈ I, a ≤ Φ i x := Finset.le_inf_iff

/-- Attainment of `erealFinsetInf` on any nonempty finite index set `I`. -/
theorem exists_mem_erealFinsetInf_eq {I : Finset ι} (hI : I.Nonempty) (Φ : ι → E → EReal) (x : E) :
    ∃ i ∈ I, Φ i x = erealFinsetInf I Φ x :=
  let ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf I hI fun j ↦ Φ j x; ⟨i, hi, heq.symm⟩

/-- If `erealFinsetInf I Φ x ≠ ⊤`, then `I` is nonempty. -/
theorem nonempty_of_erealFinsetInf_ne_top {I : Finset ι} {Φ : ι → E → EReal} {x : E}
    (h : erealFinsetInf I Φ x ≠ ⊤) : I.Nonempty :=
  Finset.ne_empty_iff_nonempty.1 fun h0 ↦ h (by simp [h0])

/-- If `Φ i x ≠ ⊥` for every `i ∈ I`, then `erealFinsetInf I Φ x ≠ ⊥`. -/
theorem erealFinsetInf_ne_bot {I : Finset ι} {Φ : ι → E → EReal} {x : E}
    (h : ∀ i ∈ I, Φ i x ≠ ⊥) : erealFinsetInf I Φ x ≠ ⊥ := by
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi, heq⟩ := exists_mem_erealFinsetInf_eq hI Φ x; exact heq ▸ h i hi
  · rw [Finset.not_nonempty_iff_eq_empty.1 hI]; simp

/-- The active minimizer index set `{i ∈ I | Φ i x = erealFinsetInf I Φ x}` at `x : E`. -/
def erealActiveMinSet (I : Finset ι) (Φ : ι → E → EReal) (x : E) : Set ι :=
  {i ∈ (I : Set ι) | Φ i x = erealFinsetInf I Φ x}

/-- Definitional unfolding of `VariationalAnalysis.erealActiveMinSet`. -/
theorem erealActiveMinSet_def (I : Finset ι) (Φ : ι → E → EReal) (x : E) :
    erealActiveMinSet I Φ x = {i ∈ (I : Set ι) | Φ i x = erealFinsetInf I Φ x} := rfl

@[simp, grind =] theorem mem_erealActiveMinSet_iff {I : Finset ι} {Φ : ι → E → EReal}
    {x : E} {i : ι} : i ∈ erealActiveMinSet I Φ x ↔ i ∈ I ∧ Φ i x = erealFinsetInf I Φ x := Iff.rfl

/-- Every active index in `erealActiveMinSet I Φ x` belongs to `I`. -/
theorem erealActiveMinSet_subset (I : Finset ι) (Φ : ι → E → EReal) (x : E) :
    erealActiveMinSet I Φ x ⊆ (I : Set ι) := fun _ h ↦ h.1

/-- The active minimizer index set `erealActiveMinSet I Φ x` is finite. -/
theorem finite_erealActiveMinSet (I : Finset ι) (Φ : ι → E → EReal) (x : E) :
    (erealActiveMinSet I Φ x).Finite := I.finite_toSet.subset (erealActiveMinSet_subset I Φ x)

/-- Whenever `I` is nonempty, `erealActiveMinSet I Φ x` is nonempty at every `x : E`. -/
theorem nonempty_erealActiveMinSet {I : Finset ι} (hI : I.Nonempty) (Φ : ι → E → EReal) (x : E) :
    (erealActiveMinSet I Φ x).Nonempty :=
  let ⟨i, hi, heq⟩ := exists_mem_erealFinsetInf_eq hI Φ x; ⟨i, hi, heq⟩

/-- Adding a finite real scalar to `charIndicator S x` never yields `⊥`. -/
theorem charIndicator_add_coe_ne_bot (S : Set E) (v : ℝ) (x : E) :
    charIndicator S x + (v : EReal) ≠ ⊥ := by simp

/-- Adding `g` to `charIndicator (⋃ i ∈ I, P i)` equals the finite pointwise infimum
`erealFinsetInf I (fun i y ↦ charIndicator (P i) y + g y)`. -/
theorem charIndicator_biUnion_add_eq_erealFinsetInf
    (I : Finset ι) (P : ι → Set E) (g : E → ℝ) (x : E) :
    charIndicator (⋃ i ∈ I, P i) x + (g x : EReal) =
      erealFinsetInf I (fun i y ↦ charIndicator (P i) y + (g y : EReal)) x := by
  by_cases hx : x ∈ ⋃ i ∈ I, P i
  · obtain ⟨i₀, hi₀I, hxi₀⟩ := Set.mem_iUnion₂.1 hx
    rw [charIndicator_of_mem hx, zero_add]
    exact le_antisymm (le_erealFinsetInf_iff.2 fun i _ ↦
      le_add_of_nonneg_left (charIndicator_nonneg (P i) x))
      (by simpa [charIndicator_of_mem hxi₀] using
        erealFinsetInf_le_of_mem (Φ := fun i y ↦ charIndicator (P i) y + (g y : EReal)) hi₀I x)
  · rw [charIndicator_of_notMem hx, EReal.top_add_coe]
    refine (top_le_iff.1 (le_erealFinsetInf_iff.2 fun i hiI ↦ ?_)).symm
    simp [charIndicator_of_notMem fun hxi ↦ hx (Set.mem_iUnion₂.2 ⟨i, hiI, hxi⟩)]

private lemma lowerSemicontinuousAt_erealFinsetInf [TopologicalSpace E]
    {I : Finset ι} {Φ : ι → E → EReal} {x : E} (h : ∀ i ∈ I, LowerSemicontinuousAt (Φ i) x) :
    LowerSemicontinuousAt (erealFinsetInf I Φ) x := fun a ha ↦ by
  by_cases hI : I.Nonempty
  · filter_upwards [(Filter.eventually_all_finset I).2 fun i hi ↦
      h i hi a (ha.trans_le (erealFinsetInf_le_of_mem hi x))] with y hy
    obtain ⟨i, hi, heq⟩ := exists_mem_erealFinsetInf_eq hI Φ y; exact heq ▸ hy i hi
  · rw [Finset.not_nonempty_iff_eq_empty.1 hI] at ha ⊢
    exact Eventually.of_forall fun _ ↦ by simpa using ha

/-- Global lower semicontinuity is preserved by finite pointwise infima. -/
theorem lowerSemicontinuous_erealFinsetInf [TopologicalSpace E]
    {I : Finset ι} {Φ : ι → E → EReal} (h : ∀ i ∈ I, LowerSemicontinuous (Φ i)) :
    LowerSemicontinuous (erealFinsetInf I Φ) :=
  fun x ↦ lowerSemicontinuousAt_erealFinsetInf fun i hi ↦ (h i hi) x

end FiniteMinBasic

section FiniteMinSubdiff

variable {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_strictMono_const_of_forall_mem_finset {I : Finset ι} {idx : ℕ → ι}
    (hmem : ∀ n, idx n ∈ I) : ∃ i₀ ∈ I, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, idx (φ k) = i₀ := by
  obtain ⟨⟨i₀, hi₀⟩, hinf⟩ := Finite.exists_infinite_fiber fun n : ℕ ↦ (⟨idx n, hmem n⟩ : I)
  have hS : {n : ℕ | idx n = i₀}.Infinite :=
    (Set.infinite_coe_iff.1 hinf).mono fun _ hn ↦ congrArg Subtype.val (Set.mem_preimage.1 hn)
  obtain ⟨n₀, hn₀⟩ := hS.nonempty
  choose nxt hnxt_gt hnxt_eq using fun m : ℕ ↦
    let ⟨n, hnS, hgt⟩ := hS.exists_gt m; (⟨n, hgt, hnS⟩ : ∃ n > m, idx n = i₀)
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k n₀ fun _ prev ↦ nxt prev
  refine ⟨i₀, hi₀, φ, strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k), fun k ↦ ?_⟩
  cases k with | zero => exact hn₀ | succ k => exact hnxt_eq (φ k)

/-- Active-index Fréchet subdifferential inclusion for `erealFinsetInf`. -/
theorem frechetSubdiff_erealFinsetInf_subset {I : Finset ι} {Φ : ι → E → EReal}
    {x : E} {i : ι} (hi : i ∈ erealActiveMinSet I Φ x) :
    frechetSubdiff (erealFinsetInf I Φ) x ⊆ frechetSubdiff (Φ i) x := fun _ hξ ↦ by
  rcases mem_frechetSubdiff_iff.1 hξ with ⟨hbot, htop, hsub⟩
  refine mem_frechetSubdiff_iff.2 ⟨hi.2.symm ▸ hbot, hi.2.symm ▸ htop, fun ε hε ↦ ?_⟩
  filter_upwards [hsub ε hε] with y hy; exact hi.2 ▸ hy.trans (erealFinsetInf_le_of_mem hi.1 y)

/-- **Limiting subdifferential active-union inclusion** for `erealFinsetInf`. -/
theorem limitingSubdiff_erealFinsetInf_subset {I : Finset ι} {Φ : ι → E → EReal} {x : E}
    (hlsc : ∀ i ∈ I, LowerSemicontinuousAt (Φ i) x) :
    limitingSubdiff (erealFinsetInf I Φ) x ⊆
      ⋃ i ∈ erealActiveMinSet I Φ x, limitingSubdiff (Φ i) x := fun ξ hξ ↦ by
  rcases mem_limitingSubdiff_iff.1 hξ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  choose idx hidx using fun n ↦
    nonempty_erealActiveMinSet (nonempty_of_erealFinsetInf_ne_top htop) Φ (u n)
  obtain ⟨i₀, hi₀I, φ, hφ_mono, hφ_eq⟩ :=
    exists_strictMono_const_of_forall_mem_finset fun n ↦ (hidx n).1
  have hval_sub := hval.comp hφ_mono.tendsto_atTop
  have hu_sub := hu.comp hφ_mono.tendsto_atTop
  have hactive_x : Φ i₀ x = erealFinsetInf I Φ x := by
    refine le_antisymm ?_ (erealFinsetInf_le_of_mem hi₀I x)
    by_contra! hlt
    set v₀ : ℝ := (erealFinsetInf I Φ x).toReal
    obtain ⟨d, hd_pos, hd_lt⟩ := exists_add_pos_coe_lt_of_coe_lt
      (by rw [EReal.coe_toReal htop hbot]; exact hlt : (v₀ : EReal) < Φ i₀ x)
    have hev : ∀ᶠ k in atTop, v₀ + d ≤ (erealFinsetInf I Φ (u (φ k))).toReal := by
      filter_upwards [hu_sub.eventually (hlsc i₀ hi₀I (v₀ + d) hd_lt)] with k hk
      have hk' : ((v₀ + d : ℝ) : EReal) < erealFinsetInf I Φ (u (φ k)) :=
        (hφ_eq k ▸ (hidx (φ k)).2) ▸ hk
      have hfk := mem_frechetSubdiff_iff.1 (hmem (φ k))
      conv_rhs at hk' => rw [← EReal.coe_toReal hfk.2.1 hfk.1]
      exact (EReal.coe_lt_coe_iff.1 hk').le
    linarith [ge_of_tendsto hval_sub hev]
  refine Set.mem_iUnion₂.2 ⟨i₀, ⟨hi₀I, hactive_x⟩, mem_limitingSubdiff_iff.2
    ⟨hactive_x.symm ▸ hbot, hactive_x.symm ▸ htop, fun k ↦ u (φ k), fun k ↦ η (φ k),
      fun k ↦ frechetSubdiff_erealFinsetInf_subset (hφ_eq k ▸ hidx (φ k)) (hmem (φ k)),
      hu_sub, hactive_x ▸ hval_sub.congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [show Φ i₀ (u (φ k)) = erealFinsetInf I Φ (u (φ k)) from hφ_eq k ▸ (hidx (φ k)).2],
      hη.comp hφ_mono.tendsto_atTop⟩⟩

end FiniteMinSubdiff

/-- **Łojasiewicz exponent of a finite pointwise infimum** (Li–Pong 2018): if every `Φ i` (`i ∈ I`)
is lower semicontinuous, `erealFinsetInf I Φ xBar` is finite, and every active `Φ i` at `xBar`
satisfies `HasSubdiffLojasiewiczAt (Φ i) xBar θ`, then `erealFinsetInf I Φ` satisfies
`HasSubdiffLojasiewiczAt (erealFinsetInf I Φ) xBar θ`. -/
theorem hasSubdiffLojasiewiczAt_erealFinsetInf {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Finset ι} {Φ : ι → E → EReal} {xBar : E} {θ : ℝ}
    (hlsc : ∀ i ∈ I, LowerSemicontinuous (Φ i))
    (hbot : erealFinsetInf I Φ xBar ≠ ⊥) (htop : erealFinsetInf I Φ xBar ≠ ⊤)
    (hactive : ∀ i ∈ erealActiveMinSet I Φ xBar, HasSubdiffLojasiewiczAt (Φ i) xBar θ) :
    HasSubdiffLojasiewiczAt (erealFinsetInf I Φ) xBar θ := by
  classical
  set vBar : ℝ := (erealFinsetInf I Φ xBar).toReal
  have hvBar_coe : (vBar : EReal) = erealFinsetInf I Φ xBar := EReal.coe_toReal htop hbot
  let A : Finset ι := I.filter fun i ↦ Φ i xBar = erealFinsetInf I Φ xBar
  let B : Finset ι := I \ A
  have hmemA_iff : ∀ i, i ∈ A ↔ i ∈ erealActiveMinSet I Φ xBar := by simp [A]
  obtain ⟨i₀, hi₀_act⟩ := nonempty_erealActiveMinSet (nonempty_of_erealFinsetInf_ne_top htop) Φ xBar
  have hθ := (hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 (hactive i₀ hi₀_act)).1
  have hexA : ∀ ia : A, ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ y ∈ U, Φ ia.val y ≠ ⊥ → Φ ia.val y ≠ ⊤ → (Φ ia.val y).toReal ∈ Set.Ioo vBar (vBar + η) →
        ∀ ξ ∈ limitingSubdiff (Φ ia.val) y, c * ((Φ ia.val y).toReal - vBar) ^ θ ≤ ‖ξ‖ :=
            fun ia ↦ by
    have hact := (hmemA_iff ia.val).1 ia.property
    obtain ⟨_, _, _, U, hU, η, hη, c, hc, hkl⟩ :=
      hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 (hactive ia.val hact)
    rw [hact.2] at hkl; exact ⟨U, hU, η, hη, c, hc, hkl⟩
  choose UA hUA ηA hηA_pos cA hcA_pos hklA using hexA
  have hexB : ∀ jb : B, ∃ d > (0 : ℝ), ∃ V ∈ 𝓝 xBar,
      ∀ y ∈ V, ((vBar + d : ℝ) : EReal) < Φ jb.val y := fun jb ↦ by
    have hjb := Finset.mem_sdiff.1 jb.property
    have hne : Φ jb.val xBar ≠ erealFinsetInf I Φ xBar := fun heq ↦
      hjb.2 (Finset.mem_filter.2 ⟨hjb.1, heq⟩)
    obtain ⟨d, hd_pos, hd_lt⟩ := exists_add_pos_coe_lt_of_coe_lt
      (hvBar_coe.symm ▸ lt_of_le_of_ne (erealFinsetInf_le_of_mem hjb.1 xBar) hne.symm)
    exact ⟨d, hd_pos, {y : E | ((vBar + d : ℝ) : EReal) < Φ jb.val y},
      (hlsc jb.val hjb.1).lowerSemicontinuousAt xBar _ hd_lt, fun _ hy ↦ hy⟩
  choose dB hdB_pos VB hVB hsepB using hexB
  let i₀A : A := ⟨i₀, (hmemA_iff i₀).2 hi₀_act⟩
  obtain ⟨c₀, hc₀_pos, _, hc₀_le⟩ := exists_pos_le_finset .univ (hcA_pos i₀A) fun ia _ ↦ hcA_pos ia
  obtain ⟨η₁, hη₁_pos, _, hη₁_le⟩ := exists_pos_le_finset .univ (hηA_pos i₀A) fun ia _ ↦ hηA_pos ia
  obtain ⟨η₀, hη₀_pos, hη₀_le_η₁, hη₀_le_B⟩ :=
    exists_pos_le_finset .univ hη₁_pos fun jb _ ↦ hdB_pos jb
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hθ, hbot, htop, (⋂ ia : A, UA ia) ∩ (⋂ jb : B, VB jb),
    Filter.inter_mem (Filter.iInter_mem.2 hUA) (Filter.iInter_mem.2 hVB),
    η₀, hη₀_pos, c₀, hc₀_pos, fun y hyU₀ hybot hytop hyval ξ hξ ↦ ?_⟩
  obtain ⟨i, hi_act, hξ_i⟩ := Set.mem_iUnion₂.1
    (limitingSubdiff_erealFinsetInf_subset (fun k hk ↦ (hlsc k hk).lowerSemicontinuousAt y) hξ)
  have hiA : i ∈ A := by
    by_contra hi_notA
    let jb : B := ⟨i, Finset.mem_sdiff.2 ⟨hi_act.1, hi_notA⟩⟩
    have hlow : ((vBar + dB jb : ℝ) : EReal) < erealFinsetInf I Φ y :=
      hi_act.2 ▸ hsepB jb y (Set.mem_iInter.1 hyU₀.2 jb)
    conv_rhs at hlow => rw [← EReal.coe_toReal hytop hybot]
    linarith [EReal.coe_lt_coe_iff.1 hlow, hyval.2, hη₀_le_B jb (Finset.mem_univ jb)]
  let ia : A := ⟨i, hiA⟩
  have hyval_i : (Φ ia.val y).toReal ∈ Set.Ioo vBar (vBar + ηA ia) := by
    change (Φ i y).toReal ∈ Set.Ioo vBar (vBar + ηA ia); rw [hi_act.2]
    exact ⟨hyval.1, by linarith [hyval.2, hη₀_le_η₁, hη₁_le ia (Finset.mem_univ ia)]⟩
  have hkl_i := hklA ia y (Set.mem_iInter.1 hyU₀.1 ia) (hi_act.2 ▸ hybot) (hi_act.2 ▸ hytop)
    hyval_i ξ hξ_i
  change cA ia * ((Φ i y).toReal - vBar) ^ θ ≤ ‖ξ‖ at hkl_i; rw [hi_act.2] at hkl_i
  exact (mul_le_mul_of_nonneg_right (hc₀_le ia (Finset.mem_univ ia))
    (Real.rpow_nonneg (sub_pos.2 hyval.1).le θ)).trans hkl_i

/-! ### Self-Adjoint Quadratic Functionals and Active-Face KKT Constancy -/

section SelfAdjointQuad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic functional `x ↦ (1 / 2) * ⟪x, Q x⟫_ℝ + ⟪q₁, x⟫_ℝ + q₀`. -/
def selfAdjointQuad (Q : E →L[ℝ] E) (q₁ : E) (q₀ : ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ + ⟪q₁, x⟫_ℝ + q₀

/-- Definitional unfolding of `VariationalAnalysis.selfAdjointQuad`. -/
theorem selfAdjointQuad_def (Q : E →L[ℝ] E) (q₁ : E) (q₀ : ℝ) (x : E) :
    selfAdjointQuad Q q₁ q₀ x = (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ + ⟪q₁, x⟫_ℝ + q₀ := rfl

@[simp, grind =] theorem selfAdjointQuad_zero (Q : E →L[ℝ] E) (q₁ : E) (q₀ : ℝ) :
    selfAdjointQuad Q q₁ q₀ 0 = q₀ := by simp [selfAdjointQuad]

/-- Continuity of `selfAdjointQuad Q q₁ q₀`. -/
theorem continuous_selfAdjointQuad (Q : E →L[ℝ] E) (q₁ : E) (q₀ : ℝ) :
    Continuous (selfAdjointQuad Q q₁ q₀) :=
  ((continuous_const.mul (continuous_id.inner Q.continuous)).add
    (continuous_const.inner continuous_id)).add continuous_const

/-- Smoothness (`ContDiff ℝ n`) of `selfAdjointQuad Q q₁ q₀`. -/
theorem contDiff_selfAdjointQuad {n : WithTop ℕ∞} (Q : E →L[ℝ] E) (q₁ : E) (q₀ : ℝ) :
    ContDiff ℝ n (selfAdjointQuad Q q₁ q₀) :=
  ((contDiff_const.mul (isBoundedBilinearMap_inner.contDiff.comp (contDiff_id.prodMk Q.contDiff)))
    |>.add (isBoundedBilinearMap_inner.contDiff.comp (contDiff_const.prodMk contDiff_id))).add
    contDiff_const

/-- Exact second-order Taylor expansion of `selfAdjointQuad` when `Q` is self-adjoint. -/
theorem selfAdjointQuad_sub_eq_taylor {Q : E →L[ℝ] E} (q₁ : E) (q₀ : ℝ)
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) (x y : E) :
    selfAdjointQuad Q q₁ q₀ y - selfAdjointQuad Q q₁ q₀ x =
      ⟪Q x + q₁, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, Q (y - x)⟫_ℝ := by
  have hyx : ⟪x, Q y⟫_ℝ = ⟪y, Q x⟫_ℝ := by rw [← hQ x y, real_inner_comm]
  simp only [selfAdjointQuad, map_sub, inner_add_left, inner_sub_left, inner_sub_right]
  rw [hyx, real_inner_comm (Q x) y, real_inner_comm (Q x) x]; ring

/-- Midpoint gradient-difference identity for `selfAdjointQuad` when `Q` is self-adjoint. -/
theorem selfAdjointQuad_sub_eq_half_inner_add {Q : E →L[ℝ] E} (q₁ : E) (q₀ : ℝ)
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) (x y : E) :
    selfAdjointQuad Q q₁ q₀ y - selfAdjointQuad Q q₁ q₀ x =
      (1 / 2 : ℝ) * ⟪(Q x + q₁) + (Q y + q₁), y - x⟫_ℝ := by
  rw [selfAdjointQuad_sub_eq_taylor q₁ q₀ hQ x y,
    show Q y = Q x + Q (y - x) by rw [map_sub, add_sub_cancel],
    show (Q x + q₁) + (Q x + Q (y - x) + q₁) = (Q x + q₁) + (Q x + q₁) + Q (y - x) by abel]
  simp only [inner_add_left]; rw [real_inner_comm (Q (y - x)) (y - x)]; ring

/-- Fréchet derivative of `selfAdjointQuad Q q₁ q₀` when `Q` is self-adjoint. -/
theorem hasFDerivAt_selfAdjointQuad {Q : E →L[ℝ] E} {q₁ : E} {q₀ : ℝ}
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) (x : E) :
    HasFDerivAt (selfAdjointQuad Q q₁ q₀) (innerSL ℝ (Q x + q₁)) x := by
  have hquad : HasFDerivAt (fun z : E ↦ ⟪z, Q z⟫_ℝ)
      ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).deriv (x, Q x) ∘L
        ((ContinuousLinearMap.id ℝ E).prod Q)) x := by
    simpa [Function.comp_def] using
      ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).hasFDerivAt (x, Q x)).comp x
        ((hasFDerivAt_id x).prodMk Q.hasFDerivAt)
  refine (((hquad.const_mul (1 / 2 : ℝ)).add (innerSL ℝ q₁).hasFDerivAt).add_const q₀).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply, innerSL_apply_apply,
    smul_eq_mul, inner_add_left]
  change (1 / 2 : ℝ) * (⟪x, Q v⟫_ℝ + ⟪v, Q x⟫_ℝ) + ⟪q₁, v⟫_ℝ = ⟪Q x, v⟫_ℝ + ⟪q₁, v⟫_ℝ
  rw [← hQ x v, real_inner_comm v (Q x)]; ring

/-- Hilbert-space gradient of `selfAdjointQuad Q q₁ q₀` when `Q` is self-adjoint. -/
theorem hasGradientAt_selfAdjointQuad [CompleteSpace E] {Q : E →L[ℝ] E} {q₁ : E} {q₀ : ℝ}
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) (x : E) :
    HasGradientAt (selfAdjointQuad Q q₁ q₀) (Q x + q₁) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (show InnerProductSpace.toDual ℝ E (Q x + q₁) = innerSL ℝ (Q x + q₁) by ext v; simp) ▸
    hasFDerivAt_selfAdjointQuad hQ x

end SelfAdjointQuad

section ActiveFaceKKT

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Active-face multiplier polyhedron `P_J ⊆ WithLp 2 (E × EuclideanSpace ℝ J)`. -/
def polyhedralActiveSlice (a : ι → E) (b : ι → ℝ) (J : Finset ι) :
    Set (WithLp 2 (E × EuclideanSpace ℝ J)) :=
  {p | (∀ i, ⟪a i, p.fst⟫_ℝ ≤ b i) ∧ (∀ j : J, ⟪a j.val, p.fst⟫_ℝ = b j.val) ∧ ∀ j : J, 0 ≤ p.snd j}

/-- Definitional unfolding of `VariationalAnalysis.polyhedralActiveSlice`. -/
theorem polyhedralActiveSlice_def (a : ι → E) (b : ι → ℝ) (J : Finset ι) :
    polyhedralActiveSlice a b J = {p | (∀ i, ⟪a i, p.fst⟫_ℝ ≤ b i) ∧
      (∀ j : J, ⟪a j.val, p.fst⟫_ℝ = b j.val) ∧ ∀ j : J, 0 ≤ p.snd j} := rfl

@[simp, grind =] theorem mem_polyhedralActiveSlice_iff {a : ι → E} {b : ι → ℝ} {J : Finset ι}
    {p : WithLp 2 (E × EuclideanSpace ℝ J)} :
    p ∈ polyhedralActiveSlice a b J ↔ (∀ i, ⟪a i, p.fst⟫_ℝ ≤ b i) ∧
      (∀ j : J, ⟪a j.val, p.fst⟫_ℝ = b j.val) ∧ ∀ j : J, 0 ≤ p.snd j := Iff.rfl

/-- Whenever `ι` is finite, `polyhedralActiveSlice a b J` is a convex polyhedron. -/
theorem isConvexPolyhedron_polyhedralActiveSlice [Finite ι] (a : ι → E) (b : ι → ℝ)
    (J : Finset ι) : TauCeti.IsConvexPolyhedron (polyhedralActiveSlice a b J) := by
  let fstL := WithLp.fstL 2 ℝ E (EuclideanSpace ℝ J)
  let sndL := WithLp.sndL 2 ℝ E (EuclideanSpace ℝ J)
  have h₁ := (TauCeti.isConvexPolyhedron_halfspaceInter a b).preimage fstL.toContinuousAffineMap
  let g₂ : J → (WithLp 2 (E × EuclideanSpace ℝ J) →ᴬ[ℝ] ℝ) := fun j ↦
    ContinuousAffineMap.const ℝ _ (b j.val) -
        ((innerSL ℝ (a j.val)).comp fstL).toContinuousAffineMap
  let g₃ : J → (WithLp 2 (E × EuclideanSpace ℝ J) →ᴬ[ℝ] ℝ) := fun j ↦
    -((EuclideanSpace.proj j).comp sndL).toContinuousAffineMap
  convert (h₁.inter (TauCeti.isConvexPolyhedron_setOf_forall g₂)).inter
    (TauCeti.isConvexPolyhedron_setOf_forall g₃) using 1
  ext p; simp only [mem_polyhedralActiveSlice_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hf, ha, hn⟩ ↦ ⟨⟨hf, fun j ↦ ?_⟩, fun j ↦ ?_⟩,
    fun ⟨⟨hf, hge⟩, hn⟩ ↦ ⟨hf, fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · change b j.val - ⟪a j.val, p.fst⟫_ℝ ≤ 0; linarith [ha j]
  · change -p.snd j ≤ 0; linarith [hn j]
  · have hj : b j.val - ⟪a j.val, p.fst⟫_ℝ ≤ 0 := hge j; exact le_antisymm (hf j.val) (by linarith)
  · have hj : -p.snd j ≤ 0 := hn j; linarith

/-- KKT stationary slice `K_J ⊆ polyhedralActiveSlice a b J`. -/
def polyhedralKKTSlice (Q : E →L[ℝ] E) (q₁ : E) (a : ι → E) (b : ι → ℝ) (J : Finset ι) :
    Set (WithLp 2 (E × EuclideanSpace ℝ J)) :=
  {p ∈ polyhedralActiveSlice a b J | Q p.fst + ∑ j : J, p.snd j • a j.val = -q₁}

/-- Definitional unfolding of `VariationalAnalysis.polyhedralKKTSlice`. -/
theorem polyhedralKKTSlice_def (Q : E →L[ℝ] E) (q₁ : E) (a : ι → E) (b : ι → ℝ) (J : Finset ι) :
    polyhedralKKTSlice Q q₁ a b J =
      {p ∈ polyhedralActiveSlice a b J | Q p.fst + ∑ j : J, p.snd j • a j.val = -q₁} := rfl

@[simp, grind =] theorem mem_polyhedralKKTSlice_iff {Q : E →L[ℝ] E} {q₁ : E} {a : ι → E}
    {b : ι → ℝ} {J : Finset ι} {p : WithLp 2 (E × EuclideanSpace ℝ J)} :
    p ∈ polyhedralKKTSlice Q q₁ a b J ↔
      p ∈ polyhedralActiveSlice a b J ∧ Q p.fst + ∑ j : J, p.snd j • a j.val = -q₁ := Iff.rfl

/-- **Carathéodory subgradient decomposition** for `charIndicator P + selfAdjointQuad Q q₁ q₀`. -/
theorem exists_linearIndependent_kkt_of_mem_limitingSubdiff_halfspace
    [FiniteDimensional ℝ E] [Finite ι] {Q : E →L[ℝ] E} {q₁ : E} {q₀ : ℝ}
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) (a : ι → E) (b : ι → ℝ) {y : E}
    (hy : ∀ i, ⟪a i, y⟫_ℝ ≤ b i) {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff (fun x ↦ charIndicator {x : E | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} x +
      (selfAdjointQuad Q q₁ q₀ x : EReal)) y) :
    ∃ (J : Finset ι) (w : EuclideanSpace ℝ J),
      LinearIndependent ℝ (fun j : J ↦ a j.val) ∧ (∀ j : J, 0 ≤ w j) ∧
        (∀ j : J, ⟪a j.val, y⟫_ℝ = b j.val) ∧
        Q y + q₁ + ∑ j : J, w j • a j.val = (InnerProductSpace.toDual ℝ E).symm ξ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsub := (mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hasFDerivAt_selfAdjointQuad hQ y)
    (Eventually.of_forall fun z ↦ (hasFDerivAt_selfAdjointQuad hQ z).differentiableAt)
    (((contDiff_selfAdjointQuad Q q₁ q₀ (n := 1)).contDiffAt).continuousAt_fderiv
      one_ne_zero)).1 hξ
  set g : E := (InnerProductSpace.toDual ℝ E).symm ξ
  have htoDual : InnerProductSpace.toDual ℝ E (g - (Q y + q₁)) = ξ - innerSL ℝ (Q y + q₁) := by
    rw [map_sub, LinearIsometryEquiv.apply_symm_apply]; ext v; simp
  rw [← htoDual, toDual_mem_limitingSubdiff_iff_mem_subdifferential
    (convex_epigraph_charIndicator_iff.2 (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex),
    mem_subdifferential_charIndicator_iff (innerₗ E)] at hsub
  obtain ⟨c, hc_nonneg, hc_inact, hc_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero a b hy fun z hz ↦ by
      have hz' := hsub.2 z hz; rwa [innerₗ_apply_apply, real_inner_comm] at hz'
  obtain ⟨J₀, μ, hJ₀_li, hμ_nonneg, _, hμ_supp, hμ_sum⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc_nonneg hc_sum
  let J : Finset ι := J₀.filter fun i ↦ μ i ≠ 0
  have hJ_li : LinearIndependent ℝ (fun j : J ↦ a j.val) :=
    hJ₀_li.comp (fun j : J ↦ ⟨j.val, (Finset.mem_filter.1 j.property).1⟩) fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
  have hJ_act : ∀ j : J, ⟪a j.val, y⟫_ℝ = b j.val := fun j ↦
    le_antisymm (hy j.val) (not_lt.1 fun hlt ↦
      (Finset.mem_filter.1 j.property).2 (hμ_supp j.val (hc_inact j.val hlt)))
  let w : EuclideanSpace ℝ J := (WithLp.equiv 2 (J → ℝ)).symm fun j : J ↦ μ j.val
  have hw_sum : ∑ j : J, w j • a j.val = g - (Q y + q₁) := by
    change ∑ i : J, μ i.val • a i.val = g - (Q y + q₁)
    rw [Finset.sum_coe_sort J fun i ↦ μ i • a i, hμ_sum]
    exact Finset.sum_subset (Finset.filter_subset _ J₀) fun i hiJ₀ hiJ ↦ by
      simp [show μ i = 0 from by_contra fun hne ↦ hiJ (Finset.mem_filter.2 ⟨hiJ₀, hne⟩)]
  exact ⟨J, w, hJ_li, fun j ↦ hμ_nonneg j.val, hJ_act, by rw [hw_sum, add_sub_cancel]⟩

private lemma inner_grad_sub_eq_zero_of_kkt {Q : E →L[ℝ] E} {q₁ : E} {a : ι → E} {b : ι → ℝ}
    {J : Finset ι} {p pStar : WithLp 2 (E × EuclideanSpace ℝ J)}
    (hp : p ∈ polyhedralActiveSlice a b J) (hpStar : pStar ∈ polyhedralKKTSlice Q q₁ a b J) :
    ⟪Q pStar.fst + q₁, p.fst - pStar.fst⟫_ℝ = 0 := by
  have hkkt : Q pStar.fst + q₁ = -∑ j : J, pStar.snd j • a j.val := eq_neg_of_add_eq_zero_left <| by
    rw [show (Q pStar.fst + q₁) + ∑ j : J, pStar.snd j • a j.val =
      (Q pStar.fst + ∑ j : J, pStar.snd j • a j.val) + q₁ by abel, hpStar.2, neg_add_cancel]
  have northog : ∀ j : J, ⟪a j.val, p.fst - pStar.fst⟫_ℝ = 0 := fun j ↦ by
    rw [inner_sub_right, hp.2.1 j, hpStar.1.2.1 j, sub_self]
  rw [hkkt, inner_neg_left, sum_inner]; simp [inner_smul_left, northog]

/-- **Constancy of `selfAdjointQuad` on active-face KKT slices** when `Q` is self-adjoint. -/
theorem selfAdjointQuad_eq_of_mem_polyhedralKKTSlice {Q : E →L[ℝ] E} {q₁ : E} (q₀ : ℝ)
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) {a : ι → E} {b : ι → ℝ} {J : Finset ι}
    {p₁ p₂ : WithLp 2 (E × EuclideanSpace ℝ J)}
    (hp₁ : p₁ ∈ polyhedralKKTSlice Q q₁ a b J) (hp₂ : p₂ ∈ polyhedralKKTSlice Q q₁ a b J) :
    selfAdjointQuad Q q₁ q₀ p₁.fst = selfAdjointQuad Q q₁ q₀ p₂.fst := by
  have hdiff := selfAdjointQuad_sub_eq_half_inner_add q₁ q₀ hQ p₂.fst p₁.fst
  have h1 : ⟪Q p₁.fst + q₁, p₁.fst - p₂.fst⟫_ℝ = 0 := by
    rw [show p₁.fst - p₂.fst = -(p₂.fst - p₁.fst) by abel, inner_neg_right,
      inner_grad_sub_eq_zero_of_kkt hp₂.1 hp₁, neg_zero]
  rw [inner_add_left, inner_grad_sub_eq_zero_of_kkt hp₁.1 hp₂, h1, add_zero, mul_zero] at hdiff
  linarith

/-- **Quadratic residual bound relative to an active-face KKT point** when `Q` is self-adjoint. -/
theorem abs_selfAdjointQuad_sub_le_of_mem_polyhedralKKTSlice {Q : E →L[ℝ] E} {q₁ : E} (q₀ : ℝ)
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) {a : ι → E} {b : ι → ℝ} {J : Finset ι}
    {p pStar : WithLp 2 (E × EuclideanSpace ℝ J)}
    (hp : p ∈ polyhedralActiveSlice a b J) (hpStar : pStar ∈ polyhedralKKTSlice Q q₁ a b J) :
    |selfAdjointQuad Q q₁ q₀ p.fst - selfAdjointQuad Q q₁ q₀ pStar.fst| ≤
      (1 / 2 : ℝ) * ‖Q‖ * ‖p.fst - pStar.fst‖ ^ 2 := by
  rw [selfAdjointQuad_sub_eq_taylor q₁ q₀ hQ pStar.fst p.fst,
    inner_grad_sub_eq_zero_of_kkt hp hpStar, zero_add, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _))).trans_eq (by ring)

end ActiveFaceKKT

/-! ### Polyhedral–Quadratic and Piecewise-Polyhedral Union Łojasiewicz Exponent `1 / 2` -/

section PolyhedralQuadraticKL

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower semicontinuity of `charIndicator S + selfAdjointQuad Q q₁ q₀` when `S` is closed. -/
theorem lowerSemicontinuous_charIndicator_add_selfAdjointQuad
    {S : Set E} (hS : IsClosed S) (Q : E →L[ℝ] E) (q₁ : E) (q₀ : ℝ) :
    LowerSemicontinuous (fun x ↦ charIndicator S x + (selfAdjointQuad Q q₁ q₀ x : EReal)) := by
  intro x a ha; dsimp only at ha
  by_cases hx : x ∈ S
  · rw [charIndicator_of_mem hx, zero_add] at ha
    by_cases hbot : a = ⊥
    · exact Eventually.of_forall fun y ↦
        (hbot ▸ EReal.bot_lt_coe _).trans_le (le_add_of_nonneg_left (charIndicator_nonneg S y))
    · have htop : a ≠ ⊤ := ne_top_of_lt ha
      have ha_r : a.toReal < selfAdjointQuad Q q₁ q₀ x := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]; exact ha
      filter_upwards [(isOpen_lt continuous_const
        (continuous_selfAdjointQuad Q q₁ q₀)).mem_nhds ha_r] with y hy
      exact (show a < (selfAdjointQuad Q q₁ q₀ y : EReal) by
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]; exact hy).trans_le
        (le_add_of_nonneg_left (charIndicator_nonneg S y))
  · filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
    change a < charIndicator S y + (selfAdjointQuad Q q₁ q₀ y : EReal)
    rw [charIndicator_of_notMem hy, EReal.top_add_coe]; exact ha.trans_le le_top

private lemma norm_fst_withLp_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (p : WithLp 2 (E₁ × E₂)) :
    ‖p.fst‖ ≤ ‖p‖ := by
  have hsq : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖]
  nlinarith [norm_nonneg p.fst, norm_nonneg p]

private lemma tendsto_of_norm_sub_lt_one_div {α : Type*} [SeminormedAddCommGroup α]
    {u : ℕ → α} {x : α} (h : ∀ n : ℕ, ‖u n - x‖ < 1 / ((n : ℝ) + 1)) :
    Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  exact (h n).trans_le ((by gcongr : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1)).trans hN.le)

private def kktLinearMap (Q : E →L[ℝ] E) (a : ι → E) (J : Finset ι) :
    WithLp 2 (E × EuclideanSpace ℝ J) →L[ℝ] E :=
  Q.comp (WithLp.fstL 2 ℝ E _) +
    ∑ j : J, ((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ E _)).smulRight (a j.val)

private lemma kktLinearMap_apply (Q : E →L[ℝ] E) (a : ι → E) (J : Finset ι)
    (p : WithLp 2 (E × EuclideanSpace ℝ J)) :
    kktLinearMap Q a J p = Q p.fst + ∑ j : J, p.snd j • a j.val := by simp [kktLinearMap]

private lemma exists_local_kkt_lojasiewicz_bound [FiniteDimensional ℝ E] [Finite ι]
    (Q : E →L[ℝ] E) (q₁ : E) (q₀ : ℝ) (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (a : ι → E) (b : ι → ℝ) {xBar : E} (hxBar : ∀ i, ⟪a i, xBar⟫_ℝ ≤ b i)
    {J : Finset ι} (hJli : LinearIndependent ℝ (fun j : J ↦ a j.val)) :
    ∃ rJ > (0 : ℝ), ∃ cJ > (0 : ℝ), ∀ p ∈ polyhedralActiveSlice a b J, ‖p.fst - xBar‖ < rJ →
      selfAdjointQuad Q q₁ q₀ p.fst - selfAdjointQuad Q q₁ q₀ xBar ∈ Set.Ioo 0 1 →
      cJ * (selfAdjointQuad Q q₁ q₀ p.fst - selfAdjointQuad Q q₁ q₀ xBar) ^ (1 / 2 : ℝ) ≤
        ‖kktLinearMap Q a J p + q₁‖ := by
  by_cases hex : ∃ wBar : EuclideanSpace ℝ J,
      WithLp.toLp 2 (xBar, wBar) ∈ polyhedralKKTSlice Q q₁ a b J
  · obtain ⟨wBar, hwBar⟩ := hex
    let _ : FiniteDimensional ℝ (WithLp 2 (E × EuclideanSpace ℝ J)) :=
      (WithLp.linearEquiv 2 ℝ (E × EuclideanSpace ℝ J)).symm.finiteDimensional
    have hPJ := isConvexPolyhedron_polyhedralActiveSlice a b J
    let K := {p ∈ polyhedralActiveSlice a b J | kktLinearMap Q a J p = -q₁}
    have hK_eq : K = polyhedralKKTSlice Q q₁ a b J := by
      ext p; simp [K, polyhedralKKTSlice_def, kktLinearMap_apply]
    have hne : K.Nonempty := ⟨WithLp.toLp 2 (xBar, wBar), hK_eq.symm ▸ hwBar⟩
    obtain ⟨κ, _, hκ⟩ :=
      TauCeti.exists_hoffman_bound_inter_affine hPJ (kktLinearMap Q a J) (-q₁) hne
    let M : ℝ := (1 / 2 : ℝ) * ‖Q‖ * κ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM_pos
    refine ⟨1, zero_lt_one, (Real.sqrt M)⁻¹, inv_pos.2 hsqrt_pos, fun p hp _ hdiff ↦ ?_⟩
    have hK_poly := TauCeti.isConvexPolyhedron_inter_affine hPJ (kktLinearMap Q a J) (-q₁)
    let pStar := GameTheory.hilbertProjection K hne hK_poly.isClosed.isComplete hK_poly.convex p
    have hpStar_mem : pStar ∈ polyhedralKKTSlice Q q₁ a b J :=
      hK_eq ▸ GameTheory.hilbertProjection_mem _ _ _ _ p
    have hk0 := hκ p hp; rw [sub_neg_eq_add] at hk0
    have hdist : ‖p.fst - pStar.fst‖ ≤ κ * ‖kktLinearMap Q a J p + q₁‖ :=
      (norm_fst_withLp_le (p - pStar)).trans hk0
    have hquad := abs_selfAdjointQuad_sub_le_of_mem_polyhedralKKTSlice q₀ hQ hp hpStar_mem
    rw [selfAdjointQuad_eq_of_mem_polyhedralKKTSlice q₀ hQ hpStar_mem hwBar] at hquad
    change |selfAdjointQuad Q q₁ q₀ p.fst - selfAdjointQuad Q q₁ q₀ xBar| ≤ _ at hquad
    rw [abs_of_pos hdiff.1] at hquad
    have hleM : selfAdjointQuad Q q₁ q₀ p.fst - selfAdjointQuad Q q₁ q₀ xBar ≤
        M * ‖kktLinearMap Q a J p + q₁‖ ^ 2 :=
      (hquad.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [mul_self_le_mul_self (norm_nonneg _) hdist] :
          ‖p.fst - pStar.fst‖ ^ 2 ≤ κ ^ 2 * ‖kktLinearMap Q a J p + q₁‖ ^ 2) (by positivity))).trans
        (by dsimp only [M]; nlinarith [sq_nonneg ‖kktLinearMap Q a J p + q₁‖])
    have hrpow : (selfAdjointQuad Q q₁ q₀ p.fst - selfAdjointQuad Q q₁ q₀ xBar) ^ (1 / 2 : ℝ) ≤
        Real.sqrt M * ‖kktLinearMap Q a J p + q₁‖ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul hM_pos.le]
      exact Real.sqrt_le_sqrt hleM
    exact (mul_le_mul_of_nonneg_left hrpow (inv_nonneg.2 hsqrt_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hsqrt_pos.ne' _)
  · have hsep : ∃ rJ > (0 : ℝ), ∃ δJ > (0 : ℝ), ∀ p ∈ polyhedralActiveSlice a b J,
        ‖p.fst - xBar‖ < rJ → δJ ≤ ‖kktLinearMap Q a J p + q₁‖ := by
      by_contra! hfail
      choose p hp_mem hp_dist hp_res using fun n : ℕ ↦
        hfail (1 / ((n : ℝ) + 1)) (by positivity) (1 / ((n : ℝ) + 1)) (by positivity)
      have hy_lim := tendsto_of_norm_sub_lt_one_div hp_dist
      have hres_lim : Tendsto (fun n ↦ kktLinearMap Q a J (p n) + q₁) atTop (𝓝 (0 : E)) :=
        tendsto_of_norm_sub_lt_one_div fun n ↦ by simpa using hp_res n
      let T : EuclideanSpace ℝ J →L[ℝ] E := ∑ j : J, (EuclideanSpace.proj j).smulRight (a j.val)
      have hT_ker : LinearMap.ker T.toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 fun w₁ w₂ hw ↦ by
        ext j; exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hJli) (fun k ↦ w₁ k - w₂ k)
          (by simpa [T, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hw) j)
      obtain ⟨S₀, hS₀⟩ := T.toLinearMap.exists_leftInverse_of_injective hT_ker
      let S := S₀.toContinuousLinearMap
      have hsum_lim : Tendsto (fun n ↦ T (p n).snd) atTop (𝓝 (-Q xBar - q₁)) := by
        have hlim := (hres_lim.sub ((Q.continuous.tendsto xBar).comp hy_lim)).sub
          (tendsto_const_nhds (x := q₁))
        rw [zero_sub] at hlim
        exact hlim.congr fun n ↦ by
          dsimp only [T, Function.comp_apply]; simp [kktLinearMap_apply]; abel
      let wBar : EuclideanSpace ℝ J := S (-Q xBar - q₁)
      have hw_lim : Tendsto (fun n ↦ (p n).snd) atTop (𝓝 wBar) :=
        ((S.continuous.tendsto _).comp hsum_lim).congr fun n ↦ LinearMap.congr_fun hS₀ (p n).snd
      have hp_lim : Tendsto p atTop (𝓝 (WithLp.toLp 2 (xBar, wBar))) :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℝ J)).symm.continuous.tendsto
          (xBar, wBar)).comp (hy_lim.prodMk_nhds hw_lim)
      have hL_eq : kktLinearMap Q a J (WithLp.toLp 2 (xBar, wBar)) = -q₁ :=
        eq_neg_of_add_eq_zero_left <| tendsto_nhds_unique
          ((((kktLinearMap Q a J).continuous.tendsto _).comp hp_lim).add tendsto_const_nhds)
          hres_lim
      exact hex ⟨wBar, ⟨hxBar, fun j ↦ tendsto_nhds_unique
        (((innerSL ℝ (a j.val)).continuous.tendsto xBar).comp hy_lim)
        (tendsto_const_nhds.congr fun n ↦ ((hp_mem n).2.1 j).symm), fun j ↦ ge_of_tendsto
        (((EuclideanSpace.proj j).continuous.tendsto wBar).comp hw_lim)
        (Eventually.of_forall fun n ↦ (hp_mem n).2.2 j)⟩, by simpa [kktLinearMap_apply] using hL_eq⟩
    obtain ⟨rJ, hrJ, δJ, hδJ, hbound⟩ := hsep
    refine ⟨rJ, hrJ, δJ, hδJ, fun p hp hdist hdiff ↦ ?_⟩
    exact ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hdiff.1.le hdiff.2.le (by norm_num)) hδJ.le).trans_eq (mul_one δJ)).trans
      (hbound p hp hdist)

private lemma isSubdiffKLFun_charIndicator_add_of_forall_mem {S : Set E} {g : E → ℝ} {θ : ℝ}
    (h : ∀ x ∈ S, HasSubdiffLojasiewiczAt (fun y ↦ charIndicator S y + (g y : EReal)) x θ) :
    IsSubdiffKLFun (fun y ↦ charIndicator S y + (g y : EReal)) := fun x ⟨_, hξ⟩ ↦
  (h x (by_contra fun hnot ↦
    ne_top_of_mem_limitingSubdiff hξ (by simp [charIndicator_of_notMem hnot]))).hasLocalSubdiffKLAt

/-- **Polyhedral–quadratic Łojasiewicz exponent `1 / 2`** (Luo–Tseng 1992; Li–Pong 2018). -/
theorem hasSubdiffLojasiewiczAt_charIndicator_polyhedron_add_selfAdjointQuad
    [FiniteDimensional ℝ E] {P : Set E} {Q : E →L[ℝ] E} {q₁ : E} {q₀ : ℝ} {xBar : E}
    (hP : TauCeti.IsConvexPolyhedron P) (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hxBar : xBar ∈ P) :
    HasSubdiffLojasiewiczAt
      (fun x ↦ charIndicator P x + (selfAdjointQuad Q q₁ q₀ x : EReal)) xBar (1 / 2) := by
  classical
  obtain ⟨m, a, b, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.1 hP
  let S : Set E := {x : E | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ b i}
  let q : E → ℝ := selfAdjointQuad Q q₁ q₀
  let L : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun J ↦ LinearIndependent ℝ (fun j : J ↦ a j.val)
  choose rJ hrJ_pos cJ hcJ_pos hJ_bound using fun J : L ↦
    exists_local_kkt_lojasiewicz_bound Q q₁ q₀ hQ a b hxBar (Finset.mem_filter.1 J.property).2
  obtain ⟨r₀, hr₀_pos, _, hr₀_le⟩ := exists_pos_le_finset .univ zero_lt_one fun J _ ↦ hrJ_pos J
  obtain ⟨c₀, hc₀_pos, _, hc₀_le⟩ := exists_pos_le_finset .univ zero_lt_one fun J _ ↦ hcJ_pos J
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  have hval_eq : ∀ z ∈ S, (charIndicator S z + (q z : EReal)).toReal = q z := fun z hz ↦ by
    rw [charIndicator_of_mem hz, zero_add, EReal.toReal_coe]
  refine ⟨⟨by norm_num, by norm_num⟩, charIndicator_add_coe_ne_bot S _ xBar,
    by change charIndicator S xBar + _ ≠ ⊤
       rw [charIndicator_of_mem hxBar, zero_add]; exact EReal.coe_ne_top _,
    Metric.ball xBar r₀, Metric.ball_mem_nhds xBar hr₀_pos, 1, zero_lt_one, c₀, hc₀_pos,
    fun y hy_ball _ hytop hyval ξ hξ ↦ ?_⟩
  have hyS : y ∈ S := by
    by_contra hy_notS; change charIndicator S y + _ ≠ ⊤ at hytop
    rw [charIndicator_of_notMem hy_notS, EReal.top_add_coe] at hytop; exact hytop rfl
  change (charIndicator S y + (q y : EReal)).toReal ∈ Set.Ioo
    (charIndicator S xBar + (q xBar : EReal)).toReal
    ((charIndicator S xBar + (q xBar : EReal)).toReal + 1) at hyval
  change c₀ * ((charIndicator S y + (q y : EReal)).toReal -
    (charIndicator S xBar + (q xBar : EReal)).toReal) ^ (1 / 2 : ℝ) ≤ ‖ξ‖
  rw [hval_eq y hyS, hval_eq xBar hxBar] at hyval ⊢
  obtain ⟨J, w, hJli, hw_nonneg, hw_act, hkkt_eq⟩ :=
    exists_linearIndependent_kkt_of_mem_limitingSubdiff_halfspace hQ a b hyS hξ
  let JL : L := ⟨J, Finset.mem_filter.2 ⟨Finset.mem_univ J, hJli⟩⟩
  let p : WithLp 2 (E × EuclideanSpace ℝ J) := WithLp.toLp 2 (y, w)
  have hp_fst : p.fst = y := rfl
  have hp_snd : p.snd = w := rfl
  have hy_lt : ‖p.fst - xBar‖ < rJ JL := by
    rw [hp_fst, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hy_ball).trans_le (hr₀_le JL (Finset.mem_univ JL))
  have hdiff_Ioo : q p.fst - q xBar ∈ Set.Ioo 0 1 := by
    rw [hp_fst]; exact ⟨sub_pos.2 hyval.1, by linarith [hyval.2]⟩
  have hLp_norm : ‖kktLinearMap Q a J p + q₁‖ = ‖ξ‖ := by
    rw [show kktLinearMap Q a J p + q₁ = (InnerProductSpace.toDual ℝ E).symm ξ by
      rw [kktLinearMap_apply, hp_fst, hp_snd, ← hkkt_eq]; abel,
      (InnerProductSpace.toDual ℝ E).symm.norm_map]
  have hJb := hLp_norm ▸ hJ_bound JL p ⟨hyS, hw_act, hw_nonneg⟩ hy_lt hdiff_Ioo
  change cJ JL * (q p.fst - q xBar) ^ (1 / 2 : ℝ) ≤ ‖ξ‖ at hJb; rw [hp_fst] at hJb
  exact (mul_le_mul_of_nonneg_right (hc₀_le JL (Finset.mem_univ JL))
    (Real.rpow_nonneg (sub_pos.2 hyval.1).le (1 / 2 : ℝ))).trans hJb

/-- Global subdifferential KL property of `charIndicator P + selfAdjointQuad Q q₁ q₀` on any
convex polyhedron `P` when `Q` is self-adjoint. -/
theorem isSubdiffKLFun_charIndicator_polyhedron_add_selfAdjointQuad
    [FiniteDimensional ℝ E] {P : Set E} {Q : E →L[ℝ] E} (q₁ : E) (q₀ : ℝ)
    (hP : TauCeti.IsConvexPolyhedron P) (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) :
    IsSubdiffKLFun (fun x ↦ charIndicator P x + (selfAdjointQuad Q q₁ q₀ x : EReal)) :=
  isSubdiffKLFun_charIndicator_add_of_forall_mem fun _ hx ↦
    hasSubdiffLojasiewiczAt_charIndicator_polyhedron_add_selfAdjointQuad hP hQ hx

/-- Lower semicontinuity of `charIndicator (⋃ i ∈ I, P i) + selfAdjointQuad Q q₁ q₀`. -/
theorem lowerSemicontinuous_charIndicator_biUnion_polyhedron_add_selfAdjointQuad
    {I : Finset ι} {P : ι → Set E} (hP : ∀ i ∈ I, TauCeti.IsConvexPolyhedron (P i))
    (Q : E →L[ℝ] E) (q₁ : E) (q₀ : ℝ) :
    LowerSemicontinuous
      (fun x ↦ charIndicator (⋃ i ∈ I, P i) x + (selfAdjointQuad Q q₁ q₀ x : EReal)) := by
  rw [funext fun x ↦ charIndicator_biUnion_add_eq_erealFinsetInf I P (selfAdjointQuad Q q₁ q₀) x]
  exact lowerSemicontinuous_erealFinsetInf fun i hi ↦
    lowerSemicontinuous_charIndicator_add_selfAdjointQuad (hP i hi).isClosed Q q₁ q₀

/-- **Piecewise polyhedral–quadratic union Łojasiewicz exponent `1 / 2`** (Li–Pong 2018). -/
theorem hasSubdiffLojasiewiczAt_charIndicator_biUnion_polyhedron_add_selfAdjointQuad
    [FiniteDimensional ℝ E] {I : Finset ι} {P : ι → Set E} {Q : E →L[ℝ] E} {q₁ : E} {q₀ : ℝ}
    {xBar : E} (hP : ∀ i ∈ I, TauCeti.IsConvexPolyhedron (P i))
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) (hxBar : xBar ∈ ⋃ i ∈ I, P i) :
    HasSubdiffLojasiewiczAt
      (fun x ↦ charIndicator (⋃ i ∈ I, P i) x + (selfAdjointQuad Q q₁ q₀ x : EReal))
      xBar (1 / 2) := by
  let Φ : ι → E → EReal := fun i y ↦ charIndicator (P i) y + (selfAdjointQuad Q q₁ q₀ y : EReal)
  have heq : (fun x ↦ charIndicator (⋃ i ∈ I, P i) x + (selfAdjointQuad Q q₁ q₀ x : EReal)) =
      erealFinsetInf I Φ :=
    funext fun x ↦ charIndicator_biUnion_add_eq_erealFinsetInf I P (selfAdjointQuad Q q₁ q₀) x
  have hxBar_val : erealFinsetInf I Φ xBar = (selfAdjointQuad Q q₁ q₀ xBar : EReal) := by
    rw [← congrFun heq xBar, charIndicator_of_mem hxBar, zero_add]
  rw [heq]
  refine hasSubdiffLojasiewiczAt_erealFinsetInf
    (fun i hi ↦ lowerSemicontinuous_charIndicator_add_selfAdjointQuad (hP i hi).isClosed Q q₁ q₀)
    (hxBar_val ▸ EReal.coe_ne_bot _) (hxBar_val ▸ EReal.coe_ne_top _) fun i hi ↦ ?_
  have hxBar_i : xBar ∈ P i := by_contra fun hnot ↦
    EReal.coe_ne_top (selfAdjointQuad Q q₁ q₀ xBar)
      (hxBar_val.symm.trans (hi.2.symm.trans (by simp [Φ, charIndicator_of_notMem hnot])))
  exact hasSubdiffLojasiewiczAt_charIndicator_polyhedron_add_selfAdjointQuad (hP i hi.1) hQ hxBar_i

/-- Global subdifferential KL property of `charIndicator (⋃ i ∈ I, P i) + selfAdjointQuad Q q₁ q₀`
over any finite family of convex polyhedra when `Q` is self-adjoint. -/
theorem isSubdiffKLFun_charIndicator_biUnion_polyhedron_add_selfAdjointQuad
    [FiniteDimensional ℝ E] {I : Finset ι} {P : ι → Set E} {Q : E →L[ℝ] E} (q₁ : E) (q₀ : ℝ)
    (hP : ∀ i ∈ I, TauCeti.IsConvexPolyhedron (P i))
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) :
    IsSubdiffKLFun
      (fun x ↦ charIndicator (⋃ i ∈ I, P i) x + (selfAdjointQuad Q q₁ q₀ x : EReal)) :=
  isSubdiffKLFun_charIndicator_add_of_forall_mem fun _ hx ↦
    hasSubdiffLojasiewiczAt_charIndicator_biUnion_polyhedron_add_selfAdjointQuad hP hQ hx

end PolyhedralQuadraticKL

/-! ### Non-Vacuity and Degree-Sharpness Witnesses -/

/-- **Nonconvex union-of-polyhedra positive witness**: on `EuclideanSpace ℝ (Fin 2)`, the cross
union of `[-1, 1] × {0}` and `{0} × [-1, 1]` is nonconvex, `x ↦ -‖x‖ ^ 2` (`Q = -(2 : ℝ) • id`) is
strictly concave, `0` lies in `limitingSubdiff` at `0` and at `EuclideanSpace.single 0 1`, and the
sum satisfies `HasSubdiffLojasiewiczAt` with exponent `1 / 2` at every point of the union. -/
theorem exists_nonconvex_biUnion_polyhedron_concave_quad_lojasiewicz_half :
    ∃ (P : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧
      ¬ Convex ℝ (⋃ i ∈ (Finset.univ : Finset (Fin 2)), P i) ∧
      (∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) ∧ StrictConcaveOn ℝ Set.univ (selfAdjointQuad Q 0 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈ limitingSubdiff
        (fun x ↦ charIndicator (⋃ i ∈ (Finset.univ : Finset (Fin 2)), P i) x +
          (selfAdjointQuad Q 0 0 x : EReal)) 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈ limitingSubdiff
        (fun x ↦ charIndicator (⋃ i ∈ (Finset.univ : Finset (Fin 2)), P i) x +
          (selfAdjointQuad Q 0 0 x : EReal)) (EuclideanSpace.single 0 1) ∧
      ∀ x ∈ ⋃ i ∈ (Finset.univ : Finset (Fin 2)), P i, HasSubdiffLojasiewiczAt
        (fun y ↦ charIndicator (⋃ i ∈ (Finset.univ : Finset (Fin 2)), P i) y +
          (selfAdjointQuad Q 0 0 y : EReal)) x (1 / 2) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let l : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then -1 else 0
  let u : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let P : Fin 2 → Set E2 := fun i ↦ {x : E2 | ∀ j, l i j ≤ x j ∧ x j ≤ u i j}
  let Q : E2 →L[ℝ] E2 := -(2 : ℝ) • ContinuousLinearMap.id ℝ E2
  let S : Set E2 := ⋃ i ∈ (Finset.univ : Finset (Fin 2)), P i
  let φ : E2 → EReal := fun x ↦ charIndicator S x + (selfAdjointQuad Q 0 0 x : EReal)
  have hP : ∀ i : Fin 2, TauCeti.IsConvexPolyhedron (P i) :=
    fun i ↦ TauCeti.isConvexPolyhedron_box (l i) (u i)
  have hQ : ∀ x y : E2, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ := fun x y ↦ by
    simp [Q, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right]
  have hq_eq : ∀ x : E2, selfAdjointQuad Q 0 0 x = -‖x‖ ^ 2 := fun x ↦ by
    simp only [selfAdjointQuad, Q, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right, inner_zero_left, add_zero, real_inner_self_eq_norm_sq]; ring
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have he₀S : e₀ ∈ S :=
    Set.mem_iUnion₂.2 ⟨0, Finset.mem_univ 0, fun j ↦ by fin_cases j <;> simp [e₀, l, u]⟩
  have he₁S : e₁ ∈ S :=
    Set.mem_iUnion₂.2 ⟨1, Finset.mem_univ 1, fun j ↦ by fin_cases j <;> simp [e₁, l, u]⟩
  have h0S : (0 : E2) ∈ S :=
    Set.mem_iUnion₂.2 ⟨0, Finset.mem_univ 0, fun j ↦ by fin_cases j <;> simp [l, u]⟩
  refine ⟨P, Q, hP, ?_, hQ, ?_, ?_, ?_, fun x hx ↦
    hasSubdiffLojasiewiczAt_charIndicator_biUnion_polyhedron_add_selfAdjointQuad
      (fun i _ ↦ hP i) hQ hx⟩
  · intro hconv
    obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.1 (hconv he₀S he₁S
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    fin_cases i
    · have h1 := hi 1; simp [e₀, e₁, l, u] at h1; linarith
    · have h0 := hi 0; simp [e₀, e₁, l, u] at h0; linarith
  · refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [hq_eq, smul_eq_mul]
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right, mul_pow, mul_pow,
        conj_trivial, norm_sub_sq_real, show a = 1 - b by linarith]; ring
    linarith [mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.2 hxy))]
  · rw [mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hasFDerivAt_selfAdjointQuad hQ 0)
      (Eventually.of_forall fun z ↦ (hasFDerivAt_selfAdjointQuad hQ z).differentiableAt)
      (((contDiff_selfAdjointQuad Q 0 0 (n := 1)).contDiffAt).continuousAt_fderiv one_ne_zero),
      show (0 : E2 →L[ℝ] ℝ) - innerSL ℝ (Q 0 + 0) = 0 by simp]
    exact frechetSubdiff_subset_limitingSubdiff (charIndicator S) 0
      (mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone.2
        (zero_mem_frechetNormalCone_iff.2 h0S))
  · have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
    have hval_e₀ : φ e₀ = ((-1 : ℝ) : EReal) := by
      change charIndicator S e₀ + _ = _; rw [charIndicator_of_mem he₀S, zero_add, hq_eq, he₀_norm]
      norm_num
    refine zero_mem_limitingSubdiff_of_isLocalMin (φ := φ)
      (charIndicator_add_coe_ne_bot S _ e₀) (by rw [hval_e₀]; exact EReal.coe_ne_top _)
      (Eventually.of_forall fun y ↦ ?_)
    rw [hval_e₀]; dsimp only [φ]
    by_cases hyS : y ∈ S
    · rw [charIndicator_of_mem hyS, zero_add, EReal.coe_le_coe_iff, hq_eq]
      obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.1 hyS
      have hcoord : ∀ j : Fin 2, ‖y j‖ ^ 2 ≤ if i = j then 1 else 0 := fun j ↦ by
        rcases hi j with ⟨h1, h2⟩; rw [Real.norm_eq_abs, sq_abs]
        by_cases hij : i = j <;> simp only [l, u, hij, ↓reduceIte] at h1 h2 ⊢ <;> nlinarith
      have hnorm_le : ‖y‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact (Finset.sum_le_sum fun j _ ↦ hcoord j).trans (by fin_cases i <;> simp)
      linarith
    · rw [charIndicator_of_notMem hyS, EReal.top_add_coe]; exact le_top

/-- **Quartic degree-sharpness witness**: `Set.Icc (-1) 1` is a convex polyhedron and
`x ↦ charIndicator (Set.Icc (-1) 1) x + x ^ 4` has `0 ∈ limitingSubdiff ... 0`, yet fails
`HasSubdiffLojasiewiczAt` at `0` with exponent `1 / 2`. -/
theorem not_hasSubdiffLojasiewiczAt_charIndicator_Icc_add_pow_four_half :
    TauCeti.IsConvexPolyhedron (Set.Icc (-1 : ℝ) 1) ∧
      (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff
        (fun x : ℝ ↦ charIndicator (Set.Icc (-1 : ℝ) 1) x + ((x ^ 4 : ℝ) : EReal)) 0 ∧
      ¬ HasSubdiffLojasiewiczAt
        (fun x : ℝ ↦ charIndicator (Set.Icc (-1 : ℝ) 1) x + ((x ^ 4 : ℝ) : EReal)) 0 (1 / 2) := by
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  let f : ℝ → EReal := fun x ↦ charIndicator I x + ((x ^ 4 : ℝ) : EReal)
  have hf0 : f 0 = (0 : EReal) := by
    dsimp only [f]; rw [charIndicator_of_mem (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ I)]; norm_num
  refine ⟨TauCeti.isConvexPolyhedron_Icc (-1) 1, ?_, ?_⟩
  · refine zero_mem_limitingSubdiff_of_isLocalMin (φ := f)
      (charIndicator_add_coe_ne_bot _ _ 0) (by rw [hf0]; exact EReal.coe_ne_top 0)
      (Eventually.of_forall fun y ↦ ?_)
    rw [hf0]; exact add_nonneg (charIndicator_nonneg _ y) (EReal.coe_nonneg.2 (by positivity))
  · intro hkl
    obtain ⟨_, _, _, U, hU, η, hη, c, hc, hbound⟩ :=
      hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 hkl
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let y : ℝ := min (min (1 / 2) (r / 2)) (min (η / 2) (c / 8))
    have hy_pos : 0 < y :=
      lt_min (lt_min (by norm_num) (half_pos hr)) (lt_min (half_pos hη) (by linarith))
    have hy_le_half : y ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hy_lt_r : y < r := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr)
    have hy_lt_η : y < η := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
    have hy_le_c8 : y ≤ c / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hy_Ioo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hy_lt_r)
    have hfy : f y = ((y ^ 4 : ℝ) : EReal) := by
      change charIndicator I y + _ = _
      rw [charIndicator_of_mem (Set.Ioo_subset_Icc_self hy_Ioo), zero_add]
    have hy4_lt_η : y ^ 4 < η := by
      have hy2 : y ^ 2 ≤ y := by nlinarith
      exact (show y ^ 4 ≤ y by nlinarith [mul_self_le_mul_self (sq_nonneg y) hy2]).trans_lt hy_lt_η
    let ξ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (4 * y ^ 3)
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * y ^ 3) y := by simpa using hasDerivAt_pow 4 y
    have hξ_lim : ξ ∈ limitingSubdiff f y := frechetSubdiff_subset_limitingSubdiff _ y <| by
      rw [mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hd.hasFDerivAt, sub_self,
        mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
        frechetNormalCone_eq_singleton_zero_of_mem_nhds
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy_Ioo) Set.Ioo_subset_Icc_self)]
      exact Set.mem_singleton 0
    have hyval : (f y).toReal ∈ Set.Ioo (f 0).toReal ((f 0).toReal + η) := by
      rw [hf0, hfy, EReal.toReal_zero, EReal.toReal_coe, zero_add]; exact ⟨by positivity, hy4_lt_η⟩
    have hineq := hbound y hyU (charIndicator_add_coe_ne_bot _ _ y)
      (by change f y ≠ ⊤; rw [hfy]; exact EReal.coe_ne_top _) hyval ξ hξ_lim
    change c * ((f y).toReal - (f 0).toReal) ^ (1 / 2 : ℝ) ≤ ‖ξ‖ at hineq
    rw [hf0, hfy, EReal.toReal_zero, EReal.toReal_coe, sub_zero, ← Real.sqrt_eq_rpow,
      show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg y)] at hineq
    have hnorm_ξ : ‖ξ‖ ≤ 4 * y ^ 3 :=
      ContinuousLinearMap.opNorm_le_bound ξ (by positivity) fun v ↦ by
        change ‖v • (4 * y ^ 3)‖ ≤ 4 * y ^ 3 * ‖v‖
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * y ^ 3), mul_comm]
    have hcy : c * y ^ 2 ≤ (4 * y) * y ^ 2 := by
      linarith [hineq.trans hnorm_ξ, (by ring : 4 * y ^ 3 = (4 * y) * y ^ 2)]
    linarith [le_of_mul_le_mul_right hcy (sq_pos_of_pos hy_pos), hy_le_c8, hc]

end VariationalAnalysis
