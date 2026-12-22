module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Path
public import TauCeti.Topology.FilledHull

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.Path.Reparam
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Subpath
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Difference-Set Interiors, Four-Side Loop Separation, and Path Affine Covers

This module develops three reusable planar separation and difference-set results in `ℂ`:

1. **Simon–Taylor difference-interior theorem**
   (`TauCeti.nonempty_interior_sub_of_nonempty_filledHull_sdiff`): if `K ⊆ ℂ` is compact and
   connected with nonempty bounded complementary region `(filledHull K \ K).Nonempty`, then the
   difference set `K - K` has nonempty interior.
2. **Four-side strip loop separation** (`TauCeti.fourSideLoop`, `TauCeti.isCompact_fourSideLoop`,
   `TauCeti.isConnected_fourSideLoop`, `TauCeti.mem_filledHull_sdiff_fourSideLoop`): for any path
   `γ : Path (0 : ℂ) (n : ℂ)` confined to a horizontal strip of height strictly less than `n / 4`,
   the four-side loop built from `γ` and its rotated/translated copies is compact and connected and
   encloses the center `(n / 2) * (1 + I)` in `filledHull (fourSideLoop γ) \ fourSideLoop γ`.
3. **Path-range finite affine-union difference ball**
   (`TauCeti.exists_ball_subset_sub_of_nontrivial_range_path`): every path `γ : Path p q` in `ℂ`
   with nontrivial range admits a finite union `S` of affine images of `Set.range γ` whose
   difference set `S - S` contains an open Euclidean ball `Metric.ball z₀ r` (`0 < r`).

We also include the unit-circle positive witness `TauCeti.nonempty_interior_sub_unitSphere` and the
real unit-interval sharpness and sumset witnesses
`TauCeti.filledHull_sdiff_ofReal_Icc_zero_one_eq_empty`,
`TauCeti.interior_sub_ofReal_Icc_zero_one_eq_empty`,
`TauCeti.ofReal_Icc_zero_one_add_self`, and
`TauCeti.interior_add_ofReal_Icc_zero_one_eq_empty`.

## Main declarations

* `TauCeti.nonempty_interior_sub_of_nonempty_filledHull_sdiff`
* `TauCeti.fourSideLoop`, `TauCeti.fourSideLoop_def`, `TauCeti.mem_fourSideLoop_iff`
* `TauCeti.isCompact_fourSideLoop`, `TauCeti.isConnected_fourSideLoop`
* `TauCeti.mem_filledHull_sdiff_fourSideLoop`
* `TauCeti.exists_ball_subset_sub_of_nontrivial_range_path`
* `TauCeti.nonempty_interior_sub_unitSphere`
* `TauCeti.filledHull_sdiff_ofReal_Icc_zero_one_eq_empty`,
  `TauCeti.interior_sub_ofReal_Icc_zero_one_eq_empty`
* `TauCeti.ofReal_Icc_zero_one_add_self`,
  `TauCeti.interior_add_ofReal_Icc_zero_one_eq_empty`

## References

* Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, Svetlana Zhilina, *What does
  Birkhoff-James orthogonality know about the norm?*, arXiv:2109.09414 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace TauCeti

open Bornology Complex Metric Set Topology
open scoped Pointwise

/-! ### 1. Simon–Taylor difference-interior theorem -/

section SimonTaylor

/-- A ray `α + t • d` (`t ≥ 0`, `d ≠ 0`) starting at `α ∈ filledHull K` must meet `K`. -/
private lemma exists_nonneg_smul_add_mem_of_mem_filledHull {K : Set ℂ} {α d : ℂ}
    (hα : α ∈ filledHull K) (hd : d ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ α + (t : ℂ) * d ∈ K := by
  by_contra! hmiss
  let ray : Set ℂ := (fun t : ℝ ↦ α + (t : ℂ) * d) '' Ici 0
  have hray_conn : IsPreconnected ray :=
    isPreconnected_Ici.image _
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
  have hray_sub : ray ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmiss t ht
  have hα_ray : α ∈ ray := ⟨0, self_mem_Ici, by simp⟩
  have hray_bdd : IsBounded ray :=
    (mem_filledHull_iff.mp hα).subset (hray_conn.subset_connectedComponentIn hα_ray hray_sub)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hray_bdd
  let t₀ : ℝ := (max R 0 + ‖α‖ + 1) / ‖d‖
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have ht₀_nonneg : 0 ≤ t₀ := by positivity
  have hnorm : ‖α + (t₀ : ℂ) * d‖ ≤ R := hR _ ⟨t₀, ht₀_nonneg, rfl⟩
  have hlower : t₀ * ‖d‖ ≤ ‖α + (t₀ : ℂ) * d‖ + ‖α‖ := by
    calc t₀ * ‖d‖ = ‖(t₀ : ℂ) * d‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_nonneg]
      _ = ‖(α + (t₀ : ℂ) * d) - α‖ := by ring_nf
      _ ≤ ‖α + (t₀ : ℂ) * d‖ + ‖α‖ := norm_sub_le _ _
  have ht₀_mul : t₀ * ‖d‖ = max R 0 + ‖α‖ + 1 := div_mul_cancel₀ _ hd_pos.ne'
  linarith [le_max_left R 0]

/-- Any ray `w + t • d` (`t ≥ 0`, `d ≠ 0`) disjoint from `K` places `w` in `jordanOutside K`. -/
private lemma mem_jordanOutside_of_ray_disjoint {K : Set ℂ} {w d : ℂ} (hd : d ≠ 0)
    (hdisj : ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) * d ∉ K) :
    w ∈ jordanOutside K := by
  rw [mem_jordanOutside_iff]
  intro hwH
  obtain ⟨t, ht, hmem⟩ := exists_nonneg_smul_add_mem_of_mem_filledHull hwH hd
  exact hdisj t ht hmem

/-- **Simon–Taylor difference-interior theorem.** If `K ⊆ ℂ` is compact and connected and has a
nonempty bounded complementary region (`(filledHull K \ K).Nonempty`), then the difference set
`K - K` has nonempty interior. -/
theorem nonempty_interior_sub_of_nonempty_filledHull_sdiff {K : Set ℂ}
    (hKc : IsCompact K) (hKconn : IsConnected K) (hinside : (filledHull K \ K).Nonempty) :
    (interior (K - K)).Nonempty := by
  obtain ⟨α, hαH, hαK⟩ := hinside
  let L : Set ℂ := K ∩ {z : ℂ | z.im = α.im ∧ z.re ≤ α.re}
  let R : Set ℂ := K ∩ {z : ℂ | z.im = α.im ∧ α.re ≤ z.re}
  have hL_comp : IsCompact L := hKc.inter_right
    ((isClosed_eq continuous_im continuous_const).inter
      (isClosed_le continuous_re continuous_const))
  have hR_comp : IsCompact R := hKc.inter_right
    ((isClosed_eq continuous_im continuous_const).inter
      (isClosed_le continuous_const continuous_re))
  have hL_ne : L.Nonempty := by
    obtain ⟨t, ht, hmem⟩ := exists_nonneg_smul_add_mem_of_mem_filledHull hαH (d := -1) (by norm_num)
    exact ⟨α + (t : ℂ) * (-1), hmem, by simp, by simp [ht]⟩
  have hR_ne : R.Nonempty := by
    obtain ⟨t, ht, hmem⟩ := exists_nonneg_smul_add_mem_of_mem_filledHull hαH (d := 1) one_ne_zero
    exact ⟨α + (t : ℂ) * 1, hmem, by simp, by simp [ht]⟩
  obtain ⟨a₁, ha₁L, ha₁max⟩ := hL_comp.exists_isMaxOn hL_ne continuous_re.continuousOn
  obtain ⟨a₂, ha₂R, ha₂max⟩ := hR_comp.exists_isMaxOn hR_ne continuous_re.continuousOn
  have ha₁_lt : a₁.re < α.re := lt_of_le_of_ne ha₁L.2.2 fun heq ↦
    hαK ((Complex.ext heq ha₁L.2.1) ▸ ha₁L.1)
  let ε : ℝ := (α.re - a₁.re) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let x₀ : ℂ := -(ε : ℂ)
  have hx₀_in : a₁ - x₀ ∈ jordanInside K := by
    let seg : Set ℂ := (fun t : ℝ ↦ a₁ + (t : ℂ)) '' Ioc 0 (α.re - a₁.re)
    have hseg_conn : IsPreconnected seg :=
      isPreconnected_Ioc.image _ (continuous_const.add continuous_ofReal).continuousOn
    have hseg_disj : Disjoint seg K := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨t, ht, rfl⟩ hzK
      have hmemL : a₁ + (t : ℂ) ∈ L := ⟨hzK, by simp [ha₁L.2.1], by simp; linarith [ht.2]⟩
      have hle : (a₁ + (t : ℂ)).re ≤ a₁.re := ha₁max hmemL
      simp only [add_re, ofReal_re] at hle
      linarith [ht.1]
    have hα_seg : α ∈ seg := ⟨α.re - a₁.re, ⟨sub_pos.mpr ha₁_lt, le_rfl⟩,
      Complex.ext (by simp) (by simp [ha₁L.2.1])⟩
    have hseg_sub : seg ⊆ filledHull K := hseg_conn.subset_filledHull hseg_disj ⟨α, hα_seg, hαH⟩
    have hpt_seg : a₁ - x₀ ∈ seg := by
      refine ⟨ε, ⟨hε_pos, by dsimp only [ε]; linarith⟩, ?_⟩
      simp [x₀, sub_neg_eq_add]
    exact mem_jordanInside_iff.mpr ⟨hseg_sub hpt_seg, disjoint_left.mp hseg_disj hpt_seg⟩
  have hx₀_out : a₂ - x₀ ∈ jordanOutside K := by
    refine mem_jordanOutside_of_ray_disjoint (d := 1) one_ne_zero fun t ht hmemK ↦ ?_
    have hmemR : (a₂ - x₀) + (t : ℂ) * 1 ∈ R := by
      refine ⟨hmemK, by simp [x₀, ha₂R.2.1], ?_⟩
      simp only [x₀, sub_neg_eq_add, add_re, ofReal_re, mul_one]
      linarith [ha₂R.2.2]
    have hle : ((a₂ - x₀) + (t : ℂ) * 1).re ≤ a₂.re := ha₂max hmemR
    simp only [x₀, sub_neg_eq_add, add_re, ofReal_re, mul_one] at hle
    linarith
  let Ω : Set ℂ :=
    {x : ℂ | (∃ a ∈ K, a - x ∈ jordanInside K) ∧ (∃ b ∈ K, b - x ∈ jordanOutside K)}
  have hΩ_ne : Ω.Nonempty := ⟨x₀, ⟨a₁, ha₁L.1, hx₀_in⟩, ⟨a₂, ha₂R.1, hx₀_out⟩⟩
  have hΩ_open : IsOpen Ω := by
    have hΩ_eq : Ω =
        (⋃ a ∈ K, (fun x : ℂ ↦ a - x) ⁻¹' jordanInside K) ∩
          (⋃ b ∈ K, (fun x : ℂ ↦ b - x) ⁻¹' jordanOutside K) := by
      ext x
      simp only [Ω, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage, exists_prop]
    rw [hΩ_eq]
    refine IsOpen.inter ?_ ?_
    · exact isOpen_biUnion fun a _ ↦
        (hKc.isClosed.isOpen_jordanInside).preimage (continuous_const.sub continuous_id)
    · exact isOpen_biUnion fun b _ ↦
        (hKc.isClosed.isOpen_jordanOutside).preimage (continuous_const.sub continuous_id)
  have hΩ_sub : Ω ⊆ K - K := by
    rintro x ⟨⟨a, haK, hain⟩, ⟨b, hbK, hbout⟩⟩
    let K' : Set ℂ := (fun z : ℂ ↦ z - x) '' K
    have hK'_conn : IsPreconnected K' :=
      hKconn.isPreconnected.image _ (continuous_id.sub continuous_const).continuousOn
    have hK'_inter : (K' ∩ K).Nonempty := by
      by_contra hempty
      have hdisjK : Disjoint K' K :=
        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hempty)
      have hcov : K' ⊆ jordanInside K ∪ jordanOutside K := by
        rw [jordanInside_union_jordanOutside]
        exact hdisjK.subset_compl_right
      rcases hK'_conn.subset_or_subset hKc.isClosed.isOpen_jordanInside
          hKc.isClosed.isOpen_jordanOutside (disjoint_jordanInside_jordanOutside K) hcov with
        hsub | hsub
      · exact disjoint_left.mp (disjoint_jordanInside_jordanOutside K)
          (hsub ⟨b, hbK, rfl⟩) hbout
      · exact disjoint_left.mp (disjoint_jordanInside_jordanOutside K)
          hain (hsub ⟨a, haK, rfl⟩)
    obtain ⟨w, ⟨k₁, hk₁K, rfl⟩, hk₂K⟩ := hK'_inter
    exact ⟨k₁, hk₁K, k₁ - x, hk₂K, by ring⟩
  exact hΩ_ne.mono (interior_maximal hΩ_sub hΩ_open)

end SimonTaylor

/-! ### 2. Four-side strip loop separation -/

section FourSideLoop

/-- The four-side loop built from a path `γ : Path (0 : ℂ) (n : ℂ)` by uniting `Set.range γ`
with its three `90°`/translation copies `(Complex.I * ·) '' Set.range γ`,
`(((n : ℂ) * Complex.I) + ·) '' Set.range γ`, and `((n : ℂ) + Complex.I * ·) '' Set.range γ`. -/
def fourSideLoop {n : ℕ} (γ : Path (0 : ℂ) (n : ℂ)) : Set ℂ :=
  Set.range γ ∪ ((Complex.I * ·) '' Set.range γ) ∪
    ((((n : ℂ) * Complex.I) + ·) '' Set.range γ) ∪
    (((n : ℂ) + Complex.I * ·) '' Set.range γ)

/-- Explicit unfolding of `TauCeti.fourSideLoop`. -/
theorem fourSideLoop_def {n : ℕ} (γ : Path (0 : ℂ) (n : ℂ)) :
    fourSideLoop γ =
      Set.range γ ∪ ((Complex.I * ·) '' Set.range γ) ∪
        ((((n : ℂ) * Complex.I) + ·) '' Set.range γ) ∪
        (((n : ℂ) + Complex.I * ·) '' Set.range γ) := by rfl

/-- Membership characterization for `TauCeti.fourSideLoop`. -/
@[simp, grind =]
theorem mem_fourSideLoop_iff {n : ℕ} {γ : Path (0 : ℂ) (n : ℂ)} {z : ℂ} :
    z ∈ fourSideLoop γ ↔
      z ∈ Set.range γ ∨ z ∈ (Complex.I * ·) '' Set.range γ ∨
        z ∈ (((n : ℂ) * Complex.I) + ·) '' Set.range γ ∨
        z ∈ ((n : ℂ) + Complex.I * ·) '' Set.range γ := by
  simp only [fourSideLoop_def, mem_union, or_assoc]

/-- The four-side loop `TauCeti.fourSideLoop γ` is compact. -/
theorem isCompact_fourSideLoop {n : ℕ} (γ : Path (0 : ℂ) (n : ℂ)) :
    IsCompact (fourSideLoop γ) := by
  have hr : IsCompact (Set.range γ) := isCompact_range γ.continuous
  rw [fourSideLoop_def]
  exact ((hr.union (hr.image (continuous_const.mul continuous_id))).union
    (hr.image (continuous_const.add continuous_id))).union
    (hr.image (continuous_const.add (continuous_const.mul continuous_id)))

/-- The four-side loop `TauCeti.fourSideLoop γ` is connected. -/
theorem isConnected_fourSideLoop {n : ℕ} (γ : Path (0 : ℂ) (n : ℂ)) :
    IsConnected (fourSideLoop γ) := by
  let S₁ : Set ℂ := Set.range γ
  let S₂ : Set ℂ := (Complex.I * ·) '' S₁
  let S₃ : Set ℂ := (((n : ℂ) * Complex.I) + ·) '' S₁
  let S₄ : Set ℂ := ((n : ℂ) + Complex.I * ·) '' S₁
  have hS₁ : IsConnected S₁ := isConnected_range γ.continuous
  have hS₂ : IsConnected S₂ := hS₁.image _ (continuous_const.mul continuous_id).continuousOn
  have hS₃ : IsConnected S₃ := hS₁.image _ (continuous_const.add continuous_id).continuousOn
  have hS₄ : IsConnected S₄ :=
    hS₁.image _ (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have h0_S₁ : (0 : ℂ) ∈ S₁ := ⟨0, γ.source⟩
  have hn_S₁ : (n : ℂ) ∈ S₁ := ⟨1, γ.target⟩
  have h0_S₂ : (0 : ℂ) ∈ S₂ := ⟨0, h0_S₁, by simp⟩
  have hnI_S₂ : (n : ℂ) * Complex.I ∈ S₂ := ⟨n, hn_S₁, by ring⟩
  have hnI_S₃ : (n : ℂ) * Complex.I ∈ S₃ := ⟨0, h0_S₁, by simp⟩
  have hn_S₄ : (n : ℂ) ∈ S₄ := ⟨0, h0_S₁, by simp⟩
  have h12 : IsConnected (S₁ ∪ S₂) :=
    ⟨⟨0, Or.inl h0_S₁⟩, hS₁.isPreconnected.union' ⟨0, h0_S₁, h0_S₂⟩ hS₂.isPreconnected⟩
  have h123 : IsConnected ((S₁ ∪ S₂) ∪ S₃) :=
    ⟨⟨0, Or.inl (Or.inl h0_S₁)⟩,
      h12.isPreconnected.union' ⟨(n : ℂ) * Complex.I, Or.inr hnI_S₂, hnI_S₃⟩ hS₃.isPreconnected⟩
  have h1234 : IsConnected (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) :=
    ⟨⟨0, Or.inl (Or.inl (Or.inl h0_S₁))⟩,
      h123.isPreconnected.union' ⟨(n : ℂ), Or.inl (Or.inl hn_S₁), hn_S₄⟩ hS₄.isPreconnected⟩
  simpa only [fourSideLoop_def] using h1234

/-- Parameterization of the four sides of `fourSideLoop δ` for `t ∈ [0, 4]`, extended constantly
outside `[0, 4]`. -/
private noncomputable def fourSideLoopMap {n : ℕ} (δ : Path (0 : ℂ) (n : ℂ)) (t : ℝ) : ℂ :=
  if t ≤ 1 then δ.extend t
  else if t ≤ 2 then (n : ℂ) + Complex.I * δ.extend (t - 1)
  else if t ≤ 3 then (n : ℂ) * Complex.I + δ.extend (3 - t)
  else Complex.I * δ.extend (4 - t)

private lemma continuous_fourSideLoopMap {n : ℕ} (δ : Path (0 : ℂ) (n : ℂ)) :
    Continuous (fourSideLoopMap δ) := by
  unfold fourSideLoopMap
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun t ht ↦ ?_
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun s hs ↦ ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun r hr ↦ ?_
      subst hr
      norm_num [δ.extend_zero, δ.extend_one]
      ring
    · subst hs
      norm_num [δ.extend_one]
      ring
  · subst ht
    norm_num [δ.extend_one, δ.extend_zero]

private lemma fourSideLoopMap_zero {n : ℕ} (δ : Path (0 : ℂ) (n : ℂ)) :
    fourSideLoopMap δ 0 = 0 := by
  simp [fourSideLoopMap, δ.extend_zero]

private lemma fourSideLoopMap_four {n : ℕ} (δ : Path (0 : ℂ) (n : ℂ)) :
    fourSideLoopMap δ 4 = 0 := by
  norm_num [fourSideLoopMap, δ.extend_zero]

private lemma fourSideLoopMap_mem {n : ℕ} (δ : Path (0 : ℂ) (n : ℂ)) (t : ℝ) :
    fourSideLoopMap δ t ∈ fourSideLoop δ := by
  have hex : ∀ r : ℝ, δ.extend r ∈ Set.range δ := fun r ↦ by
    rw [← δ.extend_range]
    exact mem_range_self r
  rw [fourSideLoopMap]
  split_ifs
  · exact mem_fourSideLoop_iff.mpr (Or.inl (hex t))
  · exact mem_fourSideLoop_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hex (t - 1), rfl⟩)))
  · exact mem_fourSideLoop_iff.mpr (Or.inr (Or.inr (Or.inl ⟨_, hex (3 - t), rfl⟩)))
  · exact mem_fourSideLoop_iff.mpr (Or.inr (Or.inl ⟨_, hex (4 - t), rfl⟩))

private noncomputable def sqSegPath (n : ℕ) : Path (0 : ℂ) (n : ℂ) where
  toFun t := ((t : ℝ) : ℂ) * (n : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma sqSegPath_extend_im (n : ℕ) (r : ℝ) : ((sqSegPath n).extend r).im = 0 := by
  change (sqSegPath n (projIcc 0 1 zero_le_one r)).im = 0
  simp [sqSegPath]

/-- Straight-line homotopy on `ℝ × ℝ` between `fourSideLoopMap γ` and
`fourSideLoopMap (sqSegPath n)`. -/
private noncomputable def fourSideHomotopy {n : ℕ} (γ : Path (0 : ℂ) (n : ℂ))
    (p : ℝ × ℝ) : ℂ :=
  ((1 - (projIcc 0 1 zero_le_one p.1 : ℝ) : ℝ) : ℂ) * fourSideLoopMap γ p.2 +
    ((projIcc 0 1 zero_le_one p.1 : ℝ) : ℂ) * fourSideLoopMap (sqSegPath n) p.2

private lemma continuous_fourSideHomotopy {n : ℕ} (γ : Path (0 : ℂ) (n : ℂ)) :
    Continuous (fourSideHomotopy γ) := by
  have h1 := continuous_fourSideLoopMap γ
  have h2 := continuous_fourSideLoopMap (sqSegPath n)
  unfold fourSideHomotopy
  fun_prop

/-- Under the strip bound `y₁ - y₀ < n / 4`, the straight-line homotopy `fourSideHomotopy γ`
never hits the square center `(n / 2) * (1 + I)`. -/
private lemma fourSideHomotopy_ne_center {n : ℕ} (γ : Path (0 : ℂ) (n : ℂ))
    {y₀ y₁ : ℝ} (hy : ∀ t, (γ t).im ∈ Set.Icc y₀ y₁) (hwidth : y₁ - y₀ < (n : ℝ) / 4)
    (p : ℝ × ℝ) :
    fourSideHomotopy γ p ≠ (n : ℂ) / 2 * (1 + Complex.I) := by
  intro hEq
  have hy0 : (0 : ℝ) ∈ Icc y₀ y₁ := by simpa [γ.source] using hy 0
  have hy₀_le : y₀ ≤ 0 := hy0.1
  have hy₁_ge : 0 ≤ y₁ := hy0.2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hy₁_lt : y₁ < (n : ℝ) / 4 := by linarith
  have hneg_y₀_lt : -y₀ < (n : ℝ) / 4 := by linarith
  have hγ_ext_im : ∀ r : ℝ, (γ.extend r).im ∈ Icc y₀ y₁ := fun r ↦ by
    change (γ (projIcc 0 1 zero_le_one r)).im ∈ Icc y₀ y₁
    exact hy _
  let α : ℂ := (n : ℂ) / 2 * (1 + Complex.I)
  have hα_re : α.re = (n : ℝ) / 2 := by simp [α]
  have hα_im : α.im = (n : ℝ) / 2 := by simp [α]
  change fourSideHomotopy γ p = α at hEq
  let u : ℝ := projIcc 0 1 zero_le_one p.1
  have hu₀ : 0 ≤ u := (projIcc 0 1 zero_le_one p.1).property.1
  have hu₁ : u ≤ 1 := (projIcc 0 1 zero_le_one p.1).property.2
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu₁
  by_cases ht1 : p.2 ≤ 1
  · have him := congrArg Complex.im hEq
    have hγ_im := (hγ_ext_im p.2).2
    have hsq_im := sqSegPath_extend_im n p.2
    simp only [fourSideHomotopy, fourSideLoopMap, ht1, ite_true, add_im, mul_im, ofReal_re,
      ofReal_im, zero_mul, add_zero, hsq_im, mul_zero, hα_im] at him
    have hbd : (1 - u) * (γ.extend p.2).im ≤ (1 - u) * y₁ :=
      mul_le_mul_of_nonneg_left hγ_im h1u
    nlinarith
  · by_cases ht2 : p.2 ≤ 2
    · have hre := congrArg Complex.re hEq
      have hγ_im := (hγ_ext_im (p.2 - 1)).2
      have hsq_im := sqSegPath_extend_im n (p.2 - 1)
      simp only [fourSideHomotopy, fourSideLoopMap, ht1, ht2, ite_false, ite_true, add_re,
        mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, natCast_re, I_re, I_im, one_mul,
        zero_sub, hsq_im, add_zero, hα_re] at hre
      have hbd : (1 - u) * (n - (γ.extend (p.2 - 1)).im) ≥ (1 - u) * (n - y₁) :=
        mul_le_mul_of_nonneg_left (by linarith) h1u
      nlinarith
    · by_cases ht3 : p.2 ≤ 3
      · have him := congrArg Complex.im hEq
        have hγ_im := (hγ_ext_im (3 - p.2)).1
        have hsq_im := sqSegPath_extend_im n (3 - p.2)
        simp only [fourSideHomotopy, fourSideLoopMap, ht1, ht2, ht3, ite_false, ite_true,
          add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, natCast_re, I_im, mul_one,
          natCast_im, I_re, hsq_im, hα_im] at him
        have hbd : (1 - u) * (n + (γ.extend (3 - p.2)).im) ≥ (1 - u) * (n + y₀) :=
          mul_le_mul_of_nonneg_left (by linarith) h1u
        nlinarith
      · have hre := congrArg Complex.re hEq
        have hγ_im := (hγ_ext_im (4 - p.2)).1
        have hsq_im := sqSegPath_extend_im n (4 - p.2)
        simp only [fourSideHomotopy, fourSideLoopMap, ht1, ht2, ht3, ite_false, add_re, mul_re,
          ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, one_mul, zero_sub, hsq_im,
          mul_zero, add_zero, hα_re] at hre
        have hbd : (1 - u) * (-(γ.extend (4 - p.2)).im) ≤ (1 - u) * (-y₀) :=
          mul_le_mul_of_nonneg_left (by linarith) h1u
        nlinarith

/-- The boundary square parameterization `fourSideLoopMap (sqSegPath n)` winds non-trivially
around `(n / 2) * (1 + I)` (`0 < n`), refuting any periodic continuous logarithm on `[0, 4]`. -/
private lemma not_exists_periodic_log_sqSegPath {n : ℕ} (hn_pos : (0 : ℝ) < n)
    (g : ℝ → ℂ) (hg_cont : Continuous g) (hg_per : g 4 = g 0)
    (hg_exp : ∀ t : ℝ,
      Complex.exp (g t) = fourSideLoopMap (sqSegPath n) t - (n : ℂ) / 2 * (1 + Complex.I)) :
    False := by
  let α : ℂ := (n : ℂ) / 2 * (1 + Complex.I)
  have hα_re : α.re = (n : ℝ) / 2 := by simp [α]
  have hα_im : α.im = (n : ℝ) / 2 := by simp [α]
  let sq : ℝ → ℂ := fourSideLoopMap (sqSegPath n)
  let L : ℝ → ℂ := fun t ↦
    if t ≤ 3 then Complex.log (sq t - α) else Complex.log (α - sq t) + Real.pi * Complex.I
  have hsq_cont : Continuous sq := continuous_fourSideLoopMap (sqSegPath n)
  have hslit_03 : ∀ t ∈ Icc (0 : ℝ) 3, sq t - α ∈ slitPlane := fun t ht ↦ by
    refine mem_slitPlane_iff.mpr ?_
    by_cases ht1 : t ≤ 1
    · right
      simp only [sq, fourSideLoopMap, ht1, ite_true, sub_im, sqSegPath_extend_im, hα_im, zero_sub]
      linarith
    · by_cases ht2 : t ≤ 2
      · left
        simp only [sq, fourSideLoopMap, ht1, ht2, ite_false, ite_true, sub_re, add_re,
          natCast_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, sqSegPath_extend_im,
          neg_zero, add_zero, hα_re]
        linarith
      · right
        simp only [sq, fourSideLoopMap, ht1, ht2, ht.2, ite_false, ite_true, sub_im, add_im,
          mul_im, natCast_re, I_im, mul_one, natCast_im, I_re, mul_zero, add_zero,
          sqSegPath_extend_im, hα_im]
        linarith
  have hslit_34 : ∀ t ∈ Icc (3 : ℝ) 4, α - sq t ∈ slitPlane := fun t ht ↦ by
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have hnt1 : ¬ t ≤ 1 := by linarith [ht.1]
    have hnt2 : ¬ t ≤ 2 := by linarith [ht.1]
    by_cases ht3 : t ≤ 3
    · have hteq : t = 3 := le_antisymm ht3 ht.1
      subst hteq
      simp only [sq, fourSideLoopMap, hnt1, hnt2, ht3, ite_false, ite_true, sub_self,
        (sqSegPath n).extend_zero, add_zero, sub_re, hα_re, mul_re, natCast_re, I_re, mul_zero,
        natCast_im, I_im, sub_self]
      linarith
    · simp only [sq, fourSideLoopMap, hnt1, hnt2, ht3, ite_false, sub_re, hα_re, mul_re, I_re,
        zero_mul, I_im, one_mul, sqSegPath_extend_im, sub_zero]
      linarith
  have hsq3 : sq 3 = (n : ℂ) * Complex.I := by
    norm_num [sq, fourSideLoopMap, (sqSegPath n).extend_zero]
  have hL_at_3 : Complex.log (sq 3 - α) = Complex.log (α - sq 3) + Real.pi * Complex.I := by
    have hneg_im : (α - sq 3).im < 0 := by
      rw [hsq3, sub_im, hα_im, mul_im, natCast_re, I_im, mul_one, natCast_im, I_re, mul_zero,
        add_zero]
      linarith
    have hneg_eq : sq 3 - α = -(α - sq 3) := by ring
    refine Complex.ext ?_ ?_
    · rw [hneg_eq, Complex.log_re, Complex.add_re, Complex.log_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, norm_neg]
      ring
    · rw [hneg_eq, Complex.log_im, Complex.add_im, Complex.log_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
        add_zero, Complex.arg_neg_eq_arg_add_pi_of_im_neg hneg_im]
  have hL_cont : ContinuousOn L (Icc 0 4) := by
    have h03 : ContinuousOn L (Icc 0 3) := by
      refine (ContinuousOn.clog (hsq_cont.continuousOn.sub continuousOn_const) hslit_03).congr
        fun t ht ↦ ?_
      dsimp only [L]
      split_ifs with h
      · rfl
      · exact absurd ht.2 h
    have h34 : ContinuousOn L (Icc 3 4) := by
      have hcont2 : ContinuousOn (fun t ↦ Complex.log (α - sq t) + Real.pi * Complex.I)
          (Icc 3 4) :=
        (ContinuousOn.clog (continuousOn_const.sub hsq_cont.continuousOn) hslit_34).add
          continuousOn_const
      refine hcont2.congr fun t ht ↦ ?_
      dsimp only [L, Pi.sub_apply]
      split_ifs with h
      · rw [le_antisymm h ht.1, hL_at_3]
      · rfl
    simpa only [Icc_union_Icc_eq_Icc (zero_le_three : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)]
      using h03.union_of_isClosed h34 isClosed_Icc isClosed_Icc
  have hL_exp : ∀ t ∈ Icc (0 : ℝ) 4, Complex.exp (L t) = sq t - α := fun t ht ↦ by
    dsimp only [L]
    split_ifs with ht3
    · exact Complex.exp_log (Complex.slitPlane_ne_zero (hslit_03 t ⟨ht.1, ht3⟩))
    · have hne : α - sq t ≠ 0 :=
        Complex.slitPlane_ne_zero (hslit_34 t ⟨(not_le.mp ht3).le, ht.2⟩)
      rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_pi_mul_I]
      ring
  let dsq : ℝ → ℂ := fun t ↦ g t - L t
  have hdsq_exp : ∀ p ∈ dsq '' Icc 0 4, Complex.exp p = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have hexp : Complex.exp (L t) = sq t - α := hL_exp t ht
    have hne : sq t - α ≠ 0 := by rw [← hexp]; exact Complex.exp_ne_zero _
    dsimp only [dsq]
    rw [Complex.exp_sub, hg_exp t, hexp, div_self hne]
  have hconst_sq := eq_of_isPreconnected_of_forall_exp_eq_one
    (isPreconnected_Icc.image dsq (hg_cont.continuousOn.sub hL_cont)) hdsq_exp
    (mem_image_of_mem dsq ⟨by norm_num, le_rfl⟩) (mem_image_of_mem dsq ⟨le_rfl, by norm_num⟩)
  have hL_eq : L 4 = L 0 := by
    dsimp only [dsq] at hconst_sq
    linear_combination hg_per - hconst_sq
  have hL0_im : (L 0).im = α.arg - Real.pi := by
    have hα_pos : 0 < α.im := by rw [hα_im]; positivity
    dsimp only [L]
    norm_num [sq, fourSideLoopMap_zero, Complex.log_im,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hα_pos]
  have hL4_im : (L 4).im = α.arg + Real.pi := by
    dsimp only [L]
    norm_num [sq, fourSideLoopMap_four, Complex.log_im]
  have him_eq := congrArg Complex.im hL_eq
  rw [hL4_im, hL0_im] at him_eq
  linarith [Real.pi_pos]

/-- **Four-side strip loop separation theorem.** If `γ : Path (0 : ℂ) (n : ℂ)` satisfies
`(γ t).im ∈ Set.Icc y₀ y₁` for all `t` with `y₁ - y₀ < (n : ℝ) / 4`, then the center point
`(n : ℂ) / 2 * (1 + Complex.I)` lies strictly inside `filledHull (fourSideLoop γ) \
fourSideLoop γ`. -/
theorem mem_filledHull_sdiff_fourSideLoop {n : ℕ} (γ : Path (0 : ℂ) (n : ℂ))
    {y₀ y₁ : ℝ} (hy : ∀ t, (γ t).im ∈ Set.Icc y₀ y₁) (hwidth : y₁ - y₀ < (n : ℝ) / 4) :
    ((n : ℂ) / 2 * (1 + Complex.I)) ∈ filledHull (fourSideLoop γ) \ fourSideLoop γ := by
  have hy0 : (0 : ℝ) ∈ Icc y₀ y₁ := by simpa [γ.source] using hy 0
  have hy₀_le : y₀ ≤ 0 := hy0.1
  have hy₁_ge : 0 ≤ y₁ := hy0.2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hy₁_lt : y₁ < (n : ℝ) / 4 := by linarith
  have hneg_y₀_lt : -y₀ < (n : ℝ) / 4 := by linarith
  let α : ℂ := (n : ℂ) / 2 * (1 + Complex.I)
  have hα_re : α.re = (n : ℝ) / 2 := by simp [α]
  have hα_im : α.im = (n : ℝ) / 2 := by simp [α]
  have hα_notMem : α ∉ fourSideLoop γ := by
    rw [mem_fourSideLoop_iff]
    rintro (⟨t, ht⟩ | ⟨z, ⟨t, rfl⟩, ht⟩ | ⟨z, ⟨t, rfl⟩, ht⟩ | ⟨z, ⟨t, rfl⟩, ht⟩)
    · have him := congrArg Complex.im ht
      rw [hα_im] at him
      linarith [(hy t).2]
    · have hre := congrArg Complex.re ht
      rw [hα_re] at hre
      simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub] at hre
      linarith [(hy t).1]
    · have him := congrArg Complex.im ht
      rw [hα_im] at him
      simp only [add_im, mul_im, natCast_re, I_im, mul_one, natCast_im, I_re, mul_zero,
        add_zero] at him
      linarith [(hy t).1]
    · have hre := congrArg Complex.re ht
      rw [hα_re] at hre
      simp only [add_re, natCast_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub] at hre
      linarith [(hy t).2]
  refine ⟨?_, hα_notMem⟩
  by_contra hα_notH
  obtain ⟨h, hh_cont, hh_exp⟩ := hasContinuousLogOn_iff.mp
    ((hasContinuousLogOn_sub_iff_notMem_filledHull
      (isCompact_fourSideLoop γ).isClosed (isCompact_fourSideLoop γ).isBounded).mpr hα_notH)
  have hH_cont : Continuous (fourSideHomotopy γ) := continuous_fourSideHomotopy γ
  have hH_ne : ∀ p : ℝ × ℝ, fourSideHomotopy γ p ≠ α :=
    fourSideHomotopy_ne_center γ hy hwidth
  have hUc : IsSimplyConnected (univ : Set (ℝ × ℝ)) :=
    (Homeomorph.Set.univ (ℝ × ℝ)).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨f, hf_cont, hf_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc isOpen_univ
    (hH_cont.sub continuous_const).continuousOn (by
      rintro ⟨p, -, hp⟩
      exact hH_ne p (sub_eq_zero.mp hp))
  have hf_cont' : Continuous f := continuousOn_univ.mp hf_cont
  have hf_exp' : ∀ p : ℝ × ℝ, Complex.exp (f p) = fourSideHomotopy γ p - α :=
    fun p ↦ hf_exp (mem_univ p)
  have hH_zero_left : ∀ t : ℝ, fourSideHomotopy γ (0, t) = fourSideLoopMap γ t := fun t ↦ by
    simp [fourSideHomotopy, projIcc_left]
  have hH_one_left : ∀ t : ℝ, fourSideHomotopy γ (1, t) = fourSideLoopMap (sqSegPath n) t :=
    fun t ↦ by simp [fourSideHomotopy, projIcc_right]
  have hf0_const : f (0, 4) = f (0, 0) := by
    let d₀ : ℝ → ℂ := fun t ↦ f (0, t) - h (fourSideLoopMap γ t)
    have hd₀_cont : Continuous d₀ := by
      refine (hf_cont'.comp (continuous_const.prodMk continuous_id)).sub ?_
      exact hh_cont.comp_continuous (continuous_fourSideLoopMap γ) (fourSideLoopMap_mem γ)
    have hd₀_exp : ∀ t : ℝ, Complex.exp (d₀ t) = 1 := fun t ↦ by
      rw [Complex.exp_sub, hf_exp', hH_zero_left, hh_exp _ (fourSideLoopMap_mem γ t), div_self]
      exact sub_ne_zero.mpr fun heq ↦ hα_notMem (heq ▸ fourSideLoopMap_mem γ t)
    have hconst := eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_range hd₀_cont)
      (by rintro _ ⟨t, rfl⟩; exact hd₀_exp t) (mem_range_self 4) (mem_range_self 0)
    dsimp only [d₀] at hconst
    rw [fourSideLoopMap_four, fourSideLoopMap_zero] at hconst
    linear_combination hconst
  have hf1_eq : f (1, 4) = f (1, 0) := by
    let d₁ : ℝ → ℂ := fun s ↦ f (s, 4) - f (s, 0)
    have hd₁_cont : Continuous d₁ :=
      (hf_cont'.comp (continuous_id.prodMk continuous_const)).sub
        (hf_cont'.comp (continuous_id.prodMk continuous_const))
    have hH_s0 : ∀ s : ℝ, fourSideHomotopy γ (s, 0) = 0 := fun s ↦ by
      simp [fourSideHomotopy, fourSideLoopMap_zero]
    have hH_s4 : ∀ s : ℝ, fourSideHomotopy γ (s, 4) = 0 := fun s ↦ by
      simp [fourSideHomotopy, fourSideLoopMap_four]
    have hd₁_exp : ∀ s : ℝ, Complex.exp (d₁ s) = 1 := fun s ↦ by
      rw [Complex.exp_sub, hf_exp', hf_exp', hH_s4, hH_s0, div_self]
      exact sub_ne_zero.mpr fun h0 ↦ hα_notMem (h0 ▸ (fourSideLoopMap_zero γ ▸
        fourSideLoopMap_mem γ 0))
    have hconst := eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_range hd₁_cont)
      (by rintro _ ⟨s, rfl⟩; exact hd₁_exp s) (mem_range_self 1) (mem_range_self 0)
    dsimp only [d₁] at hconst
    linear_combination hconst + hf0_const
  exact not_exists_periodic_log_sqSegPath hn_pos (fun t ↦ f (1, t))
    (hf_cont'.comp (continuous_const.prodMk continuous_id)) hf1_eq
    fun t ↦ by rw [hf_exp' (1, t), hH_one_left]

end FourSideLoop

/-! ### 3. Path-range finite affine-union difference ball -/

section PathAffineDifferenceBall

/-- **Path-range finite affine-union difference ball.** Any path `γ : Path p q` in `ℂ` whose
range is nontrivial admits a subset `S ⊆ ℂ` covered by a finite union of affine images of
`Set.range γ` such that `S - S` contains an open Euclidean ball `Metric.ball z₀ r` (`0 < r`). -/
theorem exists_ball_subset_sub_of_nontrivial_range_path {p q : ℂ} (γ : Path p q)
    (hγ : (Set.range γ).Nontrivial) :
    ∃ (S : Set ℂ) (z₀ : ℂ) (r : ℝ), 0 < r ∧ ∃ (k : ℕ) (a b : Fin k → ℂ),
      Metric.ball z₀ r ⊆ S - S ∧ S ⊆ ⋃ i, (fun z ↦ a i * z + b i) '' Set.range γ := by
  obtain ⟨_, ⟨t₁, rfl⟩, _, ⟨t₂, rfl⟩, hne⟩ := hγ
  let u₁ : ℂ := γ t₁
  let u₂ : ℂ := γ t₂
  have hdiff : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  let T : ℂ → ℂ := fun z ↦ (z - u₁) / (u₂ - u₁)
  let Γ₀ : Path (0 : ℂ) (1 : ℂ) :=
    ((γ.subpath t₁ t₂).map (by dsimp only [T]; fun_prop : Continuous T)).cast
      (by simp [T, u₁]) (by simp [T, u₁, u₂, div_self hdiff])
  have hΓ₀_sub : Set.range Γ₀ ⊆ T '' Set.range γ := by
    rintro _ ⟨s, rfl⟩
    refine ⟨γ.subpath t₁ t₂ s, ?_, rfl⟩
    have hs_mem : γ.subpath t₁ t₂ s ∈ Set.range (γ.subpath t₁ t₂) := mem_range_self s
    rw [Path.range_subpath] at hs_mem
    exact image_subset_range γ (uIcc t₁ t₂) hs_mem
  have hΓ₀_comp : IsCompact (Set.range Γ₀) := isCompact_range Γ₀.continuous
  have hΓ₀_ne : (Set.range Γ₀).Nonempty := ⟨0, ⟨0, Γ₀.source⟩⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := hΓ₀_comp.exists_isMinOn hΓ₀_ne continuous_im.continuousOn
  obtain ⟨w_max, hw_max_mem, hw_max⟩ := hΓ₀_comp.exists_isMaxOn hΓ₀_ne continuous_im.continuousOn
  let y₀ : ℝ := w_min.im
  let y₁ : ℝ := w_max.im
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (4 * (y₁ - y₀)))
  have hn_pos : 0 < n := by
    have h1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
    exact_mod_cast (zero_lt_one.trans h1)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hwidth : y₁ - y₀ < (n : ℝ) / 4 := by
    have h4 : 4 * (y₁ - y₀) < n := lt_of_le_of_lt (le_max_right _ _) hn
    linarith
  let p_seq : Fin (n + 1) → ℂ := fun j ↦ (j : ℂ)
  let F : (j : Fin n) → Path (p_seq j.castSucc) (p_seq j.succ) := fun j ↦
    (Γ₀.map (continuous_const.add continuous_id : Continuous fun w : ℂ ↦ ((j : ℕ) : ℂ) + w)).cast
      (by simp [p_seq]) (by simp [p_seq])
  let Γ : Path (0 : ℂ) (n : ℂ) :=
    (Path.concat p_seq F).cast (by simp [p_seq]) (by simp [p_seq])
  have hΓ_range : Set.range Γ = ⋃ j : Fin n, Set.range (F j) := by
    change Set.range (Path.concat p_seq F) = _
    exact Path.concat_range_of_neZero p_seq F
  have hΓ_im : ∀ t, (Γ t).im ∈ Icc y₀ y₁ := fun t ↦ by
    have ht : Γ t ∈ ⋃ j : Fin n, Set.range (F j) := hΓ_range ▸ mem_range_self t
    obtain ⟨j, s, hs⟩ := mem_iUnion.mp ht
    change ((j : ℕ) : ℂ) + Γ₀ s = Γ t at hs
    rw [← hs, add_im, natCast_im, zero_add]
    exact ⟨hw_min (mem_range_self s), hw_max (mem_range_self s)⟩
  let S : Set ℂ := fourSideLoop Γ
  have hS_int : (interior (S - S)).Nonempty :=
    nonempty_interior_sub_of_nonempty_filledHull_sdiff (isCompact_fourSideLoop Γ)
      (isConnected_fourSideLoop Γ) ⟨(n : ℂ) / 2 * (1 + Complex.I),
        mem_filledHull_sdiff_fourSideLoop Γ hΓ_im hwidth⟩
  obtain ⟨z₀, hz₀⟩ := hS_int
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  let c : Fin 4 → ℂ := fun q ↦ match q with | 0 => 1 | 1 => Complex.I | 2 => 1 | 3 => Complex.I
  let d : Fin 4 → ℂ := fun q ↦
    match q with | 0 => 0 | 1 => 0 | 2 => (n : ℂ) * Complex.I | 3 => (n : ℂ)
  let a : Fin (4 * n) → ℂ := fun i ↦ c (finProdFinEquiv.symm i).1 * (u₂ - u₁)⁻¹
  let b : Fin (4 * n) → ℂ := fun i ↦
    c (finProdFinEquiv.symm i).1 * (((finProdFinEquiv.symm i).2 : ℕ) - u₁ / (u₂ - u₁)) +
      d (finProdFinEquiv.symm i).1
  refine ⟨S, z₀, r, hr_pos, 4 * n, a, b, hr_ball.trans interior_subset, fun w hw ↦ ?_⟩
  have hmem_F : ∀ {u : ℂ}, u ∈ Set.range Γ →
      ∃ (j : Fin n) (z : ℂ), z ∈ Set.range γ ∧ u = ((j : ℕ) : ℂ) + T z := by
    intro u hu
    rw [hΓ_range, mem_iUnion] at hu
    obtain ⟨j, s, hs⟩ := hu
    change ((j : ℕ) : ℂ) + Γ₀ s = u at hs
    obtain ⟨z, hzγ, hzT⟩ := hΓ₀_sub (mem_range_self s)
    exact ⟨j, z, hzγ, by rw [← hs, hzT]⟩
  have haff : ∀ (q : Fin 4) (j : Fin n) (z : ℂ),
      a (finProdFinEquiv (q, j)) * z + b (finProdFinEquiv (q, j)) =
        c q * (T z + ((j : ℕ) : ℂ)) + d q := fun q j z ↦ by
    simp only [a, b, Equiv.symm_apply_apply, T]
    ring
  rw [mem_fourSideLoop_iff] at hw
  rcases hw with hw | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · obtain ⟨j, z, hzγ, rfl⟩ := hmem_F hw
    refine mem_iUnion.mpr ⟨finProdFinEquiv (0, j), z, hzγ, ?_⟩
    dsimp only
    rw [haff 0 j z]
    simp [c, d, add_comm]
  · obtain ⟨j, z, hzγ, rfl⟩ := hmem_F hu
    refine mem_iUnion.mpr ⟨finProdFinEquiv (1, j), z, hzγ, ?_⟩
    dsimp only
    rw [haff 1 j z]
    simp [c, d, add_comm]
  · obtain ⟨j, z, hzγ, rfl⟩ := hmem_F hu
    refine mem_iUnion.mpr ⟨finProdFinEquiv (2, j), z, hzγ, ?_⟩
    dsimp only
    rw [haff 2 j z]
    simp [c, d]
    ring
  · obtain ⟨j, z, hzγ, rfl⟩ := hmem_F hu
    refine mem_iUnion.mpr ⟨finProdFinEquiv (3, j), z, hzγ, ?_⟩
    dsimp only
    rw [haff 3 j z]
    simp [c, d]
    ring

end PathAffineDifferenceBall

/-! ### 4. Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness for `TauCeti.nonempty_interior_sub_of_nonempty_filledHull_sdiff`: the unit
circle `sphere (0 : ℂ) 1` has nonempty `S - S` interior. -/
theorem nonempty_interior_sub_unitSphere :
    (interior (sphere (0 : ℂ) 1 - sphere (0 : ℂ) 1)).Nonempty :=
  nonempty_interior_sub_of_nonempty_filledHull_sdiff (isCompact_sphere (0 : ℂ) 1)
    (isPathConnected_sphere (Complex.rank_real_complex ▸ Cardinal.one_lt_two) (0 : ℂ)
      zero_le_one).isConnected
    ⟨0, mem_jordanInside_iff.mp zero_mem_jordanInside_unitSphere⟩

/-- Sharpness witness for `TauCeti.nonempty_interior_sub_of_nonempty_filledHull_sdiff`: the
compact connected real interval `[0, 1] ⊆ ℂ` has empty bounded complementary region
`filledHull [0, 1] \ [0, 1] = ∅`. -/
theorem filledHull_sdiff_ofReal_Icc_zero_one_eq_empty :
    filledHull (((↑) : ℝ → ℂ) '' Icc 0 1) \ (((↑) : ℝ → ℂ) '' Icc 0 1) = ∅ := by
  let J : Set ℂ := ((↑) : ℝ → ℂ) '' Icc 0 1
  have hJ_conv : Convex ℝ J := (convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
  have hJ_comp : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : filledHull J ⊆ J := by
    calc filledHull J ⊆ closedConvexHull ℝ J :=
          filledHull_subset_closedConvexHull ⟨0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      _ = J := by
          rw [closedConvexHull_eq_closure_convexHull, hJ_conv.convexHull_eq,
            hJ_comp.isClosed.closure_eq]
  exact sdiff_eq_empty.mpr hsub

private lemma interior_eq_empty_of_forall_im_eq_zero {S : Set ℂ} (hS : ∀ z ∈ S, z.im = 0) :
    interior S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem : z + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ S := by
    refine interior_subset (hball (mem_ball.mpr ?_))
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have him := hS _ hmem
  have hzim := hS z (interior_subset hz)
  simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, hzim,
    zero_add] at him
  linarith

/-- Sharpness witness for `TauCeti.nonempty_interior_sub_of_nonempty_filledHull_sdiff`: the
compact connected real interval `[0, 1] ⊆ ℂ` has `interior ([0, 1] - [0, 1]) = ∅`, showing that
`(filledHull K \ K).Nonempty` cannot be dropped. -/
theorem interior_sub_ofReal_Icc_zero_one_eq_empty :
    interior ((((↑) : ℝ → ℂ) '' Icc 0 1) - (((↑) : ℝ → ℂ) '' Icc 0 1)) = ∅ := by
  refine interior_eq_empty_of_forall_im_eq_zero ?_
  rintro _ ⟨_, ⟨_, _, rfl⟩, _, ⟨_, _, rfl⟩, rfl⟩
  simp

/-- Pointwise Minkowski sum of the real unit interval `[0, 1] ⊆ ℂ` with itself equals
`[0, 2] ⊆ ℂ`. -/
theorem ofReal_Icc_zero_one_add_self :
    (((↑) : ℝ → ℂ) '' Icc (0 : ℝ) 1) + (((↑) : ℝ → ℂ) '' Icc (0 : ℝ) 1) =
      ((↑) : ℝ → ℂ) '' Icc (0 : ℝ) 2 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩, Complex.ofReal_add x y⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht_half : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨((t / 2 : ℝ) : ℂ), ⟨t / 2, ht_half, rfl⟩,
      ((t / 2 : ℝ) : ℂ), ⟨t / 2, ht_half, rfl⟩, ?_⟩
    dsimp only
    rw [← Complex.ofReal_add, add_halves]

/-- The Minkowski sum `[0, 1] + [0, 1] = [0, 2] ⊆ ℂ` has empty planar interior. -/
theorem interior_add_ofReal_Icc_zero_one_eq_empty :
    interior ((((↑) : ℝ → ℂ) '' Icc (0 : ℝ) 1) + (((↑) : ℝ → ℂ) '' Icc (0 : ℝ) 1)) = ∅ := by
  rw [ofReal_Icc_zero_one_add_self]
  refine interior_eq_empty_of_forall_im_eq_zero ?_
  rintro _ ⟨_, _, rfl⟩
  exact ofReal_im _

end Witnesses

end TauCeti
