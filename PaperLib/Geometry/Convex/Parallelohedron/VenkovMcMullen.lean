module

public import PaperLib.Geometry.Convex.Parallelohedron.Belts

import PaperLib.Geometry.Convex.Parallelohedron.BeltBound
import PaperLib.Geometry.Convex.Parallelohedron.LatticeTiling
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The Venkov--McMullen Characterization of Parallelohedra

Unconditional formalization of the Venkov (1954) and McMullen (1980) characterization of convex
translational tiles and face-to-face lattice tilings (parallelohedra) under standard Lean axioms,
together with its standard corollaries and base-case and sharpness witnesses:

1. **Venkov--McMullen Theorem (`PaperLib.Convex.venkov_mcmullen_parallelohedron`)**: for every
   convex body $P \subseteq E$ in a finite-dimensional real inner product space $E$ equipped with
   an additive Haar measure $\mu$:
   - if $P$ tiles $E$ by a countable family of translates up to $\mu$-null sets, then $P$ is a
     parallelohedron (`Convex.IsParallelohedron P`) (McMullen 1980 necessity, proved via
     `TilingPolytope.lean`, `CentralSymmetry.lean`, `FacetSymmetry.lean`, `BeltGeometry.lean`, and
     `BeltBound.lean`); and
   - if $P$ is a parallelohedron, then $P$ tiles $E$ face-to-face along a full-rank discrete
     lattice $L \le E$ (`Convex.IsFaceToFaceLatticeTiling P L`) (Venkov 1954 / McMullen 1980
     sufficiency, proved via `LatticeTiling.lean`).
2. **Corollaries**:
   - `PaperLib.Convex.IsParallelohedron.exists_isFaceToFaceLatticeTiling`
   - `PaperLib.Convex.isTranslationalTile_iff_isParallelohedron`
   - `PaperLib.Convex.exists_isFaceToFaceLatticeTiling_of_isTranslationalTile`
3. **Base-case and sharpness witnesses**:
   - **Dimension $\le 1$ base case**: `PaperLib.Convex.isParallelohedron_of_finrank_le_one` and
     `PaperLib.Convex.exists_isFaceToFaceLatticeTiling_of_finrank_le_one`.
   - **Belt-cardinality sharpness**: `PaperLib.Convex.planarOctagon` in $\mathbb{R}^2$ is a
     centrally symmetric convex polytope with nonempty interior and centrally symmetric facets, yet
     fails condition (iv) because its belt has cardinality $8$
     (`PaperLib.Convex.not_isParallelohedron_planarOctagon`).
   - **Convexity sharpness**: `PaperLib.Convex.disconnectedOneDimTile` in $\mathbb{R}^1$ is compact
     with nonempty interior and satisfies `MeasureTheory.IsTranslationalTile`, yet is neither convex
     nor a parallelohedron
     (`PaperLib.Convex.isTranslationalTile_and_not_isParallelohedron_disconnectedOneDimTile`).

## Main declarations

- `PaperLib.Convex.venkov_mcmullen_parallelohedron`
- `PaperLib.Convex.IsParallelohedron.exists_isFaceToFaceLatticeTiling`
- `PaperLib.Convex.isTranslationalTile_iff_isParallelohedron`
- `PaperLib.Convex.exists_isFaceToFaceLatticeTiling_of_isTranslationalTile`
- `PaperLib.Convex.isParallelohedron_of_finrank_le_one`,
  `PaperLib.Convex.exists_isFaceToFaceLatticeTiling_of_finrank_le_one`
- `PaperLib.Convex.planarOctagon`, `PaperLib.Convex.not_isParallelohedron_planarOctagon`
- `PaperLib.Convex.disconnectedOneDimTile`,
  `PaperLib.Convex.isTranslationalTile_and_not_isParallelohedron_disconnectedOneDimTile`
-/

public section

open MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Convex

open _root_.Convex

/-! ### 1. The Venkov--McMullen Theorem and Corollaries -/

section VenkovMcMullenPillar

/-- **Venkov--McMullen Characterization of Parallelohedra** (B. A. Venkov, 1954; P. McMullen,
1980): for a compact convex set `P` with nonempty interior in a finite-dimensional real inner
product space `E` equipped with an additive Haar measure `μ`:
1. If `P` tiles `E` by a countable set of translates up to `μ`-null sets, then `P` satisfies the
   four parallelohedron conditions (`Convex.IsParallelohedron P`).
2. Conversely, every parallelohedron `P` tiles `E` face-to-face along a full-rank discrete
   lattice `L ≤ E` (`Convex.IsFaceToFaceLatticeTiling P L`). -/
theorem venkov_mcmullen_parallelohedron {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {P : Set E} (hconv : Convex ℝ P) (hcomp : IsCompact P) (hint : (interior P).Nonempty) :
    ((∃ T : Set E, T.Countable ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → μ ((t₁ +ᵥ P) ∩ (t₂ +ᵥ P)) = 0) ∧
        μ (Set.univ \ ⋃ t ∈ T, t +ᵥ P) = 0) → IsParallelohedron P) ∧
    (IsParallelohedron P → ∃ L : Submodule ℤ E, IsFaceToFaceLatticeTiling P L) :=
  ⟨fun ⟨T, hTc, hdisj, hcov⟩ ↦ by
      have hcov' : μ (Set.univ \ ⋃ t ∈ T, t +ᵥ P) = 0 := by
        have hmeas : MeasurableSet (Set.univ \ ⋃ t ∈ T, t +ᵥ P) :=
          MeasurableSet.univ.diff (MeasurableSet.biUnion hTc fun t _ ↦
            (hcomp.vadd t).isClosed.measurableSet)
        rwa [← Measure.restrict_univ (μ := μ), Measure.restrict_apply hmeas, Set.inter_univ] at hcov
      exact (PaperLib.Geometry.Convex.Parallelohedron.isTranslationalTilingData_of_addHaar μ
        hconv hcomp hint hTc hdisj hcov').isParallelohedron,
    fun hP ↦
      PaperLib.Geometry.Convex.Parallelohedron.exists_isFaceToFaceLatticeTiling_of_isParallelohedron
        hP⟩

/-- Every parallelohedron in a finite-dimensional real inner product space tiles the space
face-to-face along a full-rank discrete `ℤ`-lattice. -/
theorem IsParallelohedron.exists_isFaceToFaceLatticeTiling {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsParallelohedron P) :
    ∃ L : Submodule ℤ E, IsFaceToFaceLatticeTiling P L := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  exact (venkov_mcmullen_parallelohedron μ hP.isPolytope.convex hP.isPolytope.isCompact
    hP.nonempty_interior).2 hP

/-- On `EuclideanSpace ℝ (Fin d)`, a convex compact body with nonempty interior is a translational
tile (`MeasureTheory.IsTranslationalTile`) if and only if it is a parallelohedron. -/
theorem isTranslationalTile_iff_isParallelohedron {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty) :
    MeasureTheory.IsTranslationalTile Ω ↔ IsParallelohedron Ω := by
  have hvm := venkov_mcmullen_parallelohedron (volume : Measure (EuclideanSpace ℝ (Fin d)))
    hconv hcomp hint
  refine ⟨fun htile ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨_, _, _, T, hTc, hdisj, hcov⟩ := MeasureTheory.isTranslationalTile_iff.mp htile
    exact hvm.1 ⟨T, hTc, hdisj, hcov⟩
  · obtain ⟨L, hL⟩ := hvm.2 hP; exact hL.isTranslationalTile hconv hcomp hint

/-- Every convex compact translational tile with nonempty interior in `EuclideanSpace ℝ (Fin d)`
tiles space face-to-face along a full-rank discrete lattice. -/
theorem exists_isFaceToFaceLatticeTiling_of_isTranslationalTile {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    (htile : MeasureTheory.IsTranslationalTile Ω) :
    ∃ L : Submodule ℤ (EuclideanSpace ℝ (Fin d)), IsFaceToFaceLatticeTiling Ω L :=
  IsParallelohedron.exists_isFaceToFaceLatticeTiling
    ((isTranslationalTile_iff_isParallelohedron hconv hcomp hint).mp htile)

end VenkovMcMullenPillar

/-! ### 2. Unconditional Base Case in Dimension `≤ 1` -/

section BaseCaseDimLeOne

private lemma convex_compact_eq_segment_of_finrank_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) {P : Set E}
    (hconv : Convex ℝ P) (hcomp : IsCompact P) (hint : (interior P).Nonempty) :
    ∃ (e : E) (a b : ℝ), ‖e‖ = 1 ∧ a < b ∧ (∀ x : E, x = ⟪x, e⟫ • e) ∧
      P = {x : E | ⟪x, e⟫ ∈ Set.Icc a b} := by
  let b₁ := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let e : E := b₁ 0; have he_norm : ‖e‖ = 1 := b₁.orthonormal.1 0
  have hrepr (x : E) : x = ⟪x, e⟫ • e := by
    simpa [Fin.sum_univ_one, e, real_inner_comm] using (b₁.sum_repr' x).symm
  let f : E → ℝ := fun x ↦ ⟪x, e⟫
  have hf_cont : Continuous f := continuous_id.inner continuous_const
  have hI_ne : (f '' P).Nonempty := (hint.mono interior_subset).image f
  have hI_conn : IsConnected (f '' P) := ⟨hI_ne, hconv.isPreconnected.image f hf_cont.continuousOn⟩
  obtain ⟨a, haI, ha_min⟩ := (hcomp.image hf_cont).exists_isMinOn hI_ne continuousOn_id
  obtain ⟨b, hbI, hb_max⟩ := (hcomp.image hf_cont).exists_isMaxOn hI_ne continuousOn_id
  have hI_eq : f '' P = Set.Icc a b :=
    Subset.antisymm (fun _ ht ↦ ⟨ha_min ht, hb_max ht⟩) (hI_conn.Icc_subset haI hbI)
  have hP_eq : P = {x : E | ⟪x, e⟫ ∈ Set.Icc a b} := by
    ext x; refine ⟨fun hx ↦ hI_eq ▸ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
    obtain ⟨y, hyP, hyf⟩ := hI_eq.symm ▸ hx
    exact (by dsimp [f] at hyf; rw [hrepr x, hrepr y, hyf] : y = x) ▸ hyP
  have hab : a < b := by
    obtain ⟨p, hp⟩ := hint; obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hplus : p + (r / 2) • e ∈ P := interior_subset <| hb <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, he_norm, mul_one]; exact half_lt_self hr
    have hp1 : a ≤ ⟪p, e⟫ := (hP_eq ▸ interior_subset hp).1
    have hp2 : ⟪p + (r / 2) • e, e⟫ ≤ b := (hP_eq ▸ hplus).2
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm] at hp2
    linarith [half_pos hr]
  exact ⟨e, a, b, he_norm, hab, hrepr, hP_eq⟩

/-- **Unconditional base case (`dim E ≤ 1`)**: every convex body in dimension `≤ 1` is a
parallelohedron (proved under standard Lean axioms). -/
theorem isParallelohedron_of_finrank_le_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 1) {P : Set E}
    (hconv : Convex ℝ P) (hcomp : IsCompact P) (hint : (interior P).Nonempty) :
    IsParallelohedron P := by
  classical
  have hno_sf : ∀ G : Set E, ¬ IsSubfacet P G := fun G ↦
    not_isSubfacet_of_affineDim_le_one ((Submodule.finrank_le (vectorSpan ℝ P)).trans hdim)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hP_univ : P = Set.univ := by
      ext x; obtain ⟨y, hy⟩ := hint.mono interior_subset; simp [Subsingleton.elim x y, hy]
    have hP_sing : P = {0} := by ext x; simp [hP_univ, Subsingleton.elim x 0]
    refine ⟨hP_sing ▸ isPolytope_singleton (0 : E), hint,
      PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨0, fun _ _ ↦ hP_univ ▸ mem_univ _⟩,
      fun F hF ↦ ?_, fun G hG ↦ (hno_sf G hG).elim⟩
    have := hF.finrank_vectorSpan; have := Submodule.finrank_le (vectorSpan ℝ P); omega
  · obtain ⟨e, a, b, he_norm, hab, hrepr, hP_eq⟩ :=
      convex_compact_eq_segment_of_finrank_eq_one h1 hconv hcomp hint
    have hP_hull : convexHull ℝ ({a • e, b • e} : Set E) = P := by
      symm; rw [hP_eq, convexHull_pair, segment_eq_image']; ext x
      simp only [mem_ofPred_eq, mem_image]
      refine ⟨fun ⟨hax, hxb⟩ ↦ ⟨(⟪x, e⟫ - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩,
        fun ⟨s, ⟨hs0, hs1⟩, hx⟩ ↦ ?_⟩
      · rw [← sub_smul, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), ← add_smul,
          add_sub_cancel]; exact (hrepr x).symm
      · rw [← hx, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
        exact ⟨by nlinarith, by nlinarith⟩
    have hP_sym : PaperLib.Convex.IsCentrallySymmetric P :=
      PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨((a + b) / 2) • e, fun x hx ↦ by
        rw [hP_eq] at hx ⊢; dsimp only [mem_ofPred_eq] at hx ⊢
        rw [inner_sub_left, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he_norm]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
    refine ⟨⟨{a • e, b • e}, by simpa using hP_hull⟩, hint, hP_sym, fun F hF ↦ ?_,
      fun G hG ↦ (hno_sf G hG).elim⟩
    have hFdim0 : affineDim F = 0 := by
      have := hF.finrank_vectorSpan; have := (Submodule.finrank_le (vectorSpan ℝ P)).trans h1.le
      rw [affineDim_def]; omega
    obtain ⟨x₀, hx₀⟩ := hF.nonempty
    rw [(affineDim_eq_zero_iff_subsingleton.mp hFdim0).eq_singleton_of_mem hx₀,
      PaperLib.Convex.isCentrallySymmetric_iff_forall]
    exact ⟨x₀, fun x hx ↦ by
      rw [mem_singleton_iff] at hx ⊢; subst hx; simp only [two_smul, add_sub_cancel_right]⟩

/-- **Unconditional base case (`dim E ≤ 1`)**: every convex body in dimension `≤ 1` tiles `E`
face-to-face along a full-rank discrete `ℤ`-lattice (proved under standard Lean axioms). -/
theorem exists_isFaceToFaceLatticeTiling_of_finrank_le_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 1) {P : Set E}
    (hconv : Convex ℝ P) (hcomp : IsCompact P) (hint : (interior P).Nonempty) :
    ∃ L : Submodule ℤ E, IsFaceToFaceLatticeTiling P L := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hP_univ : P = Set.univ := by
      ext x; obtain ⟨y, hy⟩ := hint.mono interior_subset; simp [Subsingleton.elim x y, hy]
    refine ⟨⊥, inferInstance,
      ⟨Submodule.eq_top_iff'.mpr fun x ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _⟩,
      by ext x; simp [hP_univ], fun ℓ₁ _ ℓ₂ _ hne ↦ (hne (Subsingleton.elim ℓ₁ ℓ₂)).elim,
      fun ℓ _ _ ↦ by
        have hℓ : ℓ +ᵥ P = Set.univ := by rw [hP_univ]; ext; simp
        rw [hℓ, hP_univ, inter_self]; exact ⟨isFace_self _, isFace_self _⟩⟩
  · obtain ⟨e, a, b, he_norm, hab, hrepr, hP_eq⟩ :=
      convex_compact_eq_segment_of_finrank_eq_one h1 hconv hcomp hint
    let len : ℝ := b - a; have hlen_pos : 0 < len := sub_pos.mpr hab
    have hlin_ind : LinearIndependent ℝ ![len • e] := by
      rw [Fintype.linearIndependent_iff]; intro f hf i; rw [Fin.sum_univ_one] at hf
      have h0 : f 0 * len = 0 := by
        simpa [smul_smul, norm_smul, Real.norm_eq_abs, he_norm] using congrArg norm hf
      exact Fin.eq_zero i ▸ (mul_eq_zero.mp h0).resolve_right hlen_pos.ne'
    let bas : Module.Basis (Fin 1) ℝ E := Module.Basis.mk hlin_ind
      (Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_eq_card hlin_ind, Fintype.card_fin, h1]).ge
    have hbas0 : bas 0 = len • e := by simp [bas]
    let L : Submodule ℤ E := Submodule.span ℤ (Set.range bas)
    have hL_mem (v : E) : v ∈ L ↔ ∃ k : ℤ, v = ((k : ℝ) * len) • e := by
      dsimp only [L]
      rw [show Set.range bas = {len • e} by ext; simp [Fin.exists_fin_one, hbas0, eq_comm],
        Submodule.mem_span_singleton]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]⟩⟩
    have hmem_vadd (k : ℤ) (x : E) : x ∈ (((k : ℝ) * len) • e) +ᵥ P ↔
        ⟪x, e⟫ ∈ Set.Icc (a + (k : ℝ) * len) (b + (k : ℝ) * len) := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, hP_eq]
      simp only [mem_ofPred_eq, inner_add_left, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hint_P (x : E) : x ∈ interior P ↔ ⟪x, e⟫ ∈ Set.Ioo a b := by
      refine ⟨fun hx ↦ ?_, fun hx ↦ mem_interior.mpr ⟨{y : E | ⟪y, e⟫ ∈ Set.Ioo a b},
        fun _ hy ↦ hP_eq.symm ▸ Ioo_subset_Icc_self hy,
        isOpen_Ioo.preimage (continuous_id.inner continuous_const), hx⟩⟩
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hpm (s : ℝ) (hs : |s| < r) : ⟪x, e⟫ + s ∈ Set.Icc a b := by
        have hpt : x + s • e ∈ P := interior_subset <| hb <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            he_norm, mul_one]; exact hs
        rw [hP_eq] at hpt
        simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm] using hpt
      have h₁ := hpm (r / 2) (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      have h₂ := hpm (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      exact ⟨by linarith [h₂.1, half_pos hr], by linarith [h₁.2, half_pos hr]⟩
    have hface_end (c d : ℝ) (hcd : c ≤ d) (hi : Bool) :
        IsFace {x : E | ⟪x, e⟫ ∈ Set.Icc c d} {(if hi then d else c) • e} := by
      let u : E := (if hi then (1 : ℝ) else -1) • e
      suffices {(if hi then d else c) • e} = supportFaceSet {x : E | ⟪x, e⟫ ∈ Set.Icc c d} u by
        rw [this]; exact isFace_supportFaceSet _ _
      ext x; simp only [mem_singleton_iff, mem_supportFaceSet_iff, mem_ofPred_eq, u,
        real_inner_smul_right]
      cases hi
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_le_neg_iff]
        refine ⟨fun hx ↦ ?_, fun ⟨⟨hcx, _⟩, hmax⟩ ↦ ?_⟩
        · subst hx; exact ⟨by simp [real_inner_smul_left, he_norm, hcd],
            fun y hy ↦ by simp [real_inner_smul_left, he_norm, hy.1]⟩
        · have hle := hmax (c • e) (by simp [real_inner_smul_left, he_norm, hcd])
          simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow,
            mul_one] at hle; rw [hrepr x]; congr 1; linarith
      · simp only [↓reduceIte, one_mul]
        refine ⟨fun hx ↦ ?_, fun ⟨⟨_, hxd⟩, hmax⟩ ↦ ?_⟩
        · subst hx; exact ⟨by simp [real_inner_smul_left, he_norm, hcd],
            fun y hy ↦ by simp [real_inner_smul_left, he_norm, hy.2]⟩
        · have hge := hmax (d • e) (by simp [real_inner_smul_left, he_norm, hcd])
          simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow,
            mul_one] at hge; rw [hrepr x]; congr 1; linarith
    refine ⟨L, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · ext x; simp only [mem_iUnion, mem_univ, iff_true]
      let k : ℤ := ⌊(⟪x, e⟫ - a) / len⌋
      refine ⟨⟨((k : ℝ) * len) • e, (hL_mem _).mpr ⟨k, rfl⟩⟩, (hmem_vadd k x).mpr ⟨?_, ?_⟩⟩
      · have := (le_div_iff₀ hlen_pos).mp (Int.floor_le ((⟪x, e⟫ - a) / len)); linarith
      · have := (div_lt_iff₀ hlen_pos).mp (Int.lt_floor_add_one ((⟪x, e⟫ - a) / len))
        dsimp [len] at *; linarith
    · intro ℓ₁ h₁ ℓ₂ h₂ hne
      obtain ⟨k₁, rfl⟩ := (hL_mem ℓ₁).mp h₁; obtain ⟨k₂, rfl⟩ := (hL_mem ℓ₂).mp h₂
      have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
      have h_int (v : E) : interior (v +ᵥ P) = (fun y ↦ v + y) '' interior P := by
        rw [show v +ᵥ P = (Homeomorph.addLeft v) '' P by
          ext z; simp [Set.mem_vadd_set_iff_neg_vadd_mem]]
        exact ((Homeomorph.addLeft v).image_interior P).symm
      rw [Set.disjoint_left, h_int, h_int]; intro x hx₁ hx₂
      obtain ⟨y₁, hy₁, hxy₁⟩ := hx₁; obtain ⟨y₂, hy₂, hxy₂⟩ := hx₂
      rw [hint_P] at hy₁ hy₂
      have heq : (k₁ : ℝ) * len + ⟪y₁, e⟫ = (k₂ : ℝ) * len + ⟪y₂, e⟫ := by
        simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm] using
          congrArg (⟪·, e⟫) (hxy₁.trans hxy₂.symm)
      have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk_ne)
      have hgap : |(k₁ : ℝ) - (k₂ : ℝ)| * len = |⟪y₂, e⟫ - ⟪y₁, e⟫| := by
        rw [← abs_of_pos hlen_pos, ← abs_mul]; congr 1; linarith
      have hlt : |⟪y₂, e⟫ - ⟪y₁, e⟫| < len := by
        rw [abs_lt]; constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
      nlinarith
    · intro ℓ hℓ ⟨x₀, hx₀P, hx₀k⟩; obtain ⟨k, rfl⟩ := (hL_mem ℓ).mp hℓ
      have hP0 : ⟪x₀, e⟫ ∈ Set.Icc a b := by rwa [hP_eq] at hx₀P
      have hPk : ⟪x₀, e⟫ ∈ Set.Icc (a + (k : ℝ) * len) (b + (k : ℝ) * len) :=
        (hmem_vadd k x₀).mp hx₀k
      have hk_bound : k = 0 ∨ k = 1 ∨ k = -1 := by
        have hk1 : (k : ℝ) ≤ 1 :=
          le_of_mul_le_mul_right (by dsimp [len]; linarith [hP0.2, hPk.1]) hlen_pos
        have hk_neg : (-1 : ℝ) ≤ (k : ℝ) :=
          le_of_mul_le_mul_right (by dsimp [len]; linarith [hP0.1, hPk.2]) hlen_pos
        have hle1 : k ≤ 1 := by exact_mod_cast hk1
        have hge1 : -1 ≤ k := by exact_mod_cast hk_neg
        omega
      have hv_eq (k' : ℤ) : (((k' : ℝ) * len) • e) +ᵥ P =
          {x : E | ⟪x, e⟫ ∈ Set.Icc (a + (k' : ℝ) * len) (b + (k' : ℝ) * len)} := by
        ext x; exact hmem_vadd k' x
      rcases hk_bound with rfl | rfl | rfl
      · simp only [Int.cast_zero, zero_mul, zero_smul, zero_vadd, inter_self]
        exact ⟨isFace_self P, isFace_self P⟩
      · have hinter : P ∩ ((((1 : ℤ) : ℝ) * len) • e +ᵥ P) = {b • e} := by
          ext x; rw [mem_inter_iff, hv_eq 1, hP_eq]
          simp only [mem_ofPred_eq, Int.cast_one, one_mul, mem_singleton_iff]
          exact ⟨fun ⟨⟨_, hxb⟩, ⟨hbx, _⟩⟩ ↦ by rw [hrepr x]; congr 1; dsimp [len] at hbx; linarith,
            fun hx ↦ by subst hx; simp [real_inner_smul_left, he_norm, len]; linarith⟩
        rw [hinter, hv_eq 1, hP_eq]; simp only [Int.cast_one, one_mul]
        exact ⟨by simpa using hface_end a b hab.le true,
          by simpa [len] using hface_end (a + len) (b + len) (by linarith) false⟩
      · have hinter : P ∩ ((((-1 : ℤ) : ℝ) * len) • e +ᵥ P) = {a • e} := by
          ext x; rw [mem_inter_iff, hv_eq (-1), hP_eq]
          simp only [mem_ofPred_eq, Int.cast_neg, Int.cast_one, neg_one_mul, mem_singleton_iff]
          exact ⟨fun ⟨⟨hax, _⟩, ⟨_, hxa⟩⟩ ↦ by rw [hrepr x]; congr 1; dsimp [len] at hxa; linarith,
            fun hx ↦ by subst hx; simp [real_inner_smul_left, he_norm, len]; linarith⟩
        rw [hinter, hv_eq (-1), hP_eq]; simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
        exact ⟨by simpa using hface_end a b hab.le false,
          by simpa [len] using hface_end (a + -len) (b + -len) (by linarith) true⟩

end BaseCaseDimLeOne

/-! ### 3. Unconditional Sharpness Witnesses -/

section SharpnessWitnesses

/-- The origin-symmetric planar octagon in `ℝ²`, defined by `|x₀| ≤ 2`, `|x₁| ≤ 2`,
`|x₀ + x₁| ≤ 3`, and `|x₀ - x₁| ≤ 3`, whose `8` vertices are `(±2, ±1)` and `(±1, ±2)`. -/
@[expose] def planarOctagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ 2 ∧ |x 1| ≤ 2 ∧ |x 0 + x 1| ≤ 3 ∧ |x 0 - x 1| ≤ 3}

theorem planarOctagon_def :
    planarOctagon = {x : EuclideanSpace ℝ (Fin 2) |
      |x 0| ≤ 2 ∧ |x 1| ≤ 2 ∧ |x 0 + x 1| ≤ 3 ∧ |x 0 - x 1| ≤ 3} := rfl

@[grind =] theorem mem_planarOctagon_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarOctagon ↔ |x 0| ≤ 2 ∧ |x 1| ≤ 2 ∧ |x 0 + x 1| ≤ 3 ∧ |x 0 - x 1| ≤ 3 := Iff.rfl

private def octVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma octVec_zero (a b : ℝ) : octVec a b 0 = a := rfl

private lemma octVec_one (a b : ℝ) : octVec a b 1 = b := rfl

private lemma inner_octVec (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪x, octVec a b⟫ = x 0 * a + x 1 * b := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, octVec, mul_comm]

private def octDir : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => octVec 1 0 | 1 => octVec (-1) 0 | 2 => octVec 0 1 | 3 => octVec 0 (-1)
  | 4 => octVec 1 1 | 5 => octVec (-1) (-1) | 6 => octVec 1 (-1) | 7 => octVec (-1) 1

private def octRhs : Fin 8 → ℝ
  | 0 | 1 | 2 | 3 => 2 | 4 | 5 | 6 | 7 => 3

private noncomputable def octPt : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => octVec 2 0 | 1 => octVec (-2) 0 | 2 => octVec 0 2 | 3 => octVec 0 (-2)
  | 4 => octVec (3 / 2) (3 / 2) | 5 => octVec (-(3 / 2)) (-(3 / 2))
  | 6 => octVec (3 / 2) (-(3 / 2)) | 7 => octVec (-(3 / 2)) (3 / 2)

private def octQt : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => octVec 2 1 | 1 => octVec (-2) 1 | 2 => octVec 1 2 | 3 => octVec 1 (-2)
  | 4 => octVec 2 1 | 5 => octVec (-2) (-1) | 6 => octVec 2 (-1) | 7 => octVec (-2) 1

/-- **Sharpness of belt-cardinality condition (iv)**: `planarOctagon` is a centrally symmetric
convex polytope in `ℝ²` with nonempty interior and centrally symmetric facets, yet its unique
belt has cardinality `8 ∉ {4, 6}`, so `¬ IsParallelohedron planarOctagon` (proved under standard
Lean axioms). -/
theorem not_isParallelohedron_planarOctagon :
    IsPolytope planarOctagon ∧ (interior planarOctagon).Nonempty ∧
      PaperLib.Convex.IsCentrallySymmetric planarOctagon ∧
      (∀ F : Set (EuclideanSpace ℝ (Fin 2)), IsFacet planarOctagon F →
        PaperLib.Convex.IsCentrallySymmetric F) ∧
      ¬ IsParallelohedron planarOctagon := by
  have hcomp : IsCompact planarOctagon := by
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj 0).continuous
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj 1).continuous
    have hcl : IsClosed planarOctagon := by
      have hset : planarOctagon = ({x | |x 0| ≤ 2} ∩ {x | |x 1| ≤ 2}) ∩
          ({x | |x 0 + x 1| ≤ 3} ∩ {x | |x 0 - x 1| ≤ 3}) := by
        ext x; simp [planarOctagon, and_assoc]
      rw [hset]
      exact ((isClosed_le hc0.abs continuous_const).inter
          (isClosed_le hc1.abs continuous_const)).inter
        ((isClosed_le (hc0.add hc1).abs continuous_const).inter
          (isClosed_le (hc0.sub hc1).abs continuous_const))
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).of_isClosed_subset hcl
      fun x ⟨h0, h1, _, _⟩ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs (x 0), sq_abs (x 1), abs_le.mp h0, abs_le.mp h1]
    nlinarith [norm_nonneg x]
  have hpoly : IsPolytope planarOctagon := by
    have heq : planarOctagon = ⋂ i : Fin 8, {x | (innerSL ℝ (octDir i)) x ≤ octRhs i} := by
      ext x; rw [mem_planarOctagon_iff, mem_iInter]
      refine ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ ?_, fun h ↦ ?_⟩
      · have := abs_le.mp h0; have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
        fin_cases i <;> change ⟪octDir _, x⟫ ≤ octRhs _ <;>
          rw [real_inner_comm] <;> simp only [octDir, octRhs, inner_octVec] <;> linarith
      · have hi (k : Fin 8) : ⟪x, octDir k⟫ ≤ octRhs k := by simpa [real_inner_comm] using h k
        have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
        have h4 := hi 4; have h5 := hi 5; have h6 := hi 6; have h7 := hi 7
        simp only [octDir, octRhs, inner_octVec] at h0 h1 h2 h3 h4 h5 h6 h7
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_iff_exists_halfspace.mpr
        ⟨⟨0, by simp [planarOctagon]⟩, hcomp, 8, fun i ↦ innerSL ℝ (octDir i), octRhs, heq⟩)).2
  have hint : (interior planarOctagon).Nonempty := ⟨0, mem_interior.mpr ⟨Metric.ball 0 1,
    fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hx
      have h0 := abs_le.mp (show |x 0| ≤ 1 by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx.le)
      have h1 := abs_le.mp (show |x 1| ≤ 1 by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1).trans hx.le)
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩
  have hsym : PaperLib.Convex.IsCentrallySymmetric planarOctagon :=
    PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨0, fun x ⟨h0, h1, h2, h3⟩ ↦ by
      simp only [smul_zero, zero_sub, mem_planarOctagon_iff, PiLp.neg_apply, abs_neg]
      exact ⟨h0, h1, by rw [show -x 0 + -x 1 = -(x 0 + x 1) by ring, abs_neg]; exact h2,
        by rw [show -x 0 - -x 1 = -(x 0 - x 1) by ring, abs_neg]; exact h3⟩⟩
  have hdimP : affineDim planarOctagon = 2 := by
    rw [affineDim_def]
    have htop : vectorSpan ℝ planarOctagon = ⊤ := by
      obtain ⟨p, hp⟩ := hint; obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      rw [eq_top_iff]; intro v _; let t := r / (2 * (‖v‖ + 1))
      have ht : 0 < t := div_pos hr (by positivity)
      have hm : p + t • v ∈ planarOctagon := interior_subset <| hb <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]; dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
        nlinarith [norm_nonneg v]
      have hs : t • v ∈ vectorSpan ℝ planarOctagon := by
        simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hm (interior_subset hp)
      simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ planarOctagon).smul_mem t⁻¹ hs
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hfac_sym : ∀ F : Set (EuclideanSpace ℝ (Fin 2)),
      IsFacet planarOctagon F → PaperLib.Convex.IsCentrallySymmetric F := fun F hF ↦ by
    have hFdim : Module.finrank ℝ (vectorSpan ℝ F) = 1 := by
      have := hF.finrank_vectorSpan; rw [affineDim_def] at hdimP; omega
    obtain ⟨x₀, hx₀⟩ := hF.nonempty
    let F₀ : Set (vectorSpan ℝ F) := (vectorSpan ℝ F).subtype ⁻¹' ((-x₀) +ᵥ F)
    have hF₀_conv : Convex ℝ F₀ :=
      ((hpoly.of_isFace hF.isFace).convex.vadd (-x₀)).linear_preimage _
    have hF₀_comp : IsCompact F₀ :=
      (IsClosed.isClosedEmbedding_subtypeVal
        (Submodule.isClosed_of_finiteDimensional _)).isCompact_preimage
        ((hpoly.of_isFace hF.isFace).isCompact.image (continuous_const_vadd (-x₀)))
    have hF₀_int : (interior F₀).Nonempty := by
      have hnot_sub : ¬ F.Subsingleton := fun hs ↦ by
        have := affineDim_eq_zero_iff_subsingleton.mpr hs; rw [affineDim_def] at this; omega
      obtain ⟨y₁, hy₁, y₂, hy₂, h12⟩ := Set.not_subsingleton_iff.mp hnot_sub
      let u : vectorSpan ℝ F := ⟨y₂ - y₁, vsub_mem_vectorSpan ℝ hy₂ hy₁⟩
      have hu_ne : u ≠ 0 := fun h ↦ h12 (sub_eq_zero.mp (congrArg Subtype.val h)).symm
      have hsp : Submodule.span ℝ ({u} : Set (vectorSpan ℝ F)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu_ne, hFdim])
      let p₁ : vectorSpan ℝ F := ⟨y₁ - x₀, vsub_mem_vectorSpan ℝ hy₁ hx₀⟩
      let p₂ : vectorSpan ℝ F := ⟨y₂ - x₀, vsub_mem_vectorSpan ℝ hy₂ hx₀⟩
      have hp₁ : p₁ ∈ F₀ := by simp [F₀, p₁, Set.mem_vadd_set_iff_neg_vadd_mem, hy₁]
      have hp₂ : p₂ ∈ F₀ := by simp [F₀, p₂, Set.mem_vadd_set_iff_neg_vadd_mem, hy₂]
      refine ⟨(1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂, mem_interior.mpr
        ⟨Metric.ball ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) (‖u‖ / 2), fun z hz ↦ ?_,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos (norm_pos_iff.mpr hu_ne))⟩⟩
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (hsp ▸ Submodule.mem_top : z - ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∈ _)
      have ht_lt : |t| < 1 / 2 := by
        rw [Metric.mem_ball, dist_eq_norm, ← ht, norm_smul, Real.norm_eq_abs] at hz
        nlinarith [norm_pos_iff.mpr hu_ne]
      have hpu : p₂ - p₁ = u := Subtype.ext (by dsimp [p₁, p₂, u]; abel)
      have hz_eq : z = (1 / 2 - t) • p₁ + (1 / 2 + t) • p₂ := by
        have h1 : z = (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ + t • (p₂ - p₁) := by
          rw [hpu, ht, add_sub_cancel]
        rw [h1]; module
      rw [hz_eq]
      exact hF₀_conv hp₁ hp₂ (by linarith [(abs_lt.mp ht_lt).2])
        (by linarith [(abs_lt.mp ht_lt).1]) (by ring)
    obtain ⟨c₀, hc₀⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp
      (isParallelohedron_of_finrank_le_one hFdim.le hF₀_conv hF₀_comp hF₀_int).isCentrallySymmetric
    refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr
      ⟨x₀ + (c₀ : EuclideanSpace ℝ (Fin 2)), fun x hx ↦ ?_⟩
    have href := hc₀ ⟨x - x₀, vsub_mem_vectorSpan ℝ hx hx₀⟩
      (by simp [F₀, Set.mem_vadd_set_iff_neg_vadd_mem, hx])
    simp only [F₀, mem_preimage, Submodule.coe_subtype, Set.mem_vadd_set_iff_neg_vadd_mem,
      neg_neg, vadd_eq_add, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_nsmul] at href
    convert href using 1; simp only [two_smul]; abel
  refine ⟨hpoly, hint, hsym, hfac_sym, fun hpar ↦ ?_⟩
  let v₀ : EuclideanSpace ℝ (Fin 2) := octVec 2 1
  have hv₀_face : IsFace planarOctagon {v₀} := by
    have heq : {v₀} = supportFaceSet planarOctagon (octVec 3 2) := by
      ext x; simp only [mem_singleton_iff, mem_supportFaceSet_iff, mem_planarOctagon_iff,
        inner_octVec]
      refine ⟨fun hx ↦ ?_, fun ⟨⟨hx0, _, hx2, _⟩, hmax⟩ ↦ ?_⟩
      · subst hx
        refine ⟨by norm_num [v₀, octVec_zero, octVec_one], fun y ⟨hy0, _, hy2, _⟩ ↦ ?_⟩
        have := abs_le.mp hy0; have := abs_le.mp hy2; simp only [v₀, octVec_zero, octVec_one]
        linarith
      · have hge := hmax v₀ (by norm_num [v₀, octVec_zero, octVec_one])
        simp only [v₀, octVec_zero, octVec_one] at hge
        have := abs_le.mp hx0; have := abs_le.mp hx2
        ext i; fin_cases i <;> simp [v₀, octVec_zero, octVec_one] <;> linarith
    exact heq ▸ isFace_supportFaceSet planarOctagon (octVec 3 2)
  have hv₀_sf : IsSubfacet planarOctagon {v₀} :=
    ⟨hv₀_face, singleton_nonempty v₀, by rw [affineDim_singleton, hdimP]⟩
  have hbelt_eq : belt planarOctagon {v₀} = {F | IsFacet planarOctagon F} := by
    rw [belt_eq_setOf_isFacet_vectorSpan_le hpoly hint hfac_sym hv₀_sf]
    ext F; simp [vectorSpan_singleton]
  let fs (i : Fin 8) : Set (EuclideanSpace ℝ (Fin 2)) := supportFaceSet planarOctagon (octDir i)
  have hpt_in (i : Fin 8) : octPt i ∈ fs i := by
    rw [mem_supportFaceSet_iff]; refine ⟨?_, fun y hy ↦ ?_⟩
    · fin_cases i <;> norm_num [octPt, mem_planarOctagon_iff, octVec_zero, octVec_one]
    · fin_cases i <;>
        simp only [octDir, octPt, inner_octVec, octVec_zero, octVec_one]
      · linarith [(abs_le.mp hy.1).2]
      · linarith [(abs_le.mp hy.1).1]
      · linarith [(abs_le.mp hy.2.1).2]
      · linarith [(abs_le.mp hy.2.1).1]
      · linarith [(abs_le.mp hy.2.2.1).2]
      · linarith [(abs_le.mp hy.2.2.1).1]
      · linarith [(abs_le.mp hy.2.2.2).2]
      · linarith [(abs_le.mp hy.2.2.2).1]
  have hqt_in (i : Fin 8) : octQt i ∈ fs i := by
    rw [mem_supportFaceSet_iff]; refine ⟨?_, fun y hy ↦ ?_⟩
    · fin_cases i <;> norm_num [octQt, mem_planarOctagon_iff, octVec_zero, octVec_one]
    · fin_cases i <;>
        simp only [octDir, octQt, inner_octVec, octVec_zero, octVec_one]
      · linarith [(abs_le.mp hy.1).2]
      · linarith [(abs_le.mp hy.1).1]
      · linarith [(abs_le.mp hy.2.1).2]
      · linarith [(abs_le.mp hy.2.1).1]
      · linarith [(abs_le.mp hy.2.2.1).2]
      · linarith [(abs_le.mp hy.2.2.1).1]
      · linarith [(abs_le.mp hy.2.2.2).2]
      · linarith [(abs_le.mp hy.2.2.2).1]
  have hfs_fac : ∀ i : Fin 8, IsFacet planarOctagon (fs i) := fun i ↦ by
    have hface : IsFace planarOctagon (fs i) := isFace_supportFaceSet _ _
    have hpq : octPt i ≠ octQt i := by
      intro h; fin_cases i
      · have := congrArg (· 1) h; norm_num [octPt, octQt, octVec_one] at this
      · have := congrArg (· 1) h; norm_num [octPt, octQt, octVec_one] at this
      · have := congrArg (· 0) h; norm_num [octPt, octQt, octVec_zero] at this
      · have := congrArg (· 0) h; norm_num [octPt, octQt, octVec_zero] at this
      · have := congrArg (· 0) h; norm_num [octPt, octQt, octVec_zero] at this
      · have := congrArg (· 0) h; norm_num [octPt, octQt, octVec_zero] at this
      · have := congrArg (· 0) h; norm_num [octPt, octQt, octVec_zero] at this
      · have := congrArg (· 0) h; norm_num [octPt, octQt, octVec_zero] at this
    have hnot : fs i ≠ planarOctagon := fun h ↦ by
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ fs i := h.symm ▸ by simp [planarOctagon]
      have hle := (mem_supportFaceSet_iff.mp h0).2 (octPt i)
        (mem_supportFaceSet_iff.mp (hpt_in i)).1
      fin_cases i <;>
        simp only [octDir, octPt, inner_octVec, octVec_zero, octVec_one, PiLp.zero_apply] at hle <;>
        norm_num at hle
    rw [isFacet_iff_finrank_vectorSpan]; refine ⟨hface, ⟨octPt i, hpt_in i⟩, ?_⟩
    have hle : Module.finrank ℝ (vectorSpan ℝ (fs i)) ≤ 2 :=
      (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin])
    have hne0 : Module.finrank ℝ (vectorSpan ℝ (fs i)) ≠ 0 := fun h0 ↦
      hpq ((affineDim_eq_zero_iff_subsingleton.mp h0) (hpt_in i) (hqt_in i))
    have hne2 : Module.finrank ℝ (vectorSpan ℝ (fs i)) ≠ 2 := fun h2 ↦ by
      have hsp : vectorSpan ℝ (fs i) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [h2, finrank_euclideanSpace_fin])
      obtain ⟨u, hu⟩ := (isFace_iff_exists_supportFaceSet ⟨octPt i, hpt_in i⟩).mp hface
      have hu0 : u = 0 := by
        have hmem : u ∈ (vectorSpan ℝ (fs i))ᗮ :=
          normalCone_subset_orthogonal_vectorSpan planarOctagon (fs i)
            (mem_normalCone_iff.mpr (by rw [hu]))
        rw [hsp, Submodule.top_orthogonal_eq_bot] at hmem
        exact (Submodule.mem_bot ℝ).mp hmem
      exact hnot (by simp [hu, hu0])
    have hdimP' : Module.finrank ℝ (vectorSpan ℝ planarOctagon) = 2 := hdimP
    omega
  have hfs_inj : Function.Injective fs := fun i j hij ↦ by
    by_contra hne
    have hmem : octPt i ∈ fs j := hij ▸ hpt_in i
    have hmax := (mem_supportFaceSet_iff.mp hmem).2 (octPt j)
      (mem_supportFaceSet_iff.mp (hpt_in j)).1
    fin_cases i <;> fin_cases j <;> first | exact hne rfl |
      (simp only [octDir, octPt, inner_octVec, octVec_zero, octVec_one] at hmax; norm_num at hmax)
  have hge8 : 8 ≤ (belt planarOctagon {v₀}).ncard := by
    rw [hbelt_eq]
    calc 8 = (Set.range fs).ncard := by
          rw [Set.ncard_range_of_injective hfs_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ {F | IsFacet planarOctagon F}.ncard :=
          Set.ncard_le_ncard (Set.range_subset_iff.mpr hfs_fac) hpoly.finite_facets
  rcases hpar.belt_ncard_eq_four_or_six hv₀_sf with h4 | h6 <;> omega

/-- A disconnected compact subset of `ℝ¹` with nonempty interior: `[0, 1/2] ∪ [1, 3/2]`. It tiles
`ℝ¹` by translations (`MeasureTheory.IsTranslationalTile`) yet is neither convex nor a
parallelohedron. -/
@[expose] def disconnectedOneDimTile : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∨ x 0 ∈ Set.Icc (1 : ℝ) (3 / 2)}

theorem disconnectedOneDimTile_def :
    disconnectedOneDimTile =
      {x : EuclideanSpace ℝ (Fin 1) |
        x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∨ x 0 ∈ Set.Icc (1 : ℝ) (3 / 2)} := rfl

@[simp, grind =] theorem mem_disconnectedOneDimTile_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ disconnectedOneDimTile ↔
      x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∨ x 0 ∈ Set.Icc (1 : ℝ) (3 / 2) := Iff.rfl

/-- **Sharpness of the convexity hypothesis**: `disconnectedOneDimTile` is compact with nonempty
interior and tiles `ℝ¹` by translations (`MeasureTheory.IsTranslationalTile`), yet fails
convexity and hence is not a parallelohedron (proved under standard Lean axioms). -/
theorem isTranslationalTile_and_not_isParallelohedron_disconnectedOneDimTile :
    IsCompact disconnectedOneDimTile ∧ (interior disconnectedOneDimTile).Nonempty ∧
      MeasureTheory.IsTranslationalTile disconnectedOneDimTile ∧
      ¬ Convex ℝ disconnectedOneDimTile ∧ ¬ IsParallelohedron disconnectedOneDimTile := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he1 (t : ℝ) : (t • e1) 0 = t := by simp [e1]
  have hcomp : IsCompact disconnectedOneDimTile := by
    have hcl : IsClosed disconnectedOneDimTile :=
      (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).union
        (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2).of_isClosed_subset hcl
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> nlinarith
    nlinarith [norm_nonneg x]
  have hint : (interior disconnectedOneDimTile).Nonempty :=
    ⟨(1 / 4 : ℝ) • e1, mem_interior.mpr ⟨{x | x 0 ∈ Set.Ioo (0 : ℝ) (1 / 2)},
      fun _ hx ↦ Or.inl (Ioo_subset_Icc_self hx),
      isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous, by simp [he1]; norm_num⟩⟩
  have hnot_conv : ¬ Convex ℝ disconnectedOneDimTile := fun hconv ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ disconnectedOneDimTile :=
      Or.inl ⟨le_rfl, by norm_num⟩
    have h1 : (1 : ℝ) • e1 ∈ disconnectedOneDimTile :=
      Or.inr ⟨by rw [he1], by rw [he1]; norm_num⟩
    have hmid := hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num)
    simp only [mem_disconnectedOneDimTile_iff, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, mul_zero, zero_add, he1] at hmid
    rcases hmid with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  have htile : MeasureTheory.IsTranslationalTile disconnectedOneDimTile := by
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | x 0 ∈ Set.Ico (0 : ℝ) (1 / 2) ∨ x 0 ∈ Set.Ico (1 : ℝ) (3 / 2)}
    have hmeas0 : MeasurableSet Ω₀ :=
      (measurableSet_Ico.preimage (EuclideanSpace.proj 0).continuous.measurable).union
        (measurableSet_Ico.preimage (EuclideanSpace.proj 0).continuous.measurable)
    let T : Set (EuclideanSpace ℝ (Fin 1)) :=
      Set.range (fun k : ℤ ↦ ((2 * k : ℤ) : ℝ) • e1) ∪
      Set.range (fun k : ℤ ↦ (((2 * k : ℤ) : ℝ) + 1 / 2) • e1)
    have hvol_Ico (a b : ℝ) :
        volume ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico a b}) = ENNReal.ofReal (b - a) := by
      have hpre : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico a b} =
          (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
            Set.univ.pi (fun _ : Fin 1 ↦ Set.Ico a b) := by ext x; simp [Fin.forall_fin_one]
      have hvp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
      rw [hpre, hvp.measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi,
        Measure.pi_pi, Fin.prod_univ_one, Real.volume_Ico]
    have hvol0 : volume Ω₀ = 1 := by
      have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (0 : ℝ) (1 / 2)}
          {x | x 0 ∈ Set.Ico (1 : ℝ) (3 / 2)} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      change volume ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (0 : ℝ) (1 / 2)} ∪
        {x | x 0 ∈ Set.Ico (1 : ℝ) (3 / 2)}) = 1
      rw [measure_union hdisj
        (measurableSet_Ico.preimage (EuclideanSpace.proj 0).continuous.measurable),
        hvol_Ico 0 (1 / 2), hvol_Ico 1 (3 / 2),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have huniq (x t : EuclideanSpace ℝ (Fin 1)) (ht : t ∈ T) (hxt : x ∈ t +ᵥ Ω₀) :
        t = (if 2 * x 0 - 2 * (⌊x 0 / 2⌋ : ℝ) * 2 < 1 ∨
          (2 ≤ 2 * x 0 - 2 * (⌊x 0 / 2⌋ : ℝ) * 2 ∧ 2 * x 0 - 2 * (⌊x 0 / 2⌋ : ℝ) * 2 < 3)
          then ((2 * ⌊x 0 / 2⌋ : ℤ) : ℝ) • e1
          else (((2 * ⌊x 0 / 2⌋ : ℤ) : ℝ) + 1 / 2) • e1) := by
      have hmem : (0 ≤ x 0 - t 0 ∧ x 0 - t 0 < 1 / 2) ∨ (1 ≤ x 0 - t 0 ∧ x 0 - t 0 < 3 / 2) := by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hxt
        simpa [Ω₀, sub_eq_neg_add] using hxt
      rcases ht with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hfl : ⌊x 0 / 2⌋ = k := Int.floor_eq_iff.mpr <| by
          simp only [he1, Int.cast_mul, Int.cast_ofNat] at hmem
          rcases hmem with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hfl]; simp only [he1, Int.cast_mul, Int.cast_ofNat] at hmem
        have hc : 2 * x 0 - 2 * (k : ℝ) * 2 < 1 ∨
            (2 ≤ 2 * x 0 - 2 * (k : ℝ) * 2 ∧ 2 * x 0 - 2 * (k : ℝ) * 2 < 3) :=
          hmem.imp (fun h ↦ by linarith) (fun h ↦ ⟨by linarith, by linarith⟩)
        simp only [hc, ↓reduceIte]
      · have hfl : ⌊x 0 / 2⌋ = k := Int.floor_eq_iff.mpr <| by
          simp only [he1, Int.cast_mul, Int.cast_ofNat] at hmem
          rcases hmem with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hfl]; simp only [he1, Int.cast_mul, Int.cast_ofNat] at hmem
        have hnc : ¬ (2 * x 0 - 2 * (k : ℝ) * 2 < 1 ∨
            (2 ≤ 2 * x 0 - 2 * (k : ℝ) * 2 ∧ 2 * x 0 - 2 * (k : ℝ) * 2 < 3)) := by
          push Not; rcases hmem with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, fun _ ↦ by linarith⟩
        simp only [hnc, ↓reduceIte]
    have htile0 : MeasureTheory.IsTranslationalTile Ω₀ := by
      rw [MeasureTheory.isTranslationalTile_iff]
      refine ⟨hmeas0, by rw [hvol0]; exact zero_lt_one, by rw [hvol0]; exact ENNReal.one_lt_top,
        T, (Set.countable_range _).union (Set.countable_range _), fun t₁ ht₁ t₂ ht₂ hne ↦ ?_, ?_⟩
      · suffices (t₁ +ᵥ Ω₀) ∩ (t₂ +ᵥ Ω₀) = ∅ by simp [this]
        ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        exact fun ⟨hx₁, hx₂⟩ ↦ hne ((huniq x t₁ ht₁ hx₁).trans (huniq x t₂ ht₂ hx₂).symm)
      · suffices Set.univ \ ⋃ t ∈ T, t +ᵥ Ω₀ = ∅ by rw [this]; exact measure_empty
        ext x; simp only [mem_sdiff, mem_univ, true_and, mem_iUnion, exists_prop,
          mem_empty_iff_false, iff_false, not_not]
        let k : ℤ := ⌊x 0 / 2⌋
        have hk_le : 2 * (k : ℝ) ≤ x 0 := by linarith [Int.floor_le (x 0 / 2)]
        have hk_lt : x 0 < 2 * (k : ℝ) + 2 := by linarith [Int.lt_floor_add_one (x 0 / 2)]
        by_cases h1 : x 0 < 2 * (k : ℝ) + 1 / 2
        · refine ⟨((2 * k : ℤ) : ℝ) • e1, Or.inl ⟨k, rfl⟩, ?_⟩
          rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
          exact Or.inl ⟨by simp [he1]; linarith, by simp [he1]; linarith⟩
        · by_cases h2 : x 0 < 2 * (k : ℝ) + 1
          · refine ⟨(((2 * k : ℤ) : ℝ) + 1 / 2) • e1, Or.inr ⟨k, rfl⟩, ?_⟩
            rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
            exact Or.inl ⟨by simp [he1]; linarith, by simp [he1]; linarith⟩
          · by_cases h3 : x 0 < 2 * (k : ℝ) + 3 / 2
            · refine ⟨((2 * k : ℤ) : ℝ) • e1, Or.inl ⟨k, rfl⟩, ?_⟩
              rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
              exact Or.inr ⟨by simp [he1]; linarith, by simp [he1]; linarith⟩
            · refine ⟨(((2 * k : ℤ) : ℝ) + 1 / 2) • e1, Or.inr ⟨k, rfl⟩, ?_⟩
              rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
              exact Or.inr ⟨by simp [he1]; linarith, by simp [he1]; linarith⟩
    have hae : Ω₀ =ᵐ[volume] disconnectedOneDimTile := by
      rw [ae_eq_set]
      have h1 : Ω₀ \ disconnectedOneDimTile = ∅ := by
        ext x; simp only [mem_sdiff, Ω₀, disconnectedOneDimTile, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun h ↦ h.imp (fun ⟨a, b⟩ ↦ ⟨a, b.le⟩) (fun ⟨a, b⟩ ↦ ⟨a, b.le⟩)
      have h2 : disconnectedOneDimTile \ Ω₀ ⊆ {(1 / 2 : ℝ) • e1, (3 / 2 : ℝ) • e1} :=
        fun x ⟨hxD, hx0⟩ ↦ by
          have hx_eq (t : ℝ) (ht : x 0 = t) : x = t • e1 := by ext i; rw [Fin.eq_zero i, ht, he1]
          rcases hxD with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl (hx_eq (1 / 2) (le_antisymm h1 (not_lt.mp fun h ↦ hx0 (Or.inl ⟨h0, h⟩))))
          · exact Or.inr (hx_eq (3 / 2) (le_antisymm h1 (not_lt.mp fun h ↦ hx0 (Or.inr ⟨h0, h⟩))))
      exact ⟨by simp [h1], measure_mono_null h2 ((Set.toFinite _).measure_zero volume)⟩
    exact htile0.congr_ae hcomp.isClosed.measurableSet hae
  exact ⟨hcomp, hint, htile, hnot_conv, fun hpar ↦ hnot_conv hpar.isPolytope.convex⟩

end SharpnessWitnesses

end PaperLib.Convex
