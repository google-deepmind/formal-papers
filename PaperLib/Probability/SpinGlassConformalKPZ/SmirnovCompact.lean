/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovUnique

/-!
# Equicontinuity, Boundary Limits, and Subsequential Compactness for Smirnov Observables

This module establishes Arzelà–Ascoli compactness and continuous boundary extensions for the three
discrete Smirnov observables `(H_A, H_B, H_C)` along any sequence of mesh scales `δ n → 0+` of
fixed boundary orientation (`ccw : Bool`):
1. Diagonal subsequence extraction (`exists_subseq_tendsto_Icc_triple`) on countable dense sets.
2. Rotated corner convergence bounds (`one_sub_smirnovHB_le_of_walk_to_corner0`,
   `one_sub_smirnovHC_le_of_walk_to_corner1`).
3. Unified `(ccw : Bool)` parameterization and boundary-arc localization on `CardyChart`.
4. Uniform interior equicontinuity on compacts `K ⊆ S.Ω` at arbitrary `HexVertex`es.
5. Boundary oscillation, side-vanishing, and corner-value estimates at every `w ∈ frontier T`.
6. Main theorem `CardyChart.exists_subseq_limit_observables`: extracts continuous limit functions
   `(hA, hB, hC)` on `closure S.Ω` with uniform convergence on compacts and exact boundary values.
-/

@[expose] public section
noncomputable section

open Complex Filter Metric Set Topology
open PaperLib.Probability

namespace ProbabilityTheory

private lemma sqrt3_pos_sc : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

/-! ### Section 1: Countable Diagonal Extraction and Rotated Corner Bounds -/

/-- Cantor diagonal subsequence extraction for sequences of `[0, 1]³`-valued functions on `ℕ`. -/
theorem exists_subseq_tendsto_Icc_triple
    (f : ℕ → ℕ → ℝ × ℝ × ℝ)
    (hbd : ∀ n k, (f n k).1 ∈ Icc (0 : ℝ) 1 ∧ (f n k).2.1 ∈ Icc (0 : ℝ) 1 ∧
      (f n k).2.2 ∈ Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ L : ℝ × ℝ × ℝ, Tendsto (fun n ↦ f (φ n) k) atTop (𝓝 L) := by
  let B : Set (ℝ × ℝ × ℝ) := (Icc (0 : ℝ) 1) ×ˢ ((Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hstep : ∀ (k : ℕ) (p : {α : ℕ → ℕ // StrictMono α}), ∃ β : ℕ → ℕ, StrictMono β ∧ ∃ L ∈ B,
      Tendsto (fun n ↦ f (p.val (β n)) k) atTop (𝓝 L) := fun k p ↦ by
    obtain ⟨L, hLB, β, hβm, hβlim⟩ :=
      hB.tendsto_subseq fun n ↦ ⟨(hbd (p.val n) k).1, (hbd (p.val n) k).2.1, (hbd (p.val n) k).2.2⟩
    exact ⟨β, hβm, L, hLB, hβlim⟩
  let stepβ (k : ℕ) (p : {α : ℕ → ℕ // StrictMono α}) : ℕ → ℕ := Classical.choose (hstep k p)
  have hstepβ_spec : ∀ k p, StrictMono (stepβ k p) ∧ ∃ L ∈ B,
      Tendsto (fun n ↦ f (p.val (stepβ k p n)) k) atTop (𝓝 L) :=
    fun k p ↦ Classical.choose_spec (hstep k p)
  let seq : ℕ → {α : ℕ → ℕ // StrictMono α} := Nat.rec ⟨id, strictMono_id⟩ fun k p ↦
    ⟨p.val ∘ stepβ k p, p.property.comp (hstepβ_spec k p).1⟩
  have hseq_sub : ∀ k d, ∃ γ : ℕ → ℕ, StrictMono γ ∧ (seq (k + d)).val = (seq k).val ∘ γ := by
    intro k d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨γ, hγm, hγeq⟩ := ih
      refine ⟨γ ∘ stepβ (k + d) (seq (k + d)), hγm.comp (hstepβ_spec _ _).1, ?_⟩
      change (seq (k + d)).val ∘ stepβ (k + d) (seq (k + d)) = (seq k).val ∘ (γ ∘ stepβ _ _)
      rw [hγeq]; rfl
  let φ : ℕ → ℕ := fun n ↦ (seq n).val n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    change (seq n).val n < (seq n).val (stepβ n (seq n) (n + 1))
    exact (seq n).property (lt_of_le_of_lt ((hstepβ_spec n (seq n)).1.id_le n)
      ((hstepβ_spec n (seq n)).1 (Nat.lt_succ_self n)))
  refine ⟨φ, hφ_mono, fun k ↦ ?_⟩
  obtain ⟨L, _, hL⟩ := (hstepβ_spec k (seq k)).2
  refine ⟨L, ?_⟩
  let idx : ℕ → ℕ := fun n ↦ if h : k + 1 ≤ n then
    Classical.choose (hseq_sub (k + 1) (n - (k + 1))) n else 0
  have hidx_spec : ∀ n, k + 1 ≤ n → φ n = (seq (k + 1)).val (idx n) ∧ n ≤ idx n := by
    intro n hn
    have hspec := Classical.choose_spec (hseq_sub (k + 1) (n - (k + 1)))
    have hidx_eq : idx n = Classical.choose (hseq_sub (k + 1) (n - (k + 1))) n := by
      simp only [idx, hn, ↓reduceDIte]
    rw [hidx_eq]
    refine ⟨?_, hspec.1.id_le n⟩
    have hadd : k + 1 + (n - (k + 1)) = n := by omega
    have hseq_eq : (seq (k + 1 + (n - (k + 1)))).val n = φ n := by
      dsimp only [φ]; rw [hadd]
    have hfun := congrArg (fun g : ℕ → ℕ ↦ g n) hspec.2; exact hseq_eq.symm.trans hfun
  have hidx_top : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    exact ⟨max M (k + 1), fun n hn ↦
      le_trans (le_max_left _ _) (le_trans hn (hidx_spec n (le_trans (le_max_right _ _) hn)).2)⟩
  have hcomp : Tendsto (fun n ↦ f ((seq (k + 1)).val (idx n)) k) atTop (𝓝 L) := hL.comp hidx_top
  refine hcomp.congr' (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
  dsimp only; rw [(hidx_spec n hn).1]

/-- Rotated corner convergence bound `1 - H_B(z) ≤ O(((r + 5 δ)/(R - δ))^η)` at `e₀`. -/
theorem one_sub_smirnovHB_le_of_walk_to_corner0 {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} {j : Fin 3}
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z j) (hexLeft e₀))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : r + 2 * δ < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfarB : ∀ e ∈ bdryArc D e₀ k₁ k₂, R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) :
    1 - smirnovHB D e₀ k₁ k₂ z ≤ armConst * ((r + 5 * δ) / (R - δ)) ^ armExp := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  have hret : (bdryNext D)^[bdryOrbitLen D e₀ - k₁] (rot1Edge D e₀ k₁) = e₀ := by
    change (bdryNext D)^[bdryOrbitLen D e₀ - k₁] ((bdryNext D)^[k₁] e₀) = e₀
    rw [← Function.iterate_add_apply, show bdryOrbitLen D e₀ - k₁ + k₁ = bdryOrbitLen D e₀ by
      have := hc.k1_lt_k2; have := hc.k2_lt_N; omega]
    exact (bdryOrbitLen_spec he₀).2.1
  have hfar' : ∀ e ∈ bdryArc D (rot1Edge D e₀ k₁) 0 (k₂ - k₁),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖ := by
    rw [bdryArc_rot1_A he₀ hc]; exact hfarB
  exact one_sub_smirnovHA_le_of_walk_to_cornerC hD he₁ (rot1_corners he₀ hc)
    (γ.copy rfl (by rw [hret]))
    (fun f hf ↦ hγD f (by simpa [SimpleGraph.Walk.support_copy] using hf))
    hδ hr hR (fun f hf ↦ hγ_ball f (by simpa [SimpleGraph.Walk.support_copy] using hf)) hfar'

/-- Rotated corner convergence bound `1 - H_C(z) ≤ O(((r + 5 δ)/(R - δ))^η)` at `k₁`. -/
theorem one_sub_smirnovHC_le_of_walk_to_corner1 {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} {j : Fin 3}
    (γ : SimpleGraph.triangularLatticeGraph.Walk (hexFace z j) (hexLeft ((bdryNext D)^[k₁] e₀)))
    (hγD : ∀ f ∈ γ.support, f ∈ D)
    {δ : ℝ} (hδ : 0 < δ) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : r + 2 * δ < R)
    (hγ_ball : ∀ f ∈ γ.support, ‖(δ : ℂ) * triangularEmbed f - c‖ ≤ r)
    (hfarC : ∀ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖) :
    1 - smirnovHC D e₀ k₁ k₂ z ≤ armConst * ((r + 5 * δ) / (R - δ)) ^ armExp := by
  have he₁ : rot1Edge D e₀ k₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  rw [smirnovHC_eq_smirnovHB_rot1 he₀ hc]
  exact one_sub_smirnovHB_le_of_walk_to_corner0 hD he₁ (rot1_corners he₀ hc) γ hγD hδ hr hR
    hγ_ball (by rw [bdryArc_rot1_B he₀ hc]; exact hfarC)

/-- A lattice site whose scaled Voronoi cell contains `z` (for `δ > 0`). -/
def evalSite (δ : ℝ) (z : ℂ) : ℤ × ℤ := @dite (ℤ × ℤ) (0 < δ) (Classical.propDecidable _)
  (fun hδ ↦ Classical.choose
    (Set.mem_iUnion.mp ((iUnion_triangularVoronoiCell hδ).symm ▸ Set.mem_univ z))) (fun _ ↦ (0, 0))

/-- Canonical dual hexagonal vertex near `z` at mesh scale `δ`. -/
def evalVert (δ : ℝ) (z : ℂ) : HexVertex := (evalSite δ z, false)

@[simp] theorem hexFace_evalVert (δ : ℝ) (z : ℂ) :
    hexFace (evalVert δ z) 2 = evalSite δ z := rfl

theorem mem_triangularVoronoiCell_evalSite {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    z ∈ triangularVoronoiCell δ (evalSite δ z) := by
  unfold evalSite; simp only [hδ, ↓reduceDIte]
  exact Classical.choose_spec
    (Set.mem_iUnion.mp ((iUnion_triangularVoronoiCell hδ).symm ▸ Set.mem_univ z))

theorem dist_hexFace_hexEmbed_le {δ : ℝ} (hδ : 0 < δ) (v : HexVertex) (j : Fin 3) :
    dist ((δ : ℂ) * triangularEmbed (hexFace v j)) ((δ : ℂ) * hexEmbed v) ≤ δ := by
  rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have h1 : ‖triangularEmbed (hexFace v j) - hexEmbed v‖ ≤ 1 := by
    have := dist_le_of_mem_triangularVoronoiCell one_pos (hexEmbed_mem_voronoi_hexFace v j)
    rwa [dist_comm, Complex.dist_eq, Complex.ofReal_one, one_mul] at this
  exact mul_le_of_le_one_right hδ.le h1

theorem dist_hexEmbed_evalVert_le {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    dist ((δ : ℂ) * hexEmbed (evalVert δ z)) z ≤ 2 * δ := by
  have h1 := dist_hexFace_hexEmbed_le hδ (evalVert δ z) 2; rw [hexFace_evalVert, dist_comm] at h1
  have h2 := dist_le_of_mem_triangularVoronoiCell hδ (mem_triangularVoronoiCell_evalSite hδ z)
  rw [dist_comm] at h2; linarith [dist_triangle ((δ : ℂ) * hexEmbed (evalVert δ z))
    ((δ : ℂ) * triangularEmbed (evalSite δ z)) z]

/-! ### Section 2: Unified `(ccw : Bool)` Parameterization on `CardyChart` -/

namespace CardyChart

variable (S : CardyChart)

/-- First corner index for orientation `ccw` (`idx1` if CCW, `idx2` if CW). -/
def k1Of (ccw : Bool) (δ : ℝ) : ℕ :=
  if ccw then PaperLib.Probability.CardyChart.idx1 S δ else PaperLib.Probability.CardyChart.idx2 S δ

/-- Second corner index for orientation `ccw` (`idx2` if CCW, `idx1` if CW). -/
def k2Of (ccw : Bool) (δ : ℝ) : ℕ :=
  if ccw then PaperLib.Probability.CardyChart.idx2 S δ else PaperLib.Probability.CardyChart.idx1 S δ

/-- Orientation predicate `idx1 < idx2` (CCW) or `idx2 < idx1` (CW). -/
def orientCond (ccw : Bool) (δ : ℝ) : Prop :=
  if ccw then PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ
  else PaperLib.Probability.CardyChart.idx2 S δ < PaperLib.Probability.CardyChart.idx1 S δ

/-- First triangle side for orientation `ccw`. -/
def sideAOf (_S : CardyChart) (ccw : Bool) : Set ℂ :=
  if ccw then segment ℝ (0 : ℂ) 1 else segment ℝ equilateralTopVertex (0 : ℂ)

/-- Second triangle side for orientation `ccw` (always `[1, τ]`). -/
def sideBOf (_S : CardyChart) (_ccw : Bool) : Set ℂ := segment ℝ (1 : ℂ) equilateralTopVertex

/-- Third triangle side for orientation `ccw`. -/
def sideCOf (_S : CardyChart) (ccw : Bool) : Set ℂ :=
  if ccw then segment ℝ equilateralTopVertex (0 : ℂ) else segment ℝ (0 : ℂ) 1

/-- Second corner vertex on `equilateralTriangle` (`1` if CCW, `τ` if CW). -/
def pt1Of (_S : CardyChart) (ccw : Bool) : ℂ := if ccw then (1 : ℂ) else equilateralTopVertex

/-- Third corner vertex on `equilateralTriangle` (`τ` if CCW, `1` if CW). -/
def pt2Of (_S : CardyChart) (ccw : Bool) : ℂ := if ccw then equilateralTopVertex else (1 : ℂ)

/-- Discrete boundary edge at `k1Of ccw δ`. -/
def cornerEdge1Of (ccw : Bool) (δ : ℝ) : HexDirEdge :=
  if ccw then PaperLib.Probability.CardyChart.corner1 S δ
  else PaperLib.Probability.CardyChart.corner2 S δ

/-- Discrete boundary edge at `k2Of ccw δ`. -/
def cornerEdge2Of (ccw : Bool) (δ : ℝ) : HexDirEdge :=
  if ccw then PaperLib.Probability.CardyChart.corner2 S δ
  else PaperLib.Probability.CardyChart.corner1 S δ

/-- Unified discrete observable `H_A` on `CardyChart` for orientation `ccw`. -/
def obsHA (ccw : Bool) (δ : ℝ) (v : HexVertex) : ℝ :=
  smirnovHA (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
    (S.k1Of ccw δ) (S.k2Of ccw δ) v

/-- Unified discrete observable `H_B` on `CardyChart` for orientation `ccw`. -/
def obsHB (ccw : Bool) (δ : ℝ) (v : HexVertex) : ℝ :=
  smirnovHB (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
    (S.k1Of ccw δ) (S.k2Of ccw δ) v

/-- Unified discrete observable `H_C` on `CardyChart` for orientation `ccw`. -/
def obsHC (ccw : Bool) (δ : ℝ) (v : HexVertex) : ℝ :=
  smirnovHC (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
    (S.k1Of ccw δ) (S.k2Of ccw δ) v

@[simp] theorem k1Of_true (δ : ℝ) : S.k1Of true δ = PaperLib.Probability.CardyChart.idx1 S δ := rfl
@[simp] theorem k1Of_false (δ : ℝ) :
    S.k1Of false δ = PaperLib.Probability.CardyChart.idx2 S δ := rfl
@[simp] theorem k2Of_true (δ : ℝ) : S.k2Of true δ = PaperLib.Probability.CardyChart.idx2 S δ := rfl
@[simp] theorem k2Of_false (δ : ℝ) :
    S.k2Of false δ = PaperLib.Probability.CardyChart.idx1 S δ := rfl
@[simp] theorem orientCond_true (δ : ℝ) : S.orientCond true δ =
    (PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ) := rfl
@[simp] theorem orientCond_false (δ : ℝ) : S.orientCond false δ =
    (PaperLib.Probability.CardyChart.idx2 S δ < PaperLib.Probability.CardyChart.idx1 S δ) := rfl
@[simp] theorem sideAOf_true : S.sideAOf true = segment ℝ (0 : ℂ) 1 := rfl
@[simp] theorem sideAOf_false : S.sideAOf false = segment ℝ equilateralTopVertex (0 : ℂ) := rfl
@[simp] theorem sideBOf_eq (ccw : Bool) :
    S.sideBOf ccw = segment ℝ (1 : ℂ) equilateralTopVertex := rfl
@[simp] theorem sideCOf_true : S.sideCOf true = segment ℝ equilateralTopVertex (0 : ℂ) := rfl
@[simp] theorem sideCOf_false : S.sideCOf false = segment ℝ (0 : ℂ) 1 := rfl
@[simp] theorem pt1Of_true : S.pt1Of true = 1 := rfl
@[simp] theorem pt1Of_false : S.pt1Of false = equilateralTopVertex := rfl
@[simp] theorem pt2Of_true : S.pt2Of true = equilateralTopVertex := rfl
@[simp] theorem pt2Of_false : S.pt2Of false = 1 := rfl
@[simp] theorem cornerEdge1Of_true (δ : ℝ) :
    S.cornerEdge1Of true δ = PaperLib.Probability.CardyChart.corner1 S δ := rfl
@[simp] theorem cornerEdge1Of_false (δ : ℝ) :
    S.cornerEdge1Of false δ = PaperLib.Probability.CardyChart.corner2 S δ := rfl
@[simp] theorem cornerEdge2Of_true (δ : ℝ) :
    S.cornerEdge2Of true δ = PaperLib.Probability.CardyChart.corner2 S δ := rfl
@[simp] theorem cornerEdge2Of_false (δ : ℝ) :
    S.cornerEdge2Of false δ = PaperLib.Probability.CardyChart.corner1 S δ := rfl

theorem obsHA_mem_Icc (ccw : Bool) (δ : ℝ) (v : HexVertex) :
    S.obsHA ccw δ v ∈ Icc (0 : ℝ) 1 :=
  ⟨smirnovHA_nonneg _ _ _ _ _, smirnovHA_le_one _ _ _ _ _⟩

theorem obsHB_mem_Icc (ccw : Bool) (δ : ℝ) (v : HexVertex) :
    S.obsHB ccw δ v ∈ Icc (0 : ℝ) 1 :=
  ⟨smirnovHB_nonneg _ _ _ _ _, smirnovHB_le_one _ _ _ _ _⟩

theorem obsHC_mem_Icc (ccw : Bool) (δ : ℝ) (v : HexVertex) :
    S.obsHC ccw δ v ∈ Icc (0 : ℝ) 1 :=
  ⟨smirnovHC_nonneg _ _ _ _ _, smirnovHC_le_one _ _ _ _ _⟩

private lemma isCompact_sideAOf (ccw : Bool) : IsCompact (S.sideAOf ccw) := by
  cases ccw <;> simp only [sideAOf, Bool.false_eq_true, ↓reduceIte, segment_eq_image] <;>
    exact isCompact_Icc.image (by fun_prop)

private lemma isCompact_sideBOf (ccw : Bool) : IsCompact (S.sideBOf ccw) := by
  simp only [sideBOf, segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

private lemma isCompact_sideCOf (ccw : Bool) : IsCompact (S.sideCOf ccw) := by
  cases ccw <;> simp only [sideCOf, Bool.false_eq_true, ↓reduceIte, segment_eq_image] <;>
    exact isCompact_Icc.image (by fun_prop)

private lemma sideAOf_subset_frontier (ccw : Bool) : S.sideAOf ccw ⊆ frontier equilateralTriangle :=
  by cases ccw <;> intro w hw <;> rw [mem_frontier_equilateralTriangle_iff]
     · exact Or.inr (Or.inr hw)
     · exact Or.inl hw

private lemma sideBOf_subset_frontier (ccw : Bool) : S.sideBOf ccw ⊆ frontier equilateralTriangle :=
  fun _ hw ↦ mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inl hw))

private lemma sideCOf_subset_frontier (ccw : Bool) : S.sideCOf ccw ⊆ frontier equilateralTriangle :=
  by cases ccw <;> intro w hw <;> rw [mem_frontier_equilateralTriangle_iff]
     · exact Or.inl hw
     · exact Or.inr (Or.inr hw)

private lemma sideAOf_nonempty (ccw : Bool) : (S.sideAOf ccw).Nonempty :=
  match ccw with
  | false => ⟨0, right_mem_segment ℝ _ _⟩
  | true => ⟨0, left_mem_segment ℝ _ _⟩

private lemma sideBOf_nonempty (ccw : Bool) : (S.sideBOf ccw).Nonempty :=
  ⟨1, left_mem_segment ℝ _ _⟩

private lemma sideCOf_nonempty (ccw : Bool) : (S.sideCOf ccw).Nonempty := match ccw with
  | false => ⟨0, left_mem_segment ℝ _ _⟩
  | true => ⟨0, right_mem_segment ℝ _ _⟩

/-- Unified three-arc corners and arc localization for orientation `ccw : Bool`. -/
theorem bdryArc_eventually_near_of_ccw (ccw : Bool) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.orientCond ccw δ → IsHexJordanDomain (S.approxDom δ) ∧
      PaperLib.Probability.CardyChart.corner0 S δ ∈ bdryEdges (S.approxDom δ) ∧
      IsThreeArcCorners (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (S.k1Of ccw δ) (S.k2Of ccw δ) ∧
      (bdryNext (S.approxDom δ))^[S.k1Of ccw δ] (PaperLib.Probability.CardyChart.corner0 S δ) =
        S.cornerEdge1Of ccw δ ∧
      (bdryNext (S.approxDom δ))^[S.k2Of ccw δ] (PaperLib.Probability.CardyChart.corner0 S δ) =
        S.cornerEdge2Of ccw δ ∧
      (∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) 0 (S.k1Of ccw δ),
        ∃ z ∈ S.φInv '' S.sideAOf ccw, dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η) ∧
      (∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
          (S.k1Of ccw δ) (S.k2Of ccw δ),
        ∃ z ∈ S.φInv '' S.sideBOf ccw, dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η) ∧
      (∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) (S.k2Of ccw δ)
          (bdryOrbitLen (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)),
        ∃ z ∈ S.φInv '' S.sideCOf ccw, dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η) := by
  cases ccw
  · filter_upwards [PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S,
      S.bdryArc_cw_A_eventually_near hη, S.bdryArc_cw_B_eventually_near hη,
      S.bdryArc_cw_C_eventually_near hη]
      with δ hd hA hB hC hor
    obtain ⟨hD, h0', _, _, _, _, _, _, _, hi1_eq, hi2_eq, _, hcw⟩ := hd
    exact ⟨hD, h0', hcw hor, hi2_eq, hi1_eq, hA hor, hB hor, hC hor⟩
  · filter_upwards [PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S,
      S.bdryArc_A_eventually_near hη, S.bdryArc_B_eventually_near hη,
      S.bdryArc_C_eventually_near hη]
      with δ hd hA hB hC hor
    obtain ⟨hD, h0', _, _, _, _, _, _, _, hi1_eq, hi2_eq, hccw, _⟩ := hd
    exact ⟨hD, h0', hccw hor, hi1_eq, hi2_eq, hA hor, hB hor, hC hor⟩

private lemma eventually_arm_small {R η : ℝ} (_hR : 0 < R) (hη : 0 < η) :
    ∃ r > 0, armConst * ((2 * r) / R) ^ armExp < η := by
  have hcont : ContinuousAt (fun t : ℝ ↦ armConst * ((2 * t) / R) ^ armExp) 0 :=
    (continuous_const.mul ((Real.continuous_rpow_const armExp_pos.le).comp
      ((continuous_const.mul continuous_id).div_const R))).continuousAt
  have hval : armConst * ((2 * (0 : ℝ)) / R) ^ armExp = 0 := by
    rw [mul_zero, zero_div, Real.zero_rpow armExp_pos.ne', mul_zero]
  obtain ⟨r, hr, hmap⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hd : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
  have hlt := hmap hd; rw [hval, Real.dist_eq, sub_zero] at hlt
  exact (le_abs_self _).trans_lt hlt

private lemma infDist_pos_of_notMem_side {F : Set ℂ} (hFcpt : IsCompact F) (hFne : F.Nonempty)
    (hFsub : F ⊆ frontier equilateralTriangle) {c : ℂ} (hc : c ∉ S.φInv '' F) :
    0 < Metric.infDist c (S.φInv '' F) := by
  have hK : IsCompact (S.φInv '' F) :=
    hFcpt.image_of_continuousOn (S.continuousOn_φInv.mono (hFsub.trans frontier_subset_closure))
  exact (hK.isClosed.notMem_iff_infDist_pos (hFne.image _)).mp hc

private lemma far_of_near_image {E : Finset HexDirEdge} {X : Set ℂ} {c : ℂ} {δ R : ℝ}
    (hnear : ∀ e ∈ E, ∃ z ∈ X, dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < R / 2)
    (hR : R ≤ Metric.infDist c X) :
    ∀ e ∈ E, R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - c‖ := by
  intro e he
  obtain ⟨z, hz, hdz⟩ := hnear e he
  have hinf := hR.trans (Metric.infDist_le_dist_of_mem (x := c) hz)
  have htri := dist_triangle c ((δ : ℂ) * triangularEmbed (hexLeft e)) z
  have hcomm := dist_comm c ((δ : ℂ) * triangularEmbed (hexLeft e))
  rw [← Complex.dist_eq]; linarith

/-! ### Section 3: Uniform Interior Equicontinuity on Compacts -/

/-- On any compact `K ⊆ S.Ω`, the three discrete observables `(H_A, H_B, H_C)` are uniformly
equicontinuous over all `HexVertex`es with centers in `K`. -/
theorem interior_equicontinuous (ccw : Bool) {K : Set ℂ} (hKcpt : IsCompact K) (hKΩ : K ⊆ S.Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.orientCond ccw δ → ∀ v₁ v₂ : HexVertex,
        (δ : ℂ) * hexEmbed v₁ ∈ K → (δ : ℂ) * hexEmbed v₂ ∈ K →
        dist ((δ : ℂ) * hexEmbed v₁) ((δ : ℂ) * hexEmbed v₂) < r →
        |S.obsHA ccw δ v₁ - S.obsHA ccw δ v₂| < η ∧
        |S.obsHB ccw δ v₁ - S.obsHB ccw δ v₂| < η ∧
        |S.obsHC ccw δ v₁ - S.obsHC ccw δ v₂| < η := by
  by_cases hKne : K.Nonempty
  · have hΩc_ne : S.Ωᶜ.Nonempty := Set.nonempty_compl.mpr S.hΩ.ne_univ
    obtain ⟨z₀, hz₀, hmin⟩ := hKcpt.exists_isMinOn hKne
      (Metric.continuous_infDist_pt S.Ωᶜ).continuousOn
    set R₀ : ℝ := Metric.infDist z₀ S.Ωᶜ
    have hR₀_pos : 0 < R₀ :=
      (S.hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mp fun h ↦ h (hKΩ hz₀)
    let K' : Set ℂ := Metric.cthickening (R₀ / 4) K
    have hK'_cpt : IsCompact K' :=
      Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
        (hKcpt.isBounded.cthickening)
    have hK'_sub : K' ⊆ S.Ω := by
      intro z hz; by_contra hnot
      obtain ⟨y, hyK, hdy⟩ := Metric.exists_mem_closure_infDist_eq_dist hKne z
      rw [hKcpt.isClosed.closure_eq] at hyK
      have h1 : Metric.infDist z K ≤ R₀ / 4 :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.mem_cthickening_iff.mp hz)
      have h2 : R₀ ≤ Metric.infDist y S.Ωᶜ := hmin hyK
      have h3 : Metric.infDist y S.Ωᶜ ≤ dist y z := Metric.infDist_le_dist_of_mem hnot
      rw [dist_comm] at hdy; linarith
    obtain ⟨ρ, hρ_pos, hwalk⟩ := S.exists_interior_walk_close hK'_cpt hK'_sub
    obtain ⟨r₀, hr₀_pos, hr₀_arm⟩ := eventually_arm_small (half_pos hR₀_pos) hη
    set r : ℝ := min r₀ (ρ / 2); have hr_pos : 0 < r := lt_min hr₀_pos (half_pos hρ_pos)
    refine ⟨r, hr_pos, ?_⟩
    have hδ_lim : 0 < min (R₀ / 4) (min (r / 10) (ρ / 10)) := by positivity
    filter_upwards [self_mem_nhdsWithin, S.bdryArc_eventually_near_of_ccw ccw (by positivity :
        (0 : ℝ) < R₀ / 4), hwalk, Ioo_mem_nhdsGT hδ_lim] with δ hδ hloc hw hδs hor v₁ v₂ hv₁ hv₂ hd
    obtain ⟨hD, he₀, hc, _, _, hlocA, hlocB, hlocC⟩ := hloc hor
    have hδ_R : δ < R₀ / 4 := lt_of_lt_of_le hδs.2 (min_le_left _ _)
    have hδ_r : δ < r / 10 := lt_of_lt_of_le hδs.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_ρ : δ < ρ / 10 := lt_of_lt_of_le hδs.2 ((min_le_right _ _).trans (min_le_right _ _))
    set p₁ := hexFace v₁ 0; set p₂ := hexFace v₂ 0
    have hp1_d : dist ((δ : ℂ) * triangularEmbed p₁) ((δ : ℂ) * hexEmbed v₁) ≤ δ :=
      dist_hexFace_hexEmbed_le hδ v₁ 0
    have hp2_d : dist ((δ : ℂ) * triangularEmbed p₂) ((δ : ℂ) * hexEmbed v₂) ≤ δ :=
      dist_hexFace_hexEmbed_le hδ v₂ 0
    have hp1_K' : (δ : ℂ) * triangularEmbed p₁ ∈ K' :=
      Metric.mem_cthickening_of_dist_le _ _ _ _ hv₁ (hp1_d.trans hδ_R.le)
    have hp2_K' : (δ : ℂ) * triangularEmbed p₂ ∈ K' :=
      Metric.mem_cthickening_of_dist_le _ _ _ _ hv₂ (hp2_d.trans hδ_R.le)
    have hp12_d :
        dist ((δ : ℂ) * triangularEmbed p₁) ((δ : ℂ) * triangularEmbed p₂) ≤ r + 2 * δ := by
      have t1 := dist_triangle ((δ : ℂ) * triangularEmbed p₁) ((δ : ℂ) * hexEmbed v₁)
        ((δ : ℂ) * triangularEmbed p₂)
      have t2 := dist_triangle ((δ : ℂ) * hexEmbed v₁) ((δ : ℂ) * hexEmbed v₂)
        ((δ : ℂ) * triangularEmbed p₂)
      rw [dist_comm ((δ : ℂ) * hexEmbed v₂)] at t2; linarith
    have hr2_lt : r + 2 * δ < ρ := by
      have : r ≤ ρ / 2 := min_le_right _ _; linarith
    obtain ⟨γ, hγ⟩ := hw.2 p₁ p₂ hp1_K' hp2_K' (r + 2 * δ) hp12_d hr2_lt
    have hfar_gen : ∀ {X : Set ℂ} {E : Finset HexDirEdge}, X ⊆ frontier equilateralTriangle →
        (∀ e ∈ E, ∃ z ∈ S.φInv '' X, dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < R₀ / 4) →
        ∀ e ∈ E, R₀ / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) -
          (δ : ℂ) * triangularEmbed p₁‖ := by
      intro X E hX hnear e he
      obtain ⟨_, ⟨w, hwX, rfl⟩, hdz⟩ := hnear e he
      have hnotΩ : S.φInv w ∉ S.Ω := by
        have hfr : S.φInv w ∈ frontier S.Ω := S.φInv_mapsTo_frontier (hX hwX)
        simpa [S.hΩ.isOpen.interior_eq] using hfr.2
      have hinf : R₀ ≤ dist ((δ : ℂ) * hexEmbed v₁) (S.φInv w) :=
        (hmin hv₁).trans (Metric.infDist_le_dist_of_mem (x := (δ : ℂ) * hexEmbed v₁) hnotΩ)
      have t1 := dist_triangle ((δ : ℂ) * hexEmbed v₁) ((δ : ℂ) * triangularEmbed p₁) (S.φInv w)
      have t2 := dist_triangle ((δ : ℂ) * triangularEmbed p₁)
        ((δ : ℂ) * triangularEmbed (hexLeft e)) (S.φInv w)
      rw [dist_comm ((δ : ℂ) * hexEmbed v₁) ((δ : ℂ) * triangularEmbed p₁)] at t1
      rw [dist_comm ((δ : ℂ) * triangularEmbed p₁) ((δ : ℂ) * triangularEmbed (hexLeft e))] at t2
      rw [← Complex.dist_eq]; linarith
    have hfarA := hfar_gen (S.sideAOf_subset_frontier ccw) hlocA
    have hfarB := hfar_gen (S.sideBOf_subset_frontier ccw) hlocB
    have hfarC := hfar_gen (S.sideCOf_subset_frontier ccw) hlocC
    have hrad_le : (r + 2 * δ + δ) + 4 * δ ≤ 2 * r₀ := by
      have : r ≤ r₀ := min_le_left _ _; linarith
    have harm_lt : armConst * ((r + 2 * δ + δ + 4 * δ) / (R₀ / 2)) ^ armExp < η := by
      have hmono : ((r + 2 * δ + δ + 4 * δ) / (R₀ / 2)) ^ armExp ≤ ((2 * r₀) / (R₀ / 2)) ^ armExp :=
        Real.rpow_le_rpow (div_nonneg (by linarith [hδs.1]) (by positivity))
          (div_le_div_of_nonneg_right hrad_le (by positivity)) armExp_pos.le
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmono armConst_pos.le) hr₀_arm
    have hγD : ∀ f ∈ γ.support, f ∈ S.approxDom δ := fun f hf ↦ (hγ f hf).1
    have hγb : ∀ f ∈ γ.support,
        ‖(δ : ℂ) * triangularEmbed f - (δ : ℂ) * triangularEmbed p₁‖ ≤ r + 2 * δ + δ :=
      fun f hf ↦ by rw [← Complex.dist_eq]; exact (hγ f hf).2
    have hr3_nn : 0 ≤ r + 2 * δ + δ := by linarith [hδs.1]
    exact ⟨lt_of_le_of_lt (abs_smirnovHA_sub_le hD he₀ γ hγD hδ hr3_nn (half_pos hR₀_pos)
        hγb (Or.inl hfarB)) harm_lt,
      lt_of_le_of_lt (abs_smirnovHB_sub_le hD he₀ hc γ hγD hδ hr3_nn (half_pos hR₀_pos)
        hγb (Or.inl hfarC)) harm_lt,
      lt_of_le_of_lt (abs_smirnovHC_sub_le hD he₀ hc γ hγD hδ hr3_nn (half_pos hR₀_pos)
        hγb (Or.inl hfarA)) harm_lt⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨1, one_pos, Eventually.of_forall fun _ _ _ _ h ↦ h.elim⟩

/-! ### Section 4: Boundary Oscillation, Side Vanishing, and Corner Values -/

private lemma pt0_notMem_sideBOf (ccw : Bool) : (0 : ℂ) ∉ S.sideBOf ccw := by
  rintro ⟨a, b, ha, hb, hab, heq⟩
  have him := congrArg Complex.im heq
  simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, one_im,
    im_equilateralTopVertex, mul_zero, zero_mul, add_zero, zero_im] at him
  have hb0 : b = 0 := by nlinarith [sqrt3_pos_sc]
  have hre := congrArg Complex.re heq
  simp only [hb0, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
    re_equilateralTopVertex, mul_one, zero_mul, sub_zero, add_zero, zero_re] at hre
  linarith

private lemma pt1_notMem_sideCOf (ccw : Bool) : S.pt1Of ccw ∉ S.sideCOf ccw := by
  cases ccw
  · rintro ⟨a, b, _, _, _, heq⟩
    have him := congrArg Complex.im heq
    simp only [pt1Of_false, add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_im,
      one_im, im_equilateralTopVertex, mul_zero, zero_mul, add_zero] at him
    linarith [sqrt3_pos_sc]
  · rintro ⟨a, b, _, _, _, heq⟩
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [pt1Of_true, Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      one_re, one_im, re_equilateralTopVertex, im_equilateralTopVertex, mul_zero, zero_mul,
      sub_zero, add_zero] at hre him
    have ha0 : a = 0 := by nlinarith [sqrt3_pos_sc]
    linarith

private lemma pt2_notMem_sideAOf (ccw : Bool) : S.pt2Of ccw ∉ S.sideAOf ccw := by
  cases ccw
  · exact S.pt1_notMem_sideCOf true
  · exact S.pt1_notMem_sideCOf false

private lemma pt1Of_mem_frontier (ccw : Bool) : S.pt1Of ccw ∈ frontier equilateralTriangle := by
  cases ccw
  · exact top_mem_frontier_equilateralTriangle
  · exact one_mem_frontier_equilateralTriangle

private lemma pt2Of_mem_frontier (ccw : Bool) : S.pt2Of ccw ∈ frontier equilateralTriangle := by
  cases ccw
  · exact one_mem_frontier_equilateralTriangle
  · exact top_mem_frontier_equilateralTriangle

private lemma cornerAt_pt1Of (ccw : Bool) (δ : ℝ) :
    PaperLib.Probability.CardyChart.cornerAt S
      (PaperLib.Probability.CardyChart.spherePt S (S.pt1Of ccw)) δ = S.cornerEdge1Of ccw δ := by
  cases ccw <;> rfl

private lemma cornerAt_pt2Of (ccw : Bool) (δ : ℝ) :
    PaperLib.Probability.CardyChart.cornerAt S
      (PaperLib.Probability.CardyChart.spherePt S (S.pt2Of ccw)) δ = S.cornerEdge2Of ccw δ := by
  cases ccw <;> rfl

private lemma notMem_two_sides_of_ne_corners (ccw : Bool) {w : ℂ}
    (hw : w ∈ frontier equilateralTriangle)
    (h0 : w ≠ 0) (h1 : w ≠ S.pt1Of ccw) (h2 : w ≠ S.pt2Of ccw) :
    (w ∉ S.sideBOf ccw ∧ w ∉ S.sideCOf ccw) ∨
    (w ∉ S.sideAOf ccw ∧ w ∉ S.sideCOf ccw) ∨
    (w ∉ S.sideAOf ccw ∧ w ∉ S.sideBOf ccw) := by
  have h1' : w ≠ 1 := by cases ccw <;> assumption
  have h2' : w ≠ equilateralTopVertex := by cases ccw <;> assumption
  have hAB : ∀ z ∈ segment ℝ (0 : ℂ) 1, z ∈ segment ℝ (1 : ℂ) equilateralTopVertex → z = 1 := by
    rintro z ⟨a, b, _, _, hab, rfl⟩ ⟨c, d, _, _, hcd, heq⟩
    have him := congrArg Complex.im heq
    simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_im, one_im,
      im_equilateralTopVertex, mul_zero, zero_mul, add_zero] at him
    have hd0 : d = 0 := by nlinarith [sqrt3_pos_sc]
    have hc1 : c = 1 := by linarith
    rw [← heq, hc1, hd0]; simp
  have hAC : ∀ z ∈ segment ℝ (0 : ℂ) 1, z ∈ segment ℝ equilateralTopVertex (0 : ℂ) → z = 0 := by
    rintro z ⟨a, b, _, _, _, rfl⟩ ⟨c, d, _, _, _, heq⟩
    have him := congrArg Complex.im heq
    simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_im, one_im,
      im_equilateralTopVertex, mul_zero, zero_mul, add_zero] at him
    have hc0 : c = 0 := by nlinarith [sqrt3_pos_sc]
    rw [← heq, hc0]; simp
  have hBC : ∀ z ∈ segment ℝ (1 : ℂ) equilateralTopVertex,
      z ∈ segment ℝ equilateralTopVertex (0 : ℂ) → z = equilateralTopVertex := by
    rintro z ⟨a, b, _, _, hab, rfl⟩ ⟨c, d, _, _, hcd, heq⟩
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [add_re, add_im, Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      re_equilateralTopVertex, im_equilateralTopVertex, mul_one, mul_zero,
      zero_mul, sub_zero, add_zero] at hre him
    have hbc : b = c := by nlinarith [sqrt3_pos_sc]
    have ha0 : a = 0 := by linarith
    have hb1 : b = 1 := by linarith
    rw [ha0, hb1]; simp
  rcases mem_frontier_equilateralTriangle_iff.mp hw with hA | hB | hC
  · cases ccw
    · exact Or.inr (Or.inr ⟨fun h ↦ h0 (hAC w hA h), fun h ↦ h1' (hAB w hA h)⟩)
    · exact Or.inl ⟨fun h ↦ h1' (hAB w hA h), fun h ↦ h0 (hAC w hA h)⟩
  · cases ccw
    · exact Or.inr (Or.inl ⟨fun h ↦ h2' (hBC w hB h), fun h ↦ h1' (hAB w h hB)⟩)
    · exact Or.inr (Or.inl ⟨fun h ↦ h1' (hAB w h hB), fun h ↦ h2' (hBC w hB h)⟩)
  · cases ccw
    · exact Or.inl ⟨fun h ↦ h2' (hBC w h hC), fun h ↦ h0 (hAC w h hC)⟩
    · exact Or.inr (Or.inr ⟨fun h ↦ h0 (hAC w h hC), fun h ↦ h2' (hBC w h hC)⟩)

private lemma φInv_notMem_image {F : Set ℂ} (hF : F ⊆ frontier equilateralTriangle)
    {w : ℂ} (hw : w ∈ frontier equilateralTriangle) (hnot : w ∉ F) :
    S.φInv w ∉ S.φInv '' F := by
  rintro ⟨w', hw', hEq⟩
  have h1 := congrArg S.φ hEq
  rw [S.φ_φInv (frontier_subset_closure (hF hw')), S.φ_φInv (frontier_subset_closure hw)] at h1
  exact hnot (h1 ▸ hw')

/-- Corner bounds at `0`, `pt1Of ccw`, `pt2Of ccw` for `(H_A, H_B, H_C)`. -/
theorem boundary_corner_estimates (ccw : Bool) {η : ℝ} (hη : 0 < η) :
    (∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.φInv 0) < r' →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.orientCond ccw δ →
        S.obsHA ccw δ (evalVert δ z) < η ∧
        1 - S.obsHB ccw δ (evalVert δ z) < η ∧
        S.obsHC ccw δ (evalVert δ z) < η) ∧
    (∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.φInv (S.pt1Of ccw)) < r' →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.orientCond ccw δ →
        S.obsHA ccw δ (evalVert δ z) < η ∧
        S.obsHB ccw δ (evalVert δ z) < η ∧
        1 - S.obsHC ccw δ (evalVert δ z) < η) ∧
    (∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.φInv (S.pt2Of ccw)) < r' →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.orientCond ccw δ →
        1 - S.obsHA ccw δ (evalVert δ z) < η ∧
        S.obsHB ccw δ (evalVert δ z) < η ∧
        S.obsHC ccw δ (evalVert δ z) < η) := by
  have hmk : ∀ {w : ℂ} (hw : w ∈ frontier equilateralTriangle)
      {F : Set ℂ} (hFcpt : IsCompact F) (hFne : F.Nonempty)
      (hFsub : F ⊆ frontier equilateralTriangle) (hnot : w ∉ F),
      ∃ r > 0, ∃ R > 0, ∃ r' > 0,
        r ≤ R / 8 ∧
        R ≤ Metric.infDist (S.φInv w) (S.φInv '' F) ∧
        armConst * ((2 * r) / (R / 4)) ^ armExp < η ∧
        ∀ z ∈ S.Ω, dist z (S.φInv w) < r' →
          ∀ᶠ δ in 𝓝[>] (0 : ℝ),
            ∀ p : ℤ × ℤ, z ∈ triangularVoronoiCell δ p →
              ∃ γ : SimpleGraph.triangularLatticeGraph.Walk p
                (hexLeft (PaperLib.Probability.CardyChart.cornerAt S
                  (PaperLib.Probability.CardyChart.spherePt S w) δ)),
                ∀ q ∈ γ.support, q ∈ S.approxDom δ ∧
                  dist ((δ : ℂ) * triangularEmbed q) (S.φInv w) ≤ r := by
    intro w hw F hFcpt hFne hFsub hnot
    set R := Metric.infDist (S.φInv w) (S.φInv '' F)
    have hR : 0 < R := S.infDist_pos_of_notMem_side hFcpt hFne hFsub
      (S.φInv_notMem_image hFsub hw hnot)
    obtain ⟨r₀, hr₀, hr₀_arm⟩ := eventually_arm_small (by positivity : (0 : ℝ) < R / 4) hη
    set r := min r₀ (R / 8)
    have hr : 0 < r := lt_min hr₀ (by positivity)
    obtain ⟨r', hr', hwalk⟩ := S.exists_walk_to_cornerAt
      (PaperLib.Probability.CardyChart.spherePt_mem_sphere S hw) hr
    refine ⟨r, hr, R, hR, r', hr', min_le_right _ _, le_rfl, ?_, ?_⟩
    · have hle : ((2 * r) / (R / 4)) ^ armExp ≤ ((2 * r₀) / (R / 4)) ^ armExp :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (by linarith [min_le_left r₀ (R / 8)]) (by positivity))
          armExp_pos.le
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle armConst_pos.le) hr₀_arm
    · intro z hz hdz
      rw [PaperLib.Probability.CardyChart.schoenflies_spherePt S w] at hwalk
      exact hwalk z hz hdz
  have hbd_pair : ∀ {r R δ : ℝ}, 0 < r → 0 < R → 0 < δ → r ≤ R / 8 → δ < r / 10 → δ < R / 16 →
      armConst * ((2 * r) / (R / 4)) ^ armExp < η →
      r + 2 * δ < R / 2 ∧
      armConst * ((r + 4 * δ) / (R / 2)) ^ armExp < η ∧
      armConst * ((r + 5 * δ) / (R / 2 - δ)) ^ armExp < η := by
    intro r R δ hr hR hδ hrR hδr hδR harm
    refine ⟨by linarith, ?_, ?_⟩
    · have hdiv : (r + 4 * δ) / (R / 2) ≤ (2 * r) / (R / 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hdiv armExp_pos.le) armConst_pos.le) harm
    · have hdiv : (r + 5 * δ) / (R / 2 - δ) ≤ (2 * r) / (R / 4) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) hdiv armExp_pos.le)
        armConst_pos.le) harm
  refine ⟨?_, ?_, ?_⟩
  · -- Corner 0: far from `sideBOf ccw`
    obtain ⟨r, hr, R, hR, r', hr', hrR, hR_le, harm, hwalk⟩ :=
      hmk zero_mem_frontier_equilateralTriangle (S.isCompact_sideBOf ccw) (S.sideBOf_nonempty ccw)
        (S.sideBOf_subset_frontier ccw) (S.pt0_notMem_sideBOf ccw)
    refine ⟨r', hr', fun z hz hdz ↦ ?_⟩
    filter_upwards [self_mem_nhdsWithin, S.bdryArc_eventually_near_of_ccw ccw (half_pos hR),
      hwalk z hz hdz, Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) :
        (0 : ℝ) < min (r / 10) (R / 16))]
      with δ hδ hloc hw hδs hor
    obtain ⟨hD, he₀, hc, _, _, _, hlocB, _⟩ := hloc hor
    obtain ⟨γ, hγ⟩ := hw (evalSite δ z) (mem_triangularVoronoiCell_evalSite hδ z)
    obtain ⟨hR2, hbound1, hbound2⟩ := hbd_pair hr hR hδ hrR
      (lt_of_lt_of_le hδs.2 (min_le_left _ _)) (lt_of_lt_of_le hδs.2 (min_le_right _ _)) harm
    have hfarB := far_of_near_image hlocB hR_le
    have hγD : ∀ q ∈ γ.support, q ∈ S.approxDom δ := fun q hq ↦ (hγ q hq).1
    have hγb : ∀ q ∈ γ.support, ‖(δ : ℂ) * triangularEmbed q - S.φInv 0‖ ≤ r :=
      fun q hq ↦ by rw [← Complex.dist_eq]; exact (hγ q hq).2
    let hγ0 : SimpleGraph.triangularLatticeGraph.Walk (hexFace (evalVert δ z) 2)
        (hexLeft ((bdryNext (S.approxDom δ))^[0]
          (PaperLib.Probability.CardyChart.corner0 S δ))) := γ.copy rfl rfl
    let hγN : SimpleGraph.triangularLatticeGraph.Walk (hexFace (evalVert δ z) 2)
        (hexLeft ((bdryNext (S.approxDom δ))^[bdryOrbitLen (S.approxDom δ)
            (PaperLib.Probability.CardyChart.corner0 S δ) - 1]
          (PaperLib.Probability.CardyChart.corner0 S δ))) := γ.copy rfl hc.corner0.symm
    have hγ0_s : hγ0.support = γ.support := SimpleGraph.Walk.support_copy γ _ _
    have hγN_s : hγN.support = γ.support := SimpleGraph.Walk.support_copy γ _ _
    have hN_pos : 0 < bdryOrbitLen (S.approxDom δ)
        (PaperLib.Probability.CardyChart.corner0 S δ) := (bdryOrbitLen_spec he₀).1
    exact ⟨lt_of_le_of_lt (smirnovHA_le_of_walk_to_arcA hD he₀ hc (k := 0) hc.k1_pos hγ0
        (fun q hq ↦ hγD q (hγ0_s ▸ hq)) hδ hr.le (half_pos hR)
        (fun q hq ↦ hγb q (hγ0_s ▸ hq)) (Or.inl hfarB)) hbound1,
      lt_of_le_of_lt (one_sub_smirnovHB_le_of_walk_to_corner0 hD he₀ hc
        (z := evalVert δ z) (j := 2) γ hγD hδ hr.le hR2 hγb hfarB) hbound2,
      lt_of_le_of_lt (smirnovHC_le_of_walk_to_arcC hD he₀ hc
        (k := bdryOrbitLen (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) - 1)
        (by have := hc.k2_lt_N; omega) (by omega) hγN (fun q hq ↦ hγD q (hγN_s ▸ hq)) hδ hr.le
        (half_pos hR) (fun q hq ↦ hγb q (hγN_s ▸ hq)) (Or.inr hfarB)) hbound1⟩
  · -- Corner `pt1Of ccw`: far from `sideCOf ccw`
    obtain ⟨r, hr, R, hR, r', hr', hrR, hR_le, harm, hwalk⟩ :=
      hmk (S.pt1Of_mem_frontier ccw) (S.isCompact_sideCOf ccw) (S.sideCOf_nonempty ccw)
        (S.sideCOf_subset_frontier ccw) (S.pt1_notMem_sideCOf ccw)
    refine ⟨r', hr', fun z hz hdz ↦ ?_⟩
    filter_upwards [self_mem_nhdsWithin, S.bdryArc_eventually_near_of_ccw ccw (half_pos hR),
      hwalk z hz hdz, Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) :
        (0 : ℝ) < min (r / 10) (R / 16))]
      with δ hδ hloc hw hδs hor
    obtain ⟨hD, he₀, hc, hk1_eq, _, _, _, hlocC⟩ := hloc hor
    obtain ⟨γ, hγ⟩ := hw (evalSite δ z) (mem_triangularVoronoiCell_evalSite hδ z)
    obtain ⟨hR2, hbound1, hbound2⟩ := hbd_pair hr hR hδ hrR
      (lt_of_lt_of_le hδs.2 (min_le_left _ _)) (lt_of_lt_of_le hδs.2 (min_le_right _ _)) harm
    have hfarC := far_of_near_image hlocC hR_le
    have hγD : ∀ q ∈ γ.support, q ∈ S.approxDom δ := fun q hq ↦ (hγ q hq).1
    have hγb : ∀ q ∈ γ.support, ‖(δ : ℂ) * triangularEmbed q - S.φInv (S.pt1Of ccw)‖ ≤ r :=
      fun q hq ↦ by rw [← Complex.dist_eq]; exact (hγ q hq).2
    have he1_eq : PaperLib.Probability.CardyChart.cornerAt S
        (PaperLib.Probability.CardyChart.spherePt S (S.pt1Of ccw)) δ =
        (bdryNext (S.approxDom δ))^[S.k1Of ccw δ]
          (PaperLib.Probability.CardyChart.corner0 S δ) := by
      rw [S.cornerAt_pt1Of, hk1_eq]
    let hγ_k1 : SimpleGraph.triangularLatticeGraph.Walk (hexFace (evalVert δ z) 2)
        (hexLeft ((bdryNext (S.approxDom δ))^[S.k1Of ccw δ]
          (PaperLib.Probability.CardyChart.corner0 S δ))) :=
      γ.copy rfl (by rw [he1_eq])
    let hγ_k1p : SimpleGraph.triangularLatticeGraph.Walk (hexFace (evalVert δ z) 2)
        (hexLeft ((bdryNext (S.approxDom δ))^[S.k1Of ccw δ - 1]
          (PaperLib.Probability.CardyChart.corner0 S δ))) :=
      γ.copy rfl (by rw [he1_eq, hc.corner1])
    have hk1_s : hγ_k1.support = γ.support := SimpleGraph.Walk.support_copy γ _ _
    have hk1p_s : hγ_k1p.support = γ.support := SimpleGraph.Walk.support_copy γ _ _
    exact ⟨lt_of_le_of_lt (smirnovHA_le_of_walk_to_arcA hD he₀ hc
        (k := S.k1Of ccw δ - 1) (by have := hc.k1_pos; omega) hγ_k1p
        (fun q hq ↦ hγD q (hk1p_s ▸ hq)) hδ hr.le (half_pos hR)
        (fun q hq ↦ hγb q (hk1p_s ▸ hq)) (Or.inr hfarC)) hbound1,
      lt_of_le_of_lt (smirnovHB_le_of_walk_to_arcB hD he₀ hc
        (k := S.k1Of ccw δ) le_rfl hc.k1_lt_k2 hγ_k1
        (fun q hq ↦ hγD q (hk1_s ▸ hq)) hδ hr.le (half_pos hR)
        (fun q hq ↦ hγb q (hk1_s ▸ hq)) (Or.inl hfarC)) hbound1,
      lt_of_le_of_lt (one_sub_smirnovHC_le_of_walk_to_corner1 hD he₀ hc hγ_k1
        (fun q hq ↦ hγD q (hk1_s ▸ hq)) hδ hr.le hR2
        (fun q hq ↦ hγb q (hk1_s ▸ hq)) hfarC) hbound2⟩
  · -- Corner `pt2Of ccw`: far from `sideAOf ccw`
    obtain ⟨r, hr, R, hR, r', hr', hrR, hR_le, harm, hwalk⟩ :=
      hmk (S.pt2Of_mem_frontier ccw) (S.isCompact_sideAOf ccw) (S.sideAOf_nonempty ccw)
        (S.sideAOf_subset_frontier ccw) (S.pt2_notMem_sideAOf ccw)
    refine ⟨r', hr', fun z hz hdz ↦ ?_⟩
    filter_upwards [self_mem_nhdsWithin, S.bdryArc_eventually_near_of_ccw ccw (half_pos hR),
      hwalk z hz hdz, Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) :
        (0 : ℝ) < min (r / 10) (R / 16))]
      with δ hδ hloc hw hδs hor
    obtain ⟨hD, he₀, hc, _, hk2_eq, hlocA, _, _⟩ := hloc hor
    obtain ⟨γ, hγ⟩ := hw (evalSite δ z) (mem_triangularVoronoiCell_evalSite hδ z)
    obtain ⟨hR2, hbound1, hbound2⟩ := hbd_pair hr hR hδ hrR
      (lt_of_lt_of_le hδs.2 (min_le_left _ _)) (lt_of_lt_of_le hδs.2 (min_le_right _ _)) harm
    have hfarA := far_of_near_image hlocA hR_le
    have hγD : ∀ q ∈ γ.support, q ∈ S.approxDom δ := fun q hq ↦ (hγ q hq).1
    have hγb : ∀ q ∈ γ.support, ‖(δ : ℂ) * triangularEmbed q - S.φInv (S.pt2Of ccw)‖ ≤ r :=
      fun q hq ↦ by rw [← Complex.dist_eq]; exact (hγ q hq).2
    have he2_eq : PaperLib.Probability.CardyChart.cornerAt S
        (PaperLib.Probability.CardyChart.spherePt S (S.pt2Of ccw)) δ =
        (bdryNext (S.approxDom δ))^[S.k2Of ccw δ]
          (PaperLib.Probability.CardyChart.corner0 S δ) := by
      rw [S.cornerAt_pt2Of, hk2_eq]
    let hγ_k2 : SimpleGraph.triangularLatticeGraph.Walk (hexFace (evalVert δ z) 2)
        (hexLeft ((bdryNext (S.approxDom δ))^[S.k2Of ccw δ]
          (PaperLib.Probability.CardyChart.corner0 S δ))) :=
      γ.copy rfl (by rw [he2_eq])
    let hγ_k2p : SimpleGraph.triangularLatticeGraph.Walk (hexFace (evalVert δ z) 2)
        (hexLeft ((bdryNext (S.approxDom δ))^[S.k2Of ccw δ - 1]
          (PaperLib.Probability.CardyChart.corner0 S δ))) :=
      γ.copy rfl (by rw [he2_eq, hc.corner2])
    have hk2_s : hγ_k2.support = γ.support := SimpleGraph.Walk.support_copy γ _ _
    have hk2p_s : hγ_k2p.support = γ.support := SimpleGraph.Walk.support_copy γ _ _
    exact ⟨lt_of_le_of_lt (one_sub_smirnovHA_le_of_walk_to_cornerC hD he₀ hc hγ_k2
        (fun q hq ↦ hγD q (hk2_s ▸ hq)) hδ hr.le hR2
        (fun q hq ↦ hγb q (hk2_s ▸ hq)) hfarA) hbound2,
      lt_of_le_of_lt (smirnovHB_le_of_walk_to_arcB hD he₀ hc
        (k := S.k2Of ccw δ - 1) (by have := hc.k1_lt_k2; omega) (by have := hc.k1_lt_k2; omega)
        hγ_k2p (fun q hq ↦ hγD q (hk2p_s ▸ hq)) hδ hr.le (half_pos hR)
        (fun q hq ↦ hγb q (hk2p_s ▸ hq)) (Or.inr hfarA)) hbound1,
      lt_of_le_of_lt (smirnovHC_le_of_walk_to_arcC hD he₀ hc
        (k := S.k2Of ccw δ) le_rfl hc.k2_lt_N hγ_k2
        (fun q hq ↦ hγD q (hk2_s ▸ hq)) hδ hr.le (half_pos hR)
        (fun q hq ↦ hγb q (hk2_s ▸ hq)) (Or.inl hfarA)) hbound1⟩

/-- Boundary oscillation and side-vanishing at every open-side point of `equilateralTriangle`. -/
theorem boundary_open_side_estimates (ccw : Bool) {w : ℂ} (hw : w ∈ frontier equilateralTriangle)
    (h0 : w ≠ 0) (h1 : w ≠ S.pt1Of ccw) (h2 : w ≠ S.pt2Of ccw) {η : ℝ} (hη : 0 < η) :
    ∃ r' > 0,
      (∀ z₁ ∈ S.Ω, dist z₁ (S.φInv w) < r' → ∀ z₂ ∈ S.Ω, dist z₂ (S.φInv w) < r' →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.orientCond ccw δ →
          |S.obsHA ccw δ (evalVert δ z₁) - S.obsHA ccw δ (evalVert δ z₂)| < η ∧
          |S.obsHB ccw δ (evalVert δ z₁) - S.obsHB ccw δ (evalVert δ z₂)| < η ∧
          |S.obsHC ccw δ (evalVert δ z₁) - S.obsHC ccw δ (evalVert δ z₂)| < η) ∧
      (∀ z ∈ S.Ω, dist z (S.φInv w) < r' →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.orientCond ccw δ →
          (w ∈ S.sideAOf ccw → S.obsHA ccw δ (evalVert δ z) < η) ∧
          (w ∈ S.sideBOf ccw → S.obsHB ccw δ (evalVert δ z) < η) ∧
          (w ∈ S.sideCOf ccw → S.obsHC ccw δ (evalVert δ z) < η)) := by
  -- Extract common distance `R > 0` to whichever two sides do not contain `w`.
  have htwo := S.notMem_two_sides_of_ne_corners ccw hw h0 h1 h2
  have hR_ex : ∃ R > 0,
      (w ∉ S.sideBOf ccw ∧ w ∉ S.sideCOf ccw ∧
        R ≤ Metric.infDist (S.φInv w) (S.φInv '' S.sideBOf ccw) ∧
        R ≤ Metric.infDist (S.φInv w) (S.φInv '' S.sideCOf ccw)) ∨
      (w ∉ S.sideAOf ccw ∧ w ∉ S.sideCOf ccw ∧
        R ≤ Metric.infDist (S.φInv w) (S.φInv '' S.sideAOf ccw) ∧
        R ≤ Metric.infDist (S.φInv w) (S.φInv '' S.sideCOf ccw)) ∨
      (w ∉ S.sideAOf ccw ∧ w ∉ S.sideBOf ccw ∧
        R ≤ Metric.infDist (S.φInv w) (S.φInv '' S.sideAOf ccw) ∧
        R ≤ Metric.infDist (S.φInv w) (S.φInv '' S.sideBOf ccw)) := by
    rcases htwo with ⟨hB, hC⟩ | ⟨hA, hC⟩ | ⟨hA, hB⟩
    · have h1 := S.infDist_pos_of_notMem_side (S.isCompact_sideBOf ccw) (S.sideBOf_nonempty ccw)
        (S.sideBOf_subset_frontier ccw) (S.φInv_notMem_image (S.sideBOf_subset_frontier ccw) hw hB)
      have h2 := S.infDist_pos_of_notMem_side (S.isCompact_sideCOf ccw) (S.sideCOf_nonempty ccw)
        (S.sideCOf_subset_frontier ccw) (S.φInv_notMem_image (S.sideCOf_subset_frontier ccw) hw hC)
      exact ⟨min _ _, lt_min h1 h2, Or.inl ⟨hB, hC, min_le_left _ _, min_le_right _ _⟩⟩
    · have h1 := S.infDist_pos_of_notMem_side (S.isCompact_sideAOf ccw) (S.sideAOf_nonempty ccw)
        (S.sideAOf_subset_frontier ccw) (S.φInv_notMem_image (S.sideAOf_subset_frontier ccw) hw hA)
      have h2 := S.infDist_pos_of_notMem_side (S.isCompact_sideCOf ccw) (S.sideCOf_nonempty ccw)
        (S.sideCOf_subset_frontier ccw) (S.φInv_notMem_image (S.sideCOf_subset_frontier ccw) hw hC)
      exact ⟨min _ _, lt_min h1 h2, Or.inr (Or.inl ⟨hA, hC, min_le_left _ _, min_le_right _ _⟩)⟩
    · have h1 := S.infDist_pos_of_notMem_side (S.isCompact_sideAOf ccw) (S.sideAOf_nonempty ccw)
        (S.sideAOf_subset_frontier ccw) (S.φInv_notMem_image (S.sideAOf_subset_frontier ccw) hw hA)
      have h2 := S.infDist_pos_of_notMem_side (S.isCompact_sideBOf ccw) (S.sideBOf_nonempty ccw)
        (S.sideBOf_subset_frontier ccw) (S.φInv_notMem_image (S.sideBOf_subset_frontier ccw) hw hB)
      exact ⟨min _ _, lt_min h1 h2, Or.inr (Or.inr ⟨hA, hB, min_le_left _ _, min_le_right _ _⟩)⟩
  obtain ⟨R, hR, hcases⟩ := hR_ex
  obtain ⟨r, hr, harm⟩ := eventually_arm_small (half_pos hR) hη
  obtain ⟨r', hr', hwalk⟩ := S.exists_walk_to_cornerAt
    (PaperLib.Probability.CardyChart.spherePt_mem_sphere S hw) hr
  rw [PaperLib.Probability.CardyChart.schoenflies_spherePt S w] at hwalk
  have hcw_lim : Tendsto (fun δ : ℝ ↦
      (δ : ℂ) * triangularEmbed (hexLeft (PaperLib.Probability.CardyChart.cornerAt S
        (PaperLib.Probability.CardyChart.spherePt S w) δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (S.φInv w)) := by
    simpa [PaperLib.Probability.CardyChart.schoenflies_spherePt S w] using
      PaperLib.Probability.CardyChart.tendsto_cornerAt S
        (PaperLib.Probability.CardyChart.spherePt_mem_sphere S hw)
  refine ⟨r', hr', fun z₁ hz₁ hd₁ z₂ hz₂ hd₂ ↦ ?_, fun z hz hdz ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, S.bdryArc_eventually_near_of_ccw ccw (half_pos hR),
      hwalk z₁ hz₁ hd₁, hwalk z₂ hz₂ hd₂, Ioo_mem_nhdsGT (div_pos hr (by norm_num : (0 : ℝ) < 4))]
      with δ hδ hloc hw₁ hw₂ hδ4 hor
    obtain ⟨hD, he₀, hc, _, _, hlocA, hlocB, hlocC⟩ := hloc hor
    obtain ⟨γ₁, hγ₁⟩ := hw₁ (evalSite δ z₁) (mem_triangularVoronoiCell_evalSite hδ z₁)
    obtain ⟨γ₂, hγ₂⟩ := hw₂ (evalSite δ z₂) (mem_triangularVoronoiCell_evalSite hδ z₂)
    let γ := γ₁.append γ₂.reverse
    have hγ_sub : ∀ q ∈ γ.support, q ∈ S.approxDom δ ∧
        ‖(δ : ℂ) * triangularEmbed q - S.φInv w‖ ≤ r := by
      intro q hq
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hq
      rcases hq with h1 | h2
      · exact ⟨(hγ₁ q h1).1, by rw [← Complex.dist_eq]; exact (hγ₁ q h1).2⟩
      · have h2' : q ∈ γ₂.support := by
          have := List.mem_of_mem_tail h2
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact ⟨(hγ₂ q h2').1, by rw [← Complex.dist_eq]; exact (hγ₂ q h2').2⟩
    have hγD : ∀ q ∈ γ.support, q ∈ S.approxDom δ := fun q hq ↦ (hγ_sub q hq).1
    have hγb : ∀ q ∈ γ.support, ‖(δ : ℂ) * triangularEmbed q - S.φInv w‖ ≤ r :=
      fun q hq ↦ (hγ_sub q hq).2
    have hbound : armConst * ((r + 4 * δ) / (R / 2)) ^ armExp < η := by
      have hdiv : (r + 4 * δ) / (R / 2) ≤ (2 * r) / (R / 2) :=
        div_le_div_of_nonneg_right (by linarith [hδ4.2]) (by positivity)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (by linarith [hδ4.1]) (by positivity))
          hdiv armExp_pos.le) armConst_pos.le) harm
    have hfar_all :
        ((∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
            (S.k1Of ccw δ) (S.k2Of ccw δ),
            R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - S.φInv w‖) ∨
          (∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
              (S.k2Of ccw δ)
              (bdryOrbitLen (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)),
            R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - S.φInv w‖)) ∧
        ((∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
              (S.k2Of ccw δ)
              (bdryOrbitLen (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)),
            R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - S.φInv w‖) ∨
          (∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) 0
              (S.k1Of ccw δ),
            R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - S.φInv w‖)) ∧
        ((∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) 0
              (S.k1Of ccw δ),
            R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - S.φInv w‖) ∨
          (∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
              (S.k1Of ccw δ) (S.k2Of ccw δ),
            R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - S.φInv w‖)) := by
      rcases hcases with ⟨_, _, hRB, hRC⟩ | ⟨_, _, hRA, hRC⟩ | ⟨_, _, hRA, hRB⟩
      · exact ⟨Or.inl (far_of_near_image hlocB hRB), Or.inl (far_of_near_image hlocC hRC),
          Or.inr (far_of_near_image hlocB hRB)⟩
      · exact ⟨Or.inr (far_of_near_image hlocC hRC), Or.inl (far_of_near_image hlocC hRC),
          Or.inl (far_of_near_image hlocA hRA)⟩
      · exact ⟨Or.inl (far_of_near_image hlocB hRB), Or.inr (far_of_near_image hlocA hRA),
          Or.inl (far_of_near_image hlocA hRA)⟩
    exact ⟨lt_of_le_of_lt (abs_smirnovHA_sub_le hD he₀ (z₁ := evalVert δ z₁) (z₂ := evalVert δ z₂)
        (j₁ := 2) (j₂ := 2) γ hγD hδ hr.le (half_pos hR) hγb hfar_all.1) hbound,
      lt_of_le_of_lt (abs_smirnovHB_sub_le hD he₀ hc (z₁ := evalVert δ z₁) (z₂ := evalVert δ z₂)
        (j₁ := 2) (j₂ := 2) γ hγD hδ hr.le (half_pos hR) hγb hfar_all.2.1) hbound,
      lt_of_le_of_lt (abs_smirnovHC_sub_le hD he₀ hc (z₁ := evalVert δ z₁) (z₂ := evalVert δ z₂)
        (j₁ := 2) (j₂ := 2) γ hγD hδ hr.le (half_pos hR) hγb hfar_all.2.2) hbound⟩
  · filter_upwards [self_mem_nhdsWithin, S.bdryArc_eventually_near_of_ccw ccw (half_pos hR),
      PaperLib.Probability.CardyChart.cornerAt_spec S
        (PaperLib.Probability.CardyChart.spherePt_mem_sphere S hw),
      (Metric.tendsto_nhds.mp hcw_lim) (R / 2) (half_pos hR),
      hwalk z hz hdz, Ioo_mem_nhdsGT (div_pos hr (by norm_num : (0 : ℝ) < 4))]
      with δ hδ hloc hcspec hcw_close hwz hδ4 hor
    obtain ⟨hD, he₀, hc, _, _, hlocA, hlocB, hlocC⟩ := hloc hor
    obtain ⟨γ, hγ⟩ := hwz (evalSite δ z) (mem_triangularVoronoiCell_evalSite hδ z)
    obtain ⟨k, hkN, hkeq⟩ := (bdryEdges_single_cycle hD he₀).1 _ hcspec.1
    have hγD : ∀ q ∈ γ.support, q ∈ S.approxDom δ := fun q hq ↦ (hγ q hq).1
    have hγb : ∀ q ∈ γ.support, ‖(δ : ℂ) * triangularEmbed q - S.φInv w‖ ≤ r :=
      fun q hq ↦ by rw [← Complex.dist_eq]; exact (hγ q hq).2
    have hbound : armConst * ((r + 4 * δ) / (R / 2)) ^ armExp < η := by
      have hdiv : (r + 4 * δ) / (R / 2) ≤ (2 * r) / (R / 2) :=
        div_le_div_of_nonneg_right (by linarith [hδ4.2]) (by positivity)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (by linarith [hδ4.1]) (by positivity))
          hdiv armExp_pos.le) armConst_pos.le) harm
    have hnot_in_far : ∀ {E : Finset HexDirEdge},
        (∀ e ∈ E, R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - S.φInv w‖) →
        PaperLib.Probability.CardyChart.cornerAt S
          (PaperLib.Probability.CardyChart.spherePt S w) δ ∉ E := fun hfar hmem ↦ by
      have h1 := hfar _ hmem; rw [← Complex.dist_eq] at h1; linarith
    let hγk : SimpleGraph.triangularLatticeGraph.Walk (hexFace (evalVert δ z) 2)
        (hexLeft ((bdryNext (S.approxDom δ))^[k]
          (PaperLib.Probability.CardyChart.corner0 S δ))) := γ.copy rfl (by rw [hkeq])
    have hk_s : hγk.support = γ.support := SimpleGraph.Walk.support_copy γ _ _
    have hγkD : ∀ q ∈ hγk.support, q ∈ S.approxDom δ := fun q hq ↦ hγD q (hk_s ▸ hq)
    have hγkb : ∀ q ∈ hγk.support, ‖(δ : ℂ) * triangularEmbed q - S.φInv w‖ ≤ r :=
      fun q hq ↦ hγb q (hk_s ▸ hq)
    refine ⟨fun hwA ↦ ?_, fun hwB ↦ ?_, fun hwC ↦ ?_⟩
    · rcases hcases with ⟨_, _, hRB, hRC⟩ | ⟨hA, _, _, _⟩ | ⟨hA, _, _, _⟩
      · have hfarB := far_of_near_image hlocB hRB
        have hfarC := far_of_near_image hlocC hRC
        have hk1 : k < S.k1Of ccw δ := by
          by_contra hge; push Not at hge
          by_cases hk2 : k < S.k2Of ccw δ
          · exact hnot_in_far hfarB (mem_bdryArc_iff.mpr ⟨k, hge, hk2, hkeq⟩)
          · exact hnot_in_far hfarC (mem_bdryArc_iff.mpr ⟨k, not_lt.mp hk2, hkN, hkeq⟩)
        exact lt_of_le_of_lt (smirnovHA_le_of_walk_to_arcA hD he₀ hc hk1 hγk hγkD hδ hr.le
          (half_pos hR) hγkb (Or.inl hfarB)) hbound
      · exact absurd hwA hA
      · exact absurd hwA hA
    · rcases hcases with ⟨hB, _, _, _⟩ | ⟨_, _, hRA, hRC⟩ | ⟨_, hB, _, _⟩
      · exact absurd hwB hB
      · have hfarA := far_of_near_image hlocA hRA
        have hfarC := far_of_near_image hlocC hRC
        have hk1 : S.k1Of ccw δ ≤ k := by
          by_contra hlt; push Not at hlt
          exact hnot_in_far hfarA (mem_bdryArc_iff.mpr ⟨k, Nat.zero_le _, hlt, hkeq⟩)
        have hk2 : k < S.k2Of ccw δ := by
          by_contra hge; push Not at hge
          exact hnot_in_far hfarC (mem_bdryArc_iff.mpr ⟨k, hge, hkN, hkeq⟩)
        exact lt_of_le_of_lt (smirnovHB_le_of_walk_to_arcB hD he₀ hc hk1 hk2 hγk hγkD hδ hr.le
          (half_pos hR) hγkb (Or.inl hfarC)) hbound
      · exact absurd hwB hB
    · rcases hcases with ⟨_, hC, _, _⟩ | ⟨_, hC, _, _⟩ | ⟨_, _, hRA, hRB⟩
      · exact absurd hwC hC
      · exact absurd hwC hC
      · have hfarA := far_of_near_image hlocA hRA
        have hfarB := far_of_near_image hlocB hRB
        have hk2 : S.k2Of ccw δ ≤ k := by
          by_contra hlt; push Not at hlt
          by_cases hk1 : k < S.k1Of ccw δ
          · exact hnot_in_far hfarA (mem_bdryArc_iff.mpr ⟨k, Nat.zero_le _, hk1, hkeq⟩)
          · exact hnot_in_far hfarB (mem_bdryArc_iff.mpr ⟨k, not_lt.mp hk1, hlt, hkeq⟩)
        exact lt_of_le_of_lt (smirnovHC_le_of_walk_to_arcC hD he₀ hc hk2 hkN hγk hγkD hδ hr.le
          (half_pos hR) hγkb (Or.inl hfarA)) hbound

/-! ### Section 5: Continuous Extension from `S.Ω` to `closure S.Ω` and Subsequential Limit -/

/-- Extending a function `g : ℂ → ℝ` that is continuous on `S.Ω` and has vanishing oscillation at
every boundary point `ζ ∈ frontier S.Ω` continuously to `closure S.Ω`. -/
private lemma continuous_extension_to_closure {g : ℂ → ℝ} (hg_cont : ContinuousOn g S.Ω)
    (hosc : ∀ ζ ∈ frontier S.Ω, ∀ η > 0, ∃ r > 0,
      ∀ z₁ ∈ S.Ω, dist z₁ ζ < r → ∀ z₂ ∈ S.Ω, dist z₂ ζ < r → |g z₁ - g z₂| ≤ η) :
    ∃ G : ℂ → ℝ, ContinuousOn G (closure S.Ω) ∧ (∀ z ∈ S.Ω, G z = g z) ∧
      ∀ ζ ∈ frontier S.Ω, Tendsto g (𝓝[S.Ω] ζ) (𝓝 (G ζ)) := by
  have hlim_ex : ∀ ζ ∈ frontier S.Ω, ∃ L : ℝ, Tendsto g (𝓝[S.Ω] ζ) (𝓝 L) := by
    intro ζ hζ
    have hne : (𝓝[S.Ω] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζ.1
    have hcauchy : Cauchy (Filter.map g (𝓝[S.Ω] ζ)) := by
      rw [Metric.cauchy_iff]
      refine ⟨hne.map g, fun ε hε ↦ ?_⟩
      obtain ⟨r, hr, hrosc⟩ := hosc ζ hζ (ε / 2) (half_pos hε)
      refine ⟨g '' (S.Ω ∩ ball ζ r), Filter.image_mem_map
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds ζ hr))), ?_⟩
      rintro _ ⟨z₁, ⟨hz₁, hd₁⟩, rfl⟩ _ ⟨z₂, ⟨hz₂, hd₂⟩, rfl⟩
      rw [Real.dist_eq]
      exact (hrosc z₁ hz₁ hd₁ z₂ hz₂ hd₂).trans_lt (half_lt_self hε)
    exact CompleteSpace.complete hcauchy
  let G : ℂ → ℝ := fun z ↦
    @dite ℝ (z ∈ frontier S.Ω) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (hlim_ex z h)) (fun _ ↦ g z)
  have hG_Ω : ∀ z ∈ S.Ω, G z = g z := fun z hz ↦ by
    have hnot : z ∉ frontier S.Ω := fun h ↦ h.2 (by rw [S.hΩ.isOpen.interior_eq]; exact hz)
    dsimp only [G]; rw [dite_eq_right hnot]
  have hG_fr : ∀ ζ ∈ frontier S.Ω, Tendsto g (𝓝[S.Ω] ζ) (𝓝 (G ζ)) := fun ζ hζ ↦ by
    dsimp only [G]; rw [dite_eq_left hζ]; exact Classical.choose_spec (hlim_ex ζ hζ)
  refine ⟨G, ?_, hG_Ω, hG_fr⟩
  intro z hz
  by_cases hzΩ : z ∈ S.Ω
  · have hev : ∀ᶠ y in 𝓝[closure S.Ω] z, G y = g y :=
      Filter.eventually_of_mem (nhdsWithin_le_nhds (S.hΩ.isOpen.mem_nhds hzΩ)) fun y hy ↦ hG_Ω y hy
    have hgc : ContinuousAt g z := (hg_cont z hzΩ).continuousAt (S.hΩ.isOpen.mem_nhds hzΩ)
    exact hgc.continuousWithinAt.congr_of_eventuallyEq hev (hG_Ω z hzΩ)
  · have hzfr : z ∈ frontier S.Ω := ⟨hz, by rwa [S.hΩ.isOpen.interior_eq]⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hgt := (Metric.tendsto_nhds.mp (hG_fr z hzfr)) (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgt
    obtain ⟨r, hr, hr_map⟩ := hgt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun {y} hdy hycl ↦ ?_⟩
    by_cases hyΩ : y ∈ S.Ω
    · rw [hG_Ω y hyΩ]; exact (hr_map hdy hyΩ).trans (half_lt_self hε)
    · have hyfr : y ∈ frontier S.Ω := ⟨hycl, by rwa [S.hΩ.isOpen.interior_eq]⟩
      have hne : (𝓝[S.Ω] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hycl
      have hy_ball : ∀ᶠ w in 𝓝[S.Ω] y, w ∈ S.Ω ∧ dist w z < r :=
        (eventually_nhdsWithin_of_forall fun _ h ↦ h).and
          (Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hdy))
            fun _ h ↦ h)
      have hclose_y := (Metric.tendsto_nhds.mp (hG_fr y hyfr)) (ε / 2) (half_pos hε)
      obtain ⟨w, ⟨hwΩ, hdw⟩, hw_y⟩ := @Filter.Eventually.exists _ _ _ hne (hy_ball.and hclose_y)
      have hw_z : dist (g w) (G z) < ε / 2 := hr_map hdw hwΩ
      calc dist (G y) (G z) ≤ dist (G y) (g w) + dist (g w) (G z) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm (G y)]; exact add_lt_add hw_y hw_z
        _ = ε := add_halves ε

/-- **Subsequential Compactness & Boundary Limits**: from any sequence `δ n → 0+` satisfying
`S.orientCond ccw (δ n)`, extracts a strictly monotone subsequence `φ` and continuous limit
functions `(hA, hB, hC)` on `closure S.Ω` converging uniformly on every compact `K ⊆ S.Ω` at all
`HexVertex`es, with exact side-vanishing and corner boundary values. -/
theorem exists_subseq_limit_observables (ccw : Bool) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝[>] (0 : ℝ)))
    (horient : ∀ n, S.orientCond ccw (δ n)) :
    ∃ (φ : ℕ → ℕ) (hA hB hC : ℂ → ℝ), StrictMono φ ∧
      ContinuousOn hA (closure S.Ω) ∧ ContinuousOn hB (closure S.Ω) ∧
      ContinuousOn hC (closure S.Ω) ∧
      (∀ z ∈ closure S.Ω, hA z ∈ Icc (0 : ℝ) 1 ∧ hB z ∈ Icc (0 : ℝ) 1 ∧ hC z ∈ Icc (0 : ℝ) 1) ∧
      (∀ {K : Set ℂ}, IsCompact K → K ⊆ S.Ω → ∀ η > 0,
        ∃ N : ℕ, ∀ n ≥ N, ∀ v : HexVertex, (δ (φ n) : ℂ) * hexEmbed v ∈ K →
          |S.obsHA ccw (δ (φ n)) v - hA ((δ (φ n) : ℂ) * hexEmbed v)| < η ∧
          |S.obsHB ccw (δ (φ n)) v - hB ((δ (φ n) : ℂ) * hexEmbed v)| < η ∧
          |S.obsHC ccw (δ (φ n)) v - hC ((δ (φ n) : ℂ) * hexEmbed v)| < η) ∧
      (∀ w ∈ S.sideAOf ccw, hA (S.φInv w) = 0) ∧
      (∀ w ∈ S.sideBOf ccw, hB (S.φInv w) = 0) ∧
      (∀ w ∈ S.sideCOf ccw, hC (S.φInv w) = 0) ∧
      hB (S.φInv 0) = 1 ∧ hC (S.φInv (S.pt1Of ccw)) = 1 ∧ hA (S.φInv (S.pt2Of ccw)) = 1 := by
  -- Step 1: Enumerate `ℚ + i ℚ` and extract a diagonal subsequence converging at every rational pt.
  obtain ⟨eQ, heQ⟩ := exists_surjective_nat (ℚ × ℚ)
  let qPt : ℕ → ℂ := fun k ↦ ((eQ k).1 : ℂ) + ((eQ k).2 : ℂ) * I
  have hqPt_dense : ∀ z : ℂ, ∀ r > 0, ∃ k : ℕ, dist (qPt k) z < r := by
    intro z r hr
    obtain ⟨a, ha⟩ := exists_rat_btwn (show z.re - r / 2 < z.re + r / 2 by linarith)
    obtain ⟨b, hb⟩ := exists_rat_btwn (show z.im - r / 2 < z.im + r / 2 by linarith)
    obtain ⟨k, hk⟩ := heQ (a, b)
    refine ⟨k, ?_⟩
    have hre : |(qPt k).re - z.re| < r / 2 := by
      simp only [qPt, hk, add_re, mul_re, I_re, I_im, mul_zero, sub_zero, Complex.ratCast_re,
        Complex.ratCast_im, zero_mul]
      rw [abs_lt]; constructor <;> linarith [ha.1, ha.2]
    have him : |(qPt k).im - z.im| < r / 2 := by
      simp only [qPt, hk, add_im, mul_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add,
        Complex.ratCast_re, Complex.ratCast_im]
      rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]
    rw [Complex.dist_eq]
    have hsq : ‖qPt k - z‖ ^ 2 < r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [sub_re, sub_im]
      have h1 : ((qPt k).re - z.re) ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_lt.mp hre]
      have h2 : ((qPt k).im - z.im) ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_lt.mp him]
      nlinarith
    nlinarith [norm_nonneg (qPt k - z)]
  let seqF : ℕ → ℕ → ℝ × ℝ × ℝ := fun n k ↦
    (S.obsHA ccw (δ n) (evalVert (δ n) (qPt k)),
     S.obsHB ccw (δ n) (evalVert (δ n) (qPt k)),
     S.obsHC ccw (δ n) (evalVert (δ n) (qPt k)))
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_Icc_triple seqF fun n k ↦
    ⟨S.obsHA_mem_Icc ccw _ _, S.obsHB_mem_Icc ccw _ _, S.obsHC_mem_Icc ccw _ _⟩
  have hδφ : Tendsto (fun n ↦ δ (φ n)) atTop (𝓝[>] (0 : ℝ)) := hδ.comp hφ_mono.tendsto_atTop
  -- Step 2: Convergence at EVERY `z ∈ S.Ω` via interior equicontinuity on closed balls.
  have hint_conv : ∀ z ∈ S.Ω, ∃ L : ℝ × ℝ × ℝ,
      Tendsto (fun n ↦ (S.obsHA ccw (δ (φ n)) (evalVert (δ (φ n)) z),
        S.obsHB ccw (δ (φ n)) (evalVert (δ (φ n)) z),
        S.obsHC ccw (δ (φ n)) (evalVert (δ (φ n)) z))) atTop (𝓝 L) := by
    intro z hz
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp S.hΩ.isOpen z hz
    have hKsub : closedBall z (ρ / 2) ⊆ S.Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
    have hcauchy : CauchySeq (fun n ↦ (S.obsHA ccw (δ (φ n)) (evalVert (δ (φ n)) z),
        S.obsHB ccw (δ (φ n)) (evalVert (δ (φ n)) z),
        S.obsHC ccw (δ (φ n)) (evalVert (δ (φ n)) z))) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨r, hr, heq⟩ := S.interior_equicontinuous ccw (isCompact_closedBall z (ρ / 2))
        hKsub (div_pos hε (by norm_num : (0 : ℝ) < 3))
      obtain ⟨k, hk⟩ := hqPt_dense z (min (r / 2) (ρ / 4)) (lt_min (by positivity) (by positivity))
      obtain ⟨Lk, hLk⟩ := hφ_lim k
      have hk_cauchy := hLk.cauchySeq
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hk_cauchy (ε / 3) (by positivity)
      have hev := (hδφ.eventually heq).and ((hδφ.eventually self_mem_nhdsWithin).and
        (hδφ.eventually (Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) :
          (0 : ℝ) < min (r / 8) (ρ / 8)))))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hm1 := le_trans (le_max_left _ _) hm; have hn1 := le_trans (le_max_left _ _) hn
      have hm2 := le_trans (le_max_right _ _) hm; have hn2 := le_trans (le_max_right _ _) hn
      have hclose_at : ∀ t ≥ N₂,
          |S.obsHA ccw (δ (φ t)) (evalVert (δ (φ t)) z) -
            S.obsHA ccw (δ (φ t)) (evalVert (δ (φ t)) (qPt k))| < ε / 3 ∧
          |S.obsHB ccw (δ (φ t)) (evalVert (δ (φ t)) z) -
            S.obsHB ccw (δ (φ t)) (evalVert (δ (φ t)) (qPt k))| < ε / 3 ∧
          |S.obsHC ccw (δ (φ t)) (evalVert (δ (φ t)) z) -
            S.obsHC ccw (δ (φ t)) (evalVert (δ (φ t)) (qPt k))| < ε / 3 := by
        intro t ht
        obtain ⟨heqt, hδt, hδts⟩ := hN₂ t ht
        have hδr : δ (φ t) < r / 8 := lt_of_lt_of_le hδts.2 (min_le_left _ _)
        have hδρ : δ (φ t) < ρ / 8 := lt_of_lt_of_le hδts.2 (min_le_right _ _)
        have hd_z := dist_hexEmbed_evalVert_le hδt z
        have hd_q := dist_hexEmbed_evalVert_le hδt (qPt k)
        have hkz_r : dist (qPt k) z < r / 2 := lt_of_lt_of_le hk (min_le_left _ _)
        have hkz_ρ : dist (qPt k) z < ρ / 4 := lt_of_lt_of_le hk (min_le_right _ _)
        refine heqt (horient (φ t)) (evalVert (δ (φ t)) z) (evalVert (δ (φ t)) (qPt k)) ?_ ?_ ?_
        · rw [mem_closedBall]; linarith
        · rw [mem_closedBall]
          have := dist_triangle ((δ (φ t) : ℂ) * hexEmbed (evalVert (δ (φ t)) (qPt k))) (qPt k) z
          linarith
        · have t1 := dist_triangle ((δ (φ t) : ℂ) * hexEmbed (evalVert (δ (φ t)) z)) z
            ((δ (φ t) : ℂ) * hexEmbed (evalVert (δ (φ t)) (qPt k)))
          have t2 := dist_triangle z (qPt k) ((δ (φ t) : ℂ) * hexEmbed (evalVert (δ (φ t)) (qPt k)))
          have hc1 := dist_comm z (qPt k)
          have hc2 := dist_comm (qPt k) ((δ (φ t) : ℂ) * hexEmbed (evalVert (δ (φ t)) (qPt k)))
          linarith
      obtain ⟨hmA, hmB, hmC⟩ := hclose_at m hm2
      obtain ⟨hnA, hnB, hnC⟩ := hclose_at n hn2
      have hkmn := hN₁ m hm1 n hn1
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hkmn
      simp only [Real.dist_eq] at hkmn
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]; simp only [Real.dist_eq]
      have htri : ∀ {a b c d : ℝ},
          |a - b| < ε / 3 → |b - c| < ε / 3 → |d - c| < ε / 3 → |a - d| < ε :=
        fun {a b c d} h1 h2 h3 ↦ by
          rw [abs_sub_comm d c] at h3; linarith [abs_sub_le a b c, abs_sub_le a c d]
      exact ⟨htri hmA hkmn.1 hnA, htri hmB hkmn.2.1 hnB, htri hmC hkmn.2.2 hnC⟩
    exact cauchySeq_tendsto_of_complete hcauchy
  let gA : ℂ → ℝ := fun z ↦
    @dite ℝ (z ∈ S.Ω) (Classical.propDecidable _) (fun h ↦ (Classical.choose (hint_conv z h)).1)
      (fun _ ↦ 0)
  let gB : ℂ → ℝ := fun z ↦
    @dite ℝ (z ∈ S.Ω) (Classical.propDecidable _) (fun h ↦ (Classical.choose (hint_conv z h)).2.1)
      (fun _ ↦ 0)
  let gC : ℂ → ℝ := fun z ↦
    @dite ℝ (z ∈ S.Ω) (Classical.propDecidable _) (fun h ↦ (Classical.choose (hint_conv z h)).2.2)
      (fun _ ↦ 0)
  have hg_lim : ∀ z ∈ S.Ω,
      Tendsto (fun n ↦ S.obsHA ccw (δ (φ n)) (evalVert (δ (φ n)) z)) atTop (𝓝 (gA z)) ∧
      Tendsto (fun n ↦ S.obsHB ccw (δ (φ n)) (evalVert (δ (φ n)) z)) atTop (𝓝 (gB z)) ∧
      Tendsto (fun n ↦ S.obsHC ccw (δ (φ n)) (evalVert (δ (φ n)) z)) atTop (𝓝 (gC z)) := by
    intro z hz
    have hsp := Classical.choose_spec (hint_conv z hz)
    dsimp only [gA, gB, gC]; rw [dite_eq_left hz, dite_eq_left hz, dite_eq_left hz]
    exact ⟨continuous_fst.continuousAt.tendsto.comp hsp,
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hsp,
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hsp⟩
  -- Step 3: Continuity of `gA, gB, gC` on `S.Ω` + uniform convergence on compacts.
  have hg_cont : ContinuousOn gA S.Ω ∧ ContinuousOn gB S.Ω ∧ ContinuousOn gC S.Ω := by
    have hloc_osc : ∀ z ∈ S.Ω, ∀ ε > 0, ∃ r > 0, ∀ y ∈ S.Ω, dist y z < r →
        |gA y - gA z| < ε ∧ |gB y - gB z| < ε ∧ |gC y - gC z| < ε := by
      intro z hz ε hε
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp S.hΩ.isOpen z hz
      have hKsub : closedBall z (ρ / 2) ⊆ S.Ω :=
        (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
      obtain ⟨r, hr, heq⟩ := S.interior_equicontinuous ccw (isCompact_closedBall z (ρ / 2))
        hKsub (half_pos hε)
      refine ⟨min (r / 2) (ρ / 4), lt_min (by positivity) (by positivity), fun y hy hdy ↦ ?_⟩
      have hdy_r : dist y z < r / 2 := lt_of_lt_of_le hdy (min_le_left _ _)
      have hdy_ρ : dist y z < ρ / 4 := lt_of_lt_of_le hdy (min_le_right _ _)
      have hev := (hδφ.eventually heq).and ((hδφ.eventually self_mem_nhdsWithin).and
        (hδφ.eventually (Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) :
          (0 : ℝ) < min (r / 8) (ρ / 8)))))
      have hstep : ∀ᶠ n in atTop,
          |S.obsHA ccw (δ (φ n)) (evalVert (δ (φ n)) y) -
            S.obsHA ccw (δ (φ n)) (evalVert (δ (φ n)) z)| ≤ ε / 2 ∧
          |S.obsHB ccw (δ (φ n)) (evalVert (δ (φ n)) y) -
            S.obsHB ccw (δ (φ n)) (evalVert (δ (φ n)) z)| ≤ ε / 2 ∧
          |S.obsHC ccw (δ (φ n)) (evalVert (δ (φ n)) y) -
            S.obsHC ccw (δ (φ n)) (evalVert (δ (φ n)) z)| ≤ ε / 2 := by
        filter_upwards [hev] with n ⟨heqn, hδn, hδns⟩
        have hδr : δ (φ n) < r / 8 := lt_of_lt_of_le hδns.2 (min_le_left _ _)
        have hδρ : δ (φ n) < ρ / 8 := lt_of_lt_of_le hδns.2 (min_le_right _ _)
        have hdz := dist_hexEmbed_evalVert_le hδn z; have hdy' := dist_hexEmbed_evalVert_le hδn y
        have hres := heqn (horient (φ n)) (evalVert (δ (φ n)) y) (evalVert (δ (φ n)) z)
          (by rw [mem_closedBall]; linarith [dist_triangle
                ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) y)) y z])
          (by rw [mem_closedBall]; linarith)
          (by
            have t1 := dist_triangle ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) y)) y
              ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z))
            have t2 := dist_triangle y z ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z))
            have hc := dist_comm z ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z)); linarith)
        exact ⟨hres.1.le, hres.2.1.le, hres.2.2.le⟩
      exact ⟨(le_of_tendsto (((hg_lim y hy).1.sub (hg_lim z hz).1).abs)
          (hstep.mono fun _ h ↦ h.1)).trans_lt (half_lt_self hε),
        (le_of_tendsto (((hg_lim y hy).2.1.sub (hg_lim z hz).2.1).abs)
          (hstep.mono fun _ h ↦ h.2.1)).trans_lt (half_lt_self hε),
        (le_of_tendsto (((hg_lim y hy).2.2.sub (hg_lim z hz).2.2).abs)
          (hstep.mono fun _ h ↦ h.2.2)).trans_lt (half_lt_self hε)⟩
    refine ⟨?_, ?_, ?_⟩ <;> intro z hz <;> rw [ContinuousWithinAt, Metric.tendsto_nhds] <;>
      intro ε hε <;> obtain ⟨r, hr, hrosc⟩ := hloc_osc z hz ε hε <;>
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] <;>
      refine ⟨r, hr, fun {y} hdy hy ↦ ?_⟩
    · simpa [Real.dist_eq] using (hrosc y hy hdy).1
    · simpa [Real.dist_eq] using (hrosc y hy hdy).2.1
    · simpa [Real.dist_eq] using (hrosc y hy hdy).2.2
  -- Step 4: `[0, 1]` bounds, boundary oscillation, and continuous extension to `closure S.Ω`.
  have hIcc_Ω : ∀ z ∈ S.Ω, gA z ∈ Icc (0 : ℝ) 1 ∧ gB z ∈ Icc (0 : ℝ) 1 ∧ gC z ∈ Icc (0 : ℝ) 1 :=
    fun z hz ↦
      ⟨isClosed_Icc.mem_of_tendsto (hg_lim z hz).1
          (Eventually.of_forall fun _ ↦ S.obsHA_mem_Icc _ _ _),
       isClosed_Icc.mem_of_tendsto (hg_lim z hz).2.1
          (Eventually.of_forall fun _ ↦ S.obsHB_mem_Icc _ _ _),
       isClosed_Icc.mem_of_tendsto (hg_lim z hz).2.2
          (Eventually.of_forall fun _ ↦ S.obsHC_mem_Icc _ _ _)⟩
  have hc0_sm : ∀ η > 0, ∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.φInv 0) < r' →
      gA z ≤ η ∧ 1 - gB z ≤ η ∧ gC z ≤ η := fun η hη ↦ by
    obtain ⟨⟨r', hr', hest⟩, _, _⟩ := S.boundary_corner_estimates ccw hη
    exact ⟨r', hr', fun z hz hd ↦ let hev := hδφ.eventually (hest z hz hd)
      ⟨le_of_tendsto (hg_lim z hz).1 (hev.mono fun n h ↦ (h (horient (φ n))).1.le),
       le_of_tendsto (tendsto_const_nhds.sub (hg_lim z hz).2.1)
         (hev.mono fun n h ↦ (h (horient (φ n))).2.1.le),
       le_of_tendsto (hg_lim z hz).2.2 (hev.mono fun n h ↦ (h (horient (φ n))).2.2.le)⟩⟩
  have hc1_sm : ∀ η > 0, ∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.φInv (S.pt1Of ccw)) < r' →
      gA z ≤ η ∧ gB z ≤ η ∧ 1 - gC z ≤ η := fun η hη ↦ by
    obtain ⟨_, ⟨r', hr', hest⟩, _⟩ := S.boundary_corner_estimates ccw hη
    exact ⟨r', hr', fun z hz hd ↦ let hev := hδφ.eventually (hest z hz hd)
      ⟨le_of_tendsto (hg_lim z hz).1 (hev.mono fun n h ↦ (h (horient (φ n))).1.le),
       le_of_tendsto (hg_lim z hz).2.1 (hev.mono fun n h ↦ (h (horient (φ n))).2.1.le),
       le_of_tendsto (tendsto_const_nhds.sub (hg_lim z hz).2.2)
         (hev.mono fun n h ↦ (h (horient (φ n))).2.2.le)⟩⟩
  have hc2_sm : ∀ η > 0, ∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.φInv (S.pt2Of ccw)) < r' →
      1 - gA z ≤ η ∧ gB z ≤ η ∧ gC z ≤ η := fun η hη ↦ by
    obtain ⟨_, _, ⟨r', hr', hest⟩⟩ := S.boundary_corner_estimates ccw hη
    exact ⟨r', hr', fun z hz hd ↦ let hev := hδφ.eventually (hest z hz hd)
      ⟨le_of_tendsto (tendsto_const_nhds.sub (hg_lim z hz).1)
         (hev.mono fun n h ↦ (h (horient (φ n))).1.le),
       le_of_tendsto (hg_lim z hz).2.1 (hev.mono fun n h ↦ (h (horient (φ n))).2.1.le),
       le_of_tendsto (hg_lim z hz).2.2 (hev.mono fun n h ↦ (h (horient (φ n))).2.2.le)⟩⟩
  have hbdry_osc : ∀ ζ ∈ frontier S.Ω, ∀ η > 0, ∃ r > 0,
      ∀ z₁ ∈ S.Ω, dist z₁ ζ < r → ∀ z₂ ∈ S.Ω, dist z₂ ζ < r →
        |gA z₁ - gA z₂| ≤ η ∧ |gB z₁ - gB z₂| ≤ η ∧ |gC z₁ - gC z₂| ≤ η := by
    intro ζ hζ η hη
    have hosc0 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ η / 2 → 0 ≤ b → b ≤ η / 2 → |a - b| ≤ η :=
      fun ha1 ha2 hb1 hb2 ↦ abs_le.mpr ⟨by linarith, by linarith⟩
    have hosc1 : ∀ {a b : ℝ}, a ≤ 1 → 1 - a ≤ η / 2 → b ≤ 1 → 1 - b ≤ η / 2 → |a - b| ≤ η :=
      fun ha1 ha2 hb1 hb2 ↦ abs_le.mpr ⟨by linarith, by linarith⟩
    have hw_ex : ∃ w ∈ frontier equilateralTriangle, S.φInv w = ζ :=
      ⟨S.φ ζ, S.φ_mapsTo_frontier hζ, S.φInv_φ hζ.1⟩
    obtain ⟨w, hw, rfl⟩ := hw_ex
    by_cases h0 : w = 0
    · subst h0; obtain ⟨r', hr', hb⟩ := hc0_sm (η / 2) (half_pos hη)
      refine ⟨r', hr', fun z₁ hz₁ hd₁ z₂ hz₂ hd₂ ↦ ?_⟩
      have h1 := hb z₁ hz₁ hd₁; have h2 := hb z₂ hz₂ hd₂
      have i1 := hIcc_Ω z₁ hz₁; have i2 := hIcc_Ω z₂ hz₂
      exact ⟨hosc0 i1.1.1 h1.1 i2.1.1 h2.1, hosc1 i1.2.1.2 h1.2.1 i2.2.1.2 h2.2.1,
        hosc0 i1.2.2.1 h1.2.2 i2.2.2.1 h2.2.2⟩
    · by_cases h1 : w = S.pt1Of ccw
      · subst h1; obtain ⟨r', hr', hb⟩ := hc1_sm (η / 2) (half_pos hη)
        refine ⟨r', hr', fun z₁ hz₁ hd₁ z₂ hz₂ hd₂ ↦ ?_⟩
        have hb1 := hb z₁ hz₁ hd₁; have hb2 := hb z₂ hz₂ hd₂
        have i1 := hIcc_Ω z₁ hz₁; have i2 := hIcc_Ω z₂ hz₂
        exact ⟨hosc0 i1.1.1 hb1.1 i2.1.1 hb2.1, hosc0 i1.2.1.1 hb1.2.1 i2.2.1.1 hb2.2.1,
          hosc1 i1.2.2.2 hb1.2.2 i2.2.2.2 hb2.2.2⟩
      · by_cases h2 : w = S.pt2Of ccw
        · subst h2; obtain ⟨r', hr', hb⟩ := hc2_sm (η / 2) (half_pos hη)
          refine ⟨r', hr', fun z₁ hz₁ hd₁ z₂ hz₂ hd₂ ↦ ?_⟩
          have hb1 := hb z₁ hz₁ hd₁; have hb2 := hb z₂ hz₂ hd₂
          have i1 := hIcc_Ω z₁ hz₁; have i2 := hIcc_Ω z₂ hz₂
          exact ⟨hosc1 i1.1.2 hb1.1 i2.1.2 hb2.1, hosc0 i1.2.1.1 hb1.2.1 i2.2.1.1 hb2.2.1,
            hosc0 i1.2.2.1 hb1.2.2 i2.2.2.1 hb2.2.2⟩
        · obtain ⟨r', hr', hosc, _⟩ := S.boundary_open_side_estimates ccw hw h0 h1 h2 hη
          refine ⟨r', hr', fun z₁ hz₁ hd₁ z₂ hz₂ hd₂ ↦ ?_⟩
          have hev := hδφ.eventually (hosc z₁ hz₁ hd₁ z₂ hz₂ hd₂)
          exact ⟨le_of_tendsto (((hg_lim z₁ hz₁).1.sub (hg_lim z₂ hz₂).1).abs)
              (hev.mono fun n h ↦ (h (horient (φ n))).1.le),
            le_of_tendsto (((hg_lim z₁ hz₁).2.1.sub (hg_lim z₂ hz₂).2.1).abs)
              (hev.mono fun n h ↦ (h (horient (φ n))).2.1.le),
            le_of_tendsto (((hg_lim z₁ hz₁).2.2.sub (hg_lim z₂ hz₂).2.2).abs)
              (hev.mono fun n h ↦ (h (horient (φ n))).2.2.le)⟩
  -- Step 5: Extend `(gA, gB, gC)` continuously to `closure S.Ω`.
  obtain ⟨hA, hhA_cont, hhA_Ω, hhA_fr⟩ := S.continuous_extension_to_closure hg_cont.1
    (fun ζ hζ η hη ↦ let ⟨r, hr, h⟩ := hbdry_osc ζ hζ η hη
      ⟨r, hr, fun z₁ hz₁ hd₁ z₂ hz₂ hd₂ ↦ (h z₁ hz₁ hd₁ z₂ hz₂ hd₂).1⟩)
  obtain ⟨hB, hhB_cont, hhB_Ω, hhB_fr⟩ := S.continuous_extension_to_closure hg_cont.2.1
    (fun ζ hζ η hη ↦ let ⟨r, hr, h⟩ := hbdry_osc ζ hζ η hη
      ⟨r, hr, fun z₁ hz₁ hd₁ z₂ hz₂ hd₂ ↦ (h z₁ hz₁ hd₁ z₂ hz₂ hd₂).2.1⟩)
  obtain ⟨hC, hhC_cont, hhC_Ω, hhC_fr⟩ := S.continuous_extension_to_closure hg_cont.2.2
    (fun ζ hζ η hη ↦ let ⟨r, hr, h⟩ := hbdry_osc ζ hζ η hη
      ⟨r, hr, fun z₁ hz₁ hd₁ z₂ hz₂ hd₂ ↦ (h z₁ hz₁ hd₁ z₂ hz₂ hd₂).2.2⟩)
  have hle_lim : ∀ {f : ℂ → ℝ} {z : ℂ} {L c : ℝ},
      z ∈ closure S.Ω → Tendsto f (𝓝[S.Ω] z) (𝓝 L) → (∀ᶠ y in 𝓝[S.Ω] z, f y ≤ c) → L ≤ c :=
    fun hz hlim hev ↦ le_of_tendsto (hx := mem_closure_iff_nhdsWithin_neBot.mp hz) hlim hev
  have hge_lim : ∀ {f : ℂ → ℝ} {z : ℂ} {L c : ℝ},
      z ∈ closure S.Ω → Tendsto f (𝓝[S.Ω] z) (𝓝 L) → (∀ᶠ y in 𝓝[S.Ω] z, c ≤ f y) → c ≤ L := by
    intro f z L c hz hlim hev
    have h := hle_lim hz hlim.neg (hev.mono fun y hy ↦ neg_le_neg hy); linarith
  have hIcc_cl : ∀ z ∈ closure S.Ω,
      hA z ∈ Icc (0 : ℝ) 1 ∧ hB z ∈ Icc (0 : ℝ) 1 ∧ hC z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    by_cases hzΩ : z ∈ S.Ω
    · rw [hhA_Ω z hzΩ, hhB_Ω z hzΩ, hhC_Ω z hzΩ]; exact hIcc_Ω z hzΩ
    · have hzfr : z ∈ frontier S.Ω := ⟨hz, by rwa [S.hΩ.isOpen.interior_eq]⟩
      have hI : ∀ {f : ℂ → ℝ} {L : ℝ}, Tendsto f (𝓝[S.Ω] z) (𝓝 L) →
          (∀ y ∈ S.Ω, f y ∈ Icc (0 : ℝ) 1) → L ∈ Icc (0 : ℝ) 1 := fun hl hf ↦
        ⟨hge_lim hz hl (eventually_nhdsWithin_of_forall fun y hy ↦ (hf y hy).1),
         hle_lim hz hl (eventually_nhdsWithin_of_forall fun y hy ↦ (hf y hy).2)⟩
      exact ⟨hI (hhA_fr z hzfr) fun y hy ↦ (hIcc_Ω y hy).1,
        hI (hhB_fr z hzfr) fun y hy ↦ (hIcc_Ω y hy).2.1,
        hI (hhC_fr z hzfr) fun y hy ↦ (hIcc_Ω y hy).2.2⟩
  -- Step 6: Uniform convergence on compacts `K ⊆ S.Ω` for all `HexVertex`es.
  have hunif : ∀ {K : Set ℂ}, IsCompact K → K ⊆ S.Ω → ∀ η > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : HexVertex, (δ (φ n) : ℂ) * hexEmbed v ∈ K →
        |S.obsHA ccw (δ (φ n)) v - hA ((δ (φ n) : ℂ) * hexEmbed v)| < η ∧
        |S.obsHB ccw (δ (φ n)) v - hB ((δ (φ n) : ℂ) * hexEmbed v)| < η ∧
        |S.obsHC ccw (δ (φ n)) v - hC ((δ (φ n) : ℂ) * hexEmbed v)| < η := by
    intro K hKcpt hKΩ η hη
    by_cases hKne : K.Nonempty
    · obtain ⟨ρ, hρ, hK_thick⟩ : ∃ ρ > 0, Metric.cthickening ρ K ⊆ S.Ω := by
        have hΩc_ne : S.Ωᶜ.Nonempty := Set.nonempty_compl.mpr S.hΩ.ne_univ
        obtain ⟨z₀, hz₀, hmin⟩ := hKcpt.exists_isMinOn hKne
          (Metric.continuous_infDist_pt S.Ωᶜ).continuousOn
        have hpos : 0 < Metric.infDist z₀ S.Ωᶜ :=
          (S.hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mp fun h ↦ h (hKΩ hz₀)
        refine ⟨Metric.infDist z₀ S.Ωᶜ / 2, half_pos hpos, fun z hz ↦ ?_⟩
        by_contra hnot
        obtain ⟨y, hyK, hdy⟩ := Metric.exists_mem_closure_infDist_eq_dist hKne z
        rw [hKcpt.isClosed.closure_eq] at hyK
        have h1 : Metric.infDist z K ≤ Metric.infDist z₀ S.Ωᶜ / 2 :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.mem_cthickening_iff.mp hz)
        have h2 := (hmin hyK).trans (Metric.infDist_le_dist_of_mem hnot)
        rw [dist_comm] at hdy; linarith
      let K₁ := Metric.cthickening ρ K
      have hK₁_cpt : IsCompact K₁ :=
        Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
          hKcpt.isBounded.cthickening
      obtain ⟨r₁, hr₁, heq⟩ := S.interior_equicontinuous ccw hK₁_cpt hK_thick
        (div_pos hη (by norm_num : (0 : ℝ) < 3))
      obtain ⟨r₂A, hr₂A, hucA⟩ := Metric.uniformContinuousOn_iff.mp
        (hKcpt.uniformContinuousOn_of_continuous (hhA_cont.mono (hKΩ.trans subset_closure)))
        (η / 3) (by positivity)
      obtain ⟨r₂B, hr₂B, hucB⟩ := Metric.uniformContinuousOn_iff.mp
        (hKcpt.uniformContinuousOn_of_continuous (hhB_cont.mono (hKΩ.trans subset_closure)))
        (η / 3) (by positivity)
      obtain ⟨r₂C, hr₂C, hucC⟩ := Metric.uniformContinuousOn_iff.mp
        (hKcpt.uniformContinuousOn_of_continuous (hhC_cont.mono (hKΩ.trans subset_closure)))
        (η / 3) (by positivity)
      set r := min (min (r₁ / 2) ρ) (min r₂A (min r₂B r₂C))
      have hr : 0 < r := lt_min (lt_min (half_pos hr₁) hρ) (lt_min hr₂A (lt_min hr₂B hr₂C))
      obtain ⟨F, hF_sub, hF_cov⟩ := hKcpt.elim_nhds_subcover (fun z ↦ ball z r)
        (fun z _ ↦ Metric.ball_mem_nhds z hr)
      have hF_lim : ∀ᶠ n in atTop, ∀ z ∈ F,
          |S.obsHA ccw (δ (φ n)) (evalVert (δ (φ n)) z) - hA z| < η / 3 ∧
          |S.obsHB ccw (δ (φ n)) (evalVert (δ (φ n)) z) - hB z| < η / 3 ∧
          |S.obsHC ccw (δ (φ n)) (evalVert (δ (φ n)) z) - hC z| < η / 3 := by
        rw [Filter.eventually_all_finset]; intro z hzF
        have hzΩ : z ∈ S.Ω := hKΩ (hF_sub z hzF)
        filter_upwards [(Metric.tendsto_nhds.mp (hg_lim z hzΩ).1) (η / 3) (by positivity),
          (Metric.tendsto_nhds.mp (hg_lim z hzΩ).2.1) (η / 3) (by positivity),
          (Metric.tendsto_nhds.mp (hg_lim z hzΩ).2.2) (η / 3) (by positivity)] with n h1 h2 h3
        rw [hhA_Ω z hzΩ, hhB_Ω z hzΩ, hhC_Ω z hzΩ]
        exact ⟨by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2,
          by simpa [Real.dist_eq] using h3⟩
      have hev := hF_lim.and ((hδφ.eventually heq).and
        ((hδφ.eventually self_mem_nhdsWithin).and
          (hδφ.eventually (Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) :
            (0 : ℝ) < min (r₁ / 4) (ρ / 4))))))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun n hn v hvK ↦ ?_⟩
      obtain ⟨hFn, heqn, hδn, hδns⟩ := hN n hn
      obtain ⟨z, hzF, hdz⟩ := Set.mem_iUnion₂.mp (hF_cov hvK)
      have hdz' : dist ((δ (φ n) : ℂ) * hexEmbed v) z < r := hdz
      have hzK : z ∈ K := hF_sub z hzF
      have hδr1 : δ (φ n) < r₁ / 4 := lt_of_lt_of_le hδns.2 (min_le_left _ _)
      have hδρ : δ (φ n) < ρ / 4 := lt_of_lt_of_le hδns.2 (min_le_right _ _)
      have hr_r1 : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hv_K1 : (δ (φ n) : ℂ) * hexEmbed v ∈ K₁ :=
        Metric.mem_cthickening_of_dist_le _ _ _ _ hvK (by rw [dist_self]; exact hρ.le)
      have hev_K1 : (δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z) ∈ K₁ :=
        Metric.mem_cthickening_of_dist_le _ _ _ _ hzK
          ((dist_hexEmbed_evalVert_le hδn z).trans (by linarith))
      have hdv_ev : dist ((δ (φ n) : ℂ) * hexEmbed v)
          ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z)) < r₁ := by
        have ht := dist_triangle ((δ (φ n) : ℂ) * hexEmbed v) z
          ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z))
        rw [dist_comm z _] at ht; linarith [dist_hexEmbed_evalVert_le hδn z]
      obtain ⟨h1A, h1B, h1C⟩ := heqn (horient (φ n)) v (evalVert (δ (φ n)) z) hv_K1 hev_K1 hdv_ev
      obtain ⟨h2A, h2B, h2C⟩ := hFn z hzF
      have h3A : |hA ((δ (φ n) : ℂ) * hexEmbed v) - hA z| < η / 3 := by
        simpa [Real.dist_eq] using hucA _ hvK z hzK
          (lt_of_lt_of_le hdz' ((min_le_right _ _).trans (min_le_left _ _)))
      have h3B : |hB ((δ (φ n) : ℂ) * hexEmbed v) - hB z| < η / 3 := by
        simpa [Real.dist_eq] using hucB _ hvK z hzK
          (lt_of_lt_of_le hdz' ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
      have h3C : |hC ((δ (φ n) : ℂ) * hexEmbed v) - hC z| < η / 3 := by
        simpa [Real.dist_eq] using hucC _ hvK z hzK
          (lt_of_lt_of_le hdz' ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))
      have htri : ∀ {a b c d : ℝ},
          |a - b| < η / 3 → |b - c| < η / 3 → |d - c| < η / 3 → |a - d| < η :=
        fun {a b c d} h1 h2 h3 ↦ by
          rw [abs_sub_comm d c] at h3; linarith [abs_sub_le a b c, abs_sub_le a c d]
      exact ⟨htri h1A h2A h3A, htri h1B h2B h3B, htri h1C h2C h3C⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
      exact ⟨0, fun _ _ _ h ↦ h.elim⟩
  -- Step 7: Verify exact corner and side boundary values.
  have hfr_pt : ∀ {w : ℂ}, w ∈ frontier equilateralTriangle → S.φInv w ∈ frontier S.Ω :=
    fun hw ↦ S.φInv_mapsTo_frontier hw
  have hval_zero_of : ∀ {f h : ℂ → ℝ} {w : ℂ},
      w ∈ frontier equilateralTriangle →
      Tendsto f (𝓝[S.Ω] (S.φInv w)) (𝓝 (h (S.φInv w))) →
      (∀ z ∈ S.Ω, 0 ≤ f z) →
      (∀ η > 0, ∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.φInv w) < r' → f z ≤ η) →
      h (S.φInv w) = 0 := by
    intro f h w hw hlim hnn hsmall
    have hcl : S.φInv w ∈ closure S.Ω := (hfr_pt hw).1
    have hge : 0 ≤ h (S.φInv w) := hge_lim hcl hlim (eventually_nhdsWithin_of_forall hnn)
    have hle : h (S.φInv w) ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨r', hr', hsm⟩ := hsmall (h (S.φInv w) / 2) (half_pos hpos)
      have hev : ∀ᶠ z in 𝓝[S.Ω] (S.φInv w), f z ≤ h (S.φInv w) / 2 :=
        ((eventually_nhdsWithin_of_forall fun _ h ↦ h).and
          (Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr'))
            fun _ h ↦ h)).mono fun z hz ↦ hsm z hz.1 hz.2
      have := hle_lim hcl hlim hev; linarith
    exact le_antisymm hle hge
  have hval_one_of : ∀ {f h : ℂ → ℝ} {w : ℂ},
      w ∈ frontier equilateralTriangle →
      Tendsto f (𝓝[S.Ω] (S.φInv w)) (𝓝 (h (S.φInv w))) →
      (∀ z ∈ S.Ω, f z ≤ 1) →
      (∀ η > 0, ∃ r' > 0, ∀ z ∈ S.Ω, dist z (S.φInv w) < r' → 1 - f z ≤ η) →
      h (S.φInv w) = 1 := fun {f h w} hw hlim hle1 hsmall ↦ by
    have h1 := hval_zero_of (f := fun z ↦ 1 - f z) (h := fun z ↦ 1 - h z) hw
      (tendsto_const_nhds.sub hlim) (fun z hz ↦ by linarith [hle1 z hz]) hsmall
    linarith
  have hcorner0 : hA (S.φInv 0) = 0 ∧ hB (S.φInv 0) = 1 ∧ hC (S.φInv 0) = 0 := by
    have h0fr := zero_mem_frontier_equilateralTriangle
    exact ⟨hval_zero_of h0fr (hhA_fr _ (hfr_pt h0fr)) (fun z hz ↦ (hIcc_Ω z hz).1.1) fun η hη ↦
        let ⟨r, hr, h⟩ := hc0_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).1⟩,
      hval_one_of h0fr (hhB_fr _ (hfr_pt h0fr)) (fun z hz ↦ (hIcc_Ω z hz).2.1.2) fun η hη ↦
        let ⟨r, hr, h⟩ := hc0_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).2.1⟩,
      hval_zero_of h0fr (hhC_fr _ (hfr_pt h0fr)) (fun z hz ↦ (hIcc_Ω z hz).2.2.1) fun η hη ↦
        let ⟨r, hr, h⟩ := hc0_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).2.2⟩⟩
  have hcorner1 : hA (S.φInv (S.pt1Of ccw)) = 0 ∧ hB (S.φInv (S.pt1Of ccw)) = 0 ∧
      hC (S.φInv (S.pt1Of ccw)) = 1 := by
    have h1fr := S.pt1Of_mem_frontier ccw
    exact ⟨hval_zero_of h1fr (hhA_fr _ (hfr_pt h1fr)) (fun z hz ↦ (hIcc_Ω z hz).1.1) fun η hη ↦
        let ⟨r, hr, h⟩ := hc1_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).1⟩,
      hval_zero_of h1fr (hhB_fr _ (hfr_pt h1fr)) (fun z hz ↦ (hIcc_Ω z hz).2.1.1) fun η hη ↦
        let ⟨r, hr, h⟩ := hc1_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).2.1⟩,
      hval_one_of h1fr (hhC_fr _ (hfr_pt h1fr)) (fun z hz ↦ (hIcc_Ω z hz).2.2.2) fun η hη ↦
        let ⟨r, hr, h⟩ := hc1_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).2.2⟩⟩
  have hcorner2 : hA (S.φInv (S.pt2Of ccw)) = 1 ∧ hB (S.φInv (S.pt2Of ccw)) = 0 ∧
      hC (S.φInv (S.pt2Of ccw)) = 0 := by
    have h2fr := S.pt2Of_mem_frontier ccw
    exact ⟨hval_one_of h2fr (hhA_fr _ (hfr_pt h2fr)) (fun z hz ↦ (hIcc_Ω z hz).1.2) fun η hη ↦
        let ⟨r, hr, h⟩ := hc2_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).1⟩,
      hval_zero_of h2fr (hhB_fr _ (hfr_pt h2fr)) (fun z hz ↦ (hIcc_Ω z hz).2.1.1) fun η hη ↦
        let ⟨r, hr, h⟩ := hc2_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).2.1⟩,
      hval_zero_of h2fr (hhC_fr _ (hfr_pt h2fr)) (fun z hz ↦ (hIcc_Ω z hz).2.2.1) fun η hη ↦
        let ⟨r, hr, h⟩ := hc2_sm η hη; ⟨r, hr, fun z hz hd ↦ (h z hz hd).2.2⟩⟩
  refine ⟨φ, hA, hB, hC, hφ_mono, hhA_cont, hhB_cont, hhC_cont, hIcc_cl, hunif,
    ?_, ?_, ?_, hcorner0.2.1, hcorner1.2.2, hcorner2.1⟩
  · intro w hw
    by_cases h0 : w = 0
    · rw [h0]; exact hcorner0.1
    by_cases h1 : w = S.pt1Of ccw
    · rw [h1]; exact hcorner1.1
    have h2 : w ≠ S.pt2Of ccw := fun h ↦ S.pt2_notMem_sideAOf ccw (h ▸ hw)
    have hwfr := S.sideAOf_subset_frontier ccw hw
    refine hval_zero_of hwfr (hhA_fr _ (hfr_pt hwfr)) (fun z hz ↦ (hIcc_Ω z hz).1.1) fun η hη ↦ ?_
    obtain ⟨r', hr', _, hvan⟩ := S.boundary_open_side_estimates ccw hwfr h0 h1 h2 hη
    exact ⟨r', hr', fun z hz hd ↦ le_of_tendsto (hg_lim z hz).1
      ((hδφ.eventually (hvan z hz hd)).mono fun n h ↦ ((h (horient (φ n))).1 hw).le)⟩
  · intro w hw
    have h0 : w ≠ 0 := fun h ↦ S.pt0_notMem_sideBOf ccw (h ▸ hw)
    by_cases h1 : w = S.pt1Of ccw
    · rw [h1]; exact hcorner1.2.1
    by_cases h2 : w = S.pt2Of ccw
    · rw [h2]; exact hcorner2.2.1
    have hwfr := S.sideBOf_subset_frontier ccw hw
    refine hval_zero_of hwfr (hhB_fr _ (hfr_pt hwfr)) (fun z hz ↦ (hIcc_Ω z hz).2.1.1) fun η hη ↦ ?_
    obtain ⟨r', hr', _, hvan⟩ := S.boundary_open_side_estimates ccw hwfr h0 h1 h2 hη
    exact ⟨r', hr', fun z hz hd ↦ le_of_tendsto (hg_lim z hz).2.1
      ((hδφ.eventually (hvan z hz hd)).mono fun n h ↦ ((h (horient (φ n))).2.1 hw).le)⟩
  · intro w hw
    by_cases h0 : w = 0
    · rw [h0]; exact hcorner0.2.2
    have h1 : w ≠ S.pt1Of ccw := fun h ↦ S.pt1_notMem_sideCOf ccw (h ▸ hw)
    by_cases h2 : w = S.pt2Of ccw
    · rw [h2]; exact hcorner2.2.2
    have hwfr := S.sideCOf_subset_frontier ccw hw
    refine hval_zero_of hwfr (hhC_fr _ (hfr_pt hwfr)) (fun z hz ↦ (hIcc_Ω z hz).2.2.1) fun η hη ↦ ?_
    obtain ⟨r', hr', _, hvan⟩ := S.boundary_open_side_estimates ccw hwfr h0 h1 h2 hη
    exact ⟨r', hr', fun z hz hd ↦ le_of_tendsto (hg_lim z hz).2.2
      ((hδφ.eventually (hvan z hz hd)).mono fun n h ↦ ((h (horient (φ n))).2.2 hw).le)⟩

end CardyChart

end ProbabilityTheory
