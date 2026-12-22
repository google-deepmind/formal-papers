/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import PaperLib.Analysis.Normed.KreinRutman.Basic
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic

import PaperLib.Analysis.Normed.KreinRutman.Theorem
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Power-Compact Krein–Rutman Theory and Ideal-Irreducible Operators on Banach Lattices

Building on `PaperLib.Analysis.Normed.KreinRutman.Theorem`,
`PaperLib.Analysis.Normed.BanachLattice.OrderContinuity`,
`PaperLib.Algebra.VectorLattice.Band`, and
`TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic`, this module develops:

1. **Square compactness under the Dunford–Pettis property**: any composition `S.comp T` of a
   weakly compact operator `T` followed by a Dunford–Pettis operator `S` is norm-compact; on a
   space with `TauCeti.HasDunfordPettisProperty`, every weakly compact endomorphism has compact
   square `T ^ 2`.
2. **Spectral radius monotonicity and positive Neumann resolvent**: operator-norm and Gelfand
   spectral radius monotonicity `0 ≤ S ≤ T ⟹ gelfandRadius S ≤ gelfandRadius T`, the convergent
   Neumann inverse `ContinuousLinearMap.neumannInv T hr` for `gelfandRadius T < 1`, cone and
   positivity preservation, and `v = c + T v ↔ v = neumannInv T hr c`.
3. **Power-compact Krein–Rutman theorem on total cones**: primal and dual cone eigenvectors at
   `r = gelfandRadius T > 0` whenever `T` preserves a total cone `K` and `T ^ m` is compact
   (`m ≥ 1`).
4. **Ideal-irreducible operators and Collatz–Wielandt bounds**:
   `ContinuousLinearMap.IsIdealIrreducible` (stated on canonical `VectorLattice.IsOrderIdeal`),
   strict positivity of the principal dual eigenvector on `K \ {0}` (Meyer-Nieberg), the
   Collatz–Wielandt superharmonic bound `p + T v ≤ v ⟹ gelfandRadius T < 1` (plus weakly compact
   Dunford–Pettis corollaries), and ideal-irreducibility on `Fin 1 → ℝ`.
5. **Order intervals under order-continuous norm**: ambient/subtype `IsLUB` equivalence on
   `Set.Icc a b`, norm convergence and `IsLUB` existence for upward-directed sets, chains, and
   monotone sequences in `Set.Icc a b`, converse norm convergence from subtype `IsLUB`, and
   preservation of sequential suprema by norm-continuous monotone maps on `Set.Icc a b`.

## Main declarations

* Dunford–Pettis square compactness:
  `ContinuousLinearMap.IsDunfordPettis.isCompactOperator_comp_of_isWeaklyCompact`,
  `ContinuousLinearMap.IsWeaklyCompact.isCompactOperator_comp`,
  `ContinuousLinearMap.IsWeaklyCompact.isCompactOperator_comp_self`,
  `ContinuousLinearMap.IsWeaklyCompact.isCompactOperator_sq`.
* Spectral radius monotonicity and positive Neumann resolvent:
  `ContinuousLinearMap.norm_le_of_nonneg_le`, `ContinuousLinearMap.norm_pow_le_of_nonneg_le`,
  `ContinuousLinearMap.gelfandRadius_le_of_nonneg_le`,
  `ContinuousLinearMap.summable_pow_of_gelfandRadius_lt_one`, `ContinuousLinearMap.neumannInv`,
  `ContinuousLinearMap.neumannInv_def`, `ContinuousLinearMap.hasSum_pow_neumannInv`,
  `ContinuousLinearMap.one_sub_mul_neumannInv`, `ContinuousLinearMap.neumannInv_mul_one_sub`,
  `ContinuousLinearMap.one_sub_comp_neumannInv`, `ContinuousLinearMap.neumannInv_comp_one_sub`,
  `ContinuousLinearMap.mapsTo_neumannInv`, `ContinuousLinearMap.neumannInv_nonneg`,
  `ContinuousLinearMap.affine_fixedPoint_iff_eq_neumannInv`.
* Power-compact Krein–Rutman theorem:
  `ContinuousLinearMap.exists_mem_cone_eigenvector_of_isCompactOperator_pow`,
  `ContinuousLinearMap.exists_mem_dualCone_eigenvector_of_isCompactOperator_pow`,
  `ContinuousLinearMap.kreinRutman_totalCone_of_isCompactOperator_pow`.
* Ideal-irreducible operators and Collatz–Wielandt bounds:
  `ContinuousLinearMap.IsIdealIrreducible`, `ContinuousLinearMap.isIdealIrreducible_def`,
  `ContinuousLinearMap.isIdealIrreducible_iff`,
  `ContinuousLinearMap.exists_strictPos_dual_eigenvector_of_isIdealIrreducible`,
  `ContinuousLinearMap.gelfandRadius_lt_one_of_le_sub_pos`,
  `ContinuousLinearMap.gelfandRadius_lt_one_of_eq_add_pos`,
  `ContinuousLinearMap.gelfandRadius_lt_one_of_le_sub_pos_of_isWeaklyCompact`,
  `ContinuousLinearMap.gelfandRadius_lt_one_of_eq_add_pos_of_isWeaklyCompact`,
  `ContinuousLinearMap.isIdealIrreducible_fin_one`.
* Order intervals under order-continuous norm:
  `BanachLattice.isLUB_Icc_iff`, `BanachLattice.exists_isLUB_mem_Icc_and_tendsto_of_directedOn`,
  `BanachLattice.exists_isLUB_mem_Icc_and_tendsto_of_isChain`,
  `BanachLattice.exists_isLUB_Icc_and_tendsto_of_isChain`,
  `BanachLattice.exists_isLUB_mem_Icc_and_tendsto_of_monotone`,
  `BanachLattice.exists_isLUB_Icc_and_tendsto_of_monotone`,
  `BanachLattice.tendsto_of_monotone_of_isLUB_Icc`,
  `BanachLattice.tendsto_and_isLUB_Icc_map_of_continuousOn_monotoneOn`,
  `BanachLattice.tendsto_and_isLUB_Icc_map_of_continuous_monotone`.
-/

public section

open Filter Metric Set Topology

/-! ### Part 1: Square compactness of weakly compact operators under the Dunford–Pettis property -/

namespace ContinuousLinearMap

section DunfordPettisSquareCompact

/-- Composing a weakly compact operator `T : D →L[𝕜] E` with a Dunford–Pettis operator
`S : E →L[𝕜] F` produces a norm-compact operator `S.comp T`. -/
theorem IsDunfordPettis.isCompactOperator_comp_of_isWeaklyCompact {𝕜 D E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {S : E →L[𝕜] F} (hS : S.IsDunfordPettis) {T : D →L[𝕜] E} (hT : T.IsWeaklyCompact) :
    IsCompactOperator (S.comp T) := by
  let K : Set E := (toWeakSpace 𝕜 E) ⁻¹' closure (toWeakSpace 𝕜 E '' (T '' closedBall 0 1))
  have hK_eq : toWeakSpace 𝕜 E '' K = closure (toWeakSpace 𝕜 E '' (T '' closedBall 0 1)) :=
    image_preimage_eq _ (toWeakSpace 𝕜 E).surjective
  have hSK_cpt : IsCompact (S '' K) :=
    (isDunfordPettis_iff_forall_isCompact_image.mp hS) K (hK_eq ▸ isWeaklyCompact_def.mp hT)
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact (S.comp T)).mpr
    ⟨closedBall 0 1, closedBall_mem_nhds 0 zero_lt_one, S '' K, hSK_cpt, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨T x, mem_preimage.mpr (subset_closure (mem_image_of_mem (toWeakSpace 𝕜 E)
    (mem_image_of_mem T hx))), rfl⟩

/-- If `E` has the Dunford–Pettis property, the composition `S.comp T` of two weakly compact
operators `T : D →L[𝕜] E` and `S : E →L[𝕜] F` factoring through `E` is norm-compact. -/
theorem IsWeaklyCompact.isCompactOperator_comp {𝕜 D E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (hDP : TauCeti.HasDunfordPettisProperty 𝕜 E)
    {S : E →L[𝕜] F} (hS : S.IsWeaklyCompact) {T : D →L[𝕜] E} (hT : T.IsWeaklyCompact) :
    IsCompactOperator (S.comp T) :=
  (hDP.isDunfordPettis hS).isCompactOperator_comp_of_isWeaklyCompact hT

/-- On a normed space `E` with the Dunford–Pettis property, the self-composition `T.comp T` of
every weakly compact endomorphism `T : E →L[𝕜] E` is norm-compact. -/
theorem IsWeaklyCompact.isCompactOperator_comp_self {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hDP : TauCeti.HasDunfordPettisProperty 𝕜 E) {T : E →L[𝕜] E} (hT : T.IsWeaklyCompact) :
    IsCompactOperator (T.comp T) :=
  hT.isCompactOperator_comp hDP hT

/-- On a normed space `E` with the Dunford–Pettis property, the square `T ^ 2` of every weakly
compact endomorphism `T : E →L[𝕜] E` is norm-compact. -/
theorem IsWeaklyCompact.isCompactOperator_sq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hDP : TauCeti.HasDunfordPettisProperty 𝕜 E) {T : E →L[𝕜] E} (hT : T.IsWeaklyCompact) :
    IsCompactOperator ((T ^ 2 : E →L[𝕜] E)) := by
  rw [sq, mul_def]; exact hT.isCompactOperator_comp_self hDP

end DunfordPettisSquareCompact

/-! ### Part 2: Spectral radius monotonicity and positive Neumann resolvent -/

section SpectralRadiusMonotonicity

/-- On normed lattices, if `0 ≤ S x ≤ T x` for all `0 ≤ x`, then `‖S‖ ≤ ‖T‖`. -/
theorem norm_le_of_nonneg_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : ∀ x : E, 0 ≤ x → 0 ≤ S x) (hST : ∀ x : E, 0 ≤ x → S x ≤ T x) :
    ‖S‖ ≤ ‖T‖ := by
  have hmono : Monotone S := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hS (b - a) hab
  refine S.opNorm_le_bound (norm_nonneg T) fun x ↦ ?_
  have habs_S : |S x| ≤ S |x| :=
    sup_le (hmono (le_abs_self x)) (map_neg S x ▸ hmono (neg_le_abs x))
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hab : |S x| ≤ |T (|x|)| :=
    (habs_S.trans (hST |x| hx0)).trans_eq (abs_of_nonneg ((hS |x| hx0).trans (hST |x| hx0))).symm
  exact (HasSolidNorm.solid hab).trans ((T.le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm]))

private lemma pow_nonneg_and_le_of_nonneg_le {E : Type*}
    [AddCommGroup E] [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [TopologicalSpace E]
    {S T : E →L[ℝ] E} (hS : ∀ x : E, 0 ≤ x → 0 ≤ S x) (hST : ∀ x : E, 0 ≤ x → S x ≤ T x) :
    ∀ n : ℕ, (∀ x : E, 0 ≤ x → 0 ≤ (S ^ n) x) ∧ (∀ x : E, 0 ≤ x → (S ^ n) x ≤ (T ^ n) x) := by
  have hT_mono : Monotone T := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢
    simpa only [map_sub] using (hS (b - a) hab).trans (hST (b - a) hab)
  intro n; induction n with
  | zero => exact ⟨fun _ hx ↦ hx, fun _ _ ↦ le_rfl⟩
  | succ n ih =>
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> rw [pow_succ', mul_apply_eq_comp]
    · exact hS _ (ih.1 x hx)
    · rw [pow_succ', mul_apply_eq_comp]
      exact (hST _ (ih.1 x hx)).trans (hT_mono (ih.2 x hx))

/-- On a normed lattice, if `0 ≤ S x ≤ T x` for all `0 ≤ x`, then `‖S ^ n‖ ≤ ‖T ^ n‖` for all `n`.
-/
theorem norm_pow_le_of_nonneg_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {S T : E →L[ℝ] E} (hS : ∀ x : E, 0 ≤ x → 0 ≤ S x) (hST : ∀ x : E, 0 ≤ x → S x ≤ T x)
    (n : ℕ) : ‖S ^ n‖ ≤ ‖T ^ n‖ :=
  norm_le_of_nonneg_le (pow_nonneg_and_le_of_nonneg_le hS hST n).1
    (pow_nonneg_and_le_of_nonneg_le hS hST n).2

/-- **Monotonicity of the Gelfand spectral radius on normed lattices**: if `0 ≤ S x ≤ T x` for all
`0 ≤ x`, then `gelfandRadius S ≤ gelfandRadius T`. -/
theorem gelfandRadius_le_of_nonneg_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {S T : E →L[ℝ] E} (hS : ∀ x : E, 0 ≤ x → 0 ≤ S x) (hST : ∀ x : E, 0 ≤ x → S x ≤ T x) :
    gelfandRadius S ≤ gelfandRadius T :=
  gelfandRadius_le_of_norm_pow_le 1 fun n ↦ by simpa using norm_pow_le_of_nonneg_le hS hST n

end SpectralRadiusMonotonicity

section NeumannInv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_geom_bound_of_gelfandRadius_lt_one {T : E →L[ℝ] E}
    (hr : gelfandRadius T < 1) :
    ∃ (C ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C * ρ ^ n := by
  set ρ : ℝ := (gelfandRadius T + 1) / 2 with hρ
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T (show gelfandRadius T < ρ by
    linarith [hρ])
  exact ⟨C, ρ, by linarith [hρ, gelfandRadius_nonneg T], by linarith [hρ], hC⟩

private lemma tendsto_pow_zero_of_gelfandRadius_lt_one {T : E →L[ℝ] E} (hr : gelfandRadius T < 1) :
    Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 0) := by
  obtain ⟨C, ρ, hρ0, hρ1, hCpow⟩ := exists_geom_bound_of_gelfandRadius_lt_one hr
  exact squeeze_zero_norm hCpow <| by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C

variable [CompleteSpace E]

/-- On a real Banach space `E`, if `gelfandRadius T < 1`, then `∑ n, T ^ n` is summable. -/
theorem summable_pow_of_gelfandRadius_lt_one {T : E →L[ℝ] E} (hr : gelfandRadius T < 1) :
    Summable (fun n : ℕ ↦ T ^ n) := by
  obtain ⟨C, ρ, hρ0, hρ1, hCpow⟩ := exists_geom_bound_of_gelfandRadius_lt_one hr
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C) hCpow

/-- The Neumann inverse `(1 - T)⁻¹ = ∑' n : ℕ, T ^ n` for `gelfandRadius T < 1`. -/
@[expose]
noncomputable def neumannInv (T : E →L[ℝ] E) (hr : gelfandRadius T < 1) : E →L[ℝ] E :=
  (summable_pow_of_gelfandRadius_lt_one hr).choose

/-- `HasSum` specification for `ContinuousLinearMap.neumannInv`. -/
theorem hasSum_pow_neumannInv (T : E →L[ℝ] E) (hr : gelfandRadius T < 1) :
    HasSum (fun n : ℕ ↦ T ^ n) (neumannInv T hr) :=
  (summable_pow_of_gelfandRadius_lt_one hr).choose_spec

/-- Series representation `neumannInv T hr = ∑' n : ℕ, T ^ n`. -/
theorem neumannInv_def (T : E →L[ℝ] E) (hr : gelfandRadius T < 1) :
    neumannInv T hr = ∑' n : ℕ, T ^ n :=
  (hasSum_pow_neumannInv T hr).tsum_eq.symm

/-- Right-inverse identity `(1 - T) * neumannInv T hr = 1`. -/
@[simp]
theorem one_sub_mul_neumannInv (T : E →L[ℝ] E) (hr : gelfandRadius T < 1) :
    (1 - T) * neumannInv T hr = 1 := by
  have h1T : Tendsto (fun n : ℕ ↦ (1 : E →L[ℝ] E) - T ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_zero_of_gelfandRadius_lt_one hr)
  exact tendsto_nhds_unique ((hasSum_pow_neumannInv T hr).mul_left (1 - T)).tendsto_sum_nat <|
    h1T.congr fun n ↦ by rw [← Finset.mul_sum]; simpa [neg_sub] using (mul_neg_geom_sum T n).symm

/-- Left-inverse identity `neumannInv T hr * (1 - T) = 1`. -/
@[simp]
theorem neumannInv_mul_one_sub (T : E →L[ℝ] E) (hr : gelfandRadius T < 1) :
    neumannInv T hr * (1 - T) = 1 := by
  have h1T : Tendsto (fun n : ℕ ↦ (1 : E →L[ℝ] E) - T ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_zero_of_gelfandRadius_lt_one hr)
  exact tendsto_nhds_unique ((hasSum_pow_neumannInv T hr).mul_right (1 - T)).tendsto_sum_nat <|
    h1T.congr fun n ↦ by rw [← Finset.sum_mul]; simpa [neg_sub] using (geom_sum_mul_neg T n).symm

/-- Composition right-inverse identity `(1 - T).comp (neumannInv T hr) = 1`. -/
theorem one_sub_comp_neumannInv (T : E →L[ℝ] E) (hr : gelfandRadius T < 1) :
    (1 - T).comp (neumannInv T hr) = 1 := one_sub_mul_neumannInv T hr

/-- Composition left-inverse identity `(neumannInv T hr).comp (1 - T) = 1`. -/
theorem neumannInv_comp_one_sub (T : E →L[ℝ] E) (hr : gelfandRadius T < 1) :
    (neumannInv T hr).comp (1 - T) = 1 := neumannInv_mul_one_sub T hr

/-- If `K ⊆ E` is closed, contains `0`, is closed under addition, and is preserved by `T`, then
`neumannInv T hr` preserves `K`. -/
theorem mapsTo_neumannInv {K : Set E} (hK_closed : IsClosed K) (h0 : (0 : E) ∈ K)
    (hadd : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K) {T : E →L[ℝ] E} (hpos : MapsTo T K K)
    (hr : gelfandRadius T < 1) : MapsTo (neumannInv T hr) K K := by
  intro y hyK
  have hpow : ∀ k : ℕ, (T ^ k) y ∈ K := fun k ↦ by
    induction k with
    | zero => simpa using hyK
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hpos ih
  have heval : Continuous (fun L : E →L[ℝ] E ↦ L y) := (ContinuousLinearMap.apply ℝ E y).continuous
  have hsum_y : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (T ^ k) y) atTop
      (𝓝 (neumannInv T hr y)) :=
    ((heval.tendsto _).comp (hasSum_pow_neumannInv T hr).tendsto_sum_nat).congr fun n ↦ by simp
  refine hK_closed.mem_of_tendsto hsum_y (Eventually.of_forall fun n ↦ ?_)
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [Finset.sum_range_succ]; exact hadd ih (hpow n)

/-- Affine fixed-point uniqueness: when `gelfandRadius T < 1`,
`v = c + T v ↔ v = neumannInv T hr c`. -/
theorem affine_fixedPoint_iff_eq_neumannInv {T : E →L[ℝ] E} (hr : gelfandRadius T < 1) (c v : E) :
    v = c + T v ↔ v = neumannInv T hr c := by
  constructor
  · intro hv
    have hsub : (1 - T) v = c := by rw [sub_apply, one_apply_eq_self]; exact sub_eq_of_eq_add hv
    calc v = ((neumannInv T hr).comp (1 - T)) v := by rw [neumannInv_comp_one_sub]; rfl
      _ = neumannInv T hr c := by rw [comp_apply, hsub]
  · rintro rfl
    have hsub : neumannInv T hr c - T (neumannInv T hr c) = c := by
      calc (1 - T) (neumannInv T hr c) = ((1 - T).comp (neumannInv T hr)) c := rfl
        _ = c := by rw [one_sub_comp_neumannInv]; rfl
    exact eq_add_of_sub_eq hsub

end NeumannInv

section NeumannInvNonneg

/-- Positivity of `neumannInv` on a real Banach lattice for positive `T` with `gelfandRadius T < 1`.
-/
theorem neumannInv_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {T : E →L[ℝ] E} (hpos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hr : gelfandRadius T < 1)
    {y : E} (hy : 0 ≤ y) : 0 ≤ neumannInv T hr y :=
  mapsTo_neumannInv (K := {z : E | 0 ≤ z}) isClosed_Ici le_rfl (fun _ _ ↦ add_nonneg) hpos hr hy

end NeumannInvNonneg

/-! ### Part 3: Power-compact Krein–Rutman theorem on total cones -/

section PowerCompactKreinRutman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mapsTo_pow_cone {K : Set E} {T : E →L[ℝ] E} (hpos : MapsTo T K K) (k : ℕ) :
    MapsTo (T ^ k) K K := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih => intro x hx; rw [pow_succ', mul_apply_eq_comp]; exact hpos (ih hx)

private lemma precomp_pow_eq {T : E →L[ℝ] E} (k : ℕ) :
    (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) ^ k =
      ContinuousLinearMap.precomp ℝ (T ^ k) := by
  induction k with
  | zero => ext φ x; simp
  | succ k ih => ext φ x; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]; rfl

private lemma geom_factor_pow_sub {A : Type*} [Ring A] [Algebra ℝ A] (L : A) (c : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range m, c ^ (m - 1 - k) • L ^ k) * (c • (1 : A) - L) =
      c ^ m • (1 : A) - L ^ m := by
  set d : ℕ := m - 1
  have hd : m = d + 1 := (Nat.sub_add_cancel hm).symm
  rw [hd]
  have h1 : (∑ k ∈ Finset.range (d + 1), c ^ (d - k) • L ^ k) * (c • (1 : A) - L) =
      (∑ k ∈ Finset.range (d + 1), c ^ (d - k + 1) • L ^ k) -
        ∑ k ∈ Finset.range (d + 1), c ^ (d - k) • L ^ (k + 1) := by
    rw [mul_sub, Finset.sum_mul, Finset.sum_mul]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, ← pow_succ]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_assoc, ← pow_succ]
  rw [h1, Finset.sum_range_succ', Finset.sum_range_succ]
  have hmid : ∑ k ∈ Finset.range d, c ^ (d - (k + 1) + 1) • L ^ (k + 1) =
      ∑ k ∈ Finset.range d, c ^ (d - k) • L ^ (k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have : k < d := Finset.mem_range.mp hk
      rw [show d - (k + 1) + 1 = d - k by omega]
  rw [hmid, Nat.sub_zero, pow_zero, Nat.sub_self, pow_zero, one_smul]; abel

variable [CompleteSpace E]

private lemma exists_positive_resolvent_cone {K : Set E} (hK : IsProperConvexCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {lam : ℝ} (hlam : gelfandRadius T < lam) :
    ∃ R : E →L[ℝ] E, R * (lam • (1 : E →L[ℝ] E) - T) = 1 ∧
      (lam • (1 : E →L[ℝ] E) - T) * R = 1 ∧ MapsTo R K K := by
  have hlam_pos : 0 < lam := (gelfandRadius_nonneg T).trans_lt hlam
  let S : E →L[ℝ] E := lam⁻¹ • T
  have hS_gr : gelfandRadius S < 1 := by
    rw [gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
    exact (inv_mul_lt_iff₀ hlam_pos).mpr (by simpa using hlam)
  have hlam_sub : lam • (1 : E →L[ℝ] E) - T = lam • (1 - S) := by
    simp only [S, smul_sub, smul_inv_smul₀ hlam_pos.ne']
  refine ⟨lam⁻¹ • neumannInv S hS_gr, ?_, ?_, fun x hxK ↦ ?_⟩
  · rw [hlam_sub, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hlam_pos.ne',
      one_smul, neumannInv_mul_one_sub]
  · rw [hlam_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hlam_pos.ne',
      one_smul, one_sub_mul_neumannInv]
  · have hSpos : MapsTo S K K := fun _ hw ↦ hK.smul_mem (inv_nonneg.mpr hlam_pos.le) (hpos hw)
    exact hK.smul_mem (inv_nonneg.mpr hlam_pos.le)
      (mapsTo_neumannInv hK.isClosed hK.zero_mem (fun _ _ ↦ hK.add_mem) hSpos hS_gr hxK)

/-- **Power-compact Krein–Rutman theorem (primal eigenvector)**: if `K` is a total cone in a real
Banach space `E`, `T : E →L[ℝ] E` preserves `K`, `T ^ m` is compact for some `m ≥ 1`, and
`r = gelfandRadius T > 0`, then `T` admits a nonzero eigenvector `u ∈ K` with `T u = r • u`. -/
theorem exists_mem_cone_eigenvector_of_isCompactOperator_pow {K : Set E} (hK : IsTotalCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {m : ℕ} (hm : 1 ≤ m)
    (hcomp : IsCompactOperator (T ^ m)) (hr : 0 < gelfandRadius T) :
    ∃ u ∈ K, u ≠ 0 ∧ T u = gelfandRadius T • u := by
  set r : ℝ := gelfandRadius T
  have hgr_pow : gelfandRadius (T ^ m) = r ^ m := gelfandRadius_pow_of_ne_zero T (by omega)
  obtain ⟨u₀, hu₀K, hu₀_ne, hTmu₀⟩ := exists_mem_cone_eigenvector_gelfandRadius hK hcomp
    (mapsTo_pow_cone hpos m) (hgr_pow.symm ▸ pow_pos hr m)
  rw [hgr_pow] at hTmu₀
  set d : ℕ := m - 1
  have hd : m = d + 1 := (Nat.sub_add_cancel hm).symm
  let u : E := ∑ j ∈ Finset.range m, r ^ (m - 1 - j) • (T ^ j) u₀
  have htermK : ∀ j : ℕ, (T ^ j) u₀ ∈ K := fun j ↦ mapsTo_pow_cone hpos j hu₀K
  have hsumK : ∀ (n : ℕ) (f : ℕ → E), (∀ j < n, f j ∈ K) → (∑ j ∈ Finset.range n, f j) ∈ K :=
    fun n f hf ↦ by
      induction n with
      | zero => simpa using hK.1.zero_mem
      | succ n ih =>
        rw [Finset.sum_range_succ]
        exact hK.1.add_mem (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)) (hf n (Nat.lt_succ_self n))
  have huK : u ∈ K := hsumK m _ fun j _ ↦ hK.1.smul_mem (pow_nonneg hr.le _) (htermK j)
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hsplit : u = (∑ j ∈ Finset.range d, r ^ (d - (j + 1)) • (T ^ (j + 1)) u₀) +
        r ^ d • u₀ := by
      dsimp only [u]; rw [hd]
      simpa [d] using Finset.sum_range_succ' (fun j ↦ r ^ (d - j) • (T ^ j) u₀) d
    have hwK : (∑ j ∈ Finset.range d, r ^ (d - (j + 1)) • (T ^ (j + 1)) u₀) ∈ K :=
      hsumK d _ fun j _ ↦ hK.1.smul_mem (pow_nonneg hr.le _) (htermK (j + 1))
    have hneg : -(r ^ d • u₀) ∈ K := (eq_neg_of_add_eq_zero_left (hsplit ▸ hu0)).symm ▸ hwK
    have h0eq : r ^ d • u₀ = 0 :=
      hK.1.eq_zero_of_neg_mem (hK.1.smul_mem (pow_nonneg hr.le d) hu₀K) hneg
    exact hu₀_ne ((smul_eq_zero.mp h0eq).resolve_left (pow_ne_zero d hr.ne'))
  have hTu : T u = r • u := by
    dsimp only [u]; rw [hd, map_sum]
    have hT_step : ∑ x ∈ Finset.range (d + 1), T (r ^ (d + 1 - 1 - x) • (T ^ x) u₀) =
        ∑ j ∈ Finset.range (d + 1), r ^ (d - j) • (T ^ (j + 1)) u₀ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.add_sub_cancel, map_smul, pow_succ', mul_apply_eq_comp]
    rw [hT_step, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, ← hd, hTmu₀, hd,
      Finset.smul_sum, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_apply_eq_self, smul_smul,
      ← pow_succ']
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have : j < d := Finset.mem_range.mp hj
    rw [show d - j = d - (j + 1) + 1 by omega]
  exact ⟨u, huK, hu_ne, hTu⟩

/-- **Power-compact Krein–Rutman theorem (dual eigenvector)**: if `K` is a total cone in a real
Banach space `E`, `T : E →L[ℝ] E` preserves `K`, `T ^ m` is compact for some `m ≥ 1`, and
`r = gelfandRadius T > 0`, then `precomp ℝ T` admits a nonzero eigenvector `φ ∈ dualCone K` with
`precomp ℝ T φ = r • φ`. -/
theorem exists_mem_dualCone_eigenvector_of_isCompactOperator_pow {K : Set E} (hK : IsTotalCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {m : ℕ} (hm : 1 ≤ m)
    (hcomp : IsCompactOperator (T ^ m)) (hr : 0 < gelfandRadius T) :
    ∃ φ ∈ dualCone K, φ ≠ 0 ∧ ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ := by
  set r : ℝ := gelfandRadius T
  let T' : StrongDual ℝ E →L[ℝ] StrongDual ℝ E := ContinuousLinearMap.precomp ℝ T
  have hT'm_cpt : IsCompactOperator (T' ^ m) := precomp_pow_eq (T := T) m ▸ hcomp.precomp
  obtain ⟨u, huK, hu0, hTu⟩ :=
    exists_mem_cone_eigenvector_of_isCompactOperator_pow hK hpos hm hcomp hr
  change T u = r • u at hTu
  obtain ⟨ψ₀, hψ₀K, hψ₀u⟩ := hK.1.exists_dualCone_apply_pos huK hu0
  let lam : ℕ → ℝ := fun n ↦ r + 1 / ((n : ℝ) + 1)
  have hlam_gt : ∀ n : ℕ, r < lam n := fun n ↦ by
    dsimp only [lam]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hlam_le : ∀ n : ℕ, lam n ≤ r + 1 := fun n ↦ by
    dsimp only [lam]
    linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
      (by positivity)]
  choose R hR_left _ hR_pos using fun n : ℕ ↦ exists_positive_resolvent_cone hK.1 hpos (hlam_gt n)
  have hRu : ∀ n : ℕ, R n u = ((n : ℝ) + 1) • u := fun n ↦ by
    have h1 : (lam n • (1 : E →L[ℝ] E) - T) u = (1 / ((n : ℝ) + 1)) • u := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, hTu, ← sub_smul, lam,
        add_sub_cancel_left]
    have h2 : R n ((lam n • (1 : E →L[ℝ] E) - T) u) = u := by
      simpa [mul_apply_eq_comp] using congrArg (fun L : E →L[ℝ] E ↦ L u) (hR_left n)
    rw [h1, map_smul] at h2
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc R n u = ((n : ℝ) + 1) • ((1 / ((n : ℝ) + 1)) • R n u) := by
          rw [smul_smul, one_div, mul_inv_cancel₀ hpos_n.ne', one_smul]
      _ = ((n : ℝ) + 1) • u := by rw [h2]
  let η : ℕ → StrongDual ℝ E := fun n ↦ ContinuousLinearMap.precomp ℝ (R n) ψ₀
  have hηK : ∀ n : ℕ, η n ∈ dualCone K := fun n ↦ mapsTo_precomp_dualCone (hR_pos n) hψ₀K
  have hη_lower : ∀ n : ℕ, ((n : ℝ) + 1) * (ψ₀ u / ‖u‖) ≤ ‖η n‖ := fun n ↦ by
    have hval : η n u = ((n : ℝ) + 1) * ψ₀ u := by
      change ψ₀ (R n u) = _; rw [hRu n, map_smul, smul_eq_mul]
    rw [mul_div_assoc', div_le_iff₀ (norm_pos_iff.mpr hu0)]
    calc ((n : ℝ) + 1) * ψ₀ u = ‖η n u‖ := by
          rw [hval, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ ‖η n‖ * ‖u‖ := (η n).le_opNorm u
  have hη_pos : ∀ n : ℕ, 0 < ‖η n‖ := fun n ↦
    lt_of_lt_of_le (by positivity : 0 < ((n : ℝ) + 1) * (ψ₀ u / ‖u‖)) (hη_lower n)
  let φ : ℕ → StrongDual ℝ E := fun n ↦ ‖η n‖⁻¹ • η n
  have hφK : ∀ n : ℕ, φ n ∈ dualCone K := fun n ↦
    smul_mem_dualCone (inv_nonneg.mpr (norm_nonneg _)) (hηK n)
  have hφ_norm : ∀ n : ℕ, ‖φ n‖ = 1 := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hη_pos n)),
      inv_mul_cancel₀ (hη_pos n).ne']
  have hpre_eq : ∀ n : ℕ,
      (lam n • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - T') (φ n) = ‖η n‖⁻¹ • ψ₀ := fun n ↦ by
    ext z
    have hrew : R n (lam n • z - T z) = z := by
      simpa [mul_apply_eq_comp] using congrArg (fun L : E →L[ℝ] E ↦ L z) (hR_left n)
    have h1 : lam n * η n z - (T' (η n)) z = ψ₀ z := by
      change lam n * ψ₀ (R n z) - ψ₀ (R n (T z)) = ψ₀ z
      rw [← smul_eq_mul, ← map_smul, ← map_smul, ← map_sub, ← map_sub, hrew]
    change lam n * (‖η n‖⁻¹ * η n z) - (T' (‖η n‖⁻¹ • η n)) z = ‖η n‖⁻¹ * ψ₀ z
    rw [map_smul, smul_apply, smul_eq_mul]; linear_combination ‖η n‖⁻¹ * h1
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ‖η n‖⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| tendsto_atTop_mono hη_lower <|
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (div_pos hψ₀u (norm_pos_iff.mpr hu0))
  have hres1_lim : Tendsto
      (fun n ↦ (lam n • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - T') (φ n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖η n‖⁻¹ • ψ₀) atTop (𝓝 0) := by
      simpa using hinv_tendsto.smul_const ψ₀
    exact h0.congr fun n ↦ (hpre_eq n).symm
  let P : ℕ → StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
    fun n ↦ ∑ k ∈ Finset.range m, lam n ^ (m - 1 - k) • T' ^ k
  let M : ℝ := ∑ k ∈ Finset.range m, (r + 1) ^ (m - 1 - k) * ‖T' ^ k‖
  have hP_norm : ∀ n : ℕ, ‖P n‖ ≤ M := fun n ↦
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
      have hpos_lam : 0 ≤ lam n := hr.le.trans (hlam_gt n).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hpos_lam _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos_lam (hlam_le n) _) (norm_nonneg _)
  have hresm_lim : Tendsto (fun n ↦ lam n ^ m • φ n - (T' ^ m) (φ n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun n ↦ M * ‖(lam n • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - T') (φ n)‖)
      (fun n ↦ ?_) (by simpa using hres1_lim.norm.const_mul M)
    have hfac := congrArg (fun L : StrongDual ℝ E →L[ℝ] StrongDual ℝ E ↦ L (φ n))
      (geom_factor_pow_sub T' (lam n) hm)
    change ‖(lam n ^ m • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - T' ^ m) (φ n)‖ ≤ _
    rw [← hfac, mul_apply_eq_comp]
    exact ((P n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hP_norm n) (norm_nonneg _))
  obtain ⟨ω, ψ, hψ, hT'm_lim⟩ :=
    hT'm_cpt.exists_subseq_tendsto (R := 1) (u := φ) (fun n ↦ (hφ_norm n).le)
  have hT'm_lim' : Tendsto (fun n ↦ (T' ^ m) (φ (ψ n))) atTop (𝓝 ω) := hT'm_lim
  have hlam_lim : Tendsto (fun n ↦ lam (ψ n)) atTop (𝓝 r) := by
    simpa [lam] using (tendsto_const_nhds (x := r)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
  have hlam_pow_φ_lim : Tendsto (fun n ↦ lam (ψ n) ^ m • φ (ψ n)) atTop (𝓝 ω) := by
    simpa using (hresm_lim.comp hψ.tendsto_atTop).add hT'm_lim'
  let φ₀ : StrongDual ℝ E := (r ^ m)⁻¹ • ω
  have hφ_lim : Tendsto (fun n ↦ φ (ψ n)) atTop (𝓝 φ₀) := by
    refine (((hlam_lim.pow m).inv₀ (pow_ne_zero m hr.ne')).smul hlam_pow_φ_lim).congr fun n ↦ ?_
    rw [inv_smul_smul₀ (pow_ne_zero m (hr.trans (hlam_gt (ψ n))).ne')]
  have hφ₀K : φ₀ ∈ dualCone K :=
    (isClosed_dualCone K).mem_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ hφK (ψ n))
  have hφ₀_norm : ‖φ₀‖ = 1 :=
    tendsto_nhds_unique hφ_lim.norm (tendsto_const_nhds.congr fun n ↦ (hφ_norm (ψ n)).symm)
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hφ₀_norm; exact zero_ne_one hφ₀_norm
  have hT'φ₀ : T' φ₀ = r • φ₀ :=
    (sub_eq_zero.mp <| tendsto_nhds_unique
      ((hlam_lim.smul hφ_lim).sub ((T'.continuous.tendsto φ₀).comp hφ_lim))
      (hres1_lim.comp hψ.tendsto_atTop)).symm
  exact ⟨φ₀, hφ₀K, hφ₀_ne, hT'φ₀⟩

/-- **Power-compact Krein–Rutman theorem (total-cone version)**: if `K` is a total cone in a real
Banach space `E` and `T : E →L[ℝ] E` preserves `K` with `IsCompactOperator (T ^ m)` (`m ≥ 1`) and
`r = gelfandRadius T > 0`, then both `T` and `precomp ℝ T` admit nonzero cone eigenvectors for `r`.
-/
theorem kreinRutman_totalCone_of_isCompactOperator_pow {K : Set E} (hK : IsTotalCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {m : ℕ} (hm : 1 ≤ m)
    (hcomp : IsCompactOperator (T ^ m)) (hr : 0 < gelfandRadius T) :
    (∃ u ∈ K, u ≠ 0 ∧ T u = gelfandRadius T • u) ∧
      (∃ φ ∈ dualCone K, φ ≠ 0 ∧ ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ) :=
  ⟨exists_mem_cone_eigenvector_of_isCompactOperator_pow hK hpos hm hcomp hr,
    exists_mem_dualCone_eigenvector_of_isCompactOperator_pow hK hpos hm hcomp hr⟩

end PowerCompactKreinRutman

end ContinuousLinearMap

/-! ### Part 4: Ideal-irreducible operators and Collatz–Wielandt bounds -/

namespace ContinuousLinearMap

section IdealIrreducibleDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

/-- A bounded linear operator `T : E →L[ℝ] E` on a real seminormed lattice is *ideal-irreducible*
if the only `T`-invariant norm-closed order ideals (`VectorLattice.IsOrderIdeal`) of `E` are `⊥`
and `⊤`. -/
@[expose]
def IsIdealIrreducible (T : E →L[ℝ] E) : Prop :=
  ∀ I : Submodule ℝ E, IsClosed (I : Set E) → VectorLattice.IsOrderIdeal I →
    (∀ x ∈ I, T x ∈ I) → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `ContinuousLinearMap.IsIdealIrreducible`. -/
theorem isIdealIrreducible_def (T : E →L[ℝ] E) :
    T.IsIdealIrreducible = (∀ I : Submodule ℝ E, IsClosed (I : Set E) →
      VectorLattice.IsOrderIdeal I → (∀ x ∈ I, T x ∈ I) → I = ⊥ ∨ I = ⊤) := rfl

/-- Characterization of `ContinuousLinearMap.IsIdealIrreducible`. -/
theorem isIdealIrreducible_iff {T : E →L[ℝ] E} :
    T.IsIdealIrreducible ↔ ∀ I : Submodule ℝ E, IsClosed (I : Set E) →
      VectorLattice.IsOrderIdeal I → (∀ x ∈ I, T x ∈ I) → I = ⊥ ∨ I = ⊤ := Iff.rfl

end IdealIrreducibleDefs

section MeyerNiebergAndCollatzWielandt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

omit [CompleteSpace E] [HasSolidNorm E] in
private lemma abs_smul_real (c : ℝ) (x : E) : |c • x| = |c| • |x| := by
  have hpos : ∀ {a : ℝ}, 0 < a → ∀ z : E, |a • z| = a • |z| := fun {a} ha z ↦ by
    change a • z ⊔ -(a • z) = a • (z ⊔ -z)
    rw [← smul_neg]; exact ((OrderIso.smulRight (β := E) ha).map_sup z (-z)).symm
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show c • x = (-c) • (-x) by simp, hpos (neg_pos.mpr hc), abs_neg, abs_of_neg hc]
  · simp
  · rw [hpos hc, abs_of_pos hc]

/-- **Strict positivity of the principal dual eigenvector for ideal-irreducible power-compact
operators** (Meyer-Nieberg): if `T : E →L[ℝ] E` is a positive ideal-irreducible operator on a real
Banach lattice `E` with `IsCompactOperator (T ^ m)` (`m ≥ 1`) and `gelfandRadius T > 0`, then
there exists `φ : StrongDual ℝ E` satisfying `precomp ℝ T φ = gelfandRadius T • φ` and `0 < φ x`
for every nonzero `x ≥ 0`. -/
theorem exists_strictPos_dual_eigenvector_of_isIdealIrreducible
    {T : E →L[ℝ] E} (hpos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hirr : T.IsIdealIrreducible)
    {m : ℕ} (hm : 1 ≤ m) (hcomp : IsCompactOperator (T ^ m)) (hr : 0 < gelfandRadius T) :
    ∃ φ : StrongDual ℝ E, ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ ∧
      ∀ x : E, 0 ≤ x → x ≠ 0 → 0 < φ x := by
  set r : ℝ := gelfandRadius T
  obtain ⟨φ, hφK, hφ_ne, hTφ⟩ := exists_mem_dualCone_eigenvector_of_isCompactOperator_pow
    (isTotalCone_nonneg_of_hasDenseConeSpan E) hpos hm hcomp hr
  have hφ_mono : Monotone φ := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hφK (b - a) hab
  have hT_mono : Monotone T := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hpos (b - a) hab
  let I : Submodule ℝ E :=
    { carrier := {x : E | φ |x| = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} (hx : φ |x| = 0) (hy : φ |y| = 0) ↦
        le_antisymm ((hφ_mono (abs_add_le x y)).trans_eq (by rw [map_add, hx, hy, add_zero]))
          (hφK |x + y| (abs_nonneg _))
      smul_mem' := fun c {x} (hx : φ |x| = 0) ↦ by
        change φ |c • x| = 0; rw [abs_smul_real, map_smul, smul_eq_mul, hx, mul_zero] }
  have hI_closed : IsClosed (I : Set E) :=
    isClosed_eq (φ.continuous.comp (continuous_id.sup continuous_neg)) continuous_const
  have hI_ideal : VectorLattice.IsOrderIdeal I := fun x _ hxy hy ↦
    le_antisymm ((hφ_mono hxy).trans_eq hy) (hφK |x| (abs_nonneg x))
  have hI_inv : ∀ x ∈ I, T x ∈ I := fun x (hx : φ |x| = 0) ↦ by
    have habs_T : |T x| ≤ T |x| :=
      sup_le (hT_mono (le_abs_self x)) (map_neg T x ▸ hT_mono (neg_le_abs x))
    have hφT : φ (T |x|) = r * φ |x| := by
      simpa [precomp_apply] using congrArg (fun f : StrongDual ℝ E ↦ f |x|) hTφ
    exact le_antisymm ((hφ_mono habs_T).trans_eq (by rw [hφT, hx, mul_zero]))
      (hφK |T x| (abs_nonneg _))
  have hI_not_top : I ≠ ⊤ := fun htop ↦ hφ_ne <| ContinuousLinearMap.ext fun z ↦ by
    have hzp : z⁺ ∈ I := htop.symm ▸ Submodule.mem_top
    have hzn : z⁻ ∈ I := htop.symm ▸ Submodule.mem_top
    change φ |z⁺| = 0 at hzp; change φ |z⁻| = 0 at hzn
    rw [abs_of_nonneg (posPart_nonneg z)] at hzp; rw [abs_of_nonneg (negPart_nonneg z)] at hzn
    change φ z = 0
    conv_lhs => rw [← posPart_sub_negPart z]
    rw [map_sub, hzp, hzn, sub_zero]
  have hI_bot : I = ⊥ := (hirr I hI_closed hI_ideal hI_inv).resolve_right hI_not_top
  refine ⟨φ, hTφ, fun x hx0 hx_ne ↦ lt_of_le_of_ne' (hφK x hx0) fun h0 ↦ hx_ne ?_⟩
  have hxI : x ∈ I := by change φ |x| = 0; rwa [abs_of_nonneg hx0]
  rwa [hI_bot, Submodule.mem_bot] at hxI

/-- **Collatz–Wielandt superharmonic spectral radius bound**: if `T : E →L[ℝ] E` is a positive
ideal-irreducible operator on a real Banach lattice `E` with a compact positive iterate, and
`0 ≤ p`, `p ≠ 0`, `0 ≤ v`, `p + T v ≤ v`, then `gelfandRadius T < 1`. -/
theorem gelfandRadius_lt_one_of_le_sub_pos
    {T : E →L[ℝ] E} (hpos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hirr : T.IsIdealIrreducible)
    (hpow : ∃ m : ℕ, 1 ≤ m ∧ IsCompactOperator (T ^ m))
    {p v : E} (hp : 0 ≤ p) (hp0 : p ≠ 0) (hv : 0 ≤ v) (hle : p + T v ≤ v) :
    gelfandRadius T < 1 := by
  rcases (gelfandRadius_nonneg T).eq_or_lt with hr0 | hr_pos
  · linarith
  · obtain ⟨m, hm, hcomp⟩ := hpow
    obtain ⟨φ, hTφ, hφ_strict⟩ :=
      exists_strictPos_dual_eigenvector_of_isIdealIrreducible hpos hirr hm hcomp hr_pos
    have hφ_mono : Monotone φ := fun a b hab ↦ by
      rw [← sub_nonneg] at hab ⊢
      by_cases h0 : b - a = 0
      · simp [sub_eq_zero.mp h0]
      · simpa only [map_sub] using (hφ_strict (b - a) hab h0).le
    have hv0 : v ≠ 0 := by
      rintro rfl; rw [map_zero, add_zero] at hle; exact hp0 (le_antisymm hle hp)
    have hφp : 0 < φ p := hφ_strict p hp hp0
    have hφv : 0 < φ v := hφ_strict v hv hv0
    have hφTv : φ (T v) = gelfandRadius T * φ v := by
      simpa [precomp_apply] using congrArg (fun f : StrongDual ℝ E ↦ f v) hTφ
    have hineq : φ p + gelfandRadius T * φ v ≤ φ v := by
      simpa [map_add, hφTv] using hφ_mono hle
    exact (mul_lt_iff_lt_one_left hφv).mp (by linarith)

/-- **Collatz–Wielandt affine fixed-point spectral radius bound**: if `v = p + T v` with `0 ≤ p`,
`p ≠ 0`, `0 ≤ v` for a positive ideal-irreducible power-compact operator `T`, then
`gelfandRadius T < 1`. -/
theorem gelfandRadius_lt_one_of_eq_add_pos
    {T : E →L[ℝ] E} (hpos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hirr : T.IsIdealIrreducible)
    (hpow : ∃ m : ℕ, 1 ≤ m ∧ IsCompactOperator (T ^ m))
    {p v : E} (hp : 0 ≤ p) (hp0 : p ≠ 0) (hv : 0 ≤ v) (heq : v = p + T v) :
    gelfandRadius T < 1 :=
  gelfandRadius_lt_one_of_le_sub_pos hpos hirr hpow hp hp0 hv heq.symm.le

/-- **Collatz–Wielandt bound for weakly compact operators on Dunford–Pettis Banach lattices**. -/
theorem gelfandRadius_lt_one_of_le_sub_pos_of_isWeaklyCompact
    (hDP : TauCeti.HasDunfordPettisProperty ℝ E)
    {T : E →L[ℝ] E} (hpos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hirr : T.IsIdealIrreducible)
    (hT : T.IsWeaklyCompact)
    {p v : E} (hp : 0 ≤ p) (hp0 : p ≠ 0) (hv : 0 ≤ v) (hle : p + T v ≤ v) :
    gelfandRadius T < 1 :=
  gelfandRadius_lt_one_of_le_sub_pos hpos hirr ⟨2, by omega, hT.isCompactOperator_sq hDP⟩
    hp hp0 hv hle

/-- **Collatz–Wielandt affine fixed-point bound for weakly compact operators on Dunford–Pettis
Banach lattices**. -/
theorem gelfandRadius_lt_one_of_eq_add_pos_of_isWeaklyCompact
    (hDP : TauCeti.HasDunfordPettisProperty ℝ E)
    {T : E →L[ℝ] E} (hpos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hirr : T.IsIdealIrreducible)
    (hT : T.IsWeaklyCompact)
    {p v : E} (hp : 0 ≤ p) (hp0 : p ≠ 0) (hv : 0 ≤ v) (heq : v = p + T v) :
    gelfandRadius T < 1 :=
  gelfandRadius_lt_one_of_le_sub_pos_of_isWeaklyCompact hDP hpos hirr hT hp hp0 hv heq.symm.le

end MeyerNiebergAndCollatzWielandt

/-- On `Fin 1 → ℝ`, every bounded linear operator is ideal-irreducible. -/
theorem isIdealIrreducible_fin_one (T : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) :
    T.IsIdealIrreducible := by
  intro I _ _ _
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hy0_val : y 0 ≠ 0 := fun h0 ↦ hy0 (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    have hxeq : x = (x 0 / y 0) • y := funext fun i ↦ by
      rw [Fin.eq_zero i, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hy0_val]
    exact hxeq ▸ I.smul_mem (x 0 / y 0) hyI

end ContinuousLinearMap

/-! ### Part 5: Order intervals in Banach lattices with order-continuous norm -/

namespace BanachLattice

section OrderIntervalLUB

/-- In any lattice `E`, for a nonempty subset `S : Set (Set.Icc a b)` and `s : Set.Icc a b`,
`IsLUB S s ↔ IsLUB (Subtype.val '' S) (s : E)`. -/
theorem isLUB_Icc_iff {E : Type*} [Lattice E] {a b : E} {S : Set (Set.Icc a b)}
    (hne : S.Nonempty) {s : Set.Icc a b} :
    IsLUB S s ↔ IsLUB (Subtype.val '' S) (s : E) := by
  constructor
  · intro hs
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hs.1 hx, fun z hz ↦ ?_⟩
    let y : Set.Icc a b :=
      ⟨z ⊓ b, le_inf (x₀.property.1.trans (hz ⟨x₀, hx₀, rfl⟩))
          (x₀.property.1.trans x₀.property.2), inf_le_right⟩
    have hy_ub : y ∈ upperBounds S := fun x hx ↦ le_inf (hz ⟨x, hx, rfl⟩) x.property.2
    exact (Subtype.coe_le_coe.mpr (hs.2 hy_ub)).trans inf_le_left
  · exact fun hs ↦ ⟨fun x hx ↦ hs.1 ⟨x, hx, rfl⟩,
      fun y hy ↦ hs.2 (by rintro _ ⟨x, hx, rfl⟩; exact hy hx)⟩

end OrderIntervalLUB

section OrderIntervalOrderContinuous

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- Every nonempty upward-directed subset `S ⊆ Set.Icc a b` admits a least upper bound
`s ∈ Set.Icc a b` and converges to `s` in norm along `atTop`. -/
theorem exists_isLUB_mem_Icc_and_tendsto_of_directedOn {a b : E} {S : Set E}
    (hne : S.Nonempty) (hsub : S ⊆ Set.Icc a b) (hdir : DirectedOn (· ≤ ·) S)
    [HasOrderContinuousNorm E] :
    ∃ s ∈ Set.Icc a b, IsLUB S s ∧ Tendsto (Subtype.val : S → E) atTop (𝓝 s) := by
  let S₀ : Set E := (fun x ↦ x - a) '' S
  have hS₀_nonneg : ∀ y ∈ S₀, 0 ≤ y := by rintro _ ⟨x, hx, rfl⟩; exact sub_nonneg.mpr (hsub hx).1
  have hS₀_dir : DirectedOn (· ≤ ·) S₀ := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨z, hzS, h1, h2⟩ := hdir x₁ hx₁ x₂ hx₂
    exact ⟨z - a, ⟨z, hzS, rfl⟩, sub_le_sub_right h1 a, sub_le_sub_right h2 a⟩
  have hS₀_bdd : BddAbove S₀ :=
    ⟨b - a, by rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub_right (hsub hx).2 a⟩
  obtain ⟨v, hv_lim⟩ :=
    HasOrderContinuousNorm.exists_tendsto (hne.image _) hS₀_nonneg hS₀_dir hS₀_bdd
  let e : S ≃o S₀ :=
    { toFun := fun x ↦ ⟨(x : E) - a, x.val, x.property, rfl⟩
      invFun := fun y ↦ ⟨(y : E) + a, by
        obtain ⟨x, hxS, hxy⟩ := y.property; simpa [← hxy, sub_add_cancel] using hxS⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel (x : E) a)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right (y : E) a)
      map_rel_iff' := sub_le_sub_iff_right a }
  have hlim_sub : Tendsto (fun x : S ↦ (x : E) - a) atTop (𝓝 v) := hv_lim.comp e.tendsto_atTop
  have hlim : Tendsto (Subtype.val : S → E) atTop (𝓝 (v + a)) := by
    simpa [sub_add_cancel] using hlim_sub.add_const a
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := hdir.isDirectedOrder
  have hs_lub : IsLUB S (v + a) := by
    simpa only [Subtype.range_coe] using
      isLUB_of_tendsto_atTop (f := (Subtype.val : S → E)) (fun _ _ h ↦ h) hlim
  exact ⟨v + a, isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun x ↦ hsub x.property),
    hs_lub, hlim⟩

/-- Every nonempty chain `C ⊆ Set.Icc a b` admits a least upper bound `s ∈ Set.Icc a b` and
converges to `s` in norm along `atTop`. -/
theorem exists_isLUB_mem_Icc_and_tendsto_of_isChain {a b : E} {C : Set E}
    (hne : C.Nonempty) (hsub : C ⊆ Set.Icc a b) (hchain : IsChain (· ≤ ·) C)
    [HasOrderContinuousNorm E] :
    ∃ s ∈ Set.Icc a b, IsLUB C s ∧ Tendsto (Subtype.val : C → E) atTop (𝓝 s) :=
  exists_isLUB_mem_Icc_and_tendsto_of_directedOn hne hsub hchain.directedOn

/-- Subtype formulation for chains in `Set.Icc a b`: every nonempty chain `C : Set (Set.Icc a b)`
has a least upper bound `s : Set.Icc a b` and converges to `(s : E)` in norm along `atTop`. -/
theorem exists_isLUB_Icc_and_tendsto_of_isChain {a b : E} {C : Set (Set.Icc a b)}
    (hne : C.Nonempty) (hchain : IsChain (· ≤ ·) C) [HasOrderContinuousNorm E] :
    ∃ s : Set.Icc a b, IsLUB C s ∧ IsLUB (Subtype.val '' C) (s : E) ∧
      Tendsto (fun x : C ↦ ((x : Set.Icc a b) : E)) atTop (𝓝 (s : E)) := by
  let C_E : Set E := Subtype.val '' C
  have hCE_sub : C_E ⊆ Set.Icc a b := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hCE_chain : IsChain (· ≤ ·) C_E := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne_xy
    exact hchain hx hy fun hxy ↦ hne_xy (congrArg Subtype.val hxy)
  obtain ⟨s₀, hs₀_mem, hs₀_lub, hs₀_lim⟩ :=
    exists_isLUB_mem_Icc_and_tendsto_of_isChain (hne.image _) hCE_sub hCE_chain
  let e : C ≃o C_E :=
    { toFun := fun x ↦ ⟨(x.val : E), x.val, x.property, rfl⟩
      invFun := fun y ↦ ⟨⟨y.val, hCE_sub y.property⟩, by
        obtain ⟨x, hxC, hxy⟩ := y.property
        exact (Subtype.ext hxy.symm : (⟨y.val, hCE_sub y.property⟩ : Set.Icc a b) = x) ▸ hxC⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨⟨s₀, hs₀_mem⟩, (isLUB_Icc_iff hne).mpr hs₀_lub, hs₀_lub, hs₀_lim.comp e.tendsto_atTop⟩

/-- Every monotone sequence `u : ℕ → E` in `Set.Icc a b` has a least upper bound `s ∈ Set.Icc a b`
and converges to `s` in norm. -/
theorem exists_isLUB_mem_Icc_and_tendsto_of_monotone {a b : E} {u : ℕ → E}
    (hu_mono : Monotone u) (hu_mem : ∀ n, u n ∈ Set.Icc a b) [HasOrderContinuousNorm E] :
    ∃ s ∈ Set.Icc a b, IsLUB (Set.range u) s ∧ Tendsto u atTop (𝓝 s) := by
  have hsub : Set.range u ⊆ Set.Icc a b := by rintro _ ⟨n, rfl⟩; exact hu_mem n
  have hdir : DirectedOn (· ≤ ·) (Set.range u) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨u (max m n), ⟨max m n, rfl⟩, hu_mono (le_max_left m n), hu_mono (le_max_right m n)⟩
  obtain ⟨s, hs_mem, hs_lub, hs_lim⟩ :=
    exists_isLUB_mem_Icc_and_tendsto_of_directedOn (range_nonempty u) hsub hdir
  have hcomp : Tendsto (fun n : ℕ ↦ (⟨u n, mem_range_self n⟩ : Set.range u)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun ⟨y, m, hm⟩ ↦ ⟨m, fun n hn ↦ hm ▸ hu_mono hn⟩
  exact ⟨s, hs_mem, hs_lub, hs_lim.comp hcomp⟩

/-- Subtype formulation for monotone sequences in `Set.Icc a b`: every monotone sequence
`u : ℕ → Set.Icc a b` has a least upper bound `s : Set.Icc a b` and `(u n : E) → (s : E)` in norm.
-/
theorem exists_isLUB_Icc_and_tendsto_of_monotone {a b : E} {u : ℕ → Set.Icc a b}
    (hu_mono : Monotone u) [HasOrderContinuousNorm E] :
    ∃ s : Set.Icc a b, IsLUB (Set.range u) s ∧ IsLUB (Set.range (fun n ↦ (u n : E))) (s : E) ∧
      Tendsto (fun n ↦ (u n : E)) atTop (𝓝 (s : E)) := by
  obtain ⟨s₀, hs₀_mem, hs₀_lub, hs₀_lim⟩ := exists_isLUB_mem_Icc_and_tendsto_of_monotone
    (u := fun n ↦ (u n : E)) (fun _ _ h ↦ hu_mono h) (fun n ↦ (u n).property)
  have himg : Subtype.val '' Set.range u = Set.range (fun n ↦ (u n : E)) := by ext x; simp
  exact ⟨⟨s₀, hs₀_mem⟩, (isLUB_Icc_iff (range_nonempty u)).mpr (himg.symm ▸ hs₀_lub),
    hs₀_lub, hs₀_lim⟩

/-- Converse norm-convergence from subtype `IsLUB`: if `u : ℕ → Set.Icc a b` is monotone with least
upper bound `s` in `Set.Icc a b`, then `(u n : E) → (s : E)` in norm. -/
theorem tendsto_of_monotone_of_isLUB_Icc {a b : E} {u : ℕ → Set.Icc a b}
    (hu_mono : Monotone u) {s : Set.Icc a b} (hs : IsLUB (Set.range u) s)
    [HasOrderContinuousNorm E] :
    Tendsto (fun n ↦ (u n : E)) atTop (𝓝 (s : E)) := by
  obtain ⟨s', hs'_lub, _, hs'_lim⟩ := exists_isLUB_Icc_and_tendsto_of_monotone hu_mono
  exact hs.unique hs'_lub ▸ hs'_lim

/-- If `u : ℕ → Set.Icc a b` is monotone with least upper bound `s` in `Set.Icc a b`, and
`F : E → E` maps `Set.Icc a b` into `Set.Icc a b`, is monotone on `Set.Icc a b`, and is norm
continuous on `Set.Icc a b`, then `n ↦ F (u n)` is monotone, converges in norm to `F s`, and
`⟨F s, hF_maps s.2⟩` is the least upper bound of `Set.range (fun n ↦ ⟨F (u n), ...⟩)` in
`Set.Icc a b`. -/
theorem tendsto_and_isLUB_Icc_map_of_continuousOn_monotoneOn {a b : E}
    {F : E → E} (hF_maps : MapsTo F (Set.Icc a b) (Set.Icc a b))
    (hF_mono : MonotoneOn F (Set.Icc a b)) (hF_cont : ContinuousOn F (Set.Icc a b))
    {u : ℕ → Set.Icc a b} (hu_mono : Monotone u) {s : Set.Icc a b}
    (hs : IsLUB (Set.range u) s) [HasOrderContinuousNorm E] :
    Monotone (fun n ↦ F (u n)) ∧ Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F s)) ∧
      IsLUB (Set.range (fun n : ℕ ↦ (⟨F (u n), hF_maps (u n).property⟩ : Set.Icc a b)))
        ⟨F s, hF_maps s.property⟩ := by
  have hu_within : Tendsto (fun n ↦ (u n : E)) atTop (𝓝[Set.Icc a b] (s : E)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_monotone_of_isLUB_Icc hu_mono hs) (Eventually.of_forall fun n ↦ (u n).property)
  have hFu_mono : Monotone (fun n ↦ F (u n)) :=
      fun _ _ hmn ↦ hF_mono (u _).property (u _).property (hu_mono hmn)
  have hFu_lim : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F s)) :=
    (hF_cont (s : E) s.property).tendsto.comp hu_within
  let v : ℕ → Set.Icc a b := fun n ↦ ⟨F (u n), hF_maps (u n).property⟩
  have himg : Subtype.val '' Set.range v = Set.range (fun n ↦ F (u n)) := by ext x; simp [v]
  exact ⟨hFu_mono, hFu_lim,
    (isLUB_Icc_iff (range_nonempty v)).mpr (himg.symm ▸ isLUB_of_tendsto_atTop hFu_mono hFu_lim)⟩

/-- Specialization of `tendsto_and_isLUB_Icc_map_of_continuousOn_monotoneOn` to globally
norm-continuous monotone maps `F : E → E` preserving `Set.Icc a b`. -/
theorem tendsto_and_isLUB_Icc_map_of_continuous_monotone {a b : E}
    {F : E → E} (hF_maps : MapsTo F (Set.Icc a b) (Set.Icc a b))
    (hF_mono : Monotone F) (hF_cont : Continuous F)
    {u : ℕ → Set.Icc a b} (hu_mono : Monotone u) {s : Set.Icc a b}
    (hs : IsLUB (Set.range u) s) [HasOrderContinuousNorm E] :
    Monotone (fun n ↦ F (u n)) ∧ Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F s)) ∧
      IsLUB (Set.range (fun n : ℕ ↦ (⟨F (u n), hF_maps (u n).property⟩ : Set.Icc a b)))
        ⟨F s, hF_maps s.property⟩ :=
  tendsto_and_isLUB_Icc_map_of_continuousOn_monotoneOn hF_maps (hF_mono.monotoneOn _)
    hF_cont.continuousOn hu_mono hs

end OrderIntervalOrderContinuous

end BanachLattice

end
