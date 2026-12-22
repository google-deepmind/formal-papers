module

public import PaperLib.Analysis.OperatorAlgebraClassification.DyadicTower

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Uniqueness of the Separable Injective Type $\mathrm{II}_1$ Factor

This module completes the proof of Connes's uniqueness theorem for separable injective
Type $\mathrm{II}_1$ factors (`connes_injective_typeII1_factor_unique_aux`):
1. `commutant_dyadic_eq_commutant_rep`: the commutant of a $\|\cdot\|_2$-dense dyadic matrix
   tower in the GNS representation equals the commutant of the full factor (using the contractive
   conditional expectation onto each dyadic matrix algebra).
2. `linearIsometryEquiv_of_dyadic_towers`: any two $\|\cdot\|_2$-dense compatible dyadic matrix
   towers with matching Hilbert–Schmidt norms induce a unitary equivalence $U : K_1 \simeq_{\ell i}
   K_2$ intertwining the towers.
3. `starAlgEquiv_of_dyadic_towers` and `connes_injective_typeII1_factor_unique_aux`: spatial
   conjugation by $U$ carries the dyadic bicommutant of $M_1$ onto that of $M_2$, yielding a
   $*$-isomorphism $M_1 \simeq_{\star\mathrm{a}} M_2$.
-/

public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal Matrix
open TopologicalSpace

namespace VonNeumannAlgebra

section DyadicFactorAbstract

/-- Any two elements of a compatible dyadic matrix system lift to a common dyadic level. -/
private lemma dyadic_common_level {α β : Type*}
    (φ₁ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → α)
    (hcompat₁ : ∀ k X, φ₁ (k + 1) (matrixDoubling k X) = φ₁ k X)
    (φ₂ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → β)
    (hcompat₂ : ∀ k X, φ₂ (k + 1) (matrixDoubling k X) = φ₂ k X)
    (k₁ k₂ : ℕ)
    (X₁ : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ)
    (X₂ : Matrix (Fin (2 ^ k₂)) (Fin (2 ^ k₂)) ℂ) :
    ∃ (k : ℕ) (Y₁ Y₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ),
      φ₁ k Y₁ = φ₁ k₁ X₁ ∧ φ₂ k Y₁ = φ₂ k₁ X₁ ∧
      φ₁ k Y₂ = φ₁ k₂ X₂ ∧ φ₂ k Y₂ = φ₂ k₂ X₂ := by
  rcases le_total k₁ k₂ with hle | hle
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨k₁ + s, matrixDoublingIter k₁ s X₁, X₂,
      matrixDoublingIter_compat φ₁ hcompat₁ k₁ s X₁,
      matrixDoublingIter_compat φ₂ hcompat₂ k₁ s X₁, rfl, rfl⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨k₂ + s, X₁, matrixDoublingIter k₂ s X₂, rfl, rfl,
      matrixDoublingIter_compat φ₁ hcompat₁ k₂ s X₂,
      matrixDoublingIter_compat φ₂ hcompat₂ k₂ s X₂⟩

/-- The commutant of a $\|\cdot\|_2$-dense dyadic matrix tower with contractive conditional
expectations equals the commutant of the full representation range. -/
private lemma commutant_dyadic_eq_commutant_rep
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : A →L[ℂ] K)
    (hπ_norm : ∀ a : A, ‖π a‖ ≤ ‖a‖)
    (hπ_apply : ∀ a b : A, π a (ι b) = ι (a * b))
    (hmr : ∀ a b : A, ‖ι (a * b)‖ ≤ ‖ι a‖ * ‖b‖)
    (hdense_ι : DenseRange ι)
    (E : ∀ k : ℕ, Fin (2 ^ k) → Fin (2 ^ k) → A)
    (hce : ∀ (k : ℕ) (a : A), ∃ X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
      ‖matrixUnitsMap (E k) X‖ ≤ ‖a‖ ∧
      ∀ Y : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
        ‖ι (a - matrixUnitsMap (E k) X)‖ ≤ ‖ι (a - matrixUnitsMap (E k) Y)‖)
    (hdense_E : Dense (⋃ k : ℕ, Set.range
      (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ ι (matrixUnitsMap (E k) X)))) :
    (⋃ k : ℕ, Set.range
      (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ π (matrixUnitsMap (E k) X))).centralizer =
      (π.range : Set (K →L[ℂ] K)).centralizer := by
  let S_dyad : Set (K →L[ℂ] K) :=
    ⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ π (matrixUnitsMap (E k) X))
  refine Set.Subset.antisymm ?_ (Set.centralizer_subset ?_)
  · intro T hT
    rw [Set.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    apply ContinuousLinearMap.ext
    have heq : ((π a * T : K →L[ℂ] K) : K → K) = ((T * π a : K →L[ℂ] K) : K → K) := by
      refine hdense_ι.equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) (funext fun b ↦ ?_)
      change π a (T (ι b)) = T (π a (ι b))
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      set δ' : ℝ := ε / (3 * (2 * ‖a‖ + 1))
      have hδ'_pos : 0 < δ' := div_pos hε (by positivity)
      obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp hdense_ι (T (ι b)) δ' hδ'_pos
      have hc' : ‖T (ι b) - ι c‖ < δ' := by rwa [dist_eq_norm] at hc
      set δ : ℝ := ε / (3 * (‖T‖ * ‖b‖ + ‖c‖ + 1))
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      obtain ⟨_, hY_ball, hY_mem⟩ := Metric.dense_iff.mp hdense_E (ι a) δ hδ_pos
      obtain ⟨k, Y, rfl⟩ := Set.mem_iUnion.mp hY_mem
      have hY_norm : ‖ι (a - matrixUnitsMap (E k) Y)‖ < δ := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, ← map_sub] at hY_ball
        exact hY_ball
      obtain ⟨X, hX_norm, hX_min⟩ := hce k a
      let a_k : A := matrixUnitsMap (E k) X
      have ha_k_ap : ‖ι (a - a_k)‖ < δ := (hX_min Y).trans_lt hY_norm
      have hT_comm : π a_k (T (ι b)) = T (π a_k (ι b)) := by
        have hmem : π a_k ∈ S_dyad := Set.mem_iUnion.mpr ⟨k, X, rfl⟩
        have hcomm := Set.mem_centralizer_iff.mp hT (π a_k) hmem
        exact congrArg (fun L : K →L[ℂ] K ↦ L (ι b)) hcomm
      have hsplit : π a (T (ι b)) - T (π a (ι b)) =
          π (a - a_k) (T (ι b) - ι c) + π (a - a_k) (ι c) - T (π (a - a_k) (ι b)) := by
        simp only [map_sub, sub_apply, hT_comm]
        abel
      rw [hsplit]
      have ht1 : ‖π (a - a_k) (T (ι b) - ι c)‖ ≤ ε / 3 := by
        have hna : ‖π (a - a_k)‖ ≤ 2 * ‖a‖ :=
          (hπ_norm (a - a_k)).trans ((norm_sub_le a a_k).trans (by linarith))
        calc ‖π (a - a_k) (T (ι b) - ι c)‖
            ≤ ‖π (a - a_k)‖ * ‖T (ι b) - ι c‖ := (π (a - a_k)).le_opNorm _
          _ ≤ (2 * ‖a‖) * δ' :=
              mul_le_mul hna hc'.le (norm_nonneg _) (by positivity)
          _ ≤ (2 * ‖a‖ + 1) * δ' :=
              mul_le_mul_of_nonneg_right (by linarith) hδ'_pos.le
          _ = ε / 3 := by dsimp only [δ']; field_simp
      have ht2 : ‖π (a - a_k) (ι c)‖ ≤ ε / 3 := by
        rw [hπ_apply]
        calc ‖ι ((a - a_k) * c)‖
            ≤ ‖ι (a - a_k)‖ * ‖c‖ := hmr (a - a_k) c
          _ ≤ δ * ‖c‖ := mul_le_mul_of_nonneg_right ha_k_ap.le (norm_nonneg _)
          _ ≤ δ * (‖T‖ * ‖b‖ + ‖c‖ + 1) :=
              mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg T, norm_nonneg b]) hδ_pos.le
          _ = ε / 3 := by dsimp only [δ]; field_simp
      have ht3 : ‖T (π (a - a_k) (ι b))‖ ≤ ε / 3 := by
        rw [hπ_apply]
        calc ‖T (ι ((a - a_k) * b))‖
            ≤ ‖T‖ * ‖ι ((a - a_k) * b)‖ := T.le_opNorm _
          _ ≤ ‖T‖ * (‖ι (a - a_k)‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_left (hmr (a - a_k) b) (norm_nonneg _)
          _ = ‖ι (a - a_k)‖ * (‖T‖ * ‖b‖) := by ring
          _ ≤ δ * (‖T‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_right ha_k_ap.le (by positivity)
          _ ≤ δ * (‖T‖ * ‖b‖ + ‖c‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg c]) hδ_pos.le
          _ = ε / 3 := by dsimp only [δ]; field_simp
      have htri1 := norm_sub_le (π (a - a_k) (T (ι b) - ι c) + π (a - a_k) (ι c))
        (T (π (a - a_k) (ι b)))
      have htri2 := norm_add_le (π (a - a_k) (T (ι b) - ι c)) (π (a - a_k) (ι c))
      linarith
    exact congrFun heq
  · intro x hx
    obtain ⟨k, X, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨matrixUnitsMap (E k) X, rfl⟩

/-- Construct a unitary equivalence `U : K₁ ≃ₗᵢ[ℂ] K₂` intertwining two compatible
`‖·‖₂`-dense dyadic matrix towers with equal Hilbert–Schmidt norms. -/
private lemma linearIsometryEquiv_of_dyadic_towers.{u, v}
    {K₁ : Type u} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type v} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (φ₁ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → K₁)
    (φ₂ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → K₂)
    (hφ₁_zero : ∀ k, φ₁ k 0 = 0)
    (hφ₁_add : ∀ k X Y, φ₁ k (X + Y) = φ₁ k X + φ₁ k Y)
    (hφ₁_smul : ∀ k (c : ℂ) X, φ₁ k (c • X) = c • φ₁ k X)
    (hφ₁_compat : ∀ k X, φ₁ (k + 1) (matrixDoubling k X) = φ₁ k X)
    (hφ₂_zero : ∀ k, φ₂ k 0 = 0)
    (hφ₂_add : ∀ k X Y, φ₂ k (X + Y) = φ₂ k X + φ₂ k Y)
    (hφ₂_smul : ∀ k (c : ℂ) X, φ₂ k (c • X) = c • φ₂ k X)
    (hφ₂_compat : ∀ k X, φ₂ (k + 1) (matrixDoubling k X) = φ₂ k X)
    (hnorm_eq : ∀ k X, ‖φ₁ k X‖ = ‖φ₂ k X‖)
    (hdense₁ : Dense (⋃ k : ℕ, Set.range (φ₁ k)))
    (hdense₂ : Dense (⋃ k : ℕ, Set.range (φ₂ k))) :
    ∃ U : K₁ ≃ₗᵢ[ℂ] K₂, ∀ k X, U (φ₁ k X) = φ₂ k X := by
  have hφ₁_sub : ∀ k X Y, φ₁ k (X - Y) = φ₁ k X - φ₁ k Y := fun k X Y ↦ by
    rw [sub_eq_add_neg, hφ₁_add, show -Y = (-1 : ℂ) • Y by simp, hφ₁_smul, neg_one_smul,
      ← sub_eq_add_neg]
  have hφ₂_sub : ∀ k X Y, φ₂ k (X - Y) = φ₂ k X - φ₂ k Y := fun k X Y ↦ by
    rw [sub_eq_add_neg, hφ₂_add, show -Y = (-1 : ℂ) • Y by simp, hφ₂_smul, neg_one_smul,
      ← sub_eq_add_neg]
  have hisom : ∀ k₁ X₁ k₂ X₂, ‖φ₁ k₁ X₁ - φ₁ k₂ X₂‖ = ‖φ₂ k₁ X₁ - φ₂ k₂ X₂‖ := by
    intro k₁ X₁ k₂ X₂
    obtain ⟨k, Y₁, Y₂, h11, h21, h12, h22⟩ :=
      dyadic_common_level φ₁ hφ₁_compat φ₂ hφ₂_compat k₁ k₂ X₁ X₂
    rw [← h11, ← h12, ← h21, ← h22, ← hφ₁_sub, ← hφ₂_sub]
    exact hnorm_eq k (Y₁ - Y₂)
  have hwelldef₁₂ : ∀ k₁ X₁ k₂ X₂, φ₁ k₁ X₁ = φ₁ k₂ X₂ → φ₂ k₁ X₁ = φ₂ k₂ X₂ := by
    intro k₁ X₁ k₂ X₂ heq
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hisom k₁ X₁ k₂ X₂, heq, sub_self, norm_zero]
  have hwelldef₂₁ : ∀ k₁ X₁ k₂ X₂, φ₂ k₁ X₁ = φ₂ k₂ X₂ → φ₁ k₁ X₁ = φ₁ k₂ X₂ := by
    intro k₁ X₁ k₂ X₂ heq
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [hisom k₁ X₁ k₂ X₂, heq, sub_self, norm_zero]
  let D₁ : Submodule ℂ K₁ :=
    { carrier := ⋃ k : ℕ, Set.range (φ₁ k)
      zero_mem' := Set.mem_iUnion.mpr ⟨0, 0, hφ₁_zero 0⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨k₁, X₁, rfl⟩ := Set.mem_iUnion.mp hx
        obtain ⟨k₂, X₂, rfl⟩ := Set.mem_iUnion.mp hy
        obtain ⟨k, Y₁, Y₂, h11, _, h12, _⟩ :=
          dyadic_common_level φ₁ hφ₁_compat φ₂ hφ₂_compat k₁ k₂ X₁ X₂
        exact Set.mem_iUnion.mpr ⟨k, Y₁ + Y₂, by rw [hφ₁_add, h11, h12]⟩
      smul_mem' := by
        intro c x hx
        obtain ⟨k, X, rfl⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨k, c • X, hφ₁_smul k c X⟩ }
  let D₂ : Submodule ℂ K₂ :=
    { carrier := ⋃ k : ℕ, Set.range (φ₂ k)
      zero_mem' := Set.mem_iUnion.mpr ⟨0, 0, hφ₂_zero 0⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨k₁, X₁, rfl⟩ := Set.mem_iUnion.mp hx
        obtain ⟨k₂, X₂, rfl⟩ := Set.mem_iUnion.mp hy
        obtain ⟨k, Y₁, Y₂, _, h21, _, h22⟩ :=
          dyadic_common_level φ₁ hφ₁_compat φ₂ hφ₂_compat k₁ k₂ X₁ X₂
        exact Set.mem_iUnion.mpr ⟨k, Y₁ + Y₂, by rw [hφ₂_add, h21, h22]⟩
      smul_mem' := by
        intro c x hx
        obtain ⟨k, X, rfl⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨k, c • X, hφ₂_smul k c X⟩ }
  let toFun : D₁ → D₂ := fun v ↦
    let hk := Set.mem_iUnion.mp v.property
    let k : ℕ := Classical.choose hk
    let X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ := Classical.choose (Classical.choose_spec hk)
    ⟨φ₂ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩
  have htoFun : ∀ k X,
      (toFun ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ : K₂) = φ₂ k X := by
    intro k X
    dsimp only [toFun]
    set hk := Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨k, X, rfl⟩ : φ₁ k X ∈ D₁)
    exact hwelldef₁₂ _ _ k X (Classical.choose_spec (Classical.choose_spec hk))
  let invFun : D₂ → D₁ := fun w ↦
    let hk := Set.mem_iUnion.mp w.property
    let k : ℕ := Classical.choose hk
    let X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ := Classical.choose (Classical.choose_spec hk)
    ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩
  have hinvFun : ∀ k X,
      (invFun ⟨φ₂ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ : K₁) = φ₁ k X := by
    intro k X
    dsimp only [invFun]
    set hk := Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨k, X, rfl⟩ : φ₂ k X ∈ D₂)
    exact hwelldef₂₁ _ _ k X (Classical.choose_spec (Classical.choose_spec hk))
  let f : D₁ ≃ₗ[ℂ] D₂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun v ↦ by
        obtain ⟨k, X, hv⟩ := Set.mem_iUnion.mp v.property
        apply Subtype.ext
        have hv' : v = ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ := Subtype.ext hv.symm
        rw [hv']
        have h1 : toFun ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ =
            ⟨φ₂ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ := Subtype.ext (htoFun k X)
        rw [h1, hinvFun k X]
      right_inv := fun w ↦ by
        obtain ⟨k, X, hw⟩ := Set.mem_iUnion.mp w.property
        apply Subtype.ext
        have hw' : w = ⟨φ₂ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ := Subtype.ext hw.symm
        rw [hw']
        have h1 : invFun ⟨φ₂ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ =
            ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ := Subtype.ext (hinvFun k X)
        rw [h1, htoFun k X]
      map_add' := fun u v ↦ by
        obtain ⟨k₁, X₁, hu⟩ := Set.mem_iUnion.mp u.property
        obtain ⟨k₂, X₂, hv⟩ := Set.mem_iUnion.mp v.property
        obtain ⟨k, Y₁, Y₂, h11, h21, h12, h22⟩ :=
          dyadic_common_level φ₁ hφ₁_compat φ₂ hφ₂_compat k₁ k₂ X₁ X₂
        have hu' : u = ⟨φ₁ k Y₁, Set.mem_iUnion.mpr ⟨k, Y₁, rfl⟩⟩ :=
          Subtype.ext (hu.symm.trans h11.symm)
        have hv' : v = ⟨φ₁ k Y₂, Set.mem_iUnion.mpr ⟨k, Y₂, rfl⟩⟩ :=
          Subtype.ext (hv.symm.trans h12.symm)
        have huv' : u + v = ⟨φ₁ k (Y₁ + Y₂), Set.mem_iUnion.mpr ⟨k, Y₁ + Y₂, rfl⟩⟩ := by
          apply Subtype.ext
          change (u : K₁) + (v : K₁) = φ₁ k (Y₁ + Y₂)
          rw [hφ₁_add, h11, h12, hu, hv]
        apply Subtype.ext
        change (toFun (u + v) : K₂) = (toFun u : K₂) + (toFun v : K₂)
        rw [huv', hu', hv', htoFun, htoFun, htoFun, hφ₂_add]
      map_smul' := fun c v ↦ by
        obtain ⟨k, X, hv⟩ := Set.mem_iUnion.mp v.property
        have hv' : v = ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ := Subtype.ext hv.symm
        have hcv' : c • v = ⟨φ₁ k (c • X), Set.mem_iUnion.mpr ⟨k, c • X, rfl⟩⟩ := by
          apply Subtype.ext
          change c • (v : K₁) = φ₁ k (c • X)
          rw [hφ₁_smul, hv]
        apply Subtype.ext
        change (toFun (c • v) : K₂) = c • (toFun v : K₂)
        rw [hcv', hv', htoFun, htoFun, hφ₂_smul] }
  have hd₁ : DenseRange D₁.subtype := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
    exact hdense₁
  have hd₂ : DenseRange D₂.subtype := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
    exact hdense₂
  have hnorm_f : ∀ v : D₁, ‖D₂.subtype (f v)‖ = ‖D₁.subtype v‖ := fun v ↦ by
    obtain ⟨k, X, hv⟩ := Set.mem_iUnion.mp v.property
    have hv' : v = ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ := Subtype.ext hv.symm
    rw [hv']
    change ‖(toFun ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩ : K₂)‖ = ‖φ₁ k X‖
    rw [htoFun k X, hnorm_eq k X]
  let U : K₁ ≃ₗᵢ[ℂ] K₂ := f.extendOfIsometry D₁.subtype D₂.subtype hd₁ hd₂ hnorm_f
  refine ⟨U, fun k X ↦ ?_⟩
  have h1 := f.extendOfIsometry_eq D₁.subtype D₂.subtype hd₁ hd₂ hnorm_f
    ⟨φ₁ k X, Set.mem_iUnion.mpr ⟨k, X, rfl⟩⟩
  simpa only [U, Submodule.coe_subtype, f, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, htoFun k X] using h1

/-- Spatial conjugation `(K₁ →L[ℂ] K₁) ≃⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)` induced by a unitary
`U : K₁ ≃ₗᵢ[ℂ] K₂`. -/
private noncomputable def conjByLinearIsometryEquiv.{u, v}
    {K₁ : Type u} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type v} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) : (K₁ →L[ℂ] K₁) ≃⋆ₐ[ℂ] (K₂ →L[ℂ] K₂) where
  toFun T := (U.toContinuousLinearEquiv : K₁ →L[ℂ] K₂) ∘L T ∘L
    (U.symm.toContinuousLinearEquiv : K₂ →L[ℂ] K₁)
  invFun S := (U.symm.toContinuousLinearEquiv : K₂ →L[ℂ] K₁) ∘L S ∘L
    (U.toContinuousLinearEquiv : K₁ →L[ℂ] K₂)
  left_inv T := by ext x; simp
  right_inv S := by ext y; simp
  map_mul' T₁ T₂ := by ext y; simp [ContinuousLinearMap.mul_def]
  map_add' T₁ T₂ := by ext y; simp
  map_smul' c T := by ext y; simp
  map_star' T := by
    ext y
    apply ext_inner_right ℂ
    intro z
    change ⟪U ((ContinuousLinearMap.adjoint T) (U.symm y)), z⟫_ℂ =
      ⟪(ContinuousLinearMap.adjoint
        ((U.toContinuousLinearEquiv : K₁ →L[ℂ] K₂) ∘L T ∘L
          (U.symm.toContinuousLinearEquiv : K₂ →L[ℂ] K₁))) y, z⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometryEquiv.inner_map_eq_flip,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪U.symm y, T (U.symm z)⟫_ℂ = ⟪y, U (T (U.symm z))⟫_ℂ
    rw [← U.inner_map_map, U.apply_symm_apply]

/-- A multiplicative equivalence preserves `.centralizer` of subsets. -/
private lemma image_centralizer_starAlgEquiv.{u, v}
    {R : Type u} {S : Type v} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    [StarRing R] [StarRing S] (e : R ≃⋆ₐ[ℂ] S) (A : Set R) :
    e '' A.centralizer = (e '' A).centralizer := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_centralizer_iff]
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_mul, ← map_mul, Set.mem_centralizer_iff.mp hx a ha]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Set.mem_centralizer_iff]
    intro a ha
    apply e.injective
    rw [map_mul, map_mul]
    change e a * e (e.symm y) = e (e.symm y) * e a
    rw [e.apply_symm_apply]
    exact Set.mem_centralizer_iff.mp hy (e a) ⟨a, ha, rfl⟩

/-- Abstract dyadic uniqueness theorem: given two C*-algebras with faithful GNS-like
representations whose images are concrete von Neumann algebras and which contain compatible
`‖·‖₂`-dense dyadic matrix towers with contractive conditional expectations and matching
Hilbert–Schmidt norms, the two von Neumann algebras are $*$-isomorphic. -/
private lemma starAlgEquiv_of_dyadic_towers.{u₁, v₁, u₂, v₂}
    {A₁ : Type u₁} [CStarAlgebra A₁]
    {A₂ : Type v₁} [CStarAlgebra A₂]
    {K₁ : Type u₂} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type v₂} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (N₁ : VonNeumannAlgebra K₁) (N₂ : VonNeumannAlgebra K₂)
    (π₁ : A₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (ι₁ : A₁ →L[ℂ] K₁)
    (hN₁ : (N₁ : Set (K₁ →L[ℂ] K₁)) = (π₁.range : Set (K₁ →L[ℂ] K₁)))
    (hπ₁_norm : ∀ a : A₁, ‖π₁ a‖ ≤ ‖a‖)
    (hπ₁_apply : ∀ a b : A₁, π₁ a (ι₁ b) = ι₁ (a * b))
    (hmr₁ : ∀ a b : A₁, ‖ι₁ (a * b)‖ ≤ ‖ι₁ a‖ * ‖b‖)
    (hdense₁_ι : DenseRange ι₁)
    (E₁ : ∀ k : ℕ, Fin (2 ^ k) → Fin (2 ^ k) → A₁)
    (hE₁_mul : ∀ k i j p q, E₁ k i j * E₁ k p q = if j = p then E₁ k i q else 0)
    (hE₁_compat : ∀ k X,
      matrixUnitsMap (E₁ (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E₁ k) X)
    (hce₁ : ∀ (k : ℕ) (a : A₁), ∃ X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
      ‖matrixUnitsMap (E₁ k) X‖ ≤ ‖a‖ ∧
      ∀ Y : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
        ‖ι₁ (a - matrixUnitsMap (E₁ k) X)‖ ≤ ‖ι₁ (a - matrixUnitsMap (E₁ k) Y)‖)
    (hdense₁_E : Dense (⋃ k : ℕ, Set.range
      (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ ι₁ (matrixUnitsMap (E₁ k) X))))
    (π₂ : A₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (ι₂ : A₂ →L[ℂ] K₂)
    (hN₂ : (N₂ : Set (K₂ →L[ℂ] K₂)) = (π₂.range : Set (K₂ →L[ℂ] K₂)))
    (hπ₂_norm : ∀ a : A₂, ‖π₂ a‖ ≤ ‖a‖)
    (hπ₂_apply : ∀ a b : A₂, π₂ a (ι₂ b) = ι₂ (a * b))
    (hmr₂ : ∀ a b : A₂, ‖ι₂ (a * b)‖ ≤ ‖ι₂ a‖ * ‖b‖)
    (hdense₂_ι : DenseRange ι₂)
    (E₂ : ∀ k : ℕ, Fin (2 ^ k) → Fin (2 ^ k) → A₂)
    (hE₂_mul : ∀ k i j p q, E₂ k i j * E₂ k p q = if j = p then E₂ k i q else 0)
    (hE₂_compat : ∀ k X,
      matrixUnitsMap (E₂ (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E₂ k) X)
    (hce₂ : ∀ (k : ℕ) (a : A₂), ∃ X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
      ‖matrixUnitsMap (E₂ k) X‖ ≤ ‖a‖ ∧
      ∀ Y : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ,
        ‖ι₂ (a - matrixUnitsMap (E₂ k) X)‖ ≤ ‖ι₂ (a - matrixUnitsMap (E₂ k) Y)‖)
    (hdense₂_E : Dense (⋃ k : ℕ, Set.range
      (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ ι₂ (matrixUnitsMap (E₂ k) X))))
    (hnorm_eq : ∀ k (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ),
      ‖ι₁ (matrixUnitsMap (E₁ k) X)‖ = ‖ι₂ (matrixUnitsMap (E₂ k) X)‖) :
    Nonempty (N₁ ≃⋆ₐ[ℂ] N₂) := by
  let ψ₁ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → A₁ := fun k X ↦ matrixUnitsMap (E₁ k) X
  let ψ₂ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → A₂ := fun k X ↦ matrixUnitsMap (E₂ k) X
  let φ₁ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → K₁ := fun k X ↦ ι₁ (ψ₁ k X)
  let φ₂ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → K₂ := fun k X ↦ ι₂ (ψ₂ k X)
  obtain ⟨U, hU⟩ := linearIsometryEquiv_of_dyadic_towers φ₁ φ₂
    (fun k ↦ by dsimp only [φ₁, ψ₁]; rw [matrixUnitsMap_zero, map_zero])
    (fun k X Y ↦ by dsimp only [φ₁, ψ₁]; rw [matrixUnitsMap_add, map_add])
    (fun k c X ↦ by dsimp only [φ₁, ψ₁]; rw [matrixUnitsMap_smul, map_smul])
    (fun k X ↦ by dsimp only [φ₁, ψ₁]; rw [hE₁_compat])
    (fun k ↦ by dsimp only [φ₂, ψ₂]; rw [matrixUnitsMap_zero, map_zero])
    (fun k X Y ↦ by dsimp only [φ₂, ψ₂]; rw [matrixUnitsMap_add, map_add])
    (fun k c X ↦ by dsimp only [φ₂, ψ₂]; rw [matrixUnitsMap_smul, map_smul])
    (fun k X ↦ by dsimp only [φ₂, ψ₂]; rw [hE₂_compat])
    hnorm_eq hdense₁_E hdense₂_E
  let conjU : (K₁ →L[ℂ] K₁) ≃⋆ₐ[ℂ] (K₂ →L[ℂ] K₂) := conjByLinearIsometryEquiv U
  have hconj_dyad : ∀ k (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ),
      conjU (π₁ (ψ₁ k X)) = π₂ (ψ₂ k X) := fun k X ↦ by
    apply ContinuousLinearMap.ext
    have heq : ((conjU (π₁ (ψ₁ k X)) : K₂ →L[ℂ] K₂) : K₂ → K₂) =
        ((π₂ (ψ₂ k X) : K₂ →L[ℂ] K₂) : K₂ → K₂) := by
      refine Continuous.ext_on hdense₂_E (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) ?_
      intro v hv
      obtain ⟨m, Y, rfl⟩ := Set.mem_iUnion.mp hv
      obtain ⟨r, X', Y', h1X, h2X, h1Y, h2Y⟩ :=
        dyadic_common_level ψ₁ hE₁_compat ψ₂ hE₂_compat k m X Y
      change U (π₁ (ψ₁ k X) (U.symm (φ₂ m Y))) = π₂ (ψ₂ k X) (φ₂ m Y)
      have hsymm : U.symm (φ₂ m Y) = φ₁ m Y := by
        rw [← hU m Y, U.symm_apply_apply]
      rw [hsymm]
      dsimp only [φ₁, φ₂]
      rw [← h1X, ← h1Y, ← h2X, ← h2Y, hπ₁_apply, hπ₂_apply]
      dsimp only [ψ₁, ψ₂]
      rw [← matrixUnitsMap_mul (hE₁_mul r), ← matrixUnitsMap_mul (hE₂_mul r)]
      exact hU r (X' * Y')
    exact congrFun heq
  let S₁ : Set (K₁ →L[ℂ] K₁) :=
    ⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ π₁ (ψ₁ k X))
  let S₂ : Set (K₂ →L[ℂ] K₂) :=
    ⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦ π₂ (ψ₂ k X))
  have hS_img : conjU '' S₁ = S₂ := by
    ext T
    constructor
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨k, X, rfl⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨k, X, (hconj_dyad k X).symm⟩
    · intro hT
      obtain ⟨k, X, rfl⟩ := Set.mem_iUnion.mp hT
      exact ⟨π₁ (ψ₁ k X), Set.mem_iUnion.mpr ⟨k, X, rfl⟩, hconj_dyad k X⟩
  have hcomm₁ := commutant_dyadic_eq_commutant_rep π₁ ι₁ hπ₁_norm hπ₁_apply hmr₁ hdense₁_ι E₁ hce₁
    hdense₁_E
  have hcomm₂ := commutant_dyadic_eq_commutant_rep π₂ ι₂ hπ₂_norm hπ₂_apply hmr₂ hdense₂_ι E₂ hce₂
    hdense₂_E
  have hN_img : conjU '' (N₁ : Set (K₁ →L[ℂ] K₁)) = (N₂ : Set (K₂ →L[ℂ] K₂)) := by
    have h1 : (N₁ : Set (K₁ →L[ℂ] K₁)) = S₁.centralizer.centralizer := by
      calc (N₁ : Set (K₁ →L[ℂ] K₁)) = N₁.carrier := rfl
        _ = N₁.carrier.centralizer.centralizer := N₁.centralizer_centralizer'.symm
        _ = (N₁ : Set (K₁ →L[ℂ] K₁)).centralizer.centralizer := rfl
        _ = (π₁.range : Set (K₁ →L[ℂ] K₁)).centralizer.centralizer := by rw [hN₁]
        _ = S₁.centralizer.centralizer := by dsimp only [S₁, ψ₁]; rw [← hcomm₁]
    have h2 : (N₂ : Set (K₂ →L[ℂ] K₂)) = S₂.centralizer.centralizer := by
      calc (N₂ : Set (K₂ →L[ℂ] K₂)) = N₂.carrier := rfl
        _ = N₂.carrier.centralizer.centralizer := N₂.centralizer_centralizer'.symm
        _ = (N₂ : Set (K₂ →L[ℂ] K₂)).centralizer.centralizer := rfl
        _ = (π₂.range : Set (K₂ →L[ℂ] K₂)).centralizer.centralizer := by rw [hN₂]
        _ = S₂.centralizer.centralizer := by dsimp only [S₂, ψ₂]; rw [← hcomm₂]
    rw [h1, h2, image_centralizer_starAlgEquiv, image_centralizer_starAlgEquiv, hS_img]
  have hmem_iff : ∀ T : K₁ →L[ℂ] K₁, T ∈ N₁ ↔ conjU T ∈ N₂ := fun T ↦ by
    constructor
    · intro hT
      have h : conjU T ∈ (N₂ : Set (K₂ →L[ℂ] K₂)) := hN_img ▸ ⟨T, hT, rfl⟩
      exact h
    · intro hT
      have h : conjU T ∈ conjU '' (N₁ : Set (K₁ →L[ℂ] K₁)) := hN_img.symm ▸ hT
      obtain ⟨T', hT', heq⟩ := h
      exact conjU.injective heq ▸ hT'
  have hmem_symm : ∀ S : K₂ →L[ℂ] K₂, S ∈ N₂ → conjU.symm S ∈ N₁ := fun S hS ↦
    (hmem_iff (conjU.symm S)).mpr (by rwa [conjU.apply_symm_apply])
  exact ⟨{
    toFun := fun x ↦ ⟨conjU x.val, (hmem_iff x.val).mp x.property⟩
    invFun := fun y ↦ ⟨conjU.symm y.val, hmem_symm y.val y.property⟩
    left_inv := fun x ↦ Subtype.ext (conjU.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (conjU.apply_symm_apply y.val)
    map_mul' := fun x y ↦ Subtype.ext (map_mul conjU x.val y.val)
    map_add' := fun x y ↦ Subtype.ext (map_add conjU x.val y.val)
    map_smul' := fun c x ↦ Subtype.ext (map_smul conjU c x.val)
    map_star' := fun x ↦ Subtype.ext (map_star conjU x.val) }⟩

end DyadicFactorAbstract

section ConnesUniqueness

/-- Concrete `VonNeumannAlgebra` specialization of `norm_toGNS_matrixUnitsMap_sq`. -/
private lemma norm_toGNS_matrixUnitsMap_sq_vn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {N : ℕ} (hN : 0 < N) {E : Fin N → Fin N → M}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0)
    (hE_sum : ∑ i : Fin N, E i i = 1) (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖τ.toGNS (matrixUnitsMap E X)‖ ^ 2 = (N : ℝ)⁻¹ * ((Xᴴ * X).trace).re :=
  norm_toGNS_matrixUnitsMap_sq hN hτ.map_mul_comm hτ.map_one hE_star hE_mul hE_sum X

/-- Concrete `VonNeumannAlgebra` contractive conditional expectation for a matrix unit system. -/
private lemma condExp_matrixUnits_vn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {N : ℕ} (hN : 0 < N) {E : Fin N → Fin N → M}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0)
    (hE_sum : ∑ i : Fin N, E i i = 1) (a : M) :
    ∃ X : Matrix (Fin N) (Fin N) ℂ,
      ‖matrixUnitsMap E X‖ ≤ ‖a‖ ∧
      ∀ Y : Matrix (Fin N) (Fin N) ℂ,
        ‖τ.toGNS (a - matrixUnitsMap E X)‖ ≤ ‖τ.toGNS (a - matrixUnitsMap E Y)‖ :=
  ⟨condExpMatrixCoeff E τ a,
    norm_condExpMatrix_le hN hτ hE_star hE_mul hE_sum a,
    fun Y ↦ norm_toGNS_sub_condExp_le hN hτ.map_mul_comm hτ.map_one hE_star hE_mul hE_sum a Y⟩

/-- The underlying set of `gnsVonNeumannAlgebra` is the range of `τ.gnsStarAlgHom`. -/
private lemma coe_gnsVonNeumannAlgebra_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    (gnsVonNeumannAlgebra hfaith happrox : Set (τ.GNS →L[ℂ] τ.GNS)) =
      (τ.gnsStarAlgHom.range : Set (τ.GNS →L[ℂ] τ.GNS)) := by
  ext T
  let e := gnsStarAlgEquiv hfaith happrox
  constructor
  · intro hT
    refine ⟨e.symm ⟨T, hT⟩, ?_⟩
    exact (gnsStarAlgEquiv_apply hfaith happrox (e.symm ⟨T, hT⟩)).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨T, hT⟩))
  · rintro ⟨a, rfl⟩
    exact (gnsStarAlgEquiv_apply hfaith happrox a) ▸ (e a).property

/-- **Connes's uniqueness theorem for injective Type $\mathrm{II}_1$ factors**: any two injective
Type $\mathrm{II}_1$ factors acting on separable complex Hilbert spaces are $*$-isomorphic. -/
theorem connes_injective_typeII1_factor_unique_aux.{u, v}
    {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [SeparableSpace H₁]
    {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [SeparableSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (h₁ : M₁.IsInjective) (h₂ : M₂.IsInjective)
    {D₁ : M₁ → ℝ≥0∞} {D₂ : M₂ → ℝ≥0∞}
    (hT₁ : StarProjection.IsTypeII1Factor M₁ D₁)
    (hT₂ : StarProjection.IsTypeII1Factor M₂ D₂) :
    Nonempty (M₁ ≃⋆ₐ[ℂ] M₂) := by
  obtain ⟨τ₁, hτ₁, hfaith₁, hτ₁_proj, happrox₁⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT₁
  obtain ⟨τ₂, hτ₂, hfaith₂, hτ₂_proj, happrox₂⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT₂
  obtain ⟨E₁, hE₁_star, hE₁_mul, hE₁_sum, hE₁_compat, hE₁_dense⟩ :=
    exists_canonical_dyadic_tower h₁ hT₁ hτ₁ hτ₁_proj happrox₁
  obtain ⟨E₂, hE₂_star, hE₂_mul, hE₂_sum, hE₂_compat, hE₂_dense⟩ :=
    exists_canonical_dyadic_tower h₂ hT₂ hτ₂ hτ₂_proj happrox₂
  have hnorm_eq : ∀ k (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ),
      ‖τ₁.toGNS (matrixUnitsMap (E₁ k) X)‖ = ‖τ₂.toGNS (matrixUnitsMap (E₂ k) X)‖ := fun k X ↦ by
    have h1 := norm_toGNS_matrixUnitsMap_sq_vn hτ₁ (by positivity)
      (hE₁_star k) (hE₁_mul k) (hE₁_sum k) X
    have h2 := norm_toGNS_matrixUnitsMap_sq_vn hτ₂ (by positivity)
      (hE₂_star k) (hE₂_mul k) (hE₂_sum k) X
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)
  obtain ⟨e_gns⟩ := starAlgEquiv_of_dyadic_towers
    (gnsVonNeumannAlgebra hfaith₁ happrox₁) (gnsVonNeumannAlgebra hfaith₂ happrox₂)
    τ₁.gnsStarAlgHom τ₁.toGNS (coe_gnsVonNeumannAlgebra_eq hfaith₁ happrox₁)
    (fun a ↦ (norm_gnsStarAlgHom hfaith₁ a).le)
    (gnsStarAlgHom_apply_toGNS τ₁) (norm_toGNS_mul_right_vn hτ₁) τ₁.denseRange_toGNS
    E₁ hE₁_mul hE₁_compat
    (fun k a ↦ condExp_matrixUnits_vn hτ₁ (by positivity) (hE₁_star k) (hE₁_mul k) (hE₁_sum k) a)
    hE₁_dense
    τ₂.gnsStarAlgHom τ₂.toGNS (coe_gnsVonNeumannAlgebra_eq hfaith₂ happrox₂)
    (fun a ↦ (norm_gnsStarAlgHom hfaith₂ a).le)
    (gnsStarAlgHom_apply_toGNS τ₂) (norm_toGNS_mul_right_vn hτ₂) τ₂.denseRange_toGNS
    E₂ hE₂_mul hE₂_compat
    (fun k a ↦ condExp_matrixUnits_vn hτ₂ (by positivity) (hE₂_star k) (hE₂_mul k) (hE₂_sum k) a)
    hE₂_dense
    hnorm_eq
  exact ⟨(gnsStarAlgEquiv hfaith₁ happrox₁).trans
    (e_gns.trans (gnsStarAlgEquiv hfaith₂ happrox₂).symm)⟩

end ConnesUniqueness

end VonNeumannAlgebra
