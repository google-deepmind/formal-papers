module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import PaperLib.Combinatorics.HypergraphRegularity.SimplexRemoval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof of the Uniform Finite-Field Linear-System Removal Lemma

This module proves `Matrix.uniform_finiteField_linear_removal_proof` by reducing homogeneous
linear-system removal over an arbitrary finite field `F` to the universe-polymorphic
`(m - 1)`-uniform `m`-simplex hypergraph removal lemma
(`HypergraphRegularity.Loeb.simplex_removal`).

## Proof overview

Given `A : Matrix (Fin k) (Fin m) F`, let `W := LinearMap.ker A.mulVecLin` and
`d := Module.finrank F W ≥ m - k`:

1. **`d = 0`**: fewer than `1` solution exists, so `X' := X` works.
2. **`d = 1`**: at most `ε * |F|` solutions exist; deleting the `0`-th coordinates of all solutions
   from `X 0` eliminates every solution.
3. **`d ≥ 2` with a coloop `j₀`** (`∀ w ∈ W, w j₀ = 0`): either `ε₁ * |F| < 1` (forcing `0`
   solutions) or removing `{0}` from `X j₀` eliminates every solution.
4. **`d ≥ 2` with no coloop**: the coordinate-vanishing hyperplanes `W_j = ker (coord j)` span `W`
   and each has dimension `d - 1`. Choosing linear equivalences `φ j : (Fin (d - 1) → F) ≃ₗ[F] W_j`,
   the sum map `M : (Fin m → V) →ₗ[F] W` is surjective with uniform fibers, and its `j`-th
   coordinate is independent of `v j`. Applying `simplex_removal` at `(k := m, r := m - 1)` and
   thresholding fiberwise bad-set densities yields the desired pruned family `X'`.
-/

open Finset Set HypergraphRegularity.Loeb

namespace Matrix

private lemma exists_subset_of_zero_solutions {k m : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin k) (Fin m) F) (X : Fin m → Finset F)
    (hzero : (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) < 1) :
    ∃ X' : Fin m → Finset F, (∀ j, X' j ⊆ X j) ∧
      (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
      ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 := by
  have hcard0 : #{x ∈ Fintype.piFinset X | A.mulVec x = 0} = 0 := by
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hzero)
  refine ⟨X, fun _ ↦ Finset.Subset.rfl, fun j ↦ ?_, fun x hx hAx ↦ ?_⟩
  · rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hmem : x ∈ ({x ∈ Fintype.piFinset X | A.mulVec x = 0} : Finset (Fin m → F)) :=
      Finset.mem_filter.mpr ⟨hx, hAx⟩
    have hpos : 0 < #{x ∈ Fintype.piFinset X | A.mulVec x = 0} := Finset.card_pos.mpr ⟨x, hmem⟩
    omega

private lemma exists_subset_of_finrank_one {k m : ℕ} (hm : 1 ≤ m) {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin k) (Fin m) F)
    (X : Fin m → Finset F)
    (hsol : (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤ ε * (Fintype.card F : ℝ)) :
    ∃ X' : Fin m → Finset F, (∀ j, X' j ⊆ X j) ∧
      (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
      ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 := by
  let S : Finset (Fin m → F) := {x ∈ Fintype.piFinset X | A.mulVec x = 0}
  let j₀ : Fin m := ⟨0, hm⟩
  let R : Finset F := S.image (fun x ↦ x j₀)
  let X' : Fin m → Finset F := fun j ↦ if j = j₀ then X j₀ \ R else X j
  refine ⟨X', ?_, ?_, ?_⟩
  · intro j
    dsimp only [X']
    split_ifs with hj
    · subst hj; exact Finset.sdiff_subset
    · exact Finset.Subset.rfl
  · intro j
    dsimp only [X']
    split_ifs with hj
    · subst hj
      have hsub : X j₀ \ (X j₀ \ R) ⊆ R := by
        intro a ha
        simp only [Finset.mem_sdiff, not_and, not_not] at ha
        exact ha.2 ha.1
      have hle : (#(X j₀ \ (X j₀ \ R)) : ℝ) ≤ (#S : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      exact hle.trans hsol
    · rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
      positivity
  · intro x hx hAx
    have hxX : x ∈ Fintype.piFinset X := by
      rw [Fintype.mem_piFinset] at hx ⊢
      intro j
      have hj := hx j
      dsimp only [X'] at hj
      split_ifs at hj with hjj
      · subst hjj; exact Finset.sdiff_subset hj
      · exact hj
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxX, hAx⟩
    have hxR : x j₀ ∈ R := Finset.mem_image_of_mem (fun y : Fin m → F ↦ y j₀) hxS
    have hx0 := Fintype.mem_piFinset.mp hx j₀
    simp only [X', ↓reduceIte, Finset.mem_sdiff] at hx0
    exact hx0.2 hxR

private lemma iSup_ker_coord_eq_top {m : ℕ} {F : Type*} [Field F]
    {W : Submodule F (Fin m → F)} [Module.Finite F W]
    (hd2 : 2 ≤ Module.finrank F W)
    (hnocoloop : ∀ j : Fin m, ∃ w : W, w.val j ≠ 0) :
    (⨆ j : Fin m, LinearMap.ker ((LinearMap.proj j).comp W.subtype)) = ⊤ := by
  let coord : Fin m → W →ₗ[F] F := fun j ↦ (LinearMap.proj j).comp W.subtype
  let Wj : Fin m → Submodule F W := fun j ↦ LinearMap.ker (coord j)
  have hsurj : ∀ j : Fin m, Function.Surjective (coord j) := by
    intro j a
    obtain ⟨w, hw⟩ := hnocoloop j
    refine ⟨(a * (w.val j)⁻¹) • w, ?_⟩
    simp [coord, hw]
  have hfin_Wj : ∀ j : Fin m, Module.finrank F (Wj j) = Module.finrank F W - 1 := by
    intro j
    have hrn := LinearMap.finrank_range_add_finrank_ker (coord j)
    have hrng : Module.finrank F (LinearMap.range (coord j)) = 1 := by
      rw [LinearMap.range_eq_top.mpr (hsurj j), finrank_top, Module.finrank_self]
    change Module.finrank F (LinearMap.range (coord j)) + Module.finrank F (Wj j) = _ at hrn
    omega
  by_contra hne
  let S : Submodule F W := ⨆ j : Fin m, Wj j
  have hfin_lt : Module.finrank F S < Module.finrank F W := by
    simpa [finrank_top] using Submodule.finrank_lt hne
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hle : Module.finrank F W ≤ m := by
      simpa [Module.finrank_pi] using Submodule.finrank_le W
    omega
  let j₀ : Fin m := ⟨0, hm_pos⟩
  have hfin_ge : Module.finrank F W - 1 ≤ Module.finrank F S := by
    rw [← hfin_Wj j₀]
    exact Submodule.finrank_mono (le_iSup Wj j₀)
  have hfin_eq : Module.finrank F S = Module.finrank F W - 1 := by omega
  have hall_eq : ∀ j : Fin m, Wj j = S := fun j ↦
    Submodule.eq_of_le_of_finrank_eq (le_iSup Wj j) (by rw [hfin_Wj j, hfin_eq])
  have hne_bot : Wj j₀ ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank F (Wj j₀) = 0 := by rw [hbot, finrank_bot]
    rw [hfin_Wj j₀] at h0
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  apply hw_ne
  apply Subtype.ext
  funext j
  have hwj : w ∈ Wj j := by
    rw [hall_eq j, ← hall_eq j₀]
    exact hw_mem
  exact LinearMap.mem_ker.mp hwj

/-- Canonical bijection between coordinates `Fin m` and `(m - 1)`-subsets of `Fin m`, sending `j`
to `Finset.univ.erase j`. -/
private noncomputable def finEquivErase {m : ℕ} (hm : 1 ≤ m) :
    Fin m ≃ {e : Finset (Fin m) // e.card = m - 1} := by
  classical
  have hcard_erase : ∀ j : Fin m, (Finset.univ.erase j).card = m - 1 := fun j ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hex_miss : ∀ e : {e : Finset (Fin m) // e.card = m - 1},
      ∃! j : Fin m, Finset.univ.erase j = e.val := by
    intro e
    have hcard_sdiff : (Finset.univ \ e.val).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, e.property]
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_sdiff
    refine ⟨j, ?_, ?_⟩
    · ext i
      have hi : i ∉ e.val ↔ i = j := by
        have h1 : i ∈ Finset.univ \ e.val ↔ i = j := by rw [hj, Finset.mem_singleton]
        simpa [Finset.mem_sdiff] using h1
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hij : i = j
      · subst hij
        simp [hi.mpr rfl]
      · have hmem : i ∈ e.val := by
          by_contra hnot
          exact hij (hi.mp hnot)
        simp [hij, hmem]
    · intro j' hj'
      have h1 : j' ∈ Finset.univ \ e.val := by
        rw [Finset.mem_sdiff, ← hj']
        simp
      rw [hj, Finset.mem_singleton] at h1
      exact h1
  exact
    { toFun := fun j ↦ ⟨Finset.univ.erase j, hcard_erase j⟩
      invFun := fun e ↦ (hex_miss e).choose
      left_inv := fun j ↦ by
        have huniq := (hex_miss ⟨Finset.univ.erase j, hcard_erase j⟩).choose_spec.2
        exact (huniq j rfl).symm
      right_inv := fun e ↦ Subtype.ext (hex_miss e).choose_spec.1 }

/-- Main Case 4 (`2 ≤ d ≤ m` with no coloop): reduce finite-field linear-system removal to
`(m - 1)`-uniform `m`-simplex removal over `V = Fin (d - 1) → F`. -/
private theorem exists_subset_of_no_coloop.{u} {k m : ℕ}
    {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {ε δ_s : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin k) (Fin m) F) (X : Fin m → Finset F)
    (hd2 : 2 ≤ Module.finrank F (LinearMap.ker A.mulVecLin))
    (hcoloop : ∀ j : Fin m, ∃ w : LinearMap.ker A.mulVecLin, w.val j ≠ 0)
    (hsol_d : (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤
      δ_s * (Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.ker A.mulVecLin))
    (hsimplex : ∀ {V : Type u} [Fintype V] [Nonempty V]
      (E : {e : Finset (Fin m) // e.card = m - 1} → Set (Fin m → V)),
      (∀ e, IsDep e.val (E e)) →
      (((⋂ e, E e).ncard : ℝ) ≤ δ_s * (Fintype.card V : ℝ) ^ m) →
      ∃ E' : {e : Finset (Fin m) // e.card = m - 1} → Set (Fin m → V),
        (∀ e, IsDep e.val (E' e)) ∧
        (∀ e, E' e ⊆ E e) ∧
        (∀ e, (((E e \ E' e).ncard : ℝ) ≤ (ε / (m : ℝ)) * (Fintype.card V : ℝ) ^ m)) ∧
        (⋂ e, E' e) = ∅) :
    ∃ X' : Fin m → Finset F, (∀ j, X' j ⊆ X j) ∧
      (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
      ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 := by
  classical
  let q : ℕ := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let W : Submodule F (Fin m → F) := LinearMap.ker A.mulVecLin
  let d : ℕ := Module.finrank F W
  have hd2' : 2 ≤ d := hd2
  have hd_le_m : d ≤ m := by
    simpa [d] using Submodule.finrank_le W
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let coord : Fin m → W →ₗ[F] F := fun j ↦ (LinearMap.proj j).comp W.subtype
  let Wj : Fin m → Submodule F W := fun j ↦ LinearMap.ker (coord j)
  have hsurj_coord : ∀ j : Fin m, Function.Surjective (coord j) := by
    intro j a
    obtain ⟨w, hw⟩ := hcoloop j
    refine ⟨(a * (w.val j)⁻¹) • w, ?_⟩
    simp [coord, hw]
  have hfin_Wj : ∀ j : Fin m, Module.finrank F (Wj j) = d - 1 := by
    intro j
    have hrn := LinearMap.finrank_range_add_finrank_ker (coord j)
    have hrng : Module.finrank F (LinearMap.range (coord j)) = 1 := by
      rw [LinearMap.range_eq_top.mpr (hsurj_coord j), finrank_top, Module.finrank_self]
    change Module.finrank F (LinearMap.range (coord j)) + Module.finrank F (Wj j) = d at hrn
    omega
  have hiSup_top : (⨆ j : Fin m, Wj j) = ⊤ := iSup_ker_coord_eq_top hd2 hcoloop
  let V : Type u := Fin (d - 1) → F
  have hV_card : Fintype.card V = q ^ (d - 1) := by simp [V, q]
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by rw [hV_card]; positivity
  have hfin_V : Module.finrank F V = d - 1 := by simp [V]
  let φ : ∀ j : Fin m, V ≃ₗ[F] Wj j := fun j ↦
    LinearEquiv.ofFinrankEq V (Wj j) (by rw [hfin_V, hfin_Wj j])
  -- Construct the surjective coordinate-sum map `M : (Fin m → V) →ₗ[F] W`.
  let M : (Fin m → V) →ₗ[F] W :=
    { toFun := fun v ↦ ∑ j : Fin m, (φ j (v j) : W)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add, Submodule.coe_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        simp only [Pi.smul_apply, map_smul, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum] }
  have hM_surj : Function.Surjective M := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hiSup_top]
    refine iSup_le fun j ↦ ?_
    intro w hw
    refine ⟨(Pi.single j ((φ j).symm ⟨w, hw⟩) : Fin m → V), ?_⟩
    change (∑ i : Fin m, (φ i ((Pi.single j ((φ j).symm ⟨w, hw⟩) : Fin m → V) i) : W)) = w
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Section and product equivalence `W × ker M ≃ (Fin m → V)` giving uniform fiber sizes.
  choose sec hsec using hM_surj
  let eProd : W × LinearMap.ker M ≃ (Fin m → V) :=
    { toFun := fun p ↦ sec p.1 + p.2.val
      invFun := fun v ↦ (M v, ⟨v - sec (M v), by simp [map_sub, hsec]⟩)
      left_inv := fun ⟨w, ⟨z, hz⟩⟩ ↦ by
        have hMz : M z = 0 := LinearMap.mem_ker.mp hz
        ext
        · simp [map_add, hsec, hMz]
        · simp [map_add, hsec, hMz]
      right_inv := fun v ↦ by simp }
  let Kcard : ℕ := Fintype.card (LinearMap.ker M)
  have hW_card : Fintype.card W = q ^ d := by
    simpa [q, d] using Module.card_eq_pow_finrank (K := F) (V := W)
  have hVm_card : (Fintype.card V) ^ m = q ^ d * Kcard := by
    have h1 : Fintype.card (Fin m → V) = Fintype.card (W × LinearMap.ker M) :=
      Fintype.card_congr eProd.symm
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, hW_card] at h1
    exact h1
  let Fw : W → Set (Fin m → V) := fun w ↦ {v | M v = w}
  have hFw_ncard : ∀ w : W, (Fw w).ncard = Kcard := by
    intro w
    let eF : LinearMap.ker M ≃ ↥(Fw w) :=
      { toFun := fun z ↦ ⟨sec w +
          z.val, by simp [Fw, map_add, hsec, LinearMap.mem_ker.mp z.property]⟩
        invFun := fun v ↦
          ⟨v.val - sec w, by
            have hv : M v.val = w := v.property
            simp [LinearMap.mem_ker, map_sub, hv, hsec]⟩
        left_inv := fun z ↦ by ext; simp
        right_inv := fun v ↦ by ext; simp }
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    have h1 : Fintype.card ↥(Fw w).toFinset = Fintype.card ↥(Fw w) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ Set.mem_toFinset)
    rw [h1]
    exact (Fintype.card_congr eF).symm
  -- Coordinate function `f j v = (M v).1 j` depends only on `Finset.univ.erase j`.
  let f : Fin m → (Fin m → V) → F := fun j v ↦ (M v).val j
  have hf_eq_erase : ∀ j v, f j v = ∑ i ∈ Finset.univ.erase j, ((φ i (v i) : W).val j) := by
    intro j v
    have hsum : (M v).val j = ∑ i : Fin m, ((φ i (v i) : W).val j) := by
      change (∑ i : Fin m, (φ i (v i) : W)).val j = _
      rw [Submodule.coe_sum, Finset.sum_apply]
    have hzero : ((φ j (v j) : W).val j) = 0 := LinearMap.mem_ker.mp (φ j (v j)).property
    dsimp only [f]
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hzero, zero_add]
  have hf_dep : ∀ j (v₁ v₂ : Fin m → V),
      (∀ i ∈ Finset.univ.erase j, v₁ i = v₂ i) → f j v₁ = f j v₂ := by
    intro j v₁ v₂ h
    rw [hf_eq_erase, hf_eq_erase]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]
  let eEquiv : Fin m ≃ {e : Finset (Fin m) // e.card = m - 1} := finEquivErase hm1
  -- Define the `(m - 1)`-uniform hypergraph `E` and count its `m`-simplices `⋂ e, E e`.
  let E : {e : Finset (Fin m) // e.card = m - 1} → Set (Fin m → V) :=
    fun e ↦ {v | f (eEquiv.symm e) v ∈ X (eEquiv.symm e)}
  have hE_dep : ∀ e, IsDep e.val (E e) := by
    intro e v₁ v₂ hv
    have he1 : e.val = Finset.univ.erase (eEquiv.symm e) := by
      have h1 := eEquiv.apply_symm_apply e
      exact (congrArg Subtype.val h1).symm
    rw [he1] at hv
    simp only [E, Set.mem_ofPred, hf_dep (eEquiv.symm e) v₁ v₂ hv]
  let S_sol : Finset (Fin m → F) := {x ∈ Fintype.piFinset X | A.mulVec x = 0}
  have hInterE_ncard : (⋂ e, E e).ncard = #S_sol * Kcard := by
    let SW : Finset W := Finset.univ.filter (fun w : W ↦ w.val ∈ Fintype.piFinset X)
    have hSW_card : #SW = #S_sol := by
      refine Finset.card_bij (fun (w : W) _ ↦ w.val) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, LinearMap.mem_ker.mp w.property⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact ⟨⟨x, LinearMap.mem_ker.mpr hx'.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1⟩, rfl⟩
    have hInter_eq :
        (⋂ e, E e) = eProd '' (↑(SW ×ˢ (Finset.univ : Finset (LinearMap.ker M)))) := by
      ext v
      constructor
      · intro hv
        have hMv : M v ∈ SW := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
          have hj := Set.mem_iInter.mp hv (eEquiv j)
          simpa [E, f] using hj
        refine ⟨eProd.symm v, ?_, eProd.apply_symm_apply v⟩
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true]
        exact hMv
      · rintro ⟨⟨w, z⟩, hp, rfl⟩
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ,
          and_true] at hp
        have hwX : w.val ∈ Fintype.piFinset X := (Finset.mem_filter.mp hp).2
        refine Set.mem_iInter.mpr fun e ↦ ?_
        have hMe : M (eProd (w, z)) = w := by
          simp [eProd, map_add, hsec, LinearMap.mem_ker.mp z.property]
        simp only [E, Set.mem_ofPred, f, hMe]
        exact Fintype.mem_piFinset.mp hwX (eEquiv.symm e)
    rw [hInter_eq, Set.ncard_image_of_injective _ eProd.injective, Set.ncard_coe_finset,
      Finset.card_product, Finset.card_univ, hSW_card]
  have hInterE_bound : (((⋂ e, E e).ncard : ℝ) ≤ δ_s * (Fintype.card V : ℝ) ^ m) := by
    have hVmR : ((Fintype.card V : ℝ) ^ m) = (q : ℝ) ^ d * (Kcard : ℝ) := by
      exact_mod_cast hVm_card
    rw [hInterE_ncard, Nat.cast_mul, hVmR]
    calc (#S_sol : ℝ) * (Kcard : ℝ)
        ≤ (δ_s * (q : ℝ) ^ d) * (Kcard : ℝ) :=
          mul_le_mul_of_nonneg_right hsol_d (Nat.cast_nonneg _)
      _ = δ_s * ((q : ℝ) ^ d * (Kcard : ℝ)) := by ring
  -- Apply simplex removal to obtain `E'` with `⋂ e, E' e = ∅`.
  obtain ⟨E', hE'_dep, hE'_sub, hE'_diff, hE'_empty⟩ :=
    hsimplex E hE_dep hInterE_bound
  -- Threshold fiberwise bad-set densities to define `X'`.
  let D : Fin m → Set (Fin m → V) := fun j ↦ E (eEquiv j) \ E' (eEquiv j)
  let thresh : ℝ := ((Fintype.card V : ℝ) ^ m) / ((m : ℝ) * (q : ℝ))
  let X' : Fin m → Finset F := fun j ↦
    (X j).filter (fun a ↦ (((D j ∩ {v | f j v = a}).ncard : ℝ) < thresh))
  refine ⟨X', fun j ↦ Finset.filter_subset _ _, ?_, ?_⟩
  · -- Deletion bound `#(X j \ X' j) ≤ ε * q`.
    intro j
    let T : Finset F := X j \ X' j
    have hT_ge : ∀ a ∈ T, thresh ≤ ((D j ∩ {v | f j v = a}).ncard : ℝ) := by
      intro a ha
      have ha1 := Finset.mem_sdiff.mp ha
      have hnot : ¬ (((D j ∩ {v | f j v = a}).ncard : ℝ) < thresh) := fun hlt ↦
        ha1.2 (Finset.mem_filter.mpr ⟨ha1.1, hlt⟩)
      exact not_lt.mp hnot
    have hsum_le_D : ∑ a ∈ T, (D j ∩ {v | f j v = a}).ncard ≤ (D j).ncard := by
      have hfin : ∀ a : F,
          (D j ∩ {v | f j v = a}).ncard = #(D j ∩ {v | f j v = a}).toFinset :=
        fun a ↦ Set.ncard_eq_toFinset_card' _
      simp_rw [hfin]
      rw [Set.ncard_eq_toFinset_card' (D j)]
      have hdisj : Set.PairwiseDisjoint (↑T : Set F)
          (fun a ↦ (D j ∩ {v | f j v = a}).toFinset) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv1 hv2
        rw [Set.mem_toFinset] at hv1 hv2
        exact hne (hv1.2.symm.trans hv2.2)
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun v hv ↦ ?_
      rw [Finset.mem_biUnion] at hv
      obtain ⟨_, _, hvm⟩ := hv
      rw [Set.mem_toFinset] at hvm ⊢
      exact hvm.1
    have hmul_le : (#T : ℝ) * thresh ≤ (ε / (m : ℝ)) * (Fintype.card V : ℝ) ^ m := by
      calc (#T : ℝ) * thresh
          = ∑ _a ∈ T, thresh := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ T, ((D j ∩ {v | f j v = a}).ncard : ℝ) := Finset.sum_le_sum hT_ge
        _ ≤ ((D j).ncard : ℝ) := by exact_mod_cast hsum_le_D
        _ ≤ (ε / (m : ℝ)) * (Fintype.card V : ℝ) ^ m := hE'_diff (eEquiv j)
    have hVm_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ m := pow_pos hV_pos m
    dsimp only [thresh] at hmul_le
    have h1 : (#T : ℝ) * ((Fintype.card V : ℝ) ^ m / (m : ℝ)) ≤
        (ε * (q : ℝ)) * ((Fintype.card V : ℝ) ^ m / (m : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_right hmul_le hq_pos.le
      have hl : (#T : ℝ) * ((Fintype.card V : ℝ) ^ m / ((m : ℝ) * (q : ℝ))) * (q : ℝ) =
          (#T : ℝ) * ((Fintype.card V : ℝ) ^ m / (m : ℝ)) := by
        field_simp [hm_pos.ne', hq_pos.ne']
      have hr : (ε / (m : ℝ)) * (Fintype.card V : ℝ) ^ m * (q : ℝ) =
          (ε * (q : ℝ)) * ((Fintype.card V : ℝ) ^ m / (m : ℝ)) := by
        field_simp [hm_pos.ne']
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  · -- No solution in `Fintype.piFinset X'`.
    intro x hx hAx
    let w : W := ⟨x, LinearMap.mem_ker.mpr hAx⟩
    -- For each `j`, `B j := D j ∩ {v | f j v = x j}` is `IsDep (univ.erase j)`, giving
    -- `|B j| = |B j ∩ Fw w| * |V|`, hence `|B j ∩ Fw w| < |Fw w| / m`.
    have hbad_lt : ∀ j : Fin m,
        (((D j ∩ Fw w).ncard : ℝ) < ((Fw w).ncard : ℝ) / (m : ℝ)) := by
      intro j
      let B : Set (Fin m → V) := D j ∩ {v | f j v = x j}
      have hB_dep : IsDep (Finset.univ.erase j) B := by
        have hD_dep : IsDep (Finset.univ.erase j) (D j) :=
          (hE_dep (eEquiv j)).sdiff (hE'_dep (eEquiv j))
        have hf_set_dep : IsDep (Finset.univ.erase j) {v | f j v = x j} := fun v₁ v₂ hv ↦ by
          simp only [Set.mem_ofPred, hf_dep j v₁ v₂ hv]
        exact hD_dep.inter hf_set_dep
      have hBFw_eq : B ∩ Fw w = D j ∩ Fw w := by
        ext v
        simp only [B, Fw, Set.mem_inter_iff, Set.mem_ofPred]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by simp [f, h2, w]⟩, h2⟩
      have hB_card : B.ncard = (B ∩ Fw w).ncard * Fintype.card V := by
        let rem : (Fin m → V) → W :=
          fun v ↦ w - ∑ i ∈ Finset.univ.erase j, (φ i (v i) : W)
        have hrem_mem : ∀ v ∈ B, rem v ∈ Wj j := by
          intro v hv
          rw [LinearMap.mem_ker]
          change (rem v).val j = 0
          have hsub : (rem v).val j =
              w.val j - ∑ i ∈ Finset.univ.erase j, ((φ i (v i) : W).val j) := by
            simp [rem, Finset.sum_apply]
          rw [hsub, ← hf_eq_erase j v, hv.2]
          exact sub_self (x j)
        let toBFw : ↥B → ↥(B ∩ Fw w) × V := fun ⟨v, hv⟩ ↦
          let tStar : V := (φ j).symm ⟨rem v, hrem_mem v hv⟩
          let u : Fin m → V := Function.update v j tStar
          have hu_eq : ∀ i ∈ Finset.univ.erase j, u i = v i := fun i hi ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hi) tStar v
          have huB : u ∈ B := (hB_dep u v hu_eq).mpr hv
          have huFw : u ∈ Fw w := by
            change M u = w
            have hM_u : M u =
                (φ j (u j) : W) + ∑ i ∈ Finset.univ.erase j, (φ i (u i) : W) :=
              (Finset.add_sum_erase Finset.univ
                (fun i ↦ (φ i (u i) : W)) (Finset.mem_univ j)).symm
            have hsum_eq : ∑ i ∈ Finset.univ.erase j, (φ i (u i) : W) =
                ∑ i ∈ Finset.univ.erase j, (φ i (v i) : W) :=
              Finset.sum_congr rfl fun i hi ↦ by rw [hu_eq i hi]
            have hφu : (φ j (u j) : W) = rem v := by
              have huj : u j = tStar := Function.update_self j tStar v
              rw [huj]
              change (φ j ((φ j).symm ⟨rem v, hrem_mem v hv⟩) : W) = rem v
              simp
            rw [hM_u, hsum_eq, hφu]
            simp [rem]
          (⟨u, ⟨huB, huFw⟩⟩, v j)
        let invBFw : ↥(B ∩ Fw w) × V → ↥B := fun ⟨⟨u, hu⟩, t⟩ ↦
          ⟨Function.update u j t,
            (hB_dep (Function.update u j t) u fun i hi ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hi) t u).mpr hu.1⟩
        let eB : ↥B ≃ ↥(B ∩ Fw w) × V :=
          { toFun := toBFw
            invFun := invBFw
            left_inv := fun ⟨v, hv⟩ ↦ by
              apply Subtype.ext
              simp [toBFw, invBFw]
            right_inv := fun ⟨⟨u, hu⟩, t⟩ ↦ by
              apply Prod.ext
              · apply Subtype.ext
                apply funext
                intro i
                by_cases hi : i = j
                · subst hi
                  simp only [toBFw, invBFw, Function.update_self]
                  have hsum_eq : ∑ k ∈ Finset.univ.erase i,
                      (φ k (Function.update u i t k) : W) =
                      ∑ k ∈ Finset.univ.erase i, (φ k (u k) : W) :=
                    Finset.sum_congr rfl fun k hk ↦ by
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
                  have hMu : M u = w := hu.2
                  have hrem_eq : rem (Function.update u i t) = (φ i (u i) : W) := by
                    dsimp only [rem]
                    rw [hsum_eq, ← hMu]
                    have hsplit : M u = (φ i (u i) : W) +
                        ∑ k ∈ Finset.univ.erase i, (φ k (u k) : W) :=
                      (Finset.add_sum_erase Finset.univ (fun k ↦ (φ k (u k) : W))
                        (Finset.mem_univ i)).symm
                    rw [hsplit, add_sub_cancel_right]
                  have hupdB : Function.update u i t ∈ B :=
                    (hB_dep (Function.update u i t) u fun k hk ↦
                      Function.update_of_ne (Finset.ne_of_mem_erase hk) t u).mpr hu.1
                  have hsub_eq : (⟨rem (Function.update u i t),
                      hrem_mem (Function.update u i t) hupdB⟩ : Wj i) = φ i (u i) :=
                    Subtype.ext hrem_eq
                  rw [hsub_eq, LinearEquiv.symm_apply_apply]
                · simp [toBFw, invBFw, Function.update_of_ne hi]
              · simp [toBFw, invBFw] }
        rw [Set.ncard_eq_toFinset_card' B, Set.ncard_eq_toFinset_card' (B ∩ Fw w),
          ← Fintype.card_coe, ← Fintype.card_coe]
        have hc1 : Fintype.card ↥B.toFinset = Fintype.card ↥B :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ Set.mem_toFinset)
        have hc2 : Fintype.card ↥(B ∩ Fw w).toFinset = Fintype.card ↥(B ∩ Fw w) :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ Set.mem_toFinset)
        rw [hc1, hc2, Fintype.card_congr eB, Fintype.card_prod]
      have hxj : x j ∈ X' j := Fintype.mem_piFinset.mp hx j
      have hB_lt : (B.ncard : ℝ) < thresh := (Finset.mem_filter.mp hxj).2
      have hFw_mul_V : ((Fw w).ncard : ℝ) * (Fintype.card V : ℝ) * (q : ℝ) =
          (Fintype.card V : ℝ) ^ m := by
        rw [hFw_ncard w]
        have hnat : Kcard * Fintype.card V * q = (Fintype.card V) ^ m := by
          rw [hVm_card, hV_card]
          have hpow : q ^ (d - 1) * q = q ^ d := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
          calc Kcard * q ^ (d - 1) * q = Kcard * (q ^ (d - 1) * q) := by ring
            _ = Kcard * q ^ d := by rw [hpow]
            _ = q ^ d * Kcard := mul_comm _ _
        exact_mod_cast hnat
      have hlt_mul : ((D j ∩ Fw w).ncard : ℝ) * (Fintype.card V : ℝ) <
          (((Fw w).ncard : ℝ) / (m : ℝ)) * (Fintype.card V : ℝ) := by
        rw [← hBFw_eq]
        have hcast : ((B ∩ Fw w).ncard : ℝ) * (Fintype.card V : ℝ) = (B.ncard : ℝ) := by
          exact_mod_cast hB_card.symm
        rw [hcast]
        refine hB_lt.trans_eq ?_
        dsimp only [thresh]
        rw [← hFw_mul_V]
        field_simp [hm_pos.ne', hq_pos.ne']
      exact lt_of_mul_lt_mul_right hlt_mul hV_pos.le
    -- Union bound over `j : Fin m` shows `⋃ j, D j ∩ Fw w` is strictly smaller than `Fw w`.
    have hunion_lt : ((⋃ j : Fin m, (D j ∩ Fw w)).ncard : ℝ) < ((Fw w).ncard : ℝ) := by
      have hfin_le :
          (⋃ j : Fin m, (D j ∩ Fw w)).ncard ≤ ∑ j : Fin m, (D j ∩ Fw w).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        have heq : (⋃ j : Fin m, (D j ∩ Fw w)).toFinset =
            Finset.univ.biUnion (fun j : Fin m ↦ (D j ∩ Fw w).toFinset) := by
          ext v; simp
        rw [heq]
        refine (Finset.card_biUnion_le).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ ↦ (Set.ncard_eq_toFinset_card' _).symm
      calc ((⋃ j : Fin m, (D j ∩ Fw w)).ncard : ℝ)
          ≤ ∑ j : Fin m, ((D j ∩ Fw w).ncard : ℝ) := by exact_mod_cast hfin_le
        _ < ∑ _j : Fin m, (((Fw w).ncard : ℝ) / (m : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty
              ⟨⟨0, hm1⟩, Finset.mem_univ _⟩ (fun j _ ↦ hbad_lt j)
        _ = ((Fw w).ncard : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ _ hm_pos.ne'
    -- Extract a surviving tuple `v ∈ Fw w \ ⋃ j, D j ∩ Fw w`, contradicting `⋂ e, E' e = ∅`.
    have hex_v : ∃ v ∈ Fw w, v ∉ ⋃ j : Fin m, (D j ∩ Fw w) := by
      by_contra hno
      push Not at hno
      have hsub : Fw w ⊆ ⋃ j : Fin m, (D j ∩ Fw w) := hno
      have hle : ((Fw w).ncard : ℝ) ≤ ((⋃ j : Fin m, (D j ∩ Fw w)).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
      linarith
    obtain ⟨v, hvFw, hvNot⟩ := hex_v
    have hv_in : v ∈ ⋂ e, E' e := by
      refine Set.mem_iInter.mpr fun e ↦ ?_
      let j : Fin m := eEquiv.symm e
      have hvE : v ∈ E e := by
        have hMv : M v = w := hvFw
        have hxj : x j ∈ X j := Finset.filter_subset _ _ (Fintype.mem_piFinset.mp hx j)
        simp only [E, Set.mem_ofPred, f, hMv]
        exact hxj
      have hvNotD : v ∉ D j := fun hDj ↦ hvNot (Set.mem_iUnion.mpr ⟨j, hDj, hvFw⟩)
      by_contra hnotE'
      apply hvNotD
      have he_eq : eEquiv j = e := eEquiv.apply_symm_apply e
      rw [show D j = E e \ E' e by simp [D, he_eq]]
      exact ⟨hvE, hnotE'⟩
    rw [hE'_empty] at hv_in
    exact hv_in

public section

/-- Pure-proof under standard Lean axioms of the Uniform Finite-Field Linear-System Removal Lemma
(`Matrix.uniform_finiteField_linear_removal`). -/
theorem uniform_finiteField_linear_removal_proof.{u} {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F]
        (A : Matrix (Fin k) (Fin m) F) (X : Fin m → Finset F),
        (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤
          δ * (Fintype.card F : ℝ) ^ (m - k) →
        ∃ X' : Fin m → Finset F, (∀ j, X' j ⊆ X j) ∧
          (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
          ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 := by
  classical
  have hm1 : 1 ≤ m := hk.trans hkm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right ε 1
  have hε₁_le : ε₁ ≤ ε := min_le_left ε 1
  -- Extract the `(m - 1)`-uniform `m`-simplex removal constant when `2 ≤ m`.
  have hsimplex : ∃ δ_s : ℝ, 0 < δ_s ∧
      (2 ≤ m →
        ∀ {V : Type u} [Fintype V] [Nonempty V]
          (E : {e : Finset (Fin m) // e.card = m - 1} → Set (Fin m → V)),
          (∀ e, IsDep e.val (E e)) →
          (((⋂ e, E e).ncard : ℝ) ≤ δ_s * (Fintype.card V : ℝ) ^ m) →
          ∃ E' : {e : Finset (Fin m) // e.card = m - 1} → Set (Fin m → V),
            (∀ e, IsDep e.val (E' e)) ∧
            (∀ e, E' e ⊆ E e) ∧
            (∀ e, (((E e \ E' e).ncard : ℝ) ≤ (ε / (m : ℝ)) * (Fintype.card V : ℝ) ^ m)) ∧
            (⋂ e, E' e) = ∅) := by
    by_cases hm2 : 2 ≤ m
    · obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ :=
        simplex_removal.{u} (k := m) (r := m - 1) (by omega) (by omega)
          (ε := ε / (m : ℝ)) (by positivity)
      exact ⟨δ_s, hδ_s_pos, fun _ ↦ hδ_s⟩
    · exact ⟨1 / 2, by norm_num, fun h ↦ absurd h hm2⟩
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := hsimplex
  let δ : ℝ := min (min (ε₁ ^ m) (1 / 2)) (min ε₁ δ_s)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (pow_pos hε₁_pos m) (by norm_num)) (lt_min hε₁_pos hδ_s_pos)
  have hδ_le_pow : δ ≤ ε₁ ^ m := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_eps1 : δ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_s : δ ≤ δ_s := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, fun {F} _ _ _ A X hsol ↦ ?_⟩
  let q : ℕ := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  let W : Submodule F (Fin m → F) := LinearMap.ker A.mulVecLin
  let d : ℕ := Module.finrank F W
  have hd_le_m : d ≤ m := by
    simpa [d] using Submodule.finrank_le W
  have hmk_le_d : m - k ≤ d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hrg : Module.finrank F (LinearMap.range A.mulVecLin) ≤ k := by
      simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range A.mulVecLin)
    have hdom : Module.finrank F (Fin m → F) = m := by simp
    rw [hdom] at hrn
    change Module.finrank F (LinearMap.range A.mulVecLin) + d = m at hrn
    omega
  have hsol_d : (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤ δ * (q : ℝ) ^ d := by
    refine hsol.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_ge1 hmk_le_d) hδ_pos.le
  -- Case 1: `d = 0`.
  by_cases hd0 : d = 0
  · rw [hd0, pow_zero, mul_one] at hsol_d
    exact exists_subset_of_zero_solutions hε A X
      (hsol_d.trans_lt (hδ_le_half.trans_lt (by norm_num)))
  -- Case 2: `d = 1`.
  by_cases hd1 : d = 1
  · rw [hd1, pow_one] at hsol_d
    exact exists_subset_of_finrank_one hm1 hε A X
      (hsol_d.trans (mul_le_mul_of_nonneg_right (hδ_le_eps1.trans hε₁_le) hq_pos.le))
  -- Now `2 ≤ d ≤ m`.
  have hd2 : 2 ≤ d := by omega
  have hm2 : 2 ≤ m := hd2.trans hd_le_m
  -- Case 3: there exists a coloop `j₀` where every `w ∈ W` vanishes.
  by_cases hcoloop : ∃ j₀ : Fin m, ∀ w : W, w.val j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hcoloop
    by_cases hsmall : ε₁ * (q : ℝ) < 1
    · have hpow_le : ε₁ ^ m ≤ ε₁ ^ d :=
        pow_le_pow_of_le_one hε₁_pos.le hε₁_le1 hd_le_m
      have hlt1 : (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) < 1 := by
        calc (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ)
            ≤ δ * (q : ℝ) ^ d := hsol_d
          _ ≤ ε₁ ^ m * (q : ℝ) ^ d := mul_le_mul_of_nonneg_right hδ_le_pow (by positivity)
          _ ≤ ε₁ ^ d * (q : ℝ) ^ d := mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = (ε₁ * (q : ℝ)) ^ d := (mul_pow ε₁ (q : ℝ) d).symm
          _ < 1 ^ d := pow_lt_pow_left₀ hsmall (by positivity) (by omega)
          _ = 1 := one_pow d
      exact exists_subset_of_zero_solutions hε A X hlt1
    · push Not at hsmall
      let X' : Fin m → Finset F := fun j ↦ if j = j₀ then X j₀ \ {0} else X j
      refine ⟨X', ?_, ?_, ?_⟩
      · intro j
        dsimp only [X']
        split_ifs with hj
        · rw [hj]; exact Finset.sdiff_subset
        · exact Finset.Subset.rfl
      · intro j
        dsimp only [X']
        split_ifs with hj
        · rw [hj]
          have hsub : X j₀ \ (X j₀ \ {0}) ⊆ ({0} : Finset F) := by
            intro a ha
            simp only [Finset.mem_sdiff, not_and, not_not] at ha
            exact ha.2 ha.1
          have hle1 : (#(X j₀ \ (X j₀ \ {0})) : ℝ) ≤ 1 := by
            have := Finset.card_le_card hsub
            simp only [Finset.card_singleton] at this
            exact_mod_cast this
          calc (#(X j₀ \ (X j₀ \ {0})) : ℝ) ≤ 1 := hle1
            _ ≤ ε₁ * (q : ℝ) := hsmall
            _ ≤ ε * (q : ℝ) := mul_le_mul_of_nonneg_right hε₁_le hq_pos.le
        · rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
          positivity
      · intro x hx hAx
        have hxW : x ∈ W := LinearMap.mem_ker.mpr hAx
        have hx0 : x j₀ = 0 := hj₀ ⟨x, hxW⟩
        have hmem := Fintype.mem_piFinset.mp hx j₀
        simp only [X', ↓reduceIte, Finset.mem_sdiff, Finset.mem_singleton] at hmem
        exact hmem.2 hx0
  -- Case 4: `2 ≤ d ≤ m` and no coloop.
  push Not at hcoloop
  exact exists_subset_of_no_coloop hε A X hd2 hcoloop
    (hsol_d.trans (mul_le_mul_of_nonneg_right hδ_le_s (by positivity))) (hδ_s hm2)

end

end Matrix
