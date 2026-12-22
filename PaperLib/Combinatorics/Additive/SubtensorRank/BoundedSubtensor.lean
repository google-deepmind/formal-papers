module

public import PaperLib.Combinatorics.Additive.SubtensorRank.BlockElimination

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bounded-Size High-Rank Subtensors of High-Partition-Rank Tensors

Proves T. Karam's bounded-subtensor theorem (2026, Theorem 1.1) in `TensorRank.BoundedSubtensor`:
every order-`d` tensor (`d ≥ 2`) over a field `K` of sufficiently large partition rank admits a
coordinate sub-box `Y` of size bounded solely in terms of `(d, l)` whose subtensor restriction has
partition rank at least `l`.

* `TensorRank.BoundedSubtensor.modeFlatteningRank_le_of_subboxes`: bounds `modeFlatteningRank i₀ T`
  by `R` whenever every coordinate sub-box of size at most `R + 1` has mode-`i₀` flattening rank at
  most `R`.
* `TensorRank.BoundedSubtensor.exists_bounded_subtensor_partitionRank_ge`: proves existence of
  thresholds `F, S : ℕ` depending only on `(d, l)` witnessing bounded-size subtensor extraction of
  partition rank at least `l`.
-/

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators Matrix

universe u v

namespace TensorRank.BoundedSubtensor

/-! ### 1. Bounded sub-box flattening bound -/

/-- **Bounded sub-box characterization of mode flattening rank**: if `modeFlatteningRank i₀` of
every restriction of `T` to coordinate subsets `Y i` of size at most `R + 1` is at most `R`, then
`modeFlatteningRank i₀ T ≤ R`. -/
public theorem modeFlatteningRank_le_of_subboxes {d : ℕ} {K : Type u} [Field K]
    {X : Fin d → Type v} [∀ i, Fintype (X i)] (i₀ : Fin d) (T : (∀ i, X i) → K) (R : ℕ)
    (hbox : ∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ R + 1) →
      Function.modeFlatteningRank i₀ (fun y : ∀ i, Y i ↦ T (fun i ↦ (y i).val)) ≤ R) :
    Function.modeFlatteningRank i₀ T ≤ R := by
  classical
  by_contra hgt
  have hrk : R + 1 ≤ Function.modeFlatteningRank i₀ T := by omega
  let instFinRest : Fintype ((j : {j : Fin d // j ≠ i₀}) → X j.val) := Fintype.ofFinite _
  let M : Matrix (X i₀) ((j : {j : Fin d // j ≠ i₀}) → X j.val) K := Function.flatteningMatrix i₀ T
  have hMrk : R + 1 ≤ M.rank := by rwa [Function.modeFlatteningRank_def] at hrk
  obtain ⟨f, g, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hMrk
  let Y : ∀ i : Fin d, Finset (X i) := fun i ↦
    if h : i = i₀ then Finset.univ.image (fun u : Fin (R + 1) ↦ h ▸ f u)
    else Finset.univ.image (fun u : Fin (R + 1) ↦ g u ⟨i, h⟩)
  have hYcard : ∀ i : Fin d, (Y i).card ≤ R + 1 := fun i ↦ by
    dsimp only [Y]
    split_ifs with h
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  let TY : (∀ i, Y i) → K := fun y ↦ T (fun i ↦ (y i).val)
  let fY : Fin (R + 1) → Y i₀ := fun u ↦ ⟨f u, by
    dsimp only [Y]
    rw [dite_eq_left rfl]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
  let gY : Fin (R + 1) → (j : {j : Fin d // j ≠ i₀}) → Y j.val := fun u j ↦ ⟨g u j, by
    dsimp only [Y]
    rw [dite_eq_right j.property]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
  let instFinRestY : Fintype ((j : {j : Fin d // j ≠ i₀}) → Y j.val) := Fintype.ofFinite _
  have hsub_eq : (Function.flatteningMatrix i₀ TY).submatrix fY gY = M.submatrix f g := by
    ext u v
    simp only [Matrix.submatrix_apply, Function.flatteningMatrix_apply, TY, M]
    refine congrArg T (funext fun k ↦ ?_)
    by_cases hk : k = i₀
    · subst hk
      simp [fY]
    · simp [hk, gY]
  have hsub_rk : ((Function.flatteningMatrix i₀ TY).submatrix fY gY).rank = R + 1 := by
    rw [hsub_eq]
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hTY_rk : R + 1 ≤ Function.modeFlatteningRank i₀ TY := by
    rw [Function.modeFlatteningRank_def, ← hsub_rk]
    exact Matrix.rank_submatrix_le (Function.flatteningMatrix i₀ TY) fY gY
  dsimp only [TY] at hTY_rk
  have hboxY := hbox Y hYcard
  omega

/-! ### 2. Restriction and simultaneous sub-box helpers -/

private lemma partitionRank_subBox_mono {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} {Y₁ Y₂ : ∀ i, Finset (X i)} (hsub : ∀ i, Y₁ i ⊆ Y₂ i)
    (T : (∀ i, X i) → K) :
    Function.partitionRank (fun y : ∀ i, Y₁ i ↦ T (fun i ↦ (y i).val)) ≤
      Function.partitionRank (fun y : ∀ i, Y₂ i ↦ T (fun i ↦ (y i).val)) :=
  Function.partitionRank_comp_le
    (fun y : ∀ i, Y₂ i ↦ T (fun i ↦ (y i).val))
    (fun i (y : Y₁ i) ↦ ⟨y.val, hsub i y.property⟩)

private lemma subTensorSlice_subBox_eq {d : ℕ} {K : Type u} {X : Fin d → Type v}
    (T : (∀ i, X i) → K) (Y : ∀ i, Finset (X i)) (J : Finset (Fin d))
    (y : ∀ j : ↥Jᶜ, Y j.val) :
    subTensorSlice (fun x : ∀ i, Y i ↦ T (fun i ↦ (x i).val)) J y =
      fun z : ∀ k : Fin J.card, Y (J.orderIsoOfFin rfl k).val ↦
        subTensorSlice T J (fun j ↦ (y j).val) (fun k ↦ (z k).val) := by
  funext z
  simp only [subTensorSlice_apply]
  refine congrArg T (funext fun i ↦ ?_)
  by_cases hi : i ∈ J
  · let k := (J.orderIsoOfFin rfl).symm ⟨i, hi⟩
    have hk : (J.orderIsoOfFin rfl k).val = i :=
      congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
    rw [← hk]
    have h1 := subTensorMerge_orderIso (X := fun i ↦ Y i) J y z k
    have h2 := subTensorMerge_orderIso (X := X) J (fun j ↦ (y j).val) (fun k0 ↦ (z k0).val) k
    rw [h1, h2]
  · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
    have h1 := subTensorMerge_compl (X := fun i ↦ Y i) J y z ⟨i, hic⟩
    have h2 := subTensorMerge_compl (X := X) J (fun j ↦ (y j).val) (fun k0 ↦ (z k0).val) ⟨i, hic⟩
    exact (congrArg Subtype.val h1).trans h2.symm

private lemma exists_simultaneous_subbox {k : ℕ} (hk : 2 ≤ k) (Fk Sk : ℕ → ℕ)
    (hIH : ∀ (l' : ℕ) {K : Type u} [Field K] {Z : Fin k → Type v} [∀ i, Fintype (Z i)]
      (U : (∀ i, Z i) → K), Fk l' ≤ Function.partitionRank U →
      ∃ Y : ∀ i, Finset (Z i), (∀ i, (Y i).card ≤ Sk l') ∧
        l' ≤ Function.partitionRank (fun y : ∀ i, Y i ↦ U (fun i ↦ (y i).val)))
    (t q : ℕ) (hq : 1 ≤ q) :
    ∃ G B : ℕ, ∀ {K : Type u} [Field K] {Z : Fin k → Type v} [∀ i, Fintype (Z i)]
      {m : ℕ} (_ : m ≤ t) (A : Fin m → (∀ i, Z i) → K),
      (∀ c : Fin m → K, c ≠ 0 → G ≤ Function.partitionRank (∑ u : Fin m, c u • A u)) →
      ∃ Y : ∀ i, Finset (Z i), (∀ i, (Y i).card ≤ B) ∧
        ∀ c : Fin m → K, c ≠ 0 →
          q ≤ Function.partitionRank
            (fun y : ∀ i, Y i ↦ (∑ u : Fin m, c u • A u) (fun i ↦ (y i).val)) := by
  induction t with
  | zero =>
    refine ⟨0, 0, fun {K} _ {Z} _ {m} hm _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ by simp, fun c hc ↦ ?_⟩⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact (hc (Subsingleton.elim c 0)).elim
  | succ t ih =>
    obtain ⟨G₀, B₀, hG₀⟩ := ih
    let q₁ : ℕ := max q G₀
    have hq₁ : 1 ≤ q₁ := hq.trans (le_max_left q G₀)
    let G : ℕ := max 1 (max G₀ (Fk ((t + 1) * q₁)))
    let B : ℕ := Sk ((t + 1) * q₁) + B₀
    refine ⟨G, B, fun {K} _ {Z} _ {m} hm A hA ↦ ?_⟩
    classical
    rcases lt_or_eq_of_le hm with hlt | rfl
    · have hm_le : m ≤ t := by omega
      obtain ⟨Y₀, hY₀_card, hY₀_rk⟩ := hG₀ hm_le A fun c hc ↦
        ((le_max_left G₀ _).trans (le_max_right 1 _)).trans (hA c hc)
      exact ⟨Y₀, fun i ↦ (hY₀_card i).trans (Nat.le_add_left B₀ _), hY₀_rk⟩
    · have hA_li : LinearIndependent K A := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hnot
        have hc_ne : c ≠ 0 := fun h0 ↦ hnot fun i ↦ by simp [h0]
        have h1 : 1 ≤ G := le_max_left 1 _
        have h2 := hA c hc_ne
        rw [hc, Function.partitionRank_zero] at h2
        omega
      let c0 : Fin (t + 1) → K := Pi.single 0 1
      have hc0_ne : c0 ≠ 0 := fun h0 ↦
        one_ne_zero (α := K) (by simpa [c0] using congrFun h0 0)
      have hA0_rk : Fk ((t + 1) * q₁) ≤ Function.partitionRank (A 0) := by
        have h2 := hA c0 hc0_ne
        have hsum0 : (∑ u : Fin (t + 1), c0 u • A u) = A 0 := by
          simp [c0, Pi.single_apply]
        rw [hsum0] at h2
        exact ((le_max_right G₀ _).trans (le_max_right 1 _)).trans h2
      obtain ⟨Y₁, hY₁_card, hY₁_rk⟩ := hIH ((t + 1) * q₁) (A 0) hA0_rk
      let s := Fintype.card (∀ i, Z i)
      let eZ : Fin s ≃ (∀ i, Z i) := (Fintype.equivFin (∀ i, Z i)).symm
      let eLin : ((∀ i, Z i) → K) ≃ₗ[K] (Fin s → K) :=
        { toFun := fun U k0 ↦ U (eZ k0)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun w z ↦ w (eZ.symm z)
          left_inv := fun U ↦ funext fun z ↦ congrArg U (eZ.apply_symm_apply z)
          right_inv := fun w ↦ funext fun k0 ↦ congrArg w (eZ.symm_apply_apply k0) }
      let v : Fin (t + 1) → Fin s → K := fun u ↦ eLin (A u)
      have hv_li : LinearIndependent K v :=
        hA_li.map' eLin.toLinearMap eLin.ker
      let rk : (Fin s → K) → ℕ := fun x ↦
        Function.partitionRank (fun y : ∀ i, Y₁ i ↦ (eLin.symm x) (fun i ↦ (y i).val))
      have hrk0 : rk 0 = 0 := Function.partitionRank_zero
      have hrk_add : ∀ x y, rk (x + y) ≤ rk x + rk y := fun x y ↦ by
        change Function.partitionRank
          ((fun z : ∀ i, Y₁ i ↦ (eLin.symm x) (fun i ↦ (z i).val)) +
            (fun z : ∀ i, Y₁ i ↦ (eLin.symm y) (fun i ↦ (z i).val))) ≤ rk x + rk y
        exact Function.partitionRank_add_le _ _
      have hrk_smul : ∀ (a : K) x, rk (a • x) ≤ rk x := fun a x ↦ by
        change Function.partitionRank
          (a • fun z : ∀ i, Y₁ i ↦ (eLin.symm x) (fun i ↦ (z i).val)) ≤ rk x
        exact partitionRank_smul_le hk a _
      have hhigh : (t + 1) * q₁ ≤ rk (v 0) := by
        have hv0 : eLin.symm (v 0) = A 0 := eLin.symm_apply_apply (A 0)
        simpa [rk, hv0] using hY₁_rk
      obtain ⟨r, hr_le, w, hw_li, hw_span, hw_cov⟩ :=
        BlockElimination.exists_linIndep_covering_bad_locus hv_li rk hrk0 hrk_add hrk_smul
          hhigh hq₁
      let A' : Fin r → (∀ i, Z i) → K := fun j ↦ eLin.symm (w j)
      have hA'_li : LinearIndependent K A' :=
        hw_li.map' eLin.symm.toLinearMap eLin.symm.ker
      have hA'_span : ∀ j : Fin r, A' j ∈ Submodule.span K (Set.range A) := fun j ↦ by
        have hex_v : ∀ x ∈ Submodule.span K (Set.range v),
            eLin.symm x ∈ Submodule.span K (Set.range A) := by
          intro x hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨u, rfl⟩
            change eLin.symm (eLin (A u)) ∈ Submodule.span K (Set.range A)
            rw [eLin.symm_apply_apply]
            exact Submodule.subset_span ⟨u, rfl⟩
          · simp
          · intro x₁ x₂ _ _ hx₁ hx₂
            rw [map_add]
            exact Submodule.add_mem _ hx₁ hx₂
          · intro a x₁ _ hx₁
            rw [map_smul]
            exact Submodule.smul_mem _ a hx₁
        exact hex_v (w j) (hw_span j)
      have hex_coord : ∀ U ∈ Submodule.span K (Set.range A),
          ∃ c : Fin (t + 1) → K, U = ∑ u : Fin (t + 1), c u • A u := by
        intro U hU
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hU
        · rintro _ ⟨u, rfl⟩
          exact ⟨Pi.single u 1, by simp [Pi.single_apply]⟩
        · exact ⟨0, by simp⟩
        · rintro U₁ U₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
        · rintro a U₁ _ ⟨c₁, rfl⟩
          exact ⟨a • c₁, by simp [mul_smul, Finset.smul_sum]⟩
      have hA'_high : ∀ β : Fin r → K, β ≠ 0 →
          G₀ ≤ Function.partitionRank (∑ j : Fin r, β j • A' j) := fun β hβ ↦ by
        have hsum_mem : (∑ j : Fin r, β j • A' j) ∈ Submodule.span K (Set.range A) :=
          Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (β j) (hA'_span j)
        obtain ⟨c, hc_eq⟩ := hex_coord _ hsum_mem
        have hsum_ne : (∑ j : Fin r, β j • A' j) ≠ 0 := fun h0 ↦ hβ <| by
          ext j
          exact Fintype.linearIndependent_iff.mp hA'_li β h0 j
        have hc_ne : c ≠ 0 := fun hc0 ↦ hsum_ne (by simp [hc_eq, hc0])
        rw [hc_eq]
        exact ((le_max_left G₀ _).trans (le_max_right 1 _)).trans (hA c hc_ne)
      obtain ⟨Y₂, hY₂_card, hY₂_rk⟩ := hG₀ hr_le A' hA'_high
      let Y : ∀ i, Finset (Z i) := fun i ↦ Y₁ i ∪ Y₂ i
      have hY_card : ∀ i, (Y i).card ≤ B := fun i ↦
        (Finset.card_union_le (Y₁ i) (Y₂ i)).trans (Nat.add_le_add (hY₁_card i) (hY₂_card i))
      refine ⟨Y, hY_card, fun c hc ↦ ?_⟩
      let Uc : (∀ i, Z i) → K := ∑ u : Fin (t + 1), c u • A u
      have hUc_ne : Uc ≠ 0 := fun h0 ↦ hc <| by
        ext u
        exact Fintype.linearIndependent_iff.mp hA_li c h0 u
      have hv_sum : eLin.symm (∑ u : Fin (t + 1), c u • v u) = Uc := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul]
        exact congrArg (c u • ·) (eLin.symm_apply_apply (A u))
      by_cases hbad : rk (∑ u : Fin (t + 1), c u • v u) < q₁
      · obtain ⟨β, hβ_eq⟩ := hw_cov c hbad
        have hUc_eq : Uc = ∑ j : Fin r, β j • A' j := by
          rw [← hv_sum, hβ_eq, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul]
        have hβ_ne : β ≠ 0 := fun hβ0 ↦ hUc_ne (by simp [hUc_eq, hβ0])
        have h1 := hY₂_rk β hβ_ne
        rw [← hUc_eq] at h1
        exact h1.trans (partitionRank_subBox_mono (fun i ↦ Finset.subset_union_right) Uc)
      · have hge : q₁ ≤ rk (∑ u : Fin (t + 1), c u • v u) := by omega
        have hge_q : q ≤ Function.partitionRank (fun y : ∀ i, Y₁ i ↦ Uc (fun i ↦ (y i).val)) := by
          have h1 : q ≤ q₁ := le_max_left q G₀
          simpa [rk, hv_sum] using h1.trans hge
        exact hge_q.trans (partitionRank_subBox_mono (fun i ↦ Finset.subset_union_left) Uc)

/-! ### 3. Greedy anchored-slice elimination for bounded sub-boxes -/

private lemma eliminate_single_slice_bounded {d : ℕ} (hd : 3 ≤ d)
    {I : Finset (Fin d)} (hiI : (⟨0, by omega⟩ : Fin d) ∈ I)
    (hI2 : 2 ≤ I.card) (hId : I.card ≤ d - 1)
    (FI SI : ℕ → ℕ)
    (hIHI : ∀ (l' : ℕ) {K : Type u} [Field K] {Z : Fin I.card → Type v} [∀ i, Fintype (Z i)]
      (U : (∀ i, Z i) → K), FI l' ≤ Function.partitionRank U →
      ∃ Y : ∀ i, Finset (Z i), (∀ i, (Y i).card ≤ SI l') ∧
        l' ≤ Function.partitionRank (fun y : ∀ i, Y i ↦ U (fun i ↦ (y i).val)))
    (doneSet : Finset (Finset (Fin d)))
    (hdone_0 : ∀ J ∈ doneSet, (⟨0, by omega⟩ : Fin d) ∈ J)
    (hdone_card : ∀ J ∈ doneSet, J.card = I.card)
    (hI_not_done : I ∉ doneSet)
    (M_cur L_cur : ℕ) :
    ∃ S_req M_next L_next P_bd : ℕ,
      ∀ {K : Type u} [Field K] {X : Fin d → Type v} [∀ i, Fintype (X i)]
        {S_cur : ℕ} (_ : S_req ≤ S_cur) (W : (∀ i, X i) → K),
        (∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ S_cur) →
          Function.partitionRank (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val)) ≤ M_cur) →
        (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
          I.card < J.card → J.card ≤ d - 1 →
          ∀ y : ∀ j : ↥Jᶜ, X j.val, Function.partitionRank (subTensorSlice W J y) ≤ L_cur) →
        (∀ J ∈ doneSet, ∀ y : ∀ j : ↥Jᶜ, X j.val,
          Function.partitionRank (subTensorSlice W J y) ≤ L_cur) →
        ∃ P : (∀ i, X i) → K,
          Function.partitionRank P ≤ P_bd ∧
          (∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ S_cur) →
            Function.partitionRank (fun y : ∀ i, Y i ↦ (W - P) (fun i ↦ (y i).val)) ≤ M_next) ∧
          (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
            I.card < J.card → J.card ≤ d - 1 →
            ∀ y : ∀ j : ↥Jᶜ, X j.val,
              Function.partitionRank (subTensorSlice (W - P) J y) ≤ L_next) ∧
          (∀ J ∈ insert I doneSet, ∀ y : ∀ j : ↥Jᶜ, X j.val,
            Function.partitionRank (subTensorSlice (W - P) J y) ≤ L_next) := by
  let N : ℕ := BlockElimination.contractionBound (d - I.card - 1) M_cur L_cur
  let q_tgt : ℕ := N * (N + 1) + 1
  obtain ⟨G, B, hSim⟩ := exists_simultaneous_subbox hI2 FI SI hIHI (N + 1) q_tgt (by omega)
  let S_req : ℕ := max B (N + 1)
  let M_next : ℕ := M_cur + N
  let L_next : ℕ := max G (L_cur + N)
  refine ⟨S_req, M_next, L_next, N,
    fun {K} _ {X} _ {S_cur} hS_cur W hW_box hW_gt hW_done ↦ ?_⟩
  classical
  have hno_N1 : ¬ ∃ w : Fin (N + 1) → ∀ j : ↥Iᶜ, X j.val,
      ∀ c : Fin (N + 1) → K, c ≠ 0 →
        G ≤ Function.partitionRank (∑ t : Fin (N + 1), c t • subTensorSlice W I (w t)) := by
    rintro ⟨w, hw⟩
    obtain ⟨Y_I, hYI_card, hYI_rk⟩ :=
      hSim le_rfl (fun t ↦ subTensorSlice W I (w t)) hw
    let Y : ∀ i : Fin d, Finset (X i) := fun i ↦
      if hi : i ∈ I then
        let k := (I.orderIsoOfFin rfl).symm ⟨i, hi⟩
        have hk : (I.orderIsoOfFin rfl k).val = i :=
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        (Y_I k).image (fun a ↦ cast (congrArg X hk) a)
      else
        Finset.univ.image (fun t : Fin (N + 1) ↦ w t ⟨i, Finset.mem_compl.mpr hi⟩)
    have hY_card : ∀ i : Fin d, (Y i).card ≤ S_cur := fun i ↦ by
      refine (?_ : (Y i).card ≤ S_req).trans hS_cur
      dsimp only [Y]
      split_ifs with hi
      · exact (Finset.card_image_le.trans (hYI_card _)).trans (le_max_left B (N + 1))
      · exact (Finset.card_image_le.trans (by simp)).trans (le_max_right B (N + 1))
    let WY : (∀ i, Y i) → K := fun y ↦ W (fun i ↦ (y i).val)
    have hWY_pr : Function.partitionRank WY ≤ M_cur := hW_box Y hY_card
    have hWY_slice : ∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
        I.card < J.card → J.card ≤ d - 1 →
        ∀ y : ∀ j : ↥Jᶜ, Y j.val, Function.partitionRank (subTensorSlice WY J y) ≤ L_cur := by
      intro J hiJ hIJ hJd y
      rw [subTensorSlice_subBox_eq W Y J y]
      exact (Function.partitionRank_comp_le (subTensorSlice W J (fun j ↦ (y j).val))
        (fun k (z : Y (J.orderIsoOfFin rfl k).val) ↦ z.val)).trans (hW_gt J hiJ hIJ hJd _)
    let wY : Fin (N + 1) → ∀ j : ↥Iᶜ, Y j.val := fun t j ↦
      ⟨w t j, by
        have hnj : j.val ∉ I := Finset.mem_compl.mp j.property
        dsimp only [Y]
        rw [dite_eq_right hnj]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    obtain ⟨c, hc_ne, hc_le⟩ :=
      BlockElimination.contraction_linear_combination_partitionRank hd hiI hI2 hId
        WY hWY_pr hWY_slice wY
    have hYI_sub : ∀ k : Fin I.card, Y_I k ⊆ Y (I.orderIsoOfFin rfl k).val := fun k a ha ↦ by
      have hp : (I.orderIsoOfFin rfl k).val ∈ I := (I.orderIsoOfFin rfl k).property
      dsimp only [Y]
      rw [dite_eq_left hp, Finset.mem_image]
      have hk_eq : (I.orderIsoOfFin rfl).symm ⟨(I.orderIsoOfFin rfl k).val, hp⟩ = k :=
        (I.orderIsoOfFin rfl).symm_apply_apply k
      have hmem_cast : ∀ {k0 : Fin I.card} (h0 : k0 = k),
          cast (congrArg (fun t ↦ X (I.orderIsoOfFin rfl t).val) h0.symm) a ∈ Y_I k0 := by
        intro k0 h0
        subst h0
        exact ha
      refine ⟨_, hmem_cast hk_eq, ?_⟩
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ a))
    let Usum : (∀ k : Fin I.card, X (I.orderIsoOfFin rfl k).val) → K :=
      ∑ t : Fin (N + 1), c t • subTensorSlice W I (w t)
    have hpull_eq : (fun z : ∀ k : Fin I.card, Y_I k ↦ Usum (fun k ↦ (z k).val)) =
        fun z : ∀ k : Fin I.card, Y_I k ↦
          (∑ t : Fin (N + 1), c t • subTensorSlice WY I (wY t))
            (fun k ↦ ⟨(z k).val, hYI_sub k (z k).property⟩) := by
      funext z
      simp only [Usum, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (c t • ·) ?_
      have hsub_eq := congrFun (subTensorSlice_subBox_eq W Y I (wY t))
        (fun k ↦ ⟨(z k).val, hYI_sub k (z k).property⟩)
      exact hsub_eq.symm
    have hlow : Function.partitionRank
        (fun z : ∀ k : Fin I.card, Y_I k ↦ Usum (fun k ↦ (z k).val)) ≤ N * (N + 1) := by
      rw [hpull_eq]
      exact (Function.partitionRank_comp_le _
        (fun k (z : Y_I k) ↦ ⟨z.val, hYI_sub k z.property⟩)).trans hc_le
    have hhigh_c : q_tgt ≤ Function.partitionRank
        (fun z : ∀ k : Fin I.card, Y_I k ↦ Usum (fun k ↦ (z k).val)) := hYI_rk c hc_ne
    omega
  have hgreedy : ∀ (rem r : ℕ), rem + r = N + 1 →
      ∀ (w : Fin r → ∀ j : ↥Iᶜ, X j.val),
        (∀ c : Fin r → K, c ≠ 0 →
          G ≤ Function.partitionRank (∑ u : Fin r, c u • subTensorSlice W I (w u))) →
        ∃ (r' : ℕ) (_ : r' ≤ N) (w' : Fin r' → ∀ j : ↥Iᶜ, X j.val)
          (f : Fin r' → (∀ j : ↥Iᶜ, X j.val) → K),
          ∀ y : ∀ j : ↥Iᶜ, X j.val,
            Function.partitionRank
              (subTensorSlice W I y - ∑ u : Fin r', f u y • subTensorSlice W I (w' u)) ≤ G := by
    intro rem
    induction rem with
    | zero =>
      intro r hr_eq w hw
      obtain rfl : r = N + 1 := by omega
      exact (hno_N1 ⟨w, hw⟩).elim
    | succ rem ih =>
      intro r hr_eq w hw
      have hr_le : r ≤ N := by omega
      by_cases hex : ∃ y : ∀ j : ↥Iᶜ, X j.val,
          ∀ c : Fin (r + 1) → K, c ≠ 0 →
            G ≤ Function.partitionRank
              (∑ u : Fin (r + 1), c u • subTensorSlice W I (Fin.lastCases y w u))
      · obtain ⟨y, hy⟩ := hex
        exact ih (r + 1) (by omega) (Fin.lastCases y w) hy
      · have hall : ∀ y : ∀ j : ↥Iᶜ, X j.val,
            ∃ f_y : Fin r → K,
              Function.partitionRank
                (subTensorSlice W I y - ∑ u : Fin r, f_y u • subTensorSlice W I (w u)) ≤ G := by
          intro y
          push Not at hex
          obtain ⟨c, hc_ne, hc_lt⟩ := hex y
          have hlast_ne : c (Fin.last r) ≠ 0 := fun hlast0 ↦ by
            let c' : Fin r → K := fun u ↦ c u.castSucc
            have hc'_ne : c' ≠ 0 := fun hc'0 ↦ hc_ne <| by
              ext u
              refine Fin.lastCases ?_ ?_ u
              · exact hlast0
              · intro u0
                exact congrFun hc'0 u0
            have hsum_eq : (∑ u : Fin (r + 1), c u • subTensorSlice W I (Fin.lastCases y w u)) =
                ∑ u : Fin r, c' u • subTensorSlice W I (w u) := by
              rw [Fin.sum_univ_castSucc]
              have hlast_w : Fin.lastCases (motive := fun _ ↦ ∀ i : ↥Iᶜ, X i.val)
                  y w (Fin.last r) = y := Fin.lastCases_last
              have hcast_w : ∀ u : Fin r, Fin.lastCases (motive := fun _ ↦ ∀ i : ↥Iᶜ, X i.val)
                  y w u.castSucc = w u := Fin.lastCases_castSucc
              simp only [hlast_w, hcast_w, c', hlast0, zero_smul, add_zero]
            rw [hsum_eq] at hc_lt
            have hge := hw c' hc'_ne
            omega
          let a0 : K := (c (Fin.last r))⁻¹
          let f_y : Fin r → K := fun u ↦ -(a0 * c u.castSucc)
          refine ⟨f_y, ?_⟩
          have hcomb_eq : subTensorSlice W I y - ∑ u : Fin r, f_y u • subTensorSlice W I (w u) =
              a0 • ∑ u : Fin (r + 1), c u • subTensorSlice W I (Fin.lastCases y w u) := by
            rw [Fin.sum_univ_castSucc, smul_add, Finset.smul_sum, sub_eq_add_neg,
              ← Finset.sum_neg_distrib]
            conv_rhs => rw [add_comm]
            refine congrArg₂ (· + ·) ?_ ?_
            · have hlast_w : Fin.lastCases (motive := fun _ ↦ ∀ i : ↥Iᶜ, X i.val)
                  y w (Fin.last r) = y := Fin.lastCases_last
              rw [hlast_w, smul_smul, inv_mul_cancel₀ hlast_ne, one_smul]
            · refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hcast_w : Fin.lastCases (motive := fun _ ↦ ∀ i : ↥Iᶜ, X i.val)
                  y w u.castSucc = w u := Fin.lastCases_castSucc u
              rw [hcast_w]
              simp only [f_y, neg_smul, neg_neg, mul_smul]
          rw [hcomb_eq]
          exact (partitionRank_smul_le hI2 a0 _).trans (by omega)
        choose f_map hf_map using hall
        exact ⟨r, hr_le, w, fun u y ↦ f_map y u, hf_map⟩
  obtain ⟨r, hr_le, w, f, hf_rk⟩ := hgreedy (N + 1) 0 (Nat.add_zero (N + 1)) Fin.elim0
    fun c hc ↦ (hc (Subsingleton.elim c 0)).elim
  let termP : Fin r → (∀ i : Fin d, X i) → K := fun u x ↦
    f u (fun j ↦ x j.val) * subTensorSlice W I (w u) (fun k ↦ x (I.orderIsoOfFin rfl k).val)
  let P : (∀ i : Fin d, X i) → K := ∑ u : Fin r, termP u
  have htermP_one : ∀ u : Fin r, Function.IsPartitionRankOne (termP u) := fun u ↦ by
    rw [isPartitionRankOne_fin_iff]
    have hIprop : I ≠ Finset.univ := fun huniv ↦ by
      have hc : I.card = d := by rw [huniv, Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨I, ⟨⟨0, by omega⟩, hiI⟩, hIprop,
      fun z ↦ subTensorSlice W I (w u) (fun k ↦ z (I.orderIsoOfFin rfl k)),
      f u, fun _ ↦ mul_comm _ _⟩
  have hP_pr : Function.partitionRank P ≤ N :=
    Function.HasPartitionRankLe.partitionRank_le ⟨r, termP, hr_le, htermP_one, rfl⟩
  have hslice_sub : ∀ (A B : (∀ i : Fin d, X i) → K) (J : Finset (Fin d))
      (y : ∀ j : ↥Jᶜ, X j.val),
      subTensorSlice (A - B) J y = subTensorSlice A J y - subTensorSlice B J y :=
    fun A B J y ↦ funext fun z ↦ by
      rw [Pi.sub_apply]
      simp only [subTensorSlice_apply, Pi.sub_apply]
  have hslice_P_other : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      I.card ≤ J.card → J.card ≤ d - 1 → J ≠ I → ∀ y : ∀ j : ↥Jᶜ, X j.val,
      Function.partitionRank (subTensorSlice P J y) ≤ N := by
    intro J hiJ hIJ hJd hne y
    have hsum_eq : subTensorSlice P J y = ∑ u : Fin r, subTensorSlice (termP u) J y :=
      funext fun z ↦ by
        rw [Finset.sum_apply]
        simp only [P, subTensorSlice_apply, Finset.sum_apply]
    rw [hsum_eq]
    calc Function.partitionRank (∑ u : Fin r, subTensorSlice (termP u) J y)
        ≤ ∑ u : Fin r, Function.partitionRank (subTensorSlice (termP u) J y) :=
          Function.partitionRank_sum_le Finset.univ _
      _ ≤ ∑ _u : Fin r, 1 := Finset.sum_le_sum fun u _ ↦
          (BlockElimination.split_slice_partitionRank_le_one (by omega) hiI hiJ hId
            (by omega) hIJ hne (f u) (subTensorSlice W I (w u))).2 y
      _ = r := by simp
      _ ≤ N := hr_le
  refine ⟨P, hP_pr, ?_, ?_, ?_⟩
  · intro Y hY
    have hsub_eq : (fun y : ∀ i, Y i ↦ (W - P) (fun i ↦ (y i).val)) =
        (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val)) -
          (fun y : ∀ i, Y i ↦ P (fun i ↦ (y i).val)) := rfl
    rw [hsub_eq]
    have hPY : Function.partitionRank (fun y : ∀ i, Y i ↦ P (fun i ↦ (y i).val)) ≤ N :=
      (Function.partitionRank_comp_le P (fun i (y : Y i) ↦ y.val)).trans hP_pr
    exact (partitionRank_sub_le _ _).trans (Nat.add_le_add (hW_box Y hY) hPY)
  · intro J hiJ hIJ hJd y
    rw [hslice_sub]
    have hPJ := hslice_P_other J hiJ (by omega) hJd
      (fun heq ↦ (ne_of_gt hIJ) (congrArg Finset.card heq)) y
    exact ((partitionRank_sub_le _ _).trans
      (Nat.add_le_add (hW_gt J hiJ hIJ hJd y) hPJ)).trans (le_max_right G _)
  · intro J hJmem
    rcases Finset.mem_insert.mp hJmem with hJI | hJdone
    · rw [hJI]
      intro y
      rw [hslice_sub]
      have hPI_eq : subTensorSlice P I y =
          ∑ u : Fin r, f u y • subTensorSlice W I (w u) := by
        funext z
        rw [subTensorSlice_apply]
        simp only [P, termP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun u _ ↦ congrArg₂ (· * ·) ?_ ?_
        · exact congrArg (f u) (funext fun j ↦ subTensorMerge_compl I y z j)
        · exact congrArg (subTensorSlice W I (w u))
            (funext fun k ↦ subTensorMerge_orderIso I y z k)
      rw [hPI_eq]
      exact (hf_rk y).trans (le_max_left G _)
    · intro y
      rw [hslice_sub]
      have hiJ : (⟨0, by omega⟩ : Fin d) ∈ J := hdone_0 J hJdone
      have hJcard : J.card = I.card := hdone_card J hJdone
      have hne : J ≠ I := fun heq ↦ hI_not_done (heq ▸ hJdone)
      have hPJ := hslice_P_other J hiJ (by omega) (by omega) hne y
      exact ((partitionRank_sub_le _ _).trans
        (Nat.add_le_add (hW_done J hJdone y) hPJ)).trans (le_max_right G _)

private lemma eliminate_subset_of_layer {d : ℕ} (hd : 3 ≤ d)
    {k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (Fk Sk : ℕ → ℕ)
    (hIHk : ∀ (l' : ℕ) {K : Type u} [Field K] {Z : Fin k → Type v} [∀ i, Fintype (Z i)]
      (U : (∀ i, Z i) → K), Fk l' ≤ Function.partitionRank U →
      ∃ Y : ∀ i, Finset (Z i), (∀ i, (Y i).card ≤ Sk l') ∧
        l' ≤ Function.partitionRank (fun y : ∀ i, Y i ↦ U (fun i ↦ (y i).val)))
    (todo doneSet : Finset (Finset (Fin d)))
    (hdisj : Disjoint todo doneSet)
    (htodo_0 : ∀ J ∈ todo, (⟨0, by omega⟩ : Fin d) ∈ J)
    (htodo_card : ∀ J ∈ todo, J.card = k)
    (hdone_0 : ∀ J ∈ doneSet, (⟨0, by omega⟩ : Fin d) ∈ J)
    (hdone_card : ∀ J ∈ doneSet, J.card = k)
    (M_cur L_cur : ℕ) :
    ∃ S_req M_next L_next P_bd : ℕ,
      ∀ {K : Type u} [Field K] {X : Fin d → Type v} [∀ i, Fintype (X i)]
        {S_cur : ℕ} (_ : S_req ≤ S_cur) (W : (∀ i, X i) → K),
        (∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ S_cur) →
          Function.partitionRank (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val)) ≤ M_cur) →
        (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
          k < J.card → J.card ≤ d - 1 →
          ∀ y : ∀ j : ↥Jᶜ, X j.val, Function.partitionRank (subTensorSlice W J y) ≤ L_cur) →
        (∀ J ∈ doneSet, ∀ y : ∀ j : ↥Jᶜ, X j.val,
          Function.partitionRank (subTensorSlice W J y) ≤ L_cur) →
        ∃ P : (∀ i, X i) → K,
          Function.partitionRank P ≤ P_bd ∧
          (∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ S_cur) →
            Function.partitionRank (fun y : ∀ i, Y i ↦ (W - P) (fun i ↦ (y i).val)) ≤ M_next) ∧
          (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
            k < J.card → J.card ≤ d - 1 →
            ∀ y : ∀ j : ↥Jᶜ, X j.val,
              Function.partitionRank (subTensorSlice (W - P) J y) ≤ L_next) ∧
          (∀ J ∈ todo ∪ doneSet, ∀ y : ∀ j : ↥Jᶜ, X j.val,
            Function.partitionRank (subTensorSlice (W - P) J y) ≤ L_next) := by
  classical
  induction todo using Finset.induction_on generalizing doneSet M_cur L_cur with
  | empty =>
    refine ⟨0, M_cur, L_cur, 0, fun _ W hW_box hW_gt hW_done ↦ ⟨0, by simp, ?_, ?_, ?_⟩⟩
    · simpa using hW_box
    · simpa using hW_gt
    · simpa using hW_done
  | insert I todo' hI_not_todo ih =>
    have hiI : (⟨0, by omega⟩ : Fin d) ∈ I := htodo_0 I (Finset.mem_insert_self I todo')
    have hIcard : I.card = k := htodo_card I (Finset.mem_insert_self I todo')
    have hI_not_done : I ∉ doneSet :=
      Finset.disjoint_left.mp hdisj (Finset.mem_insert_self I todo')
    have hIHI : ∀ (l' : ℕ) {K : Type u} [Field K] {Z : Fin I.card → Type v} [∀ i, Fintype (Z i)]
        (U : (∀ i, Z i) → K), Fk l' ≤ Function.partitionRank U →
        ∃ Y : ∀ i, Finset (Z i), (∀ i, (Y i).card ≤ Sk l') ∧
          l' ≤ Function.partitionRank (fun y : ∀ i, Y i ↦ U (fun i ↦ (y i).val)) := by
      cases hIcard
      exact hIHk
    obtain ⟨S₁, M₁, L₁, Pbd₁, hStep₁⟩ :=
      eliminate_single_slice_bounded hd hiI (hIcard ▸ hk2) (hIcard ▸ hkd) Fk Sk hIHI
        doneSet hdone_0 (fun J hJ ↦ (hdone_card J hJ).trans hIcard.symm) hI_not_done M_cur L_cur
    have hdisj' : Disjoint todo' (insert I doneSet) :=
      Finset.disjoint_insert_right.mpr
        ⟨hI_not_todo, Finset.disjoint_of_subset_left (Finset.subset_insert I todo') hdisj⟩
    have htodo'_0 : ∀ J ∈ todo', (⟨0, by omega⟩ : Fin d) ∈ J :=
      fun J hJ ↦ htodo_0 J (Finset.mem_insert_of_mem hJ)
    have htodo'_card : ∀ J ∈ todo', J.card = k :=
      fun J hJ ↦ htodo_card J (Finset.mem_insert_of_mem hJ)
    have hdone'_0 : ∀ J ∈ insert I doneSet, (⟨0, by omega⟩ : Fin d) ∈ J := fun J hJ ↦ by
      rcases Finset.mem_insert.mp hJ with rfl | hJd
      · exact hiI
      · exact hdone_0 J hJd
    have hdone'_card : ∀ J ∈ insert I doneSet, J.card = k := fun J hJ ↦ by
      rcases Finset.mem_insert.mp hJ with rfl | hJd
      · exact hIcard
      · exact hdone_card J hJd
    obtain ⟨S₂, M₂, L₂, Pbd₂, hStep₂⟩ :=
      ih (insert I doneSet) hdisj' htodo'_0 htodo'_card hdone'_0 hdone'_card M₁ L₁
    refine ⟨max S₁ S₂, M₂, L₂, Pbd₁ + Pbd₂,
      fun {K} _ {X} _ {S_cur} hS W hW_box hW_gt hW_done ↦ ?_⟩
    obtain ⟨P₁, hP₁_pr, hW₁_box, hW₁_gt, hW₁_done⟩ :=
      hStep₁ ((le_max_left S₁ S₂).trans hS) W hW_box
        (fun J hiJ hIJ hJd y ↦ hW_gt J hiJ (hIcard ▸ hIJ) hJd y) hW_done
    obtain ⟨P₂, hP₂_pr, hW₂_box, hW₂_gt, hW₂_done⟩ :=
      hStep₂ ((le_max_right S₁ S₂).trans hS) (W - P₁) hW₁_box
        (fun J hiJ hIJ hJd y ↦ hW₁_gt J hiJ (hIcard.symm ▸ hIJ) hJd y) hW₁_done
    have hsub_add : W - P₁ - P₂ = W - (P₁ + P₂) := sub_sub W P₁ P₂
    rw [hsub_add] at hW₂_box hW₂_gt hW₂_done
    have hunion_eq : insert I todo' ∪ doneSet = todo' ∪ insert I doneSet := by
      ext J
      simp
    rw [← hunion_eq] at hW₂_done
    exact ⟨P₁ + P₂, (Function.partitionRank_add_le P₁ P₂).trans (Nat.add_le_add hP₁_pr hP₂_pr),
      hW₂_box, hW₂_gt, hW₂_done⟩

private lemma eliminate_all_layers_bounded {d : ℕ} (hd : 3 ≤ d)
    (F_ih S_ih : ℕ → ℕ → ℕ)
    (hIH : ∀ {k : ℕ}, 2 ≤ k → k < d →
      ∀ (l' : ℕ) {K : Type u} [Field K] {Z : Fin k → Type v} [∀ i, Fintype (Z i)]
        (U : (∀ i, Z i) → K), F_ih k l' ≤ Function.partitionRank U →
        ∃ Y : ∀ i, Finset (Z i), (∀ i, (Y i).card ≤ S_ih k l') ∧
          l' ≤ Function.partitionRank (fun y : ∀ i, Y i ↦ U (fun i ↦ (y i).val)))
    (M_init : ℕ) (s : ℕ) (hs : s ≤ d - 2) :
    ∃ S_req M_out L_out P_bd : ℕ,
      ∀ {K : Type u} [Field K] {X : Fin d → Type v} [∀ i, Fintype (X i)]
        {S_cur : ℕ} (_ : S_req ≤ S_cur) (T : (∀ i, X i) → K),
        (∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ S_cur) →
          Function.partitionRank (fun y : ∀ i, Y i ↦ T (fun i ↦ (y i).val)) ≤ M_init) →
        ∃ P : (∀ i, X i) → K,
          Function.partitionRank P ≤ P_bd ∧
          (∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ S_cur) →
            Function.partitionRank (fun y : ∀ i, Y i ↦ (T - P) (fun i ↦ (y i).val)) ≤ M_out) ∧
          (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
            d - s ≤ J.card → J.card ≤ d - 1 →
            ∀ y : ∀ j : ↥Jᶜ, X j.val,
              Function.partitionRank (subTensorSlice (T - P) J y) ≤ L_out) := by
  classical
  induction s with
  | zero =>
    refine ⟨0, M_init, 0, 0, fun _ T hT_box ↦ ⟨0, by simp, ?_, ?_⟩⟩
    · simpa using hT_box
    · intro J _ hJge hJle
      omega
  | succ s ih =>
    obtain ⟨S₁, M₁, L₁, Pbd₁, hPrev⟩ := ih (by omega)
    let k : ℕ := d - (s + 1)
    have hk2 : 2 ≤ k := by omega
    have hkd : k ≤ d - 1 := by omega
    let layerSet : Finset (Finset (Fin d)) :=
      Finset.univ.filter fun J : Finset (Fin d) ↦ (⟨0, by omega⟩ : Fin d) ∈ J ∧ J.card = k
    obtain ⟨S₂, M₂, L₂, Pbd₂, hLayer⟩ :=
      eliminate_subset_of_layer hd hk2 hkd (F_ih k) (S_ih k) (hIH hk2 (by omega))
        layerSet ∅ (Finset.disjoint_empty_right _)
        (fun J hJ ↦ (Finset.mem_filter.mp hJ).2.1)
        (fun J hJ ↦ (Finset.mem_filter.mp hJ).2.2)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        M₁ L₁
    refine ⟨max S₁ S₂, M₂, L₂, Pbd₁ + Pbd₂,
      fun {K} _ {X} _ {S_cur} hS T hT_box ↦ ?_⟩
    obtain ⟨P₁, hP₁_pr, hW₁_box, hW₁_gt⟩ := hPrev ((le_max_left S₁ S₂).trans hS) T hT_box
    obtain ⟨P₂, hP₂_pr, hW₂_box, hW₂_gt, hW₂_eq⟩ :=
      hLayer ((le_max_right S₁ S₂).trans hS) (T - P₁) hW₁_box
        (fun J hiJ hIJ hJd y ↦ hW₁_gt J hiJ (by omega) hJd y)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    rw [sub_sub] at hW₂_box hW₂_gt hW₂_eq
    refine ⟨P₁ + P₂,
      (Function.partitionRank_add_le P₁ P₂).trans (Nat.add_le_add hP₁_pr hP₂_pr),
      hW₂_box, fun J hiJ hJge hJle y ↦ ?_⟩
    rcases eq_or_lt_of_le hJge with hJcard_eq | hJcard_gt
    · have hmem : J ∈ layerSet ∪ ∅ := Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hiJ, hJcard_eq.symm⟩)
      exact hW₂_eq J hmem y
    · exact hW₂_gt J hiJ hJcard_gt hJle y

/-! ### 4. Main bounded-subtensor theorem (Karam 2026, Theorem 1.1) -/

/-- **High-rank subtensors of bounded size (Karam 2026, Theorem 1.1)**: for every order `d ≥ 2` and
target rank `l : ℕ`, there exist thresholds `F, S : ℕ` depending only on `(d, l)` such that every
order-`d` tensor `T : (∀ i : Fin d, X i) → K` over any field `K` on finite coordinate sets `X i`
with `F ≤ Function.partitionRank T` admits subsets `Y i : Finset (X i)` of size `(Y i).card ≤ S`
whose subtensor restriction has partition rank at least `l`. -/
public theorem exists_bounded_subtensor_partitionRank_ge {d : ℕ} (hd : 2 ≤ d) (l : ℕ) :
    ∃ F S : ℕ, ∀ {K : Type u} [Field K] {X : Fin d → Type v} [∀ i, Fintype (X i)]
      (T : (∀ i, X i) → K),
      F ≤ Function.partitionRank T →
      ∃ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ S) ∧
        l ≤ Function.partitionRank (fun y : ∀ i, Y i ↦ T (fun i ↦ (y i).val)) := by
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd_gt2
    · refine ⟨l, l, fun {K} _ {X} _ T hT ↦ ?_⟩
      classical
      let M : Matrix (X 0) (X 1) K := Matrix.of fun a b ↦ T (Fin.cons a (Fin.cons b finZeroElim))
      have hMrk : l ≤ M.rank := by rwa [← partitionRank_two_eq_matrix_rank_pi]
      obtain ⟨fEmb, gEmb, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hMrk
      let f : Fin l → X 0 := fEmb
      let g : Fin l → X 1 := gEmb
      let Y : ∀ i : Fin 2, Finset (X i) :=
        Fin.cons (Finset.univ.image f) (Fin.cons (Finset.univ.image g) finZeroElim)
      have hYcard : ∀ i : Fin 2, (Y i).card ≤ l :=
        Fin.cases (Finset.card_image_le.trans (by simp))
          (Fin.cases (Finset.card_image_le.trans (by simp)) finZeroElim)
      refine ⟨Y, hYcard, ?_⟩
      let TY : (∀ i : Fin 2, Y i) → K := fun y ↦ T (fun i ↦ (y i).val)
      let MY : Matrix (Y 0) (Y 1) K :=
        Matrix.of fun a b ↦ TY (Fin.cons a (Fin.cons b finZeroElim))
      let fY : Fin l → Y 0 := fun u ↦ ⟨f u, Finset.mem_image_of_mem f (Finset.mem_univ u)⟩
      let gY : Fin l → Y 1 := fun u ↦ ⟨g u, Finset.mem_image_of_mem g (Finset.mem_univ u)⟩
      have hsub_eq : MY.submatrix fY gY = M.submatrix f g := by
        ext u v
        simp only [MY, M, TY, Matrix.submatrix_apply, Matrix.of_apply]
        refine congrArg T (funext fun i ↦ ?_)
        refine Fin.cases rfl (fun j ↦ Fin.cases rfl finZeroElim j) i
      have hsub_rk : (MY.submatrix fY gY).rank = l := by
        rw [hsub_eq]
        simpa using Matrix.rank_of_det_ne_zero hdet
      rw [partitionRank_two_eq_matrix_rank_pi, ← hsub_rk]
      exact Matrix.rank_submatrix_le MY fY gY
    · have hd3 : 3 ≤ d := hd_gt2
      let ihPair : ∀ (k : ℕ), 2 ≤ k → k < d → ℕ → ℕ × ℕ := fun k hk2 hkd l' ↦
        let hex := ih k hkd hk2 l'
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
      let F_ih : ℕ → ℕ → ℕ := fun k l' ↦
        if hk : 2 ≤ k ∧ k < d then (ihPair k hk.1 hk.2 l').1 else 0
      let S_ih : ℕ → ℕ → ℕ := fun k l' ↦
        if hk : 2 ≤ k ∧ k < d then (ihPair k hk.1 hk.2 l').2 else 0
      have hIH : ∀ {k : ℕ}, 2 ≤ k → k < d →
          ∀ (l' : ℕ) {K : Type u} [Field K] {Z : Fin k → Type v} [∀ i, Fintype (Z i)]
            (U : (∀ i, Z i) → K), F_ih k l' ≤ Function.partitionRank U →
            ∃ Y : ∀ i, Finset (Z i), (∀ i, (Y i).card ≤ S_ih k l') ∧
              l' ≤ Function.partitionRank (fun y : ∀ i, Y i ↦ U (fun i ↦ (y i).val)) := by
        intro k hk2 hkd l' K instK Z instZ U
        have hk : 2 ≤ k ∧ k < d := ⟨hk2, hkd⟩
        dsimp only [F_ih, S_ih, ihPair]
        rw [dite_eq_left hk, dite_eq_left hk]
        exact Classical.choose_spec (Classical.choose_spec (ih k hkd hk2 l')) U
      obtain ⟨S_req, M_out, L_out, P_bd, hElim⟩ :=
        eliminate_all_layers_bounded hd3 F_ih S_ih hIH l (d - 2) le_rfl
      let L_star : ℕ := max 1 (max M_out L_out)
      let R : ℕ := (2 * L_star) ^ (2 ^ (d - 2))
      let S : ℕ := max S_req (R + 1)
      let F : ℕ := R + P_bd + 1
      refine ⟨F, S, fun {K} _ {X} _ T hT_high ↦ ?_⟩
      classical
      by_contra hno
      push Not at hno
      have hT_box : ∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ S) →
          Function.partitionRank (fun y : ∀ i, Y i ↦ T (fun i ↦ (y i).val)) ≤ l :=
        fun Y hY ↦ Nat.le_of_lt (hno Y hY)
      obtain ⟨P, hP_pr, hW_box, hW_slice⟩ :=
        hElim (le_max_left S_req (R + 1)) T hT_box
      let W : (∀ i, X i) → K := T - P
      let i0 : Fin d := ⟨0, by omega⟩
      have hW_flat_boxes : ∀ Y : ∀ i, Finset (X i), (∀ i, (Y i).card ≤ R + 1) →
          Function.modeFlatteningRank i0 (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val)) ≤ R := by
        intro Y hY
        have hYS : ∀ i, (Y i).card ≤ S :=
          fun i ↦ (hY i).trans (le_max_right S_req (R + 1))
        have hWY_pr : Function.partitionRank (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val)) ≤ L_star :=
          (hW_box Y hYS).trans ((le_max_left M_out L_out).trans (le_max_right 1 _))
        have hWY_slice : ∀ (J : Finset (Fin d)), i0 ∈ J →
            2 ≤ J.card → J.card ≤ d - 1 →
            ∀ y : ∀ j : ↥Jᶜ, Y j.val,
              Function.partitionRank
                (subTensorSlice (fun x : ∀ i, Y i ↦ W (fun i ↦ (x i).val)) J y) ≤ L_star := by
          intro J hiJ hJ2 hJd y
          rw [subTensorSlice_subBox_eq W Y J y]
          have h1 := Function.partitionRank_comp_le (subTensorSlice W J (fun j ↦ (y j).val))
            (fun k (z : Y (J.orderIsoOfFin rfl k).val) ↦ z.val)
          have h2 := hW_slice J hiJ (by omega) hJd (fun j ↦ (y j).val)
          exact (h1.trans h2).trans ((le_max_right M_out L_out).trans (le_max_right 1 _))
        exact BlockElimination.zero_anchored_flattening_bound (by omega)
          (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val)) (le_max_left 1 _) hWY_pr hWY_slice
      have hW_flat : Function.modeFlatteningRank i0 W ≤ R :=
        modeFlatteningRank_le_of_subboxes i0 W R hW_flat_boxes
      have hcard_d : 2 ≤ Fintype.card (Fin d) := by
        rw [Fintype.card_fin]
        omega
      have hW_pr : Function.partitionRank W ≤ R :=
        (Function.partitionRank_le_modeFlatteningRank hcard_d i0 W).trans hW_flat
      have hT_eq : T = W + P := (sub_add_cancel T P).symm
      have hT_le : Function.partitionRank T ≤ R + P_bd := by
        rw [hT_eq]
        exact (Function.partitionRank_add_le W P).trans (Nat.add_le_add hW_pr hP_pr)
      omega

end TensorRank.BoundedSubtensor

