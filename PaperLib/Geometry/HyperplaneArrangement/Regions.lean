module

public import PaperLib.Geometry.HyperplaneArrangement.Face
public import PaperLib.Geometry.HyperplaneArrangement.Melchior
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buck's Upper Bounds on Regions and Faces of Real Affine Hyperplane Arrangements

Deletion--restriction upper bounds for the number of full-dimensional regions (`FaceOfDim A D`)
and total faces (`Face A`) of any finite real affine hyperplane arrangement `A` on a
`D`-dimensional real vector space `V` (Buck 1943), without assuming general position.

## Main declarations

- `HyperplaneArrangement.card_faceOfDim_top_le`:
  `|FaceOfDim A (finrank ℝ V)| ≤ ∑ k ∈ Finset.range (finrank ℝ V + 1), (Fintype.card ι).choose k`
- `HyperplaneArrangement.card_faceOfDim_top_le_pow`:
  `|FaceOfDim A (finrank ℝ V)| ≤ (Fintype.card ι + 1) ^ finrank ℝ V`
- `HyperplaneArrangement.card_face_le`:
  `|Face A| ≤ ∑ k ∈ Finset.range (finrank ℝ V + 1), 2 ^ k * (Fintype.card ι).choose k`
- `HyperplaneArrangement.card_face_le_pow`:
  `|Face A| ≤ (2 * Fintype.card ι + 1) ^ finrank ℝ V`
- Under standard Lean axioms, concrete witnesses (`card_faceOfDim_coordPlanes_two`,
  `card_faceOfDim_three_concurrent_lines_lt`).

## References

* Mihail N. Kolountzakis, Effie Papageorgiou, *Large sets containing no copies of a given
  infinite sequence*, arXiv:2208.02637 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace HyperplaneArrangement

section Helpers

variable {ι ι' V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma sign_add_eq_of_abs_lt' {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hab; rw [sign_neg h, sign_neg (by linarith [(abs_lt.mp hab).2])]
  · rw [abs_of_pos h] at hab; rw [sign_pos h, sign_pos (by linarith [(abs_lt.mp hab).1])]

private lemma finrank_ker_eq_pred' [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self] at hrn; omega

private lemma finrank_inf_ker_eq_pred' [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    {f : V →ₗ[ℝ] ℝ} {v : V} (hvS : v ∈ S) (hfv : f v ≠ 0) :
    Module.finrank ℝ (S ⊓ LinearMap.ker f : Submodule ℝ V) + 1 = Module.finrank ℝ S := by
  let g : S →ₗ[ℝ] ℝ := f.comp S.subtype
  have hker := finrank_ker_eq_pred' (f := g) fun h ↦
    hfv (by simpa [g] using LinearMap.congr_fun h ⟨v, hvS⟩)
  have heq : (LinearMap.ker g).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf, g, LinearMap.comp_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.property, hy⟩, fun ⟨hxS, hfx⟩ ↦ ⟨⟨x, hxS⟩, hfx, rfl⟩⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective S.subtype (Submodule.injective_subtype S) (LinearMap.ker g)).symm
  rw [heq] at hfin; omega

private lemma vectorSpan_inter_sign_ne_zero' [Finite ι] (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {G : Face (A ∘ Option.some)} {x : V} (hxG : x ∈ G.val) (hx : eval (A none) x ≠ 0) :
    vectorSpan ℝ (faceAt A x).val = vectorSpan ℝ G.val := by
  have hsub : (faceAt A x).val ⊆ G.val := by
    rw [← coarsenFace_eq_iff_subset A Option.some, coarsenFace_faceAt]; exact faceAt_eq_of_mem hxG
  refine le_antisymm (vectorSpan_mono ℝ hsub) fun v hv ↦ ?_
  obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G hxG hv
  let t : ℝ := min (ε / 2) (|eval (A none) x| / (2 * (|(A none).1 v| + 1)))
  have habs_pos : 0 < |eval (A none) x| := abs_pos.mpr hx
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have hxtG : x + t • v ∈ G.val :=
    hmem t (by rw [abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have htv_lt : |t * (A none).1 v| < |eval (A none) x| := by
    have hbd : t * (2 * (|(A none).1 v| + 1)) ≤ |eval (A none) x| :=
      (le_div_iff₀ (by positivity : 0 < 2 * (|(A none).1 v| + 1))).mp (min_le_right _ _)
    rw [abs_mul, abs_of_pos ht_pos]; nlinarith
  have hxtF : x + t • v ∈ (faceAt A x).val := by
    rw [coe_faceAt, mem_faceOfPoint_iff]; funext o; cases o with
    | none =>
      rw [signVector_apply, signVector_apply, eval_add_smul]; exact sign_add_eq_of_abs_lt' hx htv_lt
    | some i =>
      exact congrFun ((signOfFace_eq_signVector hxtG).symm.trans (signOfFace_eq_signVector hxG)) i
  have htv : t • v ∈ vectorSpan ℝ (faceAt A x).val := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxtF (self_mem_faceOfPoint A x)
  have hsm := (vectorSpan ℝ (faceAt A x).val).smul_mem t⁻¹ htv
  rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsm

private lemma vectorSpan_inter_sign_zero' [Finite ι] (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    {G : Face (A ∘ Option.some)} {x : V} (hxG : x ∈ G.val) (hx : eval (A none) x = 0) :
    vectorSpan ℝ (faceAt A x).val = vectorSpan ℝ G.val ⊓ LinearMap.ker (A none).1 := by
  have hsub : (faceAt A x).val ⊆ G.val := by
    rw [← coarsenFace_eq_iff_subset A Option.some, coarsenFace_faceAt]; exact faceAt_eq_of_mem hxG
  refine le_antisymm (le_inf (vectorSpan_mono ℝ hsub) fun v hv ↦
    map_eq_zero_of_mem_vectorSpan_faceOfSign A (signVector A x)
      (by simp [signVector_apply, hx]) hv) fun v hv ↦ ?_
  rcases Submodule.mem_inf.mp hv with ⟨hvG, hfv⟩
  obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G hxG hvG
  have hxtG : x + (ε / 2) • v ∈ G.val := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  have hxtF : x + (ε / 2) • v ∈ (faceAt A x).val := by
    rw [coe_faceAt, mem_faceOfPoint_iff]; funext o; cases o with
    | none =>
      rw [signVector_apply, signVector_apply, eval_add_smul, hx, LinearMap.mem_ker.mp hfv]; simp
    | some i =>
      exact congrFun ((signOfFace_eq_signVector hxtG).symm.trans (signOfFace_eq_signVector hxG)) i
  have htv : (ε / 2) • v ∈ vectorSpan ℝ (faceAt A x).val := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxtF (self_mem_faceOfPoint A x)
  have hsm := (vectorSpan ℝ (faceAt A x).val).smul_mem (ε / 2)⁻¹ htv
  rwa [smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul] at hsm

private lemma sign_const_of_not_split' {h : (V →ₗ[ℝ] ℝ) × ℝ} {S : Set V} (hconv : Convex ℝ S)
    (hns : ¬ ((∃ x ∈ S, eval h x = 0) ∧ (∃ y ∈ S, eval h y ≠ 0)))
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    SignType.sign (eval h y) = SignType.sign (eval h x) := by
  by_cases h0 : ∃ z ∈ S, eval h z = 0
  · have hall : ∀ w ∈ S, eval h w = 0 := fun w hw ↦ by
      by_contra hne; exact hns ⟨h0, ⟨w, hw, hne⟩⟩
    rw [hall y hy, hall x hx]
  · push Not at h0
    have hcontra : ∀ u v, u ∈ S → v ∈ S → eval h u < 0 → 0 < eval h v → False :=
      fun u v hu hv hult hvgt ↦ by
        let d := eval h v - eval h u; have hd : 0 < d := by linarith
        have hab : eval h v / d + -eval h u / d = 1 := by
          dsimp only [d]; rw [← add_div, sub_eq_add_neg]; exact div_self hd.ne'
        refine h0 ((eval h v / d) • u + (-eval h u / d) • v) (hconv hu hv
          (div_nonneg hvgt.le hd.le) (div_nonneg (by linarith) hd.le) hab) ?_
        rw [eval_convex_combo h hab, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        dsimp only [d]; rw [mul_comm (eval h v), neg_mul, sub_eq_add_neg, add_neg_cancel, zero_div]
    rcases lt_or_gt_of_ne (h0 y hy) with hylt | hygt <;>
      rcases lt_or_gt_of_ne (h0 x hx) with hxlt | hxgt
    · rw [sign_neg hylt, sign_neg hxlt]
    · exact (hcontra y x hy hx hylt hxgt).elim
    · exact (hcontra x y hx hy hxlt hygt).elim
    · rw [sign_pos hygt, sign_pos hxgt]

private def restrictToKer {ι : Type*} (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) (x₀ : V) :
    ι → (LinearMap.ker (A none).1 →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ ((A (some i)).1.comp (LinearMap.ker (A none).1).subtype, -eval (A (some i)) x₀)

private lemma eval_restrictToKer {ι : Type*} (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (x₀ : V) (i : ι) (v : LinearMap.ker (A none).1) :
    eval (restrictToKer A x₀ i) v = eval (A (some i)) (x₀ + v.val) := by
  simp only [restrictToKer, eval_def, LinearMap.comp_apply, Submodule.coe_subtype,
    map_add]
  ring

private lemma signVector_restrictToKer {ι : Type*} (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (x₀ : V) (v : LinearMap.ker (A none).1) :
    signVector (restrictToKer A x₀) v = fun i ↦ signVector A (x₀ + v.val) (some i) := by
  funext i
  simp only [signVector_apply, eval_restrictToKer]

private noncomputable def faceRestrictToKerInj
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) (x₀ : V) (hx₀ : eval (A none) x₀ = 0) :
    {F : Face A // ∀ x ∈ F.val, eval (A none) x = 0} ↪ Face (restrictToKer A x₀) where
  toFun F :=
    let x := F.val.property.1.choose
    have hx : eval (A none) x = 0 := F.property x F.val.property.1.choose_spec
    have hmem : x - x₀ ∈ LinearMap.ker (A none).1 := by
      rw [LinearMap.mem_ker, ← eval_sub_eq, hx, hx₀, sub_self]
    faceAt (restrictToKer A x₀) ⟨x - x₀, hmem⟩
  inj' F₁ F₂ hEq := by
    have hx₁ : F₁.val.property.1.choose ∈ F₁.val.val := F₁.val.property.1.choose_spec
    have hx₂ : F₂.val.property.1.choose ∈ F₂.val.val := F₂.val.property.1.choose_spec
    have hv₁ := F₁.property _ hx₁
    have hv₂ := F₂.property _ hx₂
    have hs := (faceAt_eq_iff _ _ _).mp hEq
    rw [signVector_restrictToKer, signVector_restrictToKer] at hs
    simp only [add_sub_cancel] at hs
    apply Subtype.ext
    rw [← faceAt_eq_of_mem hx₁, ← faceAt_eq_of_mem hx₂, faceAt_eq_iff]
    funext o
    cases o with
    | none => simp [signVector_apply, hv₁, hv₂]
    | some i => exact congrFun hs i

private lemma faceDim_faceRestrictToKerInj
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) (x₀ : V) (hx₀ : eval (A none) x₀ = 0)
    (F : {F : Face A // ∀ x ∈ F.val, eval (A none) x = 0}) :
    faceDim (faceRestrictToKerInj A x₀ hx₀ F).val = faceDim F.val.val := by
  let x := F.val.property.1.choose
  have hxF : x ∈ F.val.val := F.val.property.1.choose_spec
  have hx : eval (A none) x = 0 := F.property x hxF
  have hmem : x - x₀ ∈ LinearMap.ker (A none).1 := by
    rw [LinearMap.mem_ker, ← eval_sub_eq, hx, hx₀, sub_self]
  let K := LinearMap.ker (A none).1
  let B := restrictToKer A x₀
  have hcar : (faceAt B ⟨x - x₀, hmem⟩).val = {v : K | x₀ + v.val ∈ F.val.val} := by
    ext v
    rw [coe_faceAt, mem_faceOfPoint_iff, Set.mem_ofPred_eq,
      show F.val.val = faceOfPoint A x by rw [← coe_faceAt, faceAt_eq_of_mem hxF],
      mem_faceOfPoint_iff, funext_iff]
    simp only [B, signVector_restrictToKer, add_sub_cancel, funext_iff]
    constructor
    · intro h o
      cases o with
      | none =>
        have hv0 : (A none).1 v.val = 0 := LinearMap.mem_ker.mp v.property
        have hx1 : (A none).1 x₀ - (A none).2 = 0 := hx₀
        have hx2 : (A none).1 x - (A none).2 = 0 := hx
        simp [signVector_apply, eval_def, map_add, hv0, hx1, hx2]
      | some i => exact h i
    · intro h i
      exact h (some i)
  have heq : (vectorSpan ℝ (faceAt B ⟨x - x₀, hmem⟩).val).map K.subtype =
      vectorSpan ℝ F.val.val := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rw [hcar, Set.mem_ofPred_eq] at hv₁ hv₂
      change v₁.val - v₂.val ∈ vectorSpan ℝ F.val.val
      rw [show v₁.val - v₂.val = (x₀ + v₁.val) - (x₀ + v₂.val) by abel]
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hv₁ hv₂
    · rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have hy₁0 : eval (A none) y₁ = 0 := F.property y₁ hy₁
      have hy₂0 : eval (A none) y₂ = 0 := F.property y₂ hy₂
      have hm₁ : y₁ - x₀ ∈ K := by rw [LinearMap.mem_ker, ← eval_sub_eq, hy₁0, hx₀, sub_self]
      have hm₂ : y₂ - x₀ ∈ K := by rw [LinearMap.mem_ker, ← eval_sub_eq, hy₂0, hx₀, sub_self]
      have hv₁ : (⟨y₁ - x₀, hm₁⟩ : K) ∈ (faceAt B ⟨x - x₀, hmem⟩).val := by
        rw [hcar, Set.mem_ofPred_eq]; simpa [add_sub_cancel] using hy₁
      have hv₂ : (⟨y₂ - x₀, hm₂⟩ : K) ∈ (faceAt B ⟨x - x₀, hmem⟩).val := by
        rw [hcar, Set.mem_ofPred_eq]; simpa [add_sub_cancel] using hy₂
      have hvs : (⟨y₁ - x₀, hm₁⟩ : K) -ᵥ ⟨y₂ - x₀, hm₂⟩ ∈
          vectorSpan ℝ (faceAt B ⟨x - x₀, hmem⟩).val :=
        vsub_mem_vectorSpan ℝ hv₁ hv₂
      refine ⟨_, hvs, ?_⟩
      simp [vsub_eq_sub]
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective K.subtype (Submodule.injective_subtype K)
      (vectorSpan ℝ (faceAt B ⟨x - x₀, hmem⟩).val))
  change Module.finrank ℝ ↥(vectorSpan ℝ (faceAt B ⟨x - x₀, hmem⟩).val) =
    Module.finrank ℝ ↥(vectorSpan ℝ F.val.val)
  rw [hfin]
  exact congrArg (fun S : Submodule ℝ V ↦ Module.finrank ℝ S) heq

private lemma card_face_equiv [Finite ι] [Finite ι']
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) :
    Fintype.card (Face (A ∘ e)) = Fintype.card (Face A) := by
  classical
  have hface_iff : ∀ S : Set V, IsFace (A ∘ e) S ↔ IsFace A S := fun S ↦ by
    rw [isFace_iff_exists_point, isFace_iff_exists_point]
    exact exists_congr fun x ↦ by
      rw [show faceOfPoint (A ∘ e) x = faceOfPoint A x from by
        ext y; simp only [mem_faceOfPoint_iff, funext_iff, signVector_apply, Function.comp_apply]
        exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i' ↦ h (e i')⟩]
  exact Fintype.card_congr
    { toFun := fun F ↦ ⟨F.val, (hface_iff F.val).mp F.property⟩
      invFun := fun F ↦ ⟨F.val, (hface_iff F.val).mpr F.property⟩
      left_inv := fun _ ↦ Face.ext rfl
      right_inv := fun _ ↦ Face.ext rfl }

private lemma card_faceOfDim_equiv [Finite ι] [Finite ι']
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) (k : ℕ) :
    Fintype.card (FaceOfDim (A ∘ e) k) = Fintype.card (FaceOfDim A k) := by
  classical
  have hface_iff : ∀ S : Set V, IsFace (A ∘ e) S ↔ IsFace A S := fun S ↦ by
    rw [isFace_iff_exists_point, isFace_iff_exists_point]
    exact exists_congr fun x ↦ by
      rw [show faceOfPoint (A ∘ e) x = faceOfPoint A x from by
        ext y; simp only [mem_faceOfPoint_iff, funext_iff, signVector_apply, Function.comp_apply]
        exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i' ↦ h (e i')⟩]
  exact Fintype.card_congr
    { toFun := fun F ↦ ⟨⟨F.val.val, (hface_iff F.val.val).mp F.val.property⟩, F.property⟩
      invFun := fun F ↦ ⟨⟨F.val.val, (hface_iff F.val.val).mpr F.val.property⟩, F.property⟩
      left_inv := fun _ ↦ FaceOfDim.ext (Face.ext rfl)
      right_inv := fun _ ↦ FaceOfDim.ext (Face.ext rfl) }

end Helpers

/-! ### Deletion--restriction recurrences and Buck's polynomial bounds -/

section BuckBounds

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma card_faceOfDim_top_option_le [Finite ι] [FiniteDimensional ℝ V]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    let _ := Classical.propDecidable
    Fintype.card (FaceOfDim A (Module.finrank ℝ V)) ≤
      Fintype.card (FaceOfDim (A ∘ Option.some) (Module.finrank ℝ V)) +
        if h : (A none).1 ≠ 0 ∧ ∃ x₀ : V, eval (A none) x₀ = 0 then
          Fintype.card (FaceOfDim (restrictToKer A h.2.choose)
            (Module.finrank ℝ (LinearMap.ker (A none).1)))
        else 0 := by
  classical
  set D := Module.finrank ℝ V
  let splitG : Finset (FaceOfDim (A ∘ Option.some) D) :=
    Finset.univ.filter fun G ↦
      (∃ x ∈ G.val.val, eval (A none) x = 0) ∧ (∃ y ∈ G.val.val, eval (A none) y ≠ 0)
  have hfib_sum :
      Fintype.card (FaceOfDim A D) =
        ∑ G : FaceOfDim (A ∘ Option.some) D,
          #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val} := by
    let g : FaceOfDim A D → FaceOfDim (A ∘ Option.some) D := fun F ↦
      ⟨coarsenFace A Option.some F.val, by
        have hsub : F.val.val ⊆ (coarsenFace A Option.some F.val).val := by
          rw [← coarsenFace_eq_iff_subset]
        have hle := faceDim_mono hsub
        have htop := faceDim_le_finrank (coarsenFace A Option.some F.val).val
        rw [F.property] at hle
        exact le_antisymm htop hle⟩
    rw [← Finset.card_univ (α := FaceOfDim A D), Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ FaceOfDim.ext h⟩
  have hperG : ∀ G : FaceOfDim (A ∘ Option.some) D,
      #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val} ≤
        1 + if G ∈ splitG then 1 else 0 := by
    intro G
    by_cases hG : G ∈ splitG
    · simp only [hG, ↓reduceIte]
      obtain ⟨⟨x₀, hx₀G, hx₀⟩, ⟨y, hyG, hy⟩⟩ := (Finset.mem_filter.mp hG).2
      have hvG : y - x₀ ∈ vectorSpan ℝ G.val.val := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyG hx₀G
      have hfv : (A none).1 (y - x₀) ≠ 0 := by rw [← eval_sub_eq, hx₀, sub_zero]; exact hy
      obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G.val hx₀G hvG
      have h1G := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
      have h2G := hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
      obtain ⟨xp, hxpG, hxp, xm, hxmG, hxm⟩ :
          ∃ xp ∈ G.val.val, 0 < eval (A none) xp ∧ ∃ xm ∈ G.val.val, eval (A none) xm < 0 := by
        rcases lt_or_gt_of_ne hfv with _ | _
        · exact ⟨_, h2G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith,
                 _, h1G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith⟩
        · exact ⟨_, h1G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith,
                 _, h2G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith⟩
      have hsub : (Finset.univ.filter fun F : FaceOfDim A D ↦
          coarsenFace A Option.some F.val = G.val) ⊆
            ({⟨faceAt A xp, by
                rw [faceDim_def, vectorSpan_inter_sign_ne_zero' A hxpG hxp.ne']; exact G.property⟩,
              ⟨faceAt A xm, by
                rw [faceDim_def, vectorSpan_inter_sign_ne_zero' A hxmG hxm.ne]; exact G.property⟩} :
                Finset (FaceOfDim A D)) := by
        intro F hF
        have hFc : coarsenFace A Option.some F.val = G.val := (Finset.mem_filter.mp hF).2
        obtain ⟨z, hzF⟩ := F.val.property.1
        have hzG : z ∈ G.val.val :=
            ((coarsenFace_eq_iff_subset A Option.some F.val G.val).mp hFc) hzF
        have hsome : ∀ w ∈ G.val.val, ∀ i : ι, signVector A z (some i) = signVector A w (some i) :=
          fun w hwG i ↦ congrFun ((signOfFace_eq_signVector hzG).symm.trans
            (signOfFace_eq_signVector hwG)) i
        rcases lt_trichotomy (eval (A none) z) 0 with hlt | heq | hgt
        · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
          apply FaceOfDim.ext; dsimp only
          rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, sign_neg hlt, sign_neg hxm]
          | some i => exact hsome xm hxmG i
        · exfalso
          have hdim0 : faceDim F.val.val + 1 = faceDim G.val.val := by
            rw [← faceAt_eq_of_mem hzF, faceDim_def, faceDim_def,
              vectorSpan_inter_sign_zero' A hzG heq]
            have hvz : y - z ∈ vectorSpan ℝ G.val.val := by
              simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyG hzG
            have hfvz : (A none).1 (y - z) ≠ 0 := by rw [← eval_sub_eq, heq, sub_zero]; exact hy
            exact finrank_inf_ker_eq_pred' (vectorSpan ℝ G.val.val) hvz hfvz
          rw [F.property, G.property] at hdim0; omega
        · refine Finset.mem_insert.mpr (Or.inl ?_)
          apply FaceOfDim.ext; dsimp only
          rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, sign_pos hgt, sign_pos hxp]
          | some i => exact hsome xp hxpG i
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp only [hG, ↓reduceIte, add_zero]
      have hns : ¬ ((∃ x ∈ G.val.val, eval (A none) x = 0) ∧
          (∃ y ∈ G.val.val, eval (A none) y ≠ 0)) :=
        fun h ↦ hG (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨x₀, hx₀G⟩ := G.val.property.1
      have hcar : (faceAt A x₀).val = G.val.val := by
        ext y; rw [coe_faceAt, mem_faceOfPoint_iff]; constructor
        · exact fun h ↦ ((coarsenFace_eq_iff_subset A Option.some (faceAt A x₀) G.val).mp
            (by rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hx₀G)) h
        · intro hyG; funext o; cases o with
          | none => exact sign_const_of_not_split' G.val.property.convex hns hx₀G hyG
          | some i => exact congrFun ((signOfFace_eq_signVector hyG).symm.trans
              (signOfFace_eq_signVector hx₀G)) i
      have hsub : (Finset.univ.filter fun F : FaceOfDim A D ↦
          coarsenFace A Option.some F.val = G.val) ⊆
            ({⟨faceAt A x₀, by rw [hcar]; exact G.property⟩} : Finset (FaceOfDim A D)) := by
        intro F hF
        refine Finset.mem_singleton.mpr ?_
        apply FaceOfDim.ext; dsimp only
        obtain ⟨z, hzF⟩ := F.val.property.1
        rw [← faceAt_eq_of_mem hzF]
        exact faceAt_eq_of_mem (hcar.symm ▸
          ((coarsenFace_eq_iff_subset A Option.some F.val G.val).mp
              (Finset.mem_filter.mp hF).2) hzF)
      exact (Finset.card_le_card hsub).trans (Finset.card_le_one.mpr fun a ha b hb ↦ by
        obtain rfl := Finset.mem_singleton.mp ha
        obtain rfl := Finset.mem_singleton.mp hb
        rfl)
  have hsum_le :
      Fintype.card (FaceOfDim A D) ≤
        Fintype.card (FaceOfDim (A ∘ Option.some) D) + splitG.card := by
    rw [hfib_sum]
    calc ∑ G : FaceOfDim (A ∘ Option.some) D,
            #{F : FaceOfDim A D | coarsenFace A Option.some F.val = G.val}
      _ ≤ ∑ G : FaceOfDim (A ∘ Option.some) D, (1 + if G ∈ splitG then 1 else 0) :=
          Finset.sum_le_sum fun G _ ↦ hperG G
      _ = (∑ _ : FaceOfDim (A ∘ Option.some) D, 1) +
            (∑ G : FaceOfDim (A ∘ Option.some) D, if G ∈ splitG then 1 else 0) :=
          Finset.sum_add_distrib
      _ = Fintype.card (FaceOfDim (A ∘ Option.some) D) + splitG.card := by
          simp [Finset.sum_ite_mem]
  refine hsum_le.trans (Nat.add_le_add_left ?_ _)
  split_ifs with hcond
  · set x₀ := hcond.2.choose
    have hx₀ : eval (A none) x₀ = 0 := hcond.2.choose_spec
    have hker_dim : Module.finrank ℝ (LinearMap.ker (A none).1) + 1 = D :=
      finrank_ker_eq_pred' hcond.1
    let φ : splitG → FaceOfDim (restrictToKer A x₀) (Module.finrank ℝ (LinearMap.ker (A none).1)) :=
      fun G ↦
        let hG := (Finset.mem_filter.mp G.property).2
        let z := hG.1.choose
        have hzG : z ∈ G.val.val.val := hG.1.choose_spec.1
        have hz0 : eval (A none) z = 0 := hG.1.choose_spec.2
        have hzero : ∀ w ∈ (faceAt A z).val, eval (A none) w = 0 := fun w hw ↦ by
          have hsz := congrFun ((signOfFace_eq_signVector hw).symm.trans
            (signOfFace_eq_signVector (self_mem_faceOfPoint A z))) none
          simp only [signVector_apply] at hsz
          exact sign_eq_zero_iff.mp (hsz.trans (sign_eq_zero_iff.mpr hz0))
        ⟨faceRestrictToKerInj A x₀ hx₀ ⟨faceAt A z, hzero⟩, by
          rw [faceDim_faceRestrictToKerInj]
          have hdim0 : faceDim (faceAt A z).val + 1 = faceDim G.val.val.val := by
            rw [faceDim_def, faceDim_def, vectorSpan_inter_sign_zero' A hzG hz0]
            have hvG : hG.2.choose - z ∈ vectorSpan ℝ G.val.val.val := by
              simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hG.2.choose_spec.1 hzG
            have hfv : (A none).1 (hG.2.choose - z) ≠ 0 := by
              rw [← eval_sub_eq, hz0, sub_zero]; exact hG.2.choose_spec.2
            exact finrank_inf_ker_eq_pred' (vectorSpan ℝ G.val.val.val) hvG hfv
          have hF : faceDim (⟨faceAt A z, hzero⟩ :
              {F : Face A // ∀ x ∈ F.val, eval (A none) x = 0}).val.val =
              faceDim (faceAt A z).val := rfl
          rw [hF, G.val.property] at hdim0
          omega⟩
    have hφ_inj : Function.Injective φ := by
      intro G₁ G₂ hEq
      have hEq1 : (φ G₁).val = (φ G₂).val := congrArg Subtype.val hEq
      have hEqF := (faceRestrictToKerInj A x₀ hx₀).injective hEq1
      have hEqFace : faceAt A (Finset.mem_filter.mp G₁.property).2.1.choose =
          faceAt A (Finset.mem_filter.mp G₂.property).2.1.choose := congrArg Subtype.val hEqF
      have hc := congrArg (coarsenFace A Option.some) hEqFace
      have hm₁ : (Finset.mem_filter.mp G₁.property).2.1.choose ∈ G₁.val.val.val :=
        (Finset.mem_filter.mp G₁.property).2.1.choose_spec.1
      have hm₂ : (Finset.mem_filter.mp G₂.property).2.1.choose ∈ G₂.val.val.val :=
        (Finset.mem_filter.mp G₂.property).2.1.choose_spec.1
      rw [coarsenFace_faceAt, coarsenFace_faceAt, faceAt_eq_of_mem hm₁, faceAt_eq_of_mem hm₂] at hc
      exact Subtype.ext (Subtype.ext hc)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro G _ hG
    apply hcond
    refine ⟨fun hf0 ↦ ?_, ⟨hG.1.choose, hG.1.choose_spec.2⟩⟩
    have hvG : (A none).1 (hG.2.choose - hG.1.choose) ≠ 0 := by
      rw [← eval_sub_eq, hG.1.choose_spec.2, sub_zero]; exact hG.2.choose_spec.2
    rw [hf0] at hvG
    exact hvG rfl

private lemma card_face_option_le [Finite ι]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    let _ := Classical.propDecidable
    Fintype.card (Face A) ≤
      Fintype.card (Face (A ∘ Option.some)) +
        if h : (A none).1 ≠ 0 ∧ ∃ x₀ : V, eval (A none) x₀ = 0 then
          2 * Fintype.card (Face (restrictToKer A h.2.choose))
        else 0 := by
  classical
  let splitG : Finset (Face (A ∘ Option.some)) :=
    Finset.univ.filter fun G ↦
      (∃ x ∈ G.val, eval (A none) x = 0) ∧ (∃ y ∈ G.val, eval (A none) y ≠ 0)
  have hfib_sum' :
      Fintype.card (Face A) =
        ∑ G : Face (A ∘ Option.some),
          #{F : Face A | coarsenFace A Option.some F = G} := by
    rw [← Finset.card_univ (α := Face A), Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := coarsenFace A Option.some)
        (t := (Finset.univ : Finset (Face (A ∘ Option.some)))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hperG : ∀ G : Face (A ∘ Option.some),
      #{F : Face A | coarsenFace A Option.some F = G} ≤
        1 + if G ∈ splitG then 2 else 0 := by
    intro G
    by_cases hG : G ∈ splitG
    · simp only [hG, ↓reduceIte]
      obtain ⟨⟨x₀, hx₀G, hx₀⟩, ⟨y, hyG, hy⟩⟩ := (Finset.mem_filter.mp hG).2
      have hvG : y - x₀ ∈ vectorSpan ℝ G.val := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyG hx₀G
      have hfv : (A none).1 (y - x₀) ≠ 0 := by rw [← eval_sub_eq, hx₀, sub_zero]; exact hy
      obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G hx₀G hvG
      have h1G := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
      have h2G := hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
      obtain ⟨xp, hxpG, hxp, xm, hxmG, hxm⟩ :
          ∃ xp ∈ G.val, 0 < eval (A none) xp ∧ ∃ xm ∈ G.val, eval (A none) xm < 0 := by
        rcases lt_or_gt_of_ne hfv with _ | _
        · exact ⟨_, h2G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith,
                 _, h1G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith⟩
        · exact ⟨_, h1G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith,
                 _, h2G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith⟩
      have hsub : (Finset.univ.filter fun F : Face A ↦ coarsenFace A Option.some F = G) ⊆
          ({faceAt A x₀, faceAt A xp, faceAt A xm} : Finset (Face A)) := by
        intro F hF
        have hFc : coarsenFace A Option.some F = G := (Finset.mem_filter.mp hF).2
        obtain ⟨z, hzF⟩ := F.property.1
        have hzG : z ∈ G.val := ((coarsenFace_eq_iff_subset A Option.some F G).mp hFc) hzF
        have hsome : ∀ w ∈ G.val, ∀ i : ι, signVector A z (some i) = signVector A w (some i) :=
          fun w hwG i ↦ congrFun ((signOfFace_eq_signVector hzG).symm.trans
            (signOfFace_eq_signVector hwG)) i
        rcases lt_trichotomy (eval (A none) z) 0 with hlt | heq | hgt
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_))
          rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, sign_neg hlt, sign_neg hxm]
          | some i => exact hsome xm hxmG i
        · refine Finset.mem_insert.mpr (Or.inl ?_)
          rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, heq, hx₀]
          | some i => exact hsome x₀ hx₀G i
        · refine Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl ?_))
          rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, sign_pos hgt, sign_pos hxp]
          | some i => exact hsome xp hxpG i
      exact (Finset.card_le_card hsub).trans Finset.card_le_three
    · simp only [hG, ↓reduceIte, add_zero]
      have hns : ¬ ((∃ x ∈ G.val, eval (A none) x = 0) ∧ (∃ y ∈ G.val, eval (A none) y ≠ 0)) :=
        fun h ↦ hG (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨x₀, hx₀G⟩ := G.property.1
      have hcar : (faceAt A x₀).val = G.val := by
        ext y; rw [coe_faceAt, mem_faceOfPoint_iff]; constructor
        · exact fun h ↦ ((coarsenFace_eq_iff_subset A Option.some (faceAt A x₀) G).mp
            (by rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hx₀G)) h
        · intro hyG; funext o; cases o with
          | none => exact sign_const_of_not_split' G.property.convex hns hx₀G hyG
          | some i => exact congrFun ((signOfFace_eq_signVector hyG).symm.trans
              (signOfFace_eq_signVector hx₀G)) i
      have hsub : (Finset.univ.filter fun F : Face A ↦ coarsenFace A Option.some F = G) ⊆
          ({faceAt A x₀} : Finset (Face A)) := by
        intro F hF
        rw [Finset.mem_singleton]
        obtain ⟨z, hzF⟩ := F.property.1
        rw [← faceAt_eq_of_mem hzF]
        exact faceAt_eq_of_mem (hcar.symm ▸
          ((coarsenFace_eq_iff_subset A Option.some F G).mp (Finset.mem_filter.mp hF).2) hzF)
      exact (Finset.card_le_card hsub).trans (by simp)
  have hsum_le :
      Fintype.card (Face A) ≤ Fintype.card (Face (A ∘ Option.some)) + 2 * splitG.card := by
    rw [hfib_sum']
    calc ∑ G : Face (A ∘ Option.some), #{F : Face A | coarsenFace A Option.some F = G}
      _ ≤ ∑ G : Face (A ∘ Option.some), (1 + if G ∈ splitG then 2 else 0) :=
          Finset.sum_le_sum fun G _ ↦ hperG G
      _ = (∑ _ : Face (A ∘ Option.some), 1) +
            (∑ G : Face (A ∘ Option.some), if G ∈ splitG then 2 else 0) :=
          Finset.sum_add_distrib
      _ = Fintype.card (Face (A ∘ Option.some)) + 2 * splitG.card := by
          simp [Finset.sum_ite_mem, mul_comm]
  refine hsum_le.trans (Nat.add_le_add_left ?_ _)
  split_ifs with hcond
  · set x₀ := hcond.2.choose
    have hx₀ : eval (A none) x₀ = 0 := hcond.2.choose_spec
    let φ : splitG → Face (restrictToKer A x₀) := fun G ↦
      let hG := (Finset.mem_filter.mp G.property).2
      let z := hG.1.choose
      have hz0 : eval (A none) z = 0 := hG.1.choose_spec.2
      have hzero : ∀ w ∈ (faceAt A z).val, eval (A none) w = 0 := fun w hw ↦ by
        have hsz := congrFun ((signOfFace_eq_signVector hw).symm.trans
          (signOfFace_eq_signVector (self_mem_faceOfPoint A z))) none
        simp only [signVector_apply] at hsz
        exact sign_eq_zero_iff.mp (hsz.trans (sign_eq_zero_iff.mpr hz0))
      faceRestrictToKerInj A x₀ hx₀ ⟨faceAt A z, hzero⟩
    have hφ_inj : Function.Injective φ := by
      intro G₁ G₂ hEq
      have hEqF := (faceRestrictToKerInj A x₀ hx₀).injective hEq
      have hEqFace : faceAt A (Finset.mem_filter.mp G₁.property).2.1.choose =
          faceAt A (Finset.mem_filter.mp G₂.property).2.1.choose := congrArg Subtype.val hEqF
      have hc := congrArg (coarsenFace A Option.some) hEqFace
      have hm₁ : (Finset.mem_filter.mp G₁.property).2.1.choose ∈ G₁.val.val :=
        (Finset.mem_filter.mp G₁.property).2.1.choose_spec.1
      have hm₂ : (Finset.mem_filter.mp G₂.property).2.1.choose ∈ G₂.val.val :=
        (Finset.mem_filter.mp G₂.property).2.1.choose_spec.1
      rw [coarsenFace_faceAt, coarsenFace_faceAt, faceAt_eq_of_mem hm₁, faceAt_eq_of_mem hm₂] at hc
      exact Subtype.ext hc
    exact Nat.mul_le_mul_left 2
      (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj)
  · rw [Nat.le_zero, Nat.mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine Or.inr fun G _ hG ↦ ?_
    apply hcond
    refine ⟨fun hf0 ↦ ?_, ⟨hG.1.choose, hG.1.choose_spec.2⟩⟩
    have hvG : (A none).1 (hG.2.choose - hG.1.choose) ≠ 0 := by
      rw [← eval_sub_eq, hG.1.choose_spec.2, sub_zero]; exact hG.2.choose_spec.2
    rw [hf0] at hvG
    exact hvG rfl

private lemma choose_sum_recurrence (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), n.choose k + ∑ k ∈ Finset.range d, n.choose k =
      ∑ k ∈ Finset.range (d + 1), (n + 1).choose k := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_succ' (fun k ↦ (n + 1).choose k) (d + 1), Nat.choose_zero_right,
      Finset.sum_range_succ' (fun k ↦ n.choose k) (d + 1), Nat.choose_zero_right]
    simp_rw [Nat.choose_succ_succ]
    rw [Finset.sum_add_distrib]
    ring

private lemma two_pow_choose_sum_recurrence (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), 2 ^ k * n.choose k +
        2 * ∑ k ∈ Finset.range d, 2 ^ k * n.choose k =
      ∑ k ∈ Finset.range (d + 1), 2 ^ k * (n + 1).choose k := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_succ' (fun k ↦ 2 ^ k * (n + 1).choose k) (d + 1), Nat.choose_zero_right,
      pow_zero, mul_one, Finset.sum_range_succ' (fun k ↦ 2 ^ k * n.choose k) (d + 1),
      Nat.choose_zero_right, pow_zero, mul_one, Finset.mul_sum]
    simp_rw [Nat.choose_succ_succ, mul_add, pow_succ', ← mul_assoc]
    rw [Finset.sum_add_distrib]
    ring

private lemma card_faceOfDim_top_le_aux :
    ∀ (d n : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → ∀ (A : Fin n → (V →ₗ[ℝ] ℝ) × ℝ),
        Fintype.card (FaceOfDim A d) ≤ ∑ k ∈ Finset.range (d + 1), n.choose k
  | d, 0, V, _, _, _, hd, A => by
    subst hd
    have hcard : Fintype.card (FaceOfDim A (Module.finrank ℝ V)) ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun F₁ F₂ ↦ ?_⟩
      obtain ⟨x₁, hx₁⟩ := F₁.val.property.1
      obtain ⟨x₂, hx₂⟩ := F₂.val.property.1
      apply FaceOfDim.ext
      rw [← faceAt_eq_of_mem hx₁, ← faceAt_eq_of_mem hx₂, faceAt_eq_iff]
      funext i; exact Fin.elim0 i
    calc Fintype.card (FaceOfDim A (Module.finrank ℝ V))
      _ ≤ 1 := hcard
      _ = ∑ k ∈ Finset.range 1, (0 : ℕ).choose k := by simp
      _ ≤ ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), (0 : ℕ).choose k := by
          refine Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  | 0, n + 1, V, _, _, _, hd, A => by
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    have hcard : Fintype.card (FaceOfDim A 0) ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun F₁ F₂ ↦ ?_⟩
      obtain ⟨x₁, hx₁⟩ := F₁.val.property.1
      obtain ⟨x₂, hx₂⟩ := F₂.val.property.1
      rw [Subsingleton.elim x₁ x₂] at hx₁
      apply FaceOfDim.ext
      rw [← faceAt_eq_of_mem hx₁, ← faceAt_eq_of_mem hx₂]
    calc Fintype.card (FaceOfDim A 0)
      _ ≤ 1 := hcard
      _ = ∑ k ∈ Finset.range (0 + 1), (n + 1).choose k := by simp
  | d + 1, n + 1, V, _, _, _, hd, A => by
    classical
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ o.elim 0 Fin.succ
        invFun := Fin.cases none some
        left_inv := fun o ↦ by cases o <;> rfl
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← card_faceOfDim_equiv A e (d + 1), ← hd]
    have hrec := card_faceOfDim_top_option_le (A ∘ e)
    have ih1 := card_faceOfDim_top_le_aux (d + 1) n V hd ((A ∘ e) ∘ Option.some)
    have htail : (let _ := Classical.propDecidable; if h : ((A ∘ e) none).1 ≠ 0 ∧
        ∃ x₀ : V, eval ((A ∘ e) none) x₀ = 0 then
        Fintype.card (FaceOfDim (restrictToKer (A ∘ e) h.2.choose)
          (Module.finrank ℝ (LinearMap.ker ((A ∘ e) none).1)))
      else 0) ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := by
      split_ifs with h
      · have hker : Module.finrank ℝ (LinearMap.ker ((A ∘ e) none).1) = d := by
          have := finrank_ker_eq_pred' h.1
          omega
        have haux := card_faceOfDim_top_le_aux d n (LinearMap.ker ((A ∘ e) none).1) hker
          (restrictToKer (A ∘ e) h.2.choose)
        rwa [hker]
      · exact Nat.zero_le _
    rw [← hd] at ih1
    calc Fintype.card (FaceOfDim (A ∘ e) (Module.finrank ℝ V))
      _ ≤ Fintype.card (FaceOfDim ((A ∘ e) ∘ Option.some) (Module.finrank ℝ V)) +
            (let _ := Classical.propDecidable; if h : ((A ∘ e) none).1 ≠ 0 ∧
                ∃ x₀ : V, eval ((A ∘ e) none) x₀ = 0 then
              Fintype.card (FaceOfDim (restrictToKer (A ∘ e) h.2.choose)
                (Module.finrank ℝ (LinearMap.ker ((A ∘ e) none).1)))
            else 0) := hrec
      _ ≤ ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), n.choose k +
            ∑ k ∈ Finset.range (d + 1), n.choose k := Nat.add_le_add ih1 htail
      _ = ∑ k ∈ Finset.range (d + 1 + 1), (n + 1).choose k := by
          rw [hd]; exact choose_sum_recurrence n (d + 1)
      _ = ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), (n + 1).choose k := by rw [hd]

private lemma card_face_le_aux :
    ∀ (d n : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → ∀ (A : Fin n → (V →ₗ[ℝ] ℝ) × ℝ),
        Fintype.card (Face A) ≤ ∑ k ∈ Finset.range (d + 1), 2 ^ k * n.choose k
  | d, 0, V, _, _, _, hd, A => by
    subst hd
    have hcard : Fintype.card (Face A) ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun F₁ F₂ ↦ ?_⟩
      obtain ⟨x₁, hx₁⟩ := F₁.property.1
      obtain ⟨x₂, hx₂⟩ := F₂.property.1
      rw [← faceAt_eq_of_mem hx₁, ← faceAt_eq_of_mem hx₂, faceAt_eq_iff]
      funext i; exact Fin.elim0 i
    calc Fintype.card (Face A)
      _ ≤ 1 := hcard
      _ = ∑ k ∈ Finset.range 1, 2 ^ k * (0 : ℕ).choose k := by simp
      _ ≤ ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), 2 ^ k * (0 : ℕ).choose k := by
          refine Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  | 0, n + 1, V, _, _, _, hd, A => by
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    have hcard : Fintype.card (Face A) ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun F₁ F₂ ↦ ?_⟩
      obtain ⟨x₁, hx₁⟩ := F₁.property.1
      obtain ⟨x₂, hx₂⟩ := F₂.property.1
      rw [Subsingleton.elim x₁ x₂] at hx₁
      rw [← faceAt_eq_of_mem hx₁, ← faceAt_eq_of_mem hx₂]
    calc Fintype.card (Face A)
      _ ≤ 1 := hcard
      _ = ∑ k ∈ Finset.range (0 + 1), 2 ^ k * (n + 1).choose k := by simp
  | d + 1, n + 1, V, _, _, _, hd, A => by
    classical
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ o.elim 0 Fin.succ
        invFun := Fin.cases none some
        left_inv := fun o ↦ by cases o <;> rfl
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← card_face_equiv A e]
    have hrec := card_face_option_le (A ∘ e)
    have ih1 := card_face_le_aux (d + 1) n V hd ((A ∘ e) ∘ Option.some)
    have htail : (let _ := Classical.propDecidable; if h : ((A ∘ e) none).1 ≠ 0 ∧
        ∃ x₀ : V, eval ((A ∘ e) none) x₀ = 0 then
        2 * Fintype.card (Face (restrictToKer (A ∘ e) h.2.choose))
      else 0) ≤ 2 * ∑ k ∈ Finset.range (d + 1), 2 ^ k * n.choose k := by
      split_ifs with h
      · have hker : Module.finrank ℝ (LinearMap.ker ((A ∘ e) none).1) = d := by
          have := finrank_ker_eq_pred' h.1
          omega
        exact Nat.mul_le_mul_left 2 (card_face_le_aux d n (LinearMap.ker ((A ∘ e) none).1) hker
          (restrictToKer (A ∘ e) h.2.choose))
      · exact Nat.zero_le _
    calc Fintype.card (Face (A ∘ e))
      _ ≤ Fintype.card (Face ((A ∘ e) ∘ Option.some)) +
            (let _ := Classical.propDecidable; if h : ((A ∘ e) none).1 ≠ 0 ∧
                ∃ x₀ : V, eval ((A ∘ e) none) x₀ = 0 then
              2 * Fintype.card (Face (restrictToKer (A ∘ e) h.2.choose))
            else 0) := hrec
      _ ≤ ∑ k ∈ Finset.range (d + 1 + 1), 2 ^ k * n.choose k +
            2 * ∑ k ∈ Finset.range (d + 1), 2 ^ k * n.choose k := Nat.add_le_add ih1 htail
      _ = ∑ k ∈ Finset.range (d + 1 + 1), 2 ^ k * (n + 1).choose k :=
          two_pow_choose_sum_recurrence n (d + 1)

/-- **Buck's region bound**: every finite real affine hyperplane arrangement `A` on a
`D`-dimensional real vector space `V` has at most `∑_{k = 0}^{D} \binom{|ι|}{k}` full-dimensional
regions (`FaceOfDim A D`), without requiring general position. -/
theorem card_faceOfDim_top_le [Finite ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    let _ := Fintype.ofFinite ι
    Fintype.card (FaceOfDim A (Module.finrank ℝ V)) ≤
      ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), (Fintype.card ι).choose k := by
  let _ := Fintype.ofFinite ι
  rw [← card_faceOfDim_equiv A (Fintype.equivFin ι).symm (Module.finrank ℝ V)]
  exact card_faceOfDim_top_le_aux (Module.finrank ℝ V) (Fintype.card ι) V rfl
    (A ∘ (Fintype.equivFin ι).symm)

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hstep : m.choose k ≤ (m + 1) ^ k :=
        (Nat.choose_le_choose k (Nat.le_succ m)).trans (ih (m + 1))
      have heq : (m + 1).choose (k + 1) * (k + 1) = (m + 1) * m.choose k :=
        (Nat.add_one_mul_choose_eq m k).symm
      have hmul : (k + 1) * (m + 1).choose (k + 1) ≤ (k + 1) * (m + 1) ^ (k + 1) := by
        rw [mul_comm, heq, pow_succ']
        calc (m + 1) * m.choose k
          _ ≤ (m + 1) * (m + 1) ^ k := Nat.mul_le_mul_left _ hstep
          _ = 1 * ((m + 1) * (m + 1) ^ k) := (one_mul _).symm
          _ ≤ (k + 1) * ((m + 1) * (m + 1) ^ k) := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma mul_pow_choose_sum_le_pow (c n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), c ^ k * n.choose k ≤ (c * n + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hlast : c ^ (d + 1) * n.choose (d + 1) ≤ (c * n) ^ (d + 1) := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ (choose_le_pow_self n (d + 1))
    have htail : (c * n) ^ (d + 1) ≤ (c * n) * (c * n + 1) ^ d := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) d)
    calc ∑ k ∈ Finset.range (d + 1), c ^ k * n.choose k + c ^ (d + 1) * n.choose (d + 1)
      _ ≤ (c * n + 1) ^ d + (c * n) * (c * n + 1) ^ d := Nat.add_le_add ih (hlast.trans htail)
      _ = (c * n + 1) ^ d * (c * n + 1) := by ring

/-- Polynomial corollary of Buck's region bound: every finite arrangement of `n` hyperplanes in
dimension `D` has at most `(n + 1)^D` full-dimensional regions. -/
theorem card_faceOfDim_top_le_pow [Finite ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    let _ := Fintype.ofFinite ι
    Fintype.card (FaceOfDim A (Module.finrank ℝ V)) ≤
      (Fintype.card ι + 1) ^ Module.finrank ℝ V := by
  let _ := Fintype.ofFinite ι
  have h1 : (∑ k ∈ Finset.range (Module.finrank ℝ V + 1), (Fintype.card ι).choose k) =
      ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), 1 ^ k * (Fintype.card ι).choose k := by
    simp
  have h2 : (1 * Fintype.card ι + 1) ^ Module.finrank ℝ V =
      (Fintype.card ι + 1) ^ Module.finrank ℝ V := by simp
  exact ((card_faceOfDim_top_le A).trans
    (h1 ▸ mul_pow_choose_sum_le_pow 1 (Fintype.card ι) (Module.finrank ℝ V))).trans_eq h2

/-- **Total face count bound**: every finite real affine hyperplane arrangement `A` on a
`D`-dimensional real vector space `V` has at most `∑_{k = 0}^{D} 2^k \binom{|ι|}{k}` faces in
total (`Face A`), without requiring general position. -/
theorem card_face_le [Finite ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    let _ := Fintype.ofFinite ι
    Fintype.card (Face A) ≤
      ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), 2 ^ k * (Fintype.card ι).choose k := by
  let _ := Fintype.ofFinite ι
  rw [← card_face_equiv A (Fintype.equivFin ι).symm]
  exact card_face_le_aux (Module.finrank ℝ V) (Fintype.card ι) V rfl
    (A ∘ (Fintype.equivFin ι).symm)

/-- Polynomial total-face bound: every finite arrangement of `n` hyperplanes in dimension `D`
has at most `(2 * n + 1)^D` faces (`Face A`). -/
theorem card_face_le_pow [Finite ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    let _ := Fintype.ofFinite ι
    Fintype.card (Face A) ≤
      (2 * Fintype.card ι + 1) ^ Module.finrank ℝ V := by
  let _ := Fintype.ofFinite ι
  exact (card_face_le A).trans (mul_pow_choose_sum_le_pow 2 (Fintype.card ι) (Module.finrank ℝ V))

end BuckBounds

/-! ### Under standard Lean axioms, concrete witnesses -/

section Witnesses

/-- The two coordinate hyperplanes `x₀ = 0, x₁ = 0` in `ℝ²`, used as a Buck-bound tightness
witness. -/
def twoCoordAxes : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i, 0)

private lemma card_twoCoordAxes_regions :
    Fintype.card (FaceOfDim twoCoordAxes (Module.finrank ℝ (Fin 2 → ℝ))) ≤ 4 := by
  have hle := card_faceOfDim_top_le twoCoordAxes
  have hcard2 : @Fintype.card (Fin 2) (Fintype.ofFinite (Fin 2)) = 2 := by
    rw [Subsingleton.elim (Fintype.ofFinite (Fin 2)) inferInstance, Fintype.card_fin]
  have h4 : ∑ k ∈ Finset.range (Module.finrank ℝ (Fin 2 → ℝ) + 1),
      (@Fintype.card (Fin 2) (Fintype.ofFinite (Fin 2))).choose k = 4 := by
    rw [hcard2]
    simp [Finset.sum_range_succ]
  exact hle.trans (le_of_eq h4)

/-- Equality witness in `ℝ²`: the two coordinate axes have `4` open quadrants, attaining Buck's
bound `∑_{k=0}^2 \binom{2}{k} = 1 + 2 + 1 = 4`. -/
theorem card_faceOfDim_coordPlanes_two :
    Fintype.card (FaceOfDim twoCoordAxes (Module.finrank ℝ (Fin 2 → ℝ))) = 4 := by
  classical
  have hle := card_twoCoordAxes_regions
  let pt : (Fin 2 → SignType) → (Fin 2 → ℝ) := fun s i ↦ if s i = 1 then 1 else -1
  let f : {s : Fin 2 → SignType // ∀ i, s i ≠ 0} →
      FaceOfDim twoCoordAxes (Module.finrank ℝ (Fin 2 → ℝ)) := fun s ↦
    ⟨faceAt twoCoordAxes (pt s.val), by
      have hopen : faceDim (faceAt twoCoordAxes (pt s.val)).val =
          Module.finrank ℝ (Fin 2 → ℝ) := by
        have hcent : IsCentral twoCoordAxes := (isCentral_iff _).mpr fun _ ↦ rfl
        rw [faceDim_def, vectorSpan_face_eq_zeroSubspace hcent]
        have hzero : zeroSubspace twoCoordAxes
            (signOfFace twoCoordAxes (faceAt twoCoordAxes (pt s.val))) = ⊤ := by
          rw [eq_top_iff]; intro v _; rw [mem_zeroSubspace_iff]
          intro i hi
          rw [signOfFace_faceAt, signVector_apply, eval_def] at hi
          have hc0 : (twoCoordAxes i).2 = 0 := rfl
          rw [hc0, sub_zero] at hi
          dsimp [twoCoordAxes, pt] at hi
          split_ifs at hi <;> simp at hi
        rw [hzero, finrank_top]
      exact hopen⟩
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hEq
    have hface : faceAt twoCoordAxes (pt s₁.val) =
        faceAt twoCoordAxes (pt s₂.val) := congrArg Subtype.val hEq
    have hs := (faceAt_eq_iff _ _ _).mp hface
    apply Subtype.ext; funext i
    have hi := congrFun hs i
    simp only [signVector_apply, eval_mk, sub_zero, twoCoordAxes,
      LinearMap.proj_apply, pt] at hi
    cases h1 : s₁.val i <;> cases h2 : s₂.val i
    all_goals first
      | rfl
      | exact (s₁.property i h1).elim
      | exact (s₂.property i h2).elim
      | (simp [h1, h2] at hi)
  have hge : 4 ≤ Fintype.card (FaceOfDim twoCoordAxes (Module.finrank ℝ (Fin 2 → ℝ))) := by
    have hcard_dom : Fintype.card {s : Fin 2 → SignType // ∀ i, s i ≠ 0} = 4 := by
      let e : {s : Fin 2 → SignType // ∀ i, s i ≠ 0} ≃ (Fin 2 → Bool) :=
        { toFun := fun s i ↦ decide (s.val i = 1)
          invFun := fun b ↦ ⟨fun i ↦ if b i = true then (1 : SignType) else -1, fun i ↦ by
            cases h : b i <;> simp [h]⟩
          left_inv := fun s ↦ by
            apply Subtype.ext; funext i
            cases h : s.val i
            · exact (s.property i h).elim
            · simp [h]
            · simp [h]
          right_inv := fun b ↦ by funext i; cases h : b i <;> simp [h] }
      rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    have hinj := Fintype.card_le_of_injective f hf_inj
    exact hcard_dom ▸ hinj
  exact le_antisymm hle hge

/-- Strict-inequality witness in `ℝ²` (non-general position): three concurrent lines through the
origin in `ℝ²` satisfy `∑_{k=0}^2 \binom{3}{k} = 7`, whereas only `6 < 7` regions occur. -/
theorem card_faceOfDim_three_concurrent_lines_lt :
    let A : Fin 3 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
      Fin.cases (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0, 0)
        (Fin.cases (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, 0)
          (fun _ ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, 0)))
    Fintype.card (FaceOfDim A (Module.finrank ℝ (Fin 2 → ℝ))) <
      ∑ k ∈ Finset.range (Module.finrank ℝ (Fin 2 → ℝ) + 1), (Fintype.card (Fin 3)).choose k := by
  classical
  intro A
  have hsum : ∑ k ∈ Finset.range (Module.finrank ℝ (Fin 2 → ℝ) + 1),
      (Fintype.card (Fin 3)).choose k = 7 := by
    simp [Finset.sum_range_succ]
  rw [hsum]
  let e : FaceOfDim A (Module.finrank ℝ (Fin 2 → ℝ)) ↪
      {b : Fin 3 → Bool //
        ¬ (b 0 = false ∧ b 1 = true ∧ b 2 = true) ∧
        ¬ (b 0 = true ∧ b 1 = false ∧ b 2 = false)} :=
    { toFun := fun F ↦
        ⟨fun i ↦ decide (signOfFace A F.val i = 1), by
          obtain ⟨x, hxF⟩ := F.val.property.1
          have hs := signOfFace_eq_signVector hxF
          have hev0 : eval (A 0) x = x 0 := by simp [A]
          have hev1 : eval (A 1) x = x 1 := by
            dsimp [A]
            rw [show (1 : Fin 3) = Fin.succ 0 from rfl, Fin.cases_succ]
            simp
          have hev2 : eval (A 2) x = x 0 - x 1 := by
            dsimp [A]
            rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cases_succ,
              show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
            simp
          refine ⟨?_, ?_⟩
          · rintro ⟨h0, h1, h2⟩
            have hx0 : x 0 ≤ 0 := by
              have hne : signVector A x 0 ≠ 1 := by
                rw [← congrFun hs 0]; simpa using h0
              rw [signVector_apply, hev0] at hne
              rcases lt_trichotomy (x 0) 0 with h | h | h
              · exact h.le
              · exact h.le
              · exfalso; exact hne (by simp [sign_pos h])
            have hx1 : 0 < x 1 := by
              have h1' : signVector A x 1 = 1 := by
                rw [← congrFun hs 1]; simpa using h1
              rw [signVector_apply, hev1, sign_eq_one_iff] at h1'
              exact h1'
            have hx2 : 0 < x 0 - x 1 := by
              have h2' : signVector A x 2 = 1 := by
                rw [← congrFun hs 2]; simpa using h2
              rw [signVector_apply, hev2, sign_eq_one_iff] at h2'
              exact h2'
            linarith
          · rintro ⟨h0, h1, h2⟩
            have hx0 : 0 < x 0 := by
              have h0' : signVector A x 0 = 1 := by
                rw [← congrFun hs 0]; simpa using h0
              rw [signVector_apply, hev0, sign_eq_one_iff] at h0'
              exact h0'
            have hx1 : x 1 ≤ 0 := by
              have hne : signVector A x 1 ≠ 1 := by
                rw [← congrFun hs 1]; simpa using h1
              rw [signVector_apply, hev1] at hne
              rcases lt_trichotomy (x 1) 0 with h | h | h
              · exact h.le
              · exact h.le
              · exfalso; exact hne (by simp [sign_pos h])
            have hx2 : x 0 - x 1 ≤ 0 := by
              have hne : signVector A x 2 ≠ 1 := by
                rw [← congrFun hs 2]; simpa using h2
              rw [signVector_apply, hev2] at hne
              rcases lt_trichotomy (x 0 - x 1) 0 with h | h | h
              · exact h.le
              · exact h.le
              · exfalso; exact hne (by simp [sign_pos h])
            linarith⟩
      inj' := fun F₁ F₂ hEq ↦ by
        have hEqB := congrArg Subtype.val hEq
        have hnonzero : ∀ (F : FaceOfDim A (Module.finrank ℝ (Fin 2 → ℝ))) (i : Fin 3),
            signOfFace A F.val i ≠ 0 := by
          intro F i hi
          have hcent : IsCentral A := (isCentral_iff _).mpr fun j ↦ by
            fin_cases j
            · rfl
            · dsimp [A]; rw [show (1 : Fin 3) = Fin.succ 0 from rfl, Fin.cases_succ]; rfl
            · dsimp [A]
              rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cases_succ,
                show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
          have hzs : zeroSubspace A (signOfFace A F.val) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [← vectorSpan_face_eq_zeroSubspace hcent F.val, ← faceDim_def, F.property]
          have hker : LinearMap.ker (A i).1 = ⊤ := by
            rw [eq_top_iff]; intro v _
            have hv : v ∈ zeroSubspace A (signOfFace A F.val) := hzs ▸ Submodule.mem_top
            exact (mem_zeroSubspace_iff A (signOfFace A F.val) v).mp hv i hi
          have htop : (A i).1 = 0 := LinearMap.ker_eq_top.mp hker
          fin_cases i
          · have hval : (A 0).1 (Pi.single 0 1) = 1 := by simp [A]
            change (A 0).1 = 0 at htop
            rw [htop] at hval; norm_num at hval
          · have hval : (A 1).1 (Pi.single 1 1) = 1 := by
              dsimp [A]
              rw [show (1 : Fin 3) = Fin.succ 0 from rfl, Fin.cases_succ]
              simp
            change (A 1).1 = 0 at htop
            rw [htop] at hval; norm_num at hval
          · have hval : (A 2).1 (Pi.single 0 1) = 1 := by
              dsimp [A]
              rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cases_succ,
                show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
              simp
            change (A 2).1 = 0 at htop
            rw [htop] at hval; norm_num at hval
        have hsEq : signOfFace A F₁.val = signOfFace A F₂.val := by
          funext i
          have hbi := congrFun hEqB i
          cases h1 : signOfFace A F₁.val i <;> cases h2 : signOfFace A F₂.val i
          all_goals first
            | rfl
            | exact (hnonzero F₁ i h1).elim
            | exact (hnonzero F₂ i h2).elim
            | (simp [h1, h2] at hbi)
        exact FaceOfDim.ext (signOfFace_injective A hsEq) }
  have hle : Fintype.card (FaceOfDim A (Module.finrank ℝ (Fin 2 → ℝ))) ≤ 6 := by
    calc Fintype.card (FaceOfDim A (Module.finrank ℝ (Fin 2 → ℝ)))
      _ ≤ Fintype.card {b : Fin 3 → Bool //
            ¬ (b 0 = false ∧ b 1 = true ∧ b 2 = true) ∧
            ¬ (b 0 = true ∧ b 1 = false ∧ b 2 = false)} :=
          Fintype.card_le_of_injective e e.injective
      _ = 6 := by decide
  omega

end Witnesses

end HyperplaneArrangement
