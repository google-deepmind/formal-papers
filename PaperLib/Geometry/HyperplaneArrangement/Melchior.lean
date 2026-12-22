/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY
public import PaperLib.Geometry.HyperplaneArrangement.Face
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Hyperplane Arrangements in Three Dimensions and Melchior's Inequality

Unconditional Euler–Zaslavsky face-characteristic theory for finite real affine hyperplane
arrangements, intersection-line and face combinatorics for simple essential central arrangements
in three-dimensional real vector spaces, and Melchior's inequality (1941) in central, projective,
and planar affine forms, with the ordinary-line bound `t₂ ≥ 3` and sharpness in Lean with standard
axioms witnesses.

## Main declarations

- `HyperplaneArrangement.euler_characteristic_faces`,
  `HyperplaneArrangement.euler_characteristic_faceOfDim`
- `HyperplaneArrangement.IsCentral`, `HyperplaneArrangement.IsNonzero`,
  `HyperplaneArrangement.IsSimpleCentral`, `HyperplaneArrangement.IsEssential`,
  `HyperplaneArrangement.zeroSubspace`, `HyperplaneArrangement.vectorSpan_face_eq_zeroSubspace`,
  `HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace`,
  `HyperplaneArrangement.intersectionLines`, `HyperplaneArrangement.lineMultiplicity`,
  `HyperplaneArrangement.multiplicityCount`,
  `HyperplaneArrangement.sum_intersectionLines_eq_sum_multiplicityCount`
- `HyperplaneArrangement.card_faceOfDim_zero_of_isEssential`,
  `HyperplaneArrangement.card_faceOfDim_one_dim_three`,
  `HyperplaneArrangement.card_faceOfDim_two_dim_three`,
  `HyperplaneArrangement.three_mul_card_chambers_le_two_mul_card_walls`,
  `HyperplaneArrangement.melchior_inequality_central`
- `Projectivization.melchior_inequality_lineArrangement`,
  `Projectivization.melchior_inequality_projPoints`,
  `Projectivization.melchior_inequality_affinePoints`,
  `Projectivization.three_le_affineLineMultiplicityCount_two`
- `HyperplaneArrangement.coordPlanesArrangement`,
  `HyperplaneArrangement.isSimpleCentral_coordPlanesArrangement`,
  `HyperplaneArrangement.isEssential_coordPlanesArrangement`,
  `HyperplaneArrangement.not_isSimpleCentral_repeatedPlane`,
  `HyperplaneArrangement.not_isEssential_twoCoordPlanes`,
  `HyperplaneArrangement.coordPlanesArrangement_melchior_eq_three`,
  `Projectivization.melchior_affineTriangle_witness`,
  `Projectivization.melchior_affineCollinear_counterexample`
-/

public section
open scoped Finset
namespace HyperplaneArrangement

/-! ### Part 1: Euler–Zaslavsky characteristic formula for finite real affine arrangements -/

section EulerZaslavsky
variable {ι ι' V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma sign_neg_real (r : ℝ) : SignType.sign (-r) = -SignType.sign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [sign_neg h, sign_pos (neg_pos.mpr h)]; rfl
  · simp
  · rw [sign_pos h, sign_neg (neg_lt_zero.mpr h)]

private lemma sign_add_eq_of_abs_lt {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hab; rw [sign_neg h, sign_neg (by linarith [(abs_lt.mp hab).2])]
  · rw [abs_of_pos h] at hab; rw [sign_pos h, sign_pos (by linarith [(abs_lt.mp hab).1])]

private lemma exists_smul_eq_of_ker_le {f g : V →ₗ[ℝ] ℝ} (hf : f ≠ 0)
    (hle : LinearMap.ker f ≤ LinearMap.ker g) : ∃ c : ℝ, g = c • f := by
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by by_contra h; push Not at h; exact hf (LinearMap.ext h)
  refine ⟨g v / f v, LinearMap.ext fun x ↦ ?_⟩
  have hgx := LinearMap.mem_ker.mp <| hle (x := x - (f x / f v) • v) <| by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hgx
  simp only [LinearMap.smul_apply, smul_eq_mul]; rw [hgx]; ring

private lemma ker_eq_of_ker_le_of_ne_zero {f g : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hle : LinearMap.ker f ≤ LinearMap.ker g) : LinearMap.ker f = LinearMap.ker g := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_ker_le hf hle
  have hc : c ≠ 0 := fun h ↦ hg (by simp [h])
  ext x; simp [LinearMap.mem_ker, hc]

private lemma finrank_ker_eq_pred [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by by_contra h; push Not at h; exact hf (LinearMap.ext h)
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self] at hrn; omega

private lemma finrank_inf_ker_eq_pred [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    {f : V →ₗ[ℝ] ℝ} {v : V} (hvS : v ∈ S) (hfv : f v ≠ 0) :
    Module.finrank ℝ (S ⊓ LinearMap.ker f : Submodule ℝ V) + 1 = Module.finrank ℝ S := by
  let g : S →ₗ[ℝ] ℝ := f.comp S.subtype
  have hker := finrank_ker_eq_pred (f := g) fun h ↦
    hfv (by simpa [g] using LinearMap.congr_fun h ⟨v, hvS⟩)
  have heq : (LinearMap.ker g).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf, g, LinearMap.comp_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.property, hy⟩, fun ⟨hxS, hfx⟩ ↦ ⟨⟨x, hxS⟩, hfx, rfl⟩⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective S.subtype (Submodule.injective_subtype S) (LinearMap.ker g)).symm
  rw [heq] at hfin; omega

private lemma vectorSpan_inter_sign_ne_zero [Finite ι] (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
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
      rw [signVector_apply, signVector_apply, eval_add_smul]; exact sign_add_eq_of_abs_lt hx htv_lt
    | some i =>
      exact congrFun ((signOfFace_eq_signVector hxtG).symm.trans (signOfFace_eq_signVector hxG)) i
  have htv : t • v ∈ vectorSpan ℝ (faceAt A x).val := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxtF (self_mem_faceOfPoint A x)
  have hsm := (vectorSpan ℝ (faceAt A x).val).smul_mem t⁻¹ htv
  rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsm

private lemma vectorSpan_inter_sign_zero [Finite ι] (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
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

private lemma sign_const_of_not_split {h : (V →ₗ[ℝ] ℝ) × ℝ} {S : Set V} (hconv : Convex ℝ S)
    (hns : ¬ ((∃ x ∈ S, eval h x = 0) ∧ (∃ y ∈ S, eval h y ≠ 0)))
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    SignType.sign (eval h y) = SignType.sign (eval h x) := by
  by_cases h0 : ∃ z ∈ S, eval h z = 0
  · have hall : ∀ w ∈ S, eval h w = 0 := fun w hw ↦ by by_contra hne; exact hns ⟨h0, ⟨w, hw, hne⟩⟩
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

private lemma euler_characteristic_option [Finite ι] [FiniteDimensional ℝ V]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    ∑ F : Face A, (-1 : ℤ) ^ faceDim F.val =
      ∑ G : Face (A ∘ Option.some), (-1 : ℤ) ^ faceDim G.val := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := coarsenFace A Option.some)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  by_cases hsplit : (∃ x ∈ G.val, eval (A none) x = 0) ∧ (∃ y ∈ G.val, eval (A none) y ≠ 0)
  · rcases hsplit with ⟨⟨x₀, hx₀G, hx₀⟩, ⟨y, hyG, hy⟩⟩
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
    let F₀ := faceAt A x₀; let Fp := faceAt A xp; let Fm := faceAt A xm
    have hfib : (Finset.univ.filter fun F : Face A ↦ coarsenFace A Option.some F = G) =
        {F₀, Fp, Fm} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; constructor
      · intro hF; obtain ⟨z, hzF⟩ := F.property.1
        have hzG : z ∈ G.val := ((coarsenFace_eq_iff_subset A Option.some F G).mp hF) hzF
        have hsome : ∀ w ∈ G.val, ∀ i : ι, signVector A z (some i) = signVector A w (some i) :=
          fun w hwG i ↦ congrFun ((signOfFace_eq_signVector hzG).symm.trans
            (signOfFace_eq_signVector hwG)) i
        rcases lt_trichotomy (eval (A none) z) 0 with hlt | heq | hgt
        · right; right; rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, sign_neg hlt, sign_neg hxm]
          | some i => exact hsome xm hxmG i
        · left; rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, heq, hx₀]
          | some i => exact hsome x₀ hx₀G i
        · right; left; rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, sign_pos hgt, sign_pos hxp]
          | some i => exact hsome xp hxpG i
      · rintro (rfl | rfl | rfl) <;> (rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem ‹_›)
    have hne : ∀ {u v : V}, SignType.sign (eval (A none) u) ≠ SignType.sign (eval (A none) v) →
        faceAt A u ≠ faceAt A v := fun {u v} h hEq ↦ h (by
      simpa [signVector_apply] using congrFun ((faceAt_eq_iff A u v).mp hEq) none)
    have hne0p : F₀ ≠ Fp := hne (by simp [hx₀, sign_pos hxp])
    have hne0m : F₀ ≠ Fm := hne (by simp [hx₀, sign_neg hxm])
    have hnepm : Fp ≠ Fm := hne (by simp [sign_pos hxp, sign_neg hxm])
    have hdimp : faceDim Fp.val = faceDim G.val := by
      rw [faceDim_def, faceDim_def, vectorSpan_inter_sign_ne_zero A hxpG hxp.ne']
    have hdimm : faceDim Fm.val = faceDim G.val := by
      rw [faceDim_def, faceDim_def, vectorSpan_inter_sign_ne_zero A hxmG hxm.ne]
    have hdim0 : faceDim F₀.val + 1 = faceDim G.val := by
      rw [faceDim_def, faceDim_def, vectorSpan_inter_sign_zero A hx₀G hx₀]
      exact finrank_inf_ker_eq_pred (vectorSpan ℝ G.val) hvG hfv
    rw [hfib, Finset.sum_insert (by simp [hne0p, hne0m]), Finset.sum_insert (by simp [hnepm]),
      Finset.sum_singleton, hdimp, hdimm, ← hdim0, pow_succ]; ring
  · obtain ⟨x₀, hx₀G⟩ := G.property.1
    have hcar : (faceAt A x₀).val = G.val := by
      ext y; rw [coe_faceAt, mem_faceOfPoint_iff]; constructor
      · exact fun h ↦ ((coarsenFace_eq_iff_subset A Option.some (faceAt A x₀) G).mp
          (by rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hx₀G)) h
      · intro hyG; funext o; cases o with
        | none => exact sign_const_of_not_split G.property.convex hsplit hx₀G hyG
        | some i => exact congrFun ((signOfFace_eq_signVector hyG).symm.trans
            (signOfFace_eq_signVector hx₀G)) i
    have hfib : (Finset.univ.filter fun F : Face A ↦ coarsenFace A Option.some F = G) =
        {faceAt A x₀} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hF ↦ ?_, by rintro rfl; rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hx₀G⟩
      obtain ⟨z, hzF⟩ := F.property.1; rw [← faceAt_eq_of_mem hzF]
      exact faceAt_eq_of_mem (hcar.symm ▸ ((coarsenFace_eq_iff_subset A Option.some F G).mp hF) hzF)
    rw [hfib, Finset.sum_singleton, hcar]

private lemma euler_characteristic_equiv [Finite ι] [Finite ι']
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) :
    ∑ F : Face (A ∘ e), (-1 : ℤ) ^ faceDim F.val = ∑ F : Face A, (-1 : ℤ) ^ faceDim F.val := by
  have hface_iff : ∀ S : Set V, IsFace (A ∘ e) S ↔ IsFace A S := fun S ↦ by
    rw [isFace_iff_exists_point, isFace_iff_exists_point]
    exact exists_congr fun x ↦ by
      rw [show faceOfPoint (A ∘ e) x = faceOfPoint A x from by
        ext y; simp only [mem_faceOfPoint_iff, funext_iff, signVector_apply, Function.comp_apply]
        exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i' ↦ h (e i')⟩]
  let φ : Face (A ∘ e) ≃ Face A :=
    { toFun := fun F ↦ ⟨F.val, (hface_iff F.val).mp F.property⟩,
      invFun := fun F ↦ ⟨F.val, (hface_iff F.val).mpr F.property⟩,
      left_inv := fun _ ↦ Face.ext rfl, right_inv := fun _ ↦ Face.ext rfl }
  exact Fintype.sum_equiv φ _ _ fun _ ↦ rfl

private lemma euler_characteristic_fin [FiniteDimensional ℝ V] :
    ∀ (n : ℕ) (A : Fin n → (V →ₗ[ℝ] ℝ) × ℝ),
      ∑ F : Face A, (-1 : ℤ) ^ faceDim F.val = (-1 : ℤ) ^ Module.finrank ℝ V
  | 0, A => by
    have huniv : ∀ F : Face A, F = faceAt A 0 := fun F ↦ by
      obtain ⟨x, hx⟩ := F.property.1
      rw [← faceAt_eq_of_mem hx, faceAt_eq_iff]; funext i; exact Fin.elim0 i
    have hcar : (faceAt A 0).val = Set.univ := by
      ext x; simp only [coe_faceAt, mem_faceOfPoint_iff, Set.mem_univ, iff_true]
      funext i; exact Fin.elim0 i
    have hvs : vectorSpan ℝ (Set.univ : Set V) = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦ by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (Set.mem_univ v) (Set.mem_univ (0 : V))
    rw [show (Finset.univ : Finset (Face A)) = {faceAt A 0} from
      Finset.ext fun F ↦ by simp [huniv F], Finset.sum_singleton, faceDim_def, hcar, hvs,
      finrank_top]
  | n + 1, A => by
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ o.elim 0 Fin.succ, invFun := Fin.cases none some,
        left_inv := fun o ↦ by cases o <;> rfl,
        right_inv := fun i ↦ by refine Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← euler_characteristic_equiv A e, euler_characteristic_option (A ∘ e)]
    exact euler_characteristic_fin n ((A ∘ e) ∘ Option.some)

/-- **Euler–Zaslavsky characteristic formula**: for every finite real affine hyperplane arrangement
`A` on a finite-dimensional real vector space `V`, the alternating sum of `(-1)^(faceDim F)` over
all faces equals `(-1)^(finrank ℝ V)`. -/
theorem euler_characteristic_faces [Finite ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    ∑ F : Face A, (-1 : ℤ) ^ faceDim F.val = (-1 : ℤ) ^ Module.finrank ℝ V := by
  have := Fintype.ofFinite ι
  rw [← euler_characteristic_equiv A (Fintype.equivFin ι).symm]
  exact euler_characteristic_fin (Fintype.card ι) (A ∘ (Fintype.equivFin ι).symm)

/-- Dimension-grouped Euler–Zaslavsky characteristic formula:
`∑_{k = 0}^{dim V} (-1)^k |FaceOfDim A k| = (-1)^(dim V)`. -/
theorem euler_characteristic_faceOfDim [Finite ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    ∑ k ∈ Finset.range (Module.finrank ℝ V + 1),
        (-1 : ℤ) ^ k * (Fintype.card (FaceOfDim A k) : ℤ) =
      (-1 : ℤ) ^ Module.finrank ℝ V := by
  classical
  have hmaps : ∀ F ∈ (Finset.univ : Finset (Face A)),
      faceDim F.val ∈ Finset.range (Module.finrank ℝ V + 1) := fun F _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (faceDim_le_finrank F.val))
  rw [← euler_characteristic_faces A, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun F hF ↦ by rw [(Finset.mem_filter.mp hF).2], Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  have hcard : Fintype.card (FaceOfDim A k) =
      (Finset.univ.filter fun F : Face A ↦ faceDim F.val = k).card := by
    let e : FaceOfDim A k ≃ {F : Face A // faceDim F.val = k} :=
      { toFun := fun F ↦ ⟨F.val, F.property⟩, invFun := fun F ↦ ⟨F.val, F.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype]
  rw [hcard]

end EulerZaslavsky

/-! ### Part 2: Central, simple, and essential arrangements; intersection lines -/

section CentralArrangements

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Predicate that every affine hyperplane in `A` passes through the origin (`c_i = 0`). -/
def IsCentral (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Prop := ∀ i, (A i).2 = 0

theorem isCentral_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : IsCentral A ↔ ∀ i, (A i).2 = 0 := Iff.rfl

@[simp, grind =] theorem isCentral_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    IsCentral A ↔ ∀ i, (A i).2 = 0 := Iff.rfl

/-- Predicate that every hyperplane in `A` has a nonzero linear functional. -/
def IsNonzero (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Prop := ∀ i, (A i).1 ≠ 0

theorem isNonzero_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : IsNonzero A ↔ ∀ i, (A i).1 ≠ 0 := Iff.rfl

@[simp, grind =] theorem isNonzero_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    IsNonzero A ↔ ∀ i, (A i).1 ≠ 0 := Iff.rfl

/-- Predicate that `A` is a central arrangement of pairwise distinct proper hyperplanes. -/
def IsSimpleCentral (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Prop :=
  IsCentral A ∧ IsNonzero A ∧ Function.Injective (fun i ↦ LinearMap.ker (A i).1)

theorem isSimpleCentral_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : IsSimpleCentral A ↔
    IsCentral A ∧ IsNonzero A ∧ Function.Injective (fun i ↦ LinearMap.ker (A i).1) := Iff.rfl

@[simp, grind =] theorem isSimpleCentral_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : IsSimpleCentral A ↔
    IsCentral A ∧ IsNonzero A ∧ Function.Injective (fun i ↦ LinearMap.ker (A i).1) := Iff.rfl

/-- Predicate that the hyperplanes of `A` have trivial common intersection (`⋂_i ker f_i = {0}`). -/
def IsEssential (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Prop := (⨅ i, LinearMap.ker (A i).1) = ⊥

theorem isEssential_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    IsEssential A ↔ (⨅ i, LinearMap.ker (A i).1) = ⊥ := Iff.rfl

@[simp, grind =] theorem isEssential_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    IsEssential A ↔ (⨅ i, LinearMap.ker (A i).1) = ⊥ := Iff.rfl

/-- For a central arrangement, signed evaluation reduces to linear evaluation `(A i).1 x`. -/
lemma eval_eq_of_isCentral {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hcent : IsCentral A) (i : ι) (x : V) :
    eval (A i) x = (A i).1 x := by rw [eval_def, hcent i, sub_zero]

/-- Positive scalar multiplication preserves sign vectors of a central arrangement. -/
lemma signVector_smul_pos {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hcent : IsCentral A) {c : ℝ} (hc : 0 < c)
    (x : V) : signVector A (c • x) = signVector A x := by
  funext i; rw [signVector_apply, signVector_apply, eval_eq_of_isCentral hcent,
    eval_eq_of_isCentral hcent, map_smul, smul_eq_mul, sign_mul, sign_pos hc, one_mul]

/-- The linear subspace cut out by all hyperplanes vanishing on a sign vector `σ`. -/
def zeroSubspace (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) : Submodule ℝ V :=
  ⨅ (i : ι) (_ : σ i = 0), LinearMap.ker (A i).1

theorem zeroSubspace_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) :
    zeroSubspace A σ = ⨅ (i : ι) (_ : σ i = 0), LinearMap.ker (A i).1 := by rfl

@[simp, grind =] theorem mem_zeroSubspace_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType)
    (v : V) : v ∈ zeroSubspace A σ ↔ ∀ i, σ i = 0 → (A i).1 v = 0 := by
  simp [zeroSubspace, Submodule.mem_iInf, LinearMap.mem_ker]

/-- For a finite central arrangement `A`, the direction space `vectorSpan ℝ F` of any face `F`
equals `zeroSubspace A (signOfFace A F)`. -/
theorem vectorSpan_face_eq_zeroSubspace [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : IsCentral A) (F : Face A) :
    vectorSpan ℝ F.val = zeroSubspace A (signOfFace A F) := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun v hv ↦ (mem_zeroSubspace_iff ..).mpr fun i hi ↦
    map_eq_zero_of_mem_vectorSpan_faceOfSign A _ hi (faceOfSign_signOfFace A F ▸ hv)) fun v hv ↦ ?_
  obtain ⟨x, hx⟩ := F.property.1
  have hsign : signOfFace A F = signVector A x := signOfFace_eq_signVector hx
  let rad : ι → ℝ := fun i ↦ if (A i).1 x = 0 then 1 else |(A i).1 x| / (2 * (|(A i).1 v| + 1))
  let S : Finset ℝ := insert 1 (Finset.univ.image rad)
  let t : ℝ := S.min' (Finset.insert_nonempty 1 _)
  have ht_pos : 0 < t := (Finset.lt_min'_iff ..).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'; dsimp only [rad]
      split_ifs with hi <;> [exact zero_lt_one; exact div_pos (abs_pos.mpr hi) (by positivity)]
  have hxt : x + t • v ∈ F.val := by
    rw [← faceOfSign_signOfFace A F, hsign, mem_faceOfSign_iff]; funext i
    rw [signVector_apply, signVector_apply, eval_eq_of_isCentral hcent,
      eval_eq_of_isCentral hcent, map_add, map_smul, smul_eq_mul]
    by_cases hxi : (A i).1 x = 0
    · simp [hxi, (mem_zeroSubspace_iff A _ v).mp hv i
        (by rw [hsign, signVector_apply, eval_eq_of_isCentral hcent, hxi, sign_zero])]
    · have hbd : t * (2 * (|(A i).1 v| + 1)) ≤ |(A i).1 x| :=
        (le_div_iff₀ (by positivity : 0 < 2 * (|(A i).1 v| + 1))).mp <| by
          simpa [rad, hxi] using Finset.min'_le S (rad i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
      have htv : |t * (A i).1 v| < |(A i).1 x| := by
        rw [abs_mul, abs_of_pos ht_pos]; have : 0 < |(A i).1 x| := abs_pos.mpr hxi; nlinarith
      exact sign_add_eq_of_abs_lt hxi htv
  have hsm := (vectorSpan ℝ F.val).smul_mem t⁻¹
    (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxt hx)
  rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsm

/-- For a finite central arrangement `A`, `faceDim F.1` equals the finrank of
`zeroSubspace A (signOfFace A F)`. -/
theorem faceDim_eq_finrank_zeroSubspace [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : IsCentral A) (F : Face A) :
    faceDim F.val = Module.finrank ℝ (zeroSubspace A (signOfFace A F)) := by
  rw [faceDim_def, vectorSpan_face_eq_zeroSubspace hcent F]

/-- Every finite essential central arrangement in a finite-dimensional space has a unique
`0`-dimensional face, namely `{0}`. -/
theorem card_faceOfDim_zero_of_isEssential [Finite ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hcent : IsCentral A) (hess : IsEssential A) :
    Fintype.card (FaceOfDim A 0) = 1 := by
  have hzero_dim : faceDim (faceAt A (0 : V)).val = 0 := by
    rw [faceDim_eq_finrank_zeroSubspace hcent, signOfFace_faceAt,
      show zeroSubspace A (signVector A (0 : V)) = ⊥ from le_antisymm
        (fun v hv ↦ hess ▸ (Submodule.mem_iInf _).mpr fun i ↦ (mem_zeroSubspace_iff ..).mp hv i
          (by simp [signVector_apply, eval_eq_of_isCentral hcent])) bot_le,
      finrank_bot]
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨faceAt A (0 : V), hzero_dim⟩, fun F ↦ FaceOfDim.ext ?_⟩
  obtain ⟨x, hx⟩ := F.val.property.1
  have hzs : zeroSubspace A (signOfFace A F.val) = ⊥ := Submodule.finrank_eq_zero.mp <| by
    rw [← faceDim_eq_finrank_zeroSubspace hcent, F.property]
  have hx0 : x = 0 := (Submodule.mem_bot ℝ).mp <| hzs ▸ (mem_zeroSubspace_iff ..).mpr fun i hi ↦ by
    simpa [signVector_apply, eval_eq_of_isCentral hcent] using
      (congrFun (signOfFace_eq_signVector hx) i).symm.trans hi
  subst hx0; exact (faceAt_eq_of_mem hx).symm

/-- The finite set of pairwise hyperplane intersections `ker f_i ⊓ ker f_j` (`i ≠ j`) of `A`. -/
noncomputable def intersectionLines [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    Finset (Submodule ℝ V) := by
  classical exact Finset.univ.offDiag.image fun p : ι × ι ↦
    LinearMap.ker (A p.1).1 ⊓ LinearMap.ker (A p.2).1

theorem intersectionLines_def [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    [DecidableEq (Submodule ℝ V)] :
    intersectionLines A = Finset.univ.offDiag.image fun p : ι × ι ↦
      LinearMap.ker (A p.1).1 ⊓ LinearMap.ker (A p.2).1 := by
  classical ext L; simp [intersectionLines]

/-- Multiplicity `m_A(L) = |{i : ι | L ≤ ker (A i).1}|` of a subspace `L` in `A`. -/
noncomputable def lineMultiplicity [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (L : Submodule ℝ V) : ℕ :=
  by classical exact (Finset.univ.filter fun i : ι ↦ L ≤ LinearMap.ker (A i).1).card

theorem lineMultiplicity_def [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (L : Submodule ℝ V)
    [DecidablePred fun i : ι ↦ L ≤ LinearMap.ker (A i).1] :
    lineMultiplicity A L = (Finset.univ.filter fun i : ι ↦ L ≤ LinearMap.ker (A i).1).card := by
  classical dsimp only [lineMultiplicity]; congr 1; ext i; simp

/-- The `k`-fold intersection-line multiplicity count `t_k(A)` of a finite arrangement `A`. -/
noncomputable def multiplicityCount [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (k : ℕ) : ℕ :=
  ((intersectionLines A).filter fun L ↦ lineMultiplicity A L = k).card

theorem multiplicityCount_def [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (k : ℕ) :
    multiplicityCount A k =
      ((intersectionLines A).filter fun L ↦ lineMultiplicity A L = k).card := by rfl

lemma lineMultiplicity_le_card [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (L : Submodule ℝ V) :
    lineMultiplicity A L ≤ Fintype.card ι := by
  classical rw [lineMultiplicity_def]; exact Finset.card_filter_le _ _

lemma two_le_lineMultiplicity_of_mem [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {L : Submodule ℝ V}
    (hL : L ∈ intersectionLines A) : 2 ≤ lineMultiplicity A L := by
  classical
  rw [intersectionLines_def, Finset.mem_image] at hL; rcases hL with ⟨⟨i, j⟩, hij, rfl⟩
  rw [lineMultiplicity_def, Nat.succ_le_iff, Finset.one_lt_card_iff]
  exact ⟨i, j, Finset.mem_filter.mpr ⟨Finset.mem_univ i, inf_le_left⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, inf_le_right⟩, (Finset.mem_offDiag.mp hij).2.2⟩

/-- Fiberwise summation over `intersectionLines A` grouped by multiplicity `k ∈ [2, |ι|]`. -/
theorem sum_intersectionLines_eq_sum_multiplicityCount [Fintype ι] {M : Type*} [AddCommMonoid M]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ℕ → M) :
    ∑ L ∈ intersectionLines A, f (lineMultiplicity A L) =
      ∑ k ∈ Finset.Icc 2 (Fintype.card ι), multiplicityCount A k • f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun L hL ↦ Finset.mem_Icc.mpr
    ⟨two_le_lineMultiplicity_of_mem hL, lineMultiplicity_le_card A L⟩)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl fun L hL ↦ congrArg f (Finset.mem_filter.mp hL).2, Finset.sum_const,
      multiplicityCount_def]

end CentralArrangements

/-! ### Part 3: Face counts in dimensions 2 and 3, wall bound, and central Melchior inequality -/

section MelchiorCentral
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma card_faceOfDim_one_eq_two_mul [Finite ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hcent : IsCentral A) (hess : IsEssential A)
    (lines : Finset (Submodule ℝ V)) (hLdim : ∀ L ∈ lines, Module.finrank ℝ L = 1)
    (hLflat : ∀ L ∈ lines, (⨅ (i : ι) (_ : L ≤ LinearMap.ker (A i).1), LinearMap.ker (A i).1) = L)
    (hFmem : ∀ F : FaceOfDim A 1, zeroSubspace A (signOfFace A F.val) ∈ lines) :
    Fintype.card (FaceOfDim A 1) = 2 * lines.card := by
  classical
  have hrep : ∀ L : lines, ∃ v : V, v ∈ L.val ∧ v ≠ 0 := fun L ↦
    Submodule.exists_mem_ne_zero_of_ne_bot fun hb ↦ by
      have := hLdim L.val L.property; rw [hb, finrank_bot] at this; omega
  let vec : lines → V := fun L ↦ (hrep L).choose
  have hspan : ∀ L : lines, ℝ ∙ vec L = L.val := fun L ↦ Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hrep L).choose_spec.1)
    (by rw [finrank_span_singleton (hrep L).choose_spec.2, hLdim L.val L.property])
  have hzs_vec : ∀ (L : lines) (b : Bool),
      zeroSubspace A (signVector A (if b then vec L else -vec L)) = L.val := fun L b ↦ by
    rw [← hLflat L.val L.property]; ext v
    rw [mem_zeroSubspace_iff, Submodule.mem_iInf]; refine forall_congr' fun i ↦ ?_
    rw [Submodule.mem_iInf, LinearMap.mem_ker, signVector_apply, eval_eq_of_isCentral hcent,
      sign_eq_zero_iff, ← hspan L, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    cases b <;> simp
  let mkRay : lines × Bool → FaceOfDim A 1 := fun p ↦
    ⟨faceAt A (if p.2 then vec p.1 else -vec p.1), by
      rw [faceDim_eq_finrank_zeroSubspace hcent, signOfFace_faceAt, hzs_vec, hLdim p.1.val
          p.1.property]⟩
  have hbij : Function.Bijective mkRay := by
    constructor
    · rintro ⟨L₁, b₁⟩ ⟨L₂, b₂⟩ hEq
      have hsign := (faceAt_eq_iff A _ _).mp (congrArg Subtype.val hEq)
      have hL : L₁ = L₂ := Subtype.ext <| by rw [← hzs_vec L₁ b₁, ← hzs_vec L₂ b₂, hsign]
      subst hL
      obtain ⟨i, hi⟩ : ∃ i : ι, (A i).1 (vec L₁) ≠ 0 := by
        by_contra hall; push Not at hall
        exact (hrep L₁).choose_spec.2
          ((Submodule.mem_bot ℝ).mp (hess ▸ (Submodule.mem_iInf _).mpr hall))
      have hsi := congrFun hsign i
      simp only [signVector_apply, eval_eq_of_isCentral hcent] at hsi
      cases b₁ <;> cases b₂ <;> first | rfl |
        (exfalso; simp only [Bool.false_eq_true, ↓reduceIte, map_neg, sign_neg_real] at hsi
         rcases lt_or_gt_of_ne hi with h | h <;>
           [rw [sign_neg h] at hsi; rw [sign_pos h] at hsi] <;> exact absurd hsi (by decide))
    · intro F; obtain ⟨x, hx⟩ := F.val.property.1
      let L : lines := ⟨zeroSubspace A (signOfFace A F.val), hFmem F⟩
      have hx_mem : x ∈ L.val := (mem_zeroSubspace_iff ..).mpr fun i hi ↦ by
        simpa [signVector_apply, eval_eq_of_isCentral hcent] using
          (congrFun (signOfFace_eq_signVector hx) i).symm.trans hi
      have hx0 : x ≠ 0 := by
        rintro rfl
        have hzs : L.val = ⊥ := le_antisymm (fun v hv ↦ hess ▸ (Submodule.mem_iInf _).mpr fun i ↦
          (mem_zeroSubspace_iff ..).mp hv i (by
            rw [signOfFace_eq_signVector hx, signVector_apply, eval_eq_of_isCentral hcent,
              map_zero, sign_zero])) bot_le
        have h1 := hLdim L.val L.property; rw [hzs, finrank_bot] at h1; omega
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hspan L).symm ▸ hx_mem)
      have hc0 : c ≠ 0 := fun h ↦ hx0 (by rw [← hc, h, zero_smul])
      rcases lt_or_gt_of_ne hc0 with hlt | hgt
      · refine ⟨(L, false), FaceOfDim.ext ?_⟩
        simp only [mkRay, Bool.false_eq_true, ↓reduceIte]
        rw [← faceAt_eq_of_mem hx, faceAt_eq_iff, ← hc, show c • vec L = (-c) • (-vec L) by simp]
        exact (signVector_smul_pos hcent (neg_pos.mpr hlt) (-vec L)).symm
      · refine ⟨(L, true), FaceOfDim.ext ?_⟩
        simp only [mkRay, ↓reduceIte]
        rw [← faceAt_eq_of_mem hx, faceAt_eq_iff, ← hc]
        exact (signVector_smul_pos hcent hgt (vec L)).symm
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_bool, mul_comm,
    Fintype.card_coe]

private lemma card_faceOfDim_two_of_dim_two [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 2) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    Fintype.card (FaceOfDim A 2) = 2 * Fintype.card ι := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hker_dim : ∀ i : ι, Module.finrank ℝ (LinearMap.ker (A i).1) = 1 := fun i ↦ by
    have := finrank_ker_eq_pred (hsimple.2.1 i); omega
  let lines : Finset (Submodule ℝ V) := Finset.univ.image fun i ↦ LinearMap.ker (A i).1
  have h1 : Fintype.card (FaceOfDim A 1) = 2 * Fintype.card ι := by
    rw [← (by rw [Finset.card_image_of_injective _ hsimple.2.2, Finset.card_univ] :
      lines.card = Fintype.card ι)]
    refine card_faceOfDim_one_eq_two_mul hsimple.1 hess lines ?_ ?_ ?_
    · intro L hL; rcases Finset.mem_image.mp hL with ⟨i, -, rfl⟩; exact hker_dim i
    · intro L hL; rcases Finset.mem_image.mp hL with ⟨i, -, rfl⟩
      refine le_antisymm (fun v hv ↦ ?_)
        (fun v hv ↦ (Submodule.mem_iInf _).mpr fun _ ↦ (Submodule.mem_iInf _).mpr fun h ↦ h hv)
      rw [Submodule.mem_iInf] at hv; exact (Submodule.mem_iInf _).mp (hv i) le_rfl
    · intro F
      have h1F : Module.finrank ℝ (zeroSubspace A (signOfFace A F.val)) = 1 := by
        rw [← faceDim_eq_finrank_zeroSubspace hsimple.1, F.property]
      obtain ⟨i, hi⟩ : ∃ i : ι, signOfFace A F.val i = 0 := by
        by_contra hno; push Not at hno
        have htop : zeroSubspace A (signOfFace A F.val) = ⊤ :=
          eq_top_iff.mpr fun _ _ ↦ (mem_zeroSubspace_iff ..).mpr fun i hi ↦ (hno i hi).elim
        rw [htop, finrank_top, hdim] at h1F; omega
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
        (Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i hi)
          (h1F.trans (hker_dim i).symm)).symm⟩
  have heul := euler_characteristic_faceOfDim A
  rw [hdim, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    card_faceOfDim_zero_of_isEssential hsimple.1 hess, h1] at heul
  norm_num at heul; omega

private lemma finrank_ker_dim_three {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3)
    (hnz : IsNonzero A) (i : ι) : Module.finrank ℝ (LinearMap.ker (A i).1) = 2 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have := finrank_ker_eq_pred (hnz i); omega

private lemma finrank_inf_ker_dim_three {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3)
    (hsimple : IsSimpleCentral A) {i j : ι} (hij : i ≠ j) :
    Module.finrank ℝ (LinearMap.ker (A i).1 ⊓ LinearMap.ker (A j).1 : Submodule ℝ V) = 1 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hi := finrank_ker_dim_three hdim hsimple.2.1 i
  have hj := finrank_ker_dim_three hdim hsimple.2.1 j
  have hlt : LinearMap.ker (A i).1 < LinearMap.ker (A i).1 ⊔ LinearMap.ker (A j).1 :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hsimple.2.2.ne hij <| (Submodule.eq_of_le_of_finrank_eq
      (heq ▸ le_sup_right) (hj.trans hi.symm)).symm
  have hgt : 2 < Module.finrank ℝ (LinearMap.ker (A i).1 ⊔ LinearMap.ker (A j).1 : Submodule ℝ V) :=
    hi ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank ℝ (LinearMap.ker (A i).1 ⊔ LinearMap.ker (A j).1 : Submodule ℝ V) ≤ 3 :=
    hdim ▸ Submodule.finrank_le _
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (A i).1)
    (LinearMap.ker (A j).1)
  omega

/-- Every `1`-dimensional face of a simple essential central arrangement in `ℝ³` is one of the two
opposite open rays on a unique intersection line; hence `|FaceOfDim A 1| = 2 |intersectionLines A|`.
-/
theorem card_faceOfDim_one_dim_three [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    Fintype.card (FaceOfDim A 1) = 2 * (intersectionLines A).card := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  refine card_faceOfDim_one_eq_two_mul hsimple.1 hess (intersectionLines A) ?_ ?_ ?_
  · intro L hL; rw [intersectionLines_def, Finset.mem_image] at hL
    rcases hL with ⟨⟨i, j⟩, hij, rfl⟩
    exact finrank_inf_ker_dim_three hdim hsimple (Finset.mem_offDiag.mp hij).2.2
  · intro L hL; rw [intersectionLines_def, Finset.mem_image] at hL
    rcases hL with ⟨⟨i, j⟩, -, rfl⟩
    refine le_antisymm (fun v hv ↦ ?_)
      (fun v hv ↦ (Submodule.mem_iInf _).mpr fun _ ↦ (Submodule.mem_iInf _).mpr fun h ↦ h hv)
    rw [Submodule.mem_iInf] at hv
    exact ⟨(Submodule.mem_iInf _).mp (hv i) inf_le_left,
      (Submodule.mem_iInf _).mp (hv j) inf_le_right⟩
  · intro F
    have hL1 : Module.finrank ℝ (zeroSubspace A (signOfFace A F.val)) = 1 := by
      rw [← faceDim_eq_finrank_zeroSubspace hsimple.1, F.property]
    obtain ⟨i, j, hij, hi, hj⟩ :
        ∃ i j : ι, i ≠ j ∧ signOfFace A F.val i = 0 ∧ signOfFace A F.val j = 0 := by
      by_contra hno
      rcases (Finset.univ.filter fun i : ι ↦ signOfFace A F.val i = 0).eq_empty_or_nonempty with
        hempty | ⟨i₀, hi₀⟩
      · have heq : zeroSubspace A (signOfFace A F.val) = ⊤ := eq_top_iff.mpr fun _ _ ↦
          (mem_zeroSubspace_iff ..).mpr fun j hj ↦
            (Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim
        rw [heq, finrank_top, hdim] at hL1; omega
      · have heq : zeroSubspace A (signOfFace A F.val) = LinearMap.ker (A i₀).1 := le_antisymm
          (fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i₀ (Finset.mem_filter.mp hi₀).2)
          (fun v hv ↦ (mem_zeroSubspace_iff ..).mpr fun j hj ↦ by
            have hjeq : j = i₀ := by
              by_contra hji; exact hno ⟨j, i₀, hji, hj, (Finset.mem_filter.mp hi₀).2⟩
            subst hjeq; exact hv)
        rw [heq, finrank_ker_dim_three hdim hsimple.2.1 i₀] at hL1; omega
    have hLeq : zeroSubspace A (signOfFace A F.val) =
        LinearMap.ker (A i).1 ⊓ LinearMap.ker (A j).1 := Submodule.eq_of_le_of_finrank_eq
      (fun v hv ↦ ⟨(mem_zeroSubspace_iff ..).mp hv i hi, (mem_zeroSubspace_iff ..).mp hv j hj⟩)
      (hL1.trans (finrank_inf_ker_dim_three hdim hsimple hij).symm)
    rw [hLeq, intersectionLines_def, Finset.mem_image]
    exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, rfl⟩

private lemma existsUnique_zero_of_faceDim_two [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (F : FaceOfDim A 2) :
    ∃! i : ι, signOfFace A F.val i = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have h2 : Module.finrank ℝ (zeroSubspace A (signOfFace A F.val)) = 2 := by
    rw [← faceDim_eq_finrank_zeroSubspace hsimple.1, F.property]
  obtain ⟨i, hi⟩ : ∃ i : ι, signOfFace A F.val i = 0 := by
    by_contra hno; push Not at hno
    have htop : zeroSubspace A (signOfFace A F.val) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ (mem_zeroSubspace_iff ..).mpr fun i hi ↦ (hno i hi).elim
    rw [htop, finrank_top, hdim] at h2; omega
  refine ⟨i, hi, fun j hj ↦ ?_⟩; by_contra hji
  have hfin := Submodule.finrank_mono (show zeroSubspace A (signOfFace A F.val) ≤
    LinearMap.ker (A j).1 ⊓ LinearMap.ker (A i).1 from fun v hv ↦
      ⟨(mem_zeroSubspace_iff ..).mp hv j hj, (mem_zeroSubspace_iff ..).mp hv i hi⟩)
  rw [h2, finrank_inf_ker_dim_three hdim hsimple hji] at hfin; omega

private lemma card_walls_on_hyperplane [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) (i : ι)
    [DecidablePred fun L : Submodule ℝ V ↦ L ≤ LinearMap.ker (A i).1] :
    Fintype.card {F : FaceOfDim A 2 // signOfFace A F.val i = 0} =
      2 * ((intersectionLines A).filter fun L ↦ L ≤ LinearMap.ker (A i).1).card := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let W := LinearMap.ker (A i).1
  have hWdim : Module.finrank ℝ W = 2 := finrank_ker_dim_three hdim hsimple.2.1 i
  let linesOn : Finset (Submodule ℝ V) := (intersectionLines A).filter fun L ↦ L ≤ W
  have hmem_linesOn : ∀ {j : ι}, j ≠ i → W ⊓ LinearMap.ker (A j).1 ∈ linesOn := fun {j} hji ↦
    Finset.mem_filter.mpr
      ⟨by rw [intersectionLines_def, Finset.mem_image]
          exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hji.symm⟩,
            rfl⟩, inf_le_left⟩
  have hrep_j : ∀ L : linesOn, ∃ j : ι, j ≠ i ∧ L.val = W ⊓ LinearMap.ker (A j).1 := fun L ↦ by
    have ⟨hLin, hLW⟩ := Finset.mem_filter.mp L.property
    rw [intersectionLines_def, Finset.mem_image] at hLin; rcases hLin with ⟨⟨j₁, j₂⟩, hj, hLeq⟩
    have hjne := (Finset.mem_offDiag.mp hj).2.2
    have hL1 : Module.finrank ℝ L.val = 1 := hLeq ▸ finrank_inf_ker_dim_three hdim hsimple hjne
    by_cases h1 : j₁ = i
    · exact ⟨j₂, by rwa [← h1, ne_comm], Submodule.eq_of_le_of_finrank_eq
        (le_inf hLW (hLeq ▸ inf_le_right))
        (hL1.trans (finrank_inf_ker_dim_three hdim hsimple (h1 ▸ hjne)).symm)⟩
    · exact ⟨j₁, h1, Submodule.eq_of_le_of_finrank_eq (le_inf hLW (hLeq ▸ inf_le_left))
        (hL1.trans (finrank_inf_ker_dim_three hdim hsimple (Ne.symm h1)).symm)⟩
  let repIdx : linesOn → ι := fun L ↦ (hrep_j L).choose
  let B : linesOn → (W →ₗ[ℝ] ℝ) × ℝ := fun L ↦ ((A (repIdx L)).1.comp W.subtype, 0)
  have hkerB : ∀ L : linesOn, (LinearMap.ker (B L).1).map W.subtype = L.val := fun L ↦ by
    rw [(hrep_j L).choose_spec.2]; ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      B, LinearMap.comp_apply]
    exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ ⟨w.property, hw⟩, fun ⟨hvW, hv⟩ ↦ ⟨⟨v, hvW⟩, hv, rfl⟩⟩
  have hBsimple : IsSimpleCentral B := ⟨fun _ ↦ rfl, fun L h0 ↦
    hsimple.2.2.ne (hrep_j L).choose_spec.1 (ker_eq_of_ker_le_of_ne_zero (hsimple.2.1 i)
      (hsimple.2.1 (repIdx L)) fun v hv ↦ LinearMap.congr_fun h0 ⟨v, hv⟩).symm,
    fun L₁ L₂ hEq ↦ Subtype.ext <| by dsimp only at hEq; rw [← hkerB L₁, ← hkerB L₂, hEq]⟩
  have hBess : IsEssential B := by
    rw [isEssential_iff, eq_bot_iff]; intro w hw; rw [Submodule.mem_bot]; apply Subtype.ext
    change (w : V) = 0; rw [← Submodule.mem_bot ℝ, ← hess, Submodule.mem_iInf]; intro j
    by_cases hji : j = i
    · subst hji; exact w.property
    · let Lj : linesOn := ⟨W ⊓ LinearMap.ker (A j).1, hmem_linesOn hji⟩
      exact ((hkerB Lj ▸ ⟨w, (Submodule.mem_iInf _).mp hw Lj, rfl⟩ : (w : V) ∈ Lj.val)).2
  let toB : {F : FaceOfDim A 2 // signOfFace A F.val i = 0} → FaceOfDim B 2 := fun F ↦
    let x := F.val.val.property.1.choose; have hxF := F.val.val.property.1.choose_spec
    have hxW : x ∈ W := by
      simpa [W, signVector_apply, eval_eq_of_isCentral hsimple.1] using
        (congrFun (signOfFace_eq_signVector hxF) i).symm.trans F.property
    ⟨faceAt B ⟨x, hxW⟩, by
      rw [faceDim_eq_finrank_zeroSubspace hBsimple.1, signOfFace_faceAt]
      have htop : zeroSubspace B (signVector B ⟨x, hxW⟩) = ⊤ := eq_top_iff.mpr fun _ _ ↦
        (mem_zeroSubspace_iff ..).mpr fun L hL ↦ absurd
          ((existsUnique_zero_of_faceDim_two hdim hsimple F.val).unique (by
            rw [signOfFace_eq_signVector hxF]
            simpa [B, signVector_apply, eval_eq_of_isCentral hsimple.1] using hL) F.property)
          (hrep_j L).choose_spec.1
      rw [htop, finrank_top, hWdim]⟩
  have hbij : Function.Bijective toB := by
    refine ⟨fun F₁ F₂ hEq ↦ Subtype.ext <| FaceOfDim.ext ?_, fun G ↦ ?_⟩
    · have hsignB := (faceAt_eq_iff B _ _).mp (congrArg Subtype.val hEq)
      rw [← faceAt_eq_of_mem F₁.val.val.property.1.choose_spec, ← faceAt_eq_of_mem
          F₂.val.val.property.1.choose_spec,
        faceAt_eq_iff]
      have hxW : ∀ (F : {F : FaceOfDim A 2 // signOfFace A F.val i = 0}),
          F.val.val.property.1.choose ∈ W := fun F ↦ by
        simpa [W, signVector_apply, eval_eq_of_isCentral hsimple.1] using
          (congrFun (signOfFace_eq_signVector F.val.val.property.1.choose_spec) i).symm.trans
              F.property
      funext j; by_cases hji : j = i
      · subst hji
        simp [signVector_apply, eval_eq_of_isCentral hsimple.1,
          LinearMap.mem_ker.mp (hxW F₁), LinearMap.mem_ker.mp (hxW F₂)]
      · let Lj : linesOn := ⟨W ⊓ LinearMap.ker (A j).1, hmem_linesOn hji⟩
        obtain ⟨c, hc⟩ := exists_smul_eq_of_ker_le (hBsimple.2.1 Lj)
          (g := (A j).1.comp W.subtype) fun u hu ↦ ((hkerB Lj ▸ ⟨u, hu, rfl⟩ : (u : V) ∈ Lj.val)).2
        have hcr := congrFun hsignB Lj
        simp only [signVector_apply, eval_eq_of_isCentral hsimple.1,
          eval_eq_of_isCentral hBsimple.1] at hcr ⊢
        have hc1 := LinearMap.congr_fun hc ⟨_, hxW F₁⟩
        have hc2 := LinearMap.congr_fun hc ⟨_, hxW F₂⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.smul_apply,
          smul_eq_mul] at hc1 hc2
        rw [hc1, hc2, sign_mul, sign_mul, hcr]
    · obtain ⟨w, hwG⟩ := G.val.property.1
      have hzs : zeroSubspace A (signVector A (w : V)) = W := le_antisymm
        (fun u hu ↦ (mem_zeroSubspace_iff ..).mp hu i (by
          simp [signVector_apply, eval_eq_of_isCentral hsimple.1, LinearMap.mem_ker.mp w.property]))
        (fun u hu ↦ (mem_zeroSubspace_iff ..).mpr fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; exact hu
          · exfalso; let Lj : linesOn := ⟨W ⊓ LinearMap.ker (A j).1, hmem_linesOn hji⟩
            have hwLj : (w : V) ∈ W ⊓ LinearMap.ker (A (repIdx Lj)).1 := (hrep_j Lj).choose_spec.2 ▸
              ⟨w.property, by simpa [signVector_apply, eval_eq_of_isCentral hsimple.1] using hj⟩
            have hfin := Submodule.finrank_mono
              (show zeroSubspace B (signOfFace B G.val) ≤ LinearMap.ker (B Lj).1 from fun u hu ↦
                (mem_zeroSubspace_iff ..).mp hu Lj (by
                  rw [signOfFace_eq_signVector hwG]
                  simpa [B, signVector_apply, eval_eq_of_isCentral hsimple.1] using hwLj.2))
            rw [← faceDim_eq_finrank_zeroSubspace hBsimple.1, G.property] at hfin
            have := finrank_ker_eq_pred (hBsimple.2.1 Lj); omega)
      refine ⟨⟨⟨faceAt A (w : V), by
        rw [faceDim_eq_finrank_zeroSubspace hsimple.1, signOfFace_faceAt, hzs, hWdim]⟩, by
        rw [signOfFace_faceAt]
        simp [signVector_apply, eval_eq_of_isCentral hsimple.1, LinearMap.mem_ker.mp w.property]⟩,
            ?_⟩
      apply FaceOfDim.ext; dsimp only [toB]
      have hx_sign := (mem_faceOfPoint_iff A (w : V) _).mp (faceAt A (w : V)).property.1.choose_spec
      rw [← faceAt_eq_of_mem hwG, faceAt_eq_iff]; funext L
      simpa [B, signVector_apply, eval_eq_of_isCentral hsimple.1,
        eval_eq_of_isCentral hBsimple.1] using congrFun hx_sign (repIdx L)
  rw [Fintype.card_of_bijective hbij, card_faceOfDim_two_of_dim_two hWdim hBsimple hBess,
    Fintype.card_coe]

/-- Every `2`-dimensional face of a simple essential central arrangement in `ℝ³` lies on a unique
hyperplane `H_i`, and each `H_i` contains `2 m_i` such faces, giving
`|FaceOfDim A 2| = 2 ∑_{k=2}^{|ι|} k · t_k(A)`. -/
theorem card_faceOfDim_two_dim_three [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    Fintype.card (FaceOfDim A 2) =
      2 * ∑ k ∈ Finset.Icc 2 (Fintype.card ι), k * multiplicityCount A k := by
  classical
  let wallIdx : FaceOfDim A 2 → ι := fun F ↦
    (existsUnique_zero_of_faceDim_two hdim hsimple F).choose
  have hwall_iff : ∀ (F : FaceOfDim A 2) (i : ι), wallIdx F = i ↔ signOfFace A F.val i = 0 :=
    fun F i ↦ ⟨fun h ↦ h ▸ (existsUnique_zero_of_faceDim_two hdim hsimple F).choose_spec.1,
      fun hi ↦ ((existsUnique_zero_of_faceDim_two hdim hsimple F).choose_spec.2 i hi).symm⟩
  have hsum_fib : Fintype.card (FaceOfDim A 2) =
      ∑ i : ι, Fintype.card {F : FaceOfDim A 2 // signOfFace A F.val i = 0} := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := wallIdx) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun F _ ↦ hwall_iff F i)
  rw [hsum_fib]; simp_rw [card_walls_on_hyperplane hdim hsimple hess, ← Finset.mul_sum]; congr 1
  have hdouble : ∑ i : ι, ((intersectionLines A).filter fun L ↦ L ≤ LinearMap.ker (A i).1).card =
      ∑ L ∈ intersectionLines A, lineMultiplicity A L := by
    simp_rw [Finset.card_filter, lineMultiplicity_def, Finset.card_filter]; exact Finset.sum_comm
  rw [hdouble]
  simpa [mul_comm] using sum_intersectionLines_eq_sum_multiplicityCount A (fun k : ℕ ↦ k)

private lemma finrank_le_finrank_iInf_ker_add_card [FiniteDimensional ℝ V]
    (g : ι → (V →ₗ[ℝ] ℝ)) (s : Finset ι) :
    Module.finrank ℝ V ≤ Module.finrank ℝ (⨅ i ∈ s, LinearMap.ker (g i) : Submodule ℝ V) +
      s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (g i) : Submodule ℝ V) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ (Submodule.mem_iInf _).mpr fun _ ↦
        (Submodule.mem_iInf _).mpr fun h ↦ (Finset.notMem_empty _ h).elim
    rw [htop, finrank_top, Finset.card_empty, add_zero]
  | @insert a s ha ih =>
    have hinf : (⨅ i ∈ insert a s, LinearMap.ker (g i) : Submodule ℝ V) =
        (⨅ i ∈ s, LinearMap.ker (g i)) ⊓ LinearMap.ker (g a) := by
      rw [Finset.iInf_insert, inf_comm]
    rw [hinf, Finset.card_insert_of_notMem ha]
    by_cases hle : (⨅ i ∈ s, LinearMap.ker (g i)) ≤ LinearMap.ker (g a)
    · rw [inf_eq_left.mpr hle]; omega
    · obtain ⟨u, huS, hua⟩ : ∃ u ∈ (⨅ i ∈ s, LinearMap.ker (g i) : Submodule ℝ V), g a u ≠ 0 := by
        by_contra h; push Not at h; exact hle fun u hu ↦ h u hu
      have := finrank_inf_ker_eq_pred (⨅ i ∈ s, LinearMap.ker (g i)) huS hua; omega

private lemma card_adj_chambers_le_two [Finite ι] [DecidableEq ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (W : FaceOfDim A 2)
    [DecidablePred fun C : FaceOfDim A 3 ↦
      ∃ i : ι, signOfFace A W.val = Function.update (signOfFace A C.val) i 0] :
    (Finset.univ.filter fun C : FaceOfDim A 3 ↦
      ∃ i : ι, signOfFace A W.val = Function.update (signOfFace A C.val) i 0).card ≤ 2 := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hC_nz : ∀ (C : FaceOfDim A 3) (i : ι), signOfFace A C.val i ≠ 0 := fun C i hi ↦ by
    have hfin := Submodule.finrank_mono (show zeroSubspace A (signOfFace A C.val) ≤
      LinearMap.ker (A i).1 from fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i hi)
    rw [← faceDim_eq_finrank_zeroSubspace hsimple.1, C.property,
      finrank_ker_dim_three hdim hsimple.2.1 i] at hfin; omega
  obtain ⟨i₀, hi₀, -⟩ := existsUnique_zero_of_faceDim_two hdim hsimple W
  have hinj : Set.InjOn (fun C : FaceOfDim A 3 ↦ signOfFace A C.val)
      (Finset.univ.filter fun C : FaceOfDim A 3 ↦
        ∃ i : ι, signOfFace A W.val = Function.update (signOfFace A C.val) i 0) :=
    fun _ _ _ _ hEq ↦ FaceOfDim.ext (signOfFace_injective A hEq)
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := ({Function.update (signOfFace A W.val) i₀ 1,
      Function.update (signOfFace A W.val) i₀ (-1)} : Finset (ι → SignType))) ?_).trans
    Finset.card_le_two
  intro τ hτ; rcases Finset.mem_image.mp hτ with ⟨C, hC, rfl⟩
  rcases (Finset.mem_filter.mp hC).2 with ⟨i, hi⟩
  have hii₀ : i = i₀ := by
    by_contra hne; have h := congrFun hi i₀
    rw [Function.update_of_ne (Ne.symm hne), hi₀] at h; exact hC_nz C i₀ h.symm
  subst hii₀; rw [Finset.mem_insert, Finset.mem_singleton]
  cases hci : signOfFace A C.val i with
  | zero => exact (hC_nz C i hci).elim
  | pos => left; funext j; by_cases hji : j = i <;> simp [hji, hci, hi]
  | neg => right; funext j; by_cases hji : j = i <;> simp [hji, hci, hi]

private lemma exists_wall_of_minimal_defining [Finite ι] [DecidableEq ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    {C : FaceOfDim A 3} {x₀ : V} (hx₀ : x₀ ∈ C.val.val) {I : Finset ι} {i : ι} (hiI : i ∈ I)
    (g : ι → (V →ₗ[ℝ] ℝ)) (hg_ker : ∀ j, LinearMap.ker (g j) = LinearMap.ker (A j).1)
    (hg_pos_iff : ∀ j x, 0 < g j x ↔ signVector A x j = signOfFace A C.val j)
    (hC_nz : ∀ j, signOfFace A C.val j ≠ 0)
    (hI_def : ∀ x : V, (∀ k ∈ I, 0 < g k x) → ∀ j : ι, 0 < g j x)
    (hnot_def : ¬ ∀ x : V, (∀ k ∈ I.erase i, 0 < g k x) → ∀ j : ι, 0 < g j x) :
    ∃ W : FaceOfDim A 2, signOfFace A W.val = Function.update (signOfFace A C.val) i 0 := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let σ := signOfFace A C.val
  have hx₀_pos : ∀ j, 0 < g j x₀ := fun j ↦
    (hg_pos_iff j x₀).mpr (congrFun (signOfFace_eq_signVector hx₀).symm j)
  push Not at hnot_def; obtain ⟨y, hyI, j₀, hj₀⟩ := hnot_def
  have hiy : g i y ≤ 0 := by
    by_contra hpos; push Not at hpos
    linarith [hI_def y (fun k hk ↦
      if hki : k = i then hki ▸ hpos else hyI k (Finset.mem_erase.mpr ⟨hki, hk⟩)) j₀]
  let t₀ := g i x₀ / (g i x₀ - g i y); have hden : 0 < g i x₀ - g i y := by linarith [hx₀_pos i]
  have ht₀_pos : 0 < t₀ := div_pos (hx₀_pos i) hden
  have ht₀_le : t₀ ≤ 1 := (div_le_one hden).mpr (by linarith)
  let z : V := (1 - t₀) • x₀ + t₀ • y
  have hgz_i : g i z = 0 := by simp only [z, map_add, map_smul, smul_eq_mul, t₀]; field_simp; ring
  have hgz_I : ∀ k ∈ I.erase i, 0 < g k z := fun k hk ↦ by
    simp only [z, map_add, map_smul, smul_eq_mul]
    linarith [mul_nonneg (by linarith : 0 ≤ 1 - t₀) (hx₀_pos k).le, mul_pos ht₀_pos (hyI k hk)]
  have hnonneg : ∀ w : V, g i w = 0 → (∀ k ∈ I.erase i, 0 < g k w) → ∀ j : ι, 0 ≤ g j w := by
    intro w hwi hwI j; by_contra hneg; push Not at hneg
    let s := (-g j w) / (2 * g j x₀)
    have hs_pos : 0 < s := div_pos (neg_pos.mpr hneg) (by linarith [hx₀_pos j])
    have hpj := hI_def (w + s • x₀) (fun k hk ↦ by
      rw [map_add, map_smul, smul_eq_mul]; by_cases hki : k = i
      · subst hki; rw [hwi, zero_add]; exact mul_pos hs_pos (hx₀_pos k)
      · exact add_pos (hwI k (Finset.mem_erase.mpr ⟨hki, hk⟩)) (mul_pos hs_pos (hx₀_pos k))) j
    rw [map_add, map_smul, smul_eq_mul] at hpj
    have hcalc : g j w + s * g j x₀ = g j w / 2 := by
      simp only [s]; field_simp [(hx₀_pos j).ne']; ring
    linarith
  have hgz_pos : ∀ j : ι, j ≠ i → 0 < g j z := fun j hji ↦ by
    rcases eq_or_lt_of_le (hnonneg z hgz_i hgz_I j) with hzero | hpos
    · exfalso; obtain ⟨u, hui, huj⟩ : ∃ u : V, g i u = 0 ∧ g j u ≠ 0 := by
        by_contra h; push Not at h
        exact hsimple.2.2.ne hji.symm (ker_eq_of_ker_le_of_ne_zero (hsimple.2.1 i) (hsimple.2.1 j)
          (by rw [← hg_ker, ← hg_ker]; exact fun u hu ↦ h u hu))
      let S : Finset ℝ := insert 1 ((I.erase i).image fun k ↦ g k z / (2 * (|g k u| + 1)))
      let δ := S.min' (Finset.insert_nonempty 1 _)
      have hδ_pos : 0 < δ := (Finset.lt_min'_iff ..).mpr fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact zero_lt_one
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr'; exact div_pos (hgz_I k hk) (by positivity)
      have hδ_step : ∀ sgn : ℝ, |sgn| = 1 → ∀ k ∈ I.erase i, 0 < g k (z + (sgn * δ) • u) :=
        fun sgn hsgn k hk ↦ by
          rw [map_add, map_smul, smul_eq_mul]
          have hbd : δ * (2 * (|g k u| + 1)) ≤ g k z := (le_div_iff₀
            (by positivity : 0 < 2 * (|g k u| + 1))).mp (Finset.min'_le S _
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)))
          have habs : |sgn * δ * g k u| ≤ δ * |g k u| := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
          nlinarith [hgz_I k hk, (abs_le.mp habs).1]
      have h1 := hnonneg (z + (1 * δ) • u) (by simp [hgz_i, hui]) (hδ_step 1 (by norm_num)) j
      have h2 := hnonneg (z + ((-1) * δ) • u) (by simp [hgz_i, hui])
        (hδ_step (-1) (by norm_num)) j
      simp only [map_add, map_smul, smul_eq_mul, ← hzero, zero_add, one_mul, neg_mul] at h1 h2
      exact huj (by nlinarith)
    · exact hpos
  have hsign_z : signVector A z = Function.update σ i 0 := by
    funext j; by_cases hji : j = i
    · subst hji; rw [Function.update_self, signVector_apply, eval_eq_of_isCentral hsimple.1]
      simp [LinearMap.mem_ker.mp (hg_ker j ▸ LinearMap.mem_ker.mpr hgz_i)]
    · rw [Function.update_of_ne hji]; exact (hg_pos_iff j z).mp (hgz_pos j hji)
  refine ⟨⟨faceAt A z, ?_⟩, by rw [signOfFace_faceAt, hsign_z]⟩
  rw [faceDim_eq_finrank_zeroSubspace hsimple.1, signOfFace_faceAt, hsign_z,
    show zeroSubspace A (Function.update σ i 0) = LinearMap.ker (A i).1 from le_antisymm
      (fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i (Function.update_self i 0 σ))
      (fun v hv ↦ (mem_zeroSubspace_iff ..).mpr fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; exact hv
        · rw [Function.update_of_ne hji] at hj; exact (hC_nz j hj).elim),
    finrank_ker_dim_three hdim hsimple.2.1 i]

private lemma card_adj_walls_ge_three [Finite ι] [DecidableEq ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A)
    (C : FaceOfDim A 3)
    [DecidablePred fun W : FaceOfDim A 2 ↦
      ∃ i : ι, signOfFace A W.val = Function.update (signOfFace A C.val) i 0] :
    3 ≤ (Finset.univ.filter fun W : FaceOfDim A 2 ↦
      ∃ i : ι, signOfFace A W.val = Function.update (signOfFace A C.val) i 0).card := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let σ := signOfFace A C.val
  have hC_nz : ∀ i : ι, σ i ≠ 0 := fun i hi ↦ by
    have hfin := Submodule.finrank_mono (show zeroSubspace A σ ≤ LinearMap.ker (A i).1 from
      fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i hi)
    rw [← faceDim_eq_finrank_zeroSubspace hsimple.1, C.property,
      finrank_ker_dim_three hdim hsimple.2.1 i] at hfin; omega
  obtain ⟨x₀, hx₀⟩ := C.val.property.1
  let g : ι → (V →ₗ[ℝ] ℝ) := fun i ↦ if σ i = 1 then (A i).1 else -(A i).1
  have hg_ker : ∀ i, LinearMap.ker (g i) = LinearMap.ker (A i).1 := fun i ↦ by
    dsimp only [g]; split_ifs <;> [rfl; (ext v; simp [LinearMap.mem_ker])]
  have hg_pos_iff : ∀ (i : ι) (x : V), 0 < g i x ↔ signVector A x i = σ i := fun i x ↦ by
    dsimp only [g]; cases hσi : σ i with
    | zero => exact (hC_nz i hσi).elim
    | pos => simp [signVector_apply, eval_eq_of_isCentral hsimple.1, sign_eq_one_iff]
    | neg => simp [signVector_apply, eval_eq_of_isCentral hsimple.1, sign_eq_neg_one_iff]
  have hx₀_pos : ∀ i, 0 < g i x₀ := fun i ↦
    (hg_pos_iff i x₀).mpr (congrFun (signOfFace_eq_signVector hx₀).symm i)
  let defines : Finset ι → Prop := fun I ↦ ∀ x : V, (∀ i ∈ I, 0 < g i x) → ∀ j : ι, 0 < g j x
  obtain ⟨I, hI_mem, hI_min⟩ := (Finset.univ.filter defines).exists_min_image Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx j ↦ hx j (Finset.mem_univ j)⟩⟩
  have hI_def : defines I := (Finset.mem_filter.mp hI_mem).2
  have hI_ge3 : 3 ≤ I.card := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < Module.finrank ℝ (⨅ i ∈ I, LinearMap.ker (g i) : Submodule ℝ V) := by
      have := finrank_le_finrank_iInf_ker_add_card g I; omega
    obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (⨅ i ∈ I, LinearMap.ker (g i) : Submodule ℝ V)) fun hb ↦ by
        rw [hb, finrank_bot] at hpos; omega
    obtain ⟨j, hjv⟩ : ∃ j : ι, g j v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv0 ((Submodule.mem_bot ℝ).mp <| hess ▸ (Submodule.mem_iInf _).mpr fun j ↦
        hg_ker j ▸ hall j)
    have hxtj := hI_def (x₀ + (-(g j x₀) / g j v) • v) (fun i hi ↦ by
      have hvi : g i v = 0 := LinearMap.mem_ker.mp
        (((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hvI i)) hi)
      rw [map_add, map_smul, hvi, smul_zero, add_zero]; exact hx₀_pos i) j
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hjv] at hxtj; linarith
  have hwall_of_mem : ∀ i ∈ I, ∃ W : FaceOfDim A 2, signOfFace A W.val = Function.update σ i 0 :=
    fun i hiI ↦ exists_wall_of_minimal_defining hdim hsimple hx₀ hiI g hg_ker hg_pos_iff hC_nz
      hI_def fun hdef ↦ by
        have hle := hI_min (I.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdef⟩)
        have hlt := Finset.card_erase_lt_of_mem hiI; omega
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  let wOf : ι → FaceOfDim A 2 := fun i ↦
    if hi : i ∈ I then (hwall_of_mem i hi).choose
    else (hwall_of_mem hIne.choose hIne.choose_spec).choose
  have hwOf_sign : ∀ i ∈ I, signOfFace A (wOf i).val = Function.update σ i 0 := fun i hi ↦ by
    simp only [wOf, hi, ↓reduceDIte]; exact (hwall_of_mem i hi).choose_spec
  have hwOf_inj : Set.InjOn wOf I := fun i₁ hi₁ i₂ hi₂ hEq ↦ by
    by_contra hne
    have h0 : signOfFace A (wOf i₁).val i₁ = 0 := by rw [hwOf_sign i₁ hi₁, Function.update_self]
    rw [hEq, hwOf_sign i₂ hi₂, Function.update_of_ne hne] at h0; exact hC_nz i₁ h0
  calc 3 ≤ I.card := hI_ge3
    _ = (I.image wOf).card := (Finset.card_image_of_injOn hwOf_inj).symm
    _ ≤ _ := Finset.card_le_card fun W hW ↦ by
        rcases Finset.mem_image.mp hW with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hwOf_sign i hi⟩⟩

/-- **Chamber-wall double counting bound**: in a simple essential central arrangement `A` in `ℝ³`,
every `3`-dimensional chamber has at least `3` boundary `2`-faces (walls), while each `2`-face
bounds at most `2` chambers, yielding `3 |FaceOfDim A 3| ≤ 2 |FaceOfDim A 2|`. -/
theorem three_mul_card_chambers_le_two_mul_card_walls [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    3 * Fintype.card (FaceOfDim A 3) ≤ 2 * Fintype.card (FaceOfDim A 2) := by
  classical
  let adj : FaceOfDim A 3 → FaceOfDim A 2 → Prop := fun C W ↦
    ∃ i : ι, signOfFace A W.val = Function.update (signOfFace A C.val) i 0
  have hlow : 3 * Fintype.card (FaceOfDim A 3) ≤
      ∑ C : FaceOfDim A 3, (Finset.univ.filter fun W : FaceOfDim A 2 ↦ adj C W).card :=
    (by simp [mul_comm] : 3 * Fintype.card (FaceOfDim A 3) = ∑ _C : FaceOfDim A 3, 3).trans_le
      (Finset.sum_le_sum fun C _ ↦ card_adj_walls_ge_three hdim hsimple hess C)
  have hhigh : ∑ W : FaceOfDim A 2, (Finset.univ.filter fun C : FaceOfDim A 3 ↦ adj C W).card ≤
      2 * Fintype.card (FaceOfDim A 2) :=
    (Finset.sum_le_sum fun W _ ↦ card_adj_chambers_le_two hdim hsimple W).trans_eq
      (by simp [mul_comm])
  have hswap : ∑ C : FaceOfDim A 3, (Finset.univ.filter fun W : FaceOfDim A 2 ↦ adj C W).card =
      ∑ W : FaceOfDim A 2, (Finset.univ.filter fun C : FaceOfDim A 3 ↦ adj C W).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  omega

/-- **Melchior's inequality for central hyperplane arrangements in `ℝ³`**: for every finite simple
essential central hyperplane arrangement `A` on a `3`-dimensional real vector space `V`,
`3 ≤ ∑_{k = 2}^{|ι|} (3 - k) · t_k(A)`. -/
theorem melchior_inequality_central [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    (3 : ℤ) ≤ ∑ k ∈ Finset.Icc 2 (Fintype.card ι),
      (3 - (k : ℤ)) * (multiplicityCount A k : ℤ) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have heul := euler_characteristic_faceOfDim A
  rw [hdim, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, card_faceOfDim_zero_of_isEssential hsimple.1 hess,
    card_faceOfDim_one_dim_three hdim hsimple hess,
    card_faceOfDim_two_dim_three hdim hsimple hess] at heul
  have hwall : (3 : ℤ) * (Fintype.card (FaceOfDim A 3) : ℤ) ≤
      2 * (2 * ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (k : ℤ) * (multiplicityCount A k : ℤ)) := by
    have := three_mul_card_chambers_le_two_mul_card_walls hdim hsimple hess
    rw [card_faceOfDim_two_dim_three hdim hsimple hess] at this
    exact_mod_cast this
  have hV : ((intersectionLines A).card : ℤ) =
      ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (multiplicityCount A k : ℤ) := by
    have hnat : (intersectionLines A).card =
        ∑ k ∈ Finset.Icc 2 (Fintype.card ι), multiplicityCount A k := by
      simpa using sum_intersectionLines_eq_sum_multiplicityCount A (fun _ ↦ (1 : ℕ))
    exact_mod_cast hnat
  have hsum : ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (3 - (k : ℤ)) * (multiplicityCount A k : ℤ) =
      3 * ((intersectionLines A).card : ℤ) -
        ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (k : ℤ) * (multiplicityCount A k : ℤ) := by
    rw [hV, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  norm_num at heul; linarith

end MelchiorCentral

/-! ### Part 4: Under standard Lean axioms, central-arrangement witnesses -/

section CentralWitnesses

/-- The canonical arrangement of the three coordinate planes in `Fin 3 → ℝ`. -/
def coordPlanesArrangement : Fin 3 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i, 0)

theorem coordPlanesArrangement_def :
    coordPlanesArrangement =
      fun i ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i, 0) := by rfl

/-- The three coordinate planes in `ℝ³` form a simple central arrangement. -/
theorem isSimpleCentral_coordPlanesArrangement : IsSimpleCentral coordPlanesArrangement := by
  refine ⟨fun _ ↦ rfl, fun i h0 ↦ ?_, fun i j hEq ↦ ?_⟩
  · simpa [coordPlanesArrangement_def] using LinearMap.congr_fun h0 (Pi.single i (1 : ℝ))
  · by_contra hne
    have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.ker (coordPlanesArrangement i).1 := by
      simp [coordPlanesArrangement_def, LinearMap.mem_ker, Pi.single_eq_of_ne hne]
    dsimp only at hEq; rw [hEq, LinearMap.mem_ker] at hmem
    simp [coordPlanesArrangement_def] at hmem

/-- The three coordinate planes in `ℝ³` form an essential arrangement. -/
theorem isEssential_coordPlanesArrangement : IsEssential coordPlanesArrangement := by
  rw [isEssential_iff, eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]; funext i
  exact (Submodule.mem_iInf _).mp hv i

/-- Negative witness: repeating a coordinate plane fails `IsSimpleCentral`. -/
theorem not_isSimpleCentral_repeatedPlane :
    ¬ IsSimpleCentral (fun _ : Fin 2 ↦
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3), (0 : ℝ))) := by
  rintro ⟨-, -, hinj⟩
  exact absurd (hinj (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl) (by decide)

/-- Negative witness: two coordinate planes in `ℝ³` fail `IsEssential`. -/
theorem not_isEssential_twoCoordPlanes :
    ¬ IsEssential (fun i : Fin 2 ↦
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i.castSucc, (0 : ℝ))) := by
  rw [isEssential_iff]; intro hbot
  have hmem : (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ∈
      ⨅ i : Fin 2, LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i.castSucc) :=
    (Submodule.mem_iInf _).mpr fun i ↦ by fin_cases i <;> simp [LinearMap.mem_ker]
  rw [hbot, Submodule.mem_bot] at hmem; simpa using congrFun hmem 2

/-- Equality witness in `ℝ³`: the three coordinate planes have three double intersection lines,
zero triple lines, and attain exact equality `∑_{k=2}^3 (3 - k) t_k = 3` in Melchior's inequality.
-/
theorem coordPlanesArrangement_melchior_eq_three :
    multiplicityCount coordPlanesArrangement 2 = 3 ∧
      multiplicityCount coordPlanesArrangement 3 = 0 ∧
      ∑ k ∈ Finset.Icc 2 (Fintype.card (Fin 3)),
        (3 - (k : ℤ)) * (multiplicityCount coordPlanesArrangement k : ℤ) = 3 := by
  classical
  have hmel := melchior_inequality_central (A := coordPlanesArrangement)
    (Module.finrank_fin_fun ℝ) isSimpleCentral_coordPlanesArrangement
    isEssential_coordPlanesArrangement
  rw [Fintype.card_fin, (by decide : Finset.Icc 2 3 = {2, 3}), Finset.sum_pair (by decide)] at hmel
  have hle3 : (intersectionLines coordPlanesArrangement).card ≤ 3 := by
    let K : Fin 3 → Submodule ℝ (Fin 3 → ℝ) := fun i ↦ LinearMap.ker (coordPlanesArrangement i).1
    have hsub : intersectionLines coordPlanesArrangement ⊆ {K 0 ⊓ K 1, K 0 ⊓ K 2, K 1 ⊓ K 2} :=
      fun L hL ↦ by
        rw [intersectionLines_def, Finset.mem_image] at hL
        rcases hL with ⟨⟨i, j⟩, hij, rfl⟩; have hne := (Finset.mem_offDiag.mp hij).2.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        fin_cases i <;> fin_cases j <;> first
          | exact (hne rfl).elim
          | exact Or.inl rfl | exact Or.inl (inf_comm _ _)
          | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl (inf_comm _ _))
          | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr (inf_comm _ _))
    exact (Finset.card_le_card hsub).trans Finset.card_le_three
  have hlt23 : multiplicityCount coordPlanesArrangement 2 ≤
      (intersectionLines coordPlanesArrangement).card := by
    rw [multiplicityCount_def]; exact Finset.card_filter_le _ _
  have ht2 : multiplicityCount coordPlanesArrangement 2 = 3 := by omega
  have ht3 : multiplicityCount coordPlanesArrangement 3 = 0 := by
    have hall : (intersectionLines coordPlanesArrangement).filter
          (fun L ↦ lineMultiplicity coordPlanesArrangement L = 2) =
        intersectionLines coordPlanesArrangement :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [← multiplicityCount_def]; omega)
    rw [multiplicityCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro L hL; have h2 := (Finset.mem_filter.mp (hall.symm ▸ hL)).2; omega
  refine ⟨ht2, ht3, ?_⟩
  rw [Fintype.card_fin, (by decide : Finset.Icc 2 3 = {2, 3}), Finset.sum_pair (by decide),
    ht2, ht3]; norm_num

end CentralWitnesses

end HyperplaneArrangement

/-! ### Part 5: Unconditional projective and planar affine Melchior theorems and witnesses -/

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section MelchiorProjectiveAffine

private noncomputable def realDualForm (a : ℙ ℝ (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v ⬝ᵥ a.rep
  map_add' u v := add_dotProduct u v a.rep
  map_smul' c u := by simp [smul_dotProduct]

private lemma ker_realDualForm_eq_submodule_dualLine (a : ℙ ℝ (Fin 3 → ℝ)) :
    LinearMap.ker (realDualForm a) = (dualLine a).submodule := by
  ext v; by_cases hv : v = 0
  · subst hv; simp
  · rw [Subspace.mem_submodule_iff _ hv, mem_dualLine_iff, LinearMap.mem_ker]
    conv_rhs => rw [← a.mk_rep]
    exact (orthogonal_mk hv a.rep_ne_zero).symm

private lemma finrank_inf_submodule_eq_one {L₁ L₂ : Subspace ℝ (Fin 3 → ℝ)}
    (h₁ : Module.finrank ℝ L₁.submodule = 2) (h₂ : Module.finrank ℝ L₂.submodule = 2)
    (hne : L₁ ≠ L₂) :
    Module.finrank ℝ (L₁.submodule ⊓ L₂.submodule : Submodule ℝ (Fin 3 → ℝ)) = 1 := by
  have hlt : L₁.submodule < L₁.submodule ⊔ L₂.submodule :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hne <| Subspace.submodule.injective <|
      (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (h₂.trans h₁.symm)).symm
  have hgt : 2 < Module.finrank ℝ (L₁.submodule ⊔ L₂.submodule : Submodule ℝ (Fin 3 → ℝ)) :=
    h₁ ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank ℝ (L₁.submodule ⊔ L₂.submodule : Submodule ℝ (Fin 3 → ℝ)) ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (L₁.submodule ⊔ L₂.submodule)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq L₁.submodule L₂.submodule; omega

/-- **Melchior's inequality for real projective line arrangements**: for every finite non-pencil
arrangement `𝒜` of projective lines in `ℙ ℝ (Fin 3 → ℝ)`,
`3 ≤ ∑_{k = 2}^{|𝒜|} (3 - k) · t_k(𝒜)`. -/
theorem melchior_inequality_lineArrangement
    {𝒜 : Finset (Subspace ℝ (Fin 3 → ℝ))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hnp : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L) :
    (3 : ℤ) ≤ ∑ k ∈ Finset.Icc 2 𝒜.card, (3 - (k : ℤ)) * (concurrencyCount 𝒜 k : ℤ) := by
  classical
  have h𝒜' := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  let A : 𝒜 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun L ↦
    (realDualForm (exists_dualLine_eq_of_finrank_two (h𝒜' L.val L.property)).choose, 0)
  have hker : ∀ L : 𝒜, LinearMap.ker (A L).1 = L.val.submodule := fun L ↦ by
    dsimp only [A]
    rw [ker_realDualForm_eq_submodule_dualLine,
      ← (exists_dualLine_eq_of_finrank_two (h𝒜' L.val L.property)).choose_spec]
  have hsub_le : ∀ (p : ℙ ℝ (Fin 3 → ℝ)) (L : Subspace ℝ (Fin 3 → ℝ)),
      p.submodule ≤ L.submodule ↔ p ∈ L := fun p L ↦ by
    rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem,
      Subspace.mem_submodule_iff L p.rep_ne_zero, p.mk_rep]
  have hsimple : HyperplaneArrangement.IsSimpleCentral A := ⟨fun _ ↦ rfl, fun L h0 ↦ by
    have h2 := h𝒜' L.val L.property
    rw [show L.val.submodule = ⊤ by rw [← hker L, h0]; exact LinearMap.ker_zero, finrank_top,
      Module.finrank_fin_fun] at h2; omega,
    fun L₁ L₂ hEq ↦ Subtype.ext <| Subspace.submodule.injective <| by
      dsimp only at hEq; rwa [← hker L₁, ← hker L₂]⟩
  have hess : HyperplaneArrangement.IsEssential A := by
    rw [HyperplaneArrangement.isEssential_iff, eq_bot_iff]; intro v hv
    rw [Submodule.mem_bot]; by_contra hv0
    exact hnp ⟨mk ℝ v hv0, fun L hL ↦ (Subspace.mem_submodule_iff L hv0).mp
      (hker ⟨L, hL⟩ ▸ (Submodule.mem_iInf _).mp hv ⟨L, hL⟩)⟩
  have hmult_eq : ∀ p : ℙ ℝ (Fin 3 → ℝ),
      HyperplaneArrangement.lineMultiplicity A p.submodule = pointMultiplicity 𝒜 p := fun p ↦ by
    rw [HyperplaneArrangement.lineMultiplicity_def, pointMultiplicity_def]
    refine Finset.card_bij (fun (L : 𝒜) _ ↦ L.val)
      (fun L hL ↦ Finset.mem_filter.mpr
        ⟨L.property, (hsub_le p L.val).mp (hker L ▸ (Finset.mem_filter.mp hL).2)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun L hL ↦ ?_)
    rcases Finset.mem_filter.mp hL with ⟨hL𝒜, hpL⟩
    exact ⟨⟨L, hL𝒜⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hker ⟨L, hL𝒜⟩ ▸ (hsub_le p L).mpr hpL⟩, rfl⟩
  have hlines_eq : HyperplaneArrangement.intersectionLines A =
      (singularPoints 𝒜).image Projectivization.submodule := by
    ext M; rw [HyperplaneArrangement.intersectionLines_def, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨L₁, L₂⟩, h12, rfl⟩
      have hne : L₁.val ≠ L₂.val := fun h ↦ (Finset.mem_offDiag.mp h12).2.2 (Subtype.ext h)
      have hdim1 := finrank_inf_submodule_eq_one (h𝒜' L₁.val L₁.property)
          (h𝒜' L₂.val L₂.property) hne
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := L₁.val.submodule ⊓ L₂.val.submodule) fun hb ↦ by rw [hb, finrank_bot] at hdim1; omega
      refine ⟨mk ℝ v hv0, (mem_singularPoints_iff h𝒜 _).mpr
        ((two_le_pointMultiplicity_iff 𝒜 _).mpr ⟨L₁.val, L₁.property, L₂.val, L₂.property, hne,
          (Subspace.mem_submodule_iff L₁.val hv0).mp hv.1,
          (Subspace.mem_submodule_iff L₂.val hv0).mp hv.2⟩), ?_⟩
      rw [hker L₁, hker L₂]
      exact Submodule.eq_of_le_of_finrank_eq
        (by rw [submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hv)
        ((mk ℝ v hv0).finrank_submodule.trans hdim1.symm)
    · rintro ⟨p, hp, rfl⟩
      rcases (two_le_pointMultiplicity_iff 𝒜 p).mp ((mem_singularPoints_iff h𝒜 p).mp hp) with
        ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩
      refine ⟨(⟨L₁, hL₁⟩, ⟨L₂, hL₂⟩), Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hne (congrArg Subtype.val h)⟩, ?_⟩
      rw [hker, hker]
      exact (Submodule.eq_of_le_of_finrank_eq
        (le_inf ((hsub_le p L₁).mpr hp₁) ((hsub_le p L₂).mpr hp₂))
        (p.finrank_submodule.trans
          (finrank_inf_submodule_eq_one (h𝒜' L₁ hL₁) (h𝒜' L₂ hL₂) hne).symm)).symm
  have hcount : ∀ k : ℕ, HyperplaneArrangement.multiplicityCount A k = concurrencyCount 𝒜 k :=
    fun k ↦ by
      rw [HyperplaneArrangement.multiplicityCount_def, concurrencyCount_def, hlines_eq,
        show ((singularPoints 𝒜).image Projectivization.submodule).filter
            (fun M ↦ HyperplaneArrangement.lineMultiplicity A M = k) =
          ((singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = k).image
            Projectivization.submodule by
          ext M; simp only [Finset.mem_filter, Finset.mem_image]; constructor
          · rintro ⟨⟨p, hp, rfl⟩, hm⟩; exact ⟨p, ⟨hp, hmult_eq p ▸ hm⟩, rfl⟩
          · rintro ⟨p, ⟨hp, hm⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, (hmult_eq p).trans hm⟩,
        Finset.card_image_of_injective _ Projectivization.submodule_injective]
  simpa only [Fintype.card_coe, hcount] using HyperplaneArrangement.melchior_inequality_central
    (A := A) (Module.finrank_fin_fun ℝ) hsimple hess

/-- **Melchior's inequality for real projective point configurations**: for every finite
non-collinear set `S ⊆ ℙ ℝ (Fin 3 → ℝ)`,
`3 ≤ ∑_{k = 2}^{|S|} (3 - k) · t_k(S)`. -/
theorem melchior_inequality_projPoints
    {S : Finset (ℙ ℝ (Fin 3 → ℝ))}
    (hnc : ¬ Projectivization.IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ)))) :
    (3 : ℤ) ≤ ∑ k ∈ Finset.Icc 2 S.card, (3 - (k : ℤ)) * (projLineMultiplicityCount S k : ℤ) := by
  classical
  have hnp : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ dualLineArrangement S, p ∈ L := by
    rintro ⟨p, hp⟩
    refine hnc <| (IsCollinear_iff _).mpr ⟨dualLine p, inferInstance,
      (finrank_submodule_dualLine p).le, fun q hq ↦ mem_dualLine_iff.mpr <| orthogonal_comm.mp <|
        mem_dualLine_iff.mp <| hp (dualLine q)
          (by rw [dualLineArrangement_def]; exact Finset.mem_image_of_mem _ hq)⟩
  simpa only [card_dualLineArrangement, ← projLineMultiplicityCount_eq_concurrencyCount] using
    melchior_inequality_lineArrangement (isProjectiveLineArrangement_dualLineArrangement S) hnp

/-- **Melchior's inequality for planar real affine point configurations**: for every finite
non-collinear set `S ⊆ ℝ × ℝ`,
`3 ≤ ∑_{k = 2}^{|S|} (3 - k) · t_k(S)`. -/
theorem melchior_inequality_affinePoints
    {S : Finset (ℝ × ℝ)} (hnc : ¬ Collinear ℝ (S : Set (ℝ × ℝ))) :
    (3 : ℤ) ≤ ∑ k ∈ Finset.Icc 2 S.card, (3 - (k : ℤ)) * (affineLineMultiplicityCount S k : ℤ) := by
  classical
  have hnc_proj : ¬ Projectivization.IsCollinear
      ((S.image affineEmbed : Finset (ℙ ℝ (Fin 3 → ℝ))) : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    intro hcol; rcases (IsCollinear_iff _).mp hcol with ⟨M, -, hM2, hSM⟩
    obtain ⟨p₀, hp₀⟩ : S.Nonempty := Finset.ne_empty_iff_nonempty.mp fun he ↦
      hnc (by rw [he, Finset.coe_empty]; exact collinear_empty ℝ (ℝ × ℝ))
    let lift : (ℝ × ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun v ↦ ![v.1, v.2, 0],
        map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp,
        map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp }
    have hlift_inj : Function.Injective lift := fun u v h ↦ Prod.ext
      (by simpa [lift] using congrFun h 0) (by simpa [lift] using congrFun h 1)
    have hmemM : ∀ p ∈ S, (![p.1, p.2, 1] : Fin 3 → ℝ) ∈ M.submodule := fun p hp ↦
      (Subspace.mem_submodule_iff M _).mpr <|
        affineEmbed_def p ▸ hSM (Finset.mem_coe.mpr (Finset.mem_image_of_mem affineEmbed hp))
    let U : Submodule ℝ (Fin 3 → ℝ) := (vectorSpan ℝ (S : Set (ℝ × ℝ))).map lift
    have hUM : U ≤ M.submodule := by
      rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro w ⟨p, hp, q, hq, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, show lift (p -ᵥ q) = ![p.1, p.2, 1] - ![q.1, q.2, 1]
        by funext i; fin_cases i <;> simp [lift, vsub_eq_sub]]
      exact M.submodule.sub_mem (hmemM p hp) (hmemM q hq)
    have hlt : U < M.submodule := lt_of_le_of_ne hUM fun heq ↦ by
      rcases heq ▸ hmemM p₀ hp₀ with ⟨_, _, hw⟩; have := congrFun hw 2; simp [lift] at this
    have hU1 : Module.finrank ℝ U ≤ 1 := by have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    exact hnc <| collinear_iff_finrank_le_one.mpr <| by
      rwa [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective lift hlift_inj _)]
  simpa only [Finset.card_image_of_injective S affineEmbed_injective,
    ← affineLineMultiplicityCount_eq_projLineMultiplicityCount] using
    melchior_inequality_projPoints hnc_proj

/-- **Sylvester–Gallai / Melchior ordinary-line bound**: every finite non-collinear planar real
point set `S ⊆ ℝ × ℝ` determines at least `3` ordinary lines (lines containing exactly `2` points
of `S`). -/
theorem three_le_affineLineMultiplicityCount_two
    {S : Finset (ℝ × ℝ)} (hnc : ¬ Collinear ℝ (S : Set (ℝ × ℝ))) :
    3 ≤ affineLineMultiplicityCount S 2 := by
  have hmel := melchior_inequality_affinePoints hnc
  have hle : ∑ k ∈ Finset.Icc 2 S.card, (3 - (k : ℤ)) * (affineLineMultiplicityCount S k : ℤ) ≤
      (affineLineMultiplicityCount S 2 : ℤ) :=
    (Finset.sum_le_sum (g := fun k ↦ if k = 2 then (affineLineMultiplicityCount S 2 : ℤ) else 0)
      fun k hk ↦ by
        by_cases hk2 : k = 2
        · subst hk2; simp
        · simp only [hk2, ↓reduceIte]
          have : (3 : ℤ) ≤ (k : ℤ) := by have := (Finset.mem_Icc.mp hk).1; omega
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
      (by rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _])
  omega

end MelchiorProjectiveAffine

/-! ### Part 6: Under standard Lean axioms, affine equality and hypothesis-sharpness witnesses -/

section AffineWitnesses

/-- Positive equality witness: the non-collinear affine triangle `{(0, 0), (1, 0), (0, 1)} ⊆ ℝ × ℝ`
has `t₂ = 3`, `t₃ = 0`, and attains exact equality `∑_{k = 2}^3 (3 - k) t_k = 3`. -/
theorem melchior_affineTriangle_witness :
    let S : Finset (ℝ × ℝ) := {((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)}
    ¬ Collinear ℝ (S : Set (ℝ × ℝ)) ∧
      affineLineMultiplicityCount S 2 = 3 ∧
      ∑ k ∈ Finset.Icc 2 S.card, (3 - (k : ℤ)) * (affineLineMultiplicityCount S k : ℤ) = 3 := by
  classical
  let p0 : ℝ × ℝ := (0, 0); let p1 : ℝ × ℝ := (1, 0); let p2 : ℝ × ℝ := (0, 1)
  let S : Finset (ℝ × ℝ) := {p0, p1, p2}
  have hcard : S.card = 3 := by
    simp [S, Finset.card_insert_of_notMem, show p0 ≠ p1 by simp [p0, p1],
      show p0 ≠ p2 by simp [p0, p2], show p1 ≠ p2 by simp [p1, p2]]
  have hnc : ¬ Collinear ℝ (S : Set (ℝ × ℝ)) := fun hcol ↦ by
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self p0 _))] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r1, hr1⟩ := hv p1 (by simp); obtain ⟨r2, hr2⟩ := hv p2 (by simp)
    have h1 := congrArg Prod.fst hr1; have h2 := congrArg Prod.snd hr1
    have h3 := congrArg Prod.fst hr2; have h4 := congrArg Prod.snd hr2
    simp only [p0, p1, p2, vadd_eq_add, Prod.fst_add, Prod.snd_add, add_zero, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at h1 h2 h3 h4; nlinarith
  have hdet_le : (determinedAffineLines S).card ≤ 3 := by
    let T : Finset (AffineSubspace ℝ (ℝ × ℝ)) := {affineSpan ℝ ({p0, p1} : Set _),
      affineSpan ℝ ({p0, p2} : Set _), affineSpan ℝ ({p1, p2} : Set _)}
    refine (Finset.card_le_card (t := T) fun ℓ hℓ ↦ ?_).trans Finset.card_le_three
    rw [determinedAffineLines_def, Finset.mem_image] at hℓ
    rcases hℓ with ⟨⟨x, y⟩, hxy, rfl⟩; rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, hne⟩
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | tauto | simp [Set.pair_comm]
  have ht2 : affineLineMultiplicityCount S 2 = 3 := by
    have := three_le_affineLineMultiplicityCount_two hnc
    have := affineLineMultiplicityCount_def S 2 ▸ Finset.card_filter_le
      (determinedAffineLines S) (fun ℓ ↦ affinePointCount S ℓ = 2)
    omega
  have ht3 : affineLineMultiplicityCount S 3 = 0 := by
    have hall : (determinedAffineLines S).filter (fun ℓ ↦ affinePointCount S ℓ = 2) =
        determinedAffineLines S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [← affineLineMultiplicityCount_def]; omega)
    rw [affineLineMultiplicityCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ℓ hℓ; have h2 := (Finset.mem_filter.mp (hall.symm ▸ hℓ)).2; omega
  refine ⟨hnc, ht2, ?_⟩
  rw [hcard, (by decide : Finset.Icc 2 3 = {2, 3}), Finset.sum_pair (by decide), ht2, ht3]; norm_num

/-- Sharpness counterexample: dropping non-collinearity fails Melchior's inequality — the three
collinear points `{(0, 0), (1, 0), (2, 0)} ⊆ ℝ × ℝ` have `t₂ = 0`, `t₃ = 1`, and
`∑_{k = 2}^3 (3 - k) t_k = 0 < 3`. -/
theorem melchior_affineCollinear_counterexample :
    let S : Finset (ℝ × ℝ) := {((0 : ℝ), (0 : ℝ)), (1, 0), (2, 0)}
    Collinear ℝ (S : Set (ℝ × ℝ)) ∧ affineLineMultiplicityCount S 2 = 0 ∧
      ∑ k ∈ Finset.Icc 2 S.card, (3 - (k : ℤ)) * (affineLineMultiplicityCount S k : ℤ) = 0 := by
  classical
  let p0 : ℝ × ℝ := (0, 0); let p1 : ℝ × ℝ := (1, 0); let p2 : ℝ × ℝ := (2, 0)
  let S : Finset (ℝ × ℝ) := {p0, p1, p2}; have hne01 : p0 ≠ p1 := by simp [p0, p1]
  have hcard : S.card = 3 := by
    simp [S, Finset.card_insert_of_notMem, hne01, show p0 ≠ p2 by simp [p0, p2],
      show p1 ≠ p2 by simp [p1, p2]]
  have hcol : Collinear ℝ (S : Set (ℝ × ℝ)) := by
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self p0 _))]
    refine ⟨(1, 0), fun p hp ↦ ?_⟩; simp only [Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;>
      [exact ⟨0, by simp [p0]⟩; exact ⟨1, by simp [p0, p1]⟩; exact ⟨2, by simp [p0, p2]⟩]
  let L0 := affineSpan ℝ ({p0, p1} : Set (ℝ × ℝ))
  have hmemL0 : ∀ p ∈ S, p ∈ L0 := fun p hp ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ p0 p1
    · exact right_mem_affineSpan_pair ℝ p0 p1
    · rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ p0 p1),
        direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
      exact ⟨-2, by simp [p0, p1, p2, vsub_eq_sub]⟩
  have hdet : determinedAffineLines S = {L0} := by
    ext ℓ; rw [determinedAffineLines_def, Finset.mem_image, Finset.mem_singleton]; constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩; rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, hne⟩
      have hdir1 : ∀ {u v : ℝ × ℝ}, u ≠ v →
          Module.finrank ℝ (affineSpan ℝ ({u, v} : Set (ℝ × ℝ))).direction = 1 := fun huv ↦ by
        rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr huv)]
      exact AffineSubspace.ext_of_direction_eq (Submodule.eq_of_le_of_finrank_eq
        (AffineSubspace.direction_le (affineSpan_le.mpr (Set.pair_subset (hmemL0 x hx)
          (hmemL0 y hy)))) ((hdir1 hne).trans (hdir1 hne01).symm))
        ⟨x, left_mem_affineSpan_pair ℝ x y, hmemL0 x hx⟩
    · rintro rfl; exact ⟨(p0, p1), Finset.mem_offDiag.mpr ⟨by simp [S], by simp [S], hne01⟩, rfl⟩
  have hcnt : affinePointCount S L0 = 3 := by
    rw [affinePointCount_def, Finset.filter_true_of_mem hmemL0, hcard]
  have ht2 : affineLineMultiplicityCount S 2 = 0 := by
    rw [affineLineMultiplicityCount_def, hdet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ℓ hℓ; rw [Finset.mem_singleton.mp hℓ, hcnt]; decide
  have ht3 : affineLineMultiplicityCount S 3 = 1 := by
    rw [affineLineMultiplicityCount_def, hdet, Finset.filter_true_of_mem fun ℓ hℓ ↦ by
      rw [Finset.mem_singleton.mp hℓ, hcnt], Finset.card_singleton]
  refine ⟨hcol, ht2, ?_⟩
  rw [hcard, (by decide : Finset.Icc 2 3 = {2, 3}), Finset.sum_pair (by decide), ht2, ht3]; norm_num

end AffineWitnesses

end Projectivization
