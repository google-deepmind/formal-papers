module

public import PaperLib.Analysis.NormedSpace.Polyhedral
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import PaperLib.Analysis.PolyhedralBanach.ExtremeContraction
import PaperLib.Analysis.PolyhedralBanach.SequenceBall
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Unit-Ball Geometry and Duality of Polyhedral Banach Spaces

Unit-ball geometry and duality of finite-dimensional polyhedral real Banach spaces
(`NormedSpace.IsPolyhedral`), built on `PaperLib.Analysis.NormedSpace.Polyhedral` and
`PaperLib.Analysis.PolyhedralBanach.Polytope`.

## Main declarations

- `StrongDual`: `normExposedFace` (`_def`, `mem_normExposedFace_iff`, `_subset_closedBall`,
  `_subset_sphere`, `_neg`, `_isFace`, `_nonempty`).
- `NormedSpace`: `IsPolyhedral.{convexHull_extremePoints_closedBall,isPolytope_closedBall}`,
  `IsPolyhedral.{isCompactPolyhedron_closedBall,dual}`, `isPolyhedral_tfae`,
  `exists_linearIndependent_extremePoints_of_isFacet`, `isFacet_closedBall_of_linearIndependent`,
  `normExposedFace_isFacet_iff_mem_extremePoints_dual`, `existsUnique_dual_of_isFacet`,
  `IsPolyhedral.normExposedFaceEquivFacet`, `even_natCard_extremePoints_closedBall`,
  `even_natCard_facets_closedBall`, `natCard_facets_eq_natCard_extremePoints_dual`,
  `exists_linearIndependent_dual_extremePoints_of_mem_extremePoints`,
  `exists_facets_inter_eq_singleton_of_mem_extremePoints`,
  `ncard_normExposedFace_inter_extremePoints_le_two`,
  `mem_extremePoints_dual_of_ncard_normExposedFace_eq_two`,
  `ncard_normExposedFace_inter_extremePoints_eq_two_of_mem_extremePoints_dual`,
  `mem_extremePoints_dual_iff_ncard_normExposedFace_eq_two`,
  `isFacet_iff_isEdge_of_finrank_eq_two`,
  `exists_two_dual_extremePoints_of_mem_extremePoints_of_finrank_eq_two`,
  `natCard_extremePoints_eq_natCard_facets_of_finrank_eq_two`, and `Fin 2 → ℝ` witnesses.
-/

public section

open Set Metric
open scoped Pointwise

/-! ### Norm-exposed faces -/

namespace StrongDual

section Basic
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **norm-exposed face** `{x ∈ closedBall (0 : X) 1 | f x = 1}` of `f : StrongDual ℝ X`. -/
@[expose] def normExposedFace (f : StrongDual ℝ X) : Set X :=
  {x ∈ Metric.closedBall (0 : X) 1 | f x = 1}

theorem normExposedFace_def (f : StrongDual ℝ X) :
    f.normExposedFace = {x ∈ Metric.closedBall (0 : X) 1 | f x = 1} := rfl

@[simp, grind =]
theorem mem_normExposedFace_iff {f : StrongDual ℝ X} {x : X} :
    x ∈ f.normExposedFace ↔ ‖x‖ ≤ 1 ∧ f x = 1 := by
  simp [normExposedFace, Metric.mem_closedBall, dist_zero_right]

theorem normExposedFace_subset_closedBall (f : StrongDual ℝ X) :
    f.normExposedFace ⊆ Metric.closedBall (0 : X) 1 := fun _ hx ↦ hx.1

/-- For a unit functional `f`, `f.normExposedFace` is contained in the unit sphere. -/
theorem normExposedFace_subset_sphere {f : StrongDual ℝ X} (hf : ‖f‖ = 1) :
    f.normExposedFace ⊆ Metric.sphere (0 : X) 1 := fun x hx ↦ by
  rw [mem_normExposedFace_iff] at hx; rw [mem_sphere_zero_iff_norm]
  exact le_antisymm hx.1 <| calc (1 : ℝ) = f x := hx.2.symm
    _ ≤ ‖f x‖ := Real.le_norm_self _
    _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    _ = ‖x‖ := by rw [hf, one_mul]

/-- Negating a functional negates its norm-exposed face. -/
theorem normExposedFace_neg (f : StrongDual ℝ X) : (-f).normExposedFace = -f.normExposedFace := by
  ext x; simp [mem_normExposedFace_iff, Set.mem_neg, neg_apply, neg_eq_iff_eq_neg]

/-- For a unit functional `f`, `f.normExposedFace` is a face (`IsExposed ℝ`) of the closed unit
ball. -/
theorem normExposedFace_isFace {f : StrongDual ℝ X} (hf : ‖f‖ = 1) :
    Convex.IsFace (Metric.closedBall (0 : X) 1) f.normExposedFace := by
  rintro ⟨x₀, hx₀⟩; rw [mem_normExposedFace_iff] at hx₀; refine ⟨f, ?_⟩
  have hle (y : X) (hy : ‖y‖ ≤ 1) : f y ≤ 1 := (Real.le_norm_self _).trans <|
    (f.le_opNorm y).trans (by rw [hf, one_mul]; exact hy)
  ext x; simp only [mem_normExposedFace_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
  exact and_congr_right fun hx ↦
    ⟨fun hfx y hy ↦ hfx.symm ▸ hle y hy,
     fun hmax ↦ le_antisymm (hle x hx) (hx₀.2 ▸ hmax x₀ hx₀.1)⟩
end Basic

/-- In a finite-dimensional real normed space, every unit functional attains `1` on the closed
unit ball, so `f.normExposedFace` is nonempty. -/
theorem normExposedFace_nonempty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : StrongDual ℝ X} (hf : ‖f‖ = 1) :
    f.normExposedFace.Nonempty := by
  have : Nontrivial X := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : f = 0 := Subsingleton.elim _ _; simp [this] at hf
  obtain ⟨x, hx⟩ := f.normAttainmentSet_nonempty
  rw [ContinuousLinearMap.mem_normAttainmentSet_iff, hf, Real.norm_eq_abs, abs_eq zero_le_one] at hx
  rcases hx.2 with h1 | hm1
  · exact ⟨x, mem_normExposedFace_iff.mpr ⟨hx.1.le, h1⟩⟩
  · exact ⟨-x, mem_normExposedFace_iff.mpr ⟨by simp [hx.1], by simp [map_neg, hm1]⟩⟩

end StrongDual

namespace NormedSpace

/-! ### Internal finite-dimensional duality and helper lemmas -/

section Helpers
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma opNorm_le_of_closedBall_abs_le {l : StrongDual ℝ X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ Metric.closedBall (0 : X) 1, |l x| ≤ c) : ‖l‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound l hc fun x ↦ by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hle := h (‖x‖⁻¹ • x) (by simp [norm_smul, inv_mul_cancel₀ hp.ne'])
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp] at hle
      simpa [Real.norm_eq_abs, mul_comm] using hle

private lemma norm_le_one_dual_iff {f : StrongDual ℝ X} :
    ‖f‖ ≤ 1 ↔ ∀ x ∈ Metric.closedBall (0 : X) 1, |f x| ≤ 1 :=
  ⟨fun hf x hx ↦ (Real.norm_eq_abs _).symm.le.trans <| (f.le_opNorm x).trans <| by
      simpa using mul_le_mul hf (mem_closedBall_zero_iff.mp hx) (norm_nonneg x) zero_le_one,
   opNorm_le_of_closedBall_abs_le zero_le_one⟩

private lemma norm_le_one_dual_iff_of_convexHull {S : Set X}
    (hS : Metric.closedBall (0 : X) 1 = convexHull ℝ S) {f : StrongDual ℝ X} :
    ‖f‖ ≤ 1 ↔ ∀ s ∈ S, f s ≤ 1 ∧ -f s ≤ 1 := by
  rw [norm_le_one_dual_iff, hS]
  refine ⟨fun h s hs ↦ by
      have := abs_le.mp (h s (subset_convexHull ℝ S hs)); exact ⟨this.2, by linarith⟩,
    fun h x hx ↦ ?_⟩
  have hconv : Convex ℝ {y : X | |f y| ≤ 1} := by
    rw [show {y : X | |f y| ≤ 1} = {y : X | f y ≤ 1} ∩ {y : X | -f y ≤ 1} by
      ext y; simp only [mem_ofPred_eq, mem_inter_iff, abs_le]
      exact ⟨fun ⟨_, h₂⟩ ↦ ⟨h₂, by linarith⟩, fun ⟨h₁, _⟩ ↦ ⟨by linarith, h₁⟩⟩]
    exact ((convex_Iic (1 : ℝ)).linear_preimage f.toLinearMap).inter
      ((convex_Iic (1 : ℝ)).linear_preimage (-f).toLinearMap)
  exact convexHull_min (fun s hs ↦ abs_le.mpr ⟨by linarith [(h s hs).2], (h s hs).1⟩) hconv hx

private lemma neg_mem_extremePoints_closedBall_iff {x : X} :
    -x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ ↔
      x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  let e : X ≃ₗ[ℝ] X := LinearEquiv.neg ℝ
  have himg : e '' Metric.closedBall (0 : X) 1 = Metric.closedBall (0 : X) 1 := by
    ext y; simp only [mem_image, e, LinearEquiv.neg_apply, mem_closedBall_zero_iff]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy ↦ ⟨-y, by simpa using hy, neg_neg y⟩⟩
  have hext : e '' (Metric.closedBall (0 : X) 1).extremePoints ℝ =
      (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    simpa [himg] using image_extremePoints e (Metric.closedBall (0 : X) 1)
  constructor <;> intro hx
  · rcases hext.symm ▸ hx with ⟨y, hy, hyx⟩; rwa [← neg_inj.mp (show -y = -x from hyx)]
  · exact hext ▸ ⟨x, hx, rfl⟩

private lemma even_finset_card_of_involution {α : Type*} :
    ∀ (n : ℕ) (s : Finset α) (σ : α → α), s.card = n →
      (∀ x ∈ s, σ x ∈ s) → (∀ x ∈ s, σ (σ x) = x) → (∀ x ∈ s, σ x ≠ x) → Even s.card := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s σ hcard hmem hinv hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let s' : Finset α := (s.erase x).erase (σ x)
      have hσx : σ x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
      have hcard' : s'.card + 2 = s.card := by
        have := Finset.card_erase_add_one hσx; have := Finset.card_erase_add_one hx
        dsimp [s']; omega
      have hsub : s' ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hev' : Even s'.card := ih s'.card (by omega) s' σ rfl
        (fun y hy ↦ Finset.mem_erase.mpr ⟨fun heq ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
              (by have := congrArg σ heq; rwa [hinv y (hsub hy), hinv x hx] at this),
          Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hy).1
            (by have := congrArg σ heq; rwa [hinv y (hsub hy)] at this), hmem y (hsub hy)⟩⟩)
        (fun y hy ↦ hinv y (hsub hy)) (fun y hy ↦ hne y (hsub hy))
      rw [← hcard']; exact hev'.add even_two

private lemma eq_one_of_convex_combo_eq_one {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hsum : a * c + b * d = 1) : c = 1 ∧ d = 1 := by
  have h1 : 0 ≤ a * (1 - c) := mul_nonneg ha.le (sub_nonneg.mpr hc)
  have h2 : 0 ≤ b * (1 - d) := mul_nonneg hb.le (sub_nonneg.mpr hd)
  exact ⟨by linarith [(mul_eq_zero.mp (show a * (1 - c) = 0 by linarith)).resolve_left ha.ne'],
    by linarith [(mul_eq_zero.mp (show b * (1 - d) = 0 by linarith)).resolve_left hb.ne']⟩

private lemma linearIndependent_fin2_of_apply_eq_one {f : StrongDual ℝ X} {x₁ x₂ : X}
    (h1 : f x₁ = 1) (h2 : f x₂ = 1) (hne : x₁ ≠ x₂) : LinearIndependent ℝ ![x₁, x₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hsum
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have hf : g 0 + g 1 = 0 := by simpa [map_add, map_smul, h1, h2] using congrArg f hsum
  have hg1 : g 1 • (x₂ - x₁) = 0 := by
    rw [show g 0 = -g 1 by linarith, neg_smul] at hsum
    rw [smul_sub]; abel_nf at hsum ⊢; simpa using hsum
  have h10 : g 1 = 0 := (smul_eq_zero.mp hg1).resolve_right (sub_ne_zero.mpr hne.symm)
  intro i; fin_cases i
  · change g 0 = 0; linarith
  · exact h10

private lemma supportingHalfspace_closedBall_norm_eq {l : StrongDual ℝ X} {c : ℝ}
    (hl_ne : l ≠ 0) (hB : Metric.closedBall (0 : X) 1 ⊆ l.supportingHalfspace c)
    {x₀ : X} (hx₀B : x₀ ∈ Metric.closedBall (0 : X) 1) (hx₀ : l x₀ = c) :
    0 < c ∧ ‖l‖ = c := by
  have hl_abs : ∀ x ∈ Metric.closedBall (0 : X) 1, |l x| ≤ c := fun x hx ↦
    abs_le.mpr ⟨(by
      have h := hB (show -x ∈ closedBall (0 : X) 1 by simpa [mem_closedBall_zero_iff] using hx)
      rw [ContinuousLinearMap.mem_supportingHalfspace_iff, map_neg] at h; linarith), hB hx⟩
  have hln_le : ‖l‖ ≤ c := opNorm_le_of_closedBall_abs_le
    (by simpa using hl_abs 0 (Metric.mem_closedBall_self zero_le_one)) hl_abs
  refine ⟨(norm_pos_iff.mpr hl_ne).trans_le hln_le, le_antisymm hln_le ?_⟩
  exact hx₀.symm.le.trans <| (Real.le_norm_self _).trans <| (l.le_opNorm x₀).trans <| by
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx₀B) (norm_nonneg l)

end Helpers

section DualHelpers
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private noncomputable def strongDualEquivDual : StrongDual ℝ X ≃ₗ[ℝ] Module.Dual ℝ X :=
  { toFun := ContinuousLinearMap.toLinearMap, invFun := LinearMap.toContinuousLinearMap,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma finrank_strongDual :
    Module.finrank ℝ (StrongDual ℝ X) = Module.finrank ℝ X := by
  rw [(strongDualEquivDual X).finrank_eq, Subspace.dual_finrank_eq]

private lemma finiteDim_strongDual : FiniteDimensional ℝ (StrongDual ℝ X) :=
  (strongDualEquivDual X).symm.finiteDimensional

private noncomputable def evalDoubleDualEquiv : X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
  let inc : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
  have : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ X)) := finiteDim_strongDual _
  { LinearEquiv.ofBijective inc.toLinearMap
      ⟨inc.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_strongDual, finrank_strongDual])).mp inc.injective⟩ with
    norm_map' := inc.norm_map }
end DualHelpers

section HelpersFD
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private lemma nontrivial_strongDual [Nontrivial X] : Nontrivial (StrongDual ℝ X) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_strongDual]; exact Module.finrank_pos)

private lemma evalDoubleDualEquiv_apply (x : X) (f : StrongDual ℝ X) :
    evalDoubleDualEquiv X x f = f x := rfl

private lemma exists_dual_ne_zero_vanish_on {W : Submodule ℝ X} (hW : W ≠ ⊤) :
    ∃ g : StrongDual ℝ X, g ≠ 0 ∧ ∀ x ∈ W, g x = 0 := by
  have hlt := Submodule.finrank_lt hW
  have hann : 0 < Module.finrank ℝ W.dualAnnihilator := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq W; omega
  have hne : W.dualAnnihilator ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hann; omega
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨φ.toContinuousLinearMap, fun h0 ↦ hφ_ne (LinearMap.ext fun x ↦
    congrArg (fun l : StrongDual ℝ X ↦ l x) h0), fun x hx ↦
    (Submodule.mem_dualAnnihilator φ).mp hφ_mem x hx⟩

private lemma exists_basis_in_spanning_set {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hspan : Submodule.span ℝ S = ⊤) :
    ∃ v : Fin (Module.finrank ℝ V) → V, LinearIndependent ℝ v ∧ ∀ i, v i ∈ S := by
  obtain ⟨t, htS, htspan, htli⟩ := exists_linearIndependent ℝ S
  have htop : Submodule.span ℝ (Set.range (Subtype.val : t → V)) = ⊤ := by
    simpa [Subtype.range_coe] using htspan.trans hspan
  let b : Module.Basis t ℝ V := Module.Basis.mk htli htop.ge
  have : Finite t := Module.Finite.finite_basis b; let : Fintype t := Fintype.ofFinite t
  let e : Fin (Module.finrank ℝ V) ≃ t :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm
  exact ⟨fun i ↦ (e i).val, htli.comp e e.injective, fun i ↦ htS (e i).property⟩

private lemma eq_of_agree_on_linearIndependent {n : ℕ} {v : Fin n → X}
    (hv : LinearIndependent ℝ v) (hn : n = Module.finrank ℝ X) {f g : StrongDual ℝ X}
    (h : ∀ i, f (v i) = g (v i)) : f = g := by
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hv, Fintype.card_fin, hn]
  ext x; exact Submodule.span_induction (p := fun y _ ↦ f y = g y)
    (by rintro _ ⟨i, rfl⟩; exact h i) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    (fun r _ _ h₁ ↦ by simp [map_smul, h₁]) (htop ▸ Submodule.mem_top)

private lemma mem_extremePoints_dual_of_linearIndependent {n : ℕ} {f : StrongDual ℝ X}
    (hfn : ‖f‖ = 1) {v : Fin n → X} (hv : LinearIndependent ℝ v) (hn : n = Module.finrank ℝ X)
    (hv_face : ∀ i, v i ∈ f.normExposedFace) :
    f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨by simp [hfn], fun g₁ hg₁ g₂ hg₂ hopen ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  refine eq_of_agree_on_linearIndependent hv hn fun i ↦ ?_
  have hvi := StrongDual.mem_normExposedFace_iff.mp (hv_face i)
  have hB : v i ∈ closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hvi.1
  have h1 := (abs_le.mp (norm_le_one_dual_iff.mp (mem_closedBall_zero_iff.mp hg₁) _ hB)).2
  have h2 := (abs_le.mp (norm_le_one_dual_iff.mp (mem_closedBall_zero_iff.mp hg₂) _ hB)).2
  rw [(eq_one_of_convex_combo_eq_one ha hb hab h1 h2
    (by simpa [hvi.2] using congrArg (fun l : StrongDual ℝ X ↦ l (v i)) hcomb)).1, hvi.2]
end HelpersFD

/-! ### Polyhedral unit ball TFAE and duality -/

section TFAE
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- In a finite-dimensional polyhedral real Banach space, the closed unit ball equals the convex
hull of its extreme points. -/
theorem IsPolyhedral.convexHull_extremePoints_closedBall (hX : IsPolyhedral X) :
    convexHull ℝ ((Metric.closedBall (0 : X) 1).extremePoints ℝ) = Metric.closedBall (0 : X) 1 := by
  have hcl :=
    closure_convexHull_extremePoints (isCompact_closedBall (0 : X) 1) (convex_closedBall _ _)
  rwa [((isPolyhedral_iff.mp hX).isClosed_convexHull ℝ).closure_eq] at hcl

/-- The closed unit ball of a finite-dimensional polyhedral real Banach space is a polytope. -/
theorem IsPolyhedral.isPolytope_closedBall (hX : IsPolyhedral X) :
    Convex.IsPolytope (Metric.closedBall (0 : X) 1) :=
  ⟨(isPolyhedral_iff.mp hX).toFinset, by
    rw [Set.Finite.coe_toFinset, hX.convexHull_extremePoints_closedBall]⟩

/-- The closed unit ball of a finite-dimensional polyhedral real Banach space is a compact convex
polyhedron. -/
theorem IsPolyhedral.isCompactPolyhedron_closedBall (hX : IsPolyhedral X) :
    Convex.IsCompactPolyhedron (Metric.closedBall (0 : X) 1) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, hX.isPolytope_closedBall⟩

/-- The strong dual of a finite-dimensional polyhedral real Banach space is polyhedral. -/
theorem IsPolyhedral.dual (hX : IsPolyhedral X) : IsPolyhedral (StrongDual ℝ X) := by
  classical
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
  obtain ⟨S, hS⟩ := hX.isPolytope_closedBall; let e := S.equivFin
  let l : Fin (2 * S.card) → StrongDual ℝ (StrongDual ℝ X) := fun k ↦
    if h : k.val < S.card then NormedSpace.inclusionInDoubleDual ℝ X (e.symm ⟨k.val, h⟩).val
    else -(NormedSpace.inclusionInDoubleDual ℝ X (e.symm ⟨k.val - S.card, by omega⟩).val)
  have hball : closedBall (0 : StrongDual ℝ X) 1 = ⋂ k, (l k).supportingHalfspace 1 := by
    ext f; rw [mem_closedBall_zero_iff, norm_le_one_dual_iff_of_convexHull hS.symm, mem_iInter]
    simp only [ContinuousLinearMap.mem_supportingHalfspace_iff]
    refine ⟨fun h k ↦ ?_, fun h s hs ↦ ?_⟩
    · by_cases hk : k.val < S.card
      · simpa [l, hk, inclusionInDoubleDual] using (h _ (e.symm ⟨k.val, hk⟩).property).1
      · simpa [l, hk, inclusionInDoubleDual] using (h _ (e.symm ⟨k.val -
          S.card, by omega⟩).property).2
    · let i := e ⟨s, hs⟩
      have h1 := h ⟨i.val, by omega⟩; have h2 := h ⟨i.val + S.card, by omega⟩
      have he1 : (e.symm i).val = s := congrArg Subtype.val (e.symm_apply_apply ⟨s, hs⟩)
      have he2 : (e.symm ⟨i.val + S.card - S.card, by omega⟩).val = s := by
        simpa [Nat.add_sub_cancel] using he1
      simp only [l, i.isLt, ↓reduceDIte, not_lt.mpr (Nat.le_add_left S.card i.val), neg_apply,
        inclusionInDoubleDual] at h1 h2
      exact ⟨by rwa [show (e.symm ⟨i.val, i.isLt⟩).val = s from he1] at h1, by rwa [he2] at h2⟩
  exact isPolyhedral_iff.mpr (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (Convex.isCompactPolyhedron_iff_exists_halfspace.mpr
      ⟨⟨0, mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
        2 * S.card, l, fun _ ↦ 1, hball⟩)).2.extremePoints_finite

/-- Four-way equivalence characterizing finite-dimensional polyhedral real Banach spaces. -/
theorem isPolyhedral_tfae :
    [ IsPolyhedral X,
      Convex.IsPolytope (Metric.closedBall (0 : X) 1),
      Convex.IsCompactPolyhedron (Metric.closedBall (0 : X) 1),
      IsPolyhedral (StrongDual ℝ X) ].TFAE := by
  tfae_have 1 → 2 := IsPolyhedral.isPolytope_closedBall
  tfae_have 2 → 3 := fun h ↦ Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, h⟩
  tfae_have 3 → 1 := fun h ↦ isPolyhedral_iff.mpr
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp h).2.extremePoints_finite
  tfae_have 1 → 4 := IsPolyhedral.dual
  tfae_have 4 → 1 := fun hdual ↦ by
    have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
    exact (LinearIsometryEquiv.isPolyhedral_iff (evalDoubleDualEquiv X)).mpr hdual.dual
  tfae_finish
end TFAE

/-! ### Facet linear independence, dual extreme-point bijection, and antipodal pairing -/

/-- In any nontrivial polyhedral real normed space, the closed unit ball has an even number of
extreme points (antipodal pairing `v ↦ -v`). -/
theorem even_natCard_extremePoints_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] (hX : IsPolyhedral X) :
    Even (Nat.card ((Metric.closedBall (0 : X) 1).extremePoints ℝ)) := by
  classical
  have hfin := isPolyhedral_iff.mp hX
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  refine even_finset_card_of_involution hfin.toFinset.card hfin.toFinset (-·) rfl
    (fun x hx ↦ hfin.mem_toFinset.mpr
      (neg_mem_extremePoints_closedBall_iff.mpr (hfin.mem_toFinset.mp hx)))
    (fun x _ ↦ neg_neg x) (fun x hx heq ↦ ?_)
  have hxn : ‖x‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere (hfin.mem_toFinset.mp hx))
  have hx0 : x = 0 := (smul_eq_zero.mp (show (2 : ℝ) • x = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm)).resolve_left (by norm_num)
  simp [hx0] at hxn

section FacetDuality
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Every facet of the closed unit ball of a finite-dimensional polyhedral Banach space contains
`Module.finrank ℝ X` linearly independent extreme points of the closed unit ball. -/
theorem exists_linearIndependent_extremePoints_of_isFacet (hX : IsPolyhedral X)
    {F : Set X} (hF : Convex.IsFacet (Metric.closedBall (0 : X) 1) F) :
    ∃ v : Fin (Module.finrank ℝ X) → X, LinearIndependent ℝ v ∧
      ∀ i, v i ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ ∧ v i ∈ F := by
  let S : Set X := (Metric.closedBall (0 : X) 1).extremePoints ℝ ∩ F
  have hFsub : F ⊆ Submodule.span ℝ S := by
    rw [Convex.IsFace.eq_convexHull_extremePoints hX.isPolytope_closedBall hF.1]
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ S).convex
  have hvspan_le : vectorSpan ℝ F ≤ Submodule.span ℝ S := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (hFsub ha) (hFsub hb)
  rcases ((hX.isCompactPolyhedron_closedBall.isFace_tfae hF.2.1).out 1 3).mp hF.1 with
      hEq | ⟨l, c, hl_ne, hBsub, hFeq⟩
  · exact absurd hEq hF.2.2.1
  obtain ⟨x₀, hx₀F⟩ := hF.2.1
  have hl_eq : ∀ y ∈ F, l y = c := fun y hy ↦ by
    rw [hFeq, ContinuousLinearMap.frontier_supportingHalfspace hl_ne] at hy; exact hy.2
  have hc_pos :=
    (supportingHalfspace_closedBall_norm_eq hl_ne hBsub (hF.1.subset hx₀F) (hl_eq x₀ hx₀F)).1
  have hx₀_not : x₀ ∉ vectorSpan ℝ F := fun hx₀v ↦ by
    have hker : vectorSpan ℝ F ≤ LinearMap.ker l.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      change l (a - b) = 0; rw [map_sub, hl_eq a ha, hl_eq b hb, sub_self]
    linarith [hl_eq x₀ hx₀F, show l x₀ = 0 from hker hx₀v]
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hvspan_le fun h ↦ hx₀_not (h ▸ hFsub hx₀F))
  have hle : Module.finrank ℝ (Submodule.span ℝ S) ≤ Module.finrank ℝ X := Submodule.finrank_le _
  have hadd := hF.2.2.2
  rw [Convex.affineDim_closedBall_eq_finrank (0 : X) zero_lt_one, Convex.affineDim_def] at hadd
  exact exists_basis_in_spanning_set (Submodule.eq_top_of_finrank_eq (by omega) :
    Submodule.span ℝ S = ⊤)

/-- A proper face of the closed unit ball containing `Module.finrank ℝ X` linearly independent
points is a facet. -/
theorem isFacet_closedBall_of_linearIndependent [Nontrivial X] {F : Set X}
    (hF : Convex.IsFace (Metric.closedBall (0 : X) 1) F)
    (hFP : F ≠ Metric.closedBall (0 : X) 1)
    {v : Fin (Module.finrank ℝ X) → X} (hv : LinearIndependent ℝ v) (hvF : ∀ i, v i ∈ F) :
    Convex.IsFacet (Metric.closedBall (0 : X) 1) F := by
  let i₀ : Fin (Module.finrank ℝ X) := ⟨0, Module.finrank_pos⟩
  have hFne : F.Nonempty := ⟨v i₀, hvF i₀⟩
  obtain ⟨l, hl⟩ := hF hFne
  have hl_ne : l ≠ 0 := by rintro rfl; exact hFP (by rw [hl]; ext; simp)
  have hker : vectorSpan ℝ F ≤ LinearMap.ker l.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hl] at ha hb; change l (a - b) = 0
    rw [map_sub]; exact sub_eq_zero.mpr (le_antisymm (hb.2 a ha.1) (ha.2 b hb.1))
  have hle : Convex.affineDim F + 1 ≤ Module.finrank ℝ X := by
    have := Submodule.finrank_mono hker
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := l.toLinearMap) fun h0 ↦
      hl_ne (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
    rw [Convex.affineDim_def]; omega
  have htop_le : (⊤ : Submodule ℝ X) ≤ (ℝ ∙ v i₀) ⊔ vectorSpan ℝ F := by
    rw [← Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv, Fintype.card_fin]),
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩; rw [show v i = v i₀ + (v i - v i₀) by abel]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (vsub_mem_vectorSpan ℝ (hvF i) (hvF i₀))
  have hge : Module.finrank ℝ X ≤ 1 + Convex.affineDim F := by
    have h1 : Module.finrank ℝ X ≤
        Module.finrank ℝ ((ℝ ∙ v i₀) ⊔ vectorSpan ℝ F : Submodule ℝ X) := by
      simpa [finrank_top] using Submodule.finrank_mono htop_le
    have := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ v i₀) (vectorSpan ℝ F)
    have h3 : Module.finrank ℝ (ℝ ∙ v i₀) ≤ 1 := by
      by_cases h0 : v i₀ = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
      · rw [finrank_span_singleton h0]
    rw [Convex.affineDim_def]; omega
  refine ⟨hF, hFne, hFP, ?_⟩
  rw [Convex.affineDim_closedBall_eq_finrank (0 : X) zero_lt_one]; omega

/-- For a unit functional `f` on a nontrivial finite-dimensional polyhedral Banach space,
`f.normExposedFace` is a facet of the closed unit ball if and only if `f` is an extreme point of
the dual closed unit ball. -/
theorem normExposedFace_isFacet_iff_mem_extremePoints_dual [Nontrivial X] (hX : IsPolyhedral X)
    {f : StrongDual ℝ X} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) :
    Convex.IsFacet (Metric.closedBall (0 : X) 1) f.normExposedFace ↔
      f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
  classical
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  refine ⟨fun hFac ↦ by
      obtain ⟨v, hv_li, hv_mem⟩ := exists_linearIndependent_extremePoints_of_isFacet hX hFac
      exact mem_extremePoints_dual_of_linearIndependent hfn hv_li rfl fun i ↦ (hv_mem i).2,
    fun hf_ext ↦ ?_⟩
  have hne_ball : f.normExposedFace ≠ closedBall (0 : X) 1 := fun heq ↦ by
    have := (StrongDual.mem_normExposedFace_iff.mp (heq ▸ mem_closedBall_self zero_le_one)).2
    simp at this
  have hspan : Submodule.span ℝ f.normExposedFace = ⊤ := by
    by_contra hntop
    obtain ⟨g, hg_ne, hg_zero⟩ := exists_dual_ne_zero_vanish_on hntop
    have hfin := isPolyhedral_iff.mp hX
    let W := hfin.toFinset.filter (fun v ↦ |f v| < 1)
    let M : ℝ := 1 + ∑ v ∈ W, |g v| / (1 - |f v|)
    have hnn : ∀ v ∈ W, 0 ≤ |g v| / (1 - |f v|) := fun v hv ↦
      div_nonneg (abs_nonneg _) (sub_pos.mpr (Finset.mem_filter.mp hv).2).le
    have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hnn)
    let ε : ℝ := M⁻¹; have hε : 0 < ε := inv_pos.mpr hM
    have hpm : ∀ s : ℝ, |s| = 1 →
        f + (s * ε) • g ∈ closedBall (0 : StrongDual ℝ X) 1 := fun s hs ↦ by
      rw [mem_closedBall_zero_iff,
        norm_le_one_dual_iff_of_convexHull hX.convexHull_extremePoints_closedBall.symm]
      intro v hv
      have hvB : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (extremePoints_subset hv)
      have hfv : |f v| ≤ 1 := norm_le_one_dual_iff.mp hfn.le v (mem_closedBall_zero_iff.mpr hvB)
      have hbd : |(f + (s * ε) • g) v| ≤ 1 := by
        by_cases hlt : |f v| < 1
        · have hsle : |g v| / (1 - |f v|) ≤ M := by
            have := Finset.single_le_sum hnn (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hv, hlt⟩)
            dsimp [M]; linarith
          have hεg : ε * |g v| ≤ 1 - |f v| := by
            rw [inv_mul_le_iff₀ hM]; rw [div_le_iff₀ (sub_pos.mpr hlt)] at hsle; linarith
          exact (abs_add_le (f v) ((s * ε) * g v)).trans <| by
            rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε]; linarith
        · have hfeq : |f v| = 1 := le_antisymm hfv (not_lt.mp hlt)
          have hgv : g v = 0 := by
            rcases (abs_eq zero_le_one).mp hfeq with h1 | hm1
            · exact hg_zero v (Submodule.subset_span
                (StrongDual.mem_normExposedFace_iff.mpr ⟨hvB, h1⟩))
            · simpa [map_neg] using hg_zero (-v) (Submodule.subset_span
                (StrongDual.mem_normExposedFace_iff.mpr ⟨by simpa using hvB, by simp [hm1]⟩))
          simp [hgv, hfeq]
      have hle := abs_le.mp hbd; exact ⟨hle.2, by linarith⟩
    have heq : f + ε • g = f := (mem_extremePoints_iff_left.mp hf_ext).2
      (f + ε • g) (by simpa using hpm 1 (by norm_num))
      (f - ε • g) (by simpa [sub_eq_add_neg, neg_smul] using hpm (-1) (by norm_num))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    exact hg_ne ((smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hε.ne')
  obtain ⟨v, hv_li, hvF⟩ := exists_basis_in_spanning_set hspan
  exact isFacet_closedBall_of_linearIndependent (StrongDual.normExposedFace_isFace hfn)
    hne_ball hv_li hvF

/-- Every facet of the closed unit ball of a nontrivial finite-dimensional polyhedral Banach space
is the norm-exposed face of a unique extreme point of the dual closed unit ball. -/
theorem existsUnique_dual_of_isFacet [Nontrivial X] (hX : IsPolyhedral X)
    {F : Set X} (hF : Convex.IsFacet (Metric.closedBall (0 : X) 1) F) :
    ∃! f : StrongDual ℝ X,
      f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ∧ f.normExposedFace = F := by
  rcases ((hX.isCompactPolyhedron_closedBall.isFace_tfae hF.2.1).out 1 3).mp hF.1 with
      hEq | ⟨l, c, hl_ne, hBsub, hFeq⟩
  · exact absurd hEq hF.2.2.1
  obtain ⟨x₀, hx₀F⟩ := hF.2.1
  have hx₀_eq : l x₀ = c := by
    rw [hFeq, ContinuousLinearMap.frontier_supportingHalfspace hl_ne] at hx₀F; exact hx₀F.2
  obtain ⟨hc_pos, hlnorm⟩ :=
    supportingHalfspace_closedBall_norm_eq hl_ne hBsub (hF.1.subset hx₀F) hx₀_eq
  let f : StrongDual ℝ X := c⁻¹ • l
  have hfn : ‖f‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), hlnorm,
      inv_mul_cancel₀ hc_pos.ne']
  have hf_face : f.normExposedFace = F := by
    rw [hFeq, ContinuousLinearMap.frontier_supportingHalfspace hl_ne]
    ext x; simp only [StrongDual.mem_normExposedFace_iff, mem_inter_iff, mem_closedBall_zero_iff,
      mem_ofPred_eq, f, smul_apply, smul_eq_mul]
    exact and_congr_right fun _ ↦ (inv_mul_eq_one₀ hc_pos.ne').trans eq_comm
  have hf_ext := (normExposedFace_isFacet_iff_mem_extremePoints_dual hX
    (mem_sphere_zero_iff_norm.mpr hfn)).mp (hf_face.symm ▸ hF)
  refine ⟨f, ⟨hf_ext, hf_face⟩, fun g ⟨_, hg_face⟩ ↦ ?_⟩
  obtain ⟨v, hv_li, hv_mem⟩ := exists_linearIndependent_extremePoints_of_isFacet hX hF
  exact eq_of_agree_on_linearIndependent hv_li rfl fun i ↦ by
    rw [(StrongDual.mem_normExposedFace_iff.mp (hg_face ▸ (hv_mem i).2)).2,
      (StrongDual.mem_normExposedFace_iff.mp (hf_face ▸ (hv_mem i).2)).2]

/-- Canonical bijection between extreme points of the dual closed unit ball and facets of the
primal closed unit ball in a nontrivial finite-dimensional polyhedral Banach space. -/
noncomputable def IsPolyhedral.normExposedFaceEquivFacet [Nontrivial X] (hX : IsPolyhedral X) :
    ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) ≃
      {F : Set X // Convex.IsFacet (Metric.closedBall (0 : X) 1) F} := by
  have : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual
  refine Equiv.ofBijective
    (fun f ↦ ⟨f.val.normExposedFace, (normExposedFace_isFacet_iff_mem_extremePoints_dual hX
      (extremePoints_closedBall_subset_sphere f.property)).mpr f.property⟩) ⟨?_, ?_⟩
  · intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
    obtain ⟨_, _, huniq⟩ := existsUnique_dual_of_isFacet hX
      ((normExposedFace_isFacet_iff_mem_extremePoints_dual hX
        (extremePoints_closedBall_subset_sphere hf₁)).mpr hf₁)
    exact Subtype.ext
      ((huniq f₁ ⟨hf₁, rfl⟩).trans (huniq f₂ ⟨hf₂, (Subtype.ext_iff.mp hEq).symm⟩).symm)
  · rintro ⟨F, hF⟩
    obtain ⟨f, ⟨hf_ext, hf_eq⟩, _⟩ := existsUnique_dual_of_isFacet hX hF
    exact ⟨⟨f, hf_ext⟩, Subtype.ext hf_eq⟩

@[simp]
theorem IsPolyhedral.normExposedFaceEquivFacet_apply [Nontrivial X] (hX : IsPolyhedral X)
    (f : (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :
    (hX.normExposedFaceEquivFacet f : Set X) = f.val.normExposedFace := by rfl

/-- The number of facets of the closed unit ball equals the number of extreme points of the dual
closed unit ball. -/
theorem natCard_facets_eq_natCard_extremePoints_dual [Nontrivial X] (hX : IsPolyhedral X) :
    Nat.card {F : Set X // Convex.IsFacet (Metric.closedBall (0 : X) 1) F} =
      Nat.card ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :=
  Nat.card_congr hX.normExposedFaceEquivFacet.symm

/-- In a nontrivial finite-dimensional polyhedral Banach space, the closed unit ball has an even
number of facets. -/
theorem even_natCard_facets_closedBall [Nontrivial X] (hX : IsPolyhedral X) :
    Even (Nat.card {F : Set X // Convex.IsFacet (Metric.closedBall (0 : X) 1) F}) := by
  have : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual
  rw [natCard_facets_eq_natCard_extremePoints_dual hX]
  exact even_natCard_extremePoints_closedBall hX.dual
end FacetDuality

/-! ### Roy–Sain $n$-facet incidence theorem -/

section RoySain
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private lemma eval_mem_extremePoints_bidual
    {v : X} (hv : v ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    evalDoubleDualEquiv X v ∈
      (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ := by
  let e := evalDoubleDualEquiv X
  have himg : e.toLinearEquiv '' Metric.closedBall (0 : X) 1 =
      Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [mem_closedBall_zero_iff, e.norm_map] using hx,
      fun hy ↦ ⟨e.symm y, by simpa [mem_closedBall_zero_iff, e.symm.norm_map] using hy,
        e.apply_symm_apply y⟩⟩
  have hext := image_extremePoints e.toLinearEquiv (Metric.closedBall (0 : X) 1)
  rw [himg] at hext; exact hext ▸ ⟨v, hv, rfl⟩

/-- **Roy–Sain $n$-facet incidence theorem**: every extreme point `v` of the closed unit ball of a
finite-dimensional polyhedral Banach space `X` admits `Module.finrank ℝ X` linearly independent dual
extreme points attaining `1` at `v`. -/
theorem exists_linearIndependent_dual_extremePoints_of_mem_extremePoints (hX : IsPolyhedral X)
    {v : X} (hv : v ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    ∃ f : Fin (Module.finrank ℝ X) → StrongDual ℝ X,
      LinearIndependent ℝ f ∧
      (∀ i, f i ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) ∧
      (∀ i, f i v = 1) := by
  by_cases hnt : Nontrivial X
  · have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
    have : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual
    have : Nontrivial (StrongDual ℝ (StrongDual ℝ X)) := nontrivial_strongDual
    have hev_ext := eval_mem_extremePoints_bidual hv
    obtain ⟨g, hg_li, hg_mem⟩ := exists_linearIndependent_extremePoints_of_isFacet hX.dual
      ((normExposedFace_isFacet_iff_mem_extremePoints_dual hX.dual
        (extremePoints_closedBall_subset_sphere hev_ext)).mpr hev_ext)
    let σ := finCongr (finrank_strongDual X).symm
    exact ⟨g ∘ σ, hg_li.comp σ σ.injective, fun i ↦ (hg_mem (σ i)).1, fun i ↦ by
      simpa [evalDoubleDualEquiv_apply] using
        (StrongDual.mem_normExposedFace_iff.mp (hg_mem (σ i)).2).2⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : Module.finrank ℝ X = 0 := Module.finrank_zero_of_subsingleton
    have : IsEmpty (Fin (Module.finrank ℝ X)) := by rw [h0]; infer_instance
    exact ⟨fun i ↦ Fin.elim0 (h0 ▸ i), linearIndependent_empty_type,
      fun i ↦ Fin.elim0 (h0 ▸ i), fun i ↦ Fin.elim0 (h0 ▸ i)⟩

/-- Every extreme point `v` of the closed unit ball of a finite-dimensional polyhedral Banach
space is the intersection of `Module.finrank ℝ X` pairwise distinct facets of the closed unit
ball. -/
theorem exists_facets_inter_eq_singleton_of_mem_extremePoints (hX : IsPolyhedral X)
    {v : X} (hv : v ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    ∃ F : Fin (Module.finrank ℝ X) → Set X,
      Function.Injective F ∧
      (∀ i, Convex.IsFacet (Metric.closedBall (0 : X) 1) (F i)) ∧
      (⋂ i, F i) = {v} := by
  by_cases hnt : Nontrivial X
  · have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
    have : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual
    obtain ⟨f, hf_li, hf_ext, hf_val⟩ :=
      exists_linearIndependent_dual_extremePoints_of_mem_extremePoints hX hv
    refine ⟨fun i ↦ (f i).normExposedFace, fun i j hij ↦ ?_, fun i ↦
      (normExposedFace_isFacet_iff_mem_extremePoints_dual hX
        (extremePoints_closedBall_subset_sphere (hf_ext i))).mpr (hf_ext i), ?_⟩
    · obtain ⟨_, _, huniq⟩ := existsUnique_dual_of_isFacet hX
        ((normExposedFace_isFacet_iff_mem_extremePoints_dual hX
          (extremePoints_closedBall_subset_sphere (hf_ext i))).mpr (hf_ext i))
      exact hf_li.injective
        ((huniq (f i) ⟨hf_ext i, rfl⟩).trans (huniq (f j) ⟨hf_ext j, hij.symm⟩).symm)
    · ext x; simp only [mem_iInter, StrongDual.mem_normExposedFace_iff, mem_singleton_iff]
      exact ⟨fun hx ↦ (evalDoubleDualEquiv X).injective
        (eq_of_agree_on_linearIndependent hf_li (finrank_strongDual X).symm fun i ↦ by
          simp [evalDoubleDualEquiv_apply, (hx i).2, hf_val i]),
        fun hx i ↦ hx ▸ ⟨mem_closedBall_zero_iff.mp (extremePoints_subset hv), hf_val i⟩⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : Module.finrank ℝ X = 0 := Module.finrank_zero_of_subsingleton
    refine ⟨fun i ↦ Fin.elim0 (h0 ▸ i), fun i ↦ Fin.elim0 (h0 ▸ i),
      fun i ↦ Fin.elim0 (h0 ▸ i), ?_⟩
    ext x; simp only [mem_iInter, mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim x v, fun _ i ↦ Fin.elim0 (h0 ▸ i)⟩
end RoySain

/-! ### Two-dimensional vertex–edge duality -/

section TwoDimDuality
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a two-dimensional real normed space, facets and edges of the closed unit ball coincide. -/
theorem isFacet_iff_isEdge_of_finrank_eq_two (hdim : Module.finrank ℝ X = 2) {F : Set X} :
    Convex.IsFacet (Metric.closedBall (0 : X) 1) F ↔
      Convex.IsEdge (Metric.closedBall (0 : X) 1) F := by
  have hBdim : Convex.affineDim (Metric.closedBall (0 : X) 1) = 2 := by
    rw [Convex.affineDim_closedBall_eq_finrank (0 : X) zero_lt_one, hdim]
  rw [Convex.isFacet_iff_isKFace_sub_one (by omega), hBdim, Convex.isEdge_iff]

variable [FiniteDimensional ℝ X]

/-- In any two-dimensional real normed space, the norm-exposed face of a unit functional contains
at most two extreme points of the closed unit ball. -/
theorem ncard_normExposedFace_inter_extremePoints_le_two (hdim : Module.finrank ℝ X = 2)
    {f : StrongDual ℝ X} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) :
    (f.normExposedFace ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ).ncard ≤ 2 := by
  set S : Set X := f.normExposedFace ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  by_cases hsub : S.Subsingleton
  · rcases hsub.eq_empty_or_singleton with h | ⟨a, h⟩ <;> simp [h]
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
  have hf_ne : f.toLinearMap ≠ 0 := fun h0 ↦ by
    have : f = 0 := ContinuousLinearMap.ext (LinearMap.congr_fun h0); simp [this] at hfn
  have hker_dim : Module.finrank ℝ (LinearMap.ker f.toLinearMap) = 1 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hf_ne; omega
  have hker_span : LinearMap.ker f.toLinearMap = ℝ ∙ (b - a) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hker_dim
      (by change f (b - a) = 0; rw [map_sub, (StrongDual.mem_normExposedFace_iff.mp hb.1).2,
          (StrongDual.mem_normExposedFace_iff.mp ha.1).2, sub_self])
      (sub_ne_zero.mpr hab.symm)
  have hSsub : S ⊆ {a, b} := by
    intro c hc; by_contra hc_not
    have hca : c ≠ a := fun h ↦ hc_not (Or.inl h)
    have hcb : c ≠ b := fun h ↦ hc_not (Or.inr h)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hker_span ▸
      (show c - a ∈ LinearMap.ker f.toLinearMap by
        change f (c - a) = 0; rw [map_sub, (StrongDual.mem_normExposedFace_iff.mp hc.1).2,
          (StrongDual.mem_normExposedFace_iff.mp ha.1).2, sub_self]))
    have hceq : c = a + t • (b - a) := eq_add_of_sub_eq' ht.symm
    rcases lt_or_gt_of_ne (fun h ↦ hca (by simpa [h] using hceq) : t ≠ 0) with htneg | htpos
    · have h1t : 0 < 1 - t := by linarith
      exact hca ((mem_extremePoints_iff_left.mp ha.2).2 c hc.1.1 b hb.1.1
        ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr h1t, mul_pos (by linarith) (inv_pos.mpr h1t),
          by rw [show (1 - t)⁻¹ + (-t) * (1 - t)⁻¹ = (1 - t) * (1 - t)⁻¹ by ring,
            mul_inv_cancel₀ h1t.ne'],
          smul_right_injective X h1t.ne' <| by
            dsimp only; rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul,
              show (1 - t) * ((-t) * (1 - t)⁻¹) = -t by
                rw [mul_left_comm, mul_inv_cancel₀ h1t.ne', mul_one], hceq]; module⟩)
    · rcases lt_or_gt_of_ne (fun h ↦ hcb (by simpa [h] using hceq) : t ≠ 1) with htlt | htgt
      · exact hca.symm ((mem_extremePoints_iff_left.mp hc.2).2 a ha.1.1 b hb.1.1
          ⟨1 - t, t, sub_pos.mpr htlt, htpos, sub_add_cancel 1 t, by rw [hceq]; module⟩)
      · exact hab ((mem_extremePoints_iff_left.mp hb.2).2 a ha.1.1 c hc.1.1
          ⟨(t - 1) * t⁻¹, t⁻¹, mul_pos (by linarith) (inv_pos.mpr htpos), inv_pos.mpr htpos,
            by rw [show (t - 1) * t⁻¹ + t⁻¹ = t * t⁻¹ by ring, mul_inv_cancel₀ htpos.ne'],
            smul_right_injective X htpos.ne' <| by
              dsimp only; rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul,
                show t * ((t - 1) * t⁻¹) = t - 1 by
                  rw [mul_left_comm, mul_inv_cancel₀ htpos.ne', mul_one], hceq]; module⟩)
  exact (Set.ncard_le_ncard hSsub (Set.toFinite _)).trans
    ((Set.ncard_insert_le a {b}).trans (by simp))

/-- In a two-dimensional real normed space, if a unit functional `f` exposes two distinct extreme
points of the closed unit ball, then `f` is an extreme point of the dual closed unit ball. -/
theorem mem_extremePoints_dual_of_ncard_normExposedFace_eq_two (hdim : Module.finrank ℝ X = 2)
    {f : StrongDual ℝ X} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1)
    (hcard : (f.normExposedFace ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ).ncard = 2) :
    f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
  obtain ⟨x₁, x₂, hne, hpair⟩ := Set.ncard_eq_two.mp hcard
  have hx₁ : x₁ ∈ f.normExposedFace := (hpair.symm.subset (Or.inl rfl)).1
  have hx₂ : x₂ ∈ f.normExposedFace := (hpair.symm.subset (Or.inr rfl)).1
  exact mem_extremePoints_dual_of_linearIndependent (mem_sphere_zero_iff_norm.mp hf)
    (linearIndependent_fin2_of_apply_eq_one (StrongDual.mem_normExposedFace_iff.mp hx₁).2
      (StrongDual.mem_normExposedFace_iff.mp hx₂).2 hne) hdim.symm
    fun i ↦ by fin_cases i <;> assumption

/-- In a two-dimensional polyhedral Banach space, the norm-exposed face of every dual extreme
point contains exactly two extreme points of the closed unit ball. -/
theorem ncard_normExposedFace_inter_extremePoints_eq_two_of_mem_extremePoints_dual
    (hdim : Module.finrank ℝ X = 2) (hX : IsPolyhedral X) {f : StrongDual ℝ X}
    (hf : f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :
    (f.normExposedFace ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ).ncard = 2 := by
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hfsph := extremePoints_closedBall_subset_sphere hf
  refine le_antisymm (ncard_normExposedFace_inter_extremePoints_le_two hdim hfsph) ?_
  obtain ⟨v, hv_li, hv_mem⟩ := exists_linearIndependent_extremePoints_of_isFacet hX
    ((normExposedFace_isFacet_iff_mem_extremePoints_dual hX hfsph).mpr hf)
  let i₀ : Fin (Module.finrank ℝ X) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ X) := ⟨1, by omega⟩
  have hne : v i₀ ≠ v i₁ := fun h ↦ by have := hv_li.injective h; simp [i₀, i₁] at this
  have hsub : {v i₀, v i₁} ⊆ f.normExposedFace ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    rintro x (rfl | rfl) <;> exact ⟨(hv_mem _).2, (hv_mem _).1⟩
  exact (Set.ncard_pair hne).symm.trans_le
    (Set.ncard_le_ncard hsub ((isPolyhedral_iff.mp hX).subset inter_subset_right))

/-- Characterization of dual extreme points in a two-dimensional polyhedral Banach space. -/
theorem mem_extremePoints_dual_iff_ncard_normExposedFace_eq_two
    (hdim : Module.finrank ℝ X = 2) (hX : IsPolyhedral X)
    {f : StrongDual ℝ X} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1) :
    f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ↔
      (f.normExposedFace ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ).ncard = 2 :=
  ⟨ncard_normExposedFace_inter_extremePoints_eq_two_of_mem_extremePoints_dual hdim hX,
   mem_extremePoints_dual_of_ncard_normExposedFace_eq_two hdim hf⟩

/-- In a two-dimensional polyhedral Banach space, for every extreme point `v` of the closed unit
ball, there exist two distinct dual extreme points `f₁, f₂` attaining `1` at `v` such that every
supporting unit functional at `v` lies in `segment ℝ f₁ f₂`, and `{f₁, f₂}` are the only dual
extreme points attaining `1` at `v`. -/
theorem exists_two_dual_extremePoints_of_mem_extremePoints_of_finrank_eq_two
    (hdim : Module.finrank ℝ X = 2) (hX : IsPolyhedral X)
    {v : X} (hv : v ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    ∃ f₁ f₂ : StrongDual ℝ X,
      f₁ ≠ f₂ ∧
      f₁ ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ∧
      f₂ ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ∧
      f₁ v = 1 ∧ f₂ v = 1 ∧
      (∀ g : StrongDual ℝ X, ‖g‖ = 1 → g v = 1 → g ∈ segment ℝ f₁ f₂) ∧
      {g ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ | g v = 1} = {f₁, f₂} := by
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
  have hdimD : Module.finrank ℝ (StrongDual ℝ X) = 2 := by rw [finrank_strongDual, hdim]
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual
  have : Nontrivial (StrongDual ℝ (StrongDual ℝ X)) := nontrivial_strongDual
  let Φ := evalDoubleDualEquiv X v; have hΦ_ext := eval_mem_extremePoints_bidual hv
  obtain ⟨f₁, f₂, hne, hpair⟩ := Set.ncard_eq_two.mp
    (ncard_normExposedFace_inter_extremePoints_eq_two_of_mem_extremePoints_dual hdimD hX.dual
      hΦ_ext)
  have hEq : {g ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ | g v = 1} =
      Φ.normExposedFace ∩ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
    ext g; simp only [mem_ofPred_eq, mem_inter_iff, StrongDual.mem_normExposedFace_iff, Φ,
      evalDoubleDualEquiv_apply]
    exact ⟨fun ⟨hg, hgv⟩ ↦ ⟨⟨mem_closedBall_zero_iff.mp (extremePoints_subset hg), hgv⟩, hg⟩,
      fun ⟨⟨_, hgv⟩, hg⟩ ↦ ⟨hg, hgv⟩⟩
  have hf₁ := hpair.symm.subset (Or.inl rfl); have hf₂ := hpair.symm.subset (Or.inr rfl)
  have hΦ_hull : Φ.normExposedFace = segment ℝ f₁ f₂ := by
    rw [← convexHull_pair, ← hpair, Set.inter_comm]
    exact Convex.IsFace.eq_convexHull_extremePoints hX.dual.isPolytope_closedBall
      (StrongDual.normExposedFace_isFace
        (mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hΦ_ext)))
  exact ⟨f₁, f₂, hne, hf₁.2, hf₂.2, (StrongDual.mem_normExposedFace_iff.mp hf₁.1).2,
    (StrongDual.mem_normExposedFace_iff.mp hf₂.1).2,
    fun g hgn hgv ↦ hΦ_hull ▸ StrongDual.mem_normExposedFace_iff.mpr ⟨hgn.le, hgv⟩,
    hEq.trans hpair⟩

private lemma coe_filter_extremePoints {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {hfin : ((Metric.closedBall (0 : Y) 1).extremePoints ℝ).Finite}
    (g : StrongDual ℝ Y) (p : Y → Prop) [DecidablePred p] (hp : ∀ y, p y ↔ g y = 1) :
    ((hfin.toFinset.filter p : Finset Y) : Set Y) =
      g.normExposedFace ∩ (Metric.closedBall (0 : Y) 1).extremePoints ℝ := by
  ext y; simp only [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset, hp,
    mem_inter_iff, StrongDual.mem_normExposedFace_iff]
  exact ⟨fun ⟨hy, hgy⟩ ↦ ⟨⟨mem_closedBall_zero_iff.mp (extremePoints_subset hy), hgy⟩, hy⟩,
    fun ⟨⟨_, hgy⟩, hy⟩ ↦ ⟨hy, hgy⟩⟩

/-- In a two-dimensional polyhedral Banach space, the closed unit ball has the same number of
extreme points as facets (and edges), proved by double counting vertex–facet incidences. -/
theorem natCard_extremePoints_eq_natCard_facets_of_finrank_eq_two
    (hdim : Module.finrank ℝ X = 2) (hX : IsPolyhedral X) :
    Nat.card ((Metric.closedBall (0 : X) 1).extremePoints ℝ) =
      Nat.card {F : Set X // Convex.IsFacet (Metric.closedBall (0 : X) 1) F} := by
  classical
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
  have hdimD : Module.finrank ℝ (StrongDual ℝ X) = 2 := by rw [finrank_strongDual, hdim]
  have hfinX := isPolyhedral_iff.mp hX; have hfinD := isPolyhedral_iff.mp hX.dual
  rw [natCard_facets_eq_natCard_extremePoints_dual hX, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ hfinX, Set.ncard_eq_toFinset_card _ hfinD]
  let V : Finset X := hfinX.toFinset; let E : Finset (StrongDual ℝ X) := hfinD.toFinset
  have hsum_v : ∑ v ∈ V, ∑ f ∈ E, (if f v = 1 then (1 : ℕ) else 0) = 2 * V.card := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun v hv ↦ by
        rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset,
          coe_filter_extremePoints (evalDoubleDualEquiv X v) (fun f ↦ f v = 1) fun _ ↦ Iff.rfl]
        exact ncard_normExposedFace_inter_extremePoints_eq_two_of_mem_extremePoints_dual
          hdimD hX.dual (eval_mem_extremePoints_bidual (hfinX.mem_toFinset.mp hv)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_f : ∑ f ∈ E, ∑ v ∈ V, (if f v = 1 then (1 : ℕ) else 0) = 2 * E.card := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun f hf ↦ by
        rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset,
          coe_filter_extremePoints f (fun v ↦ f v = 1) fun _ ↦ Iff.rfl]
        exact ncard_normExposedFace_inter_extremePoints_eq_two_of_mem_extremePoints_dual
          hdim hX (hfinD.mem_toFinset.mp hf),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have heq : 2 * V.card = 2 * E.card := by rw [← hsum_v, Finset.sum_comm, hsum_f]
  dsimp [V, E] at heq; omega
end TwoDimDuality

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma norm_ones_fin_two : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num)
    (by have := norm_le_pi_norm (fun _ : Fin 2 ↦ (1 : ℝ)) (0 : Fin 2); rwa [norm_one] at this)

/-- Positive witness on `(Fin 2 → ℝ, ‖·‖_∞)`: the closed unit ball has `4` extreme points. -/
theorem natCard_extremePoints_closedBall_fin_two :
    Nat.card ((Metric.closedBall (0 : Fin 2 → ℝ) 1).extremePoints ℝ) = 4 := by
  let e : (Fin 2 → Bool) ≃ ((Metric.closedBall (0 : Fin 2 → ℝ) 1).extremePoints ℝ) :=
    { toFun := fun b ↦ ⟨fun i ↦ if b i then (1 : ℝ) else -1,
        mem_extremePoints_closedBall_pi_iff.mpr fun i ↦ by cases b i <;> simp⟩
      invFun := fun x i ↦ decide (0 ≤ x.val i)
      left_inv := fun b ↦ funext fun i ↦ by cases h : b i <;> simp [h]
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun i ↦ by
        have hi : |x i| = 1 := by
          simpa [Real.norm_eq_abs] using mem_extremePoints_closedBall_pi_iff.mp hx i
        rcases (abs_eq zero_le_one).mp hi with h | h <;> simp [h] }
  rw [← Nat.card_congr e]; simp

/-- Positive witness on `(Fin 2 → ℝ, ‖·‖_∞)`: the closed unit ball has `4` facets (`4` edges). -/
theorem natCard_facets_closedBall_fin_two :
    Nat.card {F : Set (Fin 2 → ℝ) //
      Convex.IsFacet (Metric.closedBall (0 : Fin 2 → ℝ) 1) F} = 4 := by
  rw [← natCard_extremePoints_eq_natCard_facets_of_finrank_eq_two (by simp) isPolyhedral_pi_real,
    natCard_extremePoints_closedBall_fin_two]

private lemma norm_proj_zero_fin_two :
    ‖(ContinuousLinearMap.proj (0 : Fin 2) : StrongDual ℝ (Fin 2 → ℝ))‖ = 1 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [one_mul] using norm_le_pi_norm x (0 : Fin 2)) <| by
    simpa [norm_ones_fin_two] using
      (ContinuousLinearMap.proj (0 : Fin 2) : StrongDual ℝ (Fin 2 → ℝ)).le_opNorm (fun _ ↦ 1)

/-- Explicit witness: `proj 0` exposes `{x | x 0 = 1 ∧ |x 1| ≤ 1}` of `[-1, 1]²`. -/
theorem normExposedFace_proj_zero_fin_two :
    StrongDual.normExposedFace
        (ContinuousLinearMap.proj (0 : Fin 2) : StrongDual ℝ (Fin 2 → ℝ)) =
      {x : Fin 2 → ℝ | x 0 = 1 ∧ |x 1| ≤ 1} := by
  ext x
  simp only [StrongDual.mem_normExposedFace_iff, ContinuousLinearMap.proj_apply,
    pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, Fin.forall_fin_two, mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, h1⟩, h0⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨by simp [h0], h1⟩, h0⟩⟩

/-- Positive witness: `proj 0` is an extreme point of the dual unit ball of `Fin 2 → ℝ`, and its
norm-exposed face is both a facet and an edge of `[-1, 1]²`. -/
theorem proj_zero_mem_extremePoints_dual_fin_two :
    let e₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
    e₀ ∈ (Metric.closedBall (0 : StrongDual ℝ (Fin 2 → ℝ)) 1).extremePoints ℝ ∧
      Convex.IsFacet (Metric.closedBall (0 : Fin 2 → ℝ) 1) e₀.normExposedFace ∧
      Convex.IsEdge (Metric.closedBall (0 : Fin 2 → ℝ) 1) e₀.normExposedFace := by
  let e₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
  have he₀ := mem_sphere_zero_iff_norm.mpr norm_proj_zero_fin_two
  have hset : e₀.normExposedFace ∩ (Metric.closedBall (0 : Fin 2 → ℝ) 1).extremePoints ℝ =
      {![1, 1], ![1, -1]} := by
    ext x
    rw [mem_inter_iff, normExposedFace_proj_zero_fin_two, mem_extremePoints_closedBall_pi_iff]
    simp only [mem_ofPred_eq, Fin.forall_fin_two, Real.norm_eq_abs, mem_insert_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨⟨hx0, _⟩, ⟨_, hx1⟩⟩ ↦ (abs_eq zero_le_one).mp hx1 |>.imp
        (fun h1 ↦ by ext i; fin_cases i <;> simp [hx0, h1])
        (fun hm1 ↦ by ext i; fin_cases i <;> simp [hx0, hm1]),
      by rintro (rfl | rfl) <;> norm_num⟩
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hext := mem_extremePoints_dual_of_ncard_normExposedFace_eq_two hdim he₀
    (by rw [hset, Set.ncard_pair fun h ↦ by have := congrFun h 1; norm_num at this])
  have hfac :=
    (normExposedFace_isFacet_iff_mem_extremePoints_dual isPolyhedral_pi_real he₀).mpr hext
  exact ⟨hext, hfac, (isFacet_iff_isEdge_of_finrank_eq_two hdim).mp hfac⟩

/-- Negative witness on `Fin 2 → ℝ`: `(1/2) • proj 0 + (1/2) • proj 1` exposes only the singleton
vertex `{(1, 1)}`, so its norm-exposed face is not a facet and it is not a dual extreme point. -/
theorem not_isFacet_normExposedFace_avg_fin_two :
    let e₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
    let e₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 1
    let g : StrongDual ℝ (Fin 2 → ℝ) := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
    ‖g‖ = 1 ∧ g.normExposedFace = {fun _ ↦ 1} ∧
      ¬ Convex.IsFacet (Metric.closedBall (0 : Fin 2 → ℝ) 1) g.normExposedFace ∧
      g ∉ (Metric.closedBall (0 : StrongDual ℝ (Fin 2 → ℝ)) 1).extremePoints ℝ := by
  let e₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
  let e₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 1
  let g : StrongDual ℝ (Fin 2 → ℝ) := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
  have hgn : ‖g‖ = 1 := le_antisymm (ContinuousLinearMap.opNorm_le_bound g zero_le_one fun x ↦ by
      have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x (0 : Fin 2)
      have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x (1 : Fin 2)
      simp only [g, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Real.norm_eq_abs, one_mul, e₀, e₁]
      exact (abs_add_le _ _).trans <| by rw [abs_mul, abs_mul]; norm_num; linarith) <| by
    have h1 := g.le_opNorm (fun _ : Fin 2 ↦ (1 : ℝ))
    simp only [g, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      norm_ones_fin_two, mul_one, e₀, e₁] at h1; norm_num at h1; exact h1
  have hface : g.normExposedFace = {fun _ ↦ 1} := by
    ext x; simp only [StrongDual.mem_normExposedFace_iff, mem_singleton_iff, g, add_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e₀, e₁,
      pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, Fin.forall_fin_two, abs_le]
    exact ⟨fun ⟨⟨⟨_, hx0⟩, ⟨_, hx1⟩⟩, hsum⟩ ↦ by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith,
      fun h ↦ by rw [h]; norm_num⟩
  have hnfac : ¬ Convex.IsFacet (closedBall (0 : Fin 2 → ℝ) 1) g.normExposedFace := fun h ↦ by
    have hadd := h.2.2.2; rw [hface, Convex.affineDim_singleton,
      Convex.affineDim_closedBall_eq_finrank (0 : Fin 2 → ℝ) zero_lt_one] at hadd; simp at hadd
  exact ⟨hgn, hface, hnfac, fun hext ↦ hnfac
    ((normExposedFace_isFacet_iff_mem_extremePoints_dual isPolyhedral_pi_real
      (mem_sphere_zero_iff_norm.mpr hgn)).mpr hext)⟩
end Witnesses
end NormedSpace
