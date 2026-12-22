module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothIntegral

/-!
# Smooth Mixed-Volume Symmetry and Spherical Integral Formula

This module establishes the full permutation symmetry of `ConvexBody.smoothMixedIntegral` on
`C²_+` convex bodies from the two-body collar derivative inequality via support-function
domination and inductive slotwise polarization, and proves the smooth spherical mixed-discriminant
integral formula for `ConvexBody.mixedVolume` both when all `n` bodies are `C²_+` and when the
first body `K ⟨0, hn⟩` is an arbitrary convex body.

## Main declarations

- `ConvexBody.IsC2Plus.mixedVolume_eq_integral`: smooth spherical mixed-discriminant integral
  formula for `mixedVolume` on `C²_+` tuples (`1 ≤ n`).
- `ConvexBody.mixedVolume_eq_integral_of_isC2Plus`: spherical mixed-discriminant integral formula
  when `K ⟨0, hn⟩` is an arbitrary convex body and `K i` is `C²_+` for every `i.1 ≠ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

section SmoothSymmetry

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma smoothMixedIntegral_comp_perm_fix_zero {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ⟨0, hn⟩ = ⟨0, hn⟩) :
    smoothMixedIntegral hn (T ∘ σ) = smoothMixedIntegral hn T := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [smoothMixedIntegral_def, smoothMixedIntegral_def]; congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [Function.comp_apply, hσ]
  refine congrArg₂ (· * ·) rfl ?_
  let e_orth := finCongr (finrank_orth_span_sphere hn u)
  let σ' : Equiv.Perm (Fin (n - 1)) :=
    { toFun := fun k ↦ ⟨(σ ⟨k.val + 1, by omega⟩).val - 1, by
        have hne : σ ⟨k.val + 1, by omega⟩ ≠ ⟨0, hn⟩ := fun h ↦ by
          have := σ.injective (h.trans hσ.symm); simp at this
        have hpos : 0 < (σ ⟨k.val + 1, by omega⟩).val :=
          Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
        omega⟩
      invFun := fun k ↦ ⟨(σ.symm ⟨k.val + 1, by omega⟩).val - 1, by
        have hne : σ.symm ⟨k.val + 1, by omega⟩ ≠ ⟨0, hn⟩ := fun h ↦ by
          have := (congrArg σ h).trans hσ; simp at this
        have hpos : 0 < (σ.symm ⟨k.val + 1, by omega⟩).val :=
          Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
        omega⟩
      left_inv := fun k ↦ Fin.ext (by
        dsimp
        have hne : σ ⟨k.val + 1, by omega⟩ ≠ ⟨0, hn⟩ := fun h ↦ by
          have := σ.injective (h.trans hσ.symm); simp at this
        have hpos : 0 < (σ ⟨k.val + 1, by omega⟩).val :=
          Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
        have heq : (⟨(σ ⟨k.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) =
            σ ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, σ.symm_apply_apply]; simp)
      right_inv := fun k ↦ Fin.ext (by
        dsimp
        have hne : σ.symm ⟨k.val + 1, by omega⟩ ≠ ⟨0, hn⟩ := fun h ↦ by
          have := (congrArg σ h).trans hσ; simp at this
        have hpos : 0 < (σ.symm ⟨k.val + 1, by omega⟩).val :=
          Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
        have heq : (⟨(σ.symm ⟨k.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) =
            σ.symm ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, σ.apply_symm_apply]; simp) }
  let τ : Equiv.Perm (Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ)) :=
    e_orth.trans (σ'.symm.trans e_orth.symm)
  rw [← LinearMap.mixedDiscriminant_comp_perm _ τ]
  congr 1; funext j; rw [Function.comp_apply, Function.comp_apply]
  refine congrArg (fun B : ConvexBody E ↦ tangentialHessian B.innerSupportFun (u : E)) ?_
  have he : e_orth (τ j) = σ'.symm (e_orth j) := e_orth.apply_symm_apply _
  have hval : (tailIdx hn u (τ j)).val = (σ'.symm (e_orth j)).val + 1 := by
    rw [val_tailIdx]; exact congrArg (· + 1) (congrArg Fin.val he)
  have ht : (⟨(e_orth j).val + 1, by omega⟩ : Fin n) = tailIdx hn u j :=
    Fin.ext (val_tailIdx hn u j).symm
  have hne : σ.symm (tailIdx hn u j) ≠ ⟨0, hn⟩ := fun h ↦ by
    have := (congrArg σ h).trans hσ; rw [σ.apply_symm_apply] at this
    have := congrArg Fin.val this; simp at this
  have hpos : 0 < (σ.symm (tailIdx hn u j)).val :=
    Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
  have hts : tailIdx hn u (τ j) = σ.symm (tailIdx hn u j) := Fin.ext (by
    rw [hval]
    change (σ.symm ⟨(e_orth j).val + 1, by omega⟩).val - 1 + 1 = (σ.symm (tailIdx hn u j)).val
    rw [ht]; omega)
  rw [hts, σ.apply_symm_apply]

private lemma smoothMixedIntegral_update_add {n : ℕ} (hn : 1 ≤ n)
    {T : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))} (i : Fin n)
    {A B : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hT : ∀ r : Fin n, r.val ≠ 0 → r ≠ i → (T r).IsC2Plus)
    (hA : i.val ≠ 0 → A.IsC2Plus) (hB : i.val ≠ 0 → B.IsC2Plus) :
    smoothMixedIntegral hn (Function.update T i (A + B)) =
      smoothMixedIntegral hn (Function.update T i A) +
        smoothMixedIntegral hn (Function.update T i B) := by
  let E := EuclideanSpace ℝ (Fin n)
  have htail_A (r : Fin n) (hr : r.val ≠ 0) : (Function.update T i A r).IsC2Plus := by
    by_cases hri : r = i; · subst hri; simpa using hA hr
    · rw [Function.update_of_ne hri]; exact hT r hr hri
  have htail_B (r : Fin n) (hr : r.val ≠ 0) : (Function.update T i B r).IsC2Plus := by
    by_cases hri : r = i; · subst hri; simpa using hB hr
    · rw [Function.update_of_ne hri]; exact hT r hr hri
  rw [smoothMixedIntegral_def, smoothMixedIntegral_def, smoothMixedIntegral_def, ← mul_add,
    ← integral_add (integrable_smoothMixedIntegrand hn htail_A)
      (integrable_smoothMixedIntegrand hn htail_B)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0; subst hi_eq
    have hne (j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ)) : tailIdx hn u j ≠ ⟨0, hn⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    have htail (X : ConvexBody E) (j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ)) :
        Function.update T ⟨0, hn⟩ X (tailIdx hn u j) = T (tailIdx hn u j) :=
      Function.update_of_ne (hne j) _ _
    simp_rw [Function.update_self, htail]
    rw [innerSupportFun_add, add_mul]
  · have hi_ne : (⟨0, hn⟩ : Fin n) ≠ i := fun h ↦ hi0 (congrArg Fin.val h).symm
    simp_rw [Function.update_of_ne hi_ne]
    rw [← mul_add]; congr 1
    let j₀ : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ) :=
      (finCongr (finrank_orth_span_sphere hn u)).symm ⟨i.val - 1, by omega⟩
    have hj₀_tail : tailIdx hn u j₀ = i := Fin.ext (by
      rw [val_tailIdx]; change (i.val - 1) + 1 = i.val; omega)
    have hupd (X : ConvexBody E) :
        (fun j ↦ tangentialHessian
            (Function.update T i X (tailIdx hn u j)).innerSupportFun (u : E)) =
          Function.update
            (fun j ↦ tangentialHessian (T (tailIdx hn u j)).innerSupportFun (u : E))
            j₀ (tangentialHessian X.innerSupportFun (u : E)) := by
      funext j; by_cases hj : j = j₀
      · subst hj; rw [hj₀_tail, Function.update_self, Function.update_self]
      · have hne : tailIdx hn u j ≠ i := fun h ↦ hj (by
          apply (finCongr (finrank_orth_span_sphere hn u)).injective
          apply Fin.ext
          have hv := congrArg Fin.val (h.trans hj₀_tail.symm)
          rw [val_tailIdx, val_tailIdx] at hv; dsimp; omega)
        rw [Function.update_of_ne hne, Function.update_of_ne hj]
    rw [hupd (A + B), hupd A, hupd B,
      show (A + B).innerSupportFun = fun x ↦ A.innerSupportFun x + B.innerSupportFun x from
        funext (innerSupportFun_add A B),
      tangentialHessian_add_of_contDiffOn (isC2Plus_iff.mp (hA hi0)).1
        (isC2Plus_iff.mp (hB hi0)).1 (sphere_val_ne_zero u),
      LinearMap.mixedDiscriminant_update_add]

private lemma smoothMixedIntegral_update_smul_pos {n : ℕ} (hn : 1 ≤ n)
    {T : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))} (i : Fin n)
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))} {c : ℝ} (hc : 0 < c)
    (hA : i.val ≠ 0 → A.IsC2Plus) :
    smoothMixedIntegral hn (Function.update T i (c • A)) =
      c * smoothMixedIntegral hn (Function.update T i A) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [smoothMixedIntegral_def, smoothMixedIntegral_def, mul_left_comm, ← integral_const_mul c]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0; subst hi_eq
    have hne (j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ)) : tailIdx hn u j ≠ ⟨0, hn⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    have htail (X : ConvexBody E) (j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ)) :
        Function.update T ⟨0, hn⟩ X (tailIdx hn u j) = T (tailIdx hn u j) :=
      Function.update_of_ne (hne j) _ _
    simp_rw [Function.update_self, htail]
    rw [innerSupportFun_smul hc.le, mul_assoc]
  · have hi_ne : (⟨0, hn⟩ : Fin n) ≠ i := fun h ↦ hi0 (congrArg Fin.val h).symm
    simp_rw [Function.update_of_ne hi_ne]
    rw [mul_left_comm]; congr 1
    let j₀ : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ) :=
      (finCongr (finrank_orth_span_sphere hn u)).symm ⟨i.val - 1, by omega⟩
    have hj₀_tail : tailIdx hn u j₀ = i := Fin.ext (by
      rw [val_tailIdx]; change (i.val - 1) + 1 = i.val; omega)
    have hupd (X : ConvexBody E) :
        (fun j ↦ tangentialHessian
            (Function.update T i X (tailIdx hn u j)).innerSupportFun (u : E)) =
          Function.update
            (fun j ↦ tangentialHessian (T (tailIdx hn u j)).innerSupportFun (u : E))
            j₀ (tangentialHessian X.innerSupportFun (u : E)) := by
      funext j; by_cases hj : j = j₀
      · subst hj; rw [hj₀_tail, Function.update_self, Function.update_self]
      · have hne : tailIdx hn u j ≠ i := fun h ↦ hj (by
          apply (finCongr (finrank_orth_span_sphere hn u)).injective
          apply Fin.ext
          have hv := congrArg Fin.val (h.trans hj₀_tail.symm)
          rw [val_tailIdx, val_tailIdx] at hv; dsimp; omega)
        rw [Function.update_of_ne hne, Function.update_of_ne hj]
    rw [hupd (c • A), hupd A,
      show (c • A).innerSupportFun = fun x ↦ c * A.innerSupportFun x from
        funext (innerSupportFun_smul hc.le A),
      tangentialHessian_const_mul_of_contDiffOn (isC2Plus_iff.mp (hA hi0)).1 c
        (sphere_val_ne_zero u),
      LinearMap.mixedDiscriminant_update_smul]

private lemma smoothMixedIntegral_vadd_all {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin n))
    {T : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hT : ∀ r : Fin n, r.val ≠ 0 → (T r).IsC2Plus) :
    smoothMixedIntegral (by omega) (fun i ↦ x i +ᵥ T i) =
      smoothMixedIntegral (by omega) T := by
  have hn1 : 1 ≤ n := by omega
  have h1 : (fun i ↦ x i +ᵥ T i) =
      Function.update (fun i ↦ if i.val = 0 then T i else x i +ᵥ T i) ⟨0, hn1⟩
        (x ⟨0, hn1⟩ +ᵥ T ⟨0, hn1⟩) := by
    funext i; by_cases hi : i = ⟨0, hn1⟩
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0]
  rw [h1, smoothMixedIntegral_vadd_first hn (x ⟨0, hn1⟩) fun r hr ↦ by
    simp only [hr, ↓reduceIte]; exact (hT r hr).vadd (x r)]
  rw [smoothMixedIntegral_def, smoothMixedIntegral_def]; congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  rw [Function.update_self]; congr 1; congr 1; funext j
  have hj0 : (tailIdx hn1 u j).val ≠ 0 := by simp
  rw [Function.update_of_ne (fun h ↦ hj0 (congrArg Fin.val h))]
  simp only [hj0, ↓reduceIte]
  exact tangentialHessian_vadd (isC2Plus_iff.mp (hT _ hj0)).1 _ (sphere_val_ne_zero u)

private lemma smoothMixedIntegral_two_body_le {n : ℕ} (hn : 2 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (hL : L.IsC2Plus) :
    smoothMixedIntegral (by omega) (Function.update (fun _ ↦ K) ⟨0, by omega⟩ L) ≤
      smoothMixedIntegral (by omega)
        (fun i ↦ if i.val = 0 then K else if i.val = 1 then L else K) := by
  let E := EuclideanSpace ℝ (Fin n); have hn1 : 1 ≤ n := by omega
  obtain ⟨xK, hxK⟩ := K.nonempty; obtain ⟨xL, hxL⟩ := L.nonempty
  let K₀ : ConvexBody E := (-xK) +ᵥ K; let L₀ : ConvexBody E := (-xL) +ᵥ L
  have hK₀ : K₀.IsC2Plus := hK.vadd (-xK); have hL₀ : L₀.IsC2Plus := hL.vadd (-xL)
  have h0K : (0 : E) ∈ (K₀ : Set E) := by
    rw [coe_vadd, Set.mem_vadd_set]; exact ⟨xK, hxK, neg_add_cancel xK⟩
  have h0L : (0 : E) ∈ (L₀ : Set E) := by
    rw [coe_vadd, Set.mem_vadd_set]; exact ⟨xL, hxL, neg_add_cancel xL⟩
  have hmem_int (A : ConvexBody E) (h0A : (0 : E) ∈ (A : Set E)) {ε : ℝ} (hε : 0 < ε) :
      (0 : E) ∈ interior ((A + ε • closedUnitBall E : ConvexBody E) : Set E) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 hε) fun y hy ↦ ?_
    rw [coe_add, coe_smul, coe_closedUnitBall]
    refine ⟨0, h0A, y, ?_, zero_add y⟩
    rw [Set.mem_smul_set]
    refine ⟨ε⁻¹ • y, ?_, smul_inv_smul₀ hε.ne' y⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_le_iff₀ hε, mul_one]
    exact hy
  have hpoly_lim : ∀ (A : Fin n → ConvexBody E) (hA : ∀ i, (A i).IsC2Plus),
      Tendsto (fun k : ℕ ↦ smoothMixedIntegral hn1
          (fun i ↦ A i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E))
        atTop (𝓝 (smoothMixedIntegral hn1 A)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hgen : ∀ (s : Finset (Fin n)) (A : Fin n → ConvexBody E), (∀ i, (A i).IsC2Plus) →
        Tendsto (fun k : ℕ ↦ smoothMixedIntegral hn1
            (fun i ↦ if i ∈ s then A i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E else A i))
          atTop (𝓝 (smoothMixedIntegral hn1 A)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro A _; simp only [Finset.notMem_empty, ↓reduceIte]; exact tendsto_const_nhds
      | insert r t hrt ih =>
        intro A hA
        have hstep (k : ℕ) :
            smoothMixedIntegral hn1
                (fun i ↦ if i ∈ insert r t then
                  A i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E else A i) =
              smoothMixedIntegral hn1
                (fun i ↦ if i ∈ t then A i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E else A i) +
              ((k : ℝ) + 1)⁻¹ * smoothMixedIntegral hn1
                (fun i ↦ if i ∈ t then
                  (Function.update A r (closedUnitBall E) i) +
                    ((k : ℝ) + 1)⁻¹ • closedUnitBall E
                else Function.update A r (closedUnitBall E) i) := by
          have hk_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
          let G : Fin n → ConvexBody E :=
            fun i ↦ if i ∈ t then A i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E else A i
          have hG_c2 (i : Fin n) : (G i).IsC2Plus := by
            dsimp only [G]; split_ifs
            · exact (hA i).add ((isC2Plus_closedUnitBall n).smul hk_pos)
            · exact hA i
          have hlhs : (fun i ↦ if i ∈ insert r t then
                A i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E else A i) =
              Function.update G r (A r + ((k : ℝ) + 1)⁻¹ • closedUnitBall E) := by
            funext i; by_cases hir : i = r
            · subst hir; simp
            · rw [Function.update_of_ne hir]; simp [G, hir]
          have hg1 : Function.update G r (A r) = G := by
            funext i; by_cases hir : i = r
            · subst hir; simp [G, hrt]
            · rw [Function.update_of_ne hir]
          have hg2 : Function.update G r (closedUnitBall E) =
              fun i ↦ if i ∈ t then
                Function.update A r (closedUnitBall E) i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E
              else Function.update A r (closedUnitBall E) i := by
            funext i; by_cases hir : i = r
            · subst hir; simp [hrt]
            · rw [Function.update_of_ne hir]; simp [G, Function.update_of_ne hir]
          rw [hlhs, smoothMixedIntegral_update_add hn1 r (fun i _ _ ↦ hG_c2 i)
              (fun _ ↦ hA r) (fun _ ↦ (isC2Plus_closedUnitBall n).smul hk_pos),
            smoothMixedIntegral_update_smul_pos hn1 r hk_pos (fun _ ↦ isC2Plus_closedUnitBall n),
            hg1, hg2]
        simp_rw [hstep]
        have hA' : ∀ i, (Function.update A r (closedUnitBall E) i).IsC2Plus := fun i ↦ by
          by_cases hir : i = r
          · subst hir; simpa using isC2Plus_closedUnitBall n
          · rw [Function.update_of_ne hir]; exact hA i
        simpa using (ih A hA).add (hinv.mul (ih (Function.update A r (closedUnitBall E)) hA'))
    intro A hA
    simpa using hgen Finset.univ A hA
  let A_L : Fin n → ConvexBody E := Function.update (fun _ ↦ K₀) ⟨0, hn1⟩ L₀
  let A_R : Fin n → ConvexBody E := fun i ↦ if i.val = 0 then K₀ else if i.val = 1 then L₀ else K₀
  have hAL_c2 (i : Fin n) : (A_L i).IsC2Plus := by
    by_cases hi : i = ⟨0, hn1⟩; · subst hi; simpa [A_L] using hL₀
    · rw [show A_L i = K₀ from Function.update_of_ne hi _ _]; exact hK₀
  have hAR_c2 (i : Fin n) : (A_R i).IsC2Plus := by dsimp [A_R]; split_ifs <;> assumption
  have h0_le : smoothMixedIntegral hn1 A_L ≤ smoothMixedIntegral hn1 A_R := by
    refine le_of_tendsto_of_tendsto (hpoly_lim A_L hAL_c2) (hpoly_lim A_R hAR_c2)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have hk_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hL_eq : (fun i ↦ A_L i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E) =
        Function.update (fun _ ↦ K₀ + ((k : ℝ) + 1)⁻¹ • closedUnitBall E) ⟨0, hn1⟩
          (L₀ + ((k : ℝ) + 1)⁻¹ • closedUnitBall E) := by
      funext i; by_cases hi : i = ⟨0, hn1⟩; · subst hi; simp [A_L]
      · simp [A_L, Function.update_of_ne hi]
    have hR_eq : (fun i ↦ A_R i + ((k : ℝ) + 1)⁻¹ • closedUnitBall E) =
        fun i ↦ if i.val = 0 then K₀ + ((k : ℝ) + 1)⁻¹ • closedUnitBall E
          else if i.val = 1 then L₀ + ((k : ℝ) + 1)⁻¹ • closedUnitBall E
          else K₀ + ((k : ℝ) + 1)⁻¹ • closedUnitBall E := by
      funext i; dsimp only [A_R]; split_ifs <;> rfl
    rw [hL_eq, hR_eq]
    exact smoothMixedIntegral_two_body_le_of_zero_mem_interior hn
      (hK₀.add ((isC2Plus_closedUnitBall n).smul hk_pos))
      (hL₀.add ((isC2Plus_closedUnitBall n).smul hk_pos))
      (hmem_int K₀ h0K hk_pos) (hmem_int L₀ h0L hk_pos)
  have hL_vadd : smoothMixedIntegral hn1 A_L =
      smoothMixedIntegral hn1 (Function.update (fun _ ↦ K) ⟨0, hn1⟩ L) := by
    have heq : A_L = fun i ↦ (if i = ⟨0, hn1⟩ then -xL else -xK) +ᵥ
        Function.update (fun _ ↦ K) ⟨0, hn1⟩ L i := by
      funext i; by_cases hi : i = ⟨0, hn1⟩; · subst hi; simp [A_L, L₀]
      · rw [show A_L i = K₀ from Function.update_of_ne hi _ _, Function.update_of_ne hi]
        simp [hi, K₀]
    rw [heq]
    exact smoothMixedIntegral_vadd_all hn _ fun i hi ↦ by
      rw [Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h))]; exact hK
  have hR_vadd : smoothMixedIntegral hn1 A_R =
      smoothMixedIntegral hn1 (fun i ↦ if i.val = 0 then K else if i.val = 1 then L else K) := by
    have heq : A_R = fun i ↦ (if i.val = 0 then -xK else if i.val = 1 then -xL else -xK) +ᵥ
        (if i.val = 0 then K else if i.val = 1 then L else K) := by
      funext i; dsimp only [A_R, K₀, L₀]; split_ifs <;> rfl
    rw [heq]
    exact smoothMixedIntegral_vadd_all hn _ fun i _ ↦ by split_ifs <;> assumption
  rwa [← hL_vadd, ← hR_vadd]

private lemma exists_isC2Plus_smul_eq_add {n : ℕ} (hn : 2 ≤ n)
    {M Y : ConvexBody (EuclideanSpace ℝ (Fin n))} (hM : M.IsC2Plus) (hY : Y.IsC2Plus) :
    ∃ (c : ℝ) (Z : ConvexBody (EuclideanSpace ℝ (Fin n))),
      0 < c ∧ Z.IsC2Plus ∧ c • M = Y + Z := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  let S2 : Set (E × E) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}
  have hS2_compact : IsCompact S2 := by
    have hsub : S2 = (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) ∩
        {p : E × E | ⟪p.1, p.2⟫ = 0} := by
      ext ⟨u, v⟩; simp [S2, and_assoc]
    rw [hsub]
    exact ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).inter_right
      (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const)
  have hS2_ne : S2.Nonempty := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    refine ⟨(b ⟨0, by omega⟩, b ⟨1, by omega⟩), b.norm_eq_one _, b.norm_eq_one _,
      b.orthonormal.2 ?_⟩
    intro h; have := congrArg Fin.val h; simp at this
  have hM_diff := (isC2Plus_iff.mp hM).1
  have hY_diff := (isC2Plus_iff.mp hY).1
  have hfderiv_cont (g : E → ℝ) (hg : ContDiffOn ℝ 2 g ({0}ᶜ : Set E)) :
      ContinuousOn (fun x : E ↦ fderiv ℝ (gradient g) x) ({0}ᶜ : Set E) :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (fun _ hx ↦ ((hg.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
        le_rfl).contDiffWithinAt)).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
      le_rfl
  let qM : E × E → ℝ := fun p ↦ ⟪fderiv ℝ (gradient M.innerSupportFun) p.1 p.2, p.2⟫
  have hqM_cont : ContinuousOn qM S2 := by
    have h1 : ContinuousOn (fun p : E × E ↦ fderiv ℝ (gradient M.innerSupportFun) p.1) S2 :=
      (hfderiv_cont _ hM_diff).comp continuousOn_fst fun p hp ↦ by
        intro h0; have := hp.1; rw [h0, norm_zero] at this; norm_num at this
    have h2 : ContinuousOn (fun p : E × E ↦ fderiv ℝ (gradient M.innerSupportFun) p.1 p.2) S2 :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (h1.prodMk continuousOn_snd)
    exact h2.inner continuousOn_snd
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hS2_compact.exists_isMinOn hS2_ne hqM_cont
  have hm₀_pos : 0 < qM p₀ := by
    let u₀ : Metric.sphere (0 : E) 1 := ⟨p₀.1, mem_sphere_zero_iff_norm.mpr hp₀.1⟩
    let v₀ : (ℝ ∙ (u₀ : E))ᗮ :=
      ⟨p₀.2, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp₀.2.2⟩
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have := hp₀.2.1; rw [show p₀.2 = 0 from congrArg Subtype.val h0, norm_zero] at this
      norm_num at this
    exact (isC2Plus_iff.mp hM).2 u₀ v₀ hv₀_ne
  obtain ⟨C₂, hC₂⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    ((hfderiv_cont _ hY_diff).mono fun u hu ↦ sphere_val_ne_zero ⟨u, hu⟩)
  set B₂ : ℝ := max C₂ 0
  have hB₂_nn : 0 ≤ B₂ := le_max_right _ _
  set c : ℝ := (B₂ + 1) / qM p₀
  have hc_pos : 0 < c := div_pos (by positivity) hm₀_pos
  let h : E → ℝ := fun x ↦ c * M.innerSupportFun x - Y.innerSupportFun x
  have hcM_diff : ContDiffOn ℝ 2 (fun x : E ↦ c * M.innerSupportFun x) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul hM_diff
  have hnY_diff : ContDiffOn ℝ 2 (fun x : E ↦ (-1 : ℝ) * Y.innerSupportFun x) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul hY_diff
  have hh_eq : h = fun x ↦ c * M.innerSupportFun x + (-1 : ℝ) * Y.innerSupportFun x :=
    funext fun x ↦ by simp [h, sub_eq_add_neg]
  have hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E) := by rw [hh_eq]; exact hcM_diff.add hnY_diff
  have hh_hom : ∀ x (t : ℝ), 0 ≤ t → h (t • x) = t * h x := fun x t ht ↦ by
    simp only [h, M.innerSupportFun_smul_of_nonneg x ht, Y.innerSupportFun_smul_of_nonneg x ht]
    ring
  have hquad_pos : ∀ (u : Metric.sphere (0 : E) 1) (v : (ℝ ∙ (u : E))ᗮ), v ≠ 0 →
      0 < ⟪fderiv ℝ (gradient h) (u : E) (v : E), (v : E)⟫ := by
    intro u v hv_ne
    have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv_ne)
    let w : E := ‖(v : E)‖⁻¹ • (v : E)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hp_mem : ((u : E), w) ∈ S2 :=
      ⟨norm_eq_of_mem_sphere u, hw_norm, by
        simp [w, real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property]⟩
    have hM_lb : qM p₀ * ‖(v : E)‖ ^ 2 ≤
        ⟪fderiv ℝ (gradient M.innerSupportFun) (u : E) (v : E), (v : E)⟫ := by
      have h1 : qM p₀ ≤ qM ((u : E), w) := hp₀_min hp_mem
      have h2 : qM ((u : E), w) =
          (‖(v : E)‖ ^ 2)⁻¹ *
            ⟪fderiv ℝ (gradient M.innerSupportFun) (u : E) (v : E), (v : E)⟫ := by
        dsimp only [qM, w]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [h2, le_inv_mul_iff₀ (pow_pos hv_pos 2), mul_comm] at h1; exact h1
    have hY_ub : |⟪fderiv ℝ (gradient Y.innerSupportFun) (u : E) (v : E), (v : E)⟫| ≤
        B₂ * ‖(v : E)‖ ^ 2 := by
      have h1 := (abs_real_inner_le_norm
          (fderiv ℝ (gradient Y.innerSupportFun) (u : E) (v : E)) (v : E)).trans
        (mul_le_mul_of_nonneg_right
          ((fderiv ℝ (gradient Y.innerSupportFun) (u : E)).le_opNorm _) (norm_nonneg _))
      have h2 : ‖fderiv ℝ (gradient Y.innerSupportFun) (u : E)‖ * ‖(v : E)‖ ^ 2 ≤
          B₂ * ‖(v : E)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((hC₂ u.val u.property).trans (le_max_left C₂ 0)) (sq_nonneg _)
      nlinarith
    have hhess_h : ⟪fderiv ℝ (gradient h) (u : E) (v : E), (v : E)⟫ =
        c * ⟪fderiv ℝ (gradient M.innerSupportFun) (u : E) (v : E), (v : E)⟫ -
          ⟪fderiv ℝ (gradient Y.innerSupportFun) (u : E) (v : E), (v : E)⟫ := by
      have hth := inner_tangentialHessian_eq h (u : E) v v
      nth_rw 1 [hh_eq] at hth
      rw [tangentialHessian_add_of_contDiffOn hcM_diff hnY_diff (sphere_val_ne_zero u),
        tangentialHessian_const_mul_of_contDiffOn hM_diff c (sphere_val_ne_zero u),
        tangentialHessian_const_mul_of_contDiffOn hY_diff (-1) (sphere_val_ne_zero u),
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_tangentialHessian_eq, inner_tangentialHessian_eq] at hth
      linarith
    have hc_eq : c * qM p₀ = B₂ + 1 := div_mul_cancel₀ (B₂ + 1) hm₀_pos.ne'
    rw [hhess_h]
    have hcm : (B₂ + 1) * ‖(v : E)‖ ^ 2 ≤
        c * ⟪fderiv ℝ (gradient M.innerSupportFun) (u : E) (v : E), (v : E)⟫ := by
      rw [← hc_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hM_lb hc_pos.le
    nlinarith [(abs_le.mp hY_ub).2, pow_pos hv_pos 2]
  have hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y :=
    subadd_of_tangentialHessian_nonneg hdim hh_diff hh_hom fun u v ↦ by
      by_cases hv : v = 0; · subst hv; simp
      · exact (hquad_pos u v hv).le
  let Z : ConvexBody E := ofInnerSupportFun h hh_hom hh_sub
  have hZ_supp : Z.innerSupportFun = h := innerSupportFun_ofInnerSupportFun h hh_hom hh_sub
  have hZ_c2 : Z.IsC2Plus := by
    rw [isC2Plus_iff, hZ_supp]; exact ⟨hh_diff, hquad_pos⟩
  refine ⟨c, Z, hc_pos, hZ_c2, eq_iff_supportFun_eq.mpr (funext fun f ↦ ?_)⟩
  let x : E := (InnerProductSpace.toDual ℝ E).symm f
  rw [show f = InnerProductSpace.toDual ℝ E x from
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm,
    ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_smul hc_pos.le, innerSupportFun_add, hZ_supp]
  dsimp only [h]; ring

private lemma smoothMixedIntegral_two_body_eq {n : ℕ} (hn : 2 ≤ n)
    {M Y : ConvexBody (EuclideanSpace ℝ (Fin n))} (hM : M.IsC2Plus) (hY : Y.IsC2Plus) :
    smoothMixedIntegral (by omega) (Function.update (fun _ ↦ M) ⟨0, by omega⟩ Y) =
      smoothMixedIntegral (by omega)
        (fun i ↦ if i.val = 0 then M else if i.val = 1 then Y else M) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨c, Z, hc_pos, hZ, hcM⟩ := exists_isC2Plus_smul_eq_add hn hM hY
  have hle_Y := smoothMixedIntegral_two_body_le hn hM hY
  have hle_Z := smoothMixedIntegral_two_body_le hn hM hZ
  have hsum_L :
      smoothMixedIntegral hn1 (Function.update (fun _ ↦ M) ⟨0, hn1⟩ Y) +
        smoothMixedIntegral hn1 (Function.update (fun _ ↦ M) ⟨0, hn1⟩ Z) =
      c * smoothMixedIntegral hn1 (fun _ ↦ M) := by
    rw [← smoothMixedIntegral_update_add hn1 ⟨0, hn1⟩ (fun _ _ _ ↦ hM) (fun h ↦ (h rfl).elim)
        (fun h ↦ (h rfl).elim),
      ← hcM, smoothMixedIntegral_update_smul_pos hn1 ⟨0, hn1⟩ hc_pos (fun h ↦ (h rfl).elim)]
    congr 2; funext i; by_cases hi : i = ⟨0, hn1⟩ <;> simp [hi]
  have hsum_R :
      smoothMixedIntegral hn1 (fun i ↦ if i.val = 0 then M else if i.val = 1 then Y else M) +
        smoothMixedIntegral hn1 (fun i ↦ if i.val = 0 then M else if i.val = 1 then Z else M) =
      c * smoothMixedIntegral hn1 (fun _ ↦ M) := by
    have hupd (X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        (fun i : Fin n ↦ if i.val = 0 then M else if i.val = 1 then X else M) =
          Function.update (fun _ ↦ M) ⟨1, hn⟩ X := by
      funext i; by_cases hi : i = ⟨1, hn⟩
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        have hi1 : i.val ≠ 1 := fun h ↦ hi (Fin.ext h)
        simp [hi1]
    rw [hupd Y, hupd Z, ← smoothMixedIntegral_update_add hn1 ⟨1, hn⟩ (fun _ _ _ ↦ hM)
        (fun _ ↦ hY) (fun _ ↦ hZ),
      ← hcM, smoothMixedIntegral_update_smul_pos hn1 ⟨1, hn⟩ hc_pos (fun _ ↦ hM)]
    congr 2; funext i; by_cases hi : i = ⟨1, hn⟩ <;> simp [hi]
  linarith

private lemma smoothMixedIntegral_powerset_add_smul {n : ℕ} (hn1 : 1 ≤ n)
    (s : Finset (Fin n)) {B : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    {Z : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hB : ∀ i, (B i).IsC2Plus) (hZ : Z.IsC2Plus) {t : ℝ} (ht : 0 < t) :
    smoothMixedIntegral hn1 (fun i ↦ if i ∈ s then B i + t • Z else B i) =
      ∑ J ∈ s.powerset, t ^ J.card *
        smoothMixedIntegral hn1 (fun i ↦ if i ∈ J then Z else B i) := by
  induction s using Finset.induction_on generalizing B with
  | empty => simp
  | insert r u hru ih =>
    let G : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      fun i ↦ if i ∈ u then B i + t • Z else B i
    have hG (i : Fin n) : (G i).IsC2Plus := by
      dsimp only [G]; split_ifs; exacts [(hB i).add (hZ.smul ht), hB i]
    have hlhs : (fun i ↦ if i ∈ insert r u then B i + t • Z else B i) =
        Function.update G r (B r + t • Z) := by
      funext i; by_cases hir : i = r; · subst hir; simp
      · rw [Function.update_of_ne hir]; simp [G, hir]
    have hg1 : Function.update G r (B r) = G := by
      funext i; by_cases hir : i = r; · subst hir; simp [G, hru]
      · rw [Function.update_of_ne hir]
    have hg2 : Function.update G r Z =
        fun i ↦ if i ∈ u then Function.update B r Z i + t • Z
          else Function.update B r Z i := by
      funext i; by_cases hir : i = r; · subst hir; simp [hru]
      · rw [Function.update_of_ne hir]; simp [G, Function.update_of_ne hir]
    have hB' (i : Fin n) : (Function.update B r Z i).IsC2Plus := by
      by_cases hir : i = r; · subst hir; simpa using hZ
      · rw [Function.update_of_ne hir]; exact hB i
    rw [hlhs, smoothMixedIntegral_update_add hn1 r (fun i _ _ ↦ hG i)
        (fun _ ↦ hB r) (fun _ ↦ hZ.smul ht),
      smoothMixedIntegral_update_smul_pos hn1 r ht (fun _ ↦ hZ),
      hg1, hg2, ih hB, ih hB', Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun J hJ hJ' ↦ by
        rcases Finset.mem_image.mp hJ' with ⟨I, _, rfl⟩
        exact hru (Finset.mem_powerset.mp hJ (Finset.mem_insert_self r I))),
      Finset.sum_image (fun I₁ hI₁ I₂ hI₂ h ↦ by
        have h1 : r ∉ I₁ := fun hr1 ↦ hru (Finset.mem_powerset.mp hI₁ hr1)
        have h2 : r ∉ I₂ := fun hr2 ↦ hru (Finset.mem_powerset.mp hI₂ hr2)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (·.erase r) h),
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hrI : r ∉ I := fun hr1 ↦ hru (Finset.mem_powerset.mp hI hr1)
    rw [Finset.card_insert_of_notMem hrI, pow_succ', mul_assoc]
    refine congrArg (t * ·) (congrArg (t ^ I.card * ·)
      (congrArg (smoothMixedIntegral hn1) (funext fun i ↦ ?_)))
    by_cases hir : i = r; · subst hir; simp
    · rw [Function.update_of_ne hir]; simp [hir]

private lemma sum_singleton_eq_of_powerset_poly_eq {n : ℕ}
    (sL sR : Finset (Fin n)) (cL cR : Finset (Fin n) → ℝ)
    (heq : ∀ t : ℝ, 0 < t →
      (∑ J ∈ sL.powerset, t ^ J.card * cL J) = ∑ J ∈ sR.powerset, t ^ J.card * cR J) :
    (∑ a ∈ sL, cL {a}) = ∑ b ∈ sR, cR {b} := by
  have hderiv (s : Finset (Fin n)) (c : Finset (Fin n) → ℝ) :
      HasDerivAt (fun t : ℝ ↦ ∑ J ∈ s.powerset, t ^ J.card * c J) (∑ a ∈ s, c {a}) 0 := by
    have hterm (J : Finset (Fin n)) :
        HasDerivAt (fun t : ℝ ↦ t ^ J.card * c J) (if J.card = 1 then c J else 0) 0 := by
      rcases Nat.eq_zero_or_pos J.card with h0 | hpos
      · rw [h0]; simp only [pow_zero, one_mul, Nat.zero_ne_one, ↓reduceIte]
        exact hasDerivAt_const 0 _
      · by_cases h1 : J.card = 1
        · rw [h1]; simp only [pow_one, ↓reduceIte]
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (c J)
        · simp only [h1, ↓reduceIte]
          have hd := (hasDerivAt_pow J.card (0 : ℝ)).mul_const (c J)
          rwa [zero_pow (by omega : J.card - 1 ≠ 0), mul_zero, zero_mul] at hd
    have hd := HasDerivAt.fun_sum fun J (_ : J ∈ s.powerset) ↦ hterm J
    rw [← Finset.sum_filter] at hd
    have hbij : ∑ J ∈ s.powerset.filter (fun J ↦ J.card = 1), c J = ∑ a ∈ s, c {a} := by
      refine (Finset.sum_bij (fun a _ ↦ ({a} : Finset (Fin n)))
        (fun a ha ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha),
            Finset.card_singleton a⟩)
        (fun _ _ _ _ h ↦ Finset.singleton_injective h)
        (fun J hJ ↦ ?_) (fun _ _ ↦ rfl)).symm
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hJ).2
      exact ⟨a, Finset.singleton_subset_iff.mp
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1), rfl⟩
    rwa [hbij] at hd
  have hp0 : (∑ J ∈ sL.powerset, (0 : ℝ) ^ J.card * cL J) =
      ∑ J ∈ sR.powerset, (0 : ℝ) ^ J.card * cR J := by
    have hcontL : Continuous fun t : ℝ ↦ ∑ J ∈ sL.powerset, t ^ J.card * cL J := by fun_prop
    have hcontR : Continuous fun t : ℝ ↦ ∑ J ∈ sR.powerset, t ^ J.card * cR J := by fun_prop
    exact tendsto_nhds_unique (hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (heq t (Set.mem_Ioi.mp ht)).symm))
  refine tendsto_nhds_unique (hderiv sL cL).tendsto_slope_zero_right
    ((hderiv sR cR).tendsto_slope_zero_right.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, hp0, (heq t (Set.mem_Ioi.mp ht)).symm]

private lemma smoothMixedIntegral_swap_zero_one_const_tail {n : ℕ} (hn : 2 ≤ n)
    {Y A M : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hY : Y.IsC2Plus) (hA : A.IsC2Plus) (hM : M.IsC2Plus) :
    smoothMixedIntegral (by omega)
        (fun i ↦ if i.val = 0 then Y else if i.val = 1 then A else M) =
      smoothMixedIntegral (by omega)
        (fun i ↦ if i.val = 0 then A else if i.val = 1 then Y else M) := by
  let E := EuclideanSpace ℝ (Fin n); have hn1 : 1 ≤ n := by omega
  by_cases hn2 : n = 2
  · subst hn2
    have hL : (fun i : Fin 2 ↦ if i.val = 0 then Y else if i.val = 1 then A else M) =
        Function.update (fun _ ↦ A) ⟨0, hn1⟩ Y := by
      funext i; fin_cases i <;> simp
    have hR : (fun i : Fin 2 ↦ if i.val = 0 then A else if i.val = 1 then Y else M) =
        fun i : Fin 2 ↦ if i.val = 0 then A else if i.val = 1 then Y else A := by
      funext i; fin_cases i <;> simp
    rw [hL, hR]
    exact smoothMixedIntegral_two_body_eq (by omega) hA hY
  · have hn3 : 3 ≤ n := by omega
    have h01 : (⟨0, hn1⟩ : Fin n) ≠ ⟨1, hn⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    have h02 : (⟨0, hn1⟩ : Fin n) ≠ ⟨2, hn3⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    have h12 : (⟨1, hn⟩ : Fin n) ≠ ⟨2, hn3⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    have hlin_rel (X Z : ConvexBody E) (hX : X.IsC2Plus) (hZ : Z.IsC2Plus) :
        ((n : ℝ) - 1) * smoothMixedIntegral hn1
            (fun i ↦ if i.val = 0 then X else if i.val = 1 then Z else M) -
          smoothMixedIntegral hn1
            (fun i ↦ if i.val = 0 then Z else if i.val = 1 then X else M) =
        ((n : ℝ) - 2) * smoothMixedIntegral hn1
            (fun i ↦ if i.val = 0 then M else if i.val = 1 then X else if i.val =
                2 then Z else M) := by
      let sL : Finset (Fin n) := Finset.univ.erase ⟨0, hn1⟩
      let BL : Fin n → ConvexBody E := Function.update (fun _ ↦ M) ⟨0, hn1⟩ X
      let sR : Finset (Fin n) := Finset.univ.erase ⟨1, hn⟩
      let BR : Fin n → ConvexBody E := fun i ↦ if i.val = 0 then M else if i.val = 1 then X else M
      have hBL_c2 (i : Fin n) : (BL i).IsC2Plus := by
        by_cases hi : i = ⟨0, hn1⟩; · subst hi; simpa [BL] using hX
        · rw [show BL i = M from Function.update_of_ne hi _ _]; exact hM
      have hBR_c2 (i : Fin n) : (BR i).IsC2Plus := by dsimp [BR]; split_ifs <;> assumption
      have hd_eq := sum_singleton_eq_of_powerset_poly_eq sL sR
        (fun J ↦ smoothMixedIntegral hn1 (fun i ↦ if i ∈ J then Z else BL i))
        (fun J ↦ smoothMixedIntegral hn1 (fun i ↦ if i ∈ J then Z else BR i))
        (fun t ht ↦ by
          rw [← smoothMixedIntegral_powerset_add_smul hn1 sL hBL_c2 hZ ht,
            ← smoothMixedIntegral_powerset_add_smul hn1 sR hBR_c2 hZ ht]
          have h1 : (fun i ↦ if i ∈ sL then BL i + t • Z else BL i) =
              Function.update (fun _ ↦ M + t • Z) ⟨0, hn1⟩ X := by
            funext i; by_cases hi : i = ⟨0, hn1⟩; · subst hi; simp [sL, BL]
            · rw [Function.update_of_ne hi]; simp [sL, BL, hi]
          have h2 : (fun i ↦ if i ∈ sR then BR i + t • Z else BR i) =
              fun i ↦ if i.val = 0 then M + t • Z else if i.val = 1 then X else M + t • Z := by
            funext i; by_cases hi1 : i = ⟨1, hn⟩; · subst hi1; simp [sR, BR]
            · have hv1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
              by_cases hi0 : i.val = 0 <;> simp [sR, BR, hi1, hv1, hi0]
          rw [h1, h2]
          exact smoothMixedIntegral_two_body_eq hn (hM.add (hZ.smul ht)) hX)
      have hsumL : (∑ r ∈ sL, smoothMixedIntegral hn1
            (fun i ↦ if i ∈ ({r} : Finset _) then Z else BL i)) =
          ((n : ℝ) - 1) * smoothMixedIntegral hn1
            (fun i ↦ if i.val = 0 then X else if i.val = 1 then Z else M) := by
        have hr_eq : ∀ r ∈ sL, smoothMixedIntegral hn1
            (fun i ↦ if i ∈ ({r} : Finset _) then Z else BL i) =
          smoothMixedIntegral hn1
            (fun i ↦ if i.val = 0 then X else if i.val = 1 then Z else M) := by
          intro r hr
          have hr0 : r ≠ ⟨0, hn1⟩ := Finset.ne_of_mem_erase hr
          let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨1, hn⟩ r
          have hσ0 : σ ⟨0, hn1⟩ = ⟨0, hn1⟩ := Equiv.swap_apply_of_ne_of_ne h01 hr0.symm
          rw [← smoothMixedIntegral_comp_perm_fix_zero hn1 _ hσ0]
          congr 1; funext i; simp only [Function.comp_apply, Finset.mem_singleton]
          by_cases hi0 : i = ⟨0, hn1⟩
          · subst hi0; rw [hσ0]; simp [hr0.symm, BL]
          · have hv0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            by_cases hi1 : i = ⟨1, hn⟩
            · subst hi1; simp [σ]
            · have hv1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
              by_cases hir : i = r
              · subst i; rw [show σ r = ⟨1, hn⟩ from Equiv.swap_apply_right _ _]
                by_cases hr1 : (⟨1, hn⟩ : Fin n) = r
                · exact (hi1 hr1.symm).elim
                · simp [hr1, BL, hv0, hv1]
              · have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hi1 hir
                simp [hσi, hir, BL, Function.update_of_ne hi0, hv0, hv1]
        rw [Finset.sum_congr rfl hr_eq, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
      have hsumR : (∑ r ∈ sR, smoothMixedIntegral hn1
            (fun i ↦ if i ∈ ({r} : Finset _) then Z else BR i)) =
          smoothMixedIntegral hn1
            (fun i ↦ if i.val = 0 then Z else if i.val = 1 then X else M) +
          ((n : ℝ) - 2) * smoothMixedIntegral hn1
            (fun i ↦ if i.val = 0 then M else if i.val = 1 then X else if i.val =
                2 then Z else M) := by
        have h0_mem : (⟨0, hn1⟩ : Fin n) ∈ sR := Finset.mem_erase.mpr ⟨h01, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h0_mem]
        refine congrArg₂ (· + ·) ?_ ?_
        · congr 1; funext i; simp only [Finset.mem_singleton]
          by_cases hi0 : i = ⟨0, hn1⟩
          · subst hi0; simp
          · have hv0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            simp [hi0, hv0, BR]
        · have hr_eq : ∀ r ∈ sR.erase ⟨0, hn1⟩, smoothMixedIntegral hn1
              (fun i ↦ if i ∈ ({r} : Finset _) then Z else BR i) =
            smoothMixedIntegral hn1
              (fun i ↦ if i.val = 0 then M else if i.val = 1 then X
                else if i.val = 2 then Z else M) := by
            intro r hr
            have hr0 : r ≠ ⟨0, hn1⟩ := Finset.ne_of_mem_erase hr
            have hr1 : r ≠ ⟨1, hn⟩ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨2, hn3⟩ r
            have hσ0 : σ ⟨0, hn1⟩ = ⟨0, hn1⟩ := Equiv.swap_apply_of_ne_of_ne h02 hr0.symm
            have hσ1 : σ ⟨1, hn⟩ = ⟨1, hn⟩ := Equiv.swap_apply_of_ne_of_ne h12 hr1.symm
            rw [← smoothMixedIntegral_comp_perm_fix_zero hn1 _ hσ0]
            congr 1; funext i; simp only [Function.comp_apply, Finset.mem_singleton]
            by_cases hi0 : i = ⟨0, hn1⟩
            · subst hi0; rw [hσ0]; simp [hr0.symm, BR]
            · have hv0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              by_cases hi1 : i = ⟨1, hn⟩
              · subst hi1; rw [hσ1]; simp [hr1.symm, BR]
              · have hv1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
                by_cases hi2 : i = ⟨2, hn3⟩
                · subst hi2; simp [σ, hv0, hv1]
                · have hv2 : i.val ≠ 2 := fun h ↦ hi2 (Fin.ext h)
                  by_cases hir : i = r
                  · subst i; rw [show σ r = ⟨2, hn3⟩ from Equiv.swap_apply_right _ _]
                    have h2r : (⟨2, hn3⟩ : Fin n) ≠ r := Ne.symm hi2
                    simp [h2r, BR, hv0, hv1, hv2]
                  · have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hi2 hir
                    simp [hσi, hir, BR, hv0, hv1, hv2]
          have hcard : (sR.erase ⟨0, hn1⟩).card = n - 2 := by
            rw [Finset.card_erase_of_mem h0_mem,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          rw [Finset.sum_congr rfl hr_eq, Finset.sum_const, hcard, nsmul_eq_mul,
            Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      rw [hsumL, hsumR] at hd_eq; linarith
    have h1 := hlin_rel Y A hY hA
    have h2 := hlin_rel A Y hA hY
    have hsym_tail :
        smoothMixedIntegral hn1
          (fun i ↦ if i.val = 0 then M else if i.val = 1 then Y else if i.val = 2 then A else M) =
        smoothMixedIntegral hn1
          (fun i ↦ if i.val = 0 then M else if i.val = 1 then A else if i.val =
              2 then Y else M) := by
      let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨1, hn⟩ ⟨2, hn3⟩
      have hσ0 : σ ⟨0, hn1⟩ = ⟨0, hn1⟩ := Equiv.swap_apply_of_ne_of_ne h01 h02
      rw [← smoothMixedIntegral_comp_perm_fix_zero hn1 _ hσ0]
      congr 1; funext i; rw [Function.comp_apply]
      by_cases hi1 : i = ⟨1, hn⟩
      · subst hi1; simp [σ]
      · by_cases hi2 : i = ⟨2, hn3⟩
        · subst hi2; simp [σ]
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          have hv1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          have hv2 : i.val ≠ 2 := fun h ↦ hi2 (Fin.ext h)
          simp [hv1, hv2]
    rw [hsym_tail] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith

private lemma smoothMixedIntegral_swap_zero_one {n : ℕ} (hn : 2 ≤ n)
    {T : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))} (hT : ∀ i, (T i).IsC2Plus) :
    smoothMixedIntegral (by omega) (T ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩) =
      smoothMixedIntegral (by omega) T := by
  let E := EuclideanSpace ℝ (Fin n); have hn1 : 1 ≤ n := by omega
  have h01 : (⟨0, hn1⟩ : Fin n) ≠ ⟨1, hn⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have hrec : ∀ k : ℕ, k ≤ n - 2 →
      ∀ (G : Fin n → ConvexBody E) (M : ConvexBody E),
        (∀ i, (G i).IsC2Plus) → M.IsC2Plus →
        smoothMixedIntegral hn1
          ((fun i : Fin n ↦ if 2 + k ≤ i.val then M else G i) ∘
            Equiv.swap ⟨0, hn1⟩ ⟨1, hn⟩) =
        smoothMixedIntegral hn1
          (fun i : Fin n ↦ if 2 + k ≤ i.val then M else G i) := by
    intro k
    induction k with
    | zero =>
      intro _ G M hG hM
      have hL : ((fun i : Fin n ↦ if 2 + 0 ≤ i.val then M else G i) ∘
          Equiv.swap ⟨0, hn1⟩ ⟨1, hn⟩) =
          fun i : Fin n ↦ if i.val = 0 then G ⟨1, hn⟩ else if i.val = 1 then G ⟨0, hn1⟩ else M := by
        funext i; rw [Function.comp_apply]
        by_cases h0 : i = ⟨0, hn1⟩; · subst h0; simp
        by_cases h1 : i = ⟨1, hn⟩; · subst h1; simp
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        have hv0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        have hv2 : 2 + 0 ≤ i.val := by omega
        simp [hv0, hv1, hv2]
      have hR : (fun i : Fin n ↦ if 2 + 0 ≤ i.val then M else G i) =
          fun i : Fin n ↦ if i.val = 0 then G ⟨0, hn1⟩ else if i.val = 1 then G ⟨1, hn⟩ else M := by
        funext i
        by_cases h0 : i = ⟨0, hn1⟩; · subst h0; simp
        by_cases h1 : i = ⟨1, hn⟩; · subst h1; simp
        have hv0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        have hv2 : 2 + 0 ≤ i.val := by omega
        simp [hv0, hv1, hv2]
      rw [hL, hR]
      exact smoothMixedIntegral_swap_zero_one_const_tail hn (hG ⟨1, hn⟩) (hG ⟨0, hn1⟩) hM
    | succ k ih =>
      intro hk G M hG hM
      let r : Fin n := ⟨2 + k, by omega⟩
      let Z : ConvexBody E := G r
      have hZ : Z.IsC2Plus := hG r
      let F (X Y B : ConvexBody E) : Fin n → ConvexBody E :=
        Function.update
          (fun i : Fin n ↦ if i.val = 0 then X else if i.val = 1 then Y
            else if 2 + (k + 1) ≤ i.val then M else G i)
          r B
      let s_up : Finset (Fin n) := Finset.univ.filter (fun i ↦ 2 + k ≤ i.val)
      let B₀ (X Y : ConvexBody E) : Fin n → ConvexBody E :=
        fun i ↦ if i.val = 0 then X else if i.val = 1 then Y else if 2 + k ≤ i.val then M else G i
      have hB₀_c2 (X Y : ConvexBody E) (hX : X.IsC2Plus) (hY : Y.IsC2Plus) (i : Fin n) :
          (B₀ X Y i).IsC2Plus := by
        dsimp only [B₀]; split_ifs <;> [exact hX; exact hY; exact hM; exact hG i]
      have hc1 (X Y : ConvexBody E) (a : Fin n) (ha : a ∈ s_up) :
          smoothMixedIntegral hn1 (fun i ↦ if i ∈ ({a} : Finset _) then Z else B₀ X Y i) =
            smoothMixedIntegral hn1 (F X Y Z) := by
        have ha_ge : 2 + k ≤ a.val := (Finset.mem_filter.mp ha).2
        let σ : Equiv.Perm (Fin n) := Equiv.swap r a
        have hσ0 : σ ⟨0, hn1⟩ = ⟨0, hn1⟩ :=
          Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega)
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        rw [← smoothMixedIntegral_comp_perm_fix_zero hn1 _ hσ0]
        congr 1; funext i; simp only [Function.comp_apply, Finset.mem_singleton]
        by_cases hir : i = r
        · subst hir; simp [σ, F]
        · have hvr : i.val ≠ 2 + k := fun h ↦ hir (Fin.ext h)
          dsimp only [F]; rw [Function.update_of_ne hir]
          by_cases hia : i = a
          · subst i; rw [show σ a = r from Equiv.swap_apply_right _ _]
            have har : r ≠ a := Ne.symm hir
            have hv0 : a.val ≠ 0 := by omega
            have hv1 : a.val ≠ 1 := by omega
            have hv_ge : 2 + (k + 1) ≤ a.val := by omega
            have hr1 : 2 + k ≠ 1 := by omega
            simp [har, B₀, r, hr1, hv0, hv1, hv_ge]
          · rw [Equiv.swap_apply_of_ne_of_ne hir hia]
            simp only [hia, ↓reduceIte, B₀]
            by_cases h0 : i.val = 0; · simp [h0]
            by_cases h1 : i.val = 1; · simp [h1]
            have hiff : (2 + k ≤ i.val) ↔ (2 + (k + 1) ≤ i.val) := by omega
            simp [h0, h1, hiff]
      have hd_eq := sum_singleton_eq_of_powerset_poly_eq s_up s_up
        (fun J ↦ smoothMixedIntegral hn1
          (fun i ↦ if i ∈ J then Z else B₀ (G ⟨1, hn⟩) (G ⟨0, hn1⟩) i))
        (fun J ↦ smoothMixedIntegral hn1
          (fun i ↦ if i ∈ J then Z else B₀ (G ⟨0, hn1⟩) (G ⟨1, hn⟩) i))
        (fun t ht ↦ by
          rw [← smoothMixedIntegral_powerset_add_smul hn1 s_up
              (hB₀_c2 _ _ (hG ⟨1, hn⟩) (hG ⟨0, hn1⟩)) hZ ht,
            ← smoothMixedIntegral_powerset_add_smul hn1 s_up
              (hB₀_c2 _ _ (hG ⟨0, hn1⟩) (hG ⟨1, hn⟩)) hZ ht]
          have hih := ih (by omega) G (M + t • Z) hG (hM.add (hZ.smul ht))
          have hnot0 : ¬(2 + k ≤ 0) := by omega
          have hnot1 : ¬(2 + k ≤ 1) := by omega
          convert hih using 2 <;> (funext i; simp only [Function.comp_apply, s_up,
            Finset.mem_filter, Finset.mem_univ, true_and, B₀])
          · by_cases h0 : i = ⟨0, hn1⟩; · subst h0; simp [hnot1]
            by_cases h1 : i = ⟨1, hn⟩; · subst h1; simp [hnot0]; omega
            rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
            have hv0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
            have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
            by_cases hge : 2 + k ≤ i.val <;> simp [hv0, hv1, hge]
          · by_cases h0 : i = ⟨0, hn1⟩; · subst h0; simp [hnot0]
            by_cases h1 : i = ⟨1, hn⟩; · subst h1; simp [hnot1]
            have hv0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
            have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
            by_cases hge : 2 + k ≤ i.val <;> simp [hv0, hv1, hge])
      rw [Finset.sum_congr rfl (hc1 (G ⟨1, hn⟩) (G ⟨0, hn1⟩)),
        Finset.sum_congr rfl (hc1 (G ⟨0, hn1⟩) (G ⟨1, hn⟩)),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hd_eq
      have hcard_pos : (0 : ℝ) < (s_up.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩⟩)
      have hF_eq : smoothMixedIntegral hn1 (F (G ⟨1, hn⟩) (G ⟨0, hn1⟩) Z) =
          smoothMixedIntegral hn1 (F (G ⟨0, hn1⟩) (G ⟨1, hn⟩) Z) :=
        mul_left_cancel₀ hcard_pos.ne' hd_eq
      have hnot0' : ¬(2 + (k + 1) ≤ 0) := by omega
      have hnot1' : ¬(2 + (k + 1) ≤ 1) := by omega
      convert hF_eq using 2 <;> (funext i; simp only [Function.comp_apply, F])
      · by_cases hir : i = r
        · subst hir
          have hr0 : r ≠ ⟨0, hn1⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [r] at this; omega
          have hr1 : r ≠ ⟨1, hn⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [r] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1, Function.update_self]
          have hnot : ¬(2 + (k + 1) ≤ r.val) := by dsimp [r]; omega
          simp [hnot, Z]
        · rw [Function.update_of_ne hir]
          by_cases h0 : i = ⟨0, hn1⟩; · subst h0; simp [hnot1']
          by_cases h1 : i = ⟨1, hn⟩; · subst h1; simp [hnot0']
          rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
          have hv0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp [hv0, hv1]
      · by_cases hir : i = r
        · subst hir; rw [Function.update_self]
          have hnot : ¬(2 + (k + 1) ≤ r.val) := by dsimp [r]; omega
          simp [hnot, Z]
        · rw [Function.update_of_ne hir]
          by_cases h0 : i = ⟨0, hn1⟩; · subst h0; simp [hnot0']
          by_cases h1 : i = ⟨1, hn⟩; · subst h1; simp [hnot1']
          have hv0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp [hv0, hv1]
  have hfull := hrec (n - 2) le_rfl T (T ⟨0, hn1⟩) hT (hT ⟨0, hn1⟩)
  have heqT : (fun i : Fin n ↦ if 2 + (n - 2) ≤ i.val then T ⟨0, hn1⟩ else T i) = T := by
    funext i; have : ¬(2 + (n - 2) ≤ i.val) := by omega
    simp [this]
  rwa [heqT] at hfull

private lemma smoothMixedIntegral_comp_perm {n : ℕ} (hn : 1 ≤ n)
    {T : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))} (hT : ∀ i, (T i).IsC2Plus)
    (σ : Equiv.Perm (Fin n)) :
    smoothMixedIntegral hn (T ∘ σ) = smoothMixedIntegral hn T := by
  by_cases hn2 : 2 ≤ n
  · by_cases hσ0 : σ ⟨0, hn⟩ = ⟨0, hn⟩
    · exact smoothMixedIntegral_comp_perm_fix_zero hn T hσ0
    · have h01 : (⟨0, hn⟩ : Fin n) ≠ ⟨1, hn2⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      let r : Fin n := σ ⟨0, hn⟩
      let τ₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨1, hn2⟩ r
      let τ₀ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ ⟨1, hn2⟩
      let ρ : Equiv.Perm (Fin n) := σ.trans (τ₁.trans τ₀)
      have hτ₁0 : τ₁ ⟨0, hn⟩ = ⟨0, hn⟩ :=
        Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hσ0)
      have hρ0 : ρ ⟨0, hn⟩ = ⟨0, hn⟩ := by
        change τ₀ (τ₁ (σ ⟨0, hn⟩)) = ⟨0, hn⟩
        rw [show σ ⟨0, hn⟩ = r from rfl, show τ₁ r = ⟨1, hn2⟩ from Equiv.swap_apply_right _ _]
        exact Equiv.swap_apply_right _ _
      have hσ_decomp : T ∘ σ = ((T ∘ τ₁) ∘ τ₀) ∘ ρ := by
        funext i; simp only [Function.comp_apply, Equiv.trans_apply, ρ]
        have h1 : τ₁ (τ₀ (τ₀ (τ₁ (σ i)))) = σ i := by simp [τ₀, τ₁]
        exact congrArg T h1.symm
      rw [hσ_decomp, smoothMixedIntegral_comp_perm_fix_zero hn _ hρ0,
        smoothMixedIntegral_swap_zero_one hn2 (T := T ∘ τ₁) (fun i ↦ hT (τ₁ i)),
        smoothMixedIntegral_comp_perm_fix_zero hn T hτ₁0]
  · have hn1 : n = 1 := by omega
    subst hn1
    congr 1; funext i; rw [Function.comp_apply, Subsingleton.elim (σ i) i]

/-- **Smooth Mixed-Volume Spherical Integral Formula** ( (i)):
for `1 ≤ n` and `C²_+` convex bodies `K: Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))`,
$$V(K_1, \dots, K_n) = \frac{1}{n} \int_{S^{n-1}} h_{K_1}(u)
  D\bigl(H_{K_2}(u), \dots, H_{K_n}(u)\bigr)\, d\sigma(u).$$ -/
theorem IsC2Plus.mixedVolume_eq_integral {n : ℕ} (hn : 1 ≤ n)
    {K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : ∀ i, (K i).IsC2Plus) :
    mixedVolume K =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (K ⟨0, hn⟩).innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
            LinearMap.mixedDiscriminant
              (fun j ↦ tangentialHessian (K (tailIdx hn u j)).innerSupportFun
                (u : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [mixedVolume_eq_avg_smoothMixedIntegral hn K hK,
    Finset.sum_congr rfl fun σ _ ↦ smoothMixedIntegral_comp_perm hn hK σ,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul,
    smoothMixedIntegral_def]

private lemma abs_innerSupportFun_sub_le_dist {n : ℕ}
    (B₁ B₂ : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |B₁.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) -
        B₂.innerSupportFun (u : EuclideanSpace ℝ (Fin n))| ≤ dist B₁ B₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub, innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_eq_supportFun_toDual]
  let f : StrongDual ℝ E := InnerProductSpace.toDual ℝ E (u : E)
  have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere u]
  have hcont_abs : Continuous fun g : StrongDual ℝ E ↦ |B₁.supportFun g - B₂.supportFun g| := by
    have hlip1 : LipschitzWith ⟨_, B₁.sSup_norm_image_nonneg⟩ B₁.supportFun :=
      LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm]; exact B₁.abs_supportFun_sub_le g₁ g₂
    have hlip2 : LipschitzWith ⟨_, B₂.sSup_norm_image_nonneg⟩ B₂.supportFun :=
      LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm]; exact B₂.abs_supportFun_sub_le g₁ g₂
    exact (hlip1.continuous.sub hlip2.continuous).abs
  exact le_csSup ((isCompact_closedBall (0 : StrongDual ℝ E) 1).image hcont_abs).bddAbove
    ⟨f, hf_mem, rfl⟩

private lemma continuous_innerSupportFun_sphere {n : ℕ}
    (B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      B.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hlip : LipschitzWith ⟨_, B.sSup_norm_image_nonneg⟩ B.supportFun :=
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact B.abs_supportFun_sub_le g₁ g₂
  have hfn : (fun u : Metric.sphere (0 : E) 1 ↦ B.innerSupportFun (u : E)) =
      fun u : Metric.sphere (0 : E) 1 ↦ B.supportFun (InnerProductSpace.toDual ℝ E (u : E)) :=
    funext fun u ↦ innerSupportFun_eq_supportFun_toDual B (u : E)
  rw [hfn]
  exact hlip.continuous.comp
    ((InnerProductSpace.toDual ℝ E).continuous.comp continuous_subtypeVal)

private lemma tendsto_sphere_integral_innerSupportFun_mul {n : ℕ}
    {A : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n))}
    {B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hA : Tendsto A atTop (𝓝 B))
    {D_fn : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hD : Continuous D_fn) :
    Tendsto
      (fun k : ℕ ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (A k).innerSupportFun (u : EuclideanSpace ℝ (Fin n)) * D_fn u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      atTop
      (𝓝 (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        B.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) * D_fn u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hA 1 zero_lt_one
  obtain ⟨CB, hCB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_innerSupportFun_sphere B).continuousOn
  obtain ⟨CD, hCD⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  set BB : ℝ := max CB 0 + 1
  set BD : ℝ := max CD 0
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine tendsto_integral_of_dominated_convergence (fun _ : S ↦ BB * BD)
    (fun k ↦ ((continuous_innerSupportFun_sphere (A (k + N₀))).mul hD).aestronglyMeasurable)
    (integrable_const _)
    (fun k ↦ ae_of_all _ fun u ↦ ?_)
    (ae_of_all _ fun u ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    have hB_le : |B.innerSupportFun (u : E)| ≤ max CB 0 :=
      (Real.norm_eq_abs _ ▸ hCB u (mem_univ u)).trans (le_max_left _ _)
    have hdiff : |(A (k + N₀)).innerSupportFun (u : E) - B.innerSupportFun (u : E)| ≤ 1 :=
      (abs_innerSupportFun_sub_le_dist _ _ u).trans (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le
    have htri := abs_add_le
      ((A (k + N₀)).innerSupportFun (u : E) - B.innerSupportFun (u : E))
      (B.innerSupportFun (u : E))
    rw [sub_add_cancel] at htri
    have hA_le : |(A (k + N₀)).innerSupportFun (u : E)| ≤ BB := by dsimp [BB]; linarith
    have hD_le : |D_fn u| ≤ BD :=
      (Real.norm_eq_abs _ ▸ hCD u (mem_univ u)).trans (le_max_left _ _)
    exact mul_le_mul hA_le hD_le (abs_nonneg _) (by positivity)
  · refine Filter.Tendsto.mul ?_ tendsto_const_nhds
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA ε hε
    exact ⟨N, fun k hk ↦ by
      rw [Real.dist_eq]
      exact (abs_innerSupportFun_sub_le_dist _ _ u).trans_lt (hN (k + N₀) (by omega))⟩

/-- **Mixed-Volume Spherical Integral Formula with One Nonsmooth Body**
( (i)): for `1 ≤ n`, if `K i` is `C²_+` for every `i.1 ≠ 0` while
`K ⟨0, hn⟩` is an arbitrary convex body, the spherical mixed-discriminant integral formula still
holds. -/
theorem mixedVolume_eq_integral_of_isC2Plus {n : ℕ} (hn : 1 ≤ n)
    {K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ i : Fin n, i.val ≠ 0 → (K i).IsC2Plus) :
    mixedVolume K =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (K ⟨0, hn⟩).innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
            LinearMap.mixedDiscriminant
              (fun j ↦ tangentialHessian (K (tailIdx hn u j)).innerSupportFun
                (u : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have hex (k : ℕ) : ∃ A : ConvexBody E, A.IsC2Plus ∧ dist A (K ⟨0, hn⟩) < ((k : ℝ) + 1)⁻¹ :=
    exists_isC2Plus_dist_lt (K ⟨0, hn⟩) (by positivity)
  choose A hA_c2 hA_dist using hex
  let K_seq (k : ℕ) : Fin n → ConvexBody E := fun i ↦ if i.val = 0 then A k else K i
  have hK_seq_c2 (k : ℕ) (i : Fin n) : (K_seq k i).IsC2Plus := by
    dsimp only [K_seq]; split_ifs with hi
    · exact hA_c2 k
    · exact hK i hi
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hA_lim : Tendsto A atTop (𝓝 (K ⟨0, hn⟩)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv ε hε
    refine ⟨N, fun k hk ↦ (hA_dist k).trans_le ?_⟩
    have := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le
  have hK_lim : Tendsto K_seq atTop (𝓝 K) := by
    rw [tendsto_pi_nhds]; intro i; dsimp only [K_seq]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi; subst hi0; simpa using hA_lim
    · simp only [hi, ↓reduceIte]; exact tendsto_const_nhds
  have hLHS : Tendsto (fun k : ℕ ↦ mixedVolume (K_seq k)) atTop (𝓝 (mixedVolume K)) :=
    continuous_mixedVolume.continuousAt.tendsto.comp hK_lim
  let F_tail : Fin (n - 1) → E → ℝ := fun r ↦ (K ⟨r.val + 1, by omega⟩).innerSupportFun
  let D_fn (u : S) : ℝ :=
    LinearMap.mixedDiscriminant
      (fun j ↦ tangentialHessian (F_tail (finCongr (finrank_orth_span_sphere hn u) j)) (u : E))
  have hD_cont : Continuous D_fn :=
    continuous_mixedDiscriminant_tangentialHessian hn
      (fun r ↦ (isC2Plus_iff.mp (hK ⟨r.val + 1, by omega⟩ (by simp))).1)
      (fun r x c hc ↦ (K _).innerSupportFun_smul_of_nonneg x hc)
  have hD_eq (u : S) : D_fn u =
      LinearMap.mixedDiscriminant
        (fun j ↦ tangentialHessian (K (tailIdx hn u j)).innerSupportFun (u : E)) := by
    dsimp only [D_fn, F_tail]; congr 1; funext j; rw [tailIdx_def]
  have hRHS := (tendsto_sphere_integral_innerSupportFun_mul hA_lim hD_cont).const_mul (1 / (n : ℝ))
  simp_rw [hD_eq] at hRHS
  refine tendsto_nhds_unique hLHS (hRHS.congr fun k ↦ ?_)
  rw [IsC2Plus.mixedVolume_eq_integral hn (hK_seq_c2 k)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  have h0 : K_seq k ⟨0, hn⟩ = A k := by simp [K_seq]
  have htail (j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ)) :
      K_seq k (tailIdx hn u j) = K (tailIdx hn u j) := by
    simp [K_seq, val_tailIdx]
  rw [h0]; congr 1; congr 1; funext j; rw [htail j]

end SmoothSymmetry

end ConvexBody
