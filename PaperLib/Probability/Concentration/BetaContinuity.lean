module

public import PaperLib.Probability.ArakInequality.Progressions

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Sequences
import PaperLib.NumberTheory.DiophantineApproximation.EllipsoidCounting
import PaperLib.Probability.ArakInequality.JohnContainment

/-!
# Zero-Scale Continuity of Arak's CGAP Tail Functional

Proves zero-scale lower semicontinuity and right-continuity of Arak's convex generalized
arithmetic progression (CGAP) tail functional $\beta_{r,m}(W, \tau)$ as $\tau \downarrow 0$
unconditionally under standard Lean axioms.

## Main definitions

None (uses `ProbabilityTheory.arakBeta` and `ProbabilityTheory.IsCGAP` from `Progressions`).

## Main results

* `PaperLib.ProbabilityTheory.arakBeta_zero_le_liminf`: for any probability measure $W$ on
  $\mathbb{R}$, $r \in \mathbb{N}_0$, $m \ge 1$, and $\tau_n \downarrow 0$,
  $\beta_{r,m}(W, 0) \le \liminf_{n \to \infty} \beta_{r,m}(W, \tau_n)$ and
  $\lim_{n \to \infty} \beta_{r,m}(W, \tau_n) = \beta_{r,m}(W, 0)$.

## References

* T. V. Arak, *On the convergence rate in Kolmogorov's uniform limit theorem. II*, Theory Probab.
  Appl. 26(3) (1982), 437–451.
* T. V. Arak and A. Yu. Zaitsev, *Uniform limit theorems for sums of independent random
  variables*, Trudy Mat. Inst. Steklov 174 (1986), 3–214 (*Proc. Steklov Inst. Math.* 174
  (1988), 1–222).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section ZeroScaleContinuity

private lemma zero_mem_interior_convexHull_of_span_symm {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (_hT_fin : T.Finite)
    (h0T : (0 : EuclideanSpace ℝ (Fin d)) ∈ T)
    (hT_symm : ∀ x ∈ T, -x ∈ T) (hT_span : Submodule.span ℝ T = ⊤) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ T) := by
  classical
  obtain ⟨bSet, hbSet_sub, hbSet_span, hbSet_li⟩ := exists_linearIndependent ℝ T
  have hbSet_fin : bSet.Finite := hbSet_li.finite
  let _ : Fintype bSet := hbSet_fin.fintype
  let b : Module.Basis bSet ℝ (EuclideanSpace ℝ (Fin d)) :=
    (Module.Basis.span hbSet_li).map
      ((LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, hbSet_span, hT_span])).trans
        Submodule.topEquiv)
  let Φ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (bSet → ℝ) := b.equivFun.toContinuousLinearEquiv
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∑ i : bSet, |Φ x i| < 1}
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : bSet, |Φ x i|) := by
    have hterm : ∀ i : bSet, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ |Φ x i|) :=
      fun i ↦ continuous_abs.comp ((continuous_apply i).comp Φ.continuous)
    induction (Finset.univ : Finset bSet) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hterm i).add ih
  have hU_open : IsOpen U := isOpen_lt hsum_cont continuous_const
  have h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := by simp [U]
  refine mem_interior.mpr ⟨U, fun x hx ↦ ?_, hU_open, h0U⟩
  set s : ℝ := ∑ i : bSet, |Φ x i|
  have hs_lt : s < 1 := hx
  let w : Option bSet → ℝ := fun o ↦ match o with | none => 1 - s | some i => |Φ x i|
  let p : Option bSet → EuclideanSpace ℝ (Fin d) := fun o ↦
    match o with
    | none => 0
    | some i => if 0 ≤ Φ x i then (i : EuclideanSpace ℝ (Fin d)) else -i.val
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option bSet)), 0 ≤ w o := by
    intro o _
    cases o with
    | none => exact sub_nonneg.mpr hs_lt.le
    | some i => exact abs_nonneg _
  have hw_sum : ∑ o : Option bSet, w o = 1 := by
    rw [Fintype.sum_option]
    dsimp only [w, s]
    ring
  have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option bSet)), p o ∈ convexHull ℝ T := by
    intro o _
    cases o with
    | none => exact subset_convexHull ℝ T h0T
    | some i =>
      dsimp only [p]
      split_ifs
      · exact subset_convexHull ℝ T (hbSet_sub i.property)
      · exact subset_convexHull ℝ T (hT_symm _ (hbSet_sub i.property))
  have hx_eq : ∑ o : Option bSet, w o • p o = x := by
    rw [Fintype.sum_option]
    have h0 : w none • p none = 0 := by simp [p]
    rw [h0, zero_add]
    have hterms : ∀ i : bSet, w (some i) • p (some i) = Φ x i • (b i) := fun i ↦ by
      have hbi : b i = (i : EuclideanSpace ℝ (Fin d)) := by
        simp [b, Module.Basis.span_apply]
      rw [hbi]
      dsimp only [w, p]
      split_ifs with hnn
      · rw [abs_of_nonneg hnn]
      · push Not at hnn
        rw [abs_of_neg hnn, neg_smul, smul_neg, neg_neg]
    simp_rw [hterms]
    change ∑ i : bSet, b.equivFun x i • b i = x
    simp [Module.Basis.equivFun_apply]
  rw [← hx_eq]
  exact (convex_convexHull ℝ T).sum_mem hw_nn hw_sum hp_mem

private def HasCoordsBound (r m d : ℕ) (K : Set ℝ) : Prop :=
  d ≤ r ∧ ∃ (S_tilde : Finset (Fin d → ℤ)) (h : Fin d → ℝ),
    S_tilde.card ≤ m ∧
    (0 : Fin d → ℤ) ∈ S_tilde ∧
    (∀ c ∈ S_tilde, -c ∈ S_tilde) ∧
    (∀ c ∈ S_tilde, ∀ j : Fin d,
      |c j| ≤ (Nat.floor ((2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) * (m : ℝ)) + 1 : ℤ)) ∧
    (∀ c : Fin d → ℤ,
      (fun j ↦ (c j : ℝ)) ∈
        convexHull ℝ ((fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) '' (S_tilde : Set _)) →
      c ∈ S_tilde) ∧
    K = {x : ℝ | ∃ c ∈ S_tilde, x = ∑ j : Fin d, (c j : ℝ) * h j}

private lemma exists_coords_bound_of_isCGAP (r : ℕ) {m : ℕ} (hm : 0 < m) {K : Set ℝ}
    (hK : IsCGAP r m K) :
    ∃ d : ℕ, HasCoordsBound r m d K := by
  classical
  obtain ⟨g, V, _, hV_conv, hV_symm, h0V, hS_fin, hS_card, rfl⟩ := hK
  let toVec : (Fin r → ℤ) → EuclideanSpace ℝ (Fin r) := fun ν ↦
    WithLp.toLp 2 (fun j ↦ (ν j : ℝ))
  let S_n : Set (Fin r → ℤ) := {ν | toVec ν ∈ V}
  have hS_n_fin : S_n.Finite := hS_fin
  have h0S : (0 : Fin r → ℤ) ∈ S_n := by
    have h0v : toVec 0 = 0 := by ext j; simp [toVec]
    simpa [S_n, h0v] using h0V
  have hS_symm : ∀ ν ∈ S_n, -ν ∈ S_n := fun ν hν ↦ by
    have hneg : toVec (-ν) = -toVec ν := by ext j; simp [toVec]
    simpa [S_n, hneg] using hV_symm _ hν
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ (toVec '' S_n)
  let dimW : ℕ := Module.finrank ℝ W
  have hdimW_le : dimW ≤ r := by
    simpa [dimW, finrank_euclideanSpace_fin] using Submodule.finrank_le W
  rcases Nat.eq_zero_or_pos dimW with hdim0 | hdim_pos
  · have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim0
    have hS_eq : S_n = {0} := by
      ext ν
      refine ⟨fun hν ↦ ?_, fun h ↦ h ▸ h0S⟩
      have hmem : toVec ν ∈ W := Submodule.subset_span ⟨ν, hν, rfl⟩
      rw [hW_bot, Submodule.mem_bot] at hmem
      ext j
      have hj : (ν j : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) hmem
      exact Int.cast_eq_zero.mp hj
    refine ⟨0, Nat.zero_le r, {0}, Fin.elim0, ?_, by simp, fun c hc ↦ ?_, fun _ _ j ↦ j.elim0,
      fun c _ ↦ ?_, ?_⟩
    · simpa using Nat.succ_le_of_lt hm
    · simp only [Finset.mem_singleton] at hc; subst hc; simp
    · rw [Finset.mem_singleton]; ext j; exact j.elim0
    · ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, Pi.zero_apply,
        Int.cast_zero, zero_mul, Finset.sum_const_zero]
      constructor
      · rintro ⟨ν, hν, rfl⟩
        have hν0 : ν = 0 := by change ν ∈ S_n at hν; rw [hS_eq] at hν; exact hν
        simp [hν0]
      · rintro rfl
        exact ⟨0, h0S, by simp⟩
  · let e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dimW) := (stdOrthonormalBasis ℝ W).repr
    let toW : (Fin r → ℤ) → EuclideanSpace ℝ (Fin dimW) := fun ν ↦
      if hν : toVec ν ∈ W then e ⟨toVec ν, hν⟩ else 0
    have htoW_mem : ∀ ν ∈ S_n, toVec ν ∈ W := fun ν hν ↦ Submodule.subset_span ⟨ν, hν, rfl⟩
    have htoW_eq : ∀ ν (hν : toVec ν ∈ W), toW ν = e ⟨toVec ν, hν⟩ := fun ν hν ↦ by
      simp only [toW, hν, ↓reduceDIte]
    let T : Set (EuclideanSpace ℝ (Fin dimW)) := toW '' S_n
    have hT_fin : T.Finite := hS_n_fin.image toW
    have h0T : (0 : EuclideanSpace ℝ (Fin dimW)) ∈ T := by
      refine ⟨0, h0S, ?_⟩
      rw [htoW_eq 0 (htoW_mem 0 h0S)]
      have h0v : toVec 0 = 0 := by ext j; simp [toVec]
      simp [h0v]
    have hT_symm : ∀ x ∈ T, -x ∈ T := by
      rintro _ ⟨ν, hν, rfl⟩
      refine ⟨-ν, hS_symm ν hν, ?_⟩
      rw [htoW_eq (-ν) (htoW_mem (-ν) (hS_symm ν hν)), htoW_eq ν (htoW_mem ν hν)]
      have hneg : toVec (-ν) = -toVec ν := by ext j; simp [toVec]
      rw [← map_neg e]
      congr 1; apply Subtype.ext; exact hneg
    have hT_span : Submodule.span ℝ T = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      have hyW : (e.symm y : EuclideanSpace ℝ (Fin r)) ∈ W := (e.symm y).property
      obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hyW
      have hy_eq : e.symm y = ∑ x ∈ c.support, c x •
          (if hx : x ∈ toVec '' S_n then (⟨x, Submodule.subset_span hx⟩ : W) else 0) := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ← hc_sum, Finsupp.sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [SetLike.val_smul]
        simp only [hc_supp hx, ↓reduceDIte]
      have hy_map : y = ∑ x ∈ c.support,
          e (c x • (if hx : x ∈ toVec '' S_n then (⟨x, Submodule.subset_span hx⟩ : W) else 0)) := by
        have := congrArg e hy_eq
        rwa [e.apply_symm_apply, map_sum] at this
      rw [hy_map]
      refine Submodule.sum_mem _ fun x hx ↦ ?_
      have hxs : x ∈ toVec '' S_n := hc_supp hx
      simp only [hxs, ↓reduceDIte, map_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨ν, hν, rfl⟩ := hxs
      refine Submodule.subset_span ⟨ν, hν, ?_⟩
      exact htoW_eq ν (htoW_mem ν hν)
    let V_W : Set (EuclideanSpace ℝ (Fin dimW)) := convexHull ℝ T
    have hVW_comp : IsCompact V_W := Set.Finite.isCompact_convexHull (𝕜 := ℝ) hT_fin
    have hVW_conv : Convex ℝ V_W := convex_convexHull ℝ T
    have hVW_symm : ∀ x ∈ V_W, -x ∈ V_W := by
      intro x hx
      let negL : EuclideanSpace ℝ (Fin dimW) →ₗ[ℝ] EuclideanSpace ℝ (Fin dimW) := -LinearMap.id
      have hneg_img : negL.toAffineMap '' T ⊆ T := by
        rintro _ ⟨y, hy, rfl⟩
        exact hT_symm y hy
      have hmem : negL.toAffineMap x ∈ negL.toAffineMap '' convexHull ℝ T := ⟨x, hx, rfl⟩
      rw [AffineMap.image_convexHull] at hmem
      exact convexHull_mono hneg_img hmem
    have hVW_int : (interior V_W).Nonempty :=
      ⟨0, zero_mem_interior_convexHull_of_span_symm hT_fin h0T hT_symm hT_span⟩
    let L_Z : Submodule ℤ (EuclideanSpace ℝ (Fin r)) :=
      (1 : Matrix (Fin r) (Fin r) ℝ).euclideanColLattice
    let Λ_W : Submodule ℤ (EuclideanSpace ℝ (Fin dimW)) :=
      (L_Z.comap (W.subtype.restrictScalars ℤ)).map
        (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)
    have hmem_ΛW : ∀ x : EuclideanSpace ℝ (Fin dimW),
        x ∈ Λ_W ↔ (e.symm x : EuclideanSpace ℝ (Fin r)) ∈ L_Z := by
      intro x
      simp only [Λ_W, Submodule.mem_map, Submodule.mem_comap, LinearMap.coe_restrictScalars,
        Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ by rwa [← hwx, e.symm_apply_apply],
        fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
    have hΛW_disc : DiscreteTopology Λ_W := by
      have hL_disc : DiscreteTopology L_Z :=
        Matrix.discreteTopology_euclideanColLattice (by simp)
      let f : Λ_W → L_Z :=
        fun x ↦ ⟨(e.symm x.val : EuclideanSpace ℝ (Fin r)), (hmem_ΛW x.val).mp x.property⟩
      have hf_cont : Continuous f :=
        ((continuous_subtypeVal.comp e.symm.continuous).comp continuous_subtypeVal).subtype_mk _
      have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ Subtype.ext (e.symm.injective
        (Subtype.ext (congrArg (fun w : L_Z ↦ (w : EuclideanSpace ℝ (Fin r))) h)))
      exact DiscreteTopology.of_continuous_injective hf_cont hf_inj
    have hT_sub_ΛW : T ⊆ (Λ_W : Set (EuclideanSpace ℝ (Fin dimW))) := by
      rintro _ ⟨ν, hν, rfl⟩
      rw [SetLike.mem_coe, hmem_ΛW, htoW_eq ν (htoW_mem ν hν), e.symm_apply_apply]
      change toVec ν ∈ L_Z
      rw [Matrix.mem_euclideanColLattice_iff (1 : Matrix (Fin r) (Fin r) ℝ)]
      exact ⟨ν, by ext j; simp [toVec]⟩
    have hΛW_span : Submodule.span ℝ (Λ_W : Set (EuclideanSpace ℝ (Fin dimW))) = ⊤ :=
      top_le_iff.mp (hT_span ▸ Submodule.span_mono hT_sub_ΛW)
    let _ : DiscreteTopology Λ_W := hΛW_disc
    let _ : IsZLattice ℝ Λ_W := ⟨hΛW_span⟩
    let t : ℝ := (2 * (dimW : ℝ)) ^ ((3 * (dimW : ℝ)) / 2)
    have ht_pos : 0 < t := by positivity
    obtain ⟨d, P, hd_le, hP_li, hP_gen, hP_img, hP_cov, _⟩ :=
      exists_john_symmGAP_lattice_containment dimW hVW_comp hVW_conv hVW_symm hVW_int Λ_W rfl ht_pos
    have hVW_inter_ΛW : ∀ x ∈ V_W, x ∈ Λ_W → x ∈ T := by
      intro x hxV hxΛ
      have hx_L : (e.symm x : EuclideanSpace ℝ (Fin r)) ∈ L_Z := (hmem_ΛW x).mp hxΛ
      rw [Matrix.mem_euclideanColLattice_iff (1 : Matrix (Fin r) (Fin r) ℝ)] at hx_L
      obtain ⟨ν, hν_eq⟩ := hx_L
      have htoVec_eq : toVec ν = (e.symm x : EuclideanSpace ℝ (Fin r)) := by
        rw [← hν_eq]
        ext j; simp [toVec]
      have hV_sub : (fun y : EuclideanSpace ℝ (Fin dimW) ↦
          (e.symm y : EuclideanSpace ℝ (Fin r))) '' V_W ⊆ V := by
        let liftL : EuclideanSpace ℝ (Fin dimW) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
          W.subtype.comp e.symm.toLinearEquiv.toLinearMap
        change liftL.toAffineMap '' convexHull ℝ T ⊆ V
        rw [AffineMap.image_convexHull]
        refine convexHull_min ?_ hV_conv
        rintro _ ⟨_, ⟨ν', hν', rfl⟩, rfl⟩
        change (e.symm (toW ν') : EuclideanSpace ℝ (Fin r)) ∈ V
        rw [htoW_eq ν' (htoW_mem ν' hν'), e.symm_apply_apply]
        exact hν'
      have hν_mem : ν ∈ S_n := by
        change toVec ν ∈ V
        rw [htoVec_eq]
        exact hV_sub ⟨x, hxV, rfl⟩
      refine ⟨ν, hν_mem, ?_⟩
      rw [htoW_eq ν (htoW_mem ν hν_mem)]
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Subtype.ext htoVec_eq
    have hP_img_sub_T : P.image ⊆ T := by
      intro x hx
      refine hVW_inter_ΛW x (hP_img hx) ?_
      rw [SymmGAP.mem_image_iff] at hx
      obtain ⟨μ, _, hx_eq⟩ := hx
      rw [← hx_eq]
      exact Submodule.sum_mem _ fun j _ ↦ zsmul_mem (hP_gen j).1 _
    have hP_card : P.image.ncard ≤ m := by
      have hT_ncard : T.ncard ≤ S_n.ncard := Set.ncard_image_le hS_n_fin
      exact (Set.ncard_le_ncard hP_img_sub_T hT_fin).trans (hT_ncard.trans hS_card)
    have hP_dims_le : ∀ j : Fin d, P.dims j ≤ (m : ℝ) := by
      intro j
      by_cases h1 : P.dims j < 1
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      · push Not at h1
        let N : ℕ := Nat.floor (P.dims j)
        have hN_pos : 1 ≤ N := Nat.floor_pos.mpr h1
        let f : Finset.Icc (-(N : ℤ)) (N : ℤ) → EuclideanSpace ℝ (Fin dimW) :=
          fun k ↦ (k.val : ℤ) • P.gen j
        have hf_inj : Function.Injective f := by
          intro k₁ k₂ hk
          apply Subtype.ext
          have hk' : ((k₁.val - k₂.val : ℤ) : ℝ) • P.gen j = 0 := by
            simpa [f, sub_smul, Int.cast_smul_eq_zsmul ℝ] using sub_eq_zero.mpr hk
          rcases smul_eq_zero.mp hk' with h0 | h0
          · exact sub_eq_zero.mp (Int.cast_eq_zero.mp h0)
          · exact absurd h0 (hP_li.ne_zero j)
        have hf_img : Set.range f ⊆ P.image := by
          rintro _ ⟨k, rfl⟩
          rw [SymmGAP.mem_image_iff]
          refine ⟨Pi.single j k.val, fun i ↦ ?_, ?_⟩
          · by_cases hij : i = j
            · subst hij; simp only [Pi.single_eq_same]
              have hk_abs : |(k.val : ℝ)| ≤ (N : ℝ) := by
                exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp k.property)
              exact abs_le.mp (hk_abs.trans (Nat.floor_le (P.dims_pos i).le))
            · simp [Pi.single_eq_of_ne hij, (P.dims_pos i).le]
          · simp [f]
        have hcard_Icc :
            (Set.univ : Set (Finset.Icc (-(N : ℤ)) (N : ℤ))).ncard = 2 * N + 1 := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
          omega
        have hncard_le : 2 * N + 1 ≤ P.image.ncard := by
          rw [← hcard_Icc, ← Set.ncard_image_of_injective Set.univ hf_inj, Set.image_univ]
          exact Set.ncard_le_ncard hf_img P.finite_image
        have hN_lt_m : N < m := by omega
        have hP_lt : P.dims j < (N : ℝ) + 1 := Nat.lt_floor_add_one _
        have hNm : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hN_lt_m
        linarith
    let b : Fin d → (Fin r → ℤ) := fun j ↦
      Classical.choose ((Matrix.mem_euclideanColLattice_iff
        (1 : Matrix (Fin r) (Fin r) ℝ) (e.symm (P.gen j) : EuclideanSpace ℝ (Fin r))).mp
        ((hmem_ΛW _).mp (hP_gen j).1))
    have hb_eq : ∀ j : Fin d,
        toVec (b j) = (e.symm (P.gen j) : EuclideanSpace ℝ (Fin r)) := fun j ↦ by
      have hspec : WithLp.toLp 2 (Matrix.mulVec (1 : Matrix (Fin r) (Fin r) ℝ)
          fun k ↦ (b j k : ℝ)) = (e.symm (P.gen j) : EuclideanSpace ℝ (Fin r)) :=
        Classical.choose_spec
          ((Matrix.mem_euclideanColLattice_iff
            (1 : Matrix (Fin r) (Fin r) ℝ) (e.symm (P.gen j) : EuclideanSpace ℝ (Fin r))).mp
            ((hmem_ΛW _).mp (hP_gen j).1))
      rw [← hspec]
      ext k; simp [toVec]
    let liftR : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin dimW) :=
      { toFun := fun x ↦ ∑ j : Fin d, x j • P.gen j
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hliftR_inj : Function.Injective liftR := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : (Finsupp.equivFunOnFinite.symm x).sum (fun i a ↦ a • P.gen i) = 0 := by
        simpa [liftR, Finsupp.sum_fintype] using hx
      have h0 := (linearIndependent_iff.mp hP_li) (Finsupp.equivFunOnFinite.symm x) hx'
      ext j
      exact congrFun (congrArg DFunLike.coe h0) j
    have hS_cov : ∀ ν ∈ S_n, ∃ c : Fin d → ℤ,
        (∀ j, |c j| ≤ (Nat.floor ((2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) * (m : ℝ)) + 1 : ℤ)) ∧
        liftR (fun j ↦ (c j : ℝ)) = toW ν := by
      intro ν hν
      have hmem := hP_cov (toW ν) (subset_convexHull ℝ T ⟨ν, hν, rfl⟩)
        (hT_sub_ΛW ⟨ν, hν, rfl⟩)
      rw [SymmGAP.mem_image_iff] at hmem
      obtain ⟨c, hc_box, hc_eval⟩ := hmem
      refine ⟨c, fun j ↦ ?_, ?_⟩
      · have hcj : |(c j : ℝ)| ≤ (P.dilate ht_pos).dims j := abs_le.mpr (hc_box j)
        rw [SymmGAP.dims_dilate] at hcj
        have hdimW_le_r : (dimW : ℝ) ≤ (r : ℝ) := by exact_mod_cast hdimW_le
        have ht_le : t ≤ (2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) := by
          dsimp only [t]
          by_cases hr0 : (r : ℝ) = 0
          · have hr0' : r = 0 := Nat.cast_eq_zero.mp hr0
            have hd0 : dimW = 0 := by omega
            simp [hr0, hd0]
          · have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by
              have : 1 ≤ r := Nat.pos_of_ne_zero (by exact_mod_cast hr0)
              exact_mod_cast this
            have _hd_ge1 : (1 : ℝ) ≤ (dimW : ℝ) := by exact_mod_cast hdim_pos
            have h1 : (2 * (dimW : ℝ)) ^ ((3 * (dimW : ℝ)) / 2) ≤
                (2 * (r : ℝ)) ^ ((3 * (dimW : ℝ)) / 2) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
            have h2 : (2 * (r : ℝ)) ^ ((3 * (dimW : ℝ)) / 2) ≤
                (2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            exact h1.trans h2
        have hbound_real : |(c j : ℝ)| ≤ (2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) * (m : ℝ) :=
          hcj.trans (mul_le_mul ht_le (hP_dims_le j) (P.dims_pos j).le (by positivity))
        have hfl := Nat.lt_floor_add_one ((2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) * (m : ℝ))
        have hlt_real : |(c j : ℝ)| <
            ((Nat.floor ((2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) * (m : ℝ)) + 1 : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hlt_real.le
      · simpa [liftR, SymmGAP.gen_dilate, Int.cast_smul_eq_zsmul ℝ] using hc_eval
    let coordOf : S_n → (Fin d → ℤ) := fun ν ↦ Classical.choose (hS_cov ν.val ν.property)
    have hcoord_spec : ∀ ν : S_n,
        (∀ j, |coordOf ν j| ≤
          (Nat.floor ((2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) * (m : ℝ)) + 1 : ℤ)) ∧
        liftR (fun j ↦ (coordOf ν j : ℝ)) = toW ν.val :=
      fun ν ↦ Classical.choose_spec (hS_cov ν.val ν.property)
    let _ : Fintype S_n := hS_n_fin.fintype
    let S_tilde : Finset (Fin d → ℤ) := Finset.univ.image coordOf
    let h : Fin d → ℝ := fun j ↦ ∑ k : Fin r, (b j k : ℝ) * g k
    have hlift_b : ∀ (x : Fin d → ℝ),
        (e.symm (liftR x) : EuclideanSpace ℝ (Fin r)) =
          ∑ j : Fin d, x j • toVec (b j) := fun x ↦ by
      simp only [liftR, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        Submodule.coe_sum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hb_eq j]
    have hcoord_inj_val : ∀ (c : Fin d → ℤ) {ν : Fin r → ℤ} (_hν : toVec ν ∈ W),
        liftR (fun j ↦ (c j : ℝ)) = toW ν →
        ∀ k : Fin r, (ν k : ℝ) = ∑ j : Fin d, (c j : ℝ) * (b j k : ℝ) := by
      intro c ν hν hEq k
      rw [htoW_eq ν hν] at hEq
      have hsym := congrArg (fun z ↦ (e.symm z : EuclideanSpace ℝ (Fin r))) hEq
      rw [hlift_b, e.symm_apply_apply] at hsym
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v k) hsym.symm
      simpa [toVec] using hk
    refine ⟨d, hd_le.trans hdimW_le, S_tilde, h, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (Finset.card_image_le).trans ?_
      rw [Finset.card_univ,
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ hS_n_fin.mem_toFinset.symm),
        Fintype.card_coe, ← Set.ncard_coe_finset]
      simpa [Set.Finite.coe_toFinset] using hS_card
    · refine Finset.mem_image.mpr ⟨⟨0, h0S⟩, Finset.mem_univ _, ?_⟩
      have h0eq : liftR (fun j ↦ (coordOf ⟨0, h0S⟩ j : ℝ)) = 0 := by
        rw [(hcoord_spec ⟨0, h0S⟩).2, htoW_eq 0 (htoW_mem 0 h0S)]
        have h0v : toVec 0 = 0 := by ext j; simp [toVec]
        simp [h0v]
      have h0eq' : (fun j ↦ (coordOf ⟨0, h0S⟩ j : ℝ)) = 0 :=
        hliftR_inj (h0eq.trans (map_zero liftR).symm)
      ext i
      have hz := congrFun h0eq' i
      simp only [Pi.zero_apply, Int.cast_eq_zero] at hz ⊢
      exact hz
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨ν, hν⟩, _, rfl⟩
      refine Finset.mem_image.mpr ⟨⟨-ν, hS_symm ν hν⟩, Finset.mem_univ _, ?_⟩
      have hvec : (fun j ↦ (coordOf ⟨-ν, hS_symm ν hν⟩ j : ℝ)) =
          (fun j ↦ ((-coordOf ⟨ν, hν⟩) j : ℝ)) := by
        apply hliftR_inj
        rw [(hcoord_spec ⟨-ν, hS_symm ν hν⟩).2, htoW_eq (-ν) (htoW_mem (-ν) (hS_symm ν hν))]
        have hnegv : toVec (-ν) = -toVec ν := by ext j; simp [toVec]
        have hspec := (hcoord_spec ⟨ν, hν⟩).2
        rw [htoW_eq ν (htoW_mem ν hν)] at hspec
        have hnegR : liftR (fun j ↦ ((-coordOf ⟨ν, hν⟩) j : ℝ)) =
            -liftR (fun j ↦ (coordOf ⟨ν, hν⟩ j : ℝ)) := by
          simp only [liftR, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Int.cast_neg,
            neg_smul, Finset.sum_neg_distrib]
        rw [hnegR, hspec, ← map_neg e]
        congr 1; apply Subtype.ext; exact hnegv
      ext j
      exact Int.cast_inj.mp (congrFun hvec j)
    · intro c hc j
      rcases Finset.mem_image.mp hc with ⟨ν, _, rfl⟩
      exact (hcoord_spec ν).1 j
    · intro c hc_conv
      let ν : Fin r → ℤ := fun k ↦ ∑ j : Fin d, c j * b j k
      have hν_eq : toVec ν = (e.symm (liftR (fun j ↦ (c j : ℝ))) : EuclideanSpace ℝ (Fin r)) := by
        rw [hlift_b]
        ext k
        simp [toVec, ν]
      have hV_sub : (fun x : Fin d → ℝ ↦
          (e.symm (liftR x) : EuclideanSpace ℝ (Fin r))) ''
            convexHull ℝ ((fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) ''
              (S_tilde : Set _)) ⊆ V := by
        let liftL : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
          W.subtype.comp (e.symm.toLinearEquiv.toLinearMap.comp liftR)
        change liftL.toAffineMap '' convexHull ℝ _ ⊆ V
        rw [AffineMap.image_convexHull]
        refine convexHull_min ?_ hV_conv
        rintro _ ⟨_, ⟨c', hc', rfl⟩, rfl⟩
        rcases Finset.mem_image.mp hc' with ⟨⟨ν', hν'⟩, _, rfl⟩
        change (e.symm (liftR (fun j ↦ (coordOf ⟨ν', hν'⟩ j : ℝ))) : EuclideanSpace ℝ (Fin r)) ∈ V
        rw [(hcoord_spec ⟨ν', hν'⟩).2, htoW_eq ν' (htoW_mem ν' hν'), e.symm_apply_apply]
        exact hν'
      have hν_mem : ν ∈ S_n := by
        change toVec ν ∈ V
        rw [hν_eq]
        exact hV_sub ⟨_, hc_conv, rfl⟩
      refine Finset.mem_image.mpr ⟨⟨ν, hν_mem⟩, Finset.mem_univ _, ?_⟩
      have heq_vec : (fun j ↦ (coordOf ⟨ν, hν_mem⟩ j : ℝ)) = (fun j ↦ (c j : ℝ)) := by
        apply hliftR_inj
        rw [(hcoord_spec ⟨ν, hν_mem⟩).2, htoW_eq ν (htoW_mem ν hν_mem)]
        apply e.symm.injective
        rw [e.symm_apply_apply]
        exact Subtype.ext hν_eq
      ext j
      exact Int.cast_inj.mp (congrFun heq_vec j)
    · ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ν, hν, rfl⟩
        refine ⟨coordOf ⟨ν, hν⟩, Finset.mem_image.mpr ⟨⟨ν, hν⟩, Finset.mem_univ _, rfl⟩, ?_⟩
        have hvec := hcoord_inj_val (coordOf ⟨ν, hν⟩) (htoW_mem ν hν) (hcoord_spec ⟨ν, hν⟩).2
        calc ∑ j : Fin r, (ν j : ℝ) * g j
            = ∑ j : Fin r, (∑ i : Fin d, (coordOf ⟨ν, hν⟩ i : ℝ) * (b i j : ℝ)) * g j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hvec j]
          _ = ∑ i : Fin d, (coordOf ⟨ν, hν⟩ i : ℝ) * ∑ j : Fin r, (b i j : ℝ) * g j := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
      · rintro ⟨c, hc, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨⟨ν, hν⟩, _, rfl⟩
        refine ⟨ν, hν, ?_⟩
        have hvec := hcoord_inj_val (coordOf ⟨ν, hν⟩) (htoW_mem ν hν) (hcoord_spec ⟨ν, hν⟩).2
        calc ∑ i : Fin d, (coordOf ⟨ν, hν⟩ i : ℝ) * h i
            = ∑ i : Fin d, ∑ j : Fin r, (coordOf ⟨ν, hν⟩ i : ℝ) * ((b i j : ℝ) * g j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [h]; rw [Finset.mul_sum]
          _ = ∑ j : Fin r, (∑ i : Fin d, (coordOf ⟨ν, hν⟩ i : ℝ) * (b i j : ℝ)) * g j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ j : Fin r, (ν j : ℝ) * g j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← hvec j]

private lemma exists_subseq_convergent_or_abs_tendsto_top (u : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ l : ℝ, Tendsto (u ∘ φ) atTop (𝓝 l)) ∨
        Tendsto (fun k ↦ |u (φ k)|) atTop atTop) := by
  by_cases hbdd : ∃ M : ℝ, ∀ᶠ k in atTop, |u k| ≤ M
  · rcases hbdd with ⟨M, hM⟩
    rw [eventually_atTop] at hM
    rcases hM with ⟨N, hN⟩
    have hcomp : IsCompact (Set.Icc (-M) M) := isCompact_Icc
    obtain ⟨l, _, φ₀, hφ₀, hl⟩ :=
      hcomp.tendsto_subseq (fun k ↦ abs_le.mp (hN (k + N) (Nat.le_add_left N k)))
    refine ⟨fun k ↦ φ₀ k + N, fun a b hab ↦ Nat.add_lt_add_right (hφ₀ hab) N, Or.inl ⟨l, ?_⟩⟩
    exact hl
  · push Not at hbdd
    have hstep : ∀ n : ℕ, ∃ k > n, (n : ℝ) < |u k| := by
      intro n
      have hnot := hbdd (max (n : ℝ) 0)
      rw [Filter.frequently_atTop] at hnot
      obtain ⟨k, hk_ge, hk_gt⟩ := hnot (n + 1)
      exact ⟨k, by omega, lt_of_le_of_lt (le_max_left _ _) hk_gt⟩
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
      (fun n prev ↦ Classical.choose (hstep (max prev (n + 1))))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
      have hspec := Classical.choose_spec (hstep (max (φ n) (n + 1)))
      exact lt_of_le_of_lt (le_max_left _ _) hspec.1
    refine ⟨φ, hφ_strict, Or.inr ?_⟩
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil b + 1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ k' =>
      have hspec := Classical.choose_spec (hstep (max (φ k') (k' + 1)))
      have _hk_ge : (Nat.ceil b + 1 : ℕ) ≤ k' + 1 := hk
      have hb_le : b ≤ (k' + 1 : ℝ) := by
        have := Nat.le_ceil b
        have : ((Nat.ceil b : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil b ≤ k' + 1)
        push_cast at this ⊢; linarith
      have hle_max : (k' + 1 : ℝ) ≤ ((max (φ k') (k' + 1) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right (φ k') (k' + 1)
      exact hb_le.trans (hle_max.trans hspec.2.le)

private lemma exists_subseq_finset_dichotomy {ι : Type*} (S : Finset ι) (u : ι → ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ c ∈ S, (∃ l : ℝ, Tendsto (fun k ↦ u c (φ k)) atTop (𝓝 l)) ∨
        Tendsto (fun k ↦ |u c (φ k)|) atTop atTop := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a S' ha ih =>
    obtain ⟨φ₁, hφ₁, hS'⟩ := ih
    obtain ⟨φ₂, hφ₂, ha_dich⟩ := exists_subseq_convergent_or_abs_tendsto_top (fun k ↦ u a (φ₁ k))
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact ha_dich
    · rcases hS' c hc' with ⟨l, hl⟩ | htop
      · exact Or.inl ⟨l, hl.comp hφ₂.tendsto_atTop⟩
      · exact Or.inr (htop.comp hφ₂.tendsto_atTop)

private lemma rat_cast_mem_span_rat_of_mem_span_real {d : ℕ} (S : Set (Fin d → ℚ))
    {c : Fin d → ℚ}
    (hc : (fun j ↦ (c j : ℝ)) ∈
      Submodule.span ℝ ((fun q : Fin d → ℚ ↦ fun j ↦ (q j : ℝ)) '' S)) :
    c ∈ Submodule.span ℚ S := by
  classical
  let W_Q : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ S
  by_contra hc_nmem
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W_Q
  let p : (Fin d → ℚ) →ₗ[ℚ] W' := Submodule.projectionOnto W' W_Q hcompl.symm
  have hpc_ne : (p c : Fin d → ℚ) ≠ 0 := by
    intro h0
    have hmem : c ∈ LinearMap.ker p := by simp [LinearMap.mem_ker, Subtype.ext_iff, h0]
    dsimp only [p] at hmem
    rw [Submodule.ker_projectionOnto hcompl.symm] at hmem
    exact hc_nmem hmem
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hpc_ne
  let f : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
    ((p c : Fin d → ℚ) j₀)⁻¹ • ((LinearMap.proj j₀).comp (W'.subtype.comp p))
  have hfW : ∀ x ∈ W_Q, f x = 0 := by
    intro x hx
    have hx_ker : x ∈ LinearMap.ker p := by
      dsimp only [p]; rw [Submodule.ker_projectionOnto hcompl.symm]; exact hx
    have hpx : p x = 0 := LinearMap.mem_ker.mp hx_ker
    simp [f, hpx]
  have hfc : f c = 1 := by
    simp only [f, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hj₀
  let fR : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ j : Fin d, (f (Pi.single j 1) : ℝ) * x j
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hfR_zero : ∀ x ∈ Submodule.span ℝ ((fun q : Fin d → ℚ ↦ fun j ↦ (q j : ℝ)) '' S),
      fR x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ (map_zero fR) (fun u v _ _ hu hv ↦ by simp [hu, hv])
      (fun r u _ hu ↦ by simp [hu]) hx
    rintro _ ⟨q, hqS, rfl⟩
    have hfq : f q = 0 := hfW q (Submodule.subset_span hqS)
    have hsum : q = ∑ j : Fin d, q j • Pi.single j (1 : ℚ) := by
      ext j; simp [Pi.single_apply]
    have hf_eval : f q = ∑ j : Fin d, q j * f (Pi.single j 1) := by
      conv_lhs => rw [hsum]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hf_eval] at hfq
    have h0 : ((∑ j : Fin d, q j * f (Pi.single j 1) : ℚ) : ℝ) = 0 := by simp [hfq]
    push_cast at h0
    simpa [fR, mul_comm] using h0
  have hfc_eval : fR (fun j ↦ (c j : ℝ)) = 1 := by
    have hsum : c = ∑ j : Fin d, c j • Pi.single j (1 : ℚ) := by ext j; simp [Pi.single_apply]
    have hfe : f c = ∑ j : Fin d, c j * f (Pi.single j 1) := by
      conv_lhs => rw [hsum]; simp [map_sum, map_smul, smul_eq_mul]
    rw [hfc] at hfe
    have h1 : ((∑ j : Fin d, c j * f (Pi.single j 1) : ℚ) : ℝ) = 1 := by simp [← hfe]
    push_cast at h1
    simpa [fR, mul_comm] using h1
  linarith [hfR_zero _ hc]

private lemma extraction_of_frequently {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, p (φ k) := by
  have hstep : ∀ n : ℕ, ∃ k > n, p k := by
    intro n
    rw [Filter.frequently_atTop] at hp
    obtain ⟨k, _, hk_p⟩ := hp (n + 1)
    exact ⟨k, by omega, hk_p⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    (fun _ prev ↦ Classical.choose (hstep prev))
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hstep (φ n))).1,
    fun k ↦ ?_⟩
  cases k with
  | zero => exact (Classical.choose_spec (hstep 0)).2
  | succ k' => exact (Classical.choose_spec (hstep (φ k'))).2

private lemma rat_linearIndependent_cast_real {d d' : ℕ} (v : Fin d' → (Fin d → ℤ))
    (hv : LinearIndependent ℤ v) :
    LinearIndependent ℝ (fun i : Fin d' ↦ fun j : Fin d ↦ (v i j : ℝ)) := by
  classical
  rw [linearIndependent_iff']
  intro s x hx i hi
  by_contra hxi
  let S_rest : Set (Fin d → ℚ) :=
    (fun k : {k : Fin d' // k ∈ s ∧ k ≠ i} ↦ fun j : Fin d ↦ (v k.val j : ℚ)) '' Set.univ
  have hv_mem_spanR : (fun j : Fin d ↦ (v i j : ℝ)) ∈
      Submodule.span ℝ ((fun q : Fin d → ℚ ↦ fun j ↦ (q j : ℝ)) '' S_rest) := by
    have hsum : x i • (fun j : Fin d ↦ (v i j : ℝ)) =
        ∑ k ∈ s.erase i, (-x k) • (fun j : Fin d ↦ (v k j : ℝ)) := by
      have hsplit := Finset.add_sum_erase s (fun k ↦ x k • (fun j : Fin d ↦ (v k j : ℝ))) hi
      rw [hx] at hsplit
      ext j
      have hj := congrFun hsplit j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply,
        neg_mul, Finset.sum_neg_distrib] at hj ⊢
      linarith
    have hdiv : (fun j : Fin d ↦ (v i j : ℝ)) =
        ∑ k ∈ s.erase i, (-x k / x i) • (fun j ↦ (v k j : ℝ)) := by
      have := congrArg ((x i)⁻¹ • ·) hsum
      rw [smul_smul, inv_mul_cancel₀ hxi, one_smul, Finset.smul_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]; ring_nf
    rw [hdiv]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hks : k ∈ s := (Finset.mem_erase.mp hk).2
    have hkne : k ≠ i := (Finset.mem_erase.mp hk).1
    exact ⟨fun j ↦ (v k j : ℚ), ⟨⟨k, hks, hkne⟩, Set.mem_univ _, rfl⟩, rfl⟩
  have hv_mem_spanQ := rat_cast_mem_span_rat_of_mem_span_real S_rest hv_mem_spanR
  rw [Submodule.mem_span_set] at hv_mem_spanQ
  obtain ⟨c, hc_supp, hc_sum⟩ := hv_mem_spanQ
  let N : ℤ := c.support.prod fun q ↦ ((c q).den : ℤ)
  have hN_pos : 0 < N := Finset.prod_pos fun q _ ↦ Int.natCast_pos.mpr (c q).pos
  let cZ : S_rest → ℤ := fun q ↦
    (∏ q' ∈ c.support.erase q.val, ((c q').den : ℤ)) * (c q.val).num
  have hcZ_eq : ∀ q : S_rest, q.val ∈ c.support → (cZ q : ℚ) = (N : ℚ) * c q.val := fun q hq ↦ by
    have hN_split : N = (∏ q' ∈ c.support.erase q.val, ((c q').den : ℤ)) * ((c q.val).den : ℤ) := by
      simpa [N] using (Finset.prod_erase_mul c.support (fun q' ↦ ((c q').den : ℤ)) hq).symm
    dsimp only [cZ]
    rw [hN_split]
    push_cast
    rw [mul_assoc, mul_comm ((c q.val).den : ℚ) (c q.val), Rat.mul_den_eq_num]
  have hmem_idx : ∀ q ∈ c.support, ∃ k ∈ s, k ≠ i ∧ (fun j : Fin d ↦ (v k j : ℚ)) = q := by
    intro q hq
    obtain ⟨k, _, hkq⟩ := hc_supp hq
    exact ⟨k.val, k.property.1, k.property.2, hkq⟩
  let idxOf : (q : Fin d → ℚ) → q ∈ c.support → Fin d' := fun q hq ↦
    Classical.choose (hmem_idx q hq)
  let coeff : Fin d' → ℤ := fun j ↦
    if j = i then N
    else -∑ q ∈ c.support.attach, if idxOf q.val q.prop = j then cZ ⟨q.val, hc_supp q.prop⟩ else 0
  have hcoeff_sum : ∑ j : Fin d', coeff j • v j = 0 := by
    have hQ : ∑ j : Fin d', (coeff j : ℚ) • (fun r ↦ (v j r : ℚ)) = 0 := by
      ext r
      have hsum_c : (∑ q ∈ c.support.attach, (cZ ⟨q.val, hc_supp q.property⟩ : ℚ) * q.val r) =
          (N : ℚ) * (v i r : ℚ) := by
        have hcr := congrFun hc_sum r
        rw [Finsupp.sum] at hcr
        calc ∑ q ∈ c.support.attach, (cZ ⟨q.val, hc_supp q.property⟩ : ℚ) * q.val r
            = ∑ q ∈ c.support.attach, (N : ℚ) * (c q.val * q.val r) := by
                refine Finset.sum_congr rfl fun q _ ↦ by
                  rw [hcZ_eq ⟨q.val, hc_supp q.property⟩ q.property, mul_assoc]
          _ = (N : ℚ) * ∑ q ∈ c.support, c q * q r := by
                rw [← Finset.mul_sum, Finset.sum_attach c.support (fun q ↦ c q * q r)]
          _ = (N : ℚ) * (v i r : ℚ) := by
                congr 1; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcr
      have hsplit_i := Finset.add_sum_erase Finset.univ
        (fun j : Fin d' ↦ (coeff j : ℚ) * (v j r : ℚ)) (Finset.mem_univ i)
      have hidx_ne : ∀ (q : Fin d → ℚ) (hq : q ∈ c.support), idxOf q hq ≠ i := fun q hq ↦
        (Classical.choose_spec (hmem_idx q hq)).2.1
      have hidx_eq : ∀ (q : Fin d → ℚ) (hq : q ∈ c.support),
          (fun j ↦ (v (idxOf q hq) j : ℚ)) = q := fun q hq ↦
        (Classical.choose_spec (hmem_idx q hq)).2.2
      have hrest : ∑ j ∈ Finset.univ.erase i, (coeff j : ℚ) * (v j r : ℚ) =
          -∑ q ∈ c.support.attach, (cZ ⟨q.val, hc_supp q.property⟩ : ℚ) * q.val r := by
        have hcoeff_ne : ∀ j ∈ Finset.univ.erase i, (coeff j : ℚ) * (v j r : ℚ) =
            -∑ q ∈ c.support.attach,
              if idxOf q.val q.prop = j then (cZ ⟨q.val, hc_supp q.prop⟩ : ℚ) * q.val r else 0 := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          dsimp only [coeff]
          simp only [hji, ↓reduceIte]
          push_cast
          rw [neg_mul, Finset.sum_mul, neg_inj]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs with hqj
          · rw [← hqj, congrFun (hidx_eq q.val q.property) r]
          · simp
        rw [Finset.sum_congr rfl hcoeff_ne, Finset.sum_neg_distrib, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun q _hq ↦ ?_
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_erase, hidx_ne q.val q.property]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hsplit_i, hrest, hsum_c]
      have hci : coeff i = N := by simp [coeff]
      rw [hci]
      linarith
    ext r
    have hr := congrFun hQ r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
    exact_mod_cast hr
  have hzero := Fintype.linearIndependent_iff.mp hv coeff hcoeff_sum i
  have hci : coeff i = N := by simp [coeff]
  omega

private lemma tendsto_finset_sum_real {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_isCGAP_subseq_compl_subset_liminf
    (r : ℕ) {m : ℕ} (hm : 0 < m)
    (K : ℕ → Set ℝ) (hK : ∀ n, IsCGAP r m (K n))
    (δ : ℕ → ℝ) (_hδ_nn : ∀ n, 0 ≤ δ n) (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    ∃ (Kstar : Set ℝ) (ψ : ℕ → ℕ),
      IsCGAP r m Kstar ∧ StrictMono ψ ∧
      Kstarᶜ ⊆ ⋃ N : ℕ, ⋂ k ≥ N, (closedNhbd (K (ψ k)) (δ (ψ k)))ᶜ := by
  classical
  let B : ℤ := (Nat.floor ((2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) * (m : ℝ)) + 1 : ℤ)
  have hcoord : ∀ n : ℕ, ∃ d : ℕ, HasCoordsBound r m d (K n) :=
    fun n ↦ exists_coords_bound_of_isCGAP r hm (hK n)
  let dSeq : ℕ → Set.Iic r := fun n ↦
    ⟨Classical.choose (hcoord n), (Classical.choose_spec (hcoord n)).1⟩
  obtain ⟨d₀, hd₀_inf⟩ := Finite.exists_infinite_fiber dSeq
  have hd₀_freq : ∃ᶠ n in atTop, dSeq n = d₀ := by
    rw [Filter.frequently_atTop]
    intro N
    have hinf := (Set.infinite_coe_iff.mp hd₀_inf).sdiff (Set.finite_lt_nat N)
    obtain ⟨n, hn_fib, hn_nlt⟩ := hinf.nonempty
    exact ⟨n, Nat.not_lt.mp (by simpa using hn_nlt), hn_fib⟩
  obtain ⟨φ₁, hφ₁_strict, hφ₁_eq⟩ := extraction_of_frequently hd₀_freq
  let d : ℕ := d₀.val
  have hd_le_r : d ≤ r := d₀.property
  have hcoord₁ : ∀ k : ℕ, HasCoordsBound r m d (K (φ₁ k)) := fun k ↦ by
    have hk := Classical.choose_spec (hcoord (φ₁ k))
    have hdeq : Classical.choose (hcoord (φ₁ k)) = d := congrArg Subtype.val (hφ₁_eq k)
    rwa [hdeq] at hk
  let Box : Type := Fin d → Set.Icc (-B) B
  have hBox_spec : ∀ k : ℕ, ∃ (S_box : Finset Box) (h : Fin d → ℝ),
      S_box.card ≤ m ∧
      (0 : Fin d → ℤ) ∈ S_box.image (fun c j ↦ (c j).val) ∧
      (∀ c ∈ S_box.image (fun c' : Box ↦ fun j ↦ (c' j).val),
        -c ∈ S_box.image (fun c' : Box ↦ fun j ↦ (c' j).val)) ∧
      (∀ c : Fin d → ℤ, (fun j ↦ (c j : ℝ)) ∈
        convexHull ℝ ((fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) ''
          ((S_box.image (fun c' : Box ↦ fun j ↦ (c' j).val) : Finset _) : Set _)) →
        c ∈ S_box.image (fun c' : Box ↦ fun j ↦ (c' j).val)) ∧
      K (φ₁ k) = {x : ℝ | ∃ c ∈ S_box.image (fun c' : Box ↦ fun j ↦ (c' j).val),
        x = ∑ j : Fin d, (c j : ℝ) * h j} := by
    intro k
    obtain ⟨_, S_tilde, h, hcard, h0, hsymm, hB, hconv, hKeq⟩ := hcoord₁ k
    let toBox : (c : S_tilde) → Box := fun c j ↦ ⟨c.val j, abs_le.mp (hB c.val c.property j)⟩
    let S_box : Finset Box := Finset.univ.image toBox
    have himg : S_box.image (fun c' : Box ↦ fun j ↦ (c' j).val) = S_tilde := by
      ext c
      simp only [S_box, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨c', hc', rfl⟩, rfl⟩
        exact hc'
      · intro hc
        exact ⟨toBox ⟨c, hc⟩, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨S_box, h, ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      simpa using hcard
    · rwa [himg]
    · rw [himg]; exact hsymm
    · rw [himg]; exact hconv
    · rw [himg]; exact hKeq
  let SSeq : ℕ → Finset Box := fun k ↦ Classical.choose (hBox_spec k)
  obtain ⟨S_box, hS_box_inf⟩ := Finite.exists_infinite_fiber SSeq
  have hS_box_freq : ∃ᶠ k in atTop, SSeq k = S_box := by
    rw [Filter.frequently_atTop]
    intro N
    have hinf := (Set.infinite_coe_iff.mp hS_box_inf).sdiff (Set.finite_lt_nat N)
    obtain ⟨k, hk_fib, hk_nlt⟩ := hinf.nonempty
    exact ⟨k, Nat.not_lt.mp (by simpa using hk_nlt), hk_fib⟩
  obtain ⟨φ₂, hφ₂_strict, hφ₂_eq⟩ := extraction_of_frequently hS_box_freq
  let S₀ : Finset (Fin d → ℤ) := S_box.image (fun c' : Box ↦ fun j ↦ (c' j).val)
  let hSeq : ℕ → (Fin d → ℝ) := fun k ↦ Classical.choose (Classical.choose_spec (hBox_spec (φ₂ k)))
  have hS₀_spec : ∀ k : ℕ,
      S₀.card ≤ m ∧ (0 : Fin d → ℤ) ∈ S₀ ∧ (∀ c ∈ S₀, -c ∈ S₀) ∧
      (∀ c : Fin d → ℤ, (fun j ↦ (c j : ℝ)) ∈
        convexHull ℝ ((fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) '' (S₀ : Set _)) → c ∈ S₀) ∧
      K (φ₁ (φ₂ k)) = {x : ℝ | ∃ c ∈ S₀, x = ∑ j : Fin d, (c j : ℝ) * hSeq k j} := by
    intro k
    have hspec := Classical.choose_spec (Classical.choose_spec (hBox_spec (φ₂ k)))
    have hSeq_eq : Classical.choose (hBox_spec (φ₂ k)) = S_box := hφ₂_eq k
    have h1 : S₀.card ≤ m := Finset.card_image_le.trans (hSeq_eq ▸ hspec.1)
    have h2 : (0 : Fin d → ℤ) ∈ S₀ :=
      (congrArg (fun T : Finset Box ↦
        (0 : Fin d → ℤ) ∈ T.image (fun c' : Box ↦ fun j ↦ (c' j).val)) hSeq_eq).mp hspec.2.1
    have h3 : ∀ c ∈ S₀, -c ∈ S₀ :=
      (congrArg (fun T : Finset Box ↦
        ∀ c ∈ T.image (fun c' : Box ↦ fun j ↦ (c' j).val),
          -c ∈ T.image (fun c' : Box ↦ fun j ↦ (c' j).val)) hSeq_eq).mp hspec.2.2.1
    have h4 : ∀ c : Fin d → ℤ, (fun j ↦ (c j : ℝ)) ∈
        convexHull ℝ ((fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) '' (S₀ : Set _)) → c ∈ S₀ :=
      (congrArg (fun T : Finset Box ↦ ∀ c : Fin d → ℤ, (fun j ↦ (c j : ℝ)) ∈
        convexHull ℝ ((fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) ''
          ((T.image (fun c' : Box ↦ fun j ↦ (c' j).val) : Finset _) : Set _)) →
        c ∈ T.image (fun c' : Box ↦ fun j ↦ (c' j).val)) hSeq_eq).mp hspec.2.2.2.1
    have h5 : K (φ₁ (φ₂ k)) = {x : ℝ | ∃ c ∈ S₀, x = ∑ j : Fin d, (c j : ℝ) * hSeq k j} := by
      have h5' : K (φ₁ (φ₂ k)) = {x : ℝ | ∃ c ∈ (Classical.choose (hBox_spec (φ₂ k))).image
          (fun c' : Box ↦ fun j ↦ (c' j).val), x = ∑ j : Fin d, (c j : ℝ) * hSeq k j} :=
        hspec.2.2.2.2
      exact (congrArg (fun T : Finset Box ↦ K (φ₁ (φ₂ k)) = {x : ℝ | ∃ c ∈
        T.image (fun c' : Box ↦ fun j ↦ (c' j).val), x = ∑ j : Fin d, (c j : ℝ) * hSeq k j})
        hSeq_eq).mp h5'
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨φ₃, hφ₃_strict, hφ₃_dich⟩ :=
    exists_subseq_finset_dichotomy S₀ (fun c k ↦ ∑ j : Fin d, (c j : ℝ) * hSeq k j)
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k))
  have hψ_strict : StrictMono ψ := hφ₁_strict.comp (hφ₂_strict.comp hφ₃_strict)
  let h_final : ℕ → (Fin d → ℝ) := fun k ↦ hSeq (φ₃ k)
  let S_bdd : Finset (Fin d → ℤ) := S₀.filter fun c ↦
    ∃ l : ℝ, Tendsto (fun k ↦ ∑ j : Fin d, (c j : ℝ) * h_final k j) atTop (𝓝 l)
  let xstar : (Fin d → ℤ) → ℝ := fun c ↦
    if h : ∃ l : ℝ, Tendsto (fun k ↦ ∑ j : Fin d, (c j : ℝ) * h_final k j) atTop (𝓝 l)
    then Classical.choose h else 0
  have hxstar_lim : ∀ c,
      (∃ l : ℝ, Tendsto (fun k ↦ ∑ j : Fin d, (c j : ℝ) * h_final k j) atTop (𝓝 l)) →
      Tendsto (fun k ↦ ∑ j : Fin d, (c j : ℝ) * h_final k j) atTop (𝓝 (xstar c)) := by
    intro c hc
    simp only [xstar, hc, ↓reduceDIte]
    exact Classical.choose_spec hc
  have h0_bdd : (0 : Fin d → ℤ) ∈ S_bdd := by
    rw [Finset.mem_filter]
    exact ⟨(hS₀_spec 0).2.1, 0, by simp⟩
  have h_bdd_symm : ∀ c ∈ S_bdd, -c ∈ S_bdd := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨(hS₀_spec 0).2.2.1 c hc.1, -xstar c, ?_⟩
    have hlim := (hxstar_lim c hc.2).neg
    simpa [Finset.sum_neg_distrib] using hlim
  let S_bdd_Q : Set (Fin d → ℚ) :=
    (fun c : Fin d → ℤ ↦ fun j ↦ (c j : ℚ)) '' (S_bdd : Set _)
  let W_Q : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ S_bdd_Q
  have hconv_bdd : ∀ c : Fin d → ℤ,
      (fun j ↦ (c j : ℝ)) ∈
        convexHull ℝ ((fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) '' (S_bdd : Set _)) →
      c ∈ S_bdd := by
    intro c hc_conv
    have hc_S₀ : c ∈ S₀ := (hS₀_spec 0).2.2.2.1 c
      (convexHull_mono (Set.image_mono (Finset.filter_subset _ _)) hc_conv)
    have hc_spanR : (fun j ↦ (c j : ℝ)) ∈
        Submodule.span ℝ ((fun q : Fin d → ℚ ↦ fun j ↦ (q j : ℝ)) '' S_bdd_Q) := by
      refine convexHull_min (fun x hx ↦ Submodule.subset_span ?_) (Submodule.convex _) hc_conv
      rcases hx with ⟨c', hc', rfl⟩
      exact ⟨fun j ↦ (c' j : ℚ), ⟨c', hc', rfl⟩, by ext j; simp⟩
    have hc_WQ : (fun j ↦ (c j : ℚ)) ∈ W_Q :=
      rat_cast_mem_span_rat_of_mem_span_real S_bdd_Q hc_spanR
    rw [Finset.mem_filter]
    refine ⟨hc_S₀, ?_⟩
    rw [Submodule.mem_span_set] at hc_WQ
    obtain ⟨q, hq_supp, hq_sum⟩ := hc_WQ
    refine ⟨∑ a ∈ q.support, (q a : ℝ) *
      (if ha : a ∈ S_bdd_Q then xstar (Classical.choose ha) else 0), ?_⟩
    have hsum_eq : ∀ k : ℕ, ∑ j : Fin d, (c j : ℝ) * h_final k j =
        ∑ a ∈ q.support, (q a : ℝ) *
          ∑ j : Fin d, ((a j : ℝ) * h_final k j) := fun k ↦ by
      have hcj : ∀ j : Fin d, (c j : ℝ) = ∑ a ∈ q.support, (q a : ℝ) * (a j : ℝ) := fun j ↦ by
        have hqj := congrFun hq_sum j
        rw [Finsupp.sum] at hqj
        have hsum_q : ∑ a ∈ q.support, q a * a j = c j := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hqj
        have hqj' : ((∑ a ∈ q.support, q a * a j : ℚ) : ℝ) = ((c j : ℚ) : ℝ) :=
          congrArg Rat.cast hsum_q
        push_cast at hqj'
        exact hqj'.symm
      simp_rw [hcj, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum]
    simp_rw [hsum_eq]
    refine tendsto_finset_sum_real q.support fun a ha ↦ ?_
    have ha_Q : a ∈ S_bdd_Q := hq_supp ha
    have hspec := Classical.choose_spec ha_Q
    have hce : ∀ j, ((Classical.choose ha_Q j : ℤ) : ℝ) = (a j : ℝ) := fun j ↦ by
      exact_mod_cast congrFun hspec.2 j
    have hlim_a : Tendsto (fun k ↦ ∑ j : Fin d, (a j : ℝ) * h_final k j) atTop
        (𝓝 (xstar (Classical.choose ha_Q))) := by
      have hfn : (fun k ↦ ∑ j : Fin d, (a j : ℝ) * h_final k j) =
          (fun k ↦ ∑ j : Fin d, ((Classical.choose ha_Q j : ℤ) : ℝ) * h_final k j) := by
        ext k; exact Finset.sum_congr rfl fun j _ ↦ by rw [hce j]
      rw [hfn]
      exact hxstar_lim _ (Finset.mem_filter.mp hspec.1).2
    simpa [ha_Q] using hlim_a.const_mul (q a : ℝ)
  let L' : Submodule ℤ (Fin d → ℤ) :=
    { carrier := {c | (fun j ↦ (c j : ℚ)) ∈ W_Q}
      zero_mem' := by
        change (fun j ↦ ((0 : Fin d → ℤ) j : ℚ)) ∈ W_Q
        rw [show (fun j ↦ ((0 : Fin d → ℤ) j : ℚ)) = 0 from by ext j; simp]
        exact W_Q.zero_mem
      add_mem' := fun {a b} ha hb ↦ by
        change (fun j ↦ ((a + b) j : ℚ)) ∈ W_Q
        rw [show (fun j ↦ ((a + b) j : ℚ)) =
          (fun j ↦ (a j : ℚ)) + (fun j ↦ (b j : ℚ)) from by ext j; simp]
        exact W_Q.add_mem ha hb
      smul_mem' := fun k {x} ha ↦ by
        change (fun j ↦ ((k • x) j : ℚ)) ∈ W_Q
        rw [show (fun j ↦ ((k • x) j : ℚ)) = (k : ℚ) • (fun j ↦ (x j : ℚ)) from by ext j; simp]
        exact W_Q.smul_mem (k : ℚ) ha }
  have hL'_lim : ∀ c ∈ L',
      Tendsto (fun k ↦ ∑ j : Fin d, (c j : ℝ) * h_final k j) atTop (𝓝 (xstar c)) := by
    intro c hc
    have hc_WQ : (fun j ↦ (c j : ℚ)) ∈ W_Q := hc
    rw [Submodule.mem_span_set] at hc_WQ
    obtain ⟨q, hq_supp, hq_sum⟩ := hc_WQ
    refine hxstar_lim c ⟨∑ a ∈ q.support, (q a : ℝ) *
      (if ha : a ∈ S_bdd_Q then xstar (Classical.choose ha) else 0), ?_⟩
    have hsum_eq : ∀ k : ℕ, ∑ j : Fin d, (c j : ℝ) * h_final k j =
        ∑ a ∈ q.support, (q a : ℝ) * ∑ j : Fin d, (a j : ℝ) * h_final k j := fun k ↦ by
      have hcj : ∀ j : Fin d, (c j : ℝ) = ∑ a ∈ q.support, (q a : ℝ) * (a j : ℝ) := fun j ↦ by
        have hqj := congrFun hq_sum j
        rw [Finsupp.sum] at hqj
        have hsum_q : ∑ a ∈ q.support, q a * a j = c j := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hqj
        have hqj' : ((∑ a ∈ q.support, q a * a j : ℚ) : ℝ) = ((c j : ℚ) : ℝ) :=
          congrArg Rat.cast hsum_q
        push_cast at hqj'
        exact hqj'.symm
      simp_rw [hcj, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum]
    simp_rw [hsum_eq]
    refine tendsto_finset_sum_real q.support fun a ha ↦ ?_
    have ha_Q : a ∈ S_bdd_Q := hq_supp ha
    have hspec := Classical.choose_spec ha_Q
    have hce : ∀ j, ((Classical.choose ha_Q j : ℤ) : ℝ) = (a j : ℝ) := fun j ↦ by
      exact_mod_cast congrFun hspec.2 j
    have hlim_a : Tendsto (fun k ↦ ∑ j : Fin d, (a j : ℝ) * h_final k j) atTop
        (𝓝 (xstar (Classical.choose ha_Q))) := by
      have hfn : (fun k ↦ ∑ j : Fin d, (a j : ℝ) * h_final k j) =
          (fun k ↦ ∑ j : Fin d, ((Classical.choose ha_Q j : ℤ) : ℝ) * h_final k j) := by
        ext k; exact Finset.sum_congr rfl fun j _ ↦ by rw [hce j]
      rw [hfn]
      exact hxstar_lim _ (Finset.mem_filter.mp hspec.1).2
    simpa [ha_Q] using hlim_a.const_mul (q a : ℝ)
  have hS_bdd_sub_L' : ∀ c ∈ S_bdd, c ∈ L' := fun c hc ↦
    Submodule.subset_span ⟨c, Finset.mem_coe.mpr hc, rfl⟩
  let _ : Module.Finite ℤ L' := inferInstance
  let _ : Module.Free ℤ L' := Module.free_of_finite_type_torsion_free'
  let b' := Module.Free.chooseBasis ℤ L'
  let ι := Module.Free.ChooseBasisIndex ℤ L'
  let _ : Fintype ι := Fintype.ofFinite ι
  let d' : ℕ := Fintype.card ι
  have hd'_le_d : d' ≤ d := by
    have hfin := Submodule.finrank_le L'
    rw [Module.finrank_eq_card_basis b', Module.finrank_pi ℤ] at hfin
    simpa [d'] using hfin
  have hd'_le_r : d' ≤ r := hd'_le_d.trans hd_le_r
  let bFin : Module.Basis (Fin d') ℤ L' := b'.reindex (Fintype.equivFin ι)
  let gstar : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j : Fin r ↦
    if hj : (j : ℕ) < d' then xstar (bFin ⟨j, hj⟩).val else 0
  let embedR : (Fin d' → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun y ↦ WithLp.toLp 2 fun j : Fin r ↦ if hj : (j : ℕ) < d' then y ⟨j, hj⟩ else 0
      map_add' := fun y₁ y₂ ↦ by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c y ↦ by ext j; dsimp; split_ifs <;> simp }
  have hembedR_inj : Function.Injective embedR := by
    intro y₁ y₂ hy
    ext i
    have hj :=
      congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hd'_le_r⟩) hy
    simpa [embedR, i.isLt] using hj
  let pts : Set (Fin d' → ℝ) :=
    (fun c : S_bdd ↦ fun i : Fin d' ↦ (bFin.repr ⟨c.val, hS_bdd_sub_L' c.val c.property⟩ i : ℝ)) ''
      Set.univ
  have hpts_fin : pts.Finite := (Set.finite_univ.image _)
  let Vstar : Set (EuclideanSpace ℝ (Fin r)) := convexHull ℝ (embedR '' pts)
  have hVstar_closed : IsClosed Vstar :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (hpts_fin.image embedR)).isClosed
  have hVstar_conv : Convex ℝ Vstar := convex_convexHull ℝ _
  have hVstar_symm : ∀ x ∈ Vstar, -x ∈ Vstar := by
    intro x hx
    let negL : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) := -LinearMap.id
    have hneg_img : negL.toAffineMap '' (embedR '' pts) ⊆ embedR '' pts := by
      rintro _ ⟨_, ⟨_, ⟨c, _, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨⟨-c.val, h_bdd_symm c.val c.property⟩, Set.mem_univ _, rfl⟩, ?_⟩
      ext j
      dsimp [negL, embedR]
      split_ifs with hj
      · have heq : (⟨-c.val, hS_bdd_sub_L' (-c.val) (h_bdd_symm c.val c.property)⟩ : L') =
            -⟨c.val, hS_bdd_sub_L' c.val c.property⟩ := rfl
        rw [heq, map_neg]
        simp
      · simp
    have hmem : negL.toAffineMap x ∈ negL.toAffineMap '' convexHull ℝ (embedR '' pts) :=
      ⟨x, hx, rfl⟩
    rw [AffineMap.image_convexHull] at hmem
    exact convexHull_mono hneg_img hmem
  have h0Vstar : (0 : EuclideanSpace ℝ (Fin r)) ∈ Vstar := by
    refine subset_convexHull ℝ _ ⟨0, ⟨⟨0, h0_bdd⟩, Set.mem_univ _, ?_⟩, map_zero embedR⟩
    ext i
    dsimp only
    have heq : (⟨(0 : Fin d → ℤ), hS_bdd_sub_L' 0 h0_bdd⟩ : L') = 0 := rfl
    rw [heq, map_zero]
    simp
  have hVstar_lat : {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ Vstar} =
      (fun c : S_bdd ↦ fun j : Fin r ↦
        if hj : (j : ℕ) < d' then bFin.repr ⟨c.val, hS_bdd_sub_L' c.val c.prop⟩ ⟨j, hj⟩ else 0) ''
        Set.univ := by
    ext ν
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro hν
      have hsub_span : Vstar ⊆ Set.range embedR := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
        · exact (LinearMap.range embedR).convex
      have hrange : WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ Set.range embedR := hsub_span hν
      have hν_tail : ∀ j : Fin r, ¬ (j : ℕ) < d' → ν j = 0 := by
        intro j hj
        obtain ⟨y, hy⟩ := hrange
        have hjj := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) hy
        simp only [embedR, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          hj, ↓reduceDIte] at hjj
        exact Int.cast_eq_zero.mp hjj.symm
      let μ : Fin d' → ℤ := fun i ↦ ν ⟨i.val, lt_of_lt_of_le i.isLt hd'_le_r⟩
      have hν_eq_embed : WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) =
          embedR (fun i ↦ (μ i : ℝ)) := by
        ext j; dsimp [embedR, μ]
        split_ifs with hj
        · rfl
        · simp [hν_tail j hj]
      have hμ_hull : (fun i : Fin d' ↦ (μ i : ℝ)) ∈ convexHull ℝ pts := by
        have himg : embedR.toAffineMap '' convexHull ℝ pts = Vstar :=
          AffineMap.image_convexHull embedR.toAffineMap pts
        rw [hν_eq_embed, ← himg] at hν
        obtain ⟨y, hy, hy_eq⟩ := hν
        rwa [← hembedR_inj hy_eq]
      let Ψ : (Fin d' → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
        { toFun := fun y ↦ ∑ i : Fin d', y i • (fun j : Fin d ↦ ((bFin i).val j : ℝ))
          map_add' := fun y₁ y₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r y ↦ by simp [Finset.smul_sum, smul_smul] }
      have _hΨ_inj : Function.Injective Ψ := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        have hli := rat_linearIndependent_cast_real (fun i ↦ (bFin i).val)
          (bFin.linearIndependent.map' L'.subtype (Submodule.ker_subtype L'))
        have h0 := (Fintype.linearIndependent_iff.mp hli) y hy
        ext i; exact h0 i
      let c : L' := ∑ i : Fin d', μ i • bFin i
      have hc_Ψ : Ψ (fun i ↦ (μ i : ℝ)) = fun j : Fin d ↦ (c.val j : ℝ) := by
        ext j
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, c, Submodule.coe_sum, Submodule.coe_smul_of_tower, Int.cast_sum,
          Int.cast_mul]
      have hc_hull : (fun j : Fin d ↦ (c.val j : ℝ)) ∈
          convexHull ℝ ((fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) '' (S_bdd : Set _)) := by
        have hmem_img : Ψ.toAffineMap (fun i ↦ (μ i : ℝ)) ∈ Ψ.toAffineMap '' convexHull ℝ pts :=
          ⟨_, hμ_hull, rfl⟩
        rw [AffineMap.image_convexHull] at hmem_img
        have hpts_img : Ψ.toAffineMap '' pts ⊆
            (fun c' : Fin d → ℤ ↦ fun j ↦ (c' j : ℝ)) '' (S_bdd : Set _) := by
          rintro _ ⟨_, ⟨c', _, rfl⟩, rfl⟩
          refine ⟨c'.val, c'.property, ?_⟩
          ext j
          have hrep :=
            congrArg Subtype.val (bFin.sum_repr ⟨c'.val, hS_bdd_sub_L' c'.val c'.property⟩)
          have hrep_j := congrFun hrep j
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] at hrep_j
          simp only [Ψ, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast hrep_j.symm
        have hmem_target := convexHull_mono hpts_img hmem_img
        simpa [← hc_Ψ] using hmem_target
      have hc_mem_S_bdd : c.val ∈ S_bdd := hconv_bdd c.val hc_hull
      have hμ_eq : μ = bFin.repr ⟨c.val, hS_bdd_sub_L' c.val hc_mem_S_bdd⟩ := by
        ext i
        have hrep := bFin.repr_sum_self μ
        change μ i = (bFin.repr c) i
        rw [hrep]
      refine ⟨⟨c.val, hc_mem_S_bdd⟩, ?_⟩
      ext j
      split_ifs with hj
      · rw [← hμ_eq]
      · exact (hν_tail j hj).symm
    · rintro ⟨c, rfl⟩
      refine subset_convexHull ℝ _ ⟨_, ⟨c, Set.mem_univ _, rfl⟩, ?_⟩
      ext j; dsimp [embedR]; split_ifs <;> simp
  let Kstar : Set ℝ := {x : ℝ | ∃ ν : Fin r → ℤ,
    WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ Vstar ∧ x = ∑ j : Fin r, (ν j : ℝ) * gstar j}
  have hKstar_CGAP : IsCGAP r m Kstar := by
    refine ⟨gstar, Vstar, hVstar_closed, hVstar_conv, hVstar_symm, h0Vstar, ?_, ?_, rfl⟩
    · rw [hVstar_lat]; exact Set.finite_univ.image _
    · rw [hVstar_lat]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hS₀_spec 0).1
  have hxstar_eq_sum : ∀ c (hc : c ∈ S_bdd),
      xstar c = ∑ j : Fin r,
        ((if hj : (j : ℕ) < d' then bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ ⟨j, hj⟩ else 0 : ℤ) : ℝ) *
          gstar j := by
    intro c hc
    have hc_repr : c = ∑ i : Fin d', (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ i) • (bFin i).val := by
      have hsr := (congrArg Subtype.val (bFin.sum_repr ⟨c, hS_bdd_sub_L' c hc⟩)).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hsr
    have hxstar_lin : xstar c =
        ∑ i : Fin d', (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ i : ℝ) * xstar (bFin i).val := by
      have hlim1 := hL'_lim c (hS_bdd_sub_L' c hc)
      have hlim2 : Tendsto (fun k ↦ ∑ i : Fin d',
          (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ i : ℝ) *
            ∑ j : Fin d, ((bFin i).val j : ℝ) * h_final k j) atTop
          (𝓝 (∑ i : Fin d', (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ i : ℝ) *
            xstar (bFin i).val)) :=
        tendsto_finset_sum_real _ fun i _ ↦ (hL'_lim (bFin i).val (bFin i).property).const_mul _
      have hfun_eq : ∀ k : ℕ, ∑ j : Fin d, (c j : ℝ) * h_final k j =
          ∑ i : Fin d', (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ i : ℝ) *
            ∑ j : Fin d, ((bFin i).val j : ℝ) * h_final k j := fun k ↦ by
        conv_lhs => rw [hc_repr]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
          Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
      simp_rw [hfun_eq] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    rw [hxstar_lin]
    have hterm : ∀ j : Fin r,
        ((if hj : (j : ℕ) < d' then bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ ⟨j, hj⟩ else 0 : ℤ) : ℝ) *
          gstar j =
        if hj : (j : ℕ) < d' then
          (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ ⟨j, hj⟩ : ℝ) * xstar (bFin ⟨j, hj⟩).val else 0 := by
      intro j; dsimp [gstar]; split_ifs <;> simp
    simp_rw [hterm]
    have hsum_r : ∑ j : Fin r,
        (if hj : (j : ℕ) < d' then
          (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ ⟨j, hj⟩ : ℝ) * xstar (bFin ⟨j, hj⟩).val else 0) =
        ∑ i : Fin d', (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ i : ℝ) * xstar (bFin i).val := by
      rw [Fin.sum_univ_eq_sum_range (fun n ↦
        if hn : n < d' then (bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ ⟨n, hn⟩ : ℝ) *
          xstar (bFin ⟨n, hn⟩).val else 0) r,
        ← Finset.sum_subset (Finset.range_mono hd'_le_r) (fun n _ hn ↦ by
          have : ¬ n < d' := by simpa using hn
          simp [this]),
        ← Fin.sum_univ_eq_sum_range _ d']
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    exact hsum_r.symm
  have hKstar_eq : Kstar = xstar '' (S_bdd : Set _) := by
    ext x
    simp only [Kstar, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      have hν_lat : ν ∈ {ν' : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν' j : ℝ)) ∈ Vstar} := hν
      rw [hVstar_lat] at hν_lat
      obtain ⟨c, _, rfl⟩ := hν_lat
      refine ⟨c.val, c.property, ?_⟩
      dsimp only
      exact hxstar_eq_sum c.val c.property
    · rintro ⟨c, hc, rfl⟩
      have hν_lat : (fun j : Fin r ↦
          if hj : (j : ℕ) < d' then bFin.repr ⟨c, hS_bdd_sub_L' c hc⟩ ⟨j, hj⟩ else 0) ∈
          {ν' : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν' j : ℝ)) ∈ Vstar} := by
        rw [hVstar_lat]
        exact ⟨⟨c, hc⟩, Set.mem_univ _, rfl⟩
      exact ⟨_, hν_lat, hxstar_eq_sum c hc⟩
  refine ⟨Kstar, ψ, hKstar_CGAP, hψ_strict, fun x hx ↦ ?_⟩
  have hx_not_bdd : ∀ c ∈ S_bdd, x ≠ xstar c := fun c hc h ↦
    hx (hKstar_eq ▸ ⟨c, hc, h.symm⟩)
  have hevent_c : ∀ c ∈ S₀, ∀ᶠ k in atTop,
      δ (ψ k) < |x - ∑ j : Fin d, (c j : ℝ) * h_final k j| := by
    intro c hc
    by_cases hcb : c ∈ S_bdd
    · have hlim := hxstar_lim c (Finset.mem_filter.mp hcb).2
      have hne : x ≠ xstar c := hx_not_bdd c hcb
      have hpos : 0 < |x - xstar c| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have h1 : ∀ᶠ k in atTop,
          |x - xstar c| / 2 < |x - ∑ j : Fin d, (c j : ℝ) * h_final k j| := by
        have := ((tendsto_const_nhds (x := x)).sub hlim).abs
        exact this.eventually (Ioi_mem_nhds (by linarith))
      have h2 : ∀ᶠ k in atTop, δ (ψ k) < |x - xstar c| / 2 :=
        (hδ_lim.comp hψ_strict.tendsto_atTop).eventually (Iio_mem_nhds (by linarith))
      filter_upwards [h1, h2] with k hk1 hk2 using hk2.trans hk1
    · have htop : Tendsto (fun k ↦ |∑ j : Fin d, (c j : ℝ) * h_final k j|) atTop atTop := by
        rcases hφ₃_dich c hc with hconv | hinf
        · exact False.elim (hcb (Finset.mem_filter.mpr ⟨hc, hconv⟩))
        · exact hinf
      have h1 : ∀ᶠ k in atTop, |x| + 1 < |∑ j : Fin d, (c j : ℝ) * h_final k j| :=
        htop.eventually_gt_atTop (|x| + 1)
      have h2 : ∀ᶠ k in atTop, δ (ψ k) < 1 :=
        (hδ_lim.comp hψ_strict.tendsto_atTop).eventually (Iio_mem_nhds zero_lt_one)
      filter_upwards [h1, h2] with k hk1 hk2
      have htri := abs_sub_le (∑ j : Fin d, (c j : ℝ) * h_final k j) x 0
      rw [sub_zero, sub_zero, abs_sub_comm _ x] at htri
      linarith
  have hevent_all : ∀ᶠ k in atTop, ∀ c ∈ S₀,
      δ (ψ k) < |x - ∑ j : Fin d, (c j : ℝ) * h_final k j| :=
    (Finset.eventually_all S₀).mpr hevent_c
  rw [eventually_atTop] at hevent_all
  obtain ⟨N, hN⟩ := hevent_all
  refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun k hk hmem ↦ ?_⟩
  rw [mem_closedNhbd_iff] at hmem
  obtain ⟨y, hyK, hy_dist⟩ := hmem
  have hy_mem : y ∈ K (φ₁ (φ₂ (φ₃ k))) := hyK
  rw [(hS₀_spec (φ₃ k)).2.2.2.2] at hy_mem
  obtain ⟨c, hcS₀, rfl⟩ := hy_mem
  have hlt := hN k hk c hcS₀
  linarith

/-- Zero-scale lower semicontinuity and right-continuity of Arak's CGAP tail functional
$\beta_{r,m}(W, \tau)$: for any probability measure `W` on `ℝ`, `r : ℕ`, `0 < m`, and sequence
`τ : ℕ → ℝ` with `0 < τ n` and `τ n → 0`,
`arakBeta r m W 0 ≤ liminf (fun n ↦ arakBeta r m W (τ n)) atTop` and
`Tendsto (fun n ↦ arakBeta r m W (τ n)) atTop (𝓝 (arakBeta r m W 0))`. -/
theorem arakBeta_zero_le_liminf (r : ℕ) {m : ℕ} (hm : 0 < m)
    (W : Measure ℝ) [IsProbabilityMeasure W]
    {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 < τ n) (hτ_lim : Tendsto τ atTop (𝓝 0)) :
    arakBeta r m W 0 ≤ Filter.liminf (fun n ↦ arakBeta r m W (τ n)) atTop ∧
      Tendsto (fun n ↦ arakBeta r m W (τ n)) atTop (𝓝 (arakBeta r m W 0)) := by
  let f : ℕ → ℝ := fun n ↦ arakBeta r m W (τ n)
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ arakBeta_nonneg r m W (τ n)
  have hf_le : ∀ n, f n ≤ arakBeta r m W 0 := fun n ↦
    arakBeta_anti_tau r hm W (hτ_pos n).le
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hf_nn)⟩
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ (hf_le n).trans
      ((arakBeta_le_of_isCGAP (isCGAP_singleton_zero r hm) W 0).trans
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)))⟩
  have hliminf : arakBeta r m W 0 ≤ Filter.liminf f atTop := by
    by_contra hlt
    push Not at hlt
    let L : ℝ := (Filter.liminf f atTop + arakBeta r m W 0) / 2
    have hL_gt : Filter.liminf f atTop < L := by dsimp [L]; linarith
    have hL_lt : L < arakBeta r m W 0 := by dsimp [L]; linarith
    have hfreq : ∃ᶠ n in atTop, f n < L :=
      Filter.frequently_lt_of_liminf_lt hbdd_above.isCoboundedUnder_ge hL_gt
    obtain ⟨φ, hφ_strict, hφ_lt⟩ := extraction_of_frequently hfreq
    have hK_ex : ∀ k : ℕ, ∃ K : Set ℝ, IsCGAP r m K ∧
        W.real (closedNhbd K (τ (φ k)))ᶜ < L :=
      fun k ↦ exists_isCGAP_measureReal_compl_lt hm (hφ_lt k)
    let Kseq : ℕ → Set ℝ := fun k ↦ Classical.choose (hK_ex k)
    have hKseq : ∀ k, IsCGAP r m (Kseq k) ∧ W.real (closedNhbd (Kseq k) (τ (φ k)))ᶜ < L :=
      fun k ↦ Classical.choose_spec (hK_ex k)
    obtain ⟨Kstar, ψ, hKstar, _, hcompl_sub⟩ :=
      exists_isCGAP_subseq_compl_subset_liminf r hm Kseq (fun k ↦ (hKseq k).1)
        (fun k ↦ τ (φ k)) (fun k ↦ (hτ_pos (φ k)).le) (hτ_lim.comp hφ_strict.tendsto_atTop)
    let A : ℕ → Set ℝ := fun k ↦ (closedNhbd (Kseq (ψ k)) (τ (φ (ψ k))))ᶜ
    let B : ℕ → Set ℝ := fun N ↦ ⋂ k ≥ N, A k
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
      (measurableSet_closedNhbd_of_finite (hKseq (ψ k)).1.finite _).compl
    have _hB_meas : ∀ N, MeasurableSet (B N) := fun N ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ hA_meas k
    have hB_mono : Monotone B := fun N₁ N₂ hN x hx ↦ by
      simp only [B, Set.mem_iInter] at hx ⊢
      intro k hk; exact hx k (hN.trans hk)
    have hW_BN : ∀ N, W (B N) ≤ ENNReal.ofReal L := fun N ↦ by
      have hBN_sub : B N ⊆ A N := fun x hx ↦ Set.mem_iInter₂.mp hx N le_rfl
      refine (measure_mono hBN_sub).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top W _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hKseq (ψ N)).2.le
    have hW_union : W (⋃ N, B N) ≤ ENNReal.ofReal L := by
      rw [hB_mono.measure_iUnion]
      exact iSup_le hW_BN
    have hKstar_compl : (closedNhbd Kstar 0)ᶜ = Kstarᶜ := by
      ext x; simp [mem_closedNhbd_iff, sub_eq_zero]
    have hW_Kstar : W.real (closedNhbd Kstar 0)ᶜ ≤ L := by
      rw [hKstar_compl, measureReal_def]
      have hle : W Kstarᶜ ≤ ENNReal.ofReal L := (measure_mono hcompl_sub).trans hW_union
      exact ENNReal.toReal_le_of_le_ofReal (le_trans (hf_nn (φ 0)) (hφ_lt 0).le) hle
    have hcontra : arakBeta r m W 0 ≤ L := (arakBeta_le_of_isCGAP hKstar W 0).trans hW_Kstar
    linarith
  refine ⟨hliminf, ?_⟩
  have hlimsup : Filter.limsup f atTop ≤ arakBeta r m W 0 :=
    Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le (Eventually.of_forall hf_le)
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hbdd_above hbdd_below

end ZeroScaleContinuity

end PaperLib.ProbabilityTheory

end
