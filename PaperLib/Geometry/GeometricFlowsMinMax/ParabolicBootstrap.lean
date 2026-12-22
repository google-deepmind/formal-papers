module

public import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicJets

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Local Joint Smoothness Bootstrap for Diagonal Quasilinear Parabolic Systems

This module proves that any local `ParabolicC2HolderSpace α` (`0 < α < 1`) solution `u` of a
uniformly elliptic diagonal quasilinear parabolic system
`∂_t u_k - ∑_{p,q} A_{pq}(x, u) ∂_p ∂_q u_k = F_k(x, u, ∇u)` on `U × [t₀, t₁]` with
smooth coefficients `A`, smooth lower-order nonlinearity `F`, and smooth initial data `u(·, t₀)`
is jointly smooth (`ContDiffOn ℝ ∞`) on `U × [t₀, t₁]`.
-/

public noncomputable section

open Set Filter Topology TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace TauCeti

/-! ### 3. Step A: Inductive Spatial Regularity Bootstrap -/

section SpatialBootstrap

variable {n : ℕ} {ι_sys : Type*} [Fintype ι_sys]

/-- Differentiated smooth RHS `Φ_{r+1}` constructed from `A` and `Φ_r`. -/
private def phiNext
    (A : EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ) → Fin n → Fin n → ℝ)
    {r : ℕ} (Φ_r : (k : ι_sys) → (Fin r → Fin n) →
      EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 1) → ℝ)
    (k : ι_sys) (γ' : Fin (r + 1) → Fin n)
    (z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2)) : ℝ :=
  let i := γ' 0
  let γ := Fin.tail γ'
  fderiv ℝ (Φ_r k γ) (z.1, jetTruncL (r + 1) z.2)
      (EuclideanSpace.single i 1, jetShiftL i (r + 1) z.2) +
    ∑ p : Fin n, ∑ q : Fin n,
      fderiv ℝ (fun w ↦ A w p q) (z.1, jetBaseL (r + 2) z.2)
        (EuclideanSpace.single i 1, jetGradL i (r + 1) z.2) *
        jetCoordL ⟨r + 2, Nat.lt_succ_self _⟩ k (Fin.cons p (Fin.cons q γ)) z.2

private theorem contDiffOn_phiNext
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Ω : Set (ι_sys → ℝ)} (hΩ : IsOpen Ω)
    (A : EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ) → Fin n → Fin n → ℝ)
    (hA_smooth : ∀ p q, ContDiffOn ℝ ∞ (fun z ↦ A z p q) (U ×ˢ Ω))
    {r : ℕ} (Φ_r : (k : ι_sys) → (Fin r → Fin n) →
      EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 1) → ℝ)
    (hΦr_sm : ∀ k γ, ContDiffOn ℝ ∞ (Φ_r k γ) (U ×ˢ jetDom n Ω (r + 1)))
    (k : ι_sys) (γ' : Fin (r + 1) → Fin n) :
    ContDiffOn ℝ ∞ (phiNext A Φ_r k γ') (U ×ˢ jetDom n Ω (r + 2)) := by
  let i := γ' 0
  let γ := Fin.tail γ'
  have hdom1 : IsOpen (U ×ˢ jetDom n Ω (r + 1)) := hU.prod (isOpen_jetDom hΩ (r + 1))
  have hdomA : IsOpen (U ×ˢ Ω) := hU.prod hΩ
  have htr : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2) ↦
        (z.1, jetTruncL (n := n) (ι_sys := ι_sys) (r + 1) z.2)) :=
    contDiff_fst.prodMk
      ((jetTruncL (n := n) (ι_sys := ι_sys) (r + 1)).contDiff.comp contDiff_snd)
  have hsh : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2) ↦
        (EuclideanSpace.single i (1 : ℝ),
          jetShiftL (n := n) (ι_sys := ι_sys) i (r + 1) z.2)) :=
    contDiff_const.prodMk
      ((jetShiftL (n := n) (ι_sys := ι_sys) i (r + 1)).contDiff.comp contDiff_snd)
  have hdΦ : ContDiffOn ℝ ∞ (fderiv ℝ (Φ_r k γ)) (U ×ˢ jetDom n Ω (r + 1)) := by
    refine ((hΦr_sm k γ).fderivWithin hdom1.uniqueDiffOn (m := ∞) (by simp)).congr
      fun z hz ↦ ?_
    rw [fderivWithin_of_isOpen hdom1 hz]
  have hterm1 : ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2) ↦
        fderiv ℝ (Φ_r k γ) (z.1, jetTruncL (r + 1) z.2)
          (EuclideanSpace.single i 1, jetShiftL i (r + 1) z.2))
      (U ×ˢ jetDom n Ω (r + 2)) := by
    have hcomp : ContDiffOn ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2) ↦
          fderiv ℝ (Φ_r k γ) (z.1, jetTruncL (r + 1) z.2))
        (U ×ˢ jetDom n Ω (r + 2)) :=
      hdΦ.comp htr.contDiffOn fun z hz ↦
        ⟨hz.1, (jetTruncL_mem_jetDom_iff (r + 1) z.2).2 hz.2⟩
    exact hcomp.clm_apply hsh.contDiffOn
  have hbase : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2) ↦
        (z.1, jetBaseL (n := n) (ι_sys := ι_sys) (r + 2) z.2)) :=
    contDiff_fst.prodMk
      ((jetBaseL (n := n) (ι_sys := ι_sys) (r + 2)).contDiff.comp contDiff_snd)
  have hgrad : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2) ↦
        (EuclideanSpace.single i (1 : ℝ),
          jetGradL (n := n) (ι_sys := ι_sys) i (r + 1) z.2)) :=
    contDiff_const.prodMk
      ((jetGradL (n := n) (ι_sys := ι_sys) i (r + 1)).contDiff.comp contDiff_snd)
  have hterm2 : ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2) ↦
        ∑ p : Fin n, ∑ q : Fin n,
          fderiv ℝ (fun w ↦ A w p q) (z.1, jetBaseL (r + 2) z.2)
            (EuclideanSpace.single i 1, jetGradL i (r + 1) z.2) *
            jetCoordL ⟨r + 2, Nat.lt_succ_self _⟩ k (Fin.cons p (Fin.cons q γ)) z.2)
      (U ×ˢ jetDom n Ω (r + 2)) := by
    refine ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q _ ↦ ?_
    have hdA : ContDiffOn ℝ ∞ (fderiv ℝ (fun w ↦ A w p q)) (U ×ˢ Ω) := by
      refine ((hA_smooth p q).fderivWithin hdomA.uniqueDiffOn (m := ∞) (by simp)).congr
        fun z hz ↦ ?_
      rw [fderivWithin_of_isOpen hdomA hz]
    have hcompA : ContDiffOn ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 2) ↦
          fderiv ℝ (fun w ↦ A w p q) (z.1, jetBaseL (r + 2) z.2))
        (U ×ˢ jetDom n Ω (r + 2)) :=
      hdA.comp hbase.contDiffOn fun z hz ↦
        ⟨hz.1, (jetBaseL_mem_iff (r + 2) z.2).2 hz.2⟩
    exact (hcompA.clm_apply hgrad.contDiffOn).mul
      ((jetCoordL (n := n) (ι_sys := ι_sys) ⟨r + 2, Nat.lt_succ_self _⟩ k
        (Fin.cons p (Fin.cons q γ))).contDiff.comp contDiff_snd).contDiffOn
  exact hterm1.add hterm2

/-- Global `HolderSpace` lifts `J_ψ` and `dJ_ψ` of the `(r + 1)`-jet and its `e_i`-derivative. -/
private theorem spatial_bootstrap_jet_lifts
    {α_r : ℝ≥0} (hαr1 : α_r < 1) {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (u : ι_sys → slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ → ℝ)
    (r : ℕ)
    (hcut_r : ∀ (s : ℕ), s ≤ r → ∀ (k : ι_sys) (γ : Fin s → Fin n)
      (χ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∃ w : ParabolicC2HolderSpace α_r (EuclideanSpace ℝ (Fin n)) ℝ ht,
        ∀ x t, w (slabMk x t) =
          χ x * spatialPartialDeriv n s γ (fun y ↦ u k (slabMk y t)) x)
    (ψ' : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ' : ContDiff ℝ ∞ ψ') (hψ's : HasCompactSupport ψ') (hψ'U : tsupport ψ' ⊆ U)
    (i : Fin n) :
    ∃ (J_ψ dJ_ψ :
        HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁)
          (SpatialJet n ι_sys (r + 1))),
      (∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)),
        HasDerivAt (fun τ : ℝ ↦ J_ψ (slabMk (x + τ • EuclideanSpace.single i 1) t))
          (dJ_ψ (slabMk x t)) 0) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)), (∀ᶠ y in 𝓝 x, ψ' y = 1) →
        ∀ (t : Icc t₀ t₁),
        J_ψ (slabMk x t) = jetVal n (r + 1) (fun j y ↦ u j (slabMk y t)) x ∧
        dJ_ψ (slabMk x t) =
          jetShiftL i (r + 1) (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x)) := by
  classical
  let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let w_jet : ∀ (s : Fin (r + 1)) (j : ι_sys) (δ : Fin s → Fin n),
      ParabolicC2HolderSpace α_r (EuclideanSpace ℝ (Fin n)) ℝ ht := fun s j δ ↦
    Classical.choose (hcut_r s (Nat.le_of_lt_succ s.isLt) j δ ψ' hψ' hψ's hψ'U)
  have hw_jet (s : Fin (r + 1)) (j : ι_sys) (δ : Fin s → Fin n)
      (x : EuclideanSpace ℝ (Fin n)) (t : Icc t₀ t₁) :
      w_jet s j δ (slabMk x t) = ψ' x * spatialPartialDeriv n s δ (fun y ↦ u j (slabMk y t)) x :=
    Classical.choose_spec (hcut_r s (Nat.le_of_lt_succ s.isLt) j δ ψ' hψ' hψ's hψ'U) x t
  let J_comp (s : Fin (r + 2)) (j : ι_sys) (δ : Fin s → Fin n) :
      HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    if hs : (s : ℕ) ≤ r then
      ParabolicC2HolderSpace.valueHolderL hαr1.le (w_jet ⟨s, Nat.lt_succ_of_le hs⟩ j δ)
    else
      HolderSpace.compLeftL
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (δ ⟨0, by omega⟩) 1))
        (ParabolicC2HolderSpace.spatialFDerivHolderL hαr1.le
          (w_jet ⟨r, Nat.lt_succ_self r⟩ j
            (fun m ↦ δ ⟨(m : ℕ) + 1, by omega⟩)))
  let dJ_comp (s : Fin (r + 2)) (j : ι_sys) (δ : Fin s → Fin n) :
      HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    if hs : (s : ℕ) ≤ r then
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ e_i)
        (ParabolicC2HolderSpace.spatialFDerivHolderL hαr1.le
          (w_jet ⟨s, Nat.lt_succ_of_le hs⟩ j δ))
    else
      HolderSpace.compLeftL
        ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single (δ ⟨0, by omega⟩) 1)).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) e_i))
        (ParabolicC2HolderSpace.spatialSecondFDerivL
          (w_jet ⟨r, Nat.lt_succ_self r⟩ j
            (fun m ↦ δ ⟨(m : ℕ) + 1, by omega⟩)))
  let J_ψ : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁)
      (SpatialJet n ι_sys (r + 1)) :=
    HolderSpace.ofPiDep fun s ↦ HolderSpace.ofPi fun j ↦ HolderSpace.ofPi fun δ ↦
      J_comp s j δ
  let dJ_ψ : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁)
      (SpatialJet n ι_sys (r + 1)) :=
    HolderSpace.ofPiDep fun s ↦ HolderSpace.ofPi fun j ↦ HolderSpace.ofPi fun δ ↦
      dJ_comp s j δ
  refine ⟨J_ψ, dJ_ψ, ?_, ?_⟩
  · intro t x
    refine hasDerivAt_pi_fin fun s ↦ hasDerivAt_pi_fin fun j ↦
      hasDerivAt_pi_fin fun δ ↦ ?_
    simp only [J_ψ, dJ_ψ, HolderSpace.ofPiDep_apply, HolderSpace.ofPi_apply, J_comp, dJ_comp]
    split_ifs with hs
    · have h1 := hasDerivAt_comp_add_smul
        ((w_jet ⟨s, Nat.lt_succ_of_le hs⟩ j δ).hasSpatialFDerivAt t x) e_i
      simpa [ParabolicC2HolderSpace.valueHolderL_apply,
        ParabolicC2HolderSpace.spatialFDerivHolderL_apply] using h1
    · let w0 :=
        w_jet ⟨r, Nat.lt_succ_self r⟩ j (fun m ↦ δ ⟨(m : ℕ) + 1, by omega⟩)
      have hf := (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single (δ ⟨0, by omega⟩) 1)).hasFDerivAt.comp x
        (w0.hasSpatialSecondFDerivAt t x)
      have h2 := hasDerivAt_comp_add_smul hf e_i
      simpa [w0, Function.comp_def, ParabolicC2HolderSpace.spatialFDerivHolderL_apply] using h2
  · intro x hx t
    have hψ'x : ψ' x = 1 := Filter.EventuallyEq.eq_of_nhds hx
    constructor
    · funext s j δ
      simp only [J_ψ, HolderSpace.ofPiDep_apply, HolderSpace.ofPi_apply, J_comp, jetVal_apply]
      split_ifs with hs
      · rw [ParabolicC2HolderSpace.valueHolderL_apply]
        exact (hw_jet ⟨s, Nat.lt_succ_of_le hs⟩ j δ x t).trans (by rw [hψ'x, one_mul])
      · have hsr : (s : ℕ) = r + 1 := by omega
        cases s with
        | mk sv hsv =>
          dsimp only at hsr
          subst hsr
          have hev :
              (fun y ↦ w_jet ⟨r, Nat.lt_succ_self r⟩ j (Fin.tail δ)
                (slabMk y t)) =ᶠ[𝓝 x]
                spatialPartialDeriv n r (Fin.tail δ) (fun y ↦ u j (slabMk y t)) := by
            filter_upwards [hx] with y hy
            rw [hw_jet, hy, one_mul]
          have hfd :=
            ((w_jet ⟨r, Nat.lt_succ_self r⟩ j (Fin.tail δ)).hasSpatialFDerivAt t x).fderiv
          have htail : (fun m : Fin r ↦ δ ⟨(m : ℕ) + 1, by omega⟩) = Fin.tail δ := by
            funext m; rfl
          simp only [HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply,
            ParabolicC2HolderSpace.spatialFDerivHolderL_apply, htail, ← hfd,
            partialDeriv_succ]
          rw [hev.fderiv_eq]
          rfl
    · funext s j δ
      simp only [dJ_ψ, HolderSpace.ofPiDep_apply, HolderSpace.ofPi_apply, dJ_comp,
        jetShiftL_apply, jetVal_apply]
      split_ifs with hs
      · have hev :
            (fun y ↦ w_jet ⟨s, Nat.lt_succ_of_le hs⟩ j δ (slabMk y t)) =ᶠ[𝓝 x]
              spatialPartialDeriv n s δ (fun y ↦ u j (slabMk y t)) := by
          filter_upwards [hx] with y hy
          rw [hw_jet, hy, one_mul]
        have hfd := ((w_jet ⟨s, Nat.lt_succ_of_le hs⟩ j δ).hasSpatialFDerivAt t x).fderiv
        simp only [HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply,
          ParabolicC2HolderSpace.spatialFDerivHolderL_apply, ← hfd, partialDeriv_cons]
        rw [hev.fderiv_eq]
      · have hsr : (s : ℕ) = r + 1 := by omega
        cases s with
        | mk sv hsv =>
          dsimp only at hsr
          subst hsr
          have htail : (fun m : Fin r ↦ δ ⟨(m : ℕ) + 1, by omega⟩) = Fin.tail δ := by
            funext m; rfl
          let w0 := w_jet ⟨r, Nat.lt_succ_self r⟩ j (Fin.tail δ)
          have hev1 : (fun y ↦ w0 (slabMk y t)) =ᶠ[𝓝 x]
              spatialPartialDeriv n r (Fin.tail δ) (fun y ↦ u j (slabMk y t)) := by
            filter_upwards [hx] with y hy
            rw [hw_jet, hy, one_mul]
          have hev2 : (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL w0 (slabMk y t)
                (EuclideanSpace.single (δ 0) 1)) =ᶠ[𝓝 x]
              spatialPartialDeriv n (r + 1) δ (fun y ↦ u j (slabMk y t)) := by
            filter_upwards [eventually_eventually_nhds.2 hev1] with y hy
            rw [← (w0.hasSpatialFDerivAt t y).fderiv, Filter.EventuallyEq.fderiv_eq hy,
              partialDeriv_succ]
          have hfd2 := ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single (δ 0) 1)).hasFDerivAt.comp x
            (w0.hasSpatialSecondFDerivAt t x)).fderiv
          simp only [HolderSpace.compLeftL_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.apply_apply, htail, partialDeriv_cons]
          change ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (δ 0) 1)).comp
            (ParabolicC2HolderSpace.spatialSecondFDerivL w0 (slabMk x t))) e_i = _
          rw [← hfd2]
          exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L e_i)
            hev2.fderiv_eq

private lemma holderSpace_sum_apply {α : ℝ≥0} {t₀ t₁ : ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (q : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    (∑ j ∈ s, g j) q = ∑ j ∈ s, g j q := by
  simpa only [HolderSpace.evalA_apply] using map_sum (HolderSpace.evalA q) g s

private lemma spatialSecondFDeriv_eq_partialDeriv_of_cutoff_one {α_r : ℝ≥0} {t₀ t₁ : ℝ}
    {ht : t₀ < t₁} (f : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ → ℝ)
    {r : ℕ} (γ : Fin r → Fin n) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : ParabolicC2HolderSpace α_r (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (hw : ∀ x t, w (slabMk x t) = η x * spatialPartialDeriv n r γ (fun y ↦ f (slabMk y t)) x)
    {x : EuclideanSpace ℝ (Fin n)} (hη1 : ∀ᶠ y in 𝓝 x, η y = 1) (t : Icc t₀ t₁)
    (p q : Fin n) :
    ParabolicC2HolderSpace.spatialSecondFDerivL w (slabMk x t)
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      spatialPartialDeriv n (r + 2) (Fin.cons p (Fin.cons q γ)) (fun y ↦ f (slabMk y t)) x := by
  rw [← partialDeriv_two_parabolic w p q t x]
  have hev_v : (fun y ↦ w (slabMk y t)) =ᶠ[𝓝 x]
      spatialPartialDeriv n r γ (fun y ↦ f (slabMk y t)) := by
    filter_upwards [hη1] with y hy
    rw [hw, hy, one_mul]
  have hev_1 : spatialPartialDeriv n 1 ![q] (fun y ↦ w (slabMk y t)) =ᶠ[𝓝 x]
      spatialPartialDeriv n (r + 1) (Fin.cons q γ) (fun y ↦ f (slabMk y t)) := by
    filter_upwards [eventually_eventually_nhds.2 hev_v] with y hy
    have h0 : spatialPartialDeriv n 0 (Fin.tail ![q]) (fun z ↦ w (slabMk z t)) =
        fun z ↦ w (slabMk z t) := funext fun z ↦ partialDeriv_zero _ _ _ z
    simp only [partialDeriv_succ, Matrix.cons_val_zero, h0, Fin.cons_zero, Fin.tail_cons]
    rw [Filter.EventuallyEq.fderiv_eq hy]
  have htail : Fin.tail ![p, q] = ![q] := by funext m; fin_cases m; rfl
  simp only [partialDeriv_succ, Matrix.cons_val_zero, htail, Fin.cons_zero, Fin.tail_cons]
  rw [hev_1.fderiv_eq]

omit [Fintype ι_sys] in
private lemma spatial_bootstrap_cutoff_pde {α_r : ℝ≥0} (hαr1 : α_r < 1) {t₀ t₁ : ℝ}
    {ht : t₀ < t₁}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (A : EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ) → Fin n → Fin n → ℝ)
    (u : ι_sys → slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ → ℝ)
    {r : ℕ} (Φ_r : (k : ι_sys) → (Fin r → Fin n) →
      EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 1) → ℝ)
    (hpde_r : ∀ k γ, ∀ x ∈ U, ∀ t : Icc t₀ t₁,
      HasDerivWithinAt
        (fun τ ↦ spatialPartialDeriv n r γ (fun y ↦ u k (slabMk y (projIcc t₀ t₁ ht.le τ))) x)
        ((∑ p, ∑ q, A (x, fun j ↦ u j (slabMk x t)) p q *
            spatialPartialDeriv n (r + 2) (Fin.cons p (Fin.cons q γ))
              (fun y ↦ u k (slabMk y t)) x) +
          Φ_r k γ (x, jetVal n (r + 1) (fun j y ↦ u j (slabMk y t)) x))
        (Icc t₀ t₁) t)
    (k : ι_sys) (γ : Fin r → Fin n)
    (χ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχU : tsupport χ ⊆ U)
    (hψ_one : ∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ψ y = 1)
    (w_χ w_ψ : ParabolicC2HolderSpace α_r (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (hw_χ : ∀ x t, w_χ (slabMk x t) = χ x * spatialPartialDeriv n r γ (fun y ↦ u k (slabMk y t)) x)
    (hw_ψ : ∀ x t, w_ψ (slabMk x t) = ψ x * spatialPartialDeriv n r γ (fun y ↦ u k (slabMk y t)) x)
    (a commTerm : Fin n → Fin n →
      HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (χ_s Φt_s : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (hχs_val : ∀ x t, χ_s (slabMk x t) = χ x)
    (ha_eq : ∀ x ∈ tsupport χ, ∀ t p q,
      a p q (slabMk x t) = A (x, fun j ↦ u j (slabMk x t)) p q)
    (hΦ_eq : ∀ x ∈ tsupport χ, ∀ t,
      Φt_s (slabMk x t) = Φ_r k γ (x, jetVal n (r + 1) (fun j y ↦ u j (slabMk y t)) x))
    (hcomm_val : ∀ p q x t, commTerm p q (slabMk x t) =
      fderiv ℝ χ x (EuclideanSpace.single p 1) *
          ParabolicC2HolderSpace.spatialFDerivL w_ψ (slabMk x t) (EuclideanSpace.single q 1) +
        fderiv ℝ χ x (EuclideanSpace.single q 1) *
          ParabolicC2HolderSpace.spatialFDerivL w_ψ (slabMk x t) (EuclideanSpace.single p 1) +
        fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) *
          w_ψ (slabMk x t)) :
    ParabolicC2HolderSpace.euclideanParabolicOperatorL hαr1.le a (fun _ ↦ 0) 0 w_χ =
      χ_s * Φt_s - ∑ p : Fin n, ∑ q : Fin n, a p q * commTerm p q := by
  ext p
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply]
  simp only [HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    HolderSpace.sub_apply, HolderSpace.mul_apply, holderSpace_sum_apply, hχs_val]
  by_cases hxχ : x ∈ tsupport χ
  · have hψ1 : ∀ᶠ y in 𝓝 x, ψ y = 1 := hψ_one x hxχ
    have hxU : x ∈ U := hχU hxχ
    have hev_prod : (fun y ↦ w_χ (slabMk y t)) =ᶠ[𝓝 x]
        fun y ↦ χ y * w_ψ (slabMk y t) := by
      filter_upwards [hψ1] with y hy
      rw [hw_χ, hw_ψ, hy, one_mul]
    have hfd1_eq : (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL w_χ (slabMk y t)) =ᶠ[𝓝 x]
        fun y ↦ χ y • ParabolicC2HolderSpace.spatialFDerivL w_ψ (slabMk y t) +
          w_ψ (slabMk y t) • fderiv ℝ χ y := by
      filter_upwards [eventually_eventually_nhds.2 hev_prod] with y hy
      have hdχy := (hχ.differentiable (by simp) y).hasFDerivAt
      have hprod := hdχy.mul (w_ψ.hasSpatialFDerivAt t y)
      exact (w_χ.hasSpatialFDerivAt t y).fderiv.symm.trans
        ((Filter.EventuallyEq.fderiv_eq hy).trans hprod.fderiv)
    have hfd2_x (p q : Fin n) :
        ParabolicC2HolderSpace.spatialSecondFDerivL w_χ (slabMk x t)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
          χ x * ParabolicC2HolderSpace.spatialSecondFDerivL w_ψ (slabMk x t)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
          commTerm p q (slabMk x t) := by
      have hχ1 := (hχ.differentiable (by simp) x).hasFDerivAt
      have hχ2 := ((hχ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hprod2 := (hχ1.smul (w_ψ.hasSpatialSecondFDerivAt t x)).add
        ((w_ψ.hasSpatialFDerivAt t x).smul hχ2)
      have heq_fd := (w_χ.hasSpatialSecondFDerivAt t x).fderiv.symm.trans
        (hfd1_eq.fderiv_eq.trans hprod2.fderiv)
      rw [heq_fd, hcomm_val]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
    have htime_x : ParabolicC2HolderSpace.timeDerivL w_χ (slabMk x t) =
        χ x * ((∑ p : Fin n, ∑ q : Fin n, A (x, fun j ↦ u j (slabMk x t)) p q *
          spatialPartialDeriv n (r + 2) (Fin.cons p (Fin.cons q γ))
            (fun y ↦ u k (slabMk y t)) x) +
          Φ_r k γ (x, jetVal n (r + 1) (fun j y ↦ u j (slabMk y t)) x)) := by
      have hd1 := w_χ.hasTimeDerivWithinAt x t
      have hd2 := (hpde_r k γ x hxU t).const_mul (χ x)
      have heq_t : ParabolicC2HolderSpace.timeExtension ht.le w_χ x =
          fun τ ↦ χ x * spatialPartialDeriv n r γ
            (fun y ↦ u k (slabMk y (projIcc t₀ t₁ ht.le τ))) x := by
        funext τ
        rw [ParabolicC2HolderSpace.timeExtension_def]
        exact hw_χ x (projIcc t₀ t₁ ht.le τ)
      rw [heq_t] at hd1
      exact (hd1.derivWithin (uniqueDiffOn_Icc ht _ t.property)).symm.trans
        (hd2.derivWithin (uniqueDiffOn_Icc ht _ t.property))
    rw [htime_x, hΦ_eq x hxχ t]
    simp only [ha_eq x hxχ t, hfd2_x,
      spatialSecondFDeriv_eq_partialDeriv_of_cutoff_one (u k) γ ψ w_ψ hw_ψ hψ1 t]
    have hsum_split :
        ∑ p : Fin n, ∑ q : Fin n, A (x, fun j ↦ u j (slabMk x t)) p q *
          (χ x * spatialPartialDeriv n (r + 2) (Fin.cons p (Fin.cons q γ))
              (fun y ↦ u k (slabMk y t)) x + commTerm p q (slabMk x t)) =
        χ x * (∑ p : Fin n, ∑ q : Fin n, A (x, fun j ↦ u j (slabMk x t)) p q *
          spatialPartialDeriv n (r + 2) (Fin.cons p (Fin.cons q γ))
            (fun y ↦ u k (slabMk y t)) x) +
        ∑ p : Fin n, ∑ q : Fin n,
          A (x, fun j ↦ u j (slabMk x t)) p q * commTerm p q (slabMk x t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsum_split]; ring
  · have hχ_ev0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hxχ
    have hχ0 : χ x = 0 := hχ_ev0.eq_of_nhds
    have hfdχ0 : fderiv ℝ χ x = 0 := by
      rw [hχ_ev0.fderiv_eq]
      change fderiv ℝ (Function.const _ (0 : ℝ)) x = 0; rw [fderiv_const]; rfl
    have hfd2χ0 : fderiv ℝ (fderiv ℝ χ) x = 0 := by
      have h1 : fderiv ℝ χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [eventually_eventually_nhds.2 hχ_ev0] with y hy
        rw [Filter.EventuallyEq.fderiv_eq hy]
        change fderiv ℝ (Function.const _ (0 : ℝ)) y = 0; rw [fderiv_const]; rfl
      rw [h1.fderiv_eq]
      change fderiv ℝ (Function.const _ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x = 0
      rw [fderiv_const]; rfl
    have hcomm0 (p q : Fin n) : commTerm p q (slabMk x t) = 0 := by
      rw [hcomm_val, hfdχ0, hfd2χ0]; simp
    have hw_ev0 : (fun y ↦ w_χ (slabMk y t)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hχ_ev0] with y hy
      simp only [Pi.zero_apply, hw_χ, hy, zero_mul]
    have hfd2_0 (p q : Fin n) :
        ParabolicC2HolderSpace.spatialSecondFDerivL w_χ (slabMk x t)
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0 := by
      have hfd1_ev0 :
          (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL w_χ (slabMk y t)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [eventually_eventually_nhds.2 hw_ev0] with y hy
        rw [← (w_χ.hasSpatialFDerivAt t y).fderiv, Filter.EventuallyEq.fderiv_eq hy]
        change fderiv ℝ (Function.const _ (0 : ℝ)) y = 0; rw [fderiv_const]; rfl
      rw [← (w_χ.hasSpatialSecondFDerivAt t x).fderiv, hfd1_ev0.fderiv_eq]
      change fderiv ℝ (Function.const _ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0
      rw [fderiv_const]; simp
    have ht0 : ParabolicC2HolderSpace.timeDerivL w_χ (slabMk x t) = 0 := by
      have heq : ParabolicC2HolderSpace.timeExtension ht.le w_χ x = fun _ ↦ 0 := by
        funext τ
        rw [ParabolicC2HolderSpace.timeExtension_def]
        exact (hw_χ x (projIcc t₀ t₁ ht.le τ)).trans (by rw [hχ0, zero_mul])
      have hd1 := w_χ.hasTimeDerivWithinAt x t
      rw [heq] at hd1
      exact (hd1.derivWithin (uniqueDiffOn_Icc ht _ t.property)).symm.trans
        ((hasDerivWithinAt_const (t : ℝ) (Icc t₀ t₁) 0).derivWithin
          (uniqueDiffOn_Icc ht _ t.property))
    simp only [hχ0, zero_mul, hcomm0, mul_zero, Finset.sum_const_zero, hfd2_0, ht0, sub_zero]

/-- Opaque slab `HolderSpace` witness for a smooth compactly supported spatial function and its
directional derivative along `v`, keeping local contexts free of huge transparent `let` terms. -/
private theorem exists_smooth_slab_holder {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ (g dg : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ),
      (∀ p, g p = f (p : ParabolicSpaceTime _).space) ∧
      (∀ p, dg p = fderiv ℝ f (p : ParabolicSpaceTime _).space v) ∧
      (∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)),
        HasDerivAt (fun τ : ℝ ↦ g (slabMk (x + τ • v) t)) (dg (slabMk x t)) 0) := by
  let g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    HolderSpace.compSlabSpaceL (HolderSpace.ofCompactSupportContDiff hα (hf.of_le (by simp)) hsupp)
  let dg : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    HolderSpace.compSlabSpaceL (HolderSpace.ofCompactSupportContDiff hα
      ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
        ((hf.fderiv_right (m := ∞) (by simp)).of_le (by simp)))
      ((hsupp.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℝ v))))
  refine ⟨g, dg, fun p ↦ by simp [g], fun p ↦ by simp [dg], fun t x ↦ ?_⟩
  simpa [g, dg, Function.comp_def] using
    hasDerivAt_comp_add_smul ((hf.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt v

/-- Opaque commutator terms `commTerm` and their `e_i`-derivatives `dcommTerm` for multiplying a
`ParabolicC2HolderSpace` solution by a smooth compactly supported cutoff `χ`. -/
private theorem spatial_bootstrap_comm
    {α_r : ℝ≥0} (hαr1 : α_r < 1) {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (w_ψ : ParabolicC2HolderSpace α_r (EuclideanSpace ℝ (Fin n)) ℝ ht) (i : Fin n) :
    ∃ (commTerm dcommTerm : Fin n → Fin n →
        HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ),
      (∀ p q t x, HasDerivAt
        (fun τ : ℝ ↦ commTerm p q (slabMk (x + τ • EuclideanSpace.single i 1) t))
        (dcommTerm p q (slabMk x t)) 0) ∧
      (∀ p q x t, commTerm p q (slabMk x t) =
        fderiv ℝ χ x (EuclideanSpace.single p 1) *
            ParabolicC2HolderSpace.spatialFDerivL w_ψ (slabMk x t) (EuclideanSpace.single q 1) +
          fderiv ℝ χ x (EuclideanSpace.single q 1) *
            ParabolicC2HolderSpace.spatialFDerivL w_ψ (slabMk x t) (EuclideanSpace.single p 1) +
          fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) *
            w_ψ (slabMk x t)) ∧
      (∀ x, (∀ᶠ y in 𝓝 x, χ y = 1) → ∀ t p q,
        commTerm p q (slabMk x t) = 0 ∧ dcommTerm p q (slabMk x t) = 0) := by
  let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hdχ_ex (p : Fin n) :=
    exists_smooth_slab_holder (t₀ := t₀) (t₁ := t₁) hαr1.le
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).contDiff.comp
        (hχ.fderiv_right (m := ∞) (by simp)))
      ((hχs.fderiv ℝ).comp_left
        (map_zero (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))))) e_i
  choose dχ dχ_ei hdχ_val hdχ_ei_val hdχ_deriv using hdχ_ex
  let ddχ_fn (p q : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single p (1 : ℝ)))) ∘ fderiv ℝ (fderiv ℝ χ)
  have hddχ_cd (p q : Fin n) : ContDiff ℝ ∞ (ddχ_fn p q) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single p (1 : ℝ)))).contDiff.comp
      ((hχ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))
  have hddχ_supp (p q : Fin n) : HasCompactSupport (ddχ_fn p q) :=
    ((hχs.fderiv ℝ).fderiv ℝ).comp_left
      (map_zero ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single p (1 : ℝ)))))
  have hddχ_ex (p q : Fin n) :=
    exists_smooth_slab_holder (t₀ := t₀) (t₁ := t₁) hαr1.le (hddχ_cd p q) (hddχ_supp p q) e_i
  choose ddχ dddχ_i hddχ_val hdddχ_val hddχ_deriv using hddχ_ex
  have hdχ_ei_eq (p : Fin n) : dχ_ei p = ddχ i p := by
    ext q
    rw [hdχ_ei_val p q, hddχ_val i p q]
    let x : EuclideanSpace ℝ (Fin n) := (q : ParabolicSpaceTime _).space
    let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))
    have h1 := (L.hasFDerivAt.comp x
      (((hχ.fderiv_right (m := ∞) (by simp)).of_le (by simp)).differentiable
        one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (L ∘ fderiv ℝ χ) x e_i = _
    rw [h1]; rfl
  let wψ0 : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    ParabolicC2HolderSpace.valueHolderL hαr1.le w_ψ
  let dwψ (p : Fin n) : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ)))
      (ParabolicC2HolderSpace.spatialFDerivHolderL hαr1.le w_ψ)
  let ddwψ (p q : Fin n) :
      HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    HolderSpace.compLeftL
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single p (1 : ℝ))))
      (ParabolicC2HolderSpace.spatialSecondFDerivL w_ψ)
  have hwψ0_deriv (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)) :
      HasDerivAt (fun τ : ℝ ↦ wψ0 (slabMk (x + τ • e_i) t)) (dwψ i (slabMk x t)) 0 := by
    simpa [wψ0, dwψ, Function.comp_def, ParabolicC2HolderSpace.valueHolderL_apply,
      ParabolicC2HolderSpace.spatialFDerivHolderL_apply] using
      hasDerivAt_comp_add_smul (w_ψ.hasSpatialFDerivAt t x) e_i
  have hdwψ_deriv (p : Fin n) (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)) :
      HasDerivAt (fun τ : ℝ ↦ dwψ p (slabMk (x + τ • e_i) t))
        (ddwψ i p (slabMk x t)) 0 := by
    simpa [dwψ, ddwψ, Function.comp_def, ParabolicC2HolderSpace.spatialFDerivHolderL_apply] using
      hasDerivAt_comp_add_smul
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).hasFDerivAt.comp x
          (w_ψ.hasSpatialSecondFDerivAt t x)) e_i
  let commTerm (p q : Fin n) :
      HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    dχ p * dwψ q + dχ q * dwψ p + ddχ p q * wψ0
  let dcommTerm (p q : Fin n) :
      HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    (ddχ i p * dwψ q + dχ p * ddwψ i q) +
    (ddχ i q * dwψ p + dχ q * ddwψ i p) +
    (dddχ_i p q * wψ0 + ddχ p q * dwψ i)
  refine ⟨commTerm, dcommTerm, fun p q t x ↦ ?_, fun p q x t ↦ ?_, fun x hx1 t p q ↦ ?_⟩
  · have ha1 := ((hdχ_ei_eq p ▸ hdχ_deriv p t x)).fun_mul (hdwψ_deriv q t x)
    have ha2 := ((hdχ_ei_eq q ▸ hdχ_deriv q t x)).fun_mul (hdwψ_deriv p t x)
    have ha3 := (hddχ_deriv p q t x).fun_mul (hwψ0_deriv t x)
    simpa only [commTerm, dcommTerm, HolderSpace.add_apply, HolderSpace.mul_apply,
      zero_smul, add_zero] using (ha1.fun_add ha2).fun_add ha3
  · simp only [commTerm, HolderSpace.add_apply, HolderSpace.mul_apply, hdχ_val, hddχ_val,
      ddχ_fn, space_slabMk, dwψ, wψ0, HolderSpace.compLeftL_apply,
      ParabolicC2HolderSpace.spatialFDerivHolderL_apply, ParabolicC2HolderSpace.valueHolderL_apply,
      Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  · have hx1_eq : χ =ᶠ[𝓝 x] Function.const _ (1 : ℝ) := hx1
    have hχ_fd0 : fderiv ℝ χ x = 0 := by rw [hx1_eq.fderiv_eq, fderiv_const]; rfl
    have hχ_fd1_ev : fderiv ℝ χ =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_eventually_nhds.2 hx1_eq] with y hy
      rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const]
    have hχ_fd2_ev : fderiv ℝ (fderiv ℝ χ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_eventually_nhds.2 hχ_fd1_ev] with y hy
      rw [Filter.EventuallyEq.fderiv_eq hy]
      change fderiv ℝ (Function.const _ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y = 0
      rw [fderiv_const]; rfl
    have hdχ0 (m : Fin n) : dχ m (slabMk x t) = 0 := by
      rw [hdχ_val, space_slabMk]; simp [hχ_fd0]
    have hddχ0 (m r' : Fin n) : ddχ m r' (slabMk x t) = 0 := by
      rw [hddχ_val, space_slabMk]; simp [ddχ_fn, hχ_fd2_ev.eq_of_nhds]
    have hdddχ0 (m r' : Fin n) : dddχ_i m r' (slabMk x t) = 0 := by
      have hev : ddχ_fn m r' =ᶠ[𝓝 x] 0 := by
        filter_upwards [hχ_fd2_ev] with y hy; simp [ddχ_fn, hy]
      rw [hdddχ_val, space_slabMk, hev.fderiv_eq]
      change fderiv ℝ (Function.const _ (0 : ℝ)) x e_i = 0
      rw [fderiv_const]; simp
    constructor
    · simp only [commTerm, HolderSpace.add_apply, HolderSpace.mul_apply, hdχ0, hddχ0,
        zero_mul, add_zero]
    · simp only [dcommTerm, HolderSpace.add_apply, HolderSpace.mul_apply, hdχ0, hddχ0, hdddχ0,
        zero_mul, add_zero]

/-- Globally uniformly elliptic `HolderSpace` extension of principal coefficients `A(x, u(x, t))`
blended with `lam * I` outside `tsupport ψ`, together with their directional `e_i`-derivatives. -/
private theorem spatial_bootstrap_elliptic_ext
    {α_r : ℝ≥0} (hαr1 : α_r < 1) {t₀ t₁ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Ω : Set (ι_sys → ℝ)} (hΩ : IsOpen Ω)
    (A : EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ) → Fin n → Fin n → ℝ)
    (hA_smooth : ∀ p q, ContDiffOn ℝ ∞ (fun z ↦ A z p q) (U ×ˢ Ω))
    (hA_ell : ∀ x ∈ U, ∀ y ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      0 < (Matrix.of fun p q ↦ A (x, y) p q).toQuadraticForm' ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ_rng : range ψ ⊆ Icc 0 1) (hψs : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (u_ψ du_ψ : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) (ι_sys → ℝ))
    (i : Fin n)
    (hdu_ψ : ∀ t x, HasDerivAt
      (fun τ : ℝ ↦ u_ψ (slabMk (x + τ • EuclideanSpace.single i 1) t))
      (du_ψ (slabMk x t)) 0)
    (hu_mem : ∀ x ∈ tsupport ψ, ∀ t : Icc t₀ t₁, u_ψ (slabMk x t) ∈ Ω) :
    ∃ (lam : ℝ)
      (a da : Fin n → Fin n →
        HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ),
      0 < lam ∧
      (∀ p (ξ : EuclideanSpace ℝ (Fin n)),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun r s ↦ a r s p).toQuadraticForm' ξ) ∧
      (∀ p q t x, HasDerivAt
        (fun τ : ℝ ↦ a p q (slabMk (x + τ • EuclideanSpace.single i 1) t))
        (da p q (slabMk x t)) 0) ∧
      (∀ x, ψ x = 1 → ∀ t p q, a p q (slabMk x t) = A (x, u_ψ (slabMk x t)) p q) ∧
      (∀ x, (∀ᶠ y in 𝓝 x, ψ y = 1) → ∀ t p q,
        da p q (slabMk x t) =
          fderiv ℝ (fun w ↦ A w p q) (x, u_ψ (slabMk x t))
            (EuclideanSpace.single i 1, du_ψ (slabMk x t))) := by
  let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let K_A : Set (EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ)) :=
    (fun p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ ↦
      ((p : ParabolicSpaceTime _).space, u_ψ p)) ''
      {p | (p : ParabolicSpaceTime _).space ∈ tsupport ψ}
  have hKA_cpt : IsCompact K_A := by
    have hdom_cpt : IsCompact {p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ |
        (p : ParabolicSpaceTime _).space ∈ tsupport ψ} := by
      have heq : {p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ |
          (p : ParabolicSpaceTime _).space ∈ tsupport ψ} =
          (fun z : EuclideanSpace ℝ (Fin n) × Icc t₀ t₁ ↦ slabMk z.1 z.2) ''
            (tsupport ψ ×ˢ (univ : Set (Icc t₀ t₁))) := by
        ext p
        constructor
        · intro hp
          exact ⟨((p : ParabolicSpaceTime _).space, slabTime p), ⟨hp, trivial⟩,
            slabMk_space_slabTime p⟩
        · rintro ⟨⟨x, t⟩, ⟨hx, _⟩, rfl⟩
          simpa using hx
      rw [heq]
      exact (hψs.prod isCompact_univ).image continuous_slabMk
    exact hdom_cpt.image
      ((continuous_space.comp continuous_subtypeVal).prodMk u_ψ.continuous)
  have hKA_sub : K_A ⊆ U ×ˢ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hxψ : x ∈ tsupport ψ := by simpa [space_slabMk] using hp
    simp only [space_slabMk]
    exact ⟨hψU hxψ, hu_mem x hxψ t⟩
  obtain ⟨lam, hlam, hA_unif⟩ := exists_uniform_ellipticity_on_isCompact A
    (fun p q ↦ (hA_smooth p q).continuousOn) hA_ell hKA_cpt hKA_sub
  have hAtilde_ex (p q : Fin n) :=
    (hA_smooth p q).exists_contDiff_eventuallyEq_on_isCompact hKA_cpt (hU.prod hΩ) hKA_sub
  choose Atilde hAtilde_cd hAtilde_supp _ _ hAtilde_ev using hAtilde_ex
  obtain ⟨ψ_s, dψ_s, hψ_s_val, hdψ_s_val, hdψ_s⟩ :=
    exists_smooth_slab_holder (t₀ := t₀) (t₁ := t₁) hαr1.le hψ hψs e_i
  let At_s (p q : Fin n) :
      HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    HolderSpace.compCompactSupportContDiffSlab hαr1.le
      ((hAtilde_cd p q).of_le (by simp)) (hAtilde_supp p q) u_ψ
  have hdAt_ex (p q : Fin n) :=
    exists_deriv_compCompactSupportContDiffSlab hαr1.le
      ((hAtilde_cd p q).of_le (by simp)) (hAtilde_supp p q) u_ψ du_ψ e_i hdu_ψ
  choose dAt_s hdAt_s_val hdAt_s_deriv using hdAt_ex
  let a (p q : Fin n) : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    ψ_s * At_s p q + (1 - ψ_s) * HolderSpace.const (if p = q then lam else 0)
  let da (p q : Fin n) : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    dψ_s * At_s p q + ψ_s * dAt_s p q - dψ_s * HolderSpace.const (if p = q then lam else 0)
  refine ⟨lam, a, da, hlam, fun p ξ ↦ ?_, fun p q t x ↦ ?_, fun x hψx t p q ↦ ?_,
    fun x hψ1 t p q ↦ ?_⟩
  · have hψ01 : 0 ≤ ψ (p : ParabolicSpaceTime _).space ∧
        ψ (p : ParabolicSpaceTime _).space ≤ 1 :=
      hψ_rng ⟨(p : ParabolicSpaceTime _).space, rfl⟩
    have hQ_split : (Matrix.of fun r s ↦ a r s p).toQuadraticForm' ξ =
        ψ (p : ParabolicSpaceTime _).space *
          (Matrix.of fun r s ↦
            Atilde r s ((p : ParabolicSpaceTime _).space, u_ψ p)).toQuadraticForm' ξ +
        (1 - ψ (p : ParabolicSpaceTime _).space) * (lam * ‖ξ‖ ^ 2) := by
      simp only [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        a, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.sub_apply,
        HolderSpace.one_apply, HolderSpace.const_apply, hψ_s_val, At_s,
        HolderSpace.compCompactSupportContDiffSlab_apply, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
      have hdiag : ∑ r : Fin n, ξ r * ∑ s : Fin n, (if r = s then lam else 0) * ξ s =
          lam * ∑ r : Fin n, ξ r ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]; ring
        · intro s _ hsr; simp [Ne.symm hsr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [← hdiag, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hQ_split]
    by_cases hmem : (p : ParabolicSpaceTime _).space ∈ tsupport ψ
    · have hzK : ((p : ParabolicSpaceTime _).space, u_ψ p) ∈ K_A := ⟨p, hmem, rfl⟩
      have hM : (Matrix.of fun r s ↦ Atilde r s ((p : ParabolicSpaceTime _).space, u_ψ p)) =
          Matrix.of fun r s ↦ A ((p : ParabolicSpaceTime _).space, u_ψ p) r s := by
        ext r s
        exact (hAtilde_ev r s _ hzK).eq_of_nhds
      rw [hM]
      have hlow := hA_unif _ hzK ξ
      nlinarith [hψ01.1, hψ01.2]
    · have hψ0 : ψ (p : ParabolicSpaceTime _).space = 0 :=
        image_eq_zero_of_notMem_tsupport hmem
      rw [hψ0, zero_mul, sub_zero, one_mul, zero_add]
  · have h1 := (hdψ_s t x).fun_mul (hdAt_s_deriv p q t x)
    have h2 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hdψ_s t x)).mul_const
      (if p = q then lam else 0)
    have hval : (dψ_s (slabMk x t) * At_s p q (slabMk x t) +
          ψ_s (slabMk x t) * dAt_s p q (slabMk x t)) +
        (0 - dψ_s (slabMk x t)) * (if p = q then lam else 0) = da p q (slabMk x t) := by
      simp only [da, HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.mul_apply,
        HolderSpace.const_apply]
      ring
    have hfun : (fun τ : ℝ ↦ a p q (slabMk (x + τ • e_i) t)) =
        fun τ : ℝ ↦ ψ_s (slabMk (x + τ • e_i) t) * At_s p q (slabMk (x + τ • e_i) t) +
          (1 - ψ_s (slabMk (x + τ • e_i) t)) * (if p = q then lam else 0) := by
      funext τ
      simp only [a, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.sub_apply,
        HolderSpace.one_apply, HolderSpace.const_apply]
    rw [hfun, ← hval]
    simpa only [zero_smul, add_zero] using h1.fun_add h2
  · have hxψ : x ∈ tsupport ψ := subset_tsupport ψ (by simp [hψx])
    have hzK : (x, u_ψ (slabMk x t)) ∈ K_A :=
      ⟨slabMk x t, show (slabMk x t : ParabolicSpaceTime _).space ∈ tsupport ψ by
        rw [space_slabMk]; exact hxψ, Prod.ext (space_slabMk x t) rfl⟩
    simp only [a, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.sub_apply,
      HolderSpace.one_apply, HolderSpace.const_apply, hψ_s_val, At_s,
      HolderSpace.compCompactSupportContDiffSlab_apply, space_slabMk, hψx, one_mul,
      sub_self, zero_mul, add_zero]
    rw [(hAtilde_ev p q _ hzK).eq_of_nhds]
  · have hψ1_eq : ψ =ᶠ[𝓝 x] Function.const _ (1 : ℝ) := hψ1
    have hψx : ψ x = 1 := hψ1.self_of_nhds
    have hxψ : x ∈ tsupport ψ := subset_tsupport ψ (by simp [hψx])
    have hzK : (x, u_ψ (slabMk x t)) ∈ K_A :=
      ⟨slabMk x t, show (slabMk x t : ParabolicSpaceTime _).space ∈ tsupport ψ by
        rw [space_slabMk]; exact hxψ, Prod.ext (space_slabMk x t) rfl⟩
    have hψ_fd0 : fderiv ℝ ψ x = 0 := by rw [hψ1_eq.fderiv_eq, fderiv_const]; rfl
    have hdψ0 : dψ_s (slabMk x t) = 0 := by
      rw [hdψ_s_val, space_slabMk, hψ_fd0, zero_apply]
    simp only [da, HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.mul_apply,
      hdψ0, zero_mul, zero_add, sub_zero, hψ_s_val, space_slabMk, hψx, one_mul, hdAt_s_val p q]
    rw [(hAtilde_ev p q _ hzK).fderiv_eq]

/-- Core localized difference-quotient bootstrap step from spatial order `r` to `r + 1`. -/
private theorem spatial_bootstrap_step
    {α_r : ℝ≥0} (hαr0 : 0 < α_r) (hαr1 : α_r < 1)
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Ω : Set (ι_sys → ℝ)} (hΩ : IsOpen Ω)
    (A : EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ) → Fin n → Fin n → ℝ)
    (hA_smooth : ∀ p q, ContDiffOn ℝ ∞ (fun z ↦ A z p q) (U ×ˢ Ω))
    (hA_ell : ∀ x ∈ U, ∀ y ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      0 < (Matrix.of fun p q ↦ A (x, y) p q).toQuadraticForm' ξ)
    (u : ι_sys → slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ → ℝ)
    (hu_mem : ∀ x ∈ U, ∀ t : Icc t₀ t₁, (fun k ↦ u k (slabMk x t)) ∈ Ω)
    (hu₀ : ∀ k, ContDiffOn ℝ ∞
      (fun x ↦ u k (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩)) U)
    {r : ℕ}
    (hcut_r : ∀ (s : ℕ), s ≤ r → ∀ (k : ι_sys) (γ : Fin s → Fin n)
      (χ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∃ w : ParabolicC2HolderSpace α_r (EuclideanSpace ℝ (Fin n)) ℝ ht,
        ∀ x t, w (slabMk x t) =
          χ x * spatialPartialDeriv n s γ (fun y ↦ u k (slabMk y t)) x)
    (Φ_r : (k : ι_sys) → (Fin r → Fin n) →
      EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 1) → ℝ)
    (hΦr_sm : ∀ k γ, ContDiffOn ℝ ∞ (Φ_r k γ) (U ×ˢ jetDom n Ω (r + 1)))
    (hpde_r : ∀ k γ, ∀ x ∈ U, ∀ t : Icc t₀ t₁,
      HasDerivWithinAt
        (fun τ ↦ spatialPartialDeriv n r γ (fun y ↦ u k (slabMk y (projIcc t₀ t₁ ht.le τ))) x)
        ((∑ p, ∑ q, A (x, fun j ↦ u j (slabMk x t)) p q *
            spatialPartialDeriv n (r + 2) (Fin.cons p (Fin.cons q γ))
              (fun y ↦ u k (slabMk y t)) x) +
          Φ_r k γ (x, jetVal n (r + 1) (fun j y ↦ u j (slabMk y t)) x))
        (Icc t₀ t₁) t)
    (k : ι_sys) (γ' : Fin (r + 1) → Fin n)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ∃ (w_χ : ParabolicC2HolderSpace α_r (EuclideanSpace ℝ (Fin n)) ℝ ht)
      (du : ParabolicC2HolderSpace (α_r / 2) (EuclideanSpace ℝ (Fin n)) ℝ ht),
      (∀ x t, w_χ (slabMk x t) =
        χ x * spatialPartialDeriv n r (Fin.tail γ') (fun y ↦ u k (slabMk y t)) x) ∧
      (∀ p, du p =
        ParabolicC2HolderSpace.spatialFDerivL w_χ p (EuclideanSpace.single (γ' 0) 1)) ∧
      (∀ x, (∀ᶠ y in 𝓝 x, χ y = 1) → ∀ t : Icc t₀ t₁,
        ParabolicC2HolderSpace.timeDerivL du (slabMk x t) -
          ∑ p : Fin n, ∑ q : Fin n, A (x, fun j ↦ u j (slabMk x t)) p q *
            ParabolicC2HolderSpace.spatialSecondFDerivL du (slabMk x t)
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
          phiNext A Φ_r k γ'
            (x, jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x)) := by
  classical
  let β : ℝ≥0 := α_r / 2
  have hβ0 : 0 < β := half_pos hαr0
  have hβα : β < α_r := NNReal.half_lt_self hαr0.ne'
  let i := γ' 0
  let γ := Fin.tail γ'
  let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  obtain ⟨ψ, hψ, hψ_rng, hψ_one, hψs, hψU⟩ :=
    hχs.exists_contDiff_cutoff_eventuallyEq_one hU hχU
  obtain ⟨ψ', hψ', _, hψ'_one, hψ's, hψ'U⟩ :=
    hψs.exists_contDiff_cutoff_eventuallyEq_one hU hψU
  obtain ⟨w_χ, hw_χ⟩ := hcut_r r le_rfl k γ χ hχ hχs hχU
  obtain ⟨w_ψ, hw_ψ⟩ := hcut_r r le_rfl k γ ψ hψ hψs hψU
  obtain ⟨J_ψ, dJ_ψ, hdJ_ψ, hJ_eq_nhds⟩ :=
    spatial_bootstrap_jet_lifts hαr1 u r hcut_r ψ' hψ' hψ's hψ'U i
  let u_ψ : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) (ι_sys → ℝ) :=
    HolderSpace.compLeftL (jetBaseL (r + 1)) J_ψ
  let du_ψ :
      HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) (ι_sys → ℝ) :=
    HolderSpace.compLeftL (jetBaseL (r + 1)) dJ_ψ
  have hdu_ψ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)) :
      HasDerivAt (fun τ : ℝ ↦ u_ψ (slabMk (x + τ • e_i) t)) (du_ψ (slabMk x t)) 0 := by
    simpa [u_ψ, du_ψ, Function.comp_def] using
      (jetBaseL (r + 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdJ_ψ t x)
  have hu_eq_on_ψ (x : EuclideanSpace ℝ (Fin n)) (hxψ : x ∈ tsupport ψ) (t : Icc t₀ t₁) :
      u_ψ (slabMk x t) = fun j ↦ u j (slabMk x t) := by
    have := (hJ_eq_nhds x (hψ'_one x hxψ) t).1
    funext j
    simp [u_ψ, this, jetBaseL_apply, jetVal_zero_apply]
  obtain ⟨lam, a, da, hlam, ha_low, hda, ha_on_ψ, hda_on_ψ⟩ :=
    spatial_bootstrap_elliptic_ext hαr1 hU hΩ A hA_smooth hA_ell ψ hψ hψ_rng hψs hψU u_ψ du_ψ i
      hdu_ψ (fun x hxψ t ↦ by rw [hu_eq_on_ψ x hxψ t]; exact hu_mem x (hψU hxψ) t)
  obtain ⟨commTerm, dcommTerm, hcomm_deriv, hcomm_val, hcomm_zero⟩ :=
    spatial_bootstrap_comm hαr1 χ hχ hχs w_ψ i
  -- Compact image `K_Φ` and global extension `Φtilde` for `Φ_r k γ`.
  let K_Φ : Set (EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 1)) :=
    (fun p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ ↦
      ((p : ParabolicSpaceTime _).space, J_ψ p)) ''
      {p | (p : ParabolicSpaceTime _).space ∈ tsupport χ}
  have hKΦ_cpt : IsCompact K_Φ := by
    have hdom_cpt : IsCompact {p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ |
        (p : ParabolicSpaceTime _).space ∈ tsupport χ} := by
      have heq : {p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ |
          (p : ParabolicSpaceTime _).space ∈ tsupport χ} =
          (fun z : EuclideanSpace ℝ (Fin n) × Icc t₀ t₁ ↦ slabMk z.1 z.2) ''
            (tsupport χ ×ˢ (univ : Set (Icc t₀ t₁))) := by
        ext p
        constructor
        · intro hp
          exact ⟨((p : ParabolicSpaceTime _).space, slabTime p), ⟨hp, trivial⟩,
            slabMk_space_slabTime p⟩
        · rintro ⟨⟨x, t⟩, ⟨hx, _⟩, rfl⟩
          simpa using hx
      rw [heq]
      exact (hχs.prod isCompact_univ).image continuous_slabMk
    exact hdom_cpt.image
      ((continuous_space.comp continuous_subtypeVal).prodMk J_ψ.continuous)
  have hKΦ_sub : K_Φ ⊆ U ×ˢ jetDom n Ω (r + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hxχ : x ∈ tsupport χ := by simpa [space_slabMk] using hp
    simp only [space_slabMk]
    have hxψ : x ∈ tsupport ψ :=
      subset_tsupport ψ (by simp [Filter.EventuallyEq.eq_of_nhds (hψ_one x hxχ)])
    have hxU : x ∈ U := hχU hxχ
    rw [(hJ_eq_nhds x (hψ'_one x hxψ) t).1]
    exact ⟨hxU, by simpa [mem_jetDom, jetVal_zero_apply] using hu_mem x hxU t⟩
  obtain ⟨Φtilde, hΦtilde_cd, hΦtilde_supp, _, _, hΦtilde_ev⟩ :=
    (hΦr_sm k γ).exists_contDiff_eventuallyEq_on_isCompact
      hKΦ_cpt (hU.prod (isOpen_jetDom hΩ (r + 1))) hKΦ_sub
  obtain ⟨χ_s, dχ_i, hχ_s_val, hdχ_i_val, hdχ_i⟩ :=
    exists_smooth_slab_holder (t₀ := t₀) (t₁ := t₁) hαr1.le hχ hχs e_i
  let Φt_s : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    HolderSpace.compCompactSupportContDiffSlab hαr1.le
      (hΦtilde_cd.of_le (by simp)) hΦtilde_supp J_ψ
  obtain ⟨dΦt_s, hdΦt_val, hdΦt_deriv⟩ :=
    exists_deriv_compCompactSupportContDiffSlab hαr1.le
      (hΦtilde_cd.of_le (by simp)) hΦtilde_supp J_ψ dJ_ψ e_i hdJ_ψ
  let rhs : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    χ_s * Φt_s - ∑ p : Fin n, ∑ q : Fin n, a p q * commTerm p q
  let drhs : HolderSpace α_r (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
    (dχ_i * Φt_s + χ_s * dΦt_s) -
      ∑ p : Fin n, ∑ q : Fin n, (da p q * commTerm p q + a p q * dcommTerm p q)
  have hdrhs (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)) :
      HasDerivAt (fun τ : ℝ ↦ rhs (slabMk (x + τ • e_i) t)) (drhs (slabMk x t)) 0 := by
    have h1 := (hdχ_i t x).fun_mul (hdΦt_deriv t x)
    have hsum : HasDerivAt (fun τ : ℝ ↦
          ∑ p : Fin n, ∑ q : Fin n,
            (a p q * commTerm p q) (slabMk (x + τ • e_i) t))
        (∑ p : Fin n, ∑ q : Fin n,
          (da p q * commTerm p q + a p q * dcommTerm p q) (slabMk x t)) 0 := by
      refine HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ ?_
      simpa only [HolderSpace.add_apply, HolderSpace.mul_apply, zero_smul, add_zero] using
        (hda p q t x).fun_mul (hcomm_deriv p q t x)
    have heq1 : (fun τ : ℝ ↦ rhs (slabMk (x + τ • e_i) t)) =
        fun τ : ℝ ↦ (χ_s (slabMk (x + τ • e_i) t) * Φt_s (slabMk (x + τ • e_i) t)) -
          ∑ p : Fin n, ∑ q : Fin n, (a p q * commTerm p q) (slabMk (x + τ • e_i) t) := by
      funext τ
      simp only [rhs, HolderSpace.sub_apply, HolderSpace.mul_apply, holderSpace_sum_apply]
    have heq2 : drhs (slabMk x t) =
        (dχ_i (slabMk x t) * Φt_s (slabMk x t) + χ_s (slabMk x t) * dΦt_s (slabMk x t)) -
          ∑ p : Fin n, ∑ q : Fin n,
            (da p q * commTerm p q + a p q * dcommTerm p q) (slabMk x t) := by
      simp only [drhs, HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.mul_apply,
        holderSpace_sum_apply]
    rw [heq1, heq2]
    simpa only [zero_smul, add_zero] using h1.fun_sub hsum
  have ha_on_χ (x : EuclideanSpace ℝ (Fin n)) (hxχ : x ∈ tsupport χ) (t : Icc t₀ t₁)
      (p q : Fin n) : a p q (slabMk x t) = A (x, fun j ↦ u j (slabMk x t)) p q := by
    have hψx : ψ x = 1 := (hψ_one x hxχ).self_of_nhds
    have hxψ : x ∈ tsupport ψ := subset_tsupport ψ (by simp [hψx])
    rw [ha_on_ψ x hψx t p q, hu_eq_on_ψ x hxψ t]
  have hΦ_on_χ (x : EuclideanSpace ℝ (Fin n)) (hxχ : x ∈ tsupport χ) (t : Icc t₀ t₁) :
      Φt_s (slabMk x t) = Φ_r k γ (x, jetVal n (r + 1) (fun j y ↦ u j (slabMk y t)) x) := by
    have hxψ : x ∈ tsupport ψ := subset_tsupport ψ (by simp [(hψ_one x hxχ).self_of_nhds])
    have hJ_x := (hJ_eq_nhds x (hψ'_one x hxψ) t).1
    have hzK : (x, J_ψ (slabMk x t)) ∈ K_Φ :=
      ⟨slabMk x t, show (slabMk x t : ParabolicSpaceTime _).space ∈ tsupport χ by
        rw [space_slabMk]; exact hxχ, Prod.ext (space_slabMk x t) rfl⟩
    simp only [Φt_s, HolderSpace.compCompactSupportContDiffSlab_apply, space_slabMk]
    rw [(hΦtilde_ev _ hzK).eq_of_nhds, hJ_x]
  have hpde_wχ :
      ParabolicC2HolderSpace.euclideanParabolicOperatorL hαr1.le a (fun _ ↦ 0) 0 w_χ = rhs :=
    spatial_bootstrap_cutoff_pde hαr1 A u Φ_r hpde_r k γ χ ψ hχ hχU hψ_one w_χ w_ψ
      hw_χ hw_ψ a commTerm χ_s Φt_s (fun x t ↦ by rw [hχ_s_val, space_slabMk])
      ha_on_χ hΦ_on_χ hcomm_val
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    χ x * spatialPartialDeriv n r γ (fun y ↦ u k (slabMk y ⟨t₀, left_mem_Icc.2 ht.le⟩)) x
  have hg₀_cd : ContDiff ℝ ∞ g₀ :=
    (smooth_partialDeriv_of_contDiffOn hU (hu₀ k) r γ).contDiff_smul_of_tsupport_subset
      hU hχ.contDiffOn hχU
  have hg₀_supp : HasCompactSupport g₀ := hχs.mul_right
  let dg₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ e_i) ∘ fderiv ℝ g₀
  have hdg₀_cd : ContDiff ℝ ∞ dg₀ :=
    (ContinuousLinearMap.apply ℝ ℝ e_i).contDiff.comp (hg₀_cd.fderiv_right (by simp))
  have hdg₀_supp : HasCompactSupport dg₀ :=
    (hg₀_supp.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℝ e_i))
  let dg_ck : CkHolderSpace 2 α_r (EuclideanSpace ℝ (Fin n)) ℝ :=
    CkHolderSpace.ofCompactSupportContDiff hαr1.le (hdg₀_cd.of_le (by simp)) hdg₀_supp
  have htrace_eq : ParabolicC2HolderSpace.spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ w_χ =
      CkHolderSpace.ofCompactSupportContDiff hαr1.le (hg₀_cd.of_le (by simp)) hg₀_supp := by
    ext x; simp [g₀, hw_χ]
  have hdg_tend := htrace_eq ▸
    tendsto_diffQuotCk_of_compactSupport_contDiff hβ0 hβα hαr1.le hg₀_cd hg₀_supp e_i
  obtain ⟨du, hdu_val, _, hdu_pde⟩ :=
    ParabolicC2HolderSpace.exists_spatialFDeriv_mem_parabolicC2HolderSpace
      hβ0 hβα hαr1 a da (fun _ ↦ 0) (fun _ ↦ 0) 0 0 rhs drhs hlam ha_low w_χ hpde_wχ e_i
      hda (fun _ _ _ ↦ hasDerivAt_const 0 0) (fun _ _ ↦ hasDerivAt_const 0 0) hdrhs
      dg_ck hdg_tend
  refine ⟨w_χ, du, hw_χ, hdu_val, fun x hx1 t ↦ ?_⟩
  have hx1_eq : χ =ᶠ[𝓝 x] Function.const _ (1 : ℝ) := hx1
  have hχx : χ x = 1 := hx1.self_of_nhds
  have hxχ : x ∈ tsupport χ := subset_tsupport χ (by simp [hχx])
  have hψ1 : ∀ᶠ y in 𝓝 x, ψ y = 1 := hψ_one x hxχ
  have hxψ : x ∈ tsupport ψ := subset_tsupport ψ (by simp [hψ1.self_of_nhds])
  have hJe := hJ_eq_nhds x (hψ'_one x hxψ) t
  have hdχi0 : dχ_i (slabMk x t) = 0 := by
    have hχ_fd0 : fderiv ℝ χ x = 0 := by rw [hx1_eq.fderiv_eq, fderiv_const]; rfl
    rw [hdχ_i_val, space_slabMk, hχ_fd0, zero_apply]
  have hcomm0 (p q : Fin n) : commTerm p q (slabMk x t) = 0 := (hcomm_zero x hx1 t p q).1
  have hdcomm0 (p q : Fin n) : dcommTerm p q (slabMk x t) = 0 := (hcomm_zero x hx1 t p q).2
  have hda_x (p q : Fin n) : da p q (slabMk x t) =
      fderiv ℝ (fun w ↦ A w p q) (x, jetBaseL (r + 2)
        (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x))
        (e_i, jetGradL i (r + 1) (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x)) := by
    have hu_eq : u_ψ (slabMk x t) =
        jetBaseL (r + 2) (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x) := by
      funext j
      simp only [u_ψ, HolderSpace.compLeftL_apply, hJe.1, jetBaseL_apply, jetVal_zero_apply]
    have hdu_eq : du_ψ (slabMk x t) =
        jetGradL i (r + 1) (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x) := by
      funext j
      have h1 : Fin.cons i (Fin.elim0 : Fin 0 → Fin n) = ![i] := by ext m; fin_cases m; rfl
      dsimp only [du_ψ]
      rw [HolderSpace.compLeftL_apply, hJe.2, jetBaseL_apply, jetGradL_apply]
      change jetShiftL i (r + 1) (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x)
        ⟨0, Nat.zero_lt_succ _⟩ j Fin.elim0 = _
      rw [jetShiftL_apply, h1]
    rw [hda_on_ψ x hψ1 t p q, hu_eq, hdu_eq]
  have hdΦ_x : dΦt_s (slabMk x t) =
      fderiv ℝ (Φ_r k γ) (x, jetTruncL (r + 1)
        (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x))
        (e_i, jetShiftL i (r + 1) (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x)) := by
    have hzK : (x, J_ψ (slabMk x t)) ∈ K_Φ :=
      ⟨slabMk x t, show (slabMk x t : ParabolicSpaceTime _).space ∈ tsupport χ by
        rw [space_slabMk]; exact hxχ, Prod.ext (space_slabMk x t) rfl⟩
    have htr_eq : J_ψ (slabMk x t) =
        jetTruncL (r + 1) (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x) := by
      rw [hJe.1]; funext s j δ; simp only [jetTruncL_apply, jetVal_apply]
    rw [hdΦt_val, space_slabMk, (hΦtilde_ev _ hzK).fderiv_eq, htr_eq, hJe.2]
  have hwχ_2 (p q : Fin n) :
      ParabolicC2HolderSpace.spatialSecondFDerivL w_χ (slabMk x t)
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        jetCoordL ⟨r + 2, Nat.lt_succ_self _⟩ k (Fin.cons p (Fin.cons q γ))
          (jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x) := by
    simpa only [jetCoordL_apply, jetVal_apply] using
      spatialSecondFDeriv_eq_partialDeriv_of_cutoff_one (u k) γ χ w_χ hw_χ hx1 t p q
  have hpde_pt := hdu_pde (slabMk x t)
  rw [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply] at hpde_pt
  simp only [HolderSpace.inclusionL_apply, HolderSpace.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, drhs, HolderSpace.sub_apply, HolderSpace.add_apply,
    HolderSpace.mul_apply, holderSpace_sum_apply, hdχi0, zero_add, hcomm0, mul_zero,
    hdcomm0, sub_zero, hχ_s_val, space_slabMk, hχx, one_mul, ha_on_χ x hxχ t,
    hda_x, hdΦ_x, hwχ_2] at hpde_pt
  simpa only [phiNext] using hpde_pt

/-- **Inductive spatial bootstrap**: all spatial derivatives of order `r` of a local
`ParabolicC2HolderSpace` solution of a uniformly elliptic diagonal quasilinear parabolic system
locally belong to `ParabolicC2HolderSpace α_r` (`0 < α_r < 1`) and satisfy the differentiated
parabolic equation with smooth RHS in `jetVal u (r + 1)`. -/
private theorem spatial_bootstrap
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Ω : Set (ι_sys → ℝ)} (hΩ : IsOpen Ω)
    (A : EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ) → Fin n → Fin n → ℝ)
    (hA_smooth : ∀ p q, ContDiffOn ℝ ∞ (fun z ↦ A z p q) (U ×ˢ Ω))
    (hA_ell : ∀ x ∈ U, ∀ y ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      0 < (Matrix.of fun p q ↦ A (x, y) p q).toQuadraticForm' ξ)
    (F : ι_sys → EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys 1 → ℝ)
    (hF_smooth : ∀ k, ContDiffOn ℝ ∞ (F k) (U ×ˢ jetDom n Ω 1))
    (u : ι_sys → slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ → ℝ)
    (hu_mem : ∀ x ∈ U, ∀ t : Icc t₀ t₁, (fun k ↦ u k (slabMk x t)) ∈ Ω)
    (hu₀ : ∀ k, ContDiffOn ℝ ∞
      (fun x ↦ u k (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩)) U)
    (hu_cut : ∀ (χ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∀ k, ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht,
        ∀ x t, w (slabMk x t) = χ x * u k (slabMk x t))
    (hpde : ∀ k, ∀ x ∈ U, ∀ t : Icc t₀ t₁,
      HasDerivWithinAt (fun s ↦ u k (slabMk x (projIcc t₀ t₁ ht.le s)))
        ((∑ p, ∑ q, A (x, fun j ↦ u j (slabMk x t)) p q *
            spatialPartialDeriv n 2 ![p, q] (fun y ↦ u k (slabMk y t)) x) +
          F k (x, jetVal n 1 (fun j y ↦ u j (slabMk y t)) x))
        (Icc t₀ t₁) t) :
    ∀ r : ℕ, ∃ (α_r : ℝ≥0), 0 < α_r ∧ α_r < 1 ∧
      (∀ (s : ℕ), s ≤ r → ∀ (k : ι_sys) (γ : Fin s → Fin n)
        (χ : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
        ∃ w : ParabolicC2HolderSpace α_r (EuclideanSpace ℝ (Fin n)) ℝ ht,
          ∀ x t, w (slabMk x t) =
            χ x * spatialPartialDeriv n s γ (fun y ↦ u k (slabMk y t)) x) ∧
      (∃ Φ : (k : ι_sys) → (Fin r → Fin n) →
          EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 1) → ℝ,
        (∀ k γ, ContDiffOn ℝ ∞ (Φ k γ) (U ×ˢ jetDom n Ω (r + 1))) ∧
        (∀ k γ, ∀ x ∈ U, ∀ t : Icc t₀ t₁,
          HasDerivWithinAt
            (fun τ ↦ spatialPartialDeriv n r γ
              (fun y ↦ u k (slabMk y (projIcc t₀ t₁ ht.le τ))) x)
            ((∑ p, ∑ q, A (x, fun j ↦ u j (slabMk x t)) p q *
                spatialPartialDeriv n (r + 2) (Fin.cons p (Fin.cons q γ))
                  (fun y ↦ u k (slabMk y t)) x) +
              Φ k γ (x, jetVal n (r + 1) (fun j y ↦ u j (slabMk y t)) x))
            (Icc t₀ t₁) t)) := by
  classical
  intro r
  induction r with
  | zero =>
    refine ⟨α, hα0, hα1, ?_, ?_⟩
    · intro s hs k γ χ hχ hχs hχU
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      simpa only [partialDeriv_zero] using hu_cut χ hχ hχs hχU k
    · refine ⟨fun k _ ↦ F k, fun k _ ↦ hF_smooth k, fun k γ x hxU t ↦ ?_⟩
      have hγ : γ = Fin.elim0 := Subsingleton.elim _ _
      subst hγ
      have h2eq (p q : Fin n) :
          Fin.cons p (Fin.cons q (Fin.elim0 : Fin 0 → Fin n)) = ![p, q] := by
        ext j; fin_cases j <;> rfl
      simpa only [partialDeriv_zero, h2eq] using hpde k x hxU t
  | succ r ih =>
    obtain ⟨α_r, hαr0, hαr1, hcut_r, Φ_r, hΦr_sm, hpde_r⟩ := ih
    let β : ℝ≥0 := α_r / 2
    have hβ0 : 0 < β := half_pos hαr0
    have hβα : β < α_r := NNReal.half_lt_self hαr0.ne'
    have hβ1 : β < 1 := hβα.trans hαr1
    have hstep_loc := spatial_bootstrap_step hαr0 hαr1 hU hΩ A hA_smooth hA_ell u hu_mem hu₀
      hcut_r Φ_r hΦr_sm hpde_r
    -- Assemble the `(r + 1)`-level induction conclusion.
    refine ⟨β, hβ0, hβ1, ?_, phiNext A Φ_r,
      contDiffOn_phiNext hU hΩ A hA_smooth Φ_r hΦr_sm, ?_⟩
    · intro s hs k γ' χ' hχ' hχ's hχ'U
      rcases Nat.lt_or_eq_of_le hs with hlt | rfl
      · obtain ⟨w, hw⟩ := hcut_r s (Nat.lt_succ_iff.1 hlt) k γ' χ' hχ' hχ's hχ'U
        exact ⟨ParabolicC2HolderSpace.embedL hβα.le w, fun x t ↦ by
          simp [hw]⟩
      · obtain ⟨χ, hχ, _, hχ_one, hχs, hχU⟩ :=
          hχ's.exists_contDiff_cutoff_eventuallyEq_one hU hχ'U
        obtain ⟨w_χ, du, hw_χ, hdu_val, _⟩ := hstep_loc k γ' χ hχ hχs hχU
        refine ⟨ParabolicC2HolderSpace.mulCompactSupportSmooth hβ1.le hχ' hχ's du,
          fun x t ↦ ?_⟩
        rw [ParabolicC2HolderSpace.mulCompactSupportSmooth_apply, space_slabMk, hdu_val]
        by_cases hx : x ∈ tsupport χ'
        · have hev : (fun y ↦ w_χ (slabMk y t)) =ᶠ[𝓝 x]
              spatialPartialDeriv n r (Fin.tail γ') (fun y ↦ u k (slabMk y t)) := by
            filter_upwards [hχ_one x hx] with y hy
            rw [hw_χ, hy, one_mul]
          rw [← (w_χ.hasSpatialFDerivAt t x).fderiv, hev.fderiv_eq, partialDeriv_succ]
        · have h0 : χ' x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [h0]
    · intro k γ' x hxU t
      obtain ⟨χ, hχ, _, hχ_one, hχs, hχU⟩ :=
        isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one hU
          (Set.singleton_subset_iff.2 hxU)
      have hx1 : ∀ᶠ y in 𝓝 x, χ y = 1 := hχ_one x rfl
      obtain ⟨w_χ, du, hw_χ, hdu_val, hdu_pde⟩ := hstep_loc k γ' χ hχ hχs hχU
      have hdu_eq_t (τ : Icc t₀ t₁) :
          du (slabMk x τ) = spatialPartialDeriv n (r + 1) γ' (fun y ↦ u k (slabMk y τ)) x := by
        have hev : (fun y ↦ w_χ (slabMk y τ)) =ᶠ[𝓝 x]
            spatialPartialDeriv n r (Fin.tail γ') (fun y ↦ u k (slabMk y τ)) := by
          filter_upwards [hx1] with y hy
          rw [hw_χ, hy, one_mul]
        rw [hdu_val, ← (w_χ.hasSpatialFDerivAt τ x).fderiv, hev.fderiv_eq, partialDeriv_succ]
      have hdu_eq_nhds : (fun y ↦ du (slabMk y t)) =ᶠ[𝓝 x]
          spatialPartialDeriv n (r + 1) γ' (fun y ↦ u k (slabMk y t)) := by
        filter_upwards [eventually_eventually_nhds.2 hx1] with y hy
        have hev : (fun z ↦ w_χ (slabMk z t)) =ᶠ[𝓝 y]
            spatialPartialDeriv n r (Fin.tail γ') (fun z ↦ u k (slabMk z t)) := by
          filter_upwards [hy] with z hz
          rw [hw_χ, hz, one_mul]
        rw [hdu_val, ← (w_χ.hasSpatialFDerivAt t y).fderiv, hev.fderiv_eq, partialDeriv_succ]
      have hdu_2 (p q : Fin n) :
          ParabolicC2HolderSpace.spatialSecondFDerivL du (slabMk x t)
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
            spatialPartialDeriv n (r + 3) (Fin.cons p (Fin.cons q γ'))
              (fun y ↦ u k (slabMk y t)) x := by
        rw [← partialDeriv_two_parabolic du p q t x]
        have hev_1 : spatialPartialDeriv n 1 ![q] (fun y ↦ du (slabMk y t)) =ᶠ[𝓝 x]
            spatialPartialDeriv n (r + 2) (Fin.cons q γ') (fun y ↦ u k (slabMk y t)) := by
          filter_upwards [eventually_eventually_nhds.2 hdu_eq_nhds] with y hy
          simp only [partialDeriv_succ, Matrix.cons_val_zero, Fin.tail_cons, Fin.cons_zero]
          have h0 : spatialPartialDeriv n 0 (Fin.tail ![q]) (fun y ↦ du (slabMk y t)) =
              fun y ↦ du (slabMk y t) := funext fun z ↦ partialDeriv_zero _ _ _ _
          rw [h0, Filter.EventuallyEq.fderiv_eq hy]
        have htail : Fin.tail ![p, q] = ![q] := by funext m; fin_cases m; rfl
        simp only [partialDeriv_succ, Matrix.cons_val_zero, htail, Fin.tail_cons, Fin.cons_zero]
        rw [hev_1.fderiv_eq]
      have htime : ParabolicC2HolderSpace.timeDerivL du (slabMk x t) =
          (∑ p : Fin n, ∑ q : Fin n, A (x, fun j ↦ u j (slabMk x t)) p q *
              spatialPartialDeriv n (r + 3) (Fin.cons p (Fin.cons q γ'))
                (fun y ↦ u k (slabMk y t)) x) +
            phiNext A Φ_r k γ'
              (x, jetVal n (r + 2) (fun j y ↦ u j (slabMk y t)) x) := by
        have h := hdu_pde x hx1 t
        simp_rw [hdu_2] at h
        linarith
      have hd := du.hasTimeDerivWithinAt x t
      have heq : ParabolicC2HolderSpace.timeExtension ht.le du x =
          fun τ ↦ spatialPartialDeriv n (r + 1) γ'
            (fun y ↦ u k (slabMk y (projIcc t₀ t₁ ht.le τ))) x :=
        funext fun τ ↦ by
          rw [ParabolicC2HolderSpace.timeExtension_def]
          exact hdu_eq_t (projIcc t₀ t₁ ht.le τ)
      rwa [heq, htime] at hd

end SpatialBootstrap

/-! ### 4. Step B: Joint Space-Time Smoothness -/

section JointSmoothness

variable {n : ℕ} {ι_sys : Type*} [Fintype ι_sys]

/-- **Local joint `C^∞` bootstrap for diagonal quasilinear parabolic systems**: if `u` is locally
in `ParabolicC2HolderSpace α` (`0 < α < 1`) on `U × [t₀, t₁]`, takes values in an open set
`Ω`, has smooth initial data at `t₀`, and solves
`∂_t u_k - ∑_{p,q} A_{pq}(x, u) ∂_p ∂_q u_k = F_k(x, u, ∇u)` with smooth pointwise
elliptic `A` and smooth `F`, then every component `u_k` is jointly `ContDiffOn ℝ ∞` on
`U ×ˢ Icc t₀ t₁`. -/
theorem contDiffOn_of_quasilinear_parabolic
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Ω : Set (ι_sys → ℝ)} (hΩ : IsOpen Ω)
    (A : EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ) → Fin n → Fin n → ℝ)
    (hA_smooth : ∀ p q, ContDiffOn ℝ ∞ (fun z ↦ A z p q) (U ×ˢ Ω))
    (hA_ell : ∀ x ∈ U, ∀ y ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      0 < (Matrix.of fun p q ↦ A (x, y) p q).toQuadraticForm' ξ)
    (F : ι_sys → EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys 1 → ℝ)
    (hF_smooth : ∀ k, ContDiffOn ℝ ∞ (F k) (U ×ˢ jetDom n Ω 1))
    (u : ι_sys → slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ → ℝ)
    (hu_mem : ∀ x ∈ U, ∀ t : Icc t₀ t₁, (fun k ↦ u k (slabMk x t)) ∈ Ω)
    (hu₀ : ∀ k, ContDiffOn ℝ ∞
      (fun x ↦ u k (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩)) U)
    (hu_cut : ∀ (χ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∀ k, ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht,
        ∀ x t, w (slabMk x t) = χ x * u k (slabMk x t))
    (hpde : ∀ k, ∀ x ∈ U, ∀ t : Icc t₀ t₁,
      HasDerivWithinAt (fun s ↦ u k (slabMk x (projIcc t₀ t₁ ht.le s)))
        ((∑ p, ∑ q, A (x, fun j ↦ u j (slabMk x t)) p q *
            spatialPartialDeriv n 2 ![p, q] (fun y ↦ u k (slabMk y t)) x) +
          F k (x, jetVal n 1 (fun j y ↦ u j (slabMk y t)) x))
        (Icc t₀ t₁) t) :
    ∀ k, ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u k (slabMk q.1 (projIcc t₀ t₁ ht.le q.2)))
      (U ×ˢ Icc t₀ t₁) := by
  classical
  have hboot := spatial_bootstrap hα0 hα1 hU hΩ A hA_smooth hA_ell F hF_smooth u hu_mem hu₀
    hu_cut hpde
  -- Extract smooth time-derivative maps `T_r` for every order `r`.
  let Φ_all (r : ℕ) : (k : ι_sys) → (Fin r → Fin n) →
      EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (r + 1) → ℝ :=
    Classical.choose (Classical.choose_spec (hboot r)).2.2.2
  have hΦ_sm (r : ℕ) (k : ι_sys) (γ : Fin r → Fin n) :
      ContDiffOn ℝ ∞ (Φ_all r k γ) (U ×ˢ jetDom n Ω (r + 1)) :=
    (Classical.choose_spec (Classical.choose_spec (hboot r)).2.2.2).1 k γ
  have hΦ_pde (r : ℕ) (k : ι_sys) (γ : Fin r → Fin n) (x : EuclideanSpace ℝ (Fin n))
      (hx : x ∈ U) (t : Icc t₀ t₁) :=
    (Classical.choose_spec (Classical.choose_spec (hboot r)).2.2.2).2 k γ x hx t
  -- Package `J_u m (x, t) = jetVal n m (u · t) x`.
  let J_u (m : ℕ) (q : EuclideanSpace ℝ (Fin n) × ℝ) : SpatialJet n ι_sys m :=
    jetVal n m (fun j y ↦ u j (slabMk y (projIcc t₀ t₁ ht.le q.2))) q.1
  have hJu_mem (m : ℕ) {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : q ∈ U ×ˢ Icc t₀ t₁) :
      (q.1, J_u m q) ∈ U ×ˢ jetDom n Ω m :=
    ⟨hq.1, by
      simpa [J_u, mem_jetDom, jetVal_zero_apply] using
        hu_mem q.1 hq.1 (projIcc t₀ t₁ ht.le q.2)⟩
  -- Continuity of `J_u m` on `U ×ˢ Icc t₀ t₁`.
  have hJu_cont (m : ℕ) : ContinuousOn (J_u m) (U ×ˢ Icc t₀ t₁) := by
    refine continuousOn_pi.2 fun s ↦ continuousOn_pi.2 fun k ↦ continuousOn_pi.2 fun γ ↦ ?_
    intro ⟨x, t⟩ ⟨hxU, htI⟩
    obtain ⟨χ, hχ, _, hχ_one, hχs, hχU⟩ :=
      isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one hU
        (Set.singleton_subset_iff.2 hxU)
    have hspec := Classical.choose_spec (hboot m)
    obtain ⟨w, hw⟩ := hspec.2.2.1 s (Nat.le_of_lt_succ s.isLt) k γ χ hχ hχs hχU
    have hw_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        w (slabMk q.1 (projIcc t₀ t₁ ht.le q.2))) :=
      (ParabolicC2HolderSpace.valueL w).continuous.comp
        (continuous_slabMk.comp (continuous_fst.prodMk
          (continuous_projIcc (h := ht.le) |>.comp continuous_snd)))
    have hev :
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ J_u m q s k γ) =ᶠ[
          𝓝[U ×ˢ Icc t₀ t₁] (x, t)]
          fun q ↦ w (slabMk q.1 (projIcc t₀ t₁ ht.le q.2)) := by
      have hnhds : {y | χ y = 1} ×ˢ (univ : Set ℝ) ∈ 𝓝 (x, t) :=
        prod_mem_nhds (hχ_one x rfl) univ_mem
      filter_upwards [nhdsWithin_le_nhds hnhds] with ⟨y, τ⟩ hy
      have hy1 : χ y = 1 := hy.1
      simp only [J_u, jetVal_apply, hw, hy1, one_mul]
    exact (hw_cont.continuousWithinAt).congr_of_eventuallyEq hev (by
      have h1 : χ x = 1 := Filter.EventuallyEq.eq_of_nhds (hχ_one x rfl)
      simp [J_u, jetVal_apply, hw, h1])
  -- Spatial directional derivative of `J_u m` on `U ×ˢ Icc t₀ t₁`.
  have hJu_dx (m : ℕ) (i : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U)
      {t : ℝ} (htI : t ∈ Icc t₀ t₁) :
      HasDerivAt (fun τ : ℝ ↦ J_u m (x + τ • EuclideanSpace.single i 1, t))
        (jetShiftL i m (J_u (m + 1) (x, t))) 0 := by
    refine hasDerivAt_pi_fin fun s ↦ hasDerivAt_pi_fin fun k ↦ hasDerivAt_pi_fin fun γ ↦ ?_
    obtain ⟨χ, hχ, _, hχ_one, hχs, hχU⟩ :=
      isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one hU
        (Set.singleton_subset_iff.2 hxU)
    have hspec := Classical.choose_spec (hboot m)
    obtain ⟨w, hw⟩ := hspec.2.2.1 s (Nat.le_of_lt_succ s.isLt) k γ χ hχ hχs hχU
    have hx1 : ∀ᶠ y in 𝓝 x, χ y = 1 := hχ_one x rfl
    have hev : (fun y ↦ w (slabMk y (projIcc t₀ t₁ ht.le t))) =ᶠ[𝓝 x]
        spatialPartialDeriv n s γ (fun y ↦ u k (slabMk y (projIcc t₀ t₁ ht.le t))) := by
      filter_upwards [hx1] with y hy
      rw [hw, hy, one_mul]
    have hd := hasDerivAt_comp_add_smul
      (w.hasSpatialFDerivAt (projIcc t₀ t₁ ht.le t) x) (EuclideanSpace.single i 1)
    have hfd_eq : ParabolicC2HolderSpace.spatialFDerivL w
        (slabMk x (projIcc t₀ t₁ ht.le t)) (EuclideanSpace.single i 1) =
        jetShiftL i m (J_u (m + 1) (x, t)) s k γ := by
      rw [← (w.hasSpatialFDerivAt (projIcc t₀ t₁ ht.le t) x).fderiv, hev.fderiv_eq]
      simp [J_u, jetShiftL_apply, jetVal_apply]
    have hev_τ :
        (fun τ : ℝ ↦ J_u m (x + τ • EuclideanSpace.single i 1, t) s k γ) =ᶠ[𝓝 0]
          fun τ : ℝ ↦ w (slabMk (x + τ • EuclideanSpace.single i 1)
            (projIcc t₀ t₁ ht.le t)) := by
      have hcont : Continuous (fun τ : ℝ ↦ x + τ • EuclideanSpace.single i 1) := by fun_prop
      have hpre := hcont.tendsto 0 |>.eventually (by simpa using hx1)
      filter_upwards [hpre] with τ hτ
      simp only [J_u, jetVal_apply, hw, hτ, one_mul]
    rw [hfd_eq] at hd
    exact hd.congr_of_eventuallyEq hev_τ
  -- Smooth time-evolution map `T_m : E × SpatialJet (m + 2) → SpatialJet m`.
  let T_m (m : ℕ) (z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 2)) :
      SpatialJet n ι_sys m :=
    fun s k γ ↦
      (∑ p : Fin n, ∑ q : Fin n, A (z.1, jetBaseL (m + 2) z.2) p q *
        z.2 ⟨(s : ℕ) + 2, by omega⟩ k (Fin.cons p (Fin.cons q γ))) +
      Φ_all s k γ (z.1, fun r j δ ↦ z.2 ⟨r, by omega⟩ j δ)
  have hTm_sm (m : ℕ) : ContDiffOn ℝ ∞ (T_m m) (U ×ˢ jetDom n Ω (m + 2)) := by
    refine contDiffOn_pi.2 fun s ↦ contDiffOn_pi.2 fun k ↦ contDiffOn_pi.2 fun γ ↦ ?_
    have hbase : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 2) ↦
          (z.1, jetBaseL (n := n) (ι_sys := ι_sys) (m + 2) z.2)) :=
      contDiff_fst.prodMk
        ((jetBaseL (n := n) (ι_sys := ι_sys) (m + 2)).contDiff.comp contDiff_snd)
    have hsum : ContDiffOn ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 2) ↦
          ∑ p : Fin n, ∑ q : Fin n, A (z.1, jetBaseL (m + 2) z.2) p q *
            jetCoordL ⟨(s : ℕ) + 2, by omega⟩ k (Fin.cons p (Fin.cons q γ)) z.2)
        (U ×ˢ jetDom n Ω (m + 2)) :=
      ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q _ ↦
        ((hA_smooth p q).comp hbase.contDiffOn
          fun z (hz : z ∈ U ×ˢ jetDom n Ω (m + 2)) ↦
            ⟨hz.1, (jetBaseL_mem_iff (m + 2) z.2).2 hz.2⟩).mul
          ((jetCoordL (n := n) (ι_sys := ι_sys) ⟨(s : ℕ) + 2, by omega⟩ k
            (Fin.cons p (Fin.cons q γ))).contDiff.comp contDiff_snd).contDiffOn
    let proj_s : SpatialJet n ι_sys (m + 2) →L[ℝ] SpatialJet n ι_sys ((s : ℕ) + 1) :=
      LinearMap.toContinuousLinearMap
        { toFun J r j δ := J ⟨r, by omega⟩ j δ
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
    have hΦpart : ContDiffOn ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 2) ↦
          Φ_all s k γ (z.1, proj_s z.2))
        (U ×ˢ jetDom n Ω (m + 2)) :=
      (hΦ_sm s k γ).comp (contDiff_fst.prodMk (proj_s.contDiff.comp contDiff_snd)).contDiffOn
        fun z (hz : z ∈ U ×ˢ jetDom n Ω (m + 2)) ↦
          ⟨hz.1, by simpa [mem_jetDom, proj_s] using hz.2⟩
    have hsum_eq : (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 2) ↦
          ∑ p : Fin n, ∑ q : Fin n, A (z.1, jetBaseL (m + 2) z.2) p q *
            jetCoordL ⟨(s : ℕ) + 2, by omega⟩ k (Fin.cons p (Fin.cons q γ)) z.2) =
        fun z ↦ ∑ p : Fin n, ∑ q : Fin n, A (z.1, jetBaseL (m + 2) z.2) p q *
          z.2 ⟨(s : ℕ) + 2, by omega⟩ k (Fin.cons p (Fin.cons q γ)) := by
      funext z; simp [jetCoordL_apply]
    rw [hsum_eq] at hsum
    exact hsum.add hΦpart
  have hJu_dt (m : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U)
      {t : ℝ} (htI : t ∈ Icc t₀ t₁) :
      HasDerivWithinAt (fun τ : ℝ ↦ J_u m (x, τ))
        (T_m m (x, J_u (m + 2) (x, t))) (Icc t₀ t₁) t := by
    refine hasDerivWithinAt_pi_fin fun s ↦ hasDerivWithinAt_pi_fin fun k ↦
      hasDerivWithinAt_pi_fin fun γ ↦ ?_
    have h := hΦ_pde s k γ x hxU ⟨t, htI⟩
    have hbase : jetBaseL (m + 2) (J_u (m + 2) (x, t)) = fun j ↦ u j (slabMk x ⟨t, htI⟩) := by
      funext j
      simp [J_u, jetBaseL_apply, jetVal_zero_apply, projIcc_of_mem ht.le htI]
    have hjet : (fun (r : Fin ((s : ℕ) + 2)) j δ ↦
        J_u (m + 2) (x, t) ⟨r, by omega⟩ j δ) =
        jetVal n ((s : ℕ) + 1) (fun j y ↦ u j (slabMk y ⟨t, htI⟩)) x := by
      funext r j δ
      simp [J_u, jetVal_apply, projIcc_of_mem ht.le htI]
    have hval : T_m m (x, J_u (m + 2) (x, t)) s k γ =
        (∑ p : Fin n, ∑ q : Fin n, A (x, fun j ↦ u j (slabMk x ⟨t, htI⟩)) p q *
            spatialPartialDeriv n ((s : ℕ) + 2) (Fin.cons p (Fin.cons q γ))
              (fun y ↦ u k (slabMk y ⟨t, htI⟩)) x) +
          Φ_all s k γ
            (x, jetVal n ((s : ℕ) + 1) (fun j y ↦ u j (slabMk y ⟨t, htI⟩)) x) := by
      dsimp only [T_m]
      rw [hbase, hjet]
      simp [J_u, jetVal_apply, projIcc_of_mem ht.le htI]
    have hfun : (fun τ : ℝ ↦ J_u m (x, τ) s k γ) =
        fun τ ↦ spatialPartialDeriv n s γ
          (fun y ↦ u k (slabMk y (projIcc t₀ t₁ ht.le τ))) x :=
      funext fun τ ↦ jetVal_apply n m _ x s k γ
    rw [hfun, hval]
    exact h
  -- Induct on `d : ℕ`: every smooth function of `(x, J_u m q)` is `ContDiffOn ℝ d`.
  have hmain : ∀ (d : ℕ) (m : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (Ψ : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys m → G),
      ContDiffOn ℝ ∞ Ψ (U ×ˢ jetDom n Ω m) →
      ContDiffOn ℝ d (fun q ↦ Ψ (q.1, J_u m q)) (U ×ˢ Icc t₀ t₁) := by
    intro d
    induction d with
    | zero =>
      intro m G _ _ Ψ hΨ
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hΨ.continuousOn.comp (continuousOn_fst.prodMk (hJu_cont m)) fun q hq ↦ hJu_mem m hq
    | succ d ihd =>
      intro m G _ _ Ψ hΨ
      have hdom_open : IsOpen (U ×ˢ jetDom n Ω m) := hU.prod (isOpen_jetDom hΩ m)
      have huniq : UniqueDiffOn ℝ (U ×ˢ Icc t₀ t₁) :=
        hU.uniqueDiffOn.prod (uniqueDiffOn_Icc ht)
      rw [Nat.cast_add, Nat.cast_one,
        contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huniq]
      refine ⟨fun h ↦ by simp at h, ?_⟩
      -- Define smooth jet maps `Ψ_x i` (order `m + 1`) and `Ψ_t` (order `m + 2`).
      let Ψ_x (i : Fin n) (z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 1)) : G :=
        fderiv ℝ Ψ (z.1, jetTruncL m z.2) (EuclideanSpace.single i 1, jetShiftL i m z.2)
      let proj2 : SpatialJet n ι_sys (m + 2) →L[ℝ] SpatialJet n ι_sys m :=
        (jetTruncL m).comp (jetTruncL (m + 1))
      let Ψ_t (z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 2)) : G :=
        fderiv ℝ Ψ (z.1, proj2 z.2) (0, T_m m z)
      have hdΨ : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (U ×ˢ jetDom n Ω m) := by
        refine (hΨ.fderivWithin hdom_open.uniqueDiffOn (m := ∞) (by simp)).congr fun z hz ↦ ?_
        rw [fderivWithin_of_isOpen hdom_open hz]
      have hΨx_sm (i : Fin n) : ContDiffOn ℝ ∞ (Ψ_x i) (U ×ˢ jetDom n Ω (m + 1)) := by
        have hcomp : ContDiffOn ℝ ∞
            (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 1) ↦
              fderiv ℝ Ψ (z.1, jetTruncL (n := n) (ι_sys := ι_sys) m z.2))
            (U ×ˢ jetDom n Ω (m + 1)) :=
          hdΨ.comp (contDiff_fst.prodMk
            ((jetTruncL (n := n) (ι_sys := ι_sys) m).contDiff.comp contDiff_snd)).contDiffOn
            fun z hz ↦ ⟨hz.1, (jetTruncL_mem_jetDom_iff m z.2).2 hz.2⟩
        exact hcomp.clm_apply
          (contDiff_const.prodMk
            ((jetShiftL (n := n) (ι_sys := ι_sys) i m).contDiff.comp contDiff_snd)).contDiffOn
      have hΨt_sm : ContDiffOn ℝ ∞ Ψ_t (U ×ˢ jetDom n Ω (m + 2)) := by
        have hcomp : ContDiffOn ℝ ∞
            (fun z : EuclideanSpace ℝ (Fin n) × SpatialJet n ι_sys (m + 2) ↦
              fderiv ℝ Ψ (z.1, proj2 z.2)) (U ×ˢ jetDom n Ω (m + 2)) :=
          hdΨ.comp (contDiff_fst.prodMk (proj2.contDiff.comp contDiff_snd)).contDiffOn
            fun z hz ↦ ⟨hz.1, (jetTruncL_mem_jetDom_iff m _).2
              ((jetTruncL_mem_jetDom_iff (m + 1) z.2).2 hz.2)⟩
        exact hcomp.clm_apply (contDiffOn_const.prodMk (hTm_sm m))
      have hdx_cd (i : Fin n) :
          ContDiffOn ℝ d (fun q ↦ Ψ_x i (q.1, J_u (m + 1) q)) (U ×ˢ Icc t₀ t₁) :=
        ihd (m + 1) (Ψ_x i) (hΨx_sm i)
      have hdt_cd : ContDiffOn ℝ d (fun q ↦ Ψ_t (q.1, J_u (m + 2) q)) (U ×ˢ Icc t₀ t₁) :=
        ihd (m + 2) Ψ_t hΨt_sm
      let f' (q : EuclideanSpace ℝ (Fin n) × ℝ) :
          (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] G :=
        (∑ i : Fin n, ContinuousLinearMap.smulRight
          ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ))
          (Ψ_x i (q.1, J_u (m + 1) q))) +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ _ ℝ)
          (Ψ_t (q.1, J_u (m + 2) q))
      refine ⟨f', ?_, fun q hq ↦ ?_⟩
      · have hsmul_cont (L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ)
            {g : EuclideanSpace ℝ (Fin n) × ℝ → G}
            (hg : ContDiffOn ℝ d g (U ×ˢ Icc t₀ t₁)) :
            ContDiffOn ℝ d (fun q ↦ ContinuousLinearMap.smulRight L (g q))
              (U ×ˢ Icc t₀ t₁) :=
          ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n) × ℝ) G
            L).contDiff.of_le le_top).comp_contDiffOn hg
        exact (ContDiffOn.sum fun i _ ↦ hsmul_cont _ (hdx_cd i)).add (hsmul_cont _ hdt_cd)
      · refine hasFDerivWithinAt_of_continuous_partials_prod_Icc hU ht
          (fun i ↦ (hdx_cd i).continuousOn) hdt_cd.continuousOn ?_ ?_ hq
        · intro i x hxU t htI
          have hlin : HasDerivAt
              (fun τ : ℝ ↦ (x + τ • EuclideanSpace.single i 1,
                J_u m (x + τ • EuclideanSpace.single i 1, t)))
              (EuclideanSpace.single i 1, jetShiftL i m (J_u (m + 1) (x, t))) 0 :=
            HasDerivAt.prodMk (hasDerivAt_add_smul x (EuclideanSpace.single i 1))
              (hJu_dx m i hxU htI)
          have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (x, J_u m (x, t))) (x, J_u m (x, t)) :=
            ((hΨ.contDiffAt (hdom_open.mem_nhds
              (hJu_mem m (q := (x, t)) ⟨hxU, htI⟩))).differentiableAt (by simp)).hasFDerivAt
          have htr : jetTruncL m (J_u (m + 1) (x, t)) = J_u m (x, t) := by
            funext s j δ; simp [J_u, jetTruncL_apply, jetVal_apply]
          have hΨd' : HasFDerivAt Ψ (fderiv ℝ Ψ (x, J_u m (x, t)))
              (x + (0 : ℝ) • EuclideanSpace.single i 1,
                J_u m (x + (0 : ℝ) • EuclideanSpace.single i 1, t)) := by
            simpa using hΨd
          simpa [Function.comp_def, Ψ_x, htr] using hΨd'.comp_hasDerivAt (0 : ℝ) hlin
        · intro x hxU t htI
          have hlin : HasDerivWithinAt (fun τ : ℝ ↦ (x, J_u m (x, τ)))
              (0, T_m m (x, J_u (m + 2) (x, t))) (Icc t₀ t₁) t :=
            (hasDerivWithinAt_const t (Icc t₀ t₁) x).prodMk (hJu_dt m hxU htI)
          have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (x, J_u m (x, t))) (x, J_u m (x, t)) :=
            ((hΨ.contDiffAt (hdom_open.mem_nhds
              (hJu_mem m (q := (x, t)) ⟨hxU, htI⟩))).differentiableAt (by simp)).hasFDerivAt
          have htr : proj2 (J_u (m + 2) (x, t)) = J_u m (x, t) := by
            funext s j δ; simp [proj2, J_u, jetTruncL_apply, jetVal_apply]
          simpa [Function.comp_def, Ψ_t, htr] using hΨd.comp_hasDerivWithinAt t hlin
  intro k
  rw [contDiffOn_infty]
  intro d
  simpa [J_u, jetCoordL_apply, jetVal_zero_apply] using
    hmain d 0 (fun z ↦ jetCoordL (n := n) (ι_sys := ι_sys) (0 : Fin 1) k Fin.elim0 z.2)
      ((jetCoordL (n := n) (ι_sys := ι_sys) (0 : Fin 1) k Fin.elim0).contDiff.comp
        contDiff_snd).contDiffOn

end JointSmoothness

end TauCeti
