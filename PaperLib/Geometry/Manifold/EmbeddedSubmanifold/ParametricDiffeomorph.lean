module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Diffeomorphism
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Parametric Diffeomorphism Inverses and Smoothness Along Unique-Derivative Sets

Higher-order inverse regularity (`C^q` for `q ≤ ∞`) along sets with unique derivatives and
along closed embedded submanifolds parameterized over `[0, 1]`.

1. **Left-inverse regularity on unique-derivative sets**: If `f : F → E` is `C^q` (`q ≤ ∞`) on a
   `UniqueDiffOn 𝕜` set `t`, `g : E → F` is continuous on a `UniqueDiffOn 𝕜` set `s` mapping `s`
   into `t` with `f (g x) = x` on `s`, and `fderivWithin 𝕜 f t (g x)` is invertible for every
   `x ∈ s` (`[CompleteSpace F]`), then `g` is `C^q` on `s`
   (`Manifold.contDiffOn_leftInverse_of_uniqueDiffOn`), with an open-domain specialization
   `Manifold.contDiffOn_leftInverse_of_isOpen`.
2. **Parametric submanifold inverse regularity**: Given a closed `d`-dimensional `C^{rM}` embedded
   submanifold `M ⊆ EuclideanSpace ℝ (Fin n)`, an open set `U`, regularity `1 ≤ q ≤ rM` with
   `q ≤ ∞`, a `C^q` map `r` on `U`, a family `Z : ℝ → Set (EuclideanSpace ℝ (Fin n))` with
   `Z t ⊆ U` for `t ∈ [0, 1]`, and a `C^q` family `φ` on `[0, 1] ×ˢ M` such that each
   `φ t : M → Z t` and `r : Z t → M` are `C^q` submanifold diffeomorphisms with uniform
   displacement bound `‖r (φ t x) - x‖ ≤ C`, the parametric inverse
   `(t, y) ↦ Function.invFunOn r (Z t) y` is `C^q` on `[0, 1] ×ˢ M`
   (`Manifold.contDiffOn_parametric_invFunOn_of_bijOn`).

## Main declarations

- `Manifold.contDiffOn_leftInverse_of_uniqueDiffOn`,
  `Manifold.contDiffOn_leftInverse_of_isOpen`.
- `Manifold.contDiffOn_parametric_invFunOn_of_bijOn`.

## References

* Anna Valette, Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*,
  arXiv:2403.03164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace Manifold

/-! ### Left-inverse regularity on sets with unique derivatives -/

section LeftInverseRegularity

private theorem contDiffOn_leftInverse_of_uniqueDiffOn_nat
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    ∀ (m : ℕ) {s : Set E} {t : Set F},
      UniqueDiffOn 𝕜 s → UniqueDiffOn 𝕜 t →
      ∀ {f : F → E} {g : E → F},
        ContDiffOn 𝕜 m f t → ContinuousOn g s → Set.MapsTo g s t →
        (∀ x ∈ s, f (g x) = x) →
        (∀ x ∈ s, (fderivWithin 𝕜 f t (g x)).IsInvertible) →
        ContDiffOn 𝕜 m g s
  | 0, _, _, _, _, _, _, _, hg, _, _, _ => contDiffOn_zero.2 hg
  | m + 1, s, t, hs, ht, f, g, hf, hg, hmaps, hinv, he => by
    have hsucc : ContDiffOn 𝕜 ((m : ℕ∞ω) + 1) f t := by simpa [Nat.cast_add] using hf
    have hf_diff : DifferentiableOn 𝕜 f t := hsucc.differentiableOn (by simp)
    have hhas : ∀ x ∈ s, ∃ A : F ≃L[𝕜] E,
        (A : F →L[𝕜] E) = fderivWithin 𝕜 f t (g x) ∧
        HasFDerivWithinAt g (A.symm : E →L[𝕜] F) s x := by
      intro x hx
      obtain ⟨A, hA⟩ := he x hx
      have hfA : HasFDerivWithinAt f (A : F →L[𝕜] E) t (g x) := by
        rw [hA]
        exact (hf_diff (g x) (hmaps hx)).hasFDerivWithinAt
      have hg_tend : Tendsto g (𝓝[s] x) (𝓝[t] (g x)) :=
        tendsto_nhdsWithin_iff.2 ⟨hg x hx, eventually_mem_nhdsWithin.mono fun _ hy ↦ hmaps hy⟩
      have hfg : ∀ᶠ y in 𝓝[s] x, f (g y) = y :=
        eventually_mem_nhdsWithin.mono fun y hy ↦ hinv y hy
      exact ⟨A, hA, hfA.of_local_left_inverse hg_tend hx hfg⟩
    have hg_diff : DifferentiableOn 𝕜 g s := fun x hx ↦ by
      obtain ⟨A, -, hAx⟩ := hhas x hx
      exact hAx.differentiableWithinAt
    have hg_fderiv : ∀ x ∈ s,
        fderivWithin 𝕜 g s x = ContinuousLinearMap.inverse (fderivWithin 𝕜 f t (g x)) := by
      intro x hx
      obtain ⟨A, hA, hAx⟩ := hhas x hx
      rw [hAx.fderivWithin (hs x hx), ← hA, ContinuousLinearMap.inverse_equiv]
    have hg_m : ContDiffOn 𝕜 m g s :=
      contDiffOn_leftInverse_of_uniqueDiffOn_nat m hs ht
        (hf.of_le (mod_cast Nat.le_succ m)) hg hmaps hinv he
    have hf'_m : ContDiffOn 𝕜 m (fderivWithin 𝕜 f t) t :=
      ((contDiffOn_succ_iff_fderivWithin ht).1 hsucc).2.2
    have hcomp_m : ContDiffOn 𝕜 m (fun x ↦ fderivWithin 𝕜 f t (g x)) s :=
      hf'_m.comp hg_m hmaps
    have hinv_m : ContDiffOn 𝕜 m
        (fun x ↦ ContinuousLinearMap.inverse (fderivWithin 𝕜 f t (g x))) s := by
      intro x hx
      have hinv_at : ContDiffAt 𝕜 (m : ℕ∞ω)
          (ContinuousLinearMap.inverse : (F →L[𝕜] E) → (E →L[𝕜] F))
          (fderivWithin 𝕜 f t (g x)) :=
        (he x hx).contDiffAt_map_inverse
      exact hinv_at.comp_contDiffWithinAt x (hcomp_m x hx)
    have hg'_m : ContDiffOn 𝕜 m (fderivWithin 𝕜 g s) s := hinv_m.congr hg_fderiv
    simpa [Nat.cast_add] using
      (contDiffOn_succ_iff_fderivWithin hs).2 ⟨hg_diff, fun h ↦ by simp at h, hg'_m⟩

/-- **Left-inverse regularity on `UniqueDiffOn` sets**: if `f : F → E` is `C^q` (`q ≤ ∞`) on a
`UniqueDiffOn 𝕜` set `t`, `g : E → F` is continuous on a `UniqueDiffOn 𝕜` set `s` and maps `s`
into `t` with `f (g x) = x` on `s`, and `fderivWithin 𝕜 f t (g x)` is invertible at every
`x ∈ s`, then `g` is `C^q` on `s`. -/
theorem contDiffOn_leftInverse_of_uniqueDiffOn
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {q : ℕ∞ω} (hq : q ≤ ∞)
    {s : Set E} {t : Set F} (hs : UniqueDiffOn 𝕜 s) (ht : UniqueDiffOn 𝕜 t)
    {f : F → E} {g : E → F}
    (hf : ContDiffOn 𝕜 q f t)
    (hg : ContinuousOn g s)
    (hmaps : Set.MapsTo g s t)
    (hinv : ∀ x ∈ s, f (g x) = x)
    (he : ∀ x ∈ s, (fderivWithin 𝕜 f t (g x)).IsInvertible) :
    ContDiffOn 𝕜 q g s := by
  match q with
  | ω => simp at hq
  | ∞ =>
    rw [contDiffOn_infty]
    intro m
    exact contDiffOn_leftInverse_of_uniqueDiffOn_nat m hs ht
      (hf.of_le (by simp)) hg hmaps hinv he
  | (n : ℕ) =>
    exact contDiffOn_leftInverse_of_uniqueDiffOn_nat n hs ht hf hg hmaps hinv he

/-- Open-domain specialization of `Manifold.contDiffOn_leftInverse_of_uniqueDiffOn`: if `s` and
`t` are open and `fderiv 𝕜 f (g x)` is invertible for all `x ∈ s`, then `g` is `C^q` on `s`. -/
theorem contDiffOn_leftInverse_of_isOpen
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {q : ℕ∞ω} (hq : q ≤ ∞)
    {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t)
    {f : F → E} {g : E → F}
    (hf : ContDiffOn 𝕜 q f t)
    (hg : ContinuousOn g s)
    (hmaps : Set.MapsTo g s t)
    (hinv : ∀ x ∈ s, f (g x) = x)
    (he : ∀ x ∈ s, (fderiv 𝕜 f (g x)).IsInvertible) :
    ContDiffOn 𝕜 q g s :=
  contDiffOn_leftInverse_of_uniqueDiffOn hq hs.uniqueDiffOn ht.uniqueDiffOn hf hg hmaps hinv
    fun x hx ↦ by rw [fderivWithin_of_isOpen ht (hmaps hx)]; exact he x hx

end LeftInverseRegularity

/-! ### Parametric submanifold inverse regularity -/

section ParametricInverse

private theorem invFunOn_r_eq_phi_inv_k {n : ℕ} {q : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q M (Z t) (φ t))
    (hr_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q (Z t) M r) :
    let h := fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) ↦
      Function.invFunOn (fun x ↦ r (φ t x)) M y
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Set.BijOn (fun x ↦ r (φ t x)) M M ∧
      Set.MapsTo (h t) M M ∧
      Set.InvOn (h t) (fun x ↦ r (φ t x)) M M ∧
      ∀ y ∈ M, Function.invFunOn r (Z t) y = φ t (h t y) := by
  intro h t ht
  have hk_bij : Set.BijOn (fun x ↦ r (φ t x)) M M :=
    (hr_bij t ht).bijOn.comp (hφ_bij t ht).bijOn
  have hh_inv : Set.InvOn (h t) (fun x ↦ r (φ t x)) M M := hk_bij.invOn_invFunOn
  have hh_maps : Set.MapsTo (h t) M M := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hk_bij.surjOn hy
    exact Function.invFunOn_apply_mem hx
  refine ⟨hk_bij, hh_maps, hh_inv, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := (hr_bij t ht).bijOn.surjOn hy
  have hz1 : Function.invFunOn r (Z t) (r z) ∈ Z t := Function.invFunOn_apply_mem hz
  have hz2 : φ t (h t (r z)) ∈ Z t := (hφ_bij t ht).bijOn.mapsTo (hh_maps hy)
  have hr1 : r (Function.invFunOn r (Z t) (r z)) = r z :=
    (hr_bij t ht).bijOn.invOn_invFunOn.2 hy
  have hr2 : r (φ t (h t (r z))) = r z := hh_inv.2 hy
  exact (hr_bij t ht).bijOn.injOn hz1 hz2 (hr1.trans hr2.symm)

private theorem continuousOn_parametric_inv_aux {n : ℕ} {q : ℕ∞ω}
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_cont : ContinuousOn r U)
    {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ M))
    (hφ_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q M (Z t) (φ t))
    (hZ_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t ⊆ U)
    (hr_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q (Z t) M r)
    {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, ‖r (φ t x) - x‖ ≤ C) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Function.invFunOn (fun x ↦ r (φ p.1 x)) M p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ M) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Icc (0 : ℝ) 1 ×ˢ M
  let k : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun t x ↦ r (φ t x)
  let h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t y ↦ Function.invFunOn (k t) M y
  have hS_closed : IsClosed S := isClosed_Icc.prod hM_closed
  have : LocallyCompactSpace S := hS_closed.locallyCompactSpace
  have halg := invFunOn_r_eq_phi_inv_k hφ_bij hr_bij
  let Fmap : S → S := fun p ↦
    ⟨(p.val.1, k p.val.1 p.val.2), ⟨p.property.1,
        (halg p.val.1 p.property.1).1.mapsTo p.property.2⟩⟩
  let Gmap : S → S := fun q ↦
    ⟨(q.val.1, h q.val.1 q.val.2), ⟨q.property.1, (halg q.val.1 q.property.1).2.1 q.property.2⟩⟩
  have hk_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2) S :=
    hr_cont.comp hφ_cont fun p hp ↦ hZ_sub p.1 hp.1 ((hφ_bij p.1 hp.1).mapsTo hp.2)
  have hF_cont : Continuous Fmap := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp continuous_subtypeVal).prodMk ?_
    exact continuousOn_iff_continuous_domRestrict.1 hk_cont
  have hF_proper : IsProperMap Fmap := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hF_cont, fun K hK ↦ ?_⟩
    have hK_snd : IsCompact (Prod.snd '' (Subtype.val '' K)) :=
      ((hK.image continuous_subtypeVal).image continuous_snd)
    obtain ⟨R, hR⟩ := hK_snd.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let K_amb : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 (C + R)
    have hK_amb : IsCompact K_amb := isCompact_Icc.prod (isCompact_closedBall 0 (C + R))
    have hsub : Subtype.val '' (Fmap ⁻¹' K) ⊆ K_amb := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨p.property.1, ?_⟩
      have hkp : k p.val.1 p.val.2 ∈ Prod.snd '' (Subtype.val '' K) :=
        ⟨(Fmap p).val, ⟨Fmap p, hp, rfl⟩, rfl⟩
      have hnormR : ‖k p.val.1 p.val.2‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hkp
      have hnormC : ‖k p.val.1 p.val.2 - p.val.2‖ ≤ C :=
          hbound p.val.1 p.property.1 p.val.2 p.property.2
      have hnorm_x : ‖p.val.2‖ ≤ C + R := by
        calc
          ‖p.val.2‖ = ‖(p.val.2 - k p.val.1 p.val.2) + k p.val.1 p.val.2‖ := by simp
          _ ≤ ‖p.val.2 - k p.val.1 p.val.2‖ + ‖k p.val.1 p.val.2‖ := norm_add_le _ _
          _ = ‖k p.val.1 p.val.2 - p.val.2‖ + ‖k p.val.1 p.val.2‖ := by rw [norm_sub_rev]
          _ ≤ C + R := add_le_add hnormC hnormR
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_x
    have hclosed_im : IsClosed (Subtype.val '' (Fmap ⁻¹' K)) :=
      hS_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.isClosed.preimage hF_cont)
    exact IsInducing.subtypeVal.isCompact_iff.2 (hK_amb.of_isClosed_subset hclosed_im hsub)
  have hGF : ∀ p : S, Gmap (Fmap p) = p := fun p ↦ Subtype.ext <| Prod.ext rfl <|
    (halg p.val.1 p.property.1).2.2.1.1 p.property.2
  have hFG : ∀ q : S, Fmap (Gmap q) = q := fun q ↦ Subtype.ext <| Prod.ext rfl <|
    (halg q.val.1 q.property.1).2.2.1.2 q.property.2
  have hG_cont : Continuous Gmap := by
    refine continuous_iff_isClosed.2 fun C₀ hC₀ ↦ ?_
    have hpre : Gmap ⁻¹' C₀ = Fmap '' C₀ := by
      ext q
      constructor
      · intro hq
        exact ⟨Gmap q, hq, hFG q⟩
      · rintro ⟨p, hp, rfl⟩
        simpa [hGF p] using hp
    rw [hpre]
    exact hF_proper.isClosedMap C₀ hC₀
  exact continuousOn_iff_continuous_domRestrict.2
    (continuous_snd.comp (continuous_subtypeVal.comp hG_cont))

private theorem injective_sliceComp_fderiv {n d : ℕ} {rM q : ℕ∞ω}
    (hq : 1 ≤ q) (hqr : q ≤ rM)
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_cd : ContDiffOn ℝ q r U)
    {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q M (Z t) (φ t))
    (hZ_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t ⊆ U)
    (hr_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q (Z t) M r)
    {eₓ e_y : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      ((Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))}
    (hslice_x : TauCeti.IsSliceChart eₓ (Set.univ ×ˢ ({0} : Set _)) M)
    (heₓ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))
      rM eₓ eₓ.source)
    (heₓ_symm : ContMDiffOn
      𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM eₓ.symm eₓ.target)
    (hslice_y : TauCeti.IsSliceChart e_y (Set.univ ×ˢ ({0} : Set _)) M)
    (he_y_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))
      rM e_y e_y.source)
    (he_y_symm : ContMDiffOn
      𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM e_y.symm e_y.target)
    {U₀ : Set (Fin d → ℝ)} (hU₀_open : IsOpen U₀)
    (hU₀_tgt : ∀ u ∈ U₀, (u, (0 : _)) ∈ eₓ.target)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {u : Fin d → ℝ} (hu : u ∈ U₀)
    (hy_src : r (φ t (eₓ.symm (u, 0))) ∈ e_y.source) :
    Function.Injective
      (fderiv ℝ (fun u' : Fin d → ℝ ↦ (e_y (r (φ t (eₓ.symm (u', 0))))).1) u) := by
  let gx : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun u' ↦ eₓ.symm (u', 0)
  let x : EuclideanSpace ℝ (Fin n) := gx u
  let y : EuclideanSpace ℝ (Fin n) := r (φ t x)
  have hx_M : x ∈ M := hslice_x.symm_mk_zero_mem (hU₀_tgt u hu)
  have hx_src : x ∈ eₓ.source := eₓ.map_target (hU₀_tgt u hu)
  have heₓ_u : (eₓ x).1 = u := by
    dsimp only [x, gx]
    rw [eₓ.right_inv (hU₀_tgt u hu)]
  have hy_M : y ∈ M := (hr_bij t ht).mapsTo ((hφ_bij t ht).mapsTo hx_M)
  have hφx_Z : φ t x ∈ Z t := (hφ_bij t ht).mapsTo hx_M
  have hrM1 : 1 ≤ rM := hq.trans hqr
  have hq0 : q ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hq
  have hrM0 : rM ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hrM1
  have hgx_diff : DifferentiableAt ℝ gx u := by
    have h1 : ContDiffAt ℝ rM eₓ.symm (u, 0) :=
      (contMDiffOn_iff_contDiffOn.1 heₓ_symm).contDiffAt
        (eₓ.open_target.mem_nhds (hU₀_tgt u hu))
    exact (h1.comp u (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt hrM0
  have hφ_diff : DifferentiableWithinAt ℝ (φ t) M x :=
    (hφ_bij t ht).differentiableWithinAt hq hx_M
  have hr_diff : DifferentiableWithinAt ℝ r (Z t) (φ t x) :=
    ((hr_cd.contDiffAt (hU_open.mem_nhds (hZ_sub t ht hφx_Z))).differentiableAt
      hq0).differentiableWithinAt
  have he_y_diff : DifferentiableAt ℝ e_y y :=
    ((contMDiffOn_iff_contDiffOn.1 he_y_cd).contDiffAt
      (e_y.open_source.mem_nhds hy_src)).differentiableAt hrM0
  have hfst_ey : HasFDerivAt (fun z ↦ (e_y z).1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ e_y y)) y :=
    he_y_diff.hasFDerivAt.fst
  have hrφ_has : HasFDerivWithinAt (fun z ↦ r (φ t z))
      ((fderivWithin ℝ r (Z t) (φ t x)).comp (fderivWithin ℝ (φ t) M x)) M x :=
    hr_diff.hasFDerivWithinAt.comp x hφ_diff.hasFDerivWithinAt (hφ_bij t ht).mapsTo
  have hgx_maps : Set.MapsTo gx U₀ M := fun u' hu' ↦ hslice_x.symm_mk_zero_mem (hU₀_tgt u' hu')
  have hcomp_inner : HasFDerivWithinAt (fun u' ↦ r (φ t (gx u')))
      (((fderivWithin ℝ r (Z t) (φ t x)).comp (fderivWithin ℝ (φ t) M x)).comp
        (fderiv ℝ gx u)) U₀ u :=
    HasFDerivWithinAt.comp (g := fun z ↦ r (φ t z)) (f := gx) u
      hrφ_has hgx_diff.hasFDerivAt.hasFDerivWithinAt hgx_maps
  have hfst_ey' : HasFDerivAt (fun z ↦ (e_y z).1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ e_y y)) (r (φ t (gx u))) :=
    hfst_ey
  have hfull_within : HasFDerivWithinAt (fun u' ↦ (e_y (r (φ t (gx u')))).1)
      (((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ e_y y)).comp
        (((fderivWithin ℝ r (Z t) (φ t x)).comp (fderivWithin ℝ (φ t) M x)).comp
          (fderiv ℝ gx u))) U₀ u :=
    HasFDerivAt.comp_hasFDerivWithinAt
      (g := fun z ↦ (e_y z).1) (f := fun u' ↦ r (φ t (gx u'))) u hfst_ey' hcomp_inner
  have hfull : fderiv ℝ (fun u' ↦ (e_y (r (φ t (gx u')))).1) u =
      ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ e_y y)).comp
        (((fderivWithin ℝ r (Z t) (φ t x)).comp (fderivWithin ℝ (φ t) M x)).comp
          (fderiv ℝ gx u)) :=
    (hfull_within.hasFDerivAt (hU₀_open.mem_nhds hu)).fderiv
  rw [hfull]
  intro v₁ v₂ hv
  rw [← sub_eq_zero] at hv ⊢
  let w : Fin d → ℝ := v₁ - v₂
  have hzero : ((fderiv ℝ e_y y)
      (fderivWithin ℝ r (Z t) (φ t x)
        (fderivWithin ℝ (φ t) M x (fderiv ℝ gx u w)))).1 = 0 := by
    dsimp only [w]
    simpa only [map_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      Prod.fst_sub] using hv
  have hw1_mem : fderiv ℝ gx u w ∈ euclideanTangentSubspace M x := by
    have hmem := fderiv_sliceParam_mem_euclideanTangentSubspace hrM1 hx_src hx_M hslice_x
      heₓ_cd heₓ_symm w
    rwa [heₓ_u] at hmem
  let tw1 : euclideanTangentSubspace M x := ⟨fderiv ℝ gx u w, hw1_mem⟩
  let E_φ := (hφ_bij t ht).submanifoldFDerivEquiv hq hx_M
  let E_r := (hr_bij t ht).submanifoldFDerivEquiv hq hφx_Z
  have hw2_eq : fderivWithin ℝ (φ t) M x (fderiv ℝ gx u w) = (E_φ tw1 : _) := by
    rw [(hφ_bij t ht).coe_submanifoldFDerivEquiv_apply hq hx_M tw1, submanifoldFDeriv_apply]
  have hw3_eq : fderivWithin ℝ r (Z t) (φ t x) (fderivWithin ℝ (φ t) M x (fderiv ℝ gx u w)) =
      (E_r (E_φ tw1) : _) := by
    rw [hw2_eq, (hr_bij t ht).coe_submanifoldFDerivEquiv_apply hq hφx_Z (E_φ tw1),
      submanifoldFDeriv_apply]
  rw [hw3_eq] at hzero
  have hw3_range : (E_r (E_φ tw1) : EuclideanSpace ℝ (Fin n)) ∈
      (fderiv ℝ (fun v' ↦ e_y.symm (v', 0)) (e_y y).1).range := by
    rw [range_fderiv_sliceParam_eq_euclideanTangentSubspace hrM1 hy_src hy_M hslice_y
      he_y_cd he_y_symm]
    exact (E_r (E_φ tw1)).property
  obtain ⟨v', hv'⟩ := hw3_range
  rw [sliceParam_fderiv hrM1 hy_src hy_M hslice_y he_y_symm] at hv'
  obtain ⟨-, -, hcomp1, hcomp2⟩ := sliceChart_fderiv_inv hrM1 hy_src he_y_cd he_y_symm
  dsimp only [y, x, gx] at hcomp1 hcomp2 hv'
  have hv'' : fderiv ℝ e_y.symm (e_y y) (v', (0 : _)) =
      (E_r (E_φ tw1) : EuclideanSpace ℝ (Fin n)) := by
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] using hv'
  have hey_w3 : fderiv ℝ e_y y (E_r (E_φ tw1) : _) = (v', 0) := by
    rw [← hv'']
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hcomp2 (v', (0 : _))
  have hv'_zero : v' = 0 := by
    have h1 := congrArg Prod.fst hey_w3
    exact h1.symm.trans hzero
  have hey_zero : fderiv ℝ e_y y (E_r (E_φ tw1) : _) = 0 := by
    rw [hey_w3, hv'_zero]
    rfl
  have hw3_zero : E_r (E_φ tw1) = 0 := Subtype.ext <| by
    have h1 := DFunLike.congr_fun hcomp1 (E_r (E_φ tw1) : EuclideanSpace ℝ (Fin n))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [← h1, hey_zero, map_zero]
    rfl
  have hw1_zero : tw1 = 0 := by
    apply E_φ.injective
    apply E_r.injective
    simpa only [map_zero] using hw3_zero
  have hgx_zero : fderiv ℝ gx u w = 0 := congrArg Subtype.val hw1_zero
  have hinj := injective_fderiv_sliceParam hrM1 hx_src hx_M hslice_x heₓ_cd heₓ_symm
  rw [heₓ_u] at hinj
  exact hinj (hgx_zero.trans (map_zero _).symm)

private theorem isInvertible_slicePhi_fderivWithin {n d : ℕ} {rM q : ℕ∞ω}
    (hq : 1 ≤ q) (hqr : q ≤ rM)
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_cd : ContDiffOn ℝ q r U)
    {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q M (Z t) (φ t))
    (hZ_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t ⊆ U)
    (hr_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q (Z t) M r)
    {eₓ e_y : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      ((Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))}
    (hslice_x : TauCeti.IsSliceChart eₓ (Set.univ ×ˢ ({0} : Set _)) M)
    (heₓ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))
      rM eₓ eₓ.source)
    (heₓ_symm : ContMDiffOn
      𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM eₓ.symm eₓ.target)
    (hslice_y : TauCeti.IsSliceChart e_y (Set.univ ×ˢ ({0} : Set _)) M)
    (he_y_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))
      rM e_y e_y.source)
    (he_y_symm : ContMDiffOn
      𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM e_y.symm e_y.target)
    {I_x : Set ℝ} (hI_x_open : IsOpen I_x)
    {U₀ : Set (Fin d → ℝ)} (hU₀_open : IsOpen U₀)
    (hU₀_tgt : ∀ u ∈ U₀, (u, (0 : _)) ∈ eₓ.target)
    (hy_src : ∀ t ∈ Set.Icc (0 : ℝ) 1 ∩ I_x, ∀ u ∈ U₀,
      r (φ t (eₓ.symm (u, 0))) ∈ e_y.source)
    (Φ : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ))
    (hΦ_eq : Φ = fun p ↦ (p.1, (e_y (r (φ p.1 (eₓ.symm (p.2, 0))))).1))
    (hΦ_cd : ContDiffOn ℝ q Φ ((Set.Icc (0 : ℝ) 1 ∩ I_x) ×ˢ U₀)) :
    ∀ p ∈ (Set.Icc (0 : ℝ) 1 ∩ I_x) ×ˢ U₀,
      (fderivWithin ℝ Φ ((Set.Icc (0 : ℝ) 1 ∩ I_x) ×ˢ U₀) p).IsInvertible := by
  intro p hp
  let S_dom := (Set.Icc (0 : ℝ) 1 ∩ I_x) ×ˢ U₀
  have hS_ud : UniqueDiffOn ℝ S_dom :=
    (uniqueDiffOn_Icc_zero_one.inter hI_x_open).prod hU₀_open.uniqueDiffOn
  have hq0 : q ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hq
  have hΦ_diff : DifferentiableWithinAt ℝ Φ S_dom p :=
    (hΦ_cd p hp).differentiableWithinAt hq0
  have hΦ_has : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S_dom p) S_dom p :=
    hΦ_diff.hasFDerivWithinAt
  have hfst_has : HasFDerivWithinAt (fun q' ↦ (Φ q').1)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).comp (fderivWithin ℝ Φ S_dom p))
      S_dom p :=
    hΦ_has.fst
  have hfst_id : HasFDerivWithinAt (fun q' : ℝ × (Fin d → ℝ) ↦ q'.1)
      (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) S_dom p :=
    hasFDerivWithinAt_fst
  have hfst_eq : (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).comp
      (fderivWithin ℝ Φ S_dom p) = ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ) := by
    have hcongr : (fun q' ↦ (Φ q').1) = (fun q' : ℝ × (Fin d → ℝ) ↦ q'.1) := by
      ext q'; rw [hΦ_eq]
    rw [hcongr] at hfst_has
    exact (hfst_has.fderivWithin (hS_ud p hp)).symm.trans (hfst_id.fderivWithin (hS_ud p hp))
  let F_tu : (Fin d → ℝ) → (Fin d → ℝ) := fun u' ↦ (e_y (r (φ p.1 (eₓ.symm (u', 0))))).1
  have hι_maps : Set.MapsTo (fun u' : Fin d → ℝ ↦ (p.1, u')) U₀ S_dom :=
    fun u' hu' ↦ ⟨hp.1, hu'⟩
  have hι_has : HasFDerivWithinAt (fun u' : Fin d → ℝ ↦ (p.1, u'))
      (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) U₀ p.2 :=
    (hasFDerivAt_prodMk_right p.1 p.2).hasFDerivWithinAt
  have hslice_within : HasFDerivWithinAt (fun u' ↦ Φ (p.1, u'))
      ((fderivWithin ℝ Φ S_dom p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)))
      U₀ p.2 :=
    hΦ_has.comp p.2 hι_has hι_maps
  have hslice_snd : HasFDerivAt F_tu
      ((ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)).comp
        ((fderivWithin ℝ Φ S_dom p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))))
      p.2 := by
    have hcongr : F_tu = fun u' ↦ (Φ (p.1, u')).2 := by
      ext u'; rw [hΦ_eq]
    rw [hcongr]
    exact hslice_within.snd.hasFDerivAt (hU₀_open.mem_nhds hp.2)
  have hB_inj : Function.Injective (fderiv ℝ F_tu p.2) :=
    injective_sliceComp_fderiv hq hqr hU_open hr_cd hφ_bij hZ_sub hr_bij
      hslice_x heₓ_cd heₓ_symm hslice_y he_y_cd he_y_symm
      hU₀_open hU₀_tgt hp.1.1 hp.2 (hy_src p.1 hp.1 p.2 hp.2)
  have hL_inj : Function.Injective (fderivWithin ℝ Φ S_dom p) := by
    intro v₁ v₂ hv
    rw [← sub_eq_zero] at hv ⊢
    set v := v₁ - v₂
    have hLv : fderivWithin ℝ Φ S_dom p v = 0 := by
      simpa only [v, map_sub] using hv
    have hv1 : v.1 = 0 := by
      have h1 := DFunLike.congr_fun hfst_eq v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hLv,
        map_zero] at h1
      exact h1.symm
    have hv_eq : v = ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ) v.2 := by
      ext <;> simp [hv1]
    have hv2_zero : fderiv ℝ F_tu p.2 v.2 = 0 := by
      rw [hslice_snd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
      rw [← hv_eq, hLv]
      rfl
    have hv2 : v.2 = 0 := hB_inj (hv2_zero.trans (map_zero _).symm)
    ext <;> simp [hv1, hv2]
  have hL_surj : Function.Surjective (fderivWithin ℝ Φ S_dom p) :=
    LinearMap.injective_iff_surjective.1 hL_inj
  let eL : (ℝ × (Fin d → ℝ)) ≃L[ℝ] (ℝ × (Fin d → ℝ)) :=
    (LinearEquiv.ofBijective (fderivWithin ℝ Φ S_dom p).toLinearMap
      ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
  exact ⟨eL, ContinuousLinearMap.ext fun _ ↦ rfl⟩

private theorem contDiffOn_parametric_inv_aux {n d : ℕ} {rM q : ℕ∞ω}
    (hq : 1 ≤ q) (hqr : q ≤ rM) (hq_inf : q ≤ ∞)
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM d M)
    (hU_open : IsOpen U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_cd : ContDiffOn ℝ q r U)
    {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_cd : ContDiffOn ℝ q
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ M))
    (hφ_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q M (Z t) (φ t))
    (hZ_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t ⊆ U)
    (hr_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q (Z t) M r)
    {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, ‖r (φ t x) - x‖ ≤ C) :
    ContDiffOn ℝ q
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Function.invFunOn (fun x ↦ r (φ p.1 x)) M p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ M) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Icc (0 : ℝ) 1 ×ˢ M
  let h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t y ↦ Function.invFunOn (fun x ↦ r (φ t x)) M y
  have halg := invFunOn_r_eq_phi_inv_k hφ_bij hr_bij
  have hh_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ h p.1 p.2) S :=
    continuousOn_parametric_inv_aux hM_closed hr_cd.continuousOn hφ_cd.continuousOn
      hφ_bij hZ_sub hr_bij hbound
  refine contDiffOn_of_locally_contDiffOn fun p₀ hp₀ ↦ ?_
  rcases p₀ with ⟨t₀, y₀⟩
  rcases hp₀ with ⟨ht₀, hy₀⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := h t₀ y₀
  have hx₀ : x₀ ∈ M := (halg t₀ ht₀).2.1 hy₀
  have hkx₀ : r (φ t₀ x₀) = y₀ := (halg t₀ ht₀).2.2.1.2 hy₀
  obtain ⟨eₓ, hx₀_src, hslice_x, heₓ_cd, heₓ_symm⟩ :=
    ((isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 x₀ hx₀
  obtain ⟨e_y, hy₀_src, hslice_y, he_y_cd, he_y_symm⟩ :=
    ((isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 y₀ hy₀
  let u₀ : Fin d → ℝ := (eₓ x₀).1
  let v₀ : Fin d → ℝ := (e_y y₀).1
  have hex₀_eq : (u₀, (0 : _)) = eₓ x₀ := hslice_x.mk_fst_zero_eq hx₀_src hx₀
  have hey₀_eq : (v₀, (0 : _)) = e_y y₀ := hslice_y.mk_fst_zero_eq hy₀_src hy₀
  obtain ⟨U₁, U₂, hU₁, hU₂, hu₀U₁, h0U₂, hUsub⟩ :=
    isOpen_prod_iff.1 eₓ.open_target _ _ (hex₀_eq ▸ eₓ.map_source hx₀_src)
  obtain ⟨V₁, V₂, hV₁, hV₂, hv₀V₁, h0V₂, hVsub⟩ :=
    isOpen_prod_iff.1 e_y.open_target _ _ (hey₀_eq ▸ e_y.map_source hy₀_src)
  let gx : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ eₓ.symm (u, 0)
  let gy : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun v ↦ e_y.symm (v, 0)
  have hgx_u₀ : gx u₀ = x₀ := by dsimp only [gx, u₀]; rw [hex₀_eq, eₓ.left_inv hx₀_src]
  have hgy_v₀ : gy v₀ = y₀ := by dsimp only [gy, v₀]; rw [hey₀_eq, e_y.left_inv hy₀_src]
  have hgx_cd : ContDiffOn ℝ q gx U₁ :=
    (contMDiffOn_iff_contDiffOn.1 heₓ_symm).of_le hqr |>.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun u hu ↦ hUsub ⟨hu, h0U₂⟩
  have hgy_cd : ContDiffOn ℝ q gy V₁ :=
    (contMDiffOn_iff_contDiffOn.1 he_y_symm).of_le hqr |>.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun v hv ↦ hVsub ⟨hv, h0V₂⟩
  have hK_cont : ContinuousOn (fun q' : ℝ × (Fin d → ℝ) ↦ r (φ q'.1 (gx q'.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ U₁) := by
    have h1 : ContinuousOn (fun q' : ℝ × (Fin d → ℝ) ↦ (q'.1, gx q'.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ U₁) :=
      continuousOn_fst.prodMk (hgx_cd.continuousOn.comp continuousOn_snd fun _ hq' ↦ hq'.2)
    have h1_maps : Set.MapsTo (fun q' : ℝ × (Fin d → ℝ) ↦ (q'.1, gx q'.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ U₁) S := fun q' hq' ↦
      ⟨hq'.1, hslice_x.symm_mk_zero_mem (hUsub ⟨hq'.2, h0U₂⟩)⟩
    have h2 : ContinuousOn (fun q' : ℝ × (Fin d → ℝ) ↦ φ q'.1 (gx q'.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ U₁) :=
      hφ_cd.continuousOn.comp h1 h1_maps
    exact hr_cd.continuousOn.comp h2 fun q' hq' ↦
      hZ_sub q'.1 hq'.1 ((hφ_bij q'.1 hq'.1).mapsTo (h1_maps hq').2)
  have hK_nhds : (fun q' : ℝ × (Fin d → ℝ) ↦ r (φ q'.1 (gx q'.2))) ⁻¹' e_y.source ∈
      𝓝[Set.Icc (0 : ℝ) 1 ×ˢ U₁] (t₀, u₀) :=
    (hK_cont (t₀, u₀) ⟨ht₀, hu₀U₁⟩).preimage_mem_nhdsWithin
      (e_y.open_source.mem_nhds (by dsimp only; rwa [hgx_u₀, hkx₀]))
  obtain ⟨O₁, hO₁_nhds, hO₁_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hK_nhds
  obtain ⟨O₁', hO₁'_sub, hO₁'_open, ht₀u₀O₁'⟩ := mem_nhds_iff.1 hO₁_nhds
  obtain ⟨I_x, U₁', hI_x_open, hU₁'_open, ht₀I_x, hu₀U₁', hI_U_sub⟩ :=
    isOpen_prod_iff.1 hO₁'_open _ _ ht₀u₀O₁'
  let U₀ : Set (Fin d → ℝ) := U₁ ∩ U₁'
  have hU₀_open : IsOpen U₀ := hU₁.inter hU₁'_open
  have hu₀U₀ : u₀ ∈ U₀ := ⟨hu₀U₁, hu₀U₁'⟩
  have hU₀_tgt : ∀ u ∈ U₀, (u, (0 : _)) ∈ eₓ.target := fun u hu ↦ hUsub ⟨hu.1, h0U₂⟩
  have hy_src : ∀ t ∈ Set.Icc (0 : ℝ) 1 ∩ I_x, ∀ u ∈ U₀,
      r (φ t (gx u)) ∈ e_y.source := fun t ht u hu ↦
    hO₁_sub ⟨hO₁'_sub (hI_U_sub (a := (t, u)) ⟨ht.2, hu.2⟩), ⟨ht.1, hu.1⟩⟩
  let S_dom : Set (ℝ × (Fin d → ℝ)) := (Set.Icc (0 : ℝ) 1 ∩ I_x) ×ˢ U₀
  let Φ : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) :=
    fun q' ↦ (q'.1, (e_y (r (φ q'.1 (gx q'.2)))).1)
  have hΦ_cd : ContDiffOn ℝ q Φ S_dom := by
    have h1 : ContDiffOn ℝ q (fun q' : ℝ × (Fin d → ℝ) ↦ (q'.1, gx q'.2)) S_dom :=
      contDiff_fst.contDiffOn.prodMk
        ((hgx_cd.mono inter_subset_left).comp contDiff_snd.contDiffOn fun _ hq' ↦ hq'.2)
    have h1_maps : Set.MapsTo (fun q' : ℝ × (Fin d → ℝ) ↦ (q'.1, gx q'.2)) S_dom S :=
      fun q' hq' ↦ ⟨hq'.1.1, hslice_x.symm_mk_zero_mem (hU₀_tgt q'.2 hq'.2)⟩
    have h2 : ContDiffOn ℝ q (fun q' : ℝ × (Fin d → ℝ) ↦ φ q'.1 (gx q'.2)) S_dom :=
      hφ_cd.comp h1 h1_maps
    have h2_maps : Set.MapsTo (fun q' : ℝ × (Fin d → ℝ) ↦ φ q'.1 (gx q'.2)) S_dom U :=
      fun q' hq' ↦ hZ_sub q'.1 hq'.1.1 ((hφ_bij q'.1 hq'.1.1).mapsTo (h1_maps hq').2)
    have h3 : ContDiffOn ℝ q (fun q' : ℝ × (Fin d → ℝ) ↦ r (φ q'.1 (gx q'.2))) S_dom :=
      hr_cd.comp h2 h2_maps
    have hey1_cd : ContDiffOn ℝ q (fun z ↦ (e_y z).1) e_y.source :=
      contDiff_fst.contDiffOn.comp ((contMDiffOn_iff_contDiffOn.1 he_y_cd).of_le hqr)
        fun _ _ ↦ Set.mem_univ _
    have h3_maps : Set.MapsTo (fun q' : ℝ × (Fin d → ℝ) ↦ r (φ q'.1 (gx q'.2)))
        S_dom e_y.source :=
      fun q' hq' ↦ hy_src q'.1 hq'.1 q'.2 hq'.2
    exact contDiff_fst.contDiffOn.prodMk (hey1_cd.comp h3 h3_maps)
  have hΦ_inv := isInvertible_slicePhi_fderivWithin hq hqr hU_open hr_cd hφ_bij hZ_sub hr_bij
    hslice_x heₓ_cd heₓ_symm hslice_y he_y_cd he_y_symm hI_x_open hU₀_open hU₀_tgt hy_src
    Φ rfl hΦ_cd
  let Wₓ₀ : Set (EuclideanSpace ℝ (Fin n)) := eₓ.source ∩ eₓ ⁻¹' (U₀ ×ˢ U₂)
  have hWₓ₀_open : IsOpen Wₓ₀ := eₓ.isOpen_inter_preimage (hU₀_open.prod hU₂)
  have hx₀Wₓ₀ : x₀ ∈ Wₓ₀ := ⟨hx₀_src, by rw [Set.mem_preimage, ← hex₀_eq]; exact ⟨hu₀U₀, h0U₂⟩⟩
  have hH_cont : ContinuousOn (fun q' : ℝ × (Fin d → ℝ) ↦ (q'.1, h q'.1 (gy q'.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ V₁) := by
    have h1 : ContinuousOn (fun q' : ℝ × (Fin d → ℝ) ↦ (q'.1, gy q'.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ V₁) :=
      continuousOn_fst.prodMk (hgy_cd.continuousOn.comp continuousOn_snd fun _ hq' ↦ hq'.2)
    have h1_maps : Set.MapsTo (fun q' : ℝ × (Fin d → ℝ) ↦ (q'.1, gy q'.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ V₁) S := fun q' hq' ↦
      ⟨hq'.1, hslice_y.symm_mk_zero_mem (hVsub ⟨hq'.2, h0V₂⟩)⟩
    exact continuousOn_fst.prodMk (hh_cont.comp h1 h1_maps)
  have hH_nhds : (fun q' : ℝ × (Fin d → ℝ) ↦ (q'.1, h q'.1 (gy q'.2))) ⁻¹' (I_x ×ˢ Wₓ₀) ∈
      𝓝[Set.Icc (0 : ℝ) 1 ×ˢ V₁] (t₀, v₀) :=
    (hH_cont (t₀, v₀) ⟨ht₀, hv₀V₁⟩).preimage_mem_nhdsWithin
      ((hI_x_open.prod hWₓ₀_open).mem_nhds (by dsimp only; rw [hgy_v₀]; exact ⟨ht₀I_x, hx₀Wₓ₀⟩))
  obtain ⟨O₂, hO₂_nhds, hO₂_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hH_nhds
  obtain ⟨O₂', hO₂'_sub, hO₂'_open, ht₀v₀O₂'⟩ := mem_nhds_iff.1 hO₂_nhds
  obtain ⟨I_t, V₀', hI_t_open, hV₀'_open, ht₀I_t, hv₀V₀', hIV_sub⟩ :=
    isOpen_prod_iff.1 hO₂'_open _ _ ht₀v₀O₂'
  let V₀ : Set (Fin d → ℝ) := V₁ ∩ V₀'
  have hV₀_open : IsOpen V₀ := hV₁.inter hV₀'_open
  have hv₀V₀ : v₀ ∈ V₀ := ⟨hv₀V₁, hv₀V₀'⟩
  let T_dom : Set (ℝ × (Fin d → ℝ)) := (Set.Icc (0 : ℝ) 1 ∩ I_t) ×ˢ V₀
  have hT_sub : ∀ q' ∈ T_dom, q'.1 ∈ I_x ∧ h q'.1 (gy q'.2) ∈ Wₓ₀ := fun q' hq' ↦
    hO₂_sub ⟨hO₂'_sub (hIV_sub ⟨hq'.1.2, hq'.2.2⟩), ⟨hq'.1.1, hq'.2.1⟩⟩
  let Ψ : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) :=
    fun q' ↦ (q'.1, (eₓ (h q'.1 (gy q'.2))).1)
  have hΨ_cont : ContinuousOn Ψ T_dom := by
    have h2 : ContinuousOn (fun q' : ℝ × (Fin d → ℝ) ↦ h q'.1 (gy q'.2)) T_dom :=
      (hH_cont.mono (Set.prod_mono Set.inter_subset_left Set.inter_subset_left)).snd
    have heₓ1_cont : ContinuousOn (fun z ↦ (eₓ z).1) eₓ.source :=
      continuous_fst.comp_continuousOn eₓ.continuousOn
    exact continuousOn_fst.prodMk (heₓ1_cont.comp h2 fun q' hq' ↦ (hT_sub q' hq').2.1)
  have hΨ_maps : Set.MapsTo Ψ T_dom S_dom := fun q' hq' ↦
    ⟨⟨hq'.1.1, (hT_sub q' hq').1⟩, (hT_sub q' hq').2.2.1⟩
  have hΨ_inv : ∀ q' ∈ T_dom, Φ (Ψ q') = q' := by
    intro q' hq'
    have hq'1 : q'.1 ∈ Set.Icc (0 : ℝ) 1 := hq'.1.1
    have hgy_tgt : (q'.2, (0 : _)) ∈ e_y.target := hVsub ⟨hq'.2.1, h0V₂⟩
    have hgy_M : gy q'.2 ∈ M := hslice_y.symm_mk_zero_mem hgy_tgt
    have hh_mem : h q'.1 (gy q'.2) ∈ M := (halg q'.1 hq'1).2.1 hgy_M
    have hh_W : h q'.1 (gy q'.2) ∈ Wₓ₀ := (hT_sub q' hq').2
    have hgx_eq : gx ((eₓ (h q'.1 (gy q'.2))).1) = h q'.1 (gy q'.2) := by
      dsimp only [gx]
      rw [hslice_x.mk_fst_zero_eq hh_W.1 hh_mem, eₓ.left_inv hh_W.1]
    have hk_eq : r (φ q'.1 (h q'.1 (gy q'.2))) = gy q'.2 :=
      (halg q'.1 hq'1).2.2.1.2 hgy_M
    ext
    · rfl
    · dsimp only [Φ, Ψ]
      rw [hgx_eq, hk_eq]
      dsimp only [gy]
      rw [e_y.right_inv hgy_tgt]
  have hT_ud : UniqueDiffOn ℝ T_dom :=
    (uniqueDiffOn_Icc_zero_one.inter hI_t_open).prod hV₀_open.uniqueDiffOn
  have hS_ud : UniqueDiffOn ℝ S_dom :=
    (uniqueDiffOn_Icc_zero_one.inter hI_x_open).prod hU₀_open.uniqueDiffOn
  have hΨ_cd : ContDiffOn ℝ q Ψ T_dom :=
    contDiffOn_leftInverse_of_uniqueDiffOn hq_inf hT_ud hS_ud hΦ_cd hΨ_cont hΨ_maps hΨ_inv
      fun q' hq' ↦ hΦ_inv (Ψ q') (hΨ_maps hq')
  let W_y₀ : Set (EuclideanSpace ℝ (Fin n)) := e_y.source ∩ e_y ⁻¹' (V₀ ×ˢ V₂)
  have hW_y₀_open : IsOpen W_y₀ := e_y.isOpen_inter_preimage (hV₀_open.prod hV₂)
  have hy₀W_y₀ : y₀ ∈ W_y₀ := ⟨hy₀_src, by rw [Set.mem_preimage, ← hey₀_eq]; exact ⟨hv₀V₀, h0V₂⟩⟩
  let O_ty : Set (ℝ × EuclideanSpace ℝ (Fin n)) := I_t ×ˢ W_y₀
  have hO_ty_open : IsOpen O_ty := hI_t_open.prod hW_y₀_open
  have hp₀_O : (t₀, y₀) ∈ O_ty := ⟨ht₀I_t, hy₀W_y₀⟩
  refine ⟨O_ty, hO_ty_open, hp₀_O, ?_⟩
  have hey1_cd : ContDiffOn ℝ q (fun p' : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p'.1, (e_y p'.2).1))
      (S ∩ O_ty) := by
    have hey_cd' : ContDiffOn ℝ q (fun z ↦ (e_y z).1) e_y.source :=
      contDiff_fst.contDiffOn.comp ((contMDiffOn_iff_contDiffOn.1 he_y_cd).of_le hqr)
        fun _ _ ↦ Set.mem_univ _
    exact contDiff_fst.contDiffOn.prodMk
      (hey_cd'.comp contDiff_snd.contDiffOn fun _ hp' ↦ hp'.2.2.1)
  have hey1_maps : Set.MapsTo (fun p' : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p'.1, (e_y p'.2).1))
      (S ∩ O_ty) T_dom := fun p' hp' ↦
    ⟨⟨hp'.1.1, hp'.2.1⟩, hp'.2.2.2.1⟩
  have hcomp1 : ContDiffOn ℝ q (fun p' : ℝ × EuclideanSpace ℝ (Fin n) ↦ Ψ (p'.1, (e_y p'.2).1))
      (S ∩ O_ty) :=
    hΨ_cd.comp hey1_cd hey1_maps
  have hgx_snd_cd : ContDiffOn ℝ q (fun q' : ℝ × (Fin d → ℝ) ↦ gx q'.2) S_dom :=
    hgx_cd.comp contDiff_snd.contDiffOn fun _ hq' ↦ hq'.2.1
  have hcomp2 : ContDiffOn ℝ q
      (fun p' : ℝ × EuclideanSpace ℝ (Fin n) ↦ gx (Ψ (p'.1, (e_y p'.2).1)).2)
      (S ∩ O_ty) :=
    hgx_snd_cd.comp hcomp1 fun p' hp' ↦ hΨ_maps (hey1_maps hp')
  refine hcomp2.congr fun p' hp' ↦ ?_
  have hgy_eq : gy (e_y p'.2).1 = p'.2 := by
    dsimp only [gy]
    rw [hslice_y.mk_fst_zero_eq hp'.2.2.1 hp'.1.2, e_y.left_inv hp'.2.2.1]
  have hh_mem : h p'.1 p'.2 ∈ M := (halg p'.1 hp'.1.1).2.1 hp'.1.2
  have hh_W : h p'.1 p'.2 ∈ Wₓ₀ := by
    have hT := (hT_sub _ (hey1_maps hp')).2
    dsimp only at hT
    rwa [hgy_eq] at hT
  dsimp only [Ψ, gx]
  rw [hgy_eq, hslice_x.mk_fst_zero_eq hh_W.1 hh_mem, eₓ.left_inv hh_W.1]

/-- **Parametric submanifold inverse regularity**: for a closed `d`-dimensional `C^{rM}` embedded
submanifold `M ⊆ EuclideanSpace ℝ (Fin n)`, open `U`, regularity `1 ≤ q ≤ rM` with `q ≤ ∞`,
a `C^q` map `r` on `U`, a family `Z : ℝ → Set (EuclideanSpace ℝ (Fin n))` with `Z t ⊆ U` for
`t ∈ Set.Icc (0 : ℝ) 1`, and a `C^q` family `φ` on `Set.Icc (0 : ℝ) 1 ×ˢ M` such that each
`φ t : M → Z t` and `r : Z t → M` are `C^q` submanifold diffeomorphisms with uniform displacement
bound `‖r (φ t x) - x‖ ≤ C`, the parametric inverse `(t, y) ↦ Function.invFunOn r (Z t) y` is
`C^q` on `Set.Icc (0 : ℝ) 1 ×ˢ M`. -/
theorem contDiffOn_parametric_invFunOn_of_bijOn {n d : ℕ} {rM q : ℕ∞ω}
    (hq : 1 ≤ q) (hqr : q ≤ rM) (hq_inf : q ≤ ∞)
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M)
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) rM d M)
    (hU_open : IsOpen U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_cd : ContDiffOn ℝ q r U)
    {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_cd : ContDiffOn ℝ q
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ M))
    (hφ_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q M (Z t) (φ t))
    (hZ_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t ⊆ U)
    (hr_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSubmanifoldDiffeomorphOn q (Z t) M r)
    {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, ‖r (φ t x) - x‖ ≤ C) :
    ContDiffOn ℝ q
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Function.invFunOn r (Z p.1) p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ M) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Icc (0 : ℝ) 1 ×ˢ M
  let h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t y ↦ Function.invFunOn (fun x ↦ r (φ t x)) M y
  have halg := invFunOn_r_eq_phi_inv_k hφ_bij hr_bij
  have hh_cd : ContDiffOn ℝ q (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ h p.1 p.2) S :=
    contDiffOn_parametric_inv_aux hq hqr hq_inf hM_closed hM hU_open hr_cd
      hφ_cd hφ_bij hZ_sub hr_bij hbound
  have hP_cd : ContDiffOn ℝ q (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, h p.1 p.2)) S :=
    contDiff_fst.contDiffOn.prodMk hh_cd
  have hP_maps : Set.MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, h p.1 p.2)) S S :=
    fun p hp ↦ ⟨hp.1, (halg p.1 hp.1).2.1 hp.2⟩
  exact (hφ_cd.comp hP_cd hP_maps).congr fun p hp ↦ (halg p.1 hp.1).2.2.2 p.2 hp.2

end ParametricInverse

end Manifold
