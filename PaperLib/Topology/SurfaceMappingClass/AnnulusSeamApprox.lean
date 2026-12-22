module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusStripCover

import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Annulus Crosscut Isotopy and Polygonal Seam Approximation

This module supplies the two geometric preprocessing lemmas for the full annulus mapping class
group theorem in `AnnulusIsotopy`:

1. `TauCeti.exists_ambientIsotopy_compactAnnulus_of_strip_crosscut`: given `x₀ ∈ (0, 1)` and two
   simple paths `α, β : Path (0 : ℂ) Complex.I` inside `(x₀ - 1, x₀) × [0, 1]` with open interiors
   in `(x₀ - 1, x₀) × (0, 1)`, constructs a boundary-fixing `AmbientIsotopy CompactAnnulus`
   carrying `stripToAnnulus ∘ α` onto `stripToAnnulus ∘ β`.
2. `TauCeti.exists_isAnnulusSeamArc_in_lift_collar`: given a zero-twist lift
   `F : annulusStrip ≃ₜ annulusStrip` fixing both boundary lines pointwise, constructs `x₀ ∈ (0, 1)`
   and a piecewise-linear `IsAnnulusSeamArc x₀ γ` whose open interior lies in
   `F '' ((-1/4, 1/4) × (0, 1))`.
-/

public section

open Set Function Metric Topology unitInterval TopologicalSpace
open scoped Real

namespace TauCeti

/-! ### 1. Fundamental-Rectangle Crosscut Isotopy on `CompactAnnulus` -/

/-- Given `x₀ ∈ (0, 1)` and two simple paths `α, β : Path (0 : ℂ) Complex.I` whose traces stay
inside `(x₀ - 1, x₀) × [0, 1]` with open interiors in `(x₀ - 1, x₀) × (0, 1)`, there is an
ambient isotopy `Φ : AmbientIsotopy CompactAnnulus` fixing `annulusBoundary` pointwise such that
`Φ.finalHomeomorph (stripToAnnulus ⟨α t, _⟩) = stripToAnnulus ⟨β t, _⟩` for all `t : I`. -/
theorem exists_ambientIsotopy_compactAnnulus_of_strip_crosscut {x₀ : ℝ}
    {α β : Path (0 : ℂ) Complex.I}
    (hαi : Injective α) (hβi : Injective β)
    (hα_re : ∀ t : I, x₀ - 1 < (α t).re ∧ (α t).re < x₀)
    (hβ_re : ∀ t : I, x₀ - 1 < (β t).re ∧ (β t).re < x₀)
    (hα_im : ∀ t ∈ Ioo (0 : I) 1, 0 < (α t).im ∧ (α t).im < 1)
    (hβ_im : ∀ t ∈ Ioo (0 : I) 1, 0 < (β t).im ∧ (β t).im < 1) :
    ∃ Φ : AmbientIsotopy CompactAnnulus,
      (∀ s : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (s, p) = p) ∧
      ∀ (t : I) (hαm : α t ∈ annulusStrip) (hβm : β t ∈ annulusStrip),
        Φ.finalHomeomorph (stripToAnnulus ⟨α t, hαm⟩) = stripToAnnulus ⟨β t, hβm⟩ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : CompactSpace CompactAnnulus := compactSpace_compactAnnulus
  have hmem_I_im {γ : Path (0 : ℂ) Complex.I}
      (him : ∀ t ∈ Ioo (0 : I) 1, 0 < (γ t).im ∧ (γ t).im < 1) (t : I) :
      (γ t).im ∈ I := by
    rcases eq_or_lt_of_le t.property.1 with h0 | h0
    · rw [show t = 0 from Subtype.ext h0.symm, γ.source, Complex.zero_im]
      exact ⟨le_rfl, by norm_num⟩
    · rcases eq_or_lt_of_le t.property.2 with h1 | h1
      · rw [show t = 1 from Subtype.ext h1, γ.target, Complex.I_im]
        exact ⟨by norm_num, le_rfl⟩
      · exact ⟨(him t ⟨h0, h1⟩).1.le, (him t ⟨h0, h1⟩).2.le⟩
  let toSq (γ : Path (0 : ℂ) Complex.I)
      (hre : ∀ t : I, x₀ - 1 < (γ t).re ∧ (γ t).re < x₀)
      (him : ∀ t ∈ Ioo (0 : I) 1, 0 < (γ t).im ∧ (γ t).im < 1) (t : I) : I × I :=
    (⟨(γ t).re - (x₀ - 1), by linarith [(hre t).1], by linarith [(hre t).2]⟩,
     ⟨(γ t).im, hmem_I_im him t⟩)
  let αSq : I → I × I := toSq α hα_re hα_im
  let βSq : I → I × I := toSq β hβ_re hβ_im
  have hαSq_c : Continuous αSq :=
    (Continuous.subtype_mk ((Complex.continuous_re.comp α.continuous).sub continuous_const) _)
      |>.prodMk (Continuous.subtype_mk (Complex.continuous_im.comp α.continuous) _)
  have hβSq_c : Continuous βSq :=
    (Continuous.subtype_mk ((Complex.continuous_re.comp β.continuous).sub continuous_const) _)
      |>.prodMk (Continuous.subtype_mk (Complex.continuous_im.comp β.continuous) _)
  have hαSq_i : Injective αSq := fun s t h ↦ hαi <| Complex.ext
    (by have := congrArg (fun p : I × I ↦ (p.1 : ℝ)) h; dsimp only [αSq, toSq] at this; linarith)
    (congrArg (fun p : I × I ↦ (p.2 : ℝ)) h)
  have hβSq_i : Injective βSq := fun s t h ↦ hβi <| Complex.ext
    (by have := congrArg (fun p : I × I ↦ (p.1 : ℝ)) h; dsimp only [βSq, toSq] at this; linarith)
    (congrArg (fun p : I × I ↦ (p.2 : ℝ)) h)
  let eSq : (I × I) ≃ₜ closedBall (0 : ℂ) 1 := unitSquareHomeomorphClosedBall
  let αD : I → ℂ := fun t ↦ (eSq (αSq t) : ℂ)
  let βD : I → ℂ := fun t ↦ (eSq (βSq t) : ℂ)
  obtain ⟨ΨD, hΨD_fix, hΨD_fin⟩ := exists_ambientIsotopy_closedBall_crosscut_rel_boundary
    (continuous_subtypeVal.comp (eSq.continuous.comp hαSq_c))
    (Subtype.val_injective.comp (eSq.injective.comp hαSq_i))
    (continuous_subtypeVal.comp (eSq.continuous.comp hβSq_c))
    (Subtype.val_injective.comp (eSq.injective.comp hβSq_i))
    (by simp [αSq, βSq, toSq, α.source, β.source])
    (by simp [αSq, βSq, toSq, α.target, β.target])
    (by change (eSq (αSq 0) : ℂ) ∈ sphere (0 : ℂ) 1
        rw [unitSquareHomeomorphClosedBall_mem_sphere_iff, mem_unitSquareBoundary_iff]
        exact Or.inr (Or.inr (Or.inl (Subtype.ext (by simp [αSq, toSq, α.source])))))
    (by change (eSq (αSq 1) : ℂ) ∈ sphere (0 : ℂ) 1
        rw [unitSquareHomeomorphClosedBall_mem_sphere_iff, mem_unitSquareBoundary_iff]
        exact Or.inr (Or.inr (Or.inr (Subtype.ext (by simp [αSq, toSq, α.target])))))
    (by rintro _ ⟨t, ht, rfl⟩
        exact (unitSquareHomeomorphClosedBall_mem_ball_iff _).mpr
          ⟨⟨by change (0 : ℝ) < (α t).re - (x₀ - 1); linarith [(hα_re t).1],
            by change (α t).re - (x₀ - 1) < 1; linarith [(hα_re t).2]⟩,
           ⟨(hα_im t ht).1, (hα_im t ht).2⟩⟩)
    (by rintro _ ⟨t, ht, rfl⟩
        exact (unitSquareHomeomorphClosedBall_mem_ball_iff _).mpr
          ⟨⟨by change (0 : ℝ) < (β t).re - (x₀ - 1); linarith [(hβ_re t).1],
            by change (β t).re - (x₀ - 1) < 1; linarith [(hβ_re t).2]⟩,
           ⟨(hβ_im t ht).1, (hβ_im t ht).2⟩⟩)
  let Ψ : AmbientIsotopy (I × I) := ΨD.transport eSq.symm
  have hΨ_fix (s : I) (p : I × I) (hp : p ∈ unitSquareBoundary) :
      Ψ.toContinuousMap (s, p) = p := by
    rw [show Ψ.toContinuousMap (s, p) = eSq.symm (ΨD.toContinuousMap (s, eSq p)) from
      ΨD.transport_apply eSq.symm (s, p)]
    rw [hΨD_fix s (eSq p) ((unitSquareHomeomorphClosedBall_mem_sphere_iff p).mpr hp),
      eSq.symm_apply_apply]
  have hΨ_fin (t : I) : Ψ.finalHomeomorph (αSq t) = βSq t := by
    have hfin : ΨD.finalHomeomorph (eSq (αSq t)) = eSq (βSq t) :=
      Subtype.ext (hΨD_fin t (eSq (αSq t)).property)
    rw [show Ψ.finalHomeomorph (αSq t) = eSq.symm (ΨD.finalHomeomorph (eSq (αSq t))) by
      simp [Ψ, AmbientIsotopy.finalHomeomorph_transport], hfin, eSq.symm_apply_apply]
  let q : C(I × I, CompactAnnulus) :=
    ⟨fun p ↦ (((x₀ - 1 + (p.1 : ℝ) : ℝ) : AddCircle (1 : ℝ)), p.2),
     ((AddCircle.continuous_mk' (1 : ℝ)).comp
       (continuous_const.add (continuous_subtypeVal.comp continuous_fst))).prodMk continuous_snd⟩
  have hq_surj : Surjective q := by
    rintro ⟨θ, v⟩
    let r := AddCircle.equivIco (1 : ℝ) (x₀ - 1) θ
    have hr_sub : r.val - (x₀ - 1) ∈ I := ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
    refine ⟨(⟨r.val - (x₀ - 1), hr_sub⟩, v), Prod.ext ?_ rfl⟩
    change (((x₀ - 1 + (r.val - (x₀ - 1)) : ℝ) : AddCircle (1 : ℝ))) = θ
    rw [show x₀ - 1 + (r.val - (x₀ - 1)) = r.val by ring]
    exact (AddCircle.equivIco (1 : ℝ) (x₀ - 1)).symm_apply_apply θ
  have hq_eq_iff {p₁ p₂ : I × I} :
      q p₁ = q p₂ ↔
        p₁ = p₂ ∨ (p₁.2 = p₂.2 ∧ ((p₁.1 = 0 ∧ p₂.1 = 1) ∨ (p₁.1 = 1 ∧ p₂.1 = 0))) := by
    constructor
    · intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rcases (QuotientAddGroup.eq_iff_sub_mem).mp h1 with ⟨k, hk⟩
      have hdiff : (p₂.1 : ℝ) - (p₁.1 : ℝ) = -(k : ℝ) := by
        simp only [zsmul_eq_mul, mul_one] at hk; linarith
      have hk_bd : -(1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 :=
        ⟨by linarith [p₁.1.property.1, p₂.1.property.2], by linarith [p₁.1.property.2,
            p₂.1.property.1]⟩
      have hk_int : -1 ≤ k ∧ k ≤ 1 := ⟨by exact_mod_cast hk_bd.1, by exact_mod_cast hk_bd.2⟩
      have hcases : k = 0 ∨ k = -1 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · left; exact Prod.ext (Subtype.ext (by simp at hdiff; linarith)) h2
      · right; simp at hdiff
        refine ⟨h2, Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
        · change (p₁.1 : ℝ) =
            0; linarith [p₁.1.property.1, p₁.1.property.2, p₂.1.property.1, p₂.1.property.2]
        · change (p₂.1 : ℝ) =
            1; linarith [p₁.1.property.1, p₁.1.property.2, p₂.1.property.1, p₂.1.property.2]
      · right; simp at hdiff
        refine ⟨h2, Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
        · change (p₁.1 : ℝ) =
            1; linarith [p₁.1.property.1, p₁.1.property.2, p₂.1.property.1, p₂.1.property.2]
        · change (p₂.1 : ℝ) =
            0; linarith [p₁.1.property.1, p₁.1.property.2, p₂.1.property.1, p₂.1.property.2]
    · rintro (rfl | ⟨h2, ⟨h10, h21⟩ | ⟨h11, h20⟩⟩)
      · rfl
      · refine Prod.ext ?_ h2
        change (((x₀ - 1 + (p₁.1 : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
          (((x₀ - 1 + (p₂.1 : ℝ) : ℝ) : AddCircle (1 : ℝ)))
        rw [h10, h21, QuotientAddGroup.eq_iff_sub_mem]
        exact ⟨-1, by simp⟩
      · refine Prod.ext ?_ h2
        change (((x₀ - 1 + (p₁.1 : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
          (((x₀ - 1 + (p₂.1 : ℝ) : ℝ) : AddCircle (1 : ℝ)))
        rw [h11, h20, QuotientAddGroup.eq_iff_sub_mem]
        exact ⟨1, by simp⟩
  let Q : C(I × (I × I), I × CompactAnnulus) :=
    ⟨fun x ↦ (x.1, q x.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQ : IsQuotientMap Q := .of_surjective_continuous
    (fun ⟨s, p⟩ ↦ let ⟨u, hu⟩ := hq_surj p; ⟨(s, u), Prod.ext rfl hu⟩) Q.continuous
  let G₀ : C(I × (I × I), CompactAnnulus) :=
    ⟨fun x ↦ q (Ψ.toContinuousMap x), q.continuous.comp Ψ.continuous⟩
  have hΨ_q_eq {s : I} {p₁ p₂ : I × I} :
      q (Ψ.toContinuousMap (s, p₁)) = q (Ψ.toContinuousMap (s, p₂)) ↔ q p₁ = q p₂ := by
    have hside (p : I × I) : (p.1 = 0 ∨ p.1 = 1) → Ψ.toContinuousMap (s, p) = p :=
      fun h ↦ hΨ_fix s p (mem_unitSquareBoundary_iff.mpr (h.elim Or.inl (Or.inr ∘ Or.inl)))
    constructor
    · intro h; rcases hq_eq_iff.mp h with hEq | ⟨h2, ⟨h10, h21⟩ | ⟨h11, h20⟩⟩
      · exact congrArg q ((Ψ.isHomeomorph_apply s).injective hEq)
      · have hp1 : Ψ.toContinuousMap (s, p₁) ∈ unitSquareBoundary :=
          mem_unitSquareBoundary_iff.mpr (Or.inl h10)
        have hp2 : Ψ.toContinuousMap (s, p₂) ∈ unitSquareBoundary :=
          mem_unitSquareBoundary_iff.mpr (Or.inr (Or.inl h21))
        have e1 : p₁ = Ψ.toContinuousMap (s, p₁) :=
          (Ψ.isHomeomorph_apply s).injective (hΨ_fix s _ hp1).symm
        have e2 : p₂ = Ψ.toContinuousMap (s, p₂) :=
          (Ψ.isHomeomorph_apply s).injective (hΨ_fix s _ hp2).symm
        rw [e1, e2]; exact h
      · have hp1 : Ψ.toContinuousMap (s, p₁) ∈ unitSquareBoundary :=
          mem_unitSquareBoundary_iff.mpr (Or.inr (Or.inl h11))
        have hp2 : Ψ.toContinuousMap (s, p₂) ∈ unitSquareBoundary :=
          mem_unitSquareBoundary_iff.mpr (Or.inl h20)
        have e1 : p₁ = Ψ.toContinuousMap (s, p₁) :=
          (Ψ.isHomeomorph_apply s).injective (hΨ_fix s _ hp1).symm
        have e2 : p₂ = Ψ.toContinuousMap (s, p₂) :=
          (Ψ.isHomeomorph_apply s).injective (hΨ_fix s _ hp2).symm
        rw [e1, e2]; exact h
    · intro h; rcases hq_eq_iff.mp h with rfl | ⟨_, ⟨h10, h21⟩ | ⟨h11, h20⟩⟩
      · rfl
      · rw [hside p₁ (Or.inl h10), hside p₂ (Or.inr h21)]; exact h
      · rw [hside p₁ (Or.inr h11), hside p₂ (Or.inl h20)]; exact h
  have hG₀ : FactorsThrough G₀ Q := by
    rintro ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ h; obtain ⟨rfl, hq⟩ := Prod.mk.inj h
    exact hΨ_q_eq.mpr hq
  let G := hQ.lift G₀ hG₀
  have hG (s : I) (p : I × I) : G (s, q p) = q (Ψ.toContinuousMap (s, p)) :=
    DFunLike.congr_fun (hQ.lift_comp G₀ hG₀) (s, p)
  let Φ : AmbientIsotopy CompactAnnulus :=
    { toContinuousMap := G
      isHomeomorph_total' := by
        refine isHomeomorph_iff_continuous_bijective.mpr
          ⟨continuous_fst.prodMk G.continuous, ?_, ?_⟩
        · rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ h; obtain ⟨rfl, hx⟩ := Prod.mk.inj h
          obtain ⟨p₁, rfl⟩ := hq_surj x₁; obtain ⟨p₂, rfl⟩ := hq_surj x₂
          simp only [ContinuousMap.toFun_eq_coe, hG] at hx
          exact Prod.ext rfl (hΨ_q_eq.mp hx)
        · rintro ⟨s, x⟩; obtain ⟨p, rfl⟩ := hq_surj x
          obtain ⟨u, hu⟩ := (Ψ.isHomeomorph_apply s).surjective p
          refine ⟨(s, q u), Prod.ext rfl ?_⟩
          simp only [ContinuousMap.toFun_eq_coe, hG]; exact congrArg q hu
      map_zero_left' := fun x ↦ by
        obtain ⟨p, rfl⟩ := hq_surj x
        simp only [ContinuousMap.toFun_eq_coe, hG, Ψ.map_zero_left] }
  refine ⟨Φ, fun s x hx ↦ ?_, fun t hαm hβm ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hq_surj x
    change G (s, q p) = q p; rw [hG, hΨ_fix s p]
    rw [mem_unitSquareBoundary_iff]
    rcases (mem_annulusBoundary_iff (q p)).mp hx with h0 | h1
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h0)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h1)))
  · have hq_α : q (αSq t) = stripToAnnulus ⟨α t, hαm⟩ := by
      rw [stripToAnnulus_apply]; refine Prod.ext ?_ rfl
      change (((x₀ - 1 + ((α t).re - (x₀ - 1)) : ℝ) : AddCircle (1 : ℝ))) = _
      congr 1; ring
    have hq_β : q (βSq t) = stripToAnnulus ⟨β t, hβm⟩ := by
      rw [stripToAnnulus_apply]; refine Prod.ext ?_ rfl
      change (((x₀ - 1 + ((β t).re - (x₀ - 1)) : ℝ) : AddCircle (1 : ℝ))) = _
      congr 1; ring
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, ← hq_α, ← hq_β]
    change G (1, q (αSq t)) = q (βSq t)
    rw [hG, ← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΨ_fin t]

/-! ### 2. Polygonal Seam Approximation Inside the Lift Bicollar -/

/-- Construct a transverse piecewise-linear seam arc `γ` (with `IsAnnulusSeamArc x₀ γ`) whose
open interior lies inside `F '' ((-1/4, 1/4) × (0, 1))`, so `F.symm ∘ γ` stays strictly inside the
narrow collar `(-1/4, 1/4) × [0, 1]`. -/
theorem exists_isAnnulusSeamArc_in_lift_collar {F : annulusStrip ≃ₜ annulusStrip}
    (hFshift : ∀ (z : annulusStrip) (k : ℤ), F (stripShift k z) = stripShift k (F z))
    (hF_bot : ∀ (z : annulusStrip), z.val.im = 0 → F z = z)
    (hF_top : ∀ (z : annulusStrip), z.val.im = 1 → F z = z) :
    ∃ (x₀ : ℝ) (γ : Path (0 : ℂ) Complex.I) (hγ : IsAnnulusSeamArc x₀ γ),
      (0 < x₀ ∧ x₀ < 1) ∧
      ∀ t ∈ Ioo (0 : I) 1,
        -(1 / 4 : ℝ) < (F.symm ⟨γ t, hγ.mem_strip t⟩ : ℂ).re ∧
        (F.symm ⟨γ t, hγ.mem_strip t⟩ : ℂ).re < 1 / 4 ∧
        0 < (F.symm ⟨γ t, hγ.mem_strip t⟩ : ℂ).im ∧
        (F.symm ⟨γ t, hγ.mem_strip t⟩ : ℂ).im < 1 := by
  classical
  have hFsymm_bot (z : annulusStrip) (hz : z.val.im = 0) : F.symm z = z := by
    simpa using congrArg F.symm (hF_bot z hz).symm
  have hFsymm_top (z : annulusStrip) (hz : z.val.im = 1) : F.symm z = z := by
    simpa using congrArg F.symm (hF_top z hz).symm
  let mkExt (G : annulusStrip ≃ₜ annulusStrip)
      (hbot : ∀ z : annulusStrip, z.val.im = 0 → G z = z)
      (htop : ∀ z : annulusStrip, z.val.im = 1 → G z = z) : C(ℂ, ℂ) :=
    { toFun := fun z ↦ if hz : z ∈ annulusStrip then (G ⟨z, hz⟩ : ℂ) else z
      continuous_toFun := by
        let g : ℂ → ℂ := fun z ↦ if hz : z ∈ annulusStrip then (G ⟨z, hz⟩ : ℂ) else z
        have hS_cl : IsClosed annulusStrip := by
          rw [annulusStrip_def]
          exact (isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im continuous_const)
        have hO_cl : IsClosed {z : ℂ | z.im ≤ 0 ∨ 1 ≤ z.im} :=
          (isClosed_le Complex.continuous_im continuous_const).union
            (isClosed_le continuous_const Complex.continuous_im)
        have hcov : annulusStrip ∪ {z : ℂ | z.im ≤ 0 ∨ 1 ≤ z.im} = univ := by
          ext z; simp only [mem_union, annulusStrip_def, mem_ofPred_eq, mem_univ, iff_true]
          rcases le_total z.im 0 with h0 | h0
          · exact Or.inr (Or.inl h0)
          · rcases le_total z.im 1 with h1 | h1
            · exact Or.inl ⟨h0, h1⟩
            · exact Or.inr (Or.inr h1)
        refine continuousOn_univ.mp (hcov ▸ ContinuousOn.union_of_isClosed ?_ ?_ hS_cl hO_cl)
        · rw [continuousOn_iff_continuous_domRestrict]
          have hc : annulusStrip.domRestrict g = fun z : annulusStrip ↦ (G z : ℂ) := by
            ext ⟨z, hz⟩; change (if h : z ∈ annulusStrip then (G ⟨z, h⟩ : ℂ) else z) = _; simp [hz]
          rw [hc]; exact continuous_subtypeVal.comp G.continuous
        · refine continuousOn_id.congr fun z hz ↦ ?_
          change g z = z; dsimp only [g]; split_ifs with hs
          · rcases hz with h0 | h1
            · exact congrArg Subtype.val (hbot ⟨z, hs⟩ (le_antisymm h0 hs.1))
            · exact congrArg Subtype.val (htop ⟨z, hs⟩ (le_antisymm hs.2 h1))
          · rfl }
  let F_ℂ : ℂ ≃ₜ ℂ :=
    { toFun := mkExt F hF_bot hF_top
      invFun := mkExt F.symm hFsymm_bot hFsymm_top
      left_inv := fun z ↦ by
        dsimp only [mkExt, ContinuousMap.coe_mk]
        by_cases hz : z ∈ annulusStrip
        · simp only [hz, ↓reduceDIte, (F ⟨z, hz⟩).property, F.symm_apply_apply]
        · simp only [hz, ↓reduceDIte]
      right_inv := fun z ↦ by
        dsimp only [mkExt, ContinuousMap.coe_mk]
        by_cases hz : z ∈ annulusStrip
        · simp only [hz, ↓reduceDIte, (F.symm ⟨z, hz⟩).property, F.apply_symm_apply]
        · simp only [hz, ↓reduceDIte]
      continuous_toFun := (mkExt F hF_bot hF_top).continuous
      continuous_invFun := (mkExt F.symm hFsymm_bot hFsymm_top).continuous }
  have hF_ℂ_in {z : ℂ} (hz : z ∈ annulusStrip) : F_ℂ z = (F ⟨z, hz⟩ : ℂ) := by
    change (if h : z ∈ annulusStrip then (F ⟨z, h⟩ : ℂ) else z) = _; simp [hz]
  have hF_ℂ_symm_in {z : ℂ} (hz : z ∈ annulusStrip) : F_ℂ.symm z = (F.symm ⟨z, hz⟩ : ℂ) := by
    change (if h : z ∈ annulusStrip then (F.symm ⟨z, h⟩ : ℂ) else z) = _; simp [hz]
  have hF_ℂ_shift (k : ℤ) (z : ℂ) : F_ℂ (z + (k : ℂ)) = F_ℂ z + (k : ℂ) := by
    by_cases hz : z ∈ annulusStrip
    · have hzk : z + (k : ℂ) ∈ annulusStrip := by simpa [annulusStrip_def] using hz
      rw [hF_ℂ_in hz, hF_ℂ_in hzk]
      have hsh : (⟨z + (k : ℂ), hzk⟩ : annulusStrip) = stripShift k ⟨z, hz⟩ :=
        Subtype.ext (by simp [stripShift_coe])
      rw [hsh, hFshift, stripShift_coe]
    · have hzk : z + (k : ℂ) ∉ annulusStrip := by simpa [annulusStrip_def] using hz
      change (if h : z + (k : ℂ) ∈ annulusStrip then _ else _) =
        (if h : z ∈ annulusStrip then _ else _) + (k : ℂ)
      simp [hz, hzk]
  have hF_ℂ_int_iff (z : ℂ) : (0 < (F_ℂ z).im ∧ (F_ℂ z).im < 1) ↔ (0 < z.im ∧ z.im < 1) := by
    have hdir {G : annulusStrip ≃ₜ annulusStrip}
        {hbot : ∀ w : annulusStrip, w.val.im = 0 → G w = w}
        {htop : ∀ w : annulusStrip, w.val.im = 1 → G w = w}
        {w : ℂ} (hw : 0 < w.im ∧ w.im < 1) :
        0 < (G ⟨w, ⟨hw.1.le, hw.2.le⟩⟩ : ℂ).im ∧ (G ⟨w, ⟨hw.1.le, hw.2.le⟩⟩ : ℂ).im < 1 := by
      have him := (G ⟨w, ⟨hw.1.le, hw.2.le⟩⟩).property
      refine ⟨lt_of_le_of_ne him.1 fun h0 ↦ ?_, lt_of_le_of_ne him.2 fun h1 ↦ ?_⟩
      · have hEq := congrArg (fun u : annulusStrip ↦ u.val.im) (G.injective (hbot _ h0.symm))
        dsimp only at hEq; linarith [hw.1]
      · have hEq := congrArg (fun u : annulusStrip ↦ u.val.im) (G.injective (htop _ h1))
        dsimp only at hEq; linarith [hw.2]
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [hF_ℂ_in ⟨h.1.le, h.2.le⟩]; exact hdir (hbot := hF_bot) (htop := hF_top) h⟩
    have hmem : F_ℂ z ∈ annulusStrip := ⟨h.1.le, h.2.le⟩
    have h' := hdir (G := F.symm) (hbot := hFsymm_bot) (htop := hFsymm_top) h
    rwa [← hF_ℂ_symm_in hmem, F_ℂ.symm_apply_apply] at h'
  let W : Set ℂ := {z : ℂ | -(1 / 4 : ℝ) < z.re ∧ z.re < 1 / 4 ∧ 0 < z.im ∧ z.im < 1}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hW_conv : Convex ℝ W := by
    intro u hu v hv a b ha hb hab
    have hre : (a • u + b • v).re = a * u.re + b * v.re := by simp [Complex.real_smul]
    have him : (a • u + b • v).im = a * u.im + b * v.im := by simp [Complex.real_smul]
    have hlt {x y c : ℝ} (hx : x < c) (hy : y < c) : a * x + b * y < c := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
    have hgt {x y c : ℝ} (hx : c < x) (hy : c < y) : c < a * x + b * y := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
    exact ⟨by rw [hre]; exact hgt hu.1 hv.1, by rw [hre]; exact hlt hu.2.1 hv.2.1,
      by rw [him]; exact hgt hu.2.2.1 hv.2.2.1, by rw [him]; exact hlt hu.2.2.2 hv.2.2.2⟩
  let U : Set ℂ := F_ℂ '' W
  have hU_open : IsOpen U := F_ℂ.isOpenMap W hW_open
  have hU_conn : IsConnected U :=
    (hW_conv.isConnected ⟨⟨0, 1 / 2⟩, by simp [W]; norm_num⟩).image F_ℂ F_ℂ.continuous.continuousOn
  have hU_im : ∀ z ∈ U, 0 < z.im ∧ z.im < 1 := by
    rintro _ ⟨w, hw, rfl⟩; exact (hF_ℂ_int_iff w).mpr ⟨hw.2.2.1, hw.2.2.2⟩
  have hU_disj_shift : ∀ (k : ℤ), k ≠ 0 → ∀ z ∈ U, z + (k : ℂ) ∉ U := by
    rintro k hk _ ⟨w, hw, rfl⟩ ⟨w', hw', hEq⟩
    rw [← hF_ℂ_shift] at hEq
    have hre := congrArg Complex.re (F_ℂ.injective hEq)
    simp only [Complex.add_re, Complex.intCast_re] at hre
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rcases le_or_gt 0 (k : ℝ) with h0 | h0
    · rw [abs_of_nonneg h0] at hk_abs; linarith [hw.1, hw'.2.1]
    · rw [abs_of_neg h0] at hk_abs; linarith [hw.2.1, hw'.1]
  have hF_ℂ_0 : F_ℂ 0 = 0 := by
    rw [hF_ℂ_in (by simp [annulusStrip_def])]
    exact congrArg Subtype.val (hF_bot ⟨0, by simp [annulusStrip_def]⟩ rfl)
  have hF_ℂ_I : F_ℂ Complex.I = Complex.I := by
    rw [hF_ℂ_in (by simp [annulusStrip_def])]
    exact congrArg Subtype.val (hF_top ⟨Complex.I, by simp [annulusStrip_def]⟩ rfl)
  let Vstrip : Set ℂ := {z : ℂ | -(1 / 4 : ℝ) < z.re ∧ z.re < 1 / 4}
  have hVstrip_open : IsOpen Vstrip :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hFs0 : F_ℂ.symm 0 = 0 := F_ℂ.injective (by simpa using hF_ℂ_0.symm)
  have hFsI : F_ℂ.symm Complex.I = Complex.I := F_ℂ.injective (by simpa using hF_ℂ_I.symm)
  obtain ⟨r₀, hr₀p, hr₀⟩ := Metric.isOpen_iff.mp (hVstrip_open.preimage F_ℂ.symm.continuous) 0
    (by simp [Vstrip, hFs0])
  obtain ⟨r₁, hr₁p, hr₁⟩ :=
    Metric.isOpen_iff.mp (hVstrip_open.preimage F_ℂ.symm.continuous) Complex.I
      (by simp [Vstrip, hFsI])
  let δ₀ : ℝ := min (min r₀ r₁) (1 / 4)
  have hδ₀p : 0 < δ₀ := lt_min (lt_min hr₀p hr₁p) (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right _ _
  have hB0_sub_U : ∀ z ∈ ball (0 : ℂ) δ₀, 0 < z.im → z ∈ U := fun z hz him ↦ by
    have hlt1 : z.im < 1 := by
      have := (Complex.abs_im_le_norm z).trans_lt (by simpa using mem_ball_zero_iff.mp hz)
      linarith [(abs_lt.mp this).2]
    have hv : F_ℂ.symm z ∈ Vstrip :=
      hr₀ (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)
    have him' : 0 < (F_ℂ.symm z).im ∧ (F_ℂ.symm z).im < 1 :=
      (hF_ℂ_int_iff (F_ℂ.symm z)).mp (by simpa using ⟨him, hlt1⟩)
    exact ⟨F_ℂ.symm z, ⟨hv.1, hv.2, him'.1, him'.2⟩, F_ℂ.apply_symm_apply z⟩
  have hB1_sub_U : ∀ z ∈ ball Complex.I δ₀, z.im < 1 → z ∈ U := fun z hz him ↦ by
    have hgt0 : 0 < z.im := by
      have h1 : |z.im - 1| < δ₀ := by
        have := (Complex.abs_im_le_norm (z - Complex.I)).trans_lt
          (by simpa [Complex.dist_eq] using mem_ball.mp hz)
        simpa using this
      linarith [(abs_lt.mp h1).1]
    have hv : F_ℂ.symm z ∈ Vstrip :=
      hr₁ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz)
    have him' : 0 < (F_ℂ.symm z).im ∧ (F_ℂ.symm z).im < 1 :=
      (hF_ℂ_int_iff (F_ℂ.symm z)).mp (by simpa using ⟨hgt0, him⟩)
    exact ⟨F_ℂ.symm z, ⟨hv.1, hv.2, him'.1, him'.2⟩, F_ℂ.apply_symm_apply z⟩
  let p₀ : ℂ := ⟨0, δ₀ / 2⟩; let p₁ : ℂ := ⟨0, 1 - δ₀ / 2⟩
  have hp₀_norm : ‖p₀‖ = δ₀ / 2 := by
    rw [show p₀ = (δ₀ / 2 : ℝ) • Complex.I from Complex.ext (by simp [p₀]) (by simp [p₀]),
      norm_smul, Real.norm_of_nonneg (by linarith), Complex.norm_I, mul_one]
  have hp₁_norm : ‖p₁ - Complex.I‖ = δ₀ / 2 := by
    rw [show p₁ - Complex.I = (-(δ₀ / 2) : ℝ) • Complex.I from
      Complex.ext (by simp [p₁]) (by simp [p₁]),
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), Complex.norm_I, mul_one]
  have hp₀U : p₀ ∈ U := hB0_sub_U p₀ (by rw [mem_ball_zero_iff, hp₀_norm]; linarith)
    (by simp [p₀]; linarith)
  have hp₁U : p₁ ∈ U := hB1_sub_U p₁ (by rw [mem_ball, Complex.dist_eq, hp₁_norm]; linarith)
    (by simp [p₁]; linarith)
  obtain ⟨P, hPs, hP0, hP1, hPsub⟩ := PolygonalPath.exists_simple_polygonalPath_in_open_connected
    hU_open hU_conn hp₀U hp₁U
    (fun h ↦ by have := congrArg Complex.im h; simp [p₀, p₁] at this; linarith)
  let badX : Finset ℝ := P.pts.toFinset.image fun p : ℂ ↦ Int.fract p.re
  have hIoo_inf : (Ioo (δ₀ / 2) (1 - δ₀ / 2)).Infinite := Ioo_infinite (by linarith)
  obtain ⟨x₀, hx₀_in, hx₀_good⟩ := (hIoo_inf.sdiff (Finset.finite_toSet badX)).nonempty
  have hx₀_bd : 0 < x₀ ∧ x₀ < 1 := ⟨by linarith [hx₀_in.1], by linarith [hx₀_in.2]⟩
  have hx₀_avoid_pts : ∀ p ∈ P.pts, ∀ k : ℤ, p.re ≠ (k : ℝ) + x₀ := by
    intro p hp k hEq; refine hx₀_good ?_
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨p, List.mem_toFinset.mpr hp, ?_⟩
    rw [hEq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hx₀_bd.1.le, hx₀_bd.2⟩]
  let c0 : Set ℂ := closedBall (0 : ℂ) (δ₀ / 2)
  let c1 : Set ℂ := closedBall Complex.I (δ₀ / 2)
  have hc0_disj_c1 : Disjoint c0 c1 := Set.disjoint_left.mpr fun z hz0 hz1 ↦ by
    have h1 : ‖z‖ ≤ δ₀ / 2 := mem_closedBall_zero_iff.mp hz0
    have h2 : ‖z - Complex.I‖ ≤ δ₀ / 2 := by simpa [Complex.dist_eq] using mem_closedBall.mp hz1
    have h4 : (1 : ℝ) ≤ ‖z‖ + ‖z - Complex.I‖ := by
      calc (1 : ℝ) = ‖Complex.I‖ := Complex.norm_I.symm
        _ = ‖z - (z - Complex.I)‖ := congrArg norm (by ring)
        _ ≤ ‖z‖ + ‖z - Complex.I‖ := norm_sub_le _ _
    linarith
  have hP0_c0 : P.toPath 0 ∈ c0 := by
    rw [P.toPath.source, hP0, mem_closedBall_zero_iff, hp₀_norm]
  have hP1_c1 : P.toPath 1 ∈ c1 := by
    rw [P.toPath.target, hP1, mem_closedBall, Complex.dist_eq, hp₁_norm]
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    (isCompact_univ.inter_right (isClosed_closedBall.preimage P.toPath.continuous)).exists_isMaxOn
      ⟨0, mem_univ _, hP0_c0⟩ continuous_id.continuousOn
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ :=
    (isCompact_Icc.inter_right (isClosed_closedBall.preimage P.toPath.continuous)).exists_isMinOn
      ⟨1, ⟨t₀.property.2, le_rfl⟩, hP1_c1⟩ continuous_id.continuousOn
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦
    Set.disjoint_left.mp hc0_disj_c1 ht₀_mem.2 (h ▸ ht₁_mem.2)
  let q₀ : ℂ := P.toPath t₀; let q₁ : ℂ := P.toPath t₁
  have hq₀U : q₀ ∈ U := hPsub (P.range_toPath ▸ mem_range_self t₀)
  have hq₁U : q₁ ∈ U := hPsub (P.range_toPath ▸ mem_range_self t₁)
  have hq₀_ne0 : q₀ ≠ 0 := fun h ↦ by linarith [(hU_im q₀ hq₀U).1, h ▸ Complex.zero_im]
  have hq₁_neI : q₁ ≠ Complex.I := fun h ↦ by linarith [(hU_im q₁ hq₁U).2, h ▸ Complex.I_im]
  let Psub : Path q₀ q₁ :=
    { toFun := fun s ↦ P.toPath (reparamIcc t₀ t₁ false s)
      continuous_toFun := P.toPath.continuous.comp (continuous_reparamIcc t₀ t₁ false)
      source' := by simp [reparamIcc_zero_false, q₀]
      target' := by simp [reparamIcc_one_false, q₁] }
  have hPsub_inj : Injective Psub :=
    hPs.injective_toPath.comp (injective_reparamIcc ht₀_lt_t₁ false)
  have hPsub_range : range Psub = P.toPath '' Icc t₀ t₁ := by
    rw [← range_reparamIcc ht₀_lt_t₁ false, ← range_comp]; rfl
  let γ₂ : Path q₀ Complex.I := Psub.trans (complexSegmentPath q₁ Complex.I)
  have hPsub_seg1 : range Psub ∩ range (complexSegmentPath q₁ Complex.I) = {q₁} := by
    rw [range_segmentPath, hPsub_range]; refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨s, hs, rfl⟩, hzS⟩
      have hzc1 : P.toPath s ∈ c1 :=
        (convex_closedBall Complex.I (δ₀ / 2)).segment_subset ht₁_mem.2
          (mem_closedBall_self (by linarith)) hzS
      have hge : t₁ ≤ s := ht₁_min ⟨⟨hs.1, s.property.2⟩, hzc1⟩
      rw [le_antisymm hs.2 hge]; rfl
    · rintro _ rfl; exact ⟨⟨t₁, ⟨ht₀_lt_t₁.le, le_rfl⟩, rfl⟩, left_mem_segment ℝ q₁ Complex.I⟩
  have hγ₂_inj : Injective γ₂ :=
    injective_path_trans_of_inter_singleton hPsub_inj (injective_segmentPath hq₁_neI) hPsub_seg1
  let γ : Path (0 : ℂ) Complex.I := (complexSegmentPath 0 q₀).trans γ₂
  have hseg0_γ₂ : range (complexSegmentPath 0 q₀) ∩ range γ₂ = {q₀} := by
    rw [range_segmentPath, Path.trans_range, hPsub_range, range_segmentPath]
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz0, ⟨s, hs, rfl⟩ | hz1⟩
      · have hzc0 : P.toPath s ∈ c0 :=
          (convex_closedBall (0 : ℂ) (δ₀ / 2)).segment_subset
            (mem_closedBall_self (by linarith)) ht₀_mem.2 hz0
        have hle : s ≤ t₀ := ht₀_max ⟨mem_univ _, hzc0⟩
        rw [le_antisymm hle hs.1]; rfl
      · exact (Set.disjoint_left.mp hc0_disj_c1
          ((convex_closedBall (0 : ℂ) (δ₀ / 2)).segment_subset
            (mem_closedBall_self (by linarith)) ht₀_mem.2 hz0)
          ((convex_closedBall Complex.I (δ₀ / 2)).segment_subset ht₁_mem.2
            (mem_closedBall_self (by linarith)) hz1)).elim
    · rintro _ rfl
      exact ⟨right_mem_segment ℝ 0 q₀, Or.inl ⟨t₀, ⟨le_rfl, ht₀_lt_t₁.le⟩, rfl⟩⟩
  have hγ_inj : Injective γ :=
    injective_path_trans_of_inter_singleton (injective_segmentPath hq₀_ne0.symm) hγ₂_inj hseg0_γ₂
  have hγ_range : range γ = segment ℝ 0 q₀ ∪ (P.toPath '' Icc t₀ t₁) ∪ segment ℝ q₁ Complex.I := by
    rw [Path.trans_range, Path.trans_range, range_segmentPath, range_segmentPath, hPsub_range,
      union_assoc]
  have hγ_Ioo_sub_U : ∀ t ∈ Ioo (0 : I) 1, γ t ∈ U := fun t ht ↦ by
    have hmem : γ t ∈ range γ := mem_range_self t
    rw [hγ_range] at hmem
    rcases hmem with (hz0 | ⟨s, -, hEq⟩) | hz1
    · have hne0 : γ t ≠ 0 := fun h ↦ ht.1.ne (hγ_inj (h.trans γ.source.symm)).symm
      rcases segment_eq_image ℝ (0 : ℂ) q₀ ▸ hz0 with ⟨u, hu, huEq⟩
      have hu_pos : 0 < u := lt_of_le_of_ne hu.1 fun h ↦ hne0 (by simpa [← h] using huEq.symm)
      refine hB0_sub_U (γ t) (closedBall_subset_ball (by linarith : δ₀ / 2 < δ₀) <|
          (convex_closedBall (0 : ℂ) (δ₀ / 2)).segment_subset
            (mem_closedBall_self (by linarith)) ht₀_mem.2 hz0) ?_
      · rw [← huEq]; simp only [Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add]
        exact mul_pos hu_pos (hU_im q₀ hq₀U).1
    · rw [← hEq]; exact hPsub (P.range_toPath ▸ mem_range_self s)
    · have hne1 : γ t ≠ Complex.I := fun h ↦ ht.2.ne (hγ_inj (h.trans γ.target.symm))
      rcases segment_eq_image ℝ q₁ Complex.I ▸ hz1 with ⟨u, hu, huEq⟩
      have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 fun h ↦ hne1 (by simpa [h] using huEq.symm)
      refine hB1_sub_U (γ t) (closedBall_subset_ball (by linarith : δ₀ / 2 < δ₀) <|
          (convex_closedBall Complex.I (δ₀ / 2)).segment_subset ht₁_mem.2
            (mem_closedBall_self (by linarith)) hz1) ?_
      · rw [← huEq]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, zero_mul, add_zero, mul_one]
        nlinarith [(hU_im q₁ hq₁U).2]
  have hseg_avoid_vc {z : ℂ} (hz : z ∈ c0 ∪ c1) (k : ℤ) : z.re ≠ (k : ℝ) + x₀ := by
    have habs : |z.re| ≤ δ₀ / 2 := by
      rcases hz with h0 | h1
      · exact (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp h0)
      · have := (Complex.abs_re_le_norm (z - Complex.I)).trans
          (by simpa [Complex.dist_eq] using mem_closedBall.mp h1)
        simpa using this
    intro hEq; rw [hEq] at habs
    rcases le_or_gt 0 k with hk0 | hk0
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith [(abs_le.mp habs).2, hx₀_in.1]
    · have : k ≤ -1 := by omega
      have : (k : ℝ) ≤ -1 := by exact_mod_cast this
      linarith [(abs_le.mp habs).1, hx₀_in.2]
  have hseg_re_subsing (i : Fin P.numSegments) (k : ℤ) :
      (P.seg i ∩ {z : ℂ | z.re = (k : ℝ) + x₀}).Subsingleton := by
    let u := P.pts[i.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i))
    let v := P.pts[i.val + 1]'(P.lt_pts_length_succ i)
    intro z₁ ⟨hz₁S, hz₁r⟩ z₂ ⟨hz₂S, hz₂r⟩
    rw [P.seg_def, segment_eq_image] at hz₁S hz₂S
    rcases hz₁S with ⟨s₁, -, rfl⟩; rcases hz₂S with ⟨s₂, -, rfl⟩
    have huv : u.re ≠ v.re := fun hEq ↦ by
      have h1 : ((1 - s₁) • u + s₁ • v).re = u.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hEq]; ring
      exact hx₀_avoid_pts u (List.getElem_mem _) k (h1.symm.trans hz₁r)
    have hsEq : s₁ = s₂ := by
      have h1 : (1 - s₁) * u.re + s₁ * v.re = (k : ℝ) + x₀ := by
        simpa [Complex.real_smul] using hz₁r
      have h2 : (1 - s₂) * u.re + s₂ * v.re = (k : ℝ) + x₀ := by
        simpa [Complex.real_smul] using hz₂r
      have : (s₁ - s₂) * (v.re - u.re) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd (by linarith) huv.symm
    rw [hsEq]
  have hγ_arc : IsAnnulusSeamArc x₀ γ := by
    refine
      { injective := hγ_inj
        interior_im := fun t ht ↦ hU_im (γ t) (hγ_Ioo_sub_U t ht)
        disjoint_shift := fun k hk s t hEq ↦ ?_
        finite_crossings := ?_
        local_segment := fun t ht ↦ ?_ }
    · have him_eq : (γ s).im = (γ t).im := by
        have := congrArg Complex.im hEq; simpa using this
      by_cases hs0 : s = 0
      · subst hs0; rw [γ.source, zero_add] at hEq
        by_cases ht0 : t = 0
        · subst ht0; rw [γ.source] at hEq; exact hk (by exact_mod_cast hEq)
        · by_cases ht1 : t = 1
          · subst ht1; rw [γ.target] at hEq; have := congrArg Complex.im hEq; simp at this
          · linarith [(hU_im (γ t) (hγ_Ioo_sub_U t ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
              lt_of_le_of_ne t.property.2 ht1⟩)).1, show (γ 0).im = 0 by simp [γ.source]]
      · by_cases hs1 : s = 1
        · subst hs1; rw [γ.target] at hEq
          by_cases ht1 : t = 1
          · subst ht1; rw [γ.target] at hEq
            exact hk (by simpa using congrArg Complex.re hEq)
          · by_cases ht0 : t = 0
            · subst ht0; rw [γ.source] at hEq; have := congrArg Complex.im hEq; simp at this
            · linarith [(hU_im (γ t) (hγ_Ioo_sub_U t ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                lt_of_le_of_ne t.property.2 ht1⟩)).2, show (γ 1).im = 1 by simp [γ.target]]
        · have hsIoo : s ∈ Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne s.property.1 (Ne.symm hs0), lt_of_le_of_ne s.property.2 hs1⟩
          by_cases ht0 : t = 0
          · subst ht0; linarith [(hU_im (γ s) (hγ_Ioo_sub_U s hsIoo)).1,
              show (γ 0).im = 0 by simp [γ.source]]
          · by_cases ht1 : t = 1
            · subst ht1; linarith [(hU_im (γ s) (hγ_Ioo_sub_U s hsIoo)).2,
                show (γ 1).im = 1 by simp [γ.target]]
            · exact hU_disj_shift k hk (γ s) (hγ_Ioo_sub_U s hsIoo)
                (hEq ▸ hγ_Ioo_sub_U t ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                  lt_of_le_of_ne t.property.2 ht1⟩)
    · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp P.isCompact_trace.isBounded
      let Mz : ℤ := Nat.ceil (M + 2)
      have hfin_img : (γ '' verticalCrossings x₀ γ).Finite := by
        refine ((Finset.Icc (-Mz) Mz).finite_toSet.biUnion fun k _ ↦
          Set.finite_iUnion fun i : Fin P.numSegments ↦ (hseg_re_subsing i k).finite).subset ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases (mem_verticalCrossings x₀ γ t).mp ht with ⟨k, hk⟩
        have hnot0 : γ t ∉ segment ℝ 0 q₀ := fun h ↦
          hseg_avoid_vc (Or.inl <| (convex_closedBall (0 : ℂ) (δ₀ / 2)).segment_subset
            (mem_closedBall_self (by linarith)) ht₀_mem.2 h) k hk
        have hnot1 : γ t ∉ segment ℝ q₁ Complex.I := fun h ↦
          hseg_avoid_vc (Or.inr <| (convex_closedBall Complex.I (δ₀ / 2)).segment_subset
            ht₁_mem.2 (mem_closedBall_self (by linarith)) h) k hk
        have htr : γ t ∈ P.trace := by
          have hmem : γ t ∈ range γ := mem_range_self t
          rw [hγ_range] at hmem
          rcases hmem with (h0 | ⟨s, -, hEq⟩) | h1
          · exact absurd h0 hnot0
          · exact hEq ▸ P.range_toPath ▸ mem_range_self s
          · exact absurd h1 hnot1
        rw [P.trace_def, mem_iUnion] at htr; obtain ⟨i, hi⟩ := htr
        have hk_bd : -Mz ≤ k ∧ k ≤ Mz := by
          have hre_le : |(γ t).re| ≤ M :=
            (Complex.abs_re_le_norm _).trans (hM _ (P.trace_def ▸ mem_iUnion.mpr ⟨i, hi⟩))
          have hMz : M + 2 ≤ (Mz : ℝ) := by exact_mod_cast Nat.le_ceil (M + 2)
          rw [hk] at hre_le
          exact ⟨by exact_mod_cast (show -(Mz : ℝ) ≤ k by linarith [(abs_le.mp hre_le).1]),
            by exact_mod_cast (show (k : ℝ) ≤ Mz by linarith [(abs_le.mp hre_le).2])⟩
        exact mem_biUnion (Finset.mem_Icc.mpr hk_bd) (mem_iUnion.mpr ⟨i, hi, hk⟩)
      exact hfin_img.of_finite_image hγ_inj.injOn
    · rcases (mem_verticalCrossings x₀ γ t).mp ht with ⟨k, hk⟩
      have hnot_c0 : γ t ∉ c0 := fun h ↦ hseg_avoid_vc (Or.inl h) k hk
      have hnot_c1 : γ t ∉ c1 := fun h ↦ hseg_avoid_vc (Or.inr h) k hk
      have hnot0 : γ t ∉ segment ℝ 0 q₀ := fun h ↦
        hnot_c0 ((convex_closedBall (0 : ℂ) (δ₀ / 2)).segment_subset
          (mem_closedBall_self (by linarith)) ht₀_mem.2 h)
      have hnot1 : γ t ∉ segment ℝ q₁ Complex.I := fun h ↦
        hnot_c1 ((convex_closedBall Complex.I (δ₀ / 2)).segment_subset
          ht₁_mem.2 (mem_closedBall_self (by linarith)) h)
      obtain ⟨s, hsIcc, hsEq⟩ : ∃ s ∈ Icc t₀ t₁, P.toPath s = γ t := by
        have hmem : γ t ∈ range γ := mem_range_self t
        rw [hγ_range] at hmem
        rcases hmem with (h0 | hmid) | h1
        · exact absurd h0 hnot0
        · exact hmid
        · exact absurd h1 hnot1
      have hsIoo : s ∈ Ioo t₀ t₁ :=
        ⟨lt_of_le_of_ne hsIcc.1 fun h ↦ hnot_c0 (hsEq ▸ h ▸ ht₀_mem.2),
         lt_of_le_of_ne hsIcc.2 fun h ↦ hnot_c1 (hsEq ▸ h ▸ ht₁_mem.2)⟩
      have htr : γ t ∈ P.trace := hsEq ▸ P.range_toPath ▸ mem_range_self s
      rw [P.trace_def, mem_iUnion] at htr; obtain ⟨i, hi⟩ := htr
      let u0 := P.pts[i.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i))
      let v0 := P.pts[i.val + 1]'(P.lt_pts_length_succ i)
      have hne_u0 : γ t ≠ u0 := fun h ↦ hx₀_avoid_pts u0 (List.getElem_mem _) k (h ▸ hk)
      have hne_v0 : γ t ≠ v0 := fun h ↦ hx₀_avoid_pts v0 (List.getElem_mem _) k (h ▸ hk)
      have huv_re : u0.re ≠ v0.re := fun hEq ↦ by
        rw [P.seg_def, segment_eq_image] at hi; rcases hi with ⟨w0, -, hw0⟩
        dsimp only at hw0
        have h1 : ((1 - w0) • u0 + w0 • v0).re = u0.re := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hEq]; ring
        have h2 : ((1 - w0) • u0 + w0 • v0).re = (k : ℝ) + x₀ := by
          rw [hw0]; exact hk
        exact hx₀_avoid_pts u0 (List.getElem_mem _) k (h1.symm.trans h2)
      have hPs' := (P.isSimple_iff).mp hPs
      have hnot_other : ∀ j : Fin P.numSegments, j ≠ i → γ t ∉ P.seg j := by
        intro j hji hj
        have hdisj_or : j.val + 1 < i.val ∨ i.val + 1 < j.val ∨ j.val + 1 = i.val ∨
            i.val + 1 = j.val := by
          have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega
        rcases hdisj_or with h1 | h2 | h3 | h4
        · exact Set.disjoint_left.mp (hPs'.2.2 j i h1) hj hi
        · exact Set.disjoint_left.mp (hPs'.2.2 i j h2) hi hj
        · exact hne_u0 (mem_singleton_iff.mp ((hPs'.2.1 j i h3) ▸ ⟨hj, hi⟩))
        · have hEq : P.seg i ∩ P.seg j = {v0} := by
            convert hPs'.2.1 i j h4 using 2; simp [v0, h4]
          exact hne_v0 (mem_singleton_iff.mp (hEq ▸ ⟨hi, hj⟩))
      have hcl_seg (a b : ℂ) : IsClosed (segment ℝ a b) := by
        rw [← range_segmentPath a b]
        exact (isCompact_range (complexSegmentPath a b).continuous).isClosed
      let K_avoid : Set ℂ :=
        (⋃ j ∈ (Finset.univ.erase i), P.seg j) ∪
          (segment ℝ 0 q₀ ∪ segment ℝ q₁ Complex.I) ∪
          (P.toPath '' (Icc (0 : I) t₀ ∪ Icc t₁ 1))
      have hK_cl : IsClosed K_avoid :=
        ((Finset.finite_toSet _).isClosed_biUnion fun j _ ↦
          (by rw [P.seg_def]; exact hcl_seg _ _)).union
          ((hcl_seg _ _).union (hcl_seg _ _)) |>.union
          ((isCompact_Icc.union isCompact_Icc).image P.toPath.continuous).isClosed
      have hgt_not_K : γ t ∉ K_avoid := by
        rintro ((h1 | (h2 | h3)) | ⟨w, hwL | hwR, hEq⟩)
        · simp only [mem_iUnion, Finset.mem_erase] at h1
          rcases h1 with ⟨j, ⟨hji, -⟩, hj⟩; exact hnot_other j hji hj
        · exact hnot0 h2
        · exact hnot1 h3
        · have hws : w = s := hPs.injective_toPath (hEq.trans hsEq.symm)
          exact not_lt_of_ge (hws ▸ hwL.2) hsIoo.1
        · have hws : w = s := hPs.injective_toPath (hEq.trans hsEq.symm)
          exact not_lt_of_ge (hws ▸ hwR.1) hsIoo.2
      obtain ⟨r, hrp, hr⟩ := Metric.isOpen_iff.mp hK_cl.isOpen_compl (γ t) hgt_not_K
      have hseg_eq : ball (γ t) r ∩ range γ = ball (γ t) r ∩ segment ℝ u0 v0 := by
        ext w; simp only [mem_inter_iff]; constructor
        · rintro ⟨hwB, hwR⟩
          have hw_notK : w ∉ K_avoid := hr hwB
          rw [hγ_range] at hwR
          rcases hwR with (h0 | ⟨s', -, rfl⟩) | h1
          · exact absurd (Or.inl (Or.inr (Or.inl h0))) hw_notK
          · have htr' : P.toPath s' ∈ P.trace := P.range_toPath ▸ mem_range_self s'
            rw [P.trace_def, mem_iUnion] at htr'; obtain ⟨j, hj⟩ := htr'
            have hji : j = i := by
              by_contra hne
              exact hw_notK (Or.inl (Or.inl (mem_iUnion.mpr
                ⟨j, mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩, hj⟩⟩)))
            exact ⟨hwB, by rw [← P.seg_def i, ← hji]; exact hj⟩
          · exact absurd (Or.inl (Or.inr (Or.inr h1))) hw_notK
        · rintro ⟨hwB, hwS⟩
          have hw_notK : w ∉ K_avoid := hr hwB
          have hw_tr : w ∈ P.trace := P.trace_def ▸ mem_iUnion.mpr ⟨i, P.seg_def i ▸ hwS⟩
          obtain ⟨s', rfl⟩ := P.range_toPath ▸ hw_tr
          have hs'_in : s' ∈ Icc t₀ t₁ := by
            by_contra hnot
            have : s' ∈ Icc (0 : I) t₀ ∪ Icc t₁ 1 := by
              rcases le_or_gt s' t₀ with h1 | h1
              · exact Or.inl ⟨s'.property.1, h1⟩
              · exact Or.inr ⟨le_of_not_ge fun h2 ↦ hnot ⟨h1.le, h2⟩, s'.property.2⟩
            exact hw_notK (Or.inr ⟨s', this, rfl⟩)
          exact ⟨hwB, hγ_range ▸ Or.inl (Or.inr ⟨s', hs'_in, rfl⟩)⟩
      have hre_between {a b : ℂ} (hab : a.re < b.re) (hmem : γ t ∈ segment ℝ a b)
          (hnea : γ t ≠ a) (hneb : γ t ≠ b) : a.re < (γ t).re ∧ (γ t).re < b.re := by
        rw [segment_eq_image] at hmem; rcases hmem with ⟨w0, hw0, hwEq⟩
        have h0 : 0 < w0 := lt_of_le_of_ne hw0.1 fun h ↦ hnea (by simpa [← h] using hwEq.symm)
        have h1 : w0 < 1 := lt_of_le_of_ne hw0.2 fun h ↦ hneb (by simpa [h] using hwEq.symm)
        have hre := congrArg Complex.re hwEq
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] at hre
        exact ⟨by nlinarith, by nlinarith⟩
      rcases lt_or_gt_of_ne huv_re with hlt | hgt
      · have hb := hre_between hlt (P.seg_def i ▸ hi) hne_u0 hne_v0
        exact ⟨r, hrp, u0, v0, hb.1, hb.2, hseg_eq⟩
      · have hb := hre_between hgt (segment_symm ℝ u0 v0 ▸ P.seg_def i ▸ hi) hne_v0 hne_u0
        exact ⟨r, hrp, v0, u0, hb.1, hb.2, by rw [segment_symm]; exact hseg_eq⟩
  refine ⟨x₀, γ, hγ_arc, hx₀_bd, fun t ht ↦ ?_⟩
  rcases hγ_Ioo_sub_U t ht with ⟨w, hwW, hwEq⟩
  have hw_strip : w ∈ annulusStrip := ⟨hwW.2.2.1.le, hwW.2.2.2.le⟩
  have hgt_strip : γ t ∈ annulusStrip := hγ_arc.mem_strip t
  have hF_w : F ⟨w, hw_strip⟩ = ⟨γ t, hgt_strip⟩ := Subtype.ext (by rw [← hF_ℂ_in hw_strip, hwEq])
  have hFs : (F.symm ⟨γ t, hgt_strip⟩ : ℂ) = w := by
    rw [← hF_w, F.symm_apply_apply]
  rw [hFs]; exact hwW

end TauCeti
