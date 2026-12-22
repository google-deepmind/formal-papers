module

public import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
public import PaperLib.Topology.SurfaceMappingClass.PlanarBigon

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.Covering.Quotient

/-!
# Annular Covering Lifts, Isotopy Extension, and Seam-Arc Stubs

This module provides the foundational covering-space and local crossing infrastructure for
isotoping arcs on `TopologicalSpace.CompactAnnulus`:

1. **Embedded-disk isotopy extension**:
   - `TauCeti.exists_extendAmbientIsotopy_of_open_interior` extends an ambient isotopy on a compact
     space fixing `B` pointwise across a continuous injection `ι : D → X` into a `T2Space` whenever
     `ι '' Bᶜ` is open in `X`.
2. **Universal cover of `CompactAnnulus` as a planar strip**:
   - `TauCeti.annulusStrip` (`{z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}`), `TauCeti.stripToAnnulus`, and
     covering-map lifts of boundary-fixing self-homeomorphisms, ambient isotopies, and embedded
     Jordan-disk isotopies (`TauCeti.exists_extend_filledHull_to_annulus`).
3. **Seam-arc crossing invariant & local stub geometry**:
   - `TauCeti.verticalCrossings`, `TauCeti.IsAnnulusSeamArc`, horizontal reflection
     (`TauCeti.horizRefl`, `TauCeti.stripRefl`, `TauCeti.annulusRefl`), and the local left-stub
     parameterization lemma `TauCeti.exists_left_stub_of_crossing`.
-/

public section

open Set Function Filter Metric Topology unitInterval TopologicalSpace
open scoped Real

namespace TauCeti

/-! ### 1. Embedded-Disk Isotopy Extension -/

section DiskExtension

/-- Extend an ambient isotopy `Φ` on a compact space `D` fixing a subset `B ⊆ D` pointwise across
a continuous injection `ι : D → X` into a `T2Space X`, provided `ι '' Bᶜ` is open in `X`.
The resulting ambient isotopy of `X` agrees with `ι ∘ Φ_t ∘ ι⁻¹` on `range ι` and equals the
identity on `(range ι)ᶜ`. -/
theorem exists_extendAmbientIsotopy_of_open_interior {D X : Type*}
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace X] [T2Space X]
    {B : Set D} (ι : D → X) (hιc : Continuous ι) (hιi : Injective ι)
    (hopen : IsOpen (ι '' Bᶜ)) (Φ : AmbientIsotopy D)
    (hfix : ∀ t : I, ∀ d ∈ B, Φ.toContinuousMap (t, d) = d) :
    ∃ Ψ : AmbientIsotopy X,
      (∀ (t : I) (d : D), Ψ.toContinuousMap (t, ι d) = ι (Φ.toContinuousMap (t, d))) ∧
      (∀ (t : I) {x : X}, x ∉ range ι → Ψ.toContinuousMap (t, x) = x) := by
  classical
  let e : D ≃ₜ range ι := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hιi)
    (hιc.codRestrict (s := range ι) fun d ↦ ⟨d, rfl⟩)
  have he_symm_ι (d : D) : e.symm ⟨ι d, ⟨d, rfl⟩⟩ = d := by
    apply e.injective; apply Subtype.ext
    exact congrArg Subtype.val (e.apply_symm_apply ⟨ι d, ⟨d, rfl⟩⟩)
  have hcl_range : IsClosed (range ι) := (isCompact_range hιc).isClosed
  have hcl_out : IsClosed (ι '' Bᶜ)ᶜ := hopen.isClosed_compl
  let mkMap (Ψ : AmbientIsotopy D)
      (hΨfix : ∀ t : I, ∀ d ∈ B, Ψ.toContinuousMap (t, d) = d) : C(I × X, X) :=
    { toFun := fun p ↦
        if h : p.2 ∈ range ι then ι (Ψ.toContinuousMap (p.1, e.symm ⟨p.2, h⟩)) else p.2
      continuous_toFun := by
        let f : I × X → X := fun p ↦
          if h : p.2 ∈ range ι then ι (Ψ.toContinuousMap (p.1, e.symm ⟨p.2, h⟩)) else p.2
        have hcov : (univ ×ˢ range ι) ∪ (univ ×ˢ (ι '' Bᶜ)ᶜ) = (univ : Set (I × X)) := by
          ext ⟨t, x⟩; simp only [mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
          by_cases hx : x ∈ range ι
          · exact Or.inl hx
          · exact Or.inr fun ⟨d, _, hd⟩ ↦ hx ⟨d, hd⟩
        refine continuousOn_univ.mp (hcov ▸ ContinuousOn.union_of_isClosed ?_ ?_
          (isClosed_univ.prod hcl_range) (isClosed_univ.prod hcl_out))
        · have hcont : Continuous (fun q : ↥(univ ×ˢ range ι) ↦
              ι (Ψ.toContinuousMap (q.val.1, e.symm ⟨q.val.2, q.property.2⟩))) :=
            hιc.comp (Ψ.continuous.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
              (e.symm.continuous.comp (Continuous.subtype_mk
                (continuous_snd.comp continuous_subtypeVal) _))))
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          have heq : (univ ×ˢ range ι).domRestrict f = fun q : ↥(univ ×ˢ range ι) ↦
              ι (Ψ.toContinuousMap (q.val.1, e.symm ⟨q.val.2, q.property.2⟩)) := by
            funext ⟨⟨t, x⟩, ⟨_, hx⟩⟩; dsimp only [domRestrict_apply, f]; simp only [hx, ↓reduceDIte]
          rw [heq]; exact hcont
        · refine continuousOn_iff_continuous_domRestrict.mpr ?_
          have heq : (univ ×ˢ (ι '' Bᶜ)ᶜ).domRestrict f =
              fun q : ↥(univ ×ˢ (ι '' Bᶜ)ᶜ) ↦ q.val.2 := by
            funext ⟨⟨t, x⟩, ⟨_, hx⟩⟩; dsimp only [domRestrict_apply, f]
            split_ifs with hr
            · set d := e.symm ⟨x, hr⟩
              have hd_eq : ι d = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hr⟩)
              have hdB : d ∈ B := by
                by_contra hnB; exact hx ⟨d, hnB, hd_eq⟩
              rw [hΨfix t d hdB, hd_eq]
            · rfl
          rw [heq]; exact continuous_snd.comp continuous_subtypeVal }
  have hsymm_fix : ∀ t : I, ∀ d ∈ B, Φ.symm.toContinuousMap (t, d) = d := fun t d hd ↦ by
    have h1 := Φ.symm_apply_apply_slice t d; rwa [hfix t d hd] at h1
  let F := mkMap Φ hfix
  let G := mkMap Φ.symm hsymm_fix
  have hF_in (t : I) (d : D) : F (t, ι d) = ι (Φ.toContinuousMap (t, d)) := by
    change (if h : ι d ∈ range ι then ι (Φ.toContinuousMap (t, e.symm ⟨ι d, h⟩)) else ι d) = _
    have hm : ι d ∈ range ι := ⟨d, rfl⟩
    simp only [hm, ↓reduceDIte, he_symm_ι]
  have hG_in (t : I) (d : D) : G (t, ι d) = ι (Φ.symm.toContinuousMap (t, d)) := by
    change (if h : ι d ∈ range ι then ι (Φ.symm.toContinuousMap (t, e.symm ⟨ι d, h⟩)) else ι d) = _
    have hm : ι d ∈ range ι := ⟨d, rfl⟩
    simp only [hm, ↓reduceDIte, he_symm_ι]
  have hF_out (t : I) {x : X} (hx : x ∉ range ι) : F (t, x) = x := by
    change (if h : x ∈ range ι then _ else x) = x; simp only [hx, ↓reduceDIte]
  have hG_out (t : I) {x : X} (hx : x ∉ range ι) : G (t, x) = x := by
    change (if h : x ∈ range ι then _ else x) = x; simp only [hx, ↓reduceDIte]
  let Ψ : AmbientIsotopy X :=
    { toContinuousMap := F
      map_zero_left' := fun x ↦ by
        by_cases hx : x ∈ range ι
        · rcases hx with ⟨d, rfl⟩; change F (0, ι d) = ι d; rw [hF_in, Φ.map_zero_left]
        · exact hF_out 0 hx
      isHomeomorph_total' := (Homeomorph.mk
        { toFun := fun p : I × X ↦ (p.1, F p)
          invFun := fun p : I × X ↦ (p.1, G p)
          left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl <| by
            dsimp only
            by_cases hx : x ∈ range ι
            · rcases hx with ⟨d, rfl⟩; rw [hF_in, hG_in, Φ.symm_apply_apply_slice]
            · rw [hF_out t hx, hG_out t hx]
          right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl <| by
            dsimp only
            by_cases hx : x ∈ range ι
            · rcases hx with ⟨d, rfl⟩; rw [hG_in, hF_in, Φ.apply_symm_apply_slice]
            · rw [hG_out t hx, hF_out t hx] }
        (continuous_fst.prodMk F.continuous) (continuous_fst.prodMk G.continuous)).isHomeomorph }
  exact ⟨Ψ, hF_in, fun t _ hx ↦ hF_out t hx⟩

end DiskExtension

/-! ### 2. Universal Covering Strip of `CompactAnnulus` -/

section StripCover

/-- The closed horizontal strip `{z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}` covering `CompactAnnulus`. -/
abbrev annulusStrip : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}

theorem annulusStrip_def : annulusStrip = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1} := by rfl

/-- `annulusStrip` is convex in `ℂ`. -/
theorem convex_annulusStrip : Convex ℝ annulusStrip := by
  intro x hx y hy a b ha hb hab
  simp only [annulusStrip, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith⟩

/-- `annulusStrip` is preconnected. -/
instance instPreconnectedSpaceAnnulusStrip : PreconnectedSpace annulusStrip :=
  isPreconnected_iff_preconnectedSpace.mp convex_annulusStrip.isPreconnected

/-- Canonical homeomorphism `annulusStrip ≃ₜ ℝ × I`. -/
noncomputable def annulusStripEquivProd : annulusStrip ≃ₜ ℝ × I where
  toFun z := (z.val.re, ⟨z.val.im, z.property⟩)
  invFun p := ⟨⟨p.1, p.2.val⟩, p.2.property⟩
  left_inv z := Subtype.ext (Complex.ext rfl rfl)
  right_inv _ := rfl
  continuous_toFun := (Complex.continuous_re.comp continuous_subtypeVal).prodMk
    (Continuous.subtype_mk (Complex.continuous_im.comp continuous_subtypeVal) _)
  continuous_invFun := Continuous.subtype_mk
    (by
      have heq : (fun p : ℝ × I ↦ (⟨p.1, p.2.val⟩ : ℂ)) =
          fun p ↦ (p.1 : ℂ) + (p.2.val : ℂ) * Complex.I := by
        funext p; exact Complex.ext (by simp) (by simp)
      rw [heq]; fun_prop) _

/-- Universal covering map `annulusStrip → CompactAnnulus`, `z ↦ ([z.re], z.im)`. -/
noncomputable def stripToAnnulus : C(annulusStrip, CompactAnnulus) :=
  ⟨Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) (@id I) ∘ annulusStripEquivProd,
    ((AddCircle.continuous_mk' (1 : ℝ)).prodMap continuous_id).comp
      annulusStripEquivProd.continuous⟩

@[simp]
theorem stripToAnnulus_apply (z : annulusStrip) :
    stripToAnnulus z = ((z.val.re : AddCircle (1 : ℝ)), ⟨z.val.im, z.property⟩) := by rfl

/-- `stripToAnnulus` is a covering map. -/
theorem isCoveringMap_stripToAnnulus : IsCoveringMap stripToAnnulus :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap IsCoveringMap.id).comp_homeomorph
    annulusStripEquivProd

/-- Two points of `annulusStrip` project to the same point of `CompactAnnulus` iff they differ by
an integer real shift `k : ℤ`. -/
theorem stripToAnnulus_eq_iff {z w : annulusStrip} :
    stripToAnnulus z = stripToAnnulus w ↔ ∃ k : ℤ, z.val = w.val + (k : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  constructor
  · intro h
    have h1 : (z.val.re : AddCircle (1 : ℝ)) = (w.val.re : AddCircle (1 : ℝ)) := by
      simpa [stripToAnnulus_apply] using congrArg Prod.fst h
    have h2 : z.val.im = w.val.im := by
      simpa [stripToAnnulus_apply] using congrArg (fun p : CompactAnnulus ↦ p.2.val) h
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff] at h1
    rcases h1 with ⟨k, hk⟩; rw [zsmul_eq_mul, mul_one] at hk
    exact ⟨k, Complex.ext (by simp; linarith) (by simp [h2])⟩
  · rintro ⟨k, hk⟩
    have hre : z.val.re = w.val.re + k := by simpa using congrArg Complex.re hk
    have him : z.val.im = w.val.im := by simpa using congrArg Complex.im hk
    rw [stripToAnnulus_apply, stripToAnnulus_apply]
    refine Prod.ext ?_ (Subtype.ext him)
    rw [hre, QuotientAddGroup.mk_add]
    have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by rw [zsmul_eq_mul, mul_one]⟩
    change (w.val.re : AddCircle (1 : ℝ)) + ((k : ℝ) : AddCircle (1 : ℝ)) = _
    rw [hk0, add_zero]

/-- Shifting a point of `annulusStrip` by an integer `k : ℤ` stays in `annulusStrip`. -/
def stripShift (k : ℤ) (z : annulusStrip) : annulusStrip :=
  ⟨z.val + (k : ℂ), by
    have hz := z.property
    simp only [annulusStrip, mem_ofPred_eq, Complex.add_im, Complex.intCast_im, add_zero] at hz ⊢
    exact hz⟩

/-- Underlying complex value of `stripShift k z`. -/
@[simp]
theorem stripShift_coe (k : ℤ) (z : annulusStrip) :
    (stripShift k z : ℂ) = z.val + (k : ℂ) := by rfl

/-- `stripToAnnulus` is invariant under horizontal integer shifts `stripShift k`. -/
theorem stripToAnnulus_stripShift (k : ℤ) (z : annulusStrip) :
    stripToAnnulus (stripShift k z) = stripToAnnulus z :=
  stripToAnnulus_eq_iff.mpr ⟨k, rfl⟩

/-- `stripToAnnulus` maps any open subset of `ℂ` onto an open subset of `CompactAnnulus`. -/
theorem isOpen_stripToAnnulus_image {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (stripToAnnulus '' {z : annulusStrip | (z : ℂ) ∈ U}) :=
  isCoveringMap_stripToAnnulus.isOpenMap _ (hU.preimage continuous_subtypeVal)

/-- Lift any boundary-fixing self-homeomorphism `h` of `CompactAnnulus` to a self-homeomorphism
`H : annulusStrip ≃ₜ annulusStrip` fixing `0` and satisfying `H(z + k) = H(z) + k`. Moreover,
there is a unique integer `k : ℤ` with `H(x, 0) = (x, 0)` and `H(x, 1) = (x + k, 1)`. -/
theorem exists_strip_lift_homeo (h : CompactAnnulus ≃ₜ CompactAnnulus)
    (hbd : ∀ p ∈ annulusBoundary, h p = p) :
    ∃ (H : annulusStrip ≃ₜ annulusStrip) (k : ℤ),
      (∀ z, stripToAnnulus (H z) = h (stripToAnnulus z)) ∧
      (∀ z (n : ℤ), H (stripShift n z) = stripShift n (H z)) ∧
      (∀ z : annulusStrip, z.val.im = 0 → H z = z) ∧
      (∀ z : annulusStrip, z.val.im = 1 → H z = stripShift k z) := by
  let z₀ : annulusStrip := ⟨0, le_rfl, zero_le_one⟩
  have h00 : h (stripToAnnulus z₀) = stripToAnnulus z₀ :=
    hbd _ ((mem_annulusBoundary_iff _).mpr (Or.inl rfl))
  have h00' : h.symm (stripToAnnulus z₀) = stripToAnnulus z₀ := by
    apply h.injective; rw [h.apply_symm_apply, h00]
  obtain ⟨F, ⟨hF0, hFcov⟩, -⟩ :=
    isCoveringMap_stripToAnnulus.existsUnique_continuousMap_lifts_of_convex convex_annulusStrip
      (h.toContinuousMap.comp stripToAnnulus) z₀ z₀ h00.symm
  obtain ⟨G, ⟨hG0, hGcov⟩, -⟩ :=
    isCoveringMap_stripToAnnulus.existsUnique_continuousMap_lifts_of_convex convex_annulusStrip
      (h.symm.toContinuousMap.comp stripToAnnulus) z₀ z₀ h00'.symm
  have hFcov' (w : annulusStrip) : stripToAnnulus (F w) = h (stripToAnnulus w) :=
    congrFun hFcov w
  have hGcov' (w : annulusStrip) : stripToAnnulus (G w) = h.symm (stripToAnnulus w) :=
    congrFun hGcov w
  have hGF : ∀ z, G (F z) = z := fun z ↦
    congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq (G.continuous.comp F.continuous)
      continuous_id (funext fun w ↦ by
        change stripToAnnulus (G (F w)) = stripToAnnulus w
        rw [hGcov', hFcov', h.symm_apply_apply]) z₀ (by change G (F z₀) = z₀; rw [hF0, hG0])) z
  have hFG : ∀ z, F (G z) = z := fun z ↦
    congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq (F.continuous.comp G.continuous)
      continuous_id (funext fun w ↦ by
        change stripToAnnulus (F (G w)) = stripToAnnulus w
        rw [hFcov', hGcov', h.apply_symm_apply]) z₀ (by change F (G z₀) = z₀; rw [hG0, hF0])) z
  let H : annulusStrip ≃ₜ annulusStrip :=
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
      continuous_toFun := F.continuous, continuous_invFun := G.continuous }
  have hHcov (z : annulusStrip) : stripToAnnulus (H z) = h (stripToAnnulus z) := hFcov' z
  have hbot : ∀ z : annulusStrip, z.val.im = 0 → H z = z := by
    let botMap : ℝ → annulusStrip := fun x ↦ ⟨⟨x, 0⟩, le_rfl, zero_le_one⟩
    have hbc : Continuous botMap := Continuous.subtype_mk
      (by
        have heq : (fun x : ℝ ↦ (⟨x, 0⟩ : ℂ)) = fun x : ℝ ↦ (x : ℂ) := by
          funext x; exact Complex.ext (by simp) (by simp)
        rw [heq]; fun_prop) _
    have heq := isCoveringMap_stripToAnnulus.eq_of_comp_eq (H.continuous.comp hbc) hbc
      (funext fun x ↦ by
        change stripToAnnulus (H (botMap x)) = stripToAnnulus (botMap x)
        rw [hHcov, hbd _ ((mem_annulusBoundary_iff _).mpr (Or.inl rfl))]) (0 : ℝ)
      (by
        change H (botMap 0) = botMap 0
        have hb0 : botMap 0 = z₀ := Subtype.ext (Complex.ext rfl rfl)
        rw [hb0]; exact hF0)
    intro z hz
    have hzx : z = botMap z.val.re := Subtype.ext (Complex.ext rfl hz)
    rw [hzx]; exact congrFun heq z.val.re
  let z₁ : annulusStrip := ⟨Complex.I, zero_le_one, le_rfl⟩
  obtain ⟨k, hk⟩ := stripToAnnulus_eq_iff.mp <|
    (hHcov z₁).trans (hbd _ ((mem_annulusBoundary_iff _).mpr (Or.inr rfl)))
  have htop : ∀ z : annulusStrip, z.val.im = 1 → H z = stripShift k z := by
    let topMap : ℝ → annulusStrip := fun x ↦ ⟨⟨x, 1⟩, zero_le_one, le_rfl⟩
    have htc : Continuous topMap := Continuous.subtype_mk
      (by
        have heq : (fun x : ℝ ↦ (⟨x, 1⟩ : ℂ)) = fun x : ℝ ↦ (x : ℂ) + Complex.I := by
          funext x; exact Complex.ext (by simp) (by simp)
        rw [heq]; fun_prop) _
    have hsc : Continuous (fun x ↦ stripShift k (topMap x)) := Continuous.subtype_mk
      ((continuous_subtypeVal.comp htc).add continuous_const) _
    have heq := isCoveringMap_stripToAnnulus.eq_of_comp_eq (H.continuous.comp htc) hsc
      (funext fun x ↦ by
        change stripToAnnulus (H (topMap x)) = stripToAnnulus (stripShift k (topMap x))
        rw [hHcov, stripToAnnulus_stripShift, hbd _ ((mem_annulusBoundary_iff _).mpr (Or.inr rfl))])
      (0 : ℝ) (by
        change H (topMap 0) = stripShift k (topMap 0)
        have ht0 : topMap 0 = z₁ := Subtype.ext (Complex.ext rfl rfl)
        rw [ht0]; exact Subtype.ext hk)
    intro z hz
    have hzx : z = topMap z.val.re := Subtype.ext (Complex.ext rfl hz)
    rw [hzx]; exact congrFun heq z.val.re
  have hequiv (z : annulusStrip) (n : ℤ) : H (stripShift n z) = stripShift n (H z) := by
    have hsc : Continuous (stripShift n) := Continuous.subtype_mk
      (continuous_subtypeVal.add continuous_const) _
    exact congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq (H.continuous.comp hsc)
      (hsc.comp H.continuous)
      (funext fun w ↦ by
        change stripToAnnulus (H (stripShift n w)) = stripToAnnulus (stripShift n (H w))
        rw [hHcov, stripToAnnulus_stripShift, stripToAnnulus_stripShift, hHcov]) z₀
      (by
        have h1 : H (stripShift n z₀) = stripShift n z₀ := hbot _ (by simp [stripShift_coe, z₀])
        have h2 : H z₀ = z₀ := hF0
        change H (stripShift n z₀) = stripShift n (H z₀)
        rw [h1, h2])) z
  exact ⟨H, k, hHcov, hequiv, hbot, htop⟩

/-- Lift any boundary-fixing ambient isotopy `Φ : AmbientIsotopy CompactAnnulus` to a unique
ambient isotopy `Ψ : AmbientIsotopy annulusStrip` covering `Φ`, fixing `{im = 0}` and `{im = 1}`
pointwise, and commuting with all integer horizontal shifts. -/
theorem exists_strip_lift_ambientIsotopy (Φ : AmbientIsotopy CompactAnnulus)
    (hfix : ∀ t : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (t, p) = p) :
    ∃ Ψ : AmbientIsotopy annulusStrip,
      (∀ t z, stripToAnnulus (Ψ.toContinuousMap (t, z)) =
        Φ.toContinuousMap (t, stripToAnnulus z)) ∧
      (∀ t z (n : ℤ), Ψ.toContinuousMap (t, stripShift n z) =
        stripShift n (Ψ.toContinuousMap (t, z))) ∧
      (∀ t z, (z.val.im = 0 ∨ z.val.im = 1) → Ψ.toContinuousMap (t, z) = z) := by
  let S : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ annulusStrip
  have hS_conv : Convex ℝ S := (convex_Icc 0 1).prod convex_annulusStrip
  let eS : (I × annulusStrip) ≃ₜ S :=
    { toFun := fun p ↦ ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
      invFun := fun q ↦ (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)) _
      continuous_invFun :=
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtypeVal) _) }
  let z₀ : annulusStrip := ⟨0, le_rfl, zero_le_one⟩
  let q₀ : S := eS (0, z₀)
  have mkLift : ∀ Θ : AmbientIsotopy CompactAnnulus,
      ∃ F : C(I × annulusStrip, annulusStrip),
        (∀ z, F (0, z) = z) ∧
        (∀ t z, stripToAnnulus (F (t, z)) = Θ.toContinuousMap (t, stripToAnnulus z)) := by
    intro Θ
    let fS : C(S, CompactAnnulus) :=
      ⟨fun q ↦ Θ.toContinuousMap ((eS.symm q).1, stripToAnnulus (eS.symm q).2),
        Θ.continuous.comp ((continuous_fst.comp eS.symm.continuous).prodMk
          (stripToAnnulus.continuous.comp (continuous_snd.comp eS.symm.continuous)))⟩
    have hq₀ : fS q₀ = stripToAnnulus z₀ := by
      change Θ.toContinuousMap (0, stripToAnnulus z₀) = stripToAnnulus z₀
      exact Θ.map_zero_left _
    obtain ⟨L, ⟨hL0, hLcov⟩, -⟩ :=
      isCoveringMap_stripToAnnulus.existsUnique_continuousMap_lifts_of_convex hS_conv fS q₀ z₀
        hq₀.symm
    let F : C(I × annulusStrip, annulusStrip) := L.comp eS.toContinuousMap
    have hFcov (t : I) (z : annulusStrip) :
        stripToAnnulus (F (t, z)) = Θ.toContinuousMap (t, stripToAnnulus z) := by
      have h1 := congrFun hLcov (eS (t, z)); simpa [F, fS] using h1
    have hFzero (z : annulusStrip) : F (0, z) = z :=
      congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq
        (F.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
        (funext fun w ↦ by change stripToAnnulus (F (0, w)) = stripToAnnulus w
                           rw [hFcov, Θ.map_zero_left]) z₀ (by simpa [F, q₀] using hL0)) z
    exact ⟨F, hFzero, hFcov⟩
  obtain ⟨F, hF0, hFcov⟩ := mkLift Φ
  obtain ⟨G, hG0, hGcov⟩ := mkLift Φ.symm
  have hGF (p : I × annulusStrip) : G (p.1, F p) = p.2 :=
    congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (G.continuous.comp (continuous_fst.prodMk F.continuous)) continuous_snd
      (funext fun q ↦ by
        change stripToAnnulus (G (q.1, F q)) = stripToAnnulus q.2
        rw [hGcov, hFcov, Φ.symm_apply_apply_slice]) (0, z₀)
      (by change G (0, F (0, z₀)) = z₀; rw [hF0, hG0])) p
  have hFG (p : I × annulusStrip) : F (p.1, G p) = p.2 :=
    congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (F.continuous.comp (continuous_fst.prodMk G.continuous)) continuous_snd
      (funext fun q ↦ by
        change stripToAnnulus (F (q.1, G q)) = stripToAnnulus q.2
        rw [hFcov, hGcov, Φ.apply_symm_apply_slice]) (0, z₀)
      (by change F (0, G (0, z₀)) = z₀; rw [hG0, hF0])) p
  let Ψ : AmbientIsotopy annulusStrip :=
    { toContinuousMap := F
      map_zero_left' := hF0
      isHomeomorph_total' := (Homeomorph.mk
        { toFun := fun p : I × annulusStrip ↦ (p.1, F p)
          invFun := fun p : I × annulusStrip ↦ (p.1, G p)
          left_inv := fun p ↦ Prod.ext rfl (hGF p)
          right_inv := fun p ↦ Prod.ext rfl (hFG p) }
        (continuous_fst.prodMk F.continuous) (continuous_fst.prodMk G.continuous)).isHomeomorph }
  refine ⟨Ψ, hFcov, fun t z n ↦ ?_, fun t z hz ↦ ?_⟩
  · have hsc : Continuous (stripShift n) := Continuous.subtype_mk
      (continuous_subtypeVal.add continuous_const) _
    exact congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (hsc.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun s ↦ by
        change stripToAnnulus (F (s, stripShift n z)) = stripToAnnulus (stripShift n (F (s, z)))
        rw [hFcov, stripToAnnulus_stripShift, stripToAnnulus_stripShift, hFcov]) 0
      (by change F (0, stripShift n z) = stripShift n (F (0, z)); rw [hF0, hF0])) t
  · exact congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (funext fun s ↦ by
        change stripToAnnulus (F (s, z)) = stripToAnnulus z
        rw [hFcov, hfix s _ ((mem_annulusBoundary_iff _).mpr hz)]) 0
      (by change F (0, z) = z; exact hF0 z)) t

/-- Extend a disk ambient isotopy `Φ_J : AmbientIsotopy (filledHull J)` for a Jordan disk
`filledHull J ⊆ {x₁ ≤ re < x₁ + 1} ∩ {0 < im < 1}` to a boundary-fixing ambient isotopy of
`CompactAnnulus`, together with its equivariant lift `Ψ : AmbientIsotopy annulusStrip` acting as
`Φ_J + n` on `filledHull J + n` and as `id` off `⋃ n, filledHull J + n`. -/
theorem exists_extend_filledHull_to_annulus {J : Set ℂ} (hJ : IsJordanCurve J)
    {x₁ : ℝ} (hJ_re : ∀ z ∈ filledHull J, x₁ ≤ z.re ∧ z.re < x₁ + 1)
    (hJ_im : ∀ z ∈ filledHull J, 0 < z.im ∧ z.im < 1)
    (Φ_J : AmbientIsotopy (filledHull J))
    (hΦfix : ∀ s : I, ∀ u : filledHull J, (u : ℂ) ∈ J → Φ_J.toContinuousMap (s, u) = u) :
    ∃ (Φ : AmbientIsotopy CompactAnnulus) (Ψ : AmbientIsotopy annulusStrip),
      (∀ t : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (t, p) = p) ∧
      (∀ t z, stripToAnnulus (Ψ.toContinuousMap (t, z)) =
        Φ.toContinuousMap (t, stripToAnnulus z)) ∧
      (∀ t (u : filledHull J) (n : ℤ),
        (Ψ.toContinuousMap (t, ⟨u.val + (n : ℂ),
          by have := hJ_im u u.property; simp [annulusStrip_def, this.1.le, this.2.le]⟩) : ℂ) =
          (Φ_J.toContinuousMap (t, u) : ℂ) + (n : ℂ)) ∧
      (∀ t (z : annulusStrip), (∀ n : ℤ, z.val - (n : ℂ) ∉ filledHull J) →
        Ψ.toContinuousMap (t, z) = z) := by
  have hCptD : CompactSpace (filledHull J) := isCompact_iff_compactSpace.mp <|
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ.isClosed.isClosed_filledHull, isBounded_filledHull.mpr hJ.isCompact.isBounded⟩
  let toStrip : filledHull J → annulusStrip :=
    fun u ↦ ⟨u.val, (hJ_im u u.property).1.le, (hJ_im u u.property).2.le⟩
  have htoStrip_cont : Continuous toStrip := Continuous.subtype_mk continuous_subtypeVal _
  let ι : filledHull J → CompactAnnulus := fun u ↦ stripToAnnulus (toStrip u)
  have hιc : Continuous ι := stripToAnnulus.continuous.comp htoStrip_cont
  have hιi : Injective ι := fun u v huv ↦ by
    obtain ⟨k, hk⟩ := stripToAnnulus_eq_iff.mp huv
    have hre : u.val.re = v.val.re + (k : ℝ) := by simpa using congrArg Complex.re hk
    have hu := hJ_re u u.property; have hv := hJ_re v v.property
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
      have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      omega
    subst hk0; exact Subtype.ext (by simpa using hk)
  let B : Set (filledHull J) := {u | (u : ℂ) ∈ J}
  have hopen : IsOpen (ι '' Bᶜ) := by
    have himg : ι '' Bᶜ =
        stripToAnnulus '' {z : annulusStrip | (z : ℂ) ∈ filledHull J \ J} := by
      ext p; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨toStrip u, ⟨u.property, hu⟩, rfl⟩
      · rintro ⟨z, ⟨hzD, hzJ⟩, rfl⟩; exact ⟨⟨z.val, hzD⟩, hzJ, rfl⟩
    rw [himg]; exact isOpen_stripToAnnulus_image hJ.isClosed.isOpen_filledHull_sdiff
  obtain ⟨Φ, hΦin, hΦout⟩ :=
    @exists_extendAmbientIsotopy_of_open_interior (filledHull J) CompactAnnulus _ hCptD _ _ B
      ι hιc hιi hopen Φ_J hΦfix
  have hΦbd : ∀ t : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (t, p) = p := fun t p hp ↦ by
    apply hΦout t
    rintro ⟨u, rfl⟩; have := hJ_im u u.property
    rw [mem_annulusBoundary_iff] at hp
    rcases hp with h0 | h1
    · have : u.val.im = 0 := by simpa [ι, toStrip, stripToAnnulus_apply] using h0
      linarith
    · have : u.val.im = 1 := by simpa [ι, toStrip, stripToAnnulus_apply] using h1
      linarith
  obtain ⟨Ψ, hΨcov, hΨshift, -⟩ := exists_strip_lift_ambientIsotopy Φ hΦbd
  refine ⟨Φ, Ψ, hΦbd, hΨcov, fun t u n ↦ ?_, fun t z hz ↦ ?_⟩
  · have h0 : Ψ.toContinuousMap (t, toStrip u) = toStrip (Φ_J.toContinuousMap (t, u)) :=
      congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq
        (Ψ.continuous.comp (continuous_id.prodMk continuous_const))
        (htoStrip_cont.comp (Φ_J.continuous.comp (continuous_id.prodMk continuous_const)))
        (funext fun s ↦ by
          change stripToAnnulus (Ψ.toContinuousMap (s, toStrip u)) =
            ι (Φ_J.toContinuousMap (s, u))
          rw [hΨcov]; exact hΦin s u)
        0 (by
          change Ψ.toContinuousMap (0, toStrip u) = toStrip (Φ_J.toContinuousMap (0, u))
          rw [Ψ.map_zero_left, Φ_J.map_zero_left])) t
    have hsh := hΨshift t (toStrip u) n
    have heq : (⟨u.val + (n : ℂ), by
        have := hJ_im u u.property; simp [annulusStrip_def, this.1.le, this.2.le]⟩ :
        annulusStrip) = stripShift n (toStrip u) := rfl
    rw [heq, hsh, h0]; rfl
  · have hnot : stripToAnnulus z ∉ range ι := by
      rintro ⟨u, hu⟩
      obtain ⟨k, hk⟩ := stripToAnnulus_eq_iff.mp hu.symm
      exact hz k (by
        have : z.val - (k : ℂ) = u.val := sub_eq_of_eq_add hk
        rw [this]; exact u.property)
    exact congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (Ψ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (funext fun s ↦ by
        change stripToAnnulus (Ψ.toContinuousMap (s, z)) = stripToAnnulus z
        rw [hΨcov]; exact hΦout s hnot)
      0 (Ψ.map_zero_left z)) t

end StripCover

/-! ### 3. Seam-Arc Crossing Invariant, Horizontal Reflection, and Local Stub Geometry -/

section SeamArcStubs

/-- Set of parameter times where a strip curve `γ : I → ℂ` meets the integer-shifted vertical
lines `ℤ + x₀`. -/
def verticalCrossings (x₀ : ℝ) (γ : I → ℂ) : Set I :=
  {t : I | ∃ k : ℤ, (γ t).re = (k : ℝ) + x₀}

theorem verticalCrossings_def (x₀ : ℝ) (γ : I → ℂ) :
    verticalCrossings x₀ γ = {t : I | ∃ k : ℤ, (γ t).re = (k : ℝ) + x₀} := by rfl

@[simp]
theorem mem_verticalCrossings (x₀ : ℝ) (γ : I → ℂ) (t : I) :
    t ∈ verticalCrossings x₀ γ ↔ ∃ k : ℤ, (γ t).re = (k : ℝ) + x₀ := by rfl

/-- Invariant for innermost-bigon elimination on `CompactAnnulus`: a simple arc `γ` in
`annulusStrip` from `0` to `Complex.I`, disjoint from all nonzero integer translates, crossing
`ℤ + x₀` at finitely many times, each locally along a straight non-vertical segment. -/
structure IsAnnulusSeamArc (x₀ : ℝ) (γ : Path (0 : ℂ) Complex.I) : Prop where
  /-- `γ` is injective. -/
  injective : Injective γ
  /-- The interior of `γ` lies strictly in `{0 < im < 1}`. -/
  interior_im : ∀ t ∈ Ioo (0 : I) 1, 0 < (γ t).im ∧ (γ t).im < 1
  /-- `γ` is disjoint from all nonzero integer horizontal translates. -/
  disjoint_shift : ∀ k : ℤ, k ≠ 0 → ∀ s t : I, γ s + (k : ℂ) ≠ γ t
  /-- Only finitely many times hit `ℤ + x₀`. -/
  finite_crossings : (verticalCrossings x₀ γ).Finite
  /-- Every crossing with `ℤ + x₀` is locally a non-vertical straight line segment. -/
  local_segment : ∀ t ∈ verticalCrossings x₀ γ,
    ∃ r > (0 : ℝ), ∃ u v : ℂ, u.re < (γ t).re ∧ (γ t).re < v.re ∧
      ball (γ t) r ∩ range γ = ball (γ t) r ∩ segment ℝ u v

/-- Every point of `range γ` for an `IsAnnulusSeamArc` lies in `annulusStrip`. -/
theorem IsAnnulusSeamArc.mem_strip {x₀ : ℝ} {γ : Path (0 : ℂ) Complex.I}
    (hγ : IsAnnulusSeamArc x₀ γ) (t : I) : γ t ∈ annulusStrip := by
  rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
  · have : t = 0 := Subtype.ext ht0.symm; rw [this, γ.source]; exact ⟨le_rfl, zero_le_one⟩
  · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
    · have : t = 1 := Subtype.ext ht1; rw [this, γ.target]; exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hγ.interior_im t ⟨ht0, ht1⟩).1.le, (hγ.interior_im t ⟨ht0, ht1⟩).2.le⟩

/-- For `0 < x₀ < 1`, no integer shift `k + x₀` equals `0`, so `0` and `1` are never crossings. -/
theorem endpoints_notMem_verticalCrossings {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    {γ : Path (0 : ℂ) Complex.I} :
    (0 : I) ∉ verticalCrossings x₀ γ ∧ (1 : I) ∉ verticalCrossings x₀ γ := by
  have hne (k : ℤ) : (k : ℝ) + x₀ ≠ 0 := fun h ↦ by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
    have h2 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
    omega
  exact ⟨fun ⟨k, hk⟩ ↦ hne k (by simpa [γ.source] using hk.symm),
    fun ⟨k, hk⟩ ↦ hne k (by simpa [γ.target] using hk.symm)⟩

/-- Horizontal reflection `z ↦ ⟨-z.re, z.im⟩` on `ℂ`. -/
noncomputable def horizRefl : ℂ ≃ₜ ℂ where
  toFun z := ⟨-z.re, z.im⟩
  invFun z := ⟨-z.re, z.im⟩
  left_inv z := Complex.ext (by simp) rfl
  right_inv z := Complex.ext (by simp) rfl
  continuous_toFun := by
    have : (fun z : ℂ ↦ (⟨-z.re, z.im⟩ : ℂ)) = fun z ↦ -starRingEnd ℂ z := by
      funext z; exact Complex.ext (by simp) (by simp)
    rw [this]; fun_prop
  continuous_invFun := by
    have : (fun z : ℂ ↦ (⟨-z.re, z.im⟩ : ℂ)) = fun z ↦ -starRingEnd ℂ z := by
      funext z; exact Complex.ext (by simp) (by simp)
    rw [this]; fun_prop

@[simp]
theorem horizRefl_apply (z : ℂ) : horizRefl z = ⟨-z.re, z.im⟩ := by rfl

@[simp]
theorem horizRefl_symm_apply (z : ℂ) : horizRefl.symm z = ⟨-z.re, z.im⟩ := by rfl

/-- Horizontal reflection on `annulusStrip`. -/
noncomputable def stripRefl : annulusStrip ≃ₜ annulusStrip where
  toFun z := ⟨horizRefl z.val, z.property⟩
  invFun z := ⟨horizRefl z.val, z.property⟩
  left_inv z := Subtype.ext (horizRefl.left_inv z.val)
  right_inv z := Subtype.ext (horizRefl.right_inv z.val)
  continuous_toFun := Continuous.subtype_mk (horizRefl.continuous.comp continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk (horizRefl.continuous.comp continuous_subtypeVal) _

@[simp]
theorem stripRefl_coe (z : annulusStrip) : (stripRefl z : ℂ) = horizRefl z.val := by rfl

@[simp]
theorem stripRefl_symm_coe (z : annulusStrip) : (stripRefl.symm z : ℂ) = horizRefl z.val := by rfl

/-- Horizontal reflection `([x], t) ↦ ([-x], t)` on `CompactAnnulus`. -/
noncomputable def annulusRefl : CompactAnnulus ≃ₜ CompactAnnulus where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv _ := Prod.ext (neg_neg _) rfl
  right_inv _ := Prod.ext (neg_neg _) rfl
  continuous_toFun := (continuous_neg.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_neg.comp continuous_fst).prodMk continuous_snd

@[simp]
theorem annulusRefl_apply (p : CompactAnnulus) : annulusRefl p = (-p.1, p.2) := by rfl

@[simp]
theorem annulusRefl_symm_apply (p : CompactAnnulus) : annulusRefl.symm p = (-p.1, p.2) := by rfl

/-- `stripToAnnulus` intertwines `stripRefl` and `annulusRefl`. -/
theorem stripToAnnulus_stripRefl (w : annulusStrip) :
    stripToAnnulus (stripRefl w) = annulusRefl (stripToAnnulus w) := by
  rw [stripToAnnulus_apply, annulusRefl_apply, stripToAnnulus_apply]
  refine Prod.ext ?_ (Subtype.ext rfl)
  exact QuotientAddGroup.mk_neg (N := AddSubgroup.zmultiples (1 : ℝ)) w.val.re

/-- Horizontal reflection preserves `IsAnnulusSeamArc`, sending `x₀ ↦ 1 - x₀`. -/
theorem isAnnulusSeamArc_reflect {x₀ : ℝ} {γ : Path (0 : ℂ) Complex.I}
    (hγ : IsAnnulusSeamArc x₀ γ) :
    let γ' : Path (0 : ℂ) Complex.I :=
      { toFun := fun t ↦ horizRefl (γ t)
        continuous_toFun := horizRefl.continuous.comp γ.continuous
        source' := by rw [γ.source, horizRefl_apply]; exact Complex.ext (by simp) rfl
        target' := by rw [γ.target, horizRefl_apply]; exact Complex.ext (by simp) rfl }
    IsAnnulusSeamArc (1 - x₀) γ' ∧ verticalCrossings (1 - x₀) γ' = verticalCrossings x₀ γ := by
  have hrefl_dist (z w : ℂ) : dist (horizRefl z) (horizRefl w) = dist z w := by
    simp only [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, horizRefl_apply,
      Complex.sub_re, Complex.sub_im]; congr 1; ring
  have hrefl_seg (u v : ℂ) :
      horizRefl '' segment ℝ u v = segment ℝ (horizRefl u) (horizRefl v) := by
    ext z; simp only [mem_image, segment_eq_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, Complex.ext (by simp [horizRefl_apply]; ring) (by simp [horizRefl_apply])⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(1 - t) • u + t • v, ⟨t, ht, rfl⟩,
        Complex.ext (by simp [horizRefl_apply]; ring) (by simp [horizRefl_apply])⟩
  let γ' : Path (0 : ℂ) Complex.I :=
    { toFun := fun t ↦ horizRefl (γ t)
      continuous_toFun := horizRefl.continuous.comp γ.continuous
      source' := by rw [γ.source, horizRefl_apply]; exact Complex.ext (by simp) rfl
      target' := by rw [γ.target, horizRefl_apply]; exact Complex.ext (by simp) rfl }
  have hγ'_apply (t : I) : γ' t = horizRefl (γ t) := rfl
  have hvc : verticalCrossings (1 - x₀) γ' = verticalCrossings x₀ γ := by
    ext t; constructor
    · rintro ⟨k, hk⟩; refine ⟨-k - 1, ?_⟩
      change (horizRefl (γ t)).re = (k : ℝ) + (1 - x₀) at hk
      rw [horizRefl_apply] at hk; push_cast; linarith
    · rintro ⟨k, hk⟩; refine ⟨-k - 1, ?_⟩
      change (horizRefl (γ t)).re = ((-k - 1 : ℤ) : ℝ) + (1 - x₀)
      rw [horizRefl_apply]; push_cast; linarith
  refine ⟨{ injective := horizRefl.injective.comp hγ.injective
            interior_im := fun t ht ↦ by
              rw [hγ'_apply, horizRefl_apply]; exact hγ.interior_im t ht
            disjoint_shift := fun k hk s t h ↦ hγ.disjoint_shift (-k) (neg_ne_zero.mpr hk) s t <|
              Complex.ext
                (by have h1 : -(γ s).re + (k : ℝ) = -(γ t).re := by
                      simpa [hγ'_apply, horizRefl_apply] using congrArg Complex.re h
                    simp only [Complex.add_re, Int.cast_neg, Complex.neg_re, Complex.intCast_re]
                    linarith)
                (by have h2 : (γ s).im = (γ t).im := by
                      simpa [hγ'_apply, horizRefl_apply] using congrArg Complex.im h
                    simp only [Complex.add_im, Complex.intCast_im, add_zero, h2])
            finite_crossings := hvc ▸ hγ.finite_crossings
            local_segment := fun t ht ↦ by
              obtain ⟨r, hr, u, v, hu, hv, hloc⟩ := hγ.local_segment t (hvc ▸ ht)
              refine ⟨r, hr, horizRefl v, horizRefl u,
                by rw [hγ'_apply, horizRefl_apply, horizRefl_apply]; dsimp only; linarith,
                by rw [hγ'_apply, horizRefl_apply, horizRefl_apply]; dsimp only; linarith, ?_⟩
              have himg := congrArg (horizRefl '' ·) hloc
              rw [image_inter horizRefl.injective, image_inter horizRefl.injective, hrefl_seg,
                segment_symm] at himg
              have hball : horizRefl '' ball (γ t) r = ball (γ' t) r := by
                ext w; simp only [mem_image, mem_ball, hγ'_apply]
                refine ⟨by rintro ⟨z, hz, rfl⟩; rwa [hrefl_dist],
                  fun hw ↦ ⟨horizRefl w, by
                    have h1 : horizRefl (horizRefl w) = w := horizRefl.left_inv w
                    rwa [← hrefl_dist, h1], horizRefl.left_inv w⟩⟩
              have hrg : horizRefl '' range γ = range γ' := by rw [← range_comp]; rfl
              rw [hball, hrg] at himg; exact himg }, hvc⟩

/-- Local left-stub helper at an endpoint `t₀ ∈ {a₀, b₀}` of a right-sided excursion `(a₀, b₀)`.
For every sufficiently small `ε > 0`, returns the parameter `t_ε` (with `t_ε < a₀` if `t₀ = a₀`,
else `b₀ < t_ε`) at `re = (γ t₀).re - ε` and a ball radius `r_ε > 0` where the extended excursion
coincides with `segment ℝ (γ t_ε) (γ t₀)`. -/
theorem exists_left_stub_of_crossing {γ : Path (0 : ℂ) Complex.I} (hγi : Injective γ)
    {a₀ b₀ t₀ : I} (hab : a₀ < b₀) (ha_re : (γ a₀).re = (γ t₀).re)
    (hb_re : (γ b₀).re = (γ t₀).re) (hright : ∀ t ∈ Ioo a₀ b₀, (γ t₀).re < (γ t).re)
    {r_s : ℝ} (hr_sp : 0 < r_s) {u_s v_s : ℂ} (hu_s : u_s.re < (γ t₀).re)
    (hv_s : (γ t₀).re < v_s.re)
    (hloc_s : ball (γ t₀) r_s ∩ range γ = ball (γ t₀) r_s ∩ segment ℝ u_s v_s) :
    ∃ ε_s > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε_s,
      ∃ (t_ε : I) (r_ε : ℝ), 0 < r_ε ∧
        (γ t_ε).re = (γ t₀).re - ε ∧
        dist (γ t_ε) (γ t₀) < r_s / 2 ∧
        (t₀ = a₀ → t_ε < a₀ ∧
          (∀ s ∈ Ico t_ε a₀, γ s ∈ ball (γ t₀) (r_s / 2) ∧
            (γ t₀).re - ε ≤ (γ s).re ∧ (γ s).re < (γ t₀).re) ∧
          (∀ c : I, b₀ ≤ c → ball (γ t_ε) r_ε ∩ (γ '' Icc t_ε c) =
            ball (γ t_ε) r_ε ∩ segment ℝ (γ t_ε) (γ t₀))) ∧
        (t₀ = b₀ → b₀ < t_ε ∧
          (∀ s ∈ Ioc b₀ t_ε, γ s ∈ ball (γ t₀) (r_s / 2) ∧
            (γ t₀).re - ε ≤ (γ s).re ∧ (γ s).re < (γ t₀).re) ∧
          (∀ c : I, c ≤ a₀ → ball (γ t_ε) r_ε ∩ (γ '' Icc c t_ε) =
            ball (γ t_ε) r_ε ∩ segment ℝ (γ t_ε) (γ t₀))) := by
  let p_s : ℂ := γ t₀
  have hps_seg : p_s ∈ segment ℝ u_s v_s :=
    ((Set.ext_iff.mp hloc_s p_s).mp ⟨mem_ball_self hr_sp, mem_range_self t₀⟩).2
  have hun : 0 < ‖p_s - u_s‖ := norm_pos_iff.mpr fun h ↦
    (sub_pos.mpr hu_s).ne' (by simpa using congrArg Complex.re h)
  obtain ⟨δ_c, hδ_cp, hδ_c⟩ := Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := t₀))
    (r_s / 2) (half_pos hr_sp)
  have hfar_cpt : IsCompact (γ '' {s : I | δ_c / 2 ≤ dist s t₀}) :=
    (isClosed_le continuous_const
      (continuous_id.dist continuous_const)).isCompact.image γ.continuous
  have hps_not_far : p_s ∉ γ '' {s : I | δ_c / 2 ≤ dist s t₀} := by
    rintro ⟨s, hs, hEq⟩; have hst := hγi hEq; subst hst; simp at hs; linarith
  obtain ⟨r_far, hr_farp, hr_far⟩ := Metric.isOpen_iff.mp hfar_cpt.isClosed.isOpen_compl p_s
    hps_not_far
  let r_lim : ℝ := min (r_s / 4) (r_far / 2)
  have hr_limp : 0 < r_lim := lt_min (by linarith) (half_pos hr_farp)
  let ε_s : ℝ := min ((p_s.re - u_s.re) / 2) (r_lim * (p_s.re - u_s.re) / (2 * ‖p_s - u_s‖))
  have hε_sp : 0 < ε_s := lt_min (half_pos (sub_pos.mpr hu_s))
    (div_pos (mul_pos hr_limp (sub_pos.mpr hu_s)) (mul_pos two_pos hun))
  refine ⟨ε_s, hε_sp, fun ε hε ↦ ?_⟩
  let lam : ℝ := ε / (p_s.re - u_s.re)
  have hlam_pos : 0 < lam := div_pos hε.1 (sub_pos.mpr hu_s)
  have hlam_lt1 : lam < 1 := by
    have h1 : ε < (p_s.re - u_s.re) / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    rw [div_lt_one (sub_pos.mpr hu_s)]; linarith
  let z_ε : ℂ := (1 - lam) • p_s + lam • u_s
  have hzε_re : z_ε.re = p_s.re - ε := by
    have hne : p_s.re - u_s.re ≠ 0 := (sub_pos.mpr hu_s).ne'
    simp only [z_ε, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, lam]
    field_simp [hne]; ring
  have hzε_dist : dist z_ε p_s < r_lim := by
    rw [Complex.dist_eq, show z_ε - p_s = lam • (u_s - p_s) by
      simp only [z_ε, Complex.real_smul]; apply Complex.ext <;> simp <;> ring,
      norm_smul, Real.norm_of_nonneg hlam_pos.le, norm_sub_rev]
    have h1 : ε < r_lim * (p_s.re - u_s.re) / (2 * ‖p_s - u_s‖) :=
      lt_of_lt_of_le hε.2 (min_le_right _ _)
    have h2 : lam * ‖p_s - u_s‖ = ε * ‖p_s - u_s‖ / (p_s.re - u_s.re) := by dsimp only [lam]; ring
    rw [h2, div_lt_iff₀ (sub_pos.mpr hu_s)]
    have h3 : ε * (2 * ‖p_s - u_s‖) < r_lim * (p_s.re - u_s.re) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖p_s - u_s‖)).mp h1
    nlinarith [mul_pos hr_limp (sub_pos.mpr hu_s)]
  have hzε_ball_rs : z_ε ∈ ball p_s (r_s / 2) :=
    lt_of_lt_of_le hzε_dist ((min_le_left _ _).trans (by linarith))
  have hzε_seg : z_ε ∈ segment ℝ u_s v_s :=
    (convex_segment u_s v_s) hps_seg (left_mem_segment ℝ u_s v_s)
      (by linarith) hlam_pos.le (by ring)
  obtain ⟨t_ε, ht_ε_eq⟩ :=
    ((Set.ext_iff.mp hloc_s z_ε).mpr ⟨ball_subset_ball (by linarith) hzε_ball_rs, hzε_seg⟩).2
  have htε_close : dist t_ε t₀ < δ_c / 2 := by
    by_contra hge; push Not at hge
    exact hr_far (mem_ball.mpr (lt_of_lt_of_le hzε_dist ((min_le_right _ _).trans (by linarith))))
      ⟨t_ε, hge, ht_ε_eq⟩
  have htε_ne : t_ε ≠ t₀ := fun h ↦ by linarith [hε.1, show z_ε.re = p_s.re by rw [← ht_ε_eq, h]]
  have hmid_ball (s : I) (hds : dist s t₀ < δ_c) :
      γ s ∈ ball p_s (r_s / 2) ∧ γ s ∈ segment ℝ u_s v_s := by
    have hb : γ s ∈ ball p_s (r_s / 2) := hδ_c hds
    exact ⟨hb, ((Set.ext_iff.mp hloc_s (γ s)).mp
      ⟨ball_subset_ball (by linarith) hb, mem_range_self s⟩).2⟩
  have hre_inj (a b : I) (ha : dist a t₀ < δ_c) (hb : dist b t₀ < δ_c)
      (hreq : (γ a).re = (γ b).re) : a = b := by
    have haS := (hmid_ball a ha).2; have hbS := (hmid_ball b hb).2
    rw [segment_eq_image] at haS hbS
    rcases haS with ⟨ta, -, hta⟩; rcases hbS with ⟨tb, -, htb⟩
    have hteq : ta = tb := by
      have h1 := congrArg Complex.re hta; have h2 := congrArg Complex.re htb
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at h1 h2
      have hvu : u_s.re < v_s.re := hu_s.trans hv_s; nlinarith
    exact hγi (hta.symm.trans (hteq ▸ htb))
  have hdist_between (a b w : I) (ha : dist a t₀ < δ_c) (hb : dist b t₀ < δ_c)
      (hw : w ∈ Icc a b) : dist w t₀ < δ_c := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at ha hb ⊢
    have h1 : (a : ℝ) ≤ (w : ℝ) := hw.1; have h2 : (w : ℝ) ≤ (b : ℝ) := hw.2
    exact ⟨by linarith, by linarith⟩
  have htε_lt_δ : dist t_ε t₀ < δ_c := lt_trans htε_close (half_lt_self hδ_cp)
  have ht₀_lt_δ : dist t₀ t₀ < δ_c := by simpa using hδ_cp
  have hmid_re (s : I) (hds : dist s t₀ < δ_c)
      (hbetween : (t_ε ≤ s ∧ s < t₀) ∨ (t₀ < s ∧ s ≤ t_ε)) :
      p_s.re - ε ≤ (γ s).re ∧ (γ s).re < p_s.re := by
    have hne_end : (γ s).re ≠ p_s.re := fun h ↦ by
      have hst := hre_inj s t₀ hds ht₀_lt_δ h
      rcases hbetween with ⟨_, hlt⟩ | ⟨hlt, _⟩
      · exact hlt.ne hst
      · exact hlt.ne' hst
    have hlt_top : (γ s).re < p_s.re := by
      by_contra hge; push Not at hge
      have hgt : p_s.re < (γ s).re := lt_of_le_of_ne hge hne_end.symm
      rcases hbetween with ⟨hle, hlt⟩ | ⟨hlt, hle⟩
      · obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc hle
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨by change (γ t_ε).re ≤ p_s.re; rw [ht_ε_eq, hzε_re]; linarith [hε.1], hgt.le⟩
        exact (lt_of_le_of_lt hw.2 hlt).ne
          (hre_inj w t₀ (hdist_between t_ε s w htε_lt_δ hds hw) ht₀_lt_δ hwre)
      · obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc' hle
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨by change (γ t_ε).re ≤ p_s.re; rw [ht_ε_eq, hzε_re]; linarith [hε.1], hgt.le⟩
        exact (lt_of_lt_of_le hlt hw.1).ne'
          (hre_inj w t₀ (hdist_between s t_ε w hds htε_lt_δ hw) ht₀_lt_δ hwre)
    have hge_bot : p_s.re - ε ≤ (γ s).re := by
      by_contra hlt_e; push Not at hlt_e
      rcases hbetween with ⟨hle, hlt⟩ | ⟨hlt, hle⟩
      · obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc hlt.le
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨hlt_e.le, by change p_s.re - ε ≤ (γ t₀).re; dsimp only [p_s]; linarith [hε.1]⟩
        have hwt := hre_inj w t_ε (hdist_between s t₀ w hds ht₀_lt_δ hw) htε_lt_δ
          (by rw [ht_ε_eq, hzε_re]; exact hwre)
        have hsw : s = t_ε := le_antisymm (hwt ▸ hw.1) hle
        subst hsw; rw [ht_ε_eq, hzε_re] at hlt_e; linarith
      · obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc' hlt.le
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨hlt_e.le, by change p_s.re - ε ≤ (γ t₀).re; dsimp only [p_s]; linarith [hε.1]⟩
        have hwt := hre_inj w t_ε (hdist_between t₀ s w ht₀_lt_δ hds hw) htε_lt_δ
          (by rw [ht_ε_eq, hzε_re]; exact hwre)
        have hsw : s = t_ε := le_antisymm hle (hwt ▸ hw.2)
        subst hsw; rw [ht_ε_eq, hzε_re] at hlt_e; linarith
    exact ⟨hge_bot, hlt_top⟩
  let r_ε : ℝ := min (min (r_s / 4) (r_far / 4)) (ε / 2)
  have hr_εp : 0 < r_ε := lt_min (lt_min (by linarith) (by linarith)) (half_pos hε.1)
  have hball_sub_rs : ball z_ε r_ε ⊆ ball p_s r_s := fun w hw ↦ by
    rw [mem_ball] at hw ⊢
    have h1 : r_ε ≤ r_s / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : dist z_ε p_s < r_s / 4 := lt_of_lt_of_le hzε_dist (min_le_left _ _)
    linarith [dist_triangle w z_ε p_s]
  have hball_sub_far : ball z_ε r_ε ⊆ ball p_s r_far := fun w hw ↦ by
    rw [mem_ball] at hw ⊢
    have h1 : r_ε ≤ r_far / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : dist z_ε p_s < r_far / 2 := lt_of_lt_of_le hzε_dist (min_le_right _ _)
    linarith [dist_triangle w z_ε p_s]
  have hlt_ps_of_ball (w : ℂ) (hwB : w ∈ ball z_ε r_ε) : w.re < p_s.re := by
    have hdw : dist w z_ε < ε / 2 := lt_of_lt_of_le (mem_ball.mp hwB) (min_le_right _ _)
    have habs : |w.re - z_ε.re| < ε / 2 := by
      simpa [Complex.sub_re, Complex.dist_eq] using
        (Complex.abs_re_le_norm (w - z_ε)).trans_lt (by simpa [Complex.dist_eq] using hdw)
    linarith [(abs_lt.mp habs).2, hzε_re, hε.1]
  have hseg_iff (w : ℂ) (hwB : w ∈ ball z_ε r_ε) (hwS : w ∈ segment ℝ u_s v_s) :
      w ∈ segment ℝ z_ε p_s ↔ z_ε.re ≤ w.re := by
    have hlt_ps := hlt_ps_of_ball w hwB
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have h1 : z_ε.re = a * z_ε.re + b * z_ε.re := by rw [← add_mul, hab, one_mul]
      nlinarith [hε.1, hzε_re]
    · intro hge
      rw [segment_eq_image] at hwS hps_seg ⊢
      rcases hwS with ⟨tw, -, htw⟩; rcases hps_seg with ⟨tp, -, htp⟩
      have hvu : u_s.re < v_s.re := hu_s.trans hv_s
      let θ : ℝ := (w.re - z_ε.re) / ε
      refine ⟨θ, ⟨div_nonneg (sub_nonneg.mpr hge) hε.1.le,
        (div_le_one hε.1).mpr (by linarith [hzε_re])⟩, ?_⟩
      have hzε_param : z_ε = (1 - (1 - lam) * tp) • u_s + ((1 - lam) * tp) • v_s := by
        dsimp only [z_ε]; rw [← htp]
        simp only [Complex.real_smul]; apply Complex.ext <;> simp <;> ring
      have hcomb : (1 - θ) • z_ε + θ • p_s =
          (1 - ((1 - θ) * ((1 - lam) * tp) + θ * tp)) • u_s +
            ((1 - θ) * ((1 - lam) * tp) + θ * tp) • v_s := by
        rw [hzε_param, ← htp]; simp only [Complex.real_smul]; apply Complex.ext <;> simp <;> ring
      have hre_comb : ((1 - θ) • z_ε + θ • p_s).re = w.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hzε_re, θ]
        field_simp [hε.1.ne']; ring
      have ht_eq : (1 - θ) * ((1 - lam) * tp) + θ * tp = tw := by
        have h1 := congrArg Complex.re hcomb; rw [hre_comb, ← htw] at h1
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] at h1; nlinarith
      dsimp only; rw [hcomb, ht_eq]; exact htw
  have hmono_lt (hside : t_ε < t₀) (s : I) (hds : dist s t₀ < δ_c) (hs_lt : s < t_ε) :
      (γ s).re < z_ε.re := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hs_lt.ne (hre_inj s t_ε hds htε_lt_δ (ht_ε_eq ▸ heq.symm))
    · by_cases hltp : (γ s).re < p_s.re
      · obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc hside.le
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨by change (γ t_ε).re ≤ (γ s).re; rw [ht_ε_eq]; exact hgt.le,
           by change (γ s).re ≤ (γ t₀).re; exact hltp.le⟩
        exact (lt_of_lt_of_le hs_lt hw.1).ne
          (hre_inj s w hds (hdist_between t_ε t₀ w htε_lt_δ ht₀_lt_δ hw) hwre.symm)
      · obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc' hs_lt.le
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨by change (γ t_ε).re ≤ p_s.re; rw [ht_ε_eq, hzε_re]; linarith [hε.1], not_lt.mp hltp⟩
        exact (lt_of_le_of_lt hw.2 hside).ne
          (hre_inj w t₀ (hdist_between s t_ε w hds htε_lt_δ hw) ht₀_lt_δ hwre)
  have hmono_gt (hside : t₀ < t_ε) (s : I) (hds : dist s t₀ < δ_c) (hs_gt : t_ε < s) :
      (γ s).re < z_ε.re := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hs_gt.ne' (hre_inj s t_ε hds htε_lt_δ (ht_ε_eq ▸ heq.symm))
    · by_cases hltp : (γ s).re < p_s.re
      · obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc' hside.le
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨by change (γ t_ε).re ≤ (γ s).re; rw [ht_ε_eq]; exact hgt.le,
           by change (γ s).re ≤ (γ t₀).re; exact hltp.le⟩
        exact (lt_of_le_of_lt hw.2 hs_gt).ne'
          (hre_inj s w hds (hdist_between t₀ t_ε w ht₀_lt_δ htε_lt_δ hw) hwre.symm)
      · obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc hs_gt.le
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨by change (γ t_ε).re ≤ p_s.re; rw [ht_ε_eq, hzε_re]; linarith [hε.1], not_lt.mp hltp⟩
        exact (lt_of_lt_of_le hside hw.1).ne'
          (hre_inj w t₀ (hdist_between t_ε s w htε_lt_δ hds hw) ht₀_lt_δ hwre)
  refine ⟨t_ε, r_ε, hr_εp, by rw [ht_ε_eq, hzε_re], by rw [ht_ε_eq]; exact mem_ball.mp hzε_ball_rs,
    fun hta ↦ ?_, fun htb ↦ ?_⟩
  · subst hta
    have ht_lt : t_ε < t₀ := by
      rcases lt_or_gt_of_ne htε_ne with hlt | hgt
      · exact hlt
      · exfalso; rcases lt_or_ge t_ε b₀ with h1 | h2
        · have := hright t_ε ⟨hgt, h1⟩; rw [ht_ε_eq, hzε_re] at this; linarith [hε.1]
        · linarith [(hmid_re b₀ (hdist_between t₀ t_ε b₀ ht₀_lt_δ htε_lt_δ ⟨hab.le, h2⟩)
            (Or.inr ⟨hab, h2⟩)).2, hb_re]
    have hIco : ∀ s ∈ Ico t_ε t₀,
        γ s ∈ ball p_s (r_s / 2) ∧ p_s.re - ε ≤ (γ s).re ∧ (γ s).re < p_s.re := fun s hs ↦
      have hds := hdist_between t_ε t₀ s htε_lt_δ ht₀_lt_δ ⟨hs.1, hs.2.le⟩
      ⟨(hmid_ball s hds).1, hmid_re s hds (Or.inl hs)⟩
    refine ⟨ht_lt, hIco, fun c hc ↦ ?_⟩
    rw [ht_ε_eq]; ext w; simp only [mem_inter_iff]; constructor
    · rintro ⟨hwB, ⟨s, hs, rfl⟩⟩
      have hwS := ((Set.ext_iff.mp hloc_s (γ s)).mp ⟨hball_sub_rs hwB, mem_range_self s⟩).2
      refine ⟨hwB, (hseg_iff (γ s) hwB hwS).mpr ?_⟩
      rcases lt_or_ge s t₀ with hst | hst
      · rw [hzε_re]; exact (hIco s ⟨hs.1, hst⟩).2.1
      · rcases eq_or_lt_of_le hst with rfl | hgt
        · rw [hzε_re]; linarith [hε.1]
        · rcases lt_or_ge s b₀ with hsb | hsb
          · rw [hzε_re]; linarith [hright s ⟨hgt, hsb⟩, hε.1]
          · have hds : dist s t₀ < δ_c := by
              by_contra hge; push Not at hge
              exact hr_far (hball_sub_far hwB) ⟨s, le_trans (half_le_self hδ_cp.le) hge, rfl⟩
            exact absurd (hre_inj b₀ t₀ (hdist_between t₀ s b₀ ht₀_lt_δ hds ⟨hab.le, hsb⟩)
              ht₀_lt_δ hb_re) hab.ne'
    · rintro ⟨hwB, hwSeg⟩
      have hwS : w ∈ segment ℝ u_s v_s :=
        (convex_segment u_s v_s).segment_subset hzε_seg hps_seg hwSeg
      obtain ⟨s, rfl⟩ := ((Set.ext_iff.mp hloc_s w).mpr ⟨hball_sub_rs hwB, hwS⟩).2
      have hds : dist s t₀ < δ_c := by
        by_contra hge; push Not at hge
        exact hr_far (hball_sub_far hwB) ⟨s, le_trans (half_le_self hδ_cp.le) hge, rfl⟩
      have hge := (hseg_iff (γ s) hwB hwS).mp hwSeg
      have hs_ge : t_ε ≤ s := not_lt.mp fun hlt ↦ not_le_of_gt (hmono_lt ht_lt s hds hlt) hge
      have hs_le : s ≤ t₀ := by
        by_contra hgt; push Not at hgt
        rcases lt_or_ge s b₀ with hsb | hsb
        · linarith [hlt_ps_of_ball _ hwB, hright s ⟨hgt, hsb⟩]
        · exact hab.ne' (hre_inj b₀ t₀ (hdist_between t₀ s b₀ ht₀_lt_δ hds ⟨hab.le, hsb⟩)
            ht₀_lt_δ hb_re)
      exact ⟨hwB, s, ⟨hs_ge, hs_le.trans (hab.le.trans hc)⟩, rfl⟩
  · subst htb
    have ht_gt : t₀ < t_ε := by
      rcases lt_or_gt_of_ne htε_ne with hlt | hgt
      · exfalso; rcases lt_or_ge a₀ t_ε with h1 | h2
        · have := hright t_ε ⟨h1, hlt⟩; rw [ht_ε_eq, hzε_re] at this; linarith [hε.1]
        · linarith [(hmid_re a₀ (hdist_between t_ε t₀ a₀ htε_lt_δ ht₀_lt_δ ⟨h2, hab.le⟩)
            (Or.inl ⟨h2, hab⟩)).2, ha_re]
      · exact hgt
    have hIoc : ∀ s ∈ Ioc t₀ t_ε,
        γ s ∈ ball p_s (r_s / 2) ∧ p_s.re - ε ≤ (γ s).re ∧ (γ s).re < p_s.re := fun s hs ↦
      have hds := hdist_between t₀ t_ε s ht₀_lt_δ htε_lt_δ ⟨hs.1.le, hs.2⟩
      ⟨(hmid_ball s hds).1, hmid_re s hds (Or.inr hs)⟩
    refine ⟨ht_gt, hIoc, fun c hc ↦ ?_⟩
    rw [ht_ε_eq]; ext w; simp only [mem_inter_iff]; constructor
    · rintro ⟨hwB, ⟨s, hs, rfl⟩⟩
      have hwS := ((Set.ext_iff.mp hloc_s (γ s)).mp ⟨hball_sub_rs hwB, mem_range_self s⟩).2
      refine ⟨hwB, (hseg_iff (γ s) hwB hwS).mpr ?_⟩
      rcases lt_or_ge t₀ s with hst | hst
      · rw [hzε_re]; exact (hIoc s ⟨hst, hs.2⟩).2.1
      · rcases eq_or_lt_of_le hst with rfl | hlt
        · rw [hzε_re]; linarith [hε.1]
        · rcases lt_or_ge a₀ s with hsa | hsa
          · rw [hzε_re]; linarith [hright s ⟨hsa, hlt⟩, hε.1]
          · have hds : dist s t₀ < δ_c := by
              by_contra hge; push Not at hge
              exact hr_far (hball_sub_far hwB) ⟨s, le_trans (half_le_self hδ_cp.le) hge, rfl⟩
            exact absurd (hre_inj a₀ t₀ (hdist_between s t₀ a₀ hds ht₀_lt_δ ⟨hsa, hab.le⟩)
              ht₀_lt_δ ha_re) hab.ne
    · rintro ⟨hwB, hwSeg⟩
      have hwS : w ∈ segment ℝ u_s v_s :=
        (convex_segment u_s v_s).segment_subset hzε_seg hps_seg hwSeg
      obtain ⟨s, rfl⟩ := ((Set.ext_iff.mp hloc_s w).mpr ⟨hball_sub_rs hwB, hwS⟩).2
      have hds : dist s t₀ < δ_c := by
        by_contra hge; push Not at hge
        exact hr_far (hball_sub_far hwB) ⟨s, le_trans (half_le_self hδ_cp.le) hge, rfl⟩
      have hge := (hseg_iff (γ s) hwB hwS).mp hwSeg
      have hs_le : s ≤ t_ε := not_lt.mp fun hgt ↦ not_le_of_gt (hmono_gt ht_gt s hds hgt) hge
      have hs_ge : t₀ ≤ s := by
        by_contra hlt; push Not at hlt
        rcases lt_or_ge a₀ s with hsa | hsa
        · linarith [hlt_ps_of_ball _ hwB, hright s ⟨hsa, hlt⟩]
        · exact hab.ne (hre_inj a₀ t₀ (hdist_between s t₀ a₀ hds ht₀_lt_δ ⟨hsa, hab.le⟩)
            ht₀_lt_δ ha_re)
      exact ⟨hwB, s, ⟨(hc.trans hab.le).trans hs_ge, hs_le⟩, rfl⟩

end SeamArcStubs

/-! ### 5. Linear Reparametrization of Subintervals of `I` -/

/-- Linear reparametrization of `I` onto `[a, b]` (reversed when `rev = true`). -/
def reparamIcc (a b : I) (rev : Bool) (s : I) : I :=
  let u : ℝ := if rev then 1 - (s : ℝ) else (s : ℝ)
  ⟨(1 - u) * (a : ℝ) + u * (b : ℝ),
    ⟨by dsimp only [u]; split_ifs <;> nlinarith [s.property.1, s.property.2, a.property.1,
        b.property.1],
     by dsimp only [u]; split_ifs <;> nlinarith [s.property.1, s.property.2, a.property.2,
         b.property.2]⟩⟩

/-- Unfolding lemma for `reparamIcc`. -/
theorem reparamIcc_def (a b : I) (rev : Bool) (s : I) :
    (reparamIcc a b rev s : ℝ) =
      (1 - (if rev then 1 - (s : ℝ) else (s : ℝ))) * (a : ℝ) +
        (if rev then 1 - (s : ℝ) else (s : ℝ)) * (b : ℝ) := by
  rfl

/-- `reparamIcc a b rev` is continuous. -/
theorem continuous_reparamIcc (a b : I) (rev : Bool) : Continuous (reparamIcc a b rev) := by
  unfold reparamIcc; cases rev <;>
    (dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop)

/-- `reparamIcc a b rev` is injective whenever `a < b`. -/
theorem injective_reparamIcc {a b : I} (hab : a < b) (rev : Bool) :
    Injective (reparamIcc a b rev) := fun s₁ s₂ h ↦ by
  have hv := congrArg Subtype.val h; have hlt : (a : ℝ) < (b : ℝ) := hab
  dsimp only [reparamIcc] at hv; cases rev <;> exact Subtype.ext (by simp at hv; nlinarith)

/-- The range of `reparamIcc a b rev` equals `Icc a b` whenever `a < b`. -/
theorem range_reparamIcc {a b : I} (hab : a < b) (rev : Bool) :
    range (reparamIcc a b rev) = Icc a b := by
  have hlt : (a : ℝ) < (b : ℝ) := hab; ext t; constructor
  · rintro ⟨s, rfl⟩; dsimp only [reparamIcc]; cases rev <;>
      exact ⟨by change (a : ℝ) ≤ _; simp; nlinarith [s.property.1, s.property.2],
             by change _ ≤ (b : ℝ); simp; nlinarith [s.property.1, s.property.2]⟩
  · rintro ⟨hta, htb⟩; have hta' : (a : ℝ) ≤ t := hta; have htb' : (t : ℝ) ≤ b := htb
    let u : ℝ := ((t : ℝ) - a) / ((b : ℝ) - a)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hta') (sub_nonneg.mpr hlt.le)
    have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right htb' _)
    cases rev
    · refine ⟨⟨u, hu0, hu1⟩, Subtype.ext ?_⟩
      dsimp only [reparamIcc, u]; simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [(sub_pos.mpr hlt).ne']; ring
    · refine ⟨⟨1 - u, sub_nonneg.mpr hu1, sub_le_self 1 hu0⟩, Subtype.ext ?_⟩
      dsimp only [reparamIcc, u]; simp only [↓reduceIte, sub_sub_cancel]
      field_simp [(sub_pos.mpr hlt).ne']; ring

/-- `reparamIcc a b rev` maps `Ioo 0 1` into `Ioo a b` whenever `a < b`. -/
theorem reparamIcc_mem_Ioo {a b : I} (hab : a < b) (rev : Bool) {s : I}
    (hs : s ∈ Ioo (0 : I) 1) : reparamIcc a b rev s ∈ Ioo a b := by
  have hlt : (a : ℝ) < b := hab; have hs0 : (0 : ℝ) < s := hs.1; have hs1 : (s : ℝ) < 1 := hs.2
  dsimp only [reparamIcc]; cases rev <;>
    exact ⟨by change (a : ℝ) < _; simp; nlinarith, by change _ < (b : ℝ); simp; nlinarith⟩

/-- Forward `reparamIcc` sends `0` to `a`. -/
theorem reparamIcc_zero_false (a b : I) : reparamIcc a b false 0 = a :=
  Subtype.ext (by simp [reparamIcc])

/-- Reversed `reparamIcc` sends `0` to `b`. -/
theorem reparamIcc_zero_true (a b : I) : reparamIcc a b true 0 = b :=
  Subtype.ext (by simp [reparamIcc])

/-- Forward `reparamIcc` sends `1` to `b`. -/
theorem reparamIcc_one_false (a b : I) : reparamIcc a b false 1 = b :=
  Subtype.ext (by simp [reparamIcc])

/-- Reversed `reparamIcc` sends `1` to `a`. -/
theorem reparamIcc_one_true (a b : I) : reparamIcc a b true 1 = a :=
  Subtype.ext (by simp [reparamIcc])

end TauCeti
