module

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Planar Quotient Collapses, Circle-Arc Normalization, and Disk Collapse

Purely topological plane maps used to maintain outer-cycle planar drawings under graph contractions
and outer-face augmentations in the Chen--Yu planar circumference proof:

1. **Unified Quotient Collapse (`IsQuotientCollapse`)**: any continuous proper surjection
   `f : ℂ → ℂ` collapsing a closed set `A` to a point `p` and injective on `Aᶜ` is a closed
   map, maps open subsets of `Aᶜ` to open sets, and preserves `jordanOutside` and `filledHull`
   of any Jordan curve enclosing `A` whose image remains a Jordan curve.
2. **Circle-Arc Normalization (`exists_planeHomeomorph_arc_eq_std`)**: any Jordan curve `C`,
   injective subarc `γ` of `C`, and point `p ∈ C \ range γ` can be mapped by a plane
   homeomorphism to `sphere 0 1`, `stdArc α`, and `-1`, fixing the orientation of the endpoints.
3. **Closed-Disk Collapse (`diskCollapse`)**: collapses `closedBall 0 1` to `0`.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Filter Function Metric Real Set TauCeti
open scoped Topology unitInterval

/-! ### 1. Unified Quotient Collapse Theorem -/

section QuotientCollapse

/-- A continuous proper surjection `f : ℂ → ℂ` collapsing a closed set `A` to a single point
`p` and acting injectively on `Aᶜ`. -/
structure IsQuotientCollapse (f : ℂ → ℂ) (A : Set ℂ) (p : ℂ) : Prop where
  continuous : Continuous f
  surjective : Surjective f
  isBounded_preimage_closedBall : ∀ r : ℝ, Bornology.IsBounded (f ⁻¹' closedBall 0 r)
  isClosed_base : IsClosed A
  maps_base : ∀ z ∈ A, f z = p
  ne_of_notMem : ∀ z, z ∉ A → f z ≠ p
  injOn_compl : InjOn f Aᶜ

lemma IsQuotientCollapse.isClosedMap {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ}
    (h : IsQuotientCollapse f A p) : IsClosedMap f := by
  intro K hK
  refine IsSeqClosed.isClosed fun u w hu htend ↦ ?_
  choose x hxK hfx using hu
  obtain ⟨r, hr⟩ := (isBounded_range_of_tendsto u htend).subset_closedBall 0
  obtain ⟨R, hR⟩ := (h.isBounded_preimage_closedBall r).subset_closedBall 0
  have hxR : ∀ n, x n ∈ closedBall (0 : ℂ) R := fun n ↦
    hR (by change f (x n) ∈ closedBall 0 r; rw [hfx n]; exact hr (mem_range_self n))
  obtain ⟨y, _, φ, hφ, hxy⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hxR
  have hyK : y ∈ K := hK.mem_of_tendsto hxy (Eventually.of_forall fun n ↦ hxK (φ n))
  have hfy : Tendsto (f ∘ x ∘ φ) atTop (𝓝 (f y)) :=
    (h.continuous.tendsto y).comp hxy
  have huφ : Tendsto (f ∘ x ∘ φ) atTop (𝓝 w) := by
    have heq : f ∘ x ∘ φ = u ∘ φ := funext fun n ↦ hfx (φ n)
    rw [heq]
    exact htend.comp hφ.tendsto_atTop
  exact ⟨y, hyK, tendsto_nhds_unique hfy huφ⟩

lemma IsQuotientCollapse.not_isBounded_image {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ}
    (h : IsQuotientCollapse f A p) {S : Set ℂ} (hS : ¬ Bornology.IsBounded S) :
    ¬ Bornology.IsBounded (f '' S) := by
  intro hbd
  obtain ⟨r, hr⟩ := hbd.subset_closedBall 0
  exact hS ((h.isBounded_preimage_closedBall r).subset fun z hz ↦ hr (mem_image_of_mem f hz))

lemma IsQuotientCollapse.disjoint_image_compl {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ}
    (h : IsQuotientCollapse f A p) {S T : Set ℂ} (hS : S ⊆ Aᶜ) (hdisj : Disjoint S T) :
    Disjoint (f '' S) (f '' T) := by
  refine disjoint_left.mpr ?_
  rintro w ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  have hsA : s ∉ A := hS hs
  have htA : t ∉ A := fun htA ↦ h.ne_of_notMem s hsA (hst.symm.trans (h.maps_base t htA))
  have hEq : s = t := h.injOn_compl hsA htA hst.symm
  exact disjoint_left.mp hdisj hs (hEq ▸ ht)

lemma IsQuotientCollapse.isOpen_image_of_subset_compl {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ}
    (h : IsQuotientCollapse f A p) {U : Set ℂ} (hU : IsOpen U) (hUA : U ⊆ Aᶜ) :
    IsOpen (f '' U) := by
  have hcl : IsClosed (f '' Uᶜ) := h.isClosedMap _ hU.isClosed_compl
  have hEq : f '' U = (f '' Uᶜ)ᶜ := by
    refine Subset.antisymm ?_ ?_
    · exact (h.disjoint_image_compl hUA disjoint_compl_right).subset_compl_right
    · intro w hw
      obtain ⟨z, rfl⟩ := h.surjective w
      by_contra hnot
      exact hw (mem_image_of_mem f fun hzU ↦ hnot (mem_image_of_mem f hzU))
  rw [hEq]
  exact hcl.isOpen_compl

/-- A quotient collapse collapsing `A ⊆ filledHull C` maps `jordanOutside C` onto
`jordanOutside (f '' C)` whenever `f '' C` is a Jordan curve. -/
theorem IsQuotientCollapse.image_jordanOutside {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ}
    (h : IsQuotientCollapse f A p) {C : Set ℂ} (hC : IsJordanCurve C)
    (hA : A ⊆ filledHull C) (hfC : IsJordanCurve (f '' C)) :
    f '' jordanOutside C = jordanOutside (f '' C) := by
  have hOA : jordanOutside C ⊆ Aᶜ := fun z hz hzA ↦
    mem_jordanOutside_iff.mp hz (hA hzA)
  have hne : (f '' jordanOutside C).Nonempty := hC.jordanOutside_nonempty.image f
  have hconn : IsPreconnected (f '' jordanOutside C) :=
    hC.isConnected_jordanOutside.isPreconnected.image f h.continuous.continuousOn
  have hdisj : Disjoint (f '' jordanOutside C) (f '' C) :=
    h.disjoint_image_compl hOA (disjoint_self_jordanOutside C).symm
  have hsub : f '' jordanOutside C ⊆ jordanOutside (f '' C) := by
    rcases hfC.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
    · exact absurd (hfC.isBounded_jordanInside.subset hin)
        (h.not_isBounded_image hC.not_isBounded_jordanOutside)
    · exact hout
  have hopen : IsOpen (f '' jordanOutside C) :=
    h.isOpen_image_of_subset_compl hC.isOpen_jordanOutside hOA
  have hcl_sub : closure (f '' jordanOutside C) ⊆ f '' C ∪ f '' jordanOutside C := by
    have hcl_img : IsClosed (f '' (C ∪ jordanOutside C)) := by
      rw [← hC.closure_jordanOutside_eq_union]
      exact h.isClosedMap _ isClosed_closure
    rw [image_union] at hcl_img
    exact hcl_img.closure_subset_iff.mpr subset_union_right
  refine Subset.antisymm hsub ?_
  intro w hw
  by_contra hw_not
  have hU_open : IsOpen (f '' jordanOutside C) := hopen
  have hV_open : IsOpen (closure (f '' jordanOutside C))ᶜ := isClosed_closure.isOpen_compl
  have hcov :
      jordanOutside (f '' C) ⊆ f '' jordanOutside C ∪ (closure (f '' jordanOutside C))ᶜ := by
    intro z hz
    by_cases hzc : z ∈ closure (f '' jordanOutside C)
    · rcases hcl_sub hzc with hzC | hzO
      · exact (disjoint_left.mp (disjoint_self_jordanOutside (f '' C)) hzC hz).elim
      · exact Or.inl hzO
    · exact Or.inr hzc
  have hneU : (jordanOutside (f '' C) ∩ f '' jordanOutside C).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, hsub hz, hz⟩
  have hneV : (jordanOutside (f '' C) ∩ (closure (f '' jordanOutside C))ᶜ).Nonempty := by
    refine ⟨w, hw, fun hwc ↦ ?_⟩
    rcases hcl_sub hwc with hwC | hwO
    · exact disjoint_left.mp (disjoint_self_jordanOutside (f '' C)) hwC hw
    · exact hw_not hwO
  obtain ⟨z, -, hzU, hzV⟩ := hfC.isConnected_jordanOutside.isPreconnected _ _
    hU_open hV_open hcov hneU hneV
  exact hzV (subset_closure hzU)

/-- A quotient collapse collapsing `A ⊆ filledHull C` maps `filledHull C` onto
`filledHull (f '' C)` whenever `f '' C` is a Jordan curve. -/
theorem IsQuotientCollapse.image_filledHull {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ}
    (h : IsQuotientCollapse f A p) {C : Set ℂ} (hC : IsJordanCurve C)
    (hA : A ⊆ filledHull C) (hfC : IsJordanCurve (f '' C)) :
    f '' filledHull C = filledHull (f '' C) := by
  have hout := h.image_jordanOutside hC hA hfC
  have hOA : jordanOutside C ⊆ Aᶜ := fun z hz hzA ↦
    mem_jordanOutside_iff.mp hz (hA hzA)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    by_contra hnot
    have hmem : f z ∈ f '' jordanOutside C := hout.symm ▸ mem_jordanOutside_iff.mpr hnot
    exact disjoint_left.mp
      (h.disjoint_image_compl hOA (jordanOutside_def C ▸ disjoint_compl_left))
      hmem (mem_image_of_mem f hz)
  · intro w hw
    obtain ⟨z, rfl⟩ := h.surjective w
    by_contra hnot
    have hz_out : z ∈ jordanOutside C :=
      mem_jordanOutside_iff.mpr fun hfh ↦ hnot (mem_image_of_mem f hfh)
    have hfw_out : f z ∈ jordanOutside (f '' C) := hout ▸ mem_image_of_mem f hz_out
    exact mem_jordanOutside_iff.mp hfw_out hw

lemma IsQuotientCollapse.injective_path_map_of_subset_compl
    {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ} (h : IsQuotientCollapse f A p)
    {a b : ℂ} {γ : _root_.Path a b} (hγ : Injective γ)
    (hsub : range γ ⊆ Aᶜ) : Injective (γ.map h.continuous) := fun s t hst ↦
  hγ (h.injOn_compl (hsub (mem_range_self s)) (hsub (mem_range_self t)) hst)

lemma IsQuotientCollapse.injective_path_map_of_target_mem {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ}
    (h : IsQuotientCollapse f A p) {a b : ℂ} {γ : _root_.Path a b} (hγ : Injective γ)
    (ha : a ∉ A) (hb : b ∈ A) (hioo : γ '' Ioo (0 : I) 1 ⊆ Aᶜ) :
    Injective (γ.map h.continuous) := by
  have hlt1 : ∀ t : I, t ≠ 1 → γ t ∉ A := fun t ht ↦ by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b :=
        1) t.property with rfl | rfl | ht'
    · simpa [γ.source] using ha
    · exact (ht rfl).elim
    · exact hioo ⟨t, ht', rfl⟩
  intro s t hst
  by_cases hs : s = 1
  · by_cases ht : t = 1
    · exact hs.trans ht.symm
    · exfalso
      have h1 : f (γ s) = p := by rw [hs, γ.target]; exact h.maps_base b hb
      exact h.ne_of_notMem (γ t) (hlt1 t ht) (hst.symm.trans h1)
  · by_cases ht : t = 1
    · exfalso
      have h1 : f (γ t) = p := by rw [ht, γ.target]; exact h.maps_base b hb
      exact h.ne_of_notMem (γ s) (hlt1 s hs) (hst.trans h1)
    · exact hγ (h.injOn_compl (hlt1 s hs) (hlt1 t ht) hst)

lemma IsQuotientCollapse.injective_path_map_of_source_mem {f : ℂ → ℂ} {A : Set ℂ} {p : ℂ}
    (h : IsQuotientCollapse f A p) {a b : ℂ} {γ : _root_.Path a b} (hγ : Injective γ)
    (ha : a ∈ A) (hb : b ∉ A) (hioo : γ '' Ioo (0 : I) 1 ⊆ Aᶜ) :
    Injective (γ.map h.continuous) := by
  have hsymm_ioo : γ.symm '' Ioo (0 : I) 1 ⊆ Aᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht2 : (t : ℝ) < 1 := ht.2
    refine hioo ⟨σ t, ⟨?_, ?_⟩, rfl⟩
    · exact unitInterval.coe_pos.mp (by change (0 : ℝ) < 1 - (t : ℝ); linarith)
    · exact unitInterval.coe_lt_one.mp (by change 1 - (t : ℝ) < 1; linarith)
  have hsymm_inj : Injective γ.symm := hγ.comp unitInterval.symm_bijective.injective
  have hmap_inj := h.injective_path_map_of_target_mem hsymm_inj hb ha hsymm_ioo
  intro s t hst
  have hEq := hmap_inj (a₁ := σ s) (a₂ := σ t)
    (by change f (γ (σ (σ s))) = f (γ (σ (σ t))); simpa using hst)
  exact unitInterval.symm_bijective.injective hEq

end QuotientCollapse

/-! ### 2. Standard Circle Arc and Circle-Arc Normalization -/

section CircleNormalization

/-- The closed standard arc of half-angle `α` centered at `1` on the unit circle. -/
def stdArc (α : ℝ) : Set ℂ :=
  {z ∈ sphere (0 : ℂ) 1 | |Complex.arg z| ≤ α}

/-- The complementary closed arc on the unit circle centered at `-1`. -/
def stdComplArc (α : ℝ) : Set ℂ :=
  {z ∈ sphere (0 : ℂ) 1 | α ≤ |Complex.arg z|}

@[simp]
lemma mem_stdArc_iff {α : ℝ} {z : ℂ} :
    z ∈ stdArc α ↔ ‖z‖ = 1 ∧ |Complex.arg z| ≤ α := by
  change (z ∈ sphere (0 : ℂ) 1 ∧ |Complex.arg z| ≤ α) ↔ _
  rw [mem_sphere_zero_iff_norm]

@[simp]
lemma mem_stdComplArc_iff {α : ℝ} {z : ℂ} :
    z ∈ stdComplArc α ↔ ‖z‖ = 1 ∧ α ≤ |Complex.arg z| := by
  change (z ∈ sphere (0 : ℂ) 1 ∧ α ≤ |Complex.arg z|) ↔ _
  rw [mem_sphere_zero_iff_norm]

lemma isClosed_stdArc {α : ℝ} (hα : α < π) : IsClosed (stdArc α) := by
  refine IsSeqClosed.isClosed fun u z hu htend ↦ ?_
  have hz_norm : ‖z‖ = 1 := by
    have hnorm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖z‖) := htend.norm
    have hconst : (fun n ↦ ‖u n‖) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ (mem_stdArc_iff.mp (hu n)).1
    rw [hconst] at hnorm
    exact tendsto_nhds_unique hnorm tendsto_const_nhds
  have hz_ne_neg1 : z ≠ -1 := by
    rintro rfl
    have hre : Tendsto (fun n ↦ (u n).re) atTop (𝓝 (-1 : ℝ)) :=
      (Complex.continuous_re.tendsto (-1)).comp htend
    have hle : ∀ n, Real.cos α ≤ (u n).re := fun n ↦ by
      have h1 := mem_stdArc_iff.mp (hu n)
      have hu_ne : u n ≠ 0 := by intro h0; simp [h0] at h1
      have hcos := Complex.cos_arg hu_ne
      rw [h1.1, div_one] at hcos
      rw [← hcos, ← Real.cos_abs (Complex.arg (u n))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hα.le h1.2
    have hlim : Real.cos α ≤ -1 := ge_of_tendsto hre (Eventually.of_forall hle)
    have hgt : -1 < Real.cos α := by
      have : Real.cos π < Real.cos α :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [abs_nonneg (Complex.arg (u 0)),
          (mem_stdArc_iff.mp (hu 0)).2]) le_rfl hα
      simpa [Real.cos_pi] using this
    linarith
  have hz_slit : z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : z.im = 0
    · left
      have hsq : z.re ^ 2 = 1 := by
        have h := Complex.re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hz_norm)
        rw [him] at h; linarith
      rcases sq_eq_one_iff.mp hsq with hre1 | hren1
      · linarith
      · exact (hz_ne_neg1 (Complex.ext (by simpa using hren1) (by simpa using him))).elim
    · exact Or.inr him
  have harg : Tendsto (fun n ↦ |Complex.arg (u n)|) atTop (𝓝 |Complex.arg z|) :=
    ((Complex.continuousAt_arg hz_slit).tendsto.comp htend).abs
  exact mem_stdArc_iff.mpr ⟨hz_norm, le_of_tendsto harg
    (Eventually.of_forall fun n ↦ (mem_stdArc_iff.mp (hu n)).2)⟩

/-- Piecewise-linear angle map on `[-π, π]` fixing `±π` and sending `a ↦ c`, `b ↦ d`. -/
private noncomputable def angleStretch (a b c d θ : ℝ) : ℝ :=
  if θ ≤ a then -π + (c + π) / (a + π) * (θ + π)
  else if θ ≤ b then c + (d - c) / (b - a) * (θ - a)
  else d + (π - d) / (π - b) * (θ - b)

private lemma continuous_angleStretch {a b c d : ℝ} (ha : -π < a) (hab : a < b) (hb : b < π) :
    Continuous (angleStretch a b c d) := by
  unfold angleStretch
  refine Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun θ hθ ↦ ?_)
    continuous_id continuous_const fun θ hθ ↦ ?_
  · rw [hθ]
    have hba : b - a ≠ 0 := by linarith
    field_simp
    ring
  · rw [hθ]
    simp only [hab.le, ↓reduceIte]
    have hap : a + π ≠ 0 := by linarith
    field_simp
    ring

private lemma angleStretch_neg_pi {a b c d : ℝ} (ha : -π < a) :
    angleStretch a b c d (-π) = -π := by
  simp [angleStretch, ha.le]

private lemma angleStretch_a {a b c d : ℝ} (ha : -π < a) :
    angleStretch a b c d a = c := by
  unfold angleStretch
  simp only [le_refl, ↓reduceIte]
  have hap : a + π ≠ 0 := by linarith
  field_simp
  ring

private lemma angleStretch_b {a b c d : ℝ} (hab : a < b) :
    angleStretch a b c d b = d := by
  unfold angleStretch
  simp only [not_le.mpr hab, le_refl, ↓reduceIte]
  have hba : b - a ≠ 0 := by linarith
  field_simp
  ring

private lemma angleStretch_pi {a b c d : ℝ} (hab : a < b) (hb : b < π) :
    angleStretch a b c d π = π := by
  unfold angleStretch
  simp only [not_le.mpr (hab.trans hb), not_le.mpr hb, ↓reduceIte]
  have hpb : π - b ≠ 0 := by linarith
  field_simp
  ring

private lemma angleStretch_gaps {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π)
    (hc : -π < c) (hcd : c < d) (hd : d < π) :
    0 < a + π ∧ 0 < b - a ∧ 0 < π - b ∧ 0 < c + π ∧ 0 < d - c ∧ 0 < π - d :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma angleStretch_left_inverse {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π)
    (hc : -π < c) (hcd : c < d) (hd : d < π) (θ : ℝ) :
    angleStretch c d a b (angleStretch a b c d θ) = θ := by
  obtain ⟨hap, hba, hpb, hcp, hdc, hpd⟩ := angleStretch_gaps ha hab hb hc hcd hd
  unfold angleStretch
  by_cases h1 : θ ≤ a
  · simp only [h1, ↓reduceIte]
    have hle : -π + (c + π) / (a + π) * (θ + π) ≤ c := by
      have : (c + π) / (a + π) * (θ + π) ≤ (c + π) / (a + π) * (a + π) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hcp.le hap.le)
      rw [div_mul_cancel₀ _ hap.ne'] at this
      linarith
    simp only [hle, ↓reduceIte]
    field_simp [hap.ne', hcp.ne']
    ring
  · push Not at h1
    simp only [not_le.mpr h1, ↓reduceIte]
    by_cases h2 : θ ≤ b
    · simp only [h2, ↓reduceIte]
      have hgt : c < c + (d - c) / (b - a) * (θ - a) := by
        have : 0 < (d - c) / (b - a) * (θ - a) := mul_pos (div_pos hdc hba) (by linarith)
        linarith
      have hle : c + (d - c) / (b - a) * (θ - a) ≤ d := by
        have : (d - c) / (b - a) * (θ - a) ≤ (d - c) / (b - a) * (b - a) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hdc.le hba.le)
        rw [div_mul_cancel₀ _ hba.ne'] at this
        linarith
      simp only [not_le.mpr hgt, hle, ↓reduceIte]
      field_simp [hba.ne', hdc.ne']
      ring
    · push Not at h2
      simp only [not_le.mpr h2, ↓reduceIte]
      have hgt : d < d + (π - d) / (π - b) * (θ - b) := by
        have : 0 < (π - d) / (π - b) * (θ - b) := mul_pos (div_pos hpd hpb) (by linarith)
        linarith
      simp only [not_le.mpr (hcd.trans hgt), not_le.mpr hgt, ↓reduceIte]
      field_simp [hpb.ne', hpd.ne']
      ring

private lemma angleStretch_mem_Ioc {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π)
    (hc : -π < c) (hcd : c < d) (hd : d < π) {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) :
    angleStretch a b c d θ ∈ Ioc (-π) π := by
  obtain ⟨hap, hba, hpb, hcp, hdc, hpd⟩ := angleStretch_gaps ha hab hb hc hcd hd
  unfold angleStretch
  by_cases h1 : θ ≤ a
  · simp only [h1, ↓reduceIte]
    constructor
    · have : 0 < (c + π) / (a + π) * (θ + π) := mul_pos (div_pos hcp hap) (by linarith [hθ.1])
      linarith
    · have : (c + π) / (a + π) * (θ + π) ≤ (c + π) / (a + π) * (a + π) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hcp.le hap.le)
      rw [div_mul_cancel₀ _ hap.ne'] at this
      linarith
  · push Not at h1
    simp only [not_le.mpr h1, ↓reduceIte]
    by_cases h2 : θ ≤ b
    · simp only [h2, ↓reduceIte]
      constructor
      · have : 0 < (d - c) / (b - a) * (θ - a) := mul_pos (div_pos hdc hba) (by linarith)
        linarith
      · have : (d - c) / (b - a) * (θ - a) ≤ (d - c) / (b - a) * (b - a) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hdc.le hba.le)
        rw [div_mul_cancel₀ _ hba.ne'] at this
        linarith
    · push Not at h2
      simp only [not_le.mpr h2, ↓reduceIte]
      constructor
      · have : 0 < (π - d) / (π - b) * (θ - b) := mul_pos (div_pos hpd hpb) (by linarith)
        linarith
      · have : (π - d) / (π - b) * (θ - b) ≤ (π - d) / (π - b) * (π - b) :=
          mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (div_nonneg hpd.le hpb.le)
        rw [div_mul_cancel₀ _ hpb.ne'] at this
        linarith

private lemma angleStretch_mem_Icc_iff {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π)
    (hc : -π < c) (hcd : c < d) (hd : d < π) {θ : ℝ} :
    angleStretch a b c d θ ∈ Icc c d ↔ θ ∈ Icc a b := by
  obtain ⟨hap, hba, hpb, hcp, hdc, hpd⟩ := angleStretch_gaps ha hab hb hc hcd hd
  constructor
  · intro h
    by_contra hnot
    rw [mem_Icc, not_and_or] at hnot
    push Not at hnot
    rcases hnot with hlt | hgt
    · unfold angleStretch at h
      simp only [hlt.le, ↓reduceIte] at h
      have : (c + π) / (a + π) * (θ + π) < (c + π) / (a + π) * (a + π) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hcp hap)
      rw [div_mul_cancel₀ _ hap.ne'] at this
      linarith [h.1]
    · unfold angleStretch at h
      simp only [not_le.mpr (hab.trans hgt), not_le.mpr hgt, ↓reduceIte] at h
      have : 0 < (π - d) / (π - b) * (θ - b) := mul_pos (div_pos hpd hpb) (by linarith)
      linarith [h.2]
  · intro h
    unfold angleStretch
    by_cases h1 : θ = a
    · subst h1
      simp only [le_refl, ↓reduceIte]
      rw [div_mul_cancel₀ _ hap.ne']
      exact ⟨by linarith, by linarith⟩
    · have hgt : a < θ := lt_of_le_of_ne h.1 (Ne.symm h1)
      simp only [not_le.mpr hgt, h.2, ↓reduceIte]
      have hge0 : 0 ≤ (d - c) / (b - a) * (θ - a) :=
        mul_nonneg (div_nonneg hdc.le hba.le) (by linarith)
      have hle : (d - c) / (b - a) * (θ - a) ≤ (d - c) / (b - a) * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [h.2]) (div_nonneg hdc.le hba.le)
      rw [div_mul_cancel₀ _ hba.ne'] at hle
      exact ⟨by linarith, by linarith⟩

private noncomputable def circleStretchFun (a b c d : ℝ) (u : Circle) : Circle :=
  Circle.exp (angleStretch a b c d (Complex.arg u))

private lemma continuous_circleStretchFun {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π) :
    Continuous (circleStretchFun a b c d) := by
  let q : Icc (-π) π → Circle := fun θ ↦ Circle.exp θ
  have hq_cont : Continuous q := Circle.exp.continuous.comp continuous_subtypeVal
  have hq_surj : Surjective q := fun u ↦
    ⟨⟨Complex.arg u, (Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩, Circle.exp_arg u⟩
  have hq_quot : Topology.IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  rw [hq_quot.continuous_iff]
  have hcomp : circleStretchFun a b c d ∘ q = fun θ : Icc (-π) π ↦
      Circle.exp (angleStretch a b c d θ) := by
    funext ⟨θ, hθ⟩
    simp only [Function.comp_apply, q, circleStretchFun]
    rcases eq_or_lt_of_le hθ.1 with rfl | hgt
    · have hexp : Circle.exp (-π) = -1 := by
        apply Subtype.ext; simp [Circle.coe_exp]
      have hcoe : ((-1 : Circle) : ℂ) = -1 := rfl
      rw [hexp, hcoe, Complex.arg_neg_one, angleStretch_pi hab hb,
        angleStretch_neg_pi ha]
      apply Subtype.ext
      simp [Circle.coe_exp]
    · rw [Circle.arg_exp hgt hθ.2]
  rw [hcomp]
  exact Circle.exp.continuous.comp ((continuous_angleStretch ha hab hb).comp continuous_subtypeVal)

private noncomputable def circleStretchHomeomorph {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π)
    (hc : -π < c) (hcd : c < d) (hd : d < π) : Circle ≃ₜ Circle where
  toFun := circleStretchFun a b c d
  invFun := circleStretchFun c d a b
  left_inv u := by
    simp only [circleStretchFun]
    have hmem := angleStretch_mem_Ioc ha hab hb hc hcd hd
      ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
    rw [Circle.arg_exp hmem.1 hmem.2, angleStretch_left_inverse ha hab hb hc hcd hd,
      Circle.exp_arg]
  right_inv u := by
    simp only [circleStretchFun]
    have hmem := angleStretch_mem_Ioc hc hcd hd ha hab hb
      ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
    rw [Circle.arg_exp hmem.1 hmem.2, angleStretch_left_inverse hc hcd hd ha hab hb,
      Circle.exp_arg]
  continuous_toFun := continuous_circleStretchFun ha hab hb
  continuous_invFun := continuous_circleStretchFun hc hcd hd

private noncomputable def planeAngleStretch {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π)
    (hc : -π < c) (hcd : c < d) (hd : d < π) : ℂ ≃ₜ ℂ :=
  ((Circle.homeomorphSphere.symm.trans (circleStretchHomeomorph ha hab hb hc hcd hd)).trans
    Circle.homeomorphSphere).sphereCone

private lemma planeAngleStretch_apply_sphere {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π)
    (hc : -π < c) (hcd : c < d) (hd : d < π) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    planeAngleStretch ha hab hb hc hcd hd z =
      Complex.exp ((angleStretch a b c d (Complex.arg z) : ℂ) * Complex.I) := by
  unfold planeAngleStretch
  have h1 := Homeomorph.sphereCone_apply_coe
    ((Circle.homeomorphSphere.symm.trans (circleStretchHomeomorph ha hab hb hc hcd hd)).trans
      Circle.homeomorphSphere) ⟨z, hz⟩
  simpa [Circle.coe_homeomorphSphere_apply, Circle.coe_homeomorphSphere_symm_apply,
    circleStretchHomeomorph, circleStretchFun, Circle.coe_exp] using h1

private lemma norm_planeAngleStretch {a b c d : ℝ}
    (ha : -π < a) (hab : a < b) (hb : b < π)
    (hc : -π < c) (hcd : c < d) (hd : d < π) (z : ℂ) :
    ‖planeAngleStretch ha hab hb hc hcd hd z‖ = ‖z‖ :=
  Homeomorph.norm_sphereCone_apply _ z

private lemma exp_arg_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

private lemma arg_exp_of_mem_Ioc {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  simpa [Circle.coe_exp] using Circle.arg_exp h1 h2

private lemma mem_slitPlane_of_sphere_ne_neg_one {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (hne : z ≠ -1) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hsq := Complex.re_sq_add_im_sq_of_mem_sphere hz
    rw [him] at hsq
    rcases sq_eq_one_iff.mp (by linarith : z.re ^ 2 = 1) with h1 | hm1
    · linarith
    · exact (hne (Complex.ext (by simpa using hm1) (by simpa using him))).elim
  · exact Or.inr him

private lemma arg_lt_pi_of_sphere_ne_neg_one {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (hne : z ≠ -1) : Complex.arg z < π := by
  refine lt_of_le_of_ne (Complex.arg_le_pi z) fun hEq ↦ hne ?_
  rw [← exp_arg_of_norm_one (mem_sphere_zero_iff_norm.mp hz), hEq, Complex.exp_pi_mul_I]

/-- **Circle-Arc Normalization Theorem**: for any Jordan curve `C`, injective subarc `γ : Path x y`
contained in `C`, point `p ∈ C \ range γ`, and `0 < α < π`, there is a plane homeomorphism
`e : ℂ ≃ₜ ℂ` mapping `C` onto `sphere 0 1`, `filledHull C` onto `closedBall 0 1`,
`range γ` onto `stdArc α`, `x` to `exp (-α I)`, `y` to `exp (α I)`, and `p` to `-1`. -/
theorem exists_planeHomeomorph_arc_eq_std {C : Set ℂ} (hC : IsJordanCurve C)
    {x y : ℂ} {γ : _root_.Path x y} (hγ_inj : Injective γ)
    (hγ_sub : range γ ⊆ C) {p : ℂ} (hpC : p ∈ C) (hpγ : p ∉ range γ)
    {α : ℝ} (hα0 : 0 < α) (hαπ : α < π) :
    ∃ e : ℂ ≃ₜ ℂ,
      e '' C = sphere 0 1 ∧
      e '' filledHull C = closedBall 0 1 ∧
      e '' range γ = stdArc α ∧
      e x = Complex.exp (-(α : ℂ) * Complex.I) ∧
      e y = Complex.exp ((α : ℂ) * Complex.I) ∧
      e p = -1 := by
  obtain ⟨e₀, he₀_sph, -, he₀_ball⟩ := hC.exists_homeomorph_image_sphere
  let f₀ : ℂ ≃ₜ ℂ := e₀.symm
  have hf₀_sph : f₀ '' C = sphere 0 1 := by
    rw [← he₀_sph]; exact e₀.symm_image_image _
  have hf₀_ball : f₀ '' filledHull C = closedBall 0 1 := by
    rw [← he₀_ball]; exact e₀.symm_image_image _
  have hfp_sph : f₀ p ∈ sphere (0 : ℂ) 1 := hf₀_sph ▸ mem_image_of_mem f₀ hpC
  have hfp_norm : ‖f₀ p‖ = 1 := mem_sphere_zero_iff_norm.mp hfp_sph
  have hfp_ne : f₀ p ≠ 0 := by intro h0; simp [h0] at hfp_norm
  let u₀ : ℂ := -(f₀ p)⁻¹
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, hfp_norm]
  have hu₀_ne : u₀ ≠ 0 := by intro h0; simp [h0] at hu₀_norm
  let rot : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ u₀ hu₀_ne
  have hrot_norm : ∀ z : ℂ, ‖rot z‖ = ‖z‖ := fun z ↦ by
    change ‖u₀ * z‖ = ‖z‖; rw [norm_mul, hu₀_norm, one_mul]
  let f₁ : ℂ ≃ₜ ℂ := f₀.trans rot
  have hf₁_sph : f₁ '' C = sphere 0 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖rot (f₀ z)‖ = 1
      rw [hrot_norm]
      exact mem_sphere_zero_iff_norm.mp (hf₀_sph ▸ mem_image_of_mem f₀ hz)
    · intro hw
      have hpre : rot.symm w ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have := hrot_norm (rot.symm w)
        rw [rot.apply_symm_apply] at this
        rw [← this]
        exact mem_sphere_zero_iff_norm.mp hw
      rw [← hf₀_sph] at hpre
      obtain ⟨z, hz, hfz⟩ := hpre
      exact ⟨z, hz, by change rot (f₀ z) = w; rw [hfz, rot.apply_symm_apply]⟩
  have hf₁_ball : f₁ '' filledHull C = closedBall 0 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff]
      change ‖rot (f₀ z)‖ ≤ 1
      rw [hrot_norm]
      exact mem_closedBall_zero_iff.mp (hf₀_ball ▸ mem_image_of_mem f₀ hz)
    · intro hw
      have hpre : rot.symm w ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        have := hrot_norm (rot.symm w)
        rw [rot.apply_symm_apply] at this
        rw [← this]
        exact mem_closedBall_zero_iff.mp hw
      rw [← hf₀_ball] at hpre
      obtain ⟨z, hz, hfz⟩ := hpre
      exact ⟨z, hz, by change rot (f₀ z) = w; rw [hfz, rot.apply_symm_apply]⟩
  have hf₁_p : f₁ p = -1 := by
    change (-(f₀ p)⁻¹) * (f₀ p) = -1
    rw [neg_mul, inv_mul_cancel₀ hfp_ne]
  have hγ_slit : ∀ t : I, f₁ (γ t) ∈ Complex.slitPlane := fun t ↦ by
    have hmem : f₁ (γ t) ∈ sphere (0 : ℂ) 1 :=
      hf₁_sph ▸ mem_image_of_mem f₁ (hγ_sub (mem_range_self t))
    have hne : f₁ (γ t) ≠ -1 := fun hEq ↦
      hpγ ⟨t, f₁.injective (hEq.trans hf₁_p.symm)⟩
    exact mem_slitPlane_of_sphere_ne_neg_one hmem hne
  let φ : I → ℝ := fun t ↦ Complex.arg (f₁ (γ t))
  have hφ_cont : Continuous φ :=
    Complex.continuousOn_arg.comp_continuous (f₁.continuous.comp γ.continuous) hγ_slit
  have hφ_inj : Injective φ := fun s t hst ↦ by
    have hs_norm : ‖f₁ (γ s)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hf₁_sph ▸ mem_image_of_mem f₁ (hγ_sub (mem_range_self s)))
    have ht_norm : ‖f₁ (γ t)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hf₁_sph ▸ mem_image_of_mem f₁ (hγ_sub (mem_range_self t)))
    have hEq : f₁ (γ s) = f₁ (γ t) := by
      rw [← exp_arg_of_norm_one hs_norm, ← exp_arg_of_norm_one ht_norm]
      exact congrArg (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) hst
    exact hγ_inj (f₁.injective hEq)
  have hmono_or_anti : StrictMono φ ∨ StrictAnti φ :=
    Continuous.strictMono_of_inj_boundedOrder' hφ_cont hφ_inj
  -- Optionally conjugate so that `arg ∘ f₂ ∘ γ` is strictly increasing.
  have hex_inc : ∃ f₂ : ℂ ≃ₜ ℂ,
      f₂ '' C = sphere 0 1 ∧
      f₂ '' filledHull C = closedBall 0 1 ∧
      f₂ p = -1 ∧
      StrictMono (fun t : I ↦ Complex.arg (f₂ (γ t))) := by
    rcases hmono_or_anti with hmono | hanti
    · exact ⟨f₁, hf₁_sph, hf₁_ball, hf₁_p, hmono⟩
    · let conjH : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
      refine ⟨f₁.trans conjH, ?_, ?_, ?_, ?_⟩
      · ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [mem_sphere_zero_iff_norm]
          change ‖starRingEnd ℂ (f₁ z)‖ = 1
          rw [Complex.norm_conj]
          exact mem_sphere_zero_iff_norm.mp (hf₁_sph ▸ mem_image_of_mem f₁ hz)
        · intro hw
          have hpre : starRingEnd ℂ w ∈ sphere (0 : ℂ) 1 := by
            rw [mem_sphere_zero_iff_norm, Complex.norm_conj]
            exact mem_sphere_zero_iff_norm.mp hw
          rw [← hf₁_sph] at hpre
          obtain ⟨z, hz, hfz⟩ := hpre
          exact ⟨z, hz, by change starRingEnd ℂ (f₁ z) = w; rw [hfz, Complex.conj_conj]⟩
      · ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [mem_closedBall_zero_iff]
          change ‖starRingEnd ℂ (f₁ z)‖ ≤ 1
          rw [Complex.norm_conj]
          exact mem_closedBall_zero_iff.mp (hf₁_ball ▸ mem_image_of_mem f₁ hz)
        · intro hw
          have hpre : starRingEnd ℂ w ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall_zero_iff, Complex.norm_conj]
            exact mem_closedBall_zero_iff.mp hw
          rw [← hf₁_ball] at hpre
          obtain ⟨z, hz, hfz⟩ := hpre
          exact ⟨z, hz, by change starRingEnd ℂ (f₁ z) = w; rw [hfz, Complex.conj_conj]⟩
      · change starRingEnd ℂ (f₁ p) = -1
        rw [hf₁_p, map_neg, map_one]
      · intro s t hst
        have hlt_s : Complex.arg (f₁ (γ s)) < π :=
          arg_lt_pi_of_sphere_ne_neg_one
            (hf₁_sph ▸ mem_image_of_mem f₁ (hγ_sub (mem_range_self s)))
            (fun hEq ↦ hpγ ⟨s, f₁.injective (hEq.trans hf₁_p.symm)⟩)
        have hlt_t : Complex.arg (f₁ (γ t)) < π :=
          arg_lt_pi_of_sphere_ne_neg_one
            (hf₁_sph ▸ mem_image_of_mem f₁ (hγ_sub (mem_range_self t)))
            (fun hEq ↦ hpγ ⟨t, f₁.injective (hEq.trans hf₁_p.symm)⟩)
        change Complex.arg (starRingEnd ℂ (f₁ (γ s))) <
          Complex.arg (starRingEnd ℂ (f₁ (γ t)))
        rw [Complex.arg_conj, Complex.arg_conj]
        simp only [hlt_s.ne, hlt_t.ne, ↓reduceIte]
        exact neg_lt_neg (hanti hst)
  obtain ⟨f₂, hf₂_sph, hf₂_ball, hf₂_p, hψ_mono⟩ := hex_inc
  let ψ : I → ℝ := fun t ↦ Complex.arg (f₂ (γ t))
  have hψ_cont : Continuous ψ := by
    have hγ₂_slit : ∀ t : I, f₂ (γ t) ∈ Complex.slitPlane := fun t ↦
      mem_slitPlane_of_sphere_ne_neg_one
        (hf₂_sph ▸ mem_image_of_mem f₂ (hγ_sub (mem_range_self t)))
        (fun hEq ↦ hpγ ⟨t, f₂.injective (hEq.trans hf₂_p.symm)⟩)
    exact Complex.continuousOn_arg.comp_continuous (f₂.continuous.comp γ.continuous) hγ₂_slit
  let a : ℝ := ψ 0
  let b : ℝ := ψ 1
  have ha_gt : -π < a := Complex.neg_pi_lt_arg _
  have hab : a < b := hψ_mono (by norm_num : (0 : I) < 1)
  have hb_lt : b < π :=
    arg_lt_pi_of_sphere_ne_neg_one
      (hf₂_sph ▸ mem_image_of_mem f₂ (hγ_sub (mem_range_self 1)))
      (fun hEq ↦ hpγ ⟨1, f₂.injective (hEq.trans hf₂_p.symm)⟩)
  have hψ_range : range ψ = Icc a b := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨hψ_mono.monotone t.property.1, hψ_mono.monotone t.property.2⟩
    · intro θ hθ
      have hmem := intermediate_value_Icc (a := (0 : I)) (b := 1)
        (by norm_num) hψ_cont.continuousOn hθ
      obtain ⟨t, -, rfl⟩ := hmem
      exact mem_range_self t
  have hγ₂_eq : f₂ '' range γ = {z ∈ sphere (0 : ℂ) 1 | Complex.arg z ∈ Icc a b} := by
    ext z
    constructor
    · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
      exact ⟨hf₂_sph ▸ mem_image_of_mem f₂ (hγ_sub (mem_range_self t)),
        hψ_range ▸ mem_range_self t⟩
    · rintro ⟨hz_sph, hz_arg⟩
      rw [← hψ_range] at hz_arg
      obtain ⟨t, ht⟩ := hz_arg
      have ht_sph : f₂ (γ t) ∈ sphere (0 : ℂ) 1 :=
        hf₂_sph ▸ mem_image_of_mem f₂ (hγ_sub (mem_range_self t))
      have hEq : f₂ (γ t) = z := by
        rw [← exp_arg_of_norm_one (mem_sphere_zero_iff_norm.mp ht_sph),
          ← exp_arg_of_norm_one (mem_sphere_zero_iff_norm.mp hz_sph)]
        exact congrArg (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) ht
      exact ⟨γ t, mem_range_self t, hEq⟩
  have hc : -π < -α := neg_lt_neg hαπ
  have hcd : -α < α := by linarith
  let st : ℂ ≃ₜ ℂ := planeAngleStretch ha_gt hab hb_lt hc hcd hαπ
  let e : ℂ ≃ₜ ℂ := f₂.trans st
  have hst_norm : ∀ z : ℂ, ‖st z‖ = ‖z‖ :=
    norm_planeAngleStretch ha_gt hab hb_lt hc hcd hαπ
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖st (f₂ z)‖ = 1
      rw [hst_norm]
      exact mem_sphere_zero_iff_norm.mp (hf₂_sph ▸ mem_image_of_mem f₂ hz)
    · intro hw
      have hpre : st.symm w ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have := hst_norm (st.symm w)
        rw [st.apply_symm_apply] at this
        rw [← this]
        exact mem_sphere_zero_iff_norm.mp hw
      rw [← hf₂_sph] at hpre
      obtain ⟨z, hz, hfz⟩ := hpre
      exact ⟨z, hz, by change st (f₂ z) = w; rw [hfz, st.apply_symm_apply]⟩
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff]
      change ‖st (f₂ z)‖ ≤ 1
      rw [hst_norm]
      exact mem_closedBall_zero_iff.mp (hf₂_ball ▸ mem_image_of_mem f₂ hz)
    · intro hw
      have hpre : st.symm w ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        have := hst_norm (st.symm w)
        rw [st.apply_symm_apply] at this
        rw [← this]
        exact mem_closedBall_zero_iff.mp hw
      rw [← hf₂_ball] at hpre
      obtain ⟨z, hz, hfz⟩ := hpre
      exact ⟨z, hz, by change st (f₂ z) = w; rw [hfz, st.apply_symm_apply]⟩
  · have himg : e '' range γ = st '' (f₂ '' range γ) := by
      rw [← image_comp]; rfl
    rw [himg, hγ₂_eq]
    ext w
    rw [mem_stdArc_iff]
    constructor
    · rintro ⟨z, ⟨hz_sph, hz_arg⟩, rfl⟩
      have hstz := planeAngleStretch_apply_sphere ha_gt hab hb_lt hc hcd hαπ hz_sph
      have hmem := angleStretch_mem_Ioc ha_gt hab hb_lt hc hcd hαπ
        ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
      have hIcc := (angleStretch_mem_Icc_iff ha_gt hab hb_lt hc hcd hαπ).mpr hz_arg
      refine ⟨by rw [hst_norm]; exact mem_sphere_zero_iff_norm.mp hz_sph, ?_⟩
      change |Complex.arg (planeAngleStretch ha_gt hab hb_lt hc hcd hαπ z)| ≤ α
      rw [hstz, arg_exp_of_mem_Ioc hmem.1 hmem.2]
      exact abs_le.mpr hIcc
    · rintro ⟨hw_norm, hw_arg⟩
      let z := st.symm w
      have hz_sph : z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have := hst_norm z
        rw [st.apply_symm_apply] at this
        linarith
      have hstz := planeAngleStretch_apply_sphere ha_gt hab hb_lt hc hcd hαπ hz_sph
      have hmem := angleStretch_mem_Ioc ha_gt hab hb_lt hc hcd hαπ
        ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
      have hw_eq : w = Complex.exp
          ((angleStretch a b (-α) α (Complex.arg z) : ℂ) * Complex.I) := by
        have h1 : st z = w := st.apply_symm_apply w
        exact h1.symm.trans hstz
      have harg_eq : Complex.arg w = angleStretch a b (-α) α (Complex.arg z) := by
        rw [hw_eq, arg_exp_of_mem_Ioc hmem.1 hmem.2]
      have hz_Icc : Complex.arg z ∈ Icc a b :=
        (angleStretch_mem_Icc_iff ha_gt hab hb_lt hc hcd hαπ).mp
          (by rw [← harg_eq]; exact abs_le.mp hw_arg)
      exact ⟨z, ⟨hz_sph, hz_Icc⟩, st.apply_symm_apply w⟩
  · change st (f₂ x) = Complex.exp (-(α : ℂ) * Complex.I)
    have hx_sph : f₂ x ∈ sphere (0 : ℂ) 1 :=
      hf₂_sph ▸ mem_image_of_mem f₂ (hγ_sub γ.source_mem_range)
    have harg_x : Complex.arg (f₂ x) = a := by
      change Complex.arg (f₂ x) = Complex.arg (f₂ (γ 0))
      rw [γ.source]
    have hst_x : st (f₂ x) =
        Complex.exp ((angleStretch a b (-α) α (Complex.arg (f₂ x)) : ℂ) * Complex.I) :=
      planeAngleStretch_apply_sphere ha_gt hab hb_lt hc hcd hαπ hx_sph
    rw [hst_x, harg_x, angleStretch_a ha_gt]
    simp
  · change st (f₂ y) = Complex.exp ((α : ℂ) * Complex.I)
    have hy_sph : f₂ y ∈ sphere (0 : ℂ) 1 :=
      hf₂_sph ▸ mem_image_of_mem f₂ (hγ_sub γ.target_mem_range)
    have harg_y : Complex.arg (f₂ y) = b := by
      change Complex.arg (f₂ y) = Complex.arg (f₂ (γ 1))
      rw [γ.target]
    have hst_y : st (f₂ y) =
        Complex.exp ((angleStretch a b (-α) α (Complex.arg (f₂ y)) : ℂ) * Complex.I) :=
      planeAngleStretch_apply_sphere ha_gt hab hb_lt hc hcd hαπ hy_sph
    rw [hst_y, harg_y, angleStretch_b hab]
  · change st (f₂ p) = -1
    rw [hf₂_p]
    have hneg1 : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hst_p : st (-1) =
        Complex.exp ((angleStretch a b (-α) α (Complex.arg (-1)) : ℂ) * Complex.I) :=
      planeAngleStretch_apply_sphere ha_gt hab hb_lt hc hcd hαπ hneg1
    rw [hst_p, Complex.arg_neg_one, angleStretch_pi hab hb_lt, Complex.exp_pi_mul_I]

end CircleNormalization

/-! ### 3. Closed-Disk Collapse (`diskCollapse`) -/

section DiskCollapse

/-- Radial map collapsing the closed unit disk `closedBall 0 1` to `0` and acting as a
homeomorphism on its complement. -/
noncomputable def diskCollapse (z : ℂ) : ℂ :=
  ((max (‖z‖ - 1) 0) / max ‖z‖ 1 : ℝ) • z

@[simp]
lemma diskCollapse_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : diskCollapse z = 0 := by
  unfold diskCollapse
  rw [max_eq_right (by linarith : ‖z‖ - 1 ≤ 0), zero_div, zero_smul]

lemma diskCollapse_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) :
    diskCollapse z = ((‖z‖ - 1) / ‖z‖ : ℝ) • z := by
  unfold diskCollapse
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ‖z‖ - 1), max_eq_left hz.le]

lemma norm_diskCollapse (z : ℂ) : ‖diskCollapse z‖ = max (‖z‖ - 1) 0 := by
  by_cases h : ‖z‖ ≤ 1
  · rw [diskCollapse_of_norm_le_one h, norm_zero, max_eq_right (by linarith)]
  · push Not at h
    rw [diskCollapse_of_one_lt_norm h, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_mul_cancel₀ _ (by linarith), max_eq_left (by linarith)]

theorem isQuotientCollapse_diskCollapse :
    IsQuotientCollapse diskCollapse (closedBall 0 1) 0 where
  continuous := by
    unfold diskCollapse
    have hnum : Continuous (fun z : ℂ ↦ max (‖z‖ - 1) 0) := by fun_prop
    have hden : Continuous (fun z : ℂ ↦ max ‖z‖ 1) := by fun_prop
    refine Continuous.smul (hnum.div hden fun z ↦ ?_) continuous_id
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right ‖z‖ 1))
  surjective := fun w ↦ by
    by_cases hw : w = 0
    · exact ⟨0, by simp [hw]⟩
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let z : ℂ := ((‖w‖ + 1) / ‖w‖ : ℝ) • w
      have hzn : ‖z‖ = ‖w‖ + 1 := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hwn.le),
          div_mul_cancel₀ _ hwn.ne']
      refine ⟨z, ?_⟩
      rw [diskCollapse_of_one_lt_norm (by linarith), hzn, smul_smul]
      have hmul : (‖w‖ + 1 - 1) / (‖w‖ + 1) * ((‖w‖ + 1) / ‖w‖) = 1 := by
        field_simp [hwn.ne', (by linarith : ‖w‖ + 1 ≠ 0)]
        ring
      rw [hmul, one_smul]
  isBounded_preimage_closedBall := fun r ↦ by
    refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max r 0 + 1) |>.subset fun z hz ↦ ?_
    rw [mem_preimage, mem_closedBall_zero_iff, norm_diskCollapse] at hz
    rw [mem_closedBall_zero_iff]
    linarith [le_max_left (‖z‖ - 1) 0, le_max_left r 0]
  isClosed_base := isClosed_closedBall
  maps_base := fun z hz ↦ diskCollapse_of_norm_le_one (mem_closedBall_zero_iff.mp hz)
  ne_of_notMem := fun z hz h0 ↦ by
    have hgt : 1 < ‖z‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hz)
    have hn := norm_diskCollapse z
    rw [h0, norm_zero, max_eq_left (by linarith)] at hn
    linarith
  injOn_compl := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have h1 : 1 < ‖z₁‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hz₁)
    have h2 : 1 < ‖z₂‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hz₂)
    have hn : ‖z₁‖ = ‖z₂‖ := by
      have hn1 := norm_diskCollapse z₁
      have hn2 := norm_diskCollapse z₂
      rw [hEq, hn2, max_eq_left (by linarith), max_eq_left (by linarith)] at hn1
      linarith
    rw [diskCollapse_of_one_lt_norm h1, diskCollapse_of_one_lt_norm h2, hn] at hEq
    have hc : ((‖z₂‖ - 1) / ‖z₂‖ : ℝ) ≠ 0 := div_ne_zero (by linarith) (by linarith)
    exact smul_right_injective ℂ hc hEq

end DiskCollapse

end ChenYuPlanar
