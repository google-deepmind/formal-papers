module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace

import PaperLib.Topology.Circle.Classification
import PaperLib.Topology.Manifold.OneManifold.ArcGluing
import PaperLib.Topology.Manifold.OneManifold.Basic
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification of Noncompact Connected Boundaryless One-Manifolds

Under standard Lean axioms, this module classifies noncompact connected boundaryless
one-dimensional topological manifolds:

1. **Order-connected open subsets of `ℝ` and open-interval chart extension**:
   every nonempty open order-connected `V ⊆ ℝ` is homeomorphic to `ℝ`, and an open embedding
   `Set.Ioo a b → M` into an open arc `g : ℝ → M` extends onto `Set.range g`.
2. **Noncompact connected boundaryless `1`-manifolds**: every noncompact, connected, Hausdorff,
   second-countable space covered by open embeddings `ℝ → M` is homeomorphic to `ℝ` and `(0, 1)`,
   yielding the compact/noncompact dichotomy (`Circle` vs `ℝ`).

## Main declarations

* `PaperLib.TopologicalSpace.homeomorphIooReal`,
  `PaperLib.TopologicalSpace.nonempty_homeomorph_real_of_isOpen_ordConnected`,
  `PaperLib.TopologicalSpace.exists_open_extension_of_openEmbedding_Ioo`,
  `PaperLib.TopologicalSpace.homeomorph_real_of_noncompact_connected_openArcCover`,
  `PaperLib.TopologicalSpace.homeomorph_Ioo_of_noncompact_connected_openArcCover`,
  `PaperLib.TopologicalSpace.homeomorph_real_of_noncompact_connected_finrank_one`,
  `PaperLib.TopologicalSpace.homeomorph_real_of_noncompact_connected_chart_real`,
  `PaperLib.TopologicalSpace.homeomorph_real_of_noncompact_connected_oneManifold`,
  `PaperLib.TopologicalSpace.connected_openArcCover_dichotomy`,
  `PaperLib.TopologicalSpace.connected_finrank_one_dichotomy`,
  `PaperLib.TopologicalSpace.connected_boundaryless_oneManifold_dichotomy`.

## References

* Igor Vlasenko, Sergiy Maksymenko, *One-dimensional non-Hausdorff manifolds and CW complexes*,
  arXiv:2604.21868 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Module Set Topology

universe u v

private noncomputable def homeomorphOfOpenCover {ι : Type*} {X M : Type*}
    [TopologicalSpace X] [TopologicalSpace M] (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUcov : (⋃ i, U i) = Set.univ) (f : X → M) (hbij : Function.Bijective f)
    (hf_emb : ∀ i, IsOpenEmbedding (fun x : U i ↦ f x.val)) : X ≃ₜ M := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov ▸ Set.mem_univ x)
    rw [ContinuousAt, ← (hUo i).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hxi⟩,
      Filter.tendsto_map'_iff]
    exact (hf_emb i).continuous.continuousAt.tendsto
  have hf_open : IsOpenMap f := fun W hW ↦ by
    rw [show f '' W = ⋃ i : ι, (fun x : U i ↦ f x.val) '' ((Subtype.val : U i → X) ⁻¹' W) from by
      ext y; simp only [mem_image, mem_iUnion, mem_preimage]; exact ⟨fun ⟨x, hxW, hx⟩ ↦
        let ⟨i, hxi⟩ := mem_iUnion.mp (hUcov ▸ Set.mem_univ x); ⟨i, ⟨x, hxi⟩, hxW, hx⟩,
        fun ⟨_, ⟨x, _⟩, hxW, hx⟩ ↦ ⟨x, hxW, hx⟩⟩]
    exact isOpen_iUnion fun i ↦ (hf_emb i).isOpenMap _ (hW.preimage continuous_subtypeVal)
  exact (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hf_cont hf_open

namespace PaperLib.TopologicalSpace

/-! ### 1. Real Order-Connected Open Subsets and Open-Interval Chart Extension -/

section IntervalExtension

/-- Canonical homeomorphism `ℝ ≃ₜ Set.Ioo (0 : ℝ) 1` obtained by affinely rescaling
`orderIsoIooNegOneOne ℝ`. -/
def homeomorphIooReal : ℝ ≃ₜ Set.Ioo (0 : ℝ) 1 :=
  (orderIsoIooNegOneOne ℝ).toHomeomorph.trans
    { toFun := fun t ↦ ⟨(t.val + 1) / 2, by linarith [t.property.1], by linarith [t.property.2]⟩
      invFun := fun s ↦ ⟨2 * s.val - 1, by linarith [s.property.1], by linarith [s.property.2]⟩
      left_inv := fun _ ↦ Subtype.ext (by ring), right_inv := fun _ ↦ Subtype.ext (by ring)
      continuous_toFun := ((continuous_subtypeVal.add continuous_const).div_const 2).subtype_mk _
      continuous_invFun :=
        ((continuous_const.mul continuous_subtypeVal).sub continuous_const).subtype_mk _ }

private noncomputable def homeomorphIoiIoo (c : ℝ) : Set.Ioi c ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨(x.val - c) / (1 + (x.val - c)),
    div_pos (sub_pos.mpr x.property) (by linarith [mem_Ioi.mp x.property]),
    (div_lt_one (by linarith [mem_Ioi.mp x.property])).mpr (by linarith)⟩
  invFun s := ⟨c + s.val / (1 - s.val), mem_Ioi.mpr (lt_add_of_pos_right c
    (div_pos s.property.1 (sub_pos.mpr s.property.2)))⟩
  left_inv x := Subtype.ext (by have hp : 0 < 1 + (x.val - c) := by linarith [mem_Ioi.mp x.property]
                                field_simp [hp.ne']; ring)
  right_inv s := Subtype.ext (by have hs1 : 0 < 1 - s.val := sub_pos.mpr s.property.2
                                 field_simp [hs1.ne']; ring)
  continuous_toFun := Continuous.subtype_mk ((continuous_subtypeVal.sub continuous_const).div
    (continuous_const.add (continuous_subtypeVal.sub continuous_const))
    fun x ↦ by dsimp; have hx := mem_Ioi.mp x.property; linarith) _
  continuous_invFun := Continuous.subtype_mk (continuous_const.add (continuous_subtypeVal.div
    (continuous_const.sub continuous_subtypeVal)
    fun s ↦ by dsimp; have hs := s.property.2; linarith)) _

private def homeomorphIioIoi (d : ℝ) : Set.Iio d ≃ₜ Set.Ioi (-d) where
  toFun x := ⟨-x.val, mem_Ioi.mpr (by linarith [mem_Iio.mp x.property])⟩
  invFun y := ⟨-y.val, mem_Iio.mpr (by linarith [mem_Ioi.mp y.property])⟩
  left_inv _ := Subtype.ext (neg_neg _); right_inv _ := Subtype.ext (neg_neg _)
  continuous_toFun := continuous_subtypeVal.neg.subtype_mk _
  continuous_invFun := continuous_subtypeVal.neg.subtype_mk _

private def homeomorphIooUnit {a b : ℝ} (hab : a < b) : Set.Ioo a b ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨(x.val - a) / (b - a), div_pos (sub_pos.mpr x.property.1) (sub_pos.mpr hab),
    (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right x.property.2 a)⟩
  invFun s := ⟨a + s.val * (b - a), by nlinarith [s.property.1, sub_pos.mpr hab],
    by nlinarith [s.property.2, sub_pos.mpr hab]⟩
  left_inv _ := Subtype.ext (by have h := (sub_pos.mpr hab).ne'; field_simp [h]; ring)
  right_inv _ := Subtype.ext (by have h := (sub_pos.mpr hab).ne'; field_simp [h]; ring)
  continuous_toFun := ((continuous_subtypeVal.sub continuous_const).div_const (b - a)).subtype_mk _
  continuous_invFun :=
    (continuous_const.add (continuous_subtypeVal.mul_const (b - a))).subtype_mk _

private lemma csInf_lt_of_isOpen_mem {V : Set ℝ} (hV : IsOpen V) (hbb : BddBelow V)
    {y : ℝ} (hy : y ∈ V) : sInf V < y := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV y hy
  exact lt_of_le_of_lt (csInf_le hbb (hball (show y - δ / 2 ∈ Metric.ball y δ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))) (by linarith)

private lemma lt_csSup_of_isOpen_mem {V : Set ℝ} (hV : IsOpen V) (hba : BddAbove V)
    {y : ℝ} (hy : y ∈ V) : y < sSup V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV y hy
  exact lt_of_lt_of_le (by linarith) (le_csSup hba (hball (show y + δ / 2 ∈ Metric.ball y δ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)))

private lemma isOpen_ordConnected_eq_univ {V : Set ℝ} (hV_ord : V.OrdConnected)
    (hnbb : ¬ BddBelow V) (hnba : ¬ BddAbove V) : V = Set.univ :=
  eq_univ_iff_forall.mpr fun y ↦
    let ⟨_, haV, hay⟩ := not_bddBelow_iff.mp hnbb y
    let ⟨_, hbV, hyb⟩ := not_bddAbove_iff.mp hnba y
    hV_ord.out haV hbV ⟨hay.le, hyb.le⟩

private lemma isOpen_ordConnected_eq_Ioi {V : Set ℝ} (hV : IsOpen V) (hV_ne : V.Nonempty)
    (hV_ord : V.OrdConnected) (hbb : BddBelow V) (hnba : ¬ BddAbove V) : V = Set.Ioi (sInf V) := by
  ext y; refine ⟨fun hy ↦ csInf_lt_of_isOpen_mem hV hbb hy, fun hy ↦ ?_⟩
  obtain ⟨_, haV, hay⟩ := exists_lt_of_csInf_lt hV_ne hy
  obtain ⟨_, hbV, hyb⟩ := not_bddAbove_iff.mp hnba y; exact hV_ord.out haV hbV ⟨hay.le, hyb.le⟩

private lemma isOpen_ordConnected_eq_Iio {V : Set ℝ} (hV : IsOpen V) (hV_ne : V.Nonempty)
    (hV_ord : V.OrdConnected) (hnbb : ¬ BddBelow V) (hba : BddAbove V) : V = Set.Iio (sSup V) := by
  ext y; refine ⟨fun hy ↦ lt_csSup_of_isOpen_mem hV hba hy, fun hy ↦ ?_⟩
  obtain ⟨_, haV, hay⟩ := not_bddBelow_iff.mp hnbb y
  obtain ⟨_, hbV, hyb⟩ := exists_lt_of_lt_csSup hV_ne hy; exact hV_ord.out haV hbV ⟨hay.le, hyb.le⟩

private lemma isOpen_ordConnected_eq_Ioo {V : Set ℝ} (hV : IsOpen V) (hV_ne : V.Nonempty)
    (hV_ord : V.OrdConnected) (hbb : BddBelow V) (hba : BddAbove V) :
    V = Set.Ioo (sInf V) (sSup V) := by
  ext y; refine ⟨fun hy ↦ ⟨csInf_lt_of_isOpen_mem hV hbb hy, lt_csSup_of_isOpen_mem hV hba hy⟩,
    fun ⟨hly, hyu⟩ ↦ ?_⟩
  obtain ⟨_, haV, hay⟩ := exists_lt_of_csInf_lt hV_ne hly
  obtain ⟨_, hbV, hyb⟩ := exists_lt_of_lt_csSup hV_ne hyu; exact hV_ord.out haV hbV ⟨hay.le, hyb.le⟩

/-- Every nonempty open order-connected subset of `ℝ` is homeomorphic to `ℝ`. -/
theorem nonempty_homeomorph_real_of_isOpen_ordConnected {V : Set ℝ} (hV : IsOpen V)
    (hV_ne : V.Nonempty) (hV_ord : V.OrdConnected) : Nonempty (↥V ≃ₜ ℝ) := by
  by_cases hbb : BddBelow V <;> by_cases hba : BddAbove V
  · let ⟨y, hy⟩ := hV_ne
    have hcd := (csInf_lt_of_isOpen_mem hV hbb hy).trans (lt_csSup_of_isOpen_mem hV hba hy)
    exact ⟨(Homeomorph.setCongr (isOpen_ordConnected_eq_Ioo hV hV_ne hV_ord hbb hba)).trans
      ((homeomorphIooUnit hcd).trans homeomorphIooReal.symm)⟩
  · exact ⟨(Homeomorph.setCongr (isOpen_ordConnected_eq_Ioi hV hV_ne hV_ord hbb hba)).trans
      ((homeomorphIoiIoo (sInf V)).trans homeomorphIooReal.symm)⟩
  · exact ⟨(Homeomorph.setCongr (isOpen_ordConnected_eq_Iio hV hV_ne hV_ord hbb hba)).trans
      ((homeomorphIioIoi (sSup V)).trans
        ((homeomorphIoiIoo (-sSup V)).trans homeomorphIooReal.symm))⟩
  · exact ⟨(Homeomorph.setCongr (isOpen_ordConnected_eq_univ hV_ord hbb hba)).trans
      (Homeomorph.Set.univ ℝ)⟩

private lemma exists_open_extension_of_strictMono {M : Type u} [TopologicalSpace M]
    {a b : ℝ} (hab : a < b) {e : Set.Ioo a b → M} {g : ℝ → M} (hg : IsOpenEmbedding g)
    {V : Set ℝ} (hV_open : IsOpen V) (hV_ne : V.Nonempty) (hV_ord : V.OrdConnected)
    (τ : Set.Ioo a b → ℝ) (hτ_range : Set.range τ = V) (hτ_eq : ∀ t, g (τ t) = e t)
    (hτ_mono : StrictMono τ) :
    ∃ (a' b' : ℝ) (ha' : a' ≤ a) (hb' : b ≤ b') (e' : Set.Ioo a' b' → M),
      IsOpenEmbedding e' ∧ Set.range e' = Set.range g ∧
        ∀ t : Set.Ioo a b, e' ⟨t.val, ha'.trans_lt (mem_Ioo.mp t.property).1,
          (mem_Ioo.mp t.property).2.trans_le hb'⟩ = e t := by
  classical
  let a' : ℝ := if BddBelow V then a - 1 else a
  let b' : ℝ := if BddAbove V then b + 1 else b
  have ha' : a' ≤ a := by dsimp [a']; split_ifs <;> linarith
  have hb' : b ≤ b' := by dsimp [b']; split_ifs <;> linarith
  let c := sInf V; let d := sSup V
  let hfun : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioo a b then τ ⟨t, ht⟩
    else if t ≤ a then c + 1 - 1 / (t - (a - 1)) else d - 1 + 1 / ((b + 1) - t)
  let h : Set.Ioo a' b' → ℝ := fun t ↦ hfun t.val
  have hbb_le : ∀ {t : ℝ}, a' < t → t ≤ a → BddBelow V := fun hat hta ↦ by
    by_contra hnb; have : a' = a := ite_eq_right hnb; linarith
  have hba_le : ∀ {t : ℝ}, t < b' → b ≤ t → BddAbove V := fun htb hbt ↦ by
    by_contra hna; have : b' = b := ite_eq_right hna; linarith
  have h_Ioo : ∀ {t : ℝ} (ht : t ∈ Set.Ioo a b), hfun t = τ ⟨t, ht⟩ := fun ht ↦ dite_eq_left ht
  have h_left : ∀ {t : ℝ}, t ≤ a → hfun t = c + 1 - 1 / (t - (a - 1)) := fun hta ↦ by
    dsimp [hfun]; rw [dite_eq_right (fun ht ↦ absurd ht.1 (not_lt_of_ge hta)), ite_eq_left hta]
  have h_right : ∀ {t : ℝ}, b ≤ t → hfun t = d - 1 + 1 / ((b + 1) - t) := fun hbt ↦ by
    dsimp [hfun]; rw [dite_eq_right (fun ht ↦ absurd ht.2 (not_lt_of_ge hbt)),
      ite_eq_right (not_le_of_gt (hab.trans_le hbt))]
  have hleft_le : ∀ {t : ℝ}, a' < t → t ≤ a → hfun t ≤ c := fun {t} hat hta ↦ by
    have : a' = a - 1 := ite_eq_left (hbb_le hat hta); rw [this] at hat
    rw [h_left hta]; linarith [(one_le_div (by linarith)).mpr (by linarith : t - (a - 1) ≤ 1)]
  have hright_ge : ∀ {t : ℝ}, t < b' → b ≤ t → d ≤ hfun t := fun {t} htb hbt ↦ by
    have : b' = b + 1 := ite_eq_left (hba_le htb hbt); rw [this] at htb
    rw [h_right hbt]; linarith [(one_le_div (by linarith)).mpr (by linarith : (b + 1) - t ≤ 1)]
  have h_bds : ∀ {t : ℝ}, t ∈ Set.Ioo a b →
      (BddBelow V → c < hfun t) ∧ (BddAbove V → hfun t < d) := fun {t} ht ↦ by
    rw [h_Ioo ht]; have hm : τ ⟨t, ht⟩ ∈ V := hτ_range ▸ Set.mem_range_self _
    exact ⟨fun hbb ↦ csInf_lt_of_isOpen_mem hV_open hbb hm,
      fun hba ↦ lt_csSup_of_isOpen_mem hV_open hba hm⟩
  have hmono : StrictMono h := fun t₁ t₂ ht₁₂ ↦ by
    have h12 : t₁.val < t₂.val := ht₁₂; change hfun t₁.val < hfun t₂.val
    by_cases h2a : t₂.val ≤ a
    · have hta' : a' = a - 1 := ite_eq_left (hbb_le t₁.property.1 (h12.le.trans h2a))
      have h1_gt : a - 1 < t₁.val := by rw [← hta']; exact t₁.property.1
      rw [h_left (h12.le.trans h2a), h_left h2a]
      linarith [one_div_lt_one_div_of_lt (by linarith : 0 < t₁.val - (a - 1))
        (by linarith : t₁.val - (a - 1) < t₂.val - (a - 1))]
    · by_cases h1b : b ≤ t₁.val
      · have htb' : b' = b + 1 := ite_eq_left (hba_le t₂.property.2 (h1b.trans h12.le))
        have h2_lt : t₂.val < b + 1 := by rw [← htb']; exact t₂.property.2
        rw [h_right h1b, h_right (h1b.trans h12.le)]
        linarith [one_div_lt_one_div_of_lt (by linarith : 0 < (b + 1) - t₂.val)
          (by linarith : (b + 1) - t₂.val < (b + 1) - t₁.val)]
      · have h1b' := lt_of_not_ge h1b; have h2a' := lt_of_not_ge h2a
        by_cases h1a : t₁.val ≤ a <;> by_cases h2b : t₂.val < b
        · exact (hleft_le t₁.property.1 h1a).trans_lt ((h_bds ⟨h2a', h2b⟩).1
            (hbb_le t₁.property.1 h1a))
        · obtain ⟨y, hy⟩ := hV_ne
          have hcd := (csInf_lt_of_isOpen_mem hV_open (hbb_le t₁.property.1 h1a) hy).trans
            (lt_csSup_of_isOpen_mem hV_open (hba_le t₂.property.2 (le_of_not_gt h2b)) hy)
          exact ((hleft_le t₁.property.1 h1a).trans_lt hcd).trans_le (hright_ge t₂.property.2
              (le_of_not_gt h2b))
        · rw [h_Ioo ⟨lt_of_not_ge h1a, h1b'⟩, h_Ioo ⟨h2a', h2b⟩]; exact hτ_mono h12
        · exact ((h_bds ⟨lt_of_not_ge h1a, h1b'⟩).2
            (hba_le t₂.property.2 (le_of_not_gt h2b))).trans_le (hright_ge t₂.property.2
                (le_of_not_gt h2b))
  have hsurj : Function.Surjective h := fun y ↦ by
    by_cases hyV : y ∈ V
    · obtain ⟨t, rfl⟩ := hτ_range ▸ hyV
      exact ⟨⟨t.val, ha'.trans_lt t.property.1, t.property.2.trans_le hb'⟩, h_Ioo t.property⟩
    · have hor : (BddBelow V ∧ y ≤ c) ∨ (BddAbove V ∧ d ≤ y) := by
        by_cases hbb : BddBelow V <;> by_cases hba : BddAbove V
        · rw [isOpen_ordConnected_eq_Ioo hV_open hV_ne hV_ord hbb hba, Set.mem_Ioo,
            not_and_or, not_lt, not_lt] at hyV; exact hyV.imp (fun h ↦ ⟨hbb, h⟩) (fun h ↦ ⟨hba, h⟩)
        · rw [isOpen_ordConnected_eq_Ioi hV_open hV_ne hV_ord hbb hba, Set.mem_Ioi, not_lt] at hyV
          exact Or.inl ⟨hbb, hyV⟩
        · rw [isOpen_ordConnected_eq_Iio hV_open hV_ne hV_ord hbb hba, Set.mem_Iio, not_lt] at hyV
          exact Or.inr ⟨hba, hyV⟩
        · exact False.elim (hyV (isOpen_ordConnected_eq_univ hV_ord hbb hba ▸ Set.mem_univ y))
      rcases hor with ⟨hbb, hyc⟩ | ⟨hba, hdy⟩
      · have : a' = a - 1 := ite_eq_left hbb; rcases eq_or_lt_of_le hyc with rfl | hlt
        · exact ⟨⟨a, by linarith, hab.trans_le hb'⟩, by change hfun a = c; rw [h_left le_rfl]; ring⟩
        · let t' := (a - 1) + 1 / (c + 1 - y)
          have h0 : 0 < 1 / (c + 1 - y) := one_div_pos.mpr (by linarith)
          have h1 : 1 / (c + 1 - y) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact ⟨⟨t', by linarith, by linarith [hab, hb']⟩, by
            change hfun t' = y
            rw [h_left (by linarith), show t' - (a - 1) = 1 / (c + 1 - y) by dsimp [t']; ring,
              one_div_one_div]; ring⟩
      · have : b' = b + 1 := ite_eq_left hba; rcases eq_or_lt_of_le hdy with rfl | hlt
        · exact ⟨⟨b, ha'.trans_lt hab, by linarith⟩,
            by change hfun b = d; rw [h_right le_rfl]; ring⟩
        · let t' := (b + 1) - 1 / (y - d + 1)
          have h0 : 0 < 1 / (y - d + 1) := one_div_pos.mpr (by linarith)
          have h1 : 1 / (y - d + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact ⟨⟨t', by linarith [ha', hab], by linarith⟩, by
            change hfun t' = y
            rw [h_right (by linarith), show (b + 1) - t' = 1 / (y - d + 1) by dsimp [t']; ring,
              one_div_one_div]; ring⟩
  let ψ : Set.Ioo a' b' ≃ₜ ℝ := (hmono.orderIsoOfSurjective h hsurj).toHomeomorph
  refine ⟨a', b', ha', hb', g ∘ ψ, hg.comp ψ.isOpenEmbedding,
    by rw [Set.range_comp, ψ.surjective.range_eq, Set.image_univ], fun t ↦ ?_⟩
  change g (hfun t.val) = e t; rw [h_Ioo t.property, hτ_eq]

/-- **Extending open-interval charts**: if `e : Set.Ioo a b → M` and `g : ℝ → M` are open
embeddings into a topological space `M` with `Set.range e ⊆ Set.range g`, then there exist
`a' ≤ a` and `b ≤ b'` and an open embedding `e' : Set.Ioo a' b' → M` with
`Set.range e' = Set.range g` that agrees with `e` on `Set.Ioo a b`. -/
theorem exists_open_extension_of_openEmbedding_Ioo {M : Type u} [TopologicalSpace M]
    {a b : ℝ} (hab : a < b) {e : Set.Ioo a b → M} (he : IsOpenEmbedding e)
    {g : ℝ → M} (hg : IsOpenEmbedding g) (hsub : Set.range e ⊆ Set.range g) :
    ∃ (a' b' : ℝ) (ha' : a' ≤ a) (hb' : b ≤ b') (e' : Set.Ioo a' b' → M),
      IsOpenEmbedding e' ∧ Set.range e' = Set.range g ∧
        ∀ t : Set.Ioo a b, e' ⟨t.val, ha'.trans_lt t.property.1, t.property.2.trans_le hb'⟩ =
            e t := by
  let V : Set ℝ := g ⁻¹' Set.range e
  have hV_open : IsOpen V := he.isOpen_range.preimage hg.continuous
  have hV_ne : V.Nonempty :=
    let ⟨s, hs⟩ := hsub ⟨⟨(a + b) / 2, by linarith, by linarith⟩, rfl⟩
    ⟨s, ⟨⟨(a + b) / 2, by linarith, by linarith⟩, hs.symm⟩⟩
  have hV_ord : V.OrdConnected := by
    have : ConnectedSpace (Set.Ioo a b) := isConnected_iff_connectedSpace.mp (isConnected_Ioo hab)
    exact (hg.isInducing.isPreconnected_image.mp ((Set.image_preimage_eq_iff.mpr hsub).symm ▸
      (isConnected_range he.continuous).isPreconnected)).ordConnected
  let τ : Set.Ioo a b → ℝ := fun t ↦ Function.invFun g (e t)
  have hτ_eq : ∀ t : Set.Ioo a b, g (τ t) = e t := fun t ↦ Function.invFun_eq (hsub ⟨t, rfl⟩)
  have hτ_range : Set.range τ = V := by
    ext s; exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht ▸ (hτ_eq t).symm⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, hg.injective ((hτ_eq t).trans ht)⟩⟩
  have hτ_cont : Continuous τ :=
    hg.isInducing.continuous_iff.mpr (by simpa only [Function.comp_def, hτ_eq] using he.continuous)
  have hτ_inj : Function.Injective τ := fun t₁ t₂ h ↦
    he.injective ((hτ_eq t₁).symm.trans ((congrArg g h).trans (hτ_eq t₂)))
  let τ₁ : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioo a b then τ ⟨t, ht⟩ else 0
  have hτ₁_cont : ContinuousOn τ₁ (Set.Ioo a b) := continuousOn_iff_continuous_domRestrict.mpr
    (hτ_cont.congr fun t ↦ by
      dsimp only [Set.domRestrict, Function.comp_apply, τ₁]; rw [dite_eq_left t.property])
  have hτ₁_inj : Set.InjOn τ₁ (Set.Ioo a b) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    dsimp only [τ₁] at h; rw [dite_eq_left ht₁, dite_eq_left ht₂] at h
    exact congrArg Subtype.val (hτ_inj h)
  rcases hτ₁_cont.strictMonoOn_of_injOn_Ioo hab hτ₁_inj with hm | ha_m
  · exact exists_open_extension_of_strictMono hab hg hV_open hV_ne hV_ord τ hτ_range hτ_eq
      fun t₁ t₂ ht ↦ by
        have h := hm t₁.property t₂.property ht; dsimp only [τ₁] at h
        rwa [dite_eq_left t₁.property, dite_eq_left t₂.property] at h
  · let g' : ℝ → M := g ∘ Neg.neg
    have hg' : IsOpenEmbedding g' := hg.comp (Homeomorph.neg ℝ).isOpenEmbedding
    have hg'_range : Set.range g' = Set.range g :=
      Set.ext fun _ ↦ ⟨fun ⟨s, hs⟩ ↦ ⟨-s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨-s, by simpa [g'] using hs⟩⟩
    let V' : Set ℝ := Neg.neg ⁻¹' V
    have hV'_ord : V'.OrdConnected := by
      have himg : g' '' V' = Set.range e := by
        rw [← Set.image_preimage_eq_iff.mpr hsub]
        ext y; exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨-s, hs, by simpa [g'] using hy⟩,
          fun ⟨s, hs, hy⟩ ↦ ⟨-s, show -s ∈ V' from by change -(-s) ∈ V; rw [neg_neg]; exact hs,
            by simpa [g'] using hy⟩⟩
      have : ConnectedSpace (Set.Ioo a b) := isConnected_iff_connectedSpace.mp (isConnected_Ioo hab)
      exact (hg'.isInducing.isPreconnected_image.mp
        (himg ▸ (isConnected_range he.continuous).isPreconnected)).ordConnected
    let τ' : Set.Ioo a b → ℝ := fun t ↦ -τ t
    have hτ'_range : Set.range τ' = V' := by
      ext s; simp only [V', mem_preimage, mem_range]
      exact ⟨fun ⟨t, ht⟩ ↦ hτ_range ▸ ⟨t, show τ t = -s from neg_eq_iff_eq_neg.mp ht⟩,
        fun hs ↦ let ⟨t, ht⟩ := hτ_range ▸ hs; ⟨t, show -τ t = s by rw [ht, neg_neg]⟩⟩
    obtain ⟨a', b', ha', hb', e', he', hrange', hext⟩ := exists_open_extension_of_strictMono
      hab hg' (hV_open.preimage continuous_neg)
      (let ⟨s, hs⟩ := hV_ne; ⟨-s, by simpa [V'] using hs⟩) hV'_ord τ' hτ'_range
      (fun t ↦ by simpa [g', τ'] using hτ_eq t) fun t₁ t₂ ht ↦ by
        have h := ha_m t₁.property t₂.property ht; dsimp only [τ₁] at h
        rw [dite_eq_left t₁.property, dite_eq_left t₂.property] at h; exact neg_lt_neg h
    exact ⟨a', b', ha', hb', e', he', hrange'.trans hg'_range, hext⟩

end IntervalExtension

/-! ### 2. Classification of Noncompact Connected Boundaryless One-Manifolds -/

section NoncompactLine

private lemma isOpen_not_compact_circle_sub {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] (hnc : ¬ CompactSpace M) {S : Set M} (hSo : IsOpen S)
    (hSc : Nonempty (Circle ≃ₜ S)) : False := by
  obtain ⟨eS⟩ := hSc; have : CompactSpace S := eS.compactSpace
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨(isCompact_iff_compactSpace.mpr inferInstance).isClosed, hSo⟩ ⟨eS 1,
        (eS 1).property⟩
  exact hnc ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hS_univ).symm |>.trans
    eS.symm).symm.compactSpace

private lemma exists_countable_openArc_seq {M : Type u} [TopologicalSpace M] [Nonempty M]
    [SecondCountableTopology M] (hcov : ∀ x : M, ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e) :
    ∃ F : ℕ → (ℝ → M), (∀ k, IsOpenEmbedding (F k)) ∧ (⋃ k, Set.range (F k)) = Set.univ := by
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := _root_.TopologicalSpace.exists_countable_basis M
  let B₀ : Set (Set M) := {U ∈ B | ∃ e : ℝ → M, IsOpenEmbedding e ∧ U ⊆ Set.range e}
  have hB₀_ne : B₀.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty M›; obtain ⟨e₀, he₀, hx₀⟩ := hcov x₀
    obtain ⟨U₀, hU₀B, -, hU₀_sub⟩ := hB_basis.exists_subset_of_mem_open hx₀ he₀.isOpen_range
    exact ⟨U₀, hU₀B, e₀, he₀, hU₀_sub⟩
  have : Nonempty ↥B₀ := hB₀_ne.to_subtype
  have : Countable ↥B₀ := (hB_cnt.mono (fun _ (h : _ ∈ B₀) ↦ h.1)).to_subtype
  obtain ⟨u, hu⟩ := exists_surjective_nat ↥B₀
  choose e_fn he_emb he_sub using fun U : ↥B₀ ↦ U.property.2
  refine ⟨fun k ↦ e_fn (u k), fun k ↦ he_emb (u k), eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨e, he, hx⟩ := hcov x
  obtain ⟨U, hUB, hxU, hU_sub⟩ := hB_basis.exists_subset_of_mem_open hx he.isOpen_range
  obtain ⟨k, hk⟩ := hu ⟨U, hUB, e, he, hU_sub⟩
  exact mem_iUnion.mpr ⟨k, he_sub (u k) (congrArg Subtype.val hk ▸ hxU)⟩

private lemma exists_nested_openArc_seq {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] (hnc : ¬ CompactSpace M) {F : ℕ → (ℝ → M)}
    (hF : ∀ k, IsOpenEmbedding (F k)) (hF_cov : (⋃ k, Set.range (F k)) = Set.univ) :
    ∃ g : ℕ → (ℝ → M), (∀ n, IsOpenEmbedding (g n)) ∧
      (∀ n, Set.range (g n) ⊆ Set.range (g (n + 1))) ∧
      (⋃ n, Set.range (g n)) = Set.univ := by
  classical
  let S : (ℝ → M) → Set ℕ := fun φ ↦
    {k : ℕ | ¬ Set.range (F k) ⊆ Set.range φ ∧ (Set.range (F k) ∩ Set.range φ).Nonempty}
  let step : {φ : ℝ → M // IsOpenEmbedding φ} → {φ : ℝ → M // IsOpenEmbedding φ} := fun φ ↦
    if h : (S φ.val).Nonempty then
      let k := Nat.find h
      let h_arc := (two_openArc_union_dichotomy φ.property (hF k)
        (Set.inter_comm _ _ ▸ (Nat.find_spec h).2)).resolve_right fun hC ↦
        isOpen_not_compact_circle_sub hnc (φ.property.isOpen_range.union (hF k).isOpen_range) hC
      ⟨Classical.choose h_arc, (Classical.choose_spec h_arc).1⟩
    else φ
  have hstep_range : ∀ φ (h : (S φ.val).Nonempty),
      Set.range (step φ).val = Set.range φ.val ∪ Set.range (F (Nat.find h)) := fun φ h ↦ by
    dsimp only [step]; rw [dite_eq_left h]
    exact (Classical.choose_spec ((two_openArc_union_dichotomy φ.property (hF (Nat.find h))
      (Set.inter_comm _ _ ▸ (Nat.find_spec h).2)).resolve_right fun hC ↦
      isOpen_not_compact_circle_sub hnc (φ.property.isOpen_range.union (hF
          (Nat.find h)).isOpen_range)
        hC)).2
  let G : ℕ → {φ : ℝ → M // IsOpenEmbedding φ} := Nat.rec ⟨F 0, hF 0⟩ (fun _ cur ↦ step cur)
  have hG_sub : ∀ n, Set.range (G n).val ⊆ Set.range (G (n + 1)).val := fun n ↦ by
    change Set.range (G n).val ⊆ Set.range (step (G n)).val
    by_cases h : (S (G n).val).Nonempty
    · rw [hstep_range _ h]; exact Set.subset_union_left
    · dsimp only [step]; rw [dite_eq_right h]
  have hG_mono : ∀ {m n}, m ≤ n → Set.range (G m).val ⊆ Set.range (G n).val := fun hmn ↦ by
    induction hmn with | refl => exact Subset.rfl | @step k _ ih => exact ih.trans (hG_sub k)
  have hclopen : ∀ (U : Set M), IsOpen U → U.Nonempty →
      (∀ k, (Set.range (F k) ∩ U).Nonempty → Set.range (F k) ⊆ U) → U = Set.univ := by
    intro U hUo hUne hsub
    let W := ⋃ k : {k : ℕ // ¬ Set.range (F k) ⊆ U}, Set.range (F k.val)
    have hUW : U ∪ W = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hF_cov ▸ Set.mem_univ x)
      by_cases hkU : Set.range (F k) ⊆ U
      · exact Or.inl (hkU hxk)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k, hkU⟩, hxk⟩)
    have hdisj : Disjoint U W := Set.disjoint_right.mpr fun x hxW hxU ↦ by
      obtain ⟨⟨k, hkU⟩, hxk⟩ := mem_iUnion.mp hxW; exact hkU (hsub k ⟨x, hxk, hxU⟩)
    have hcomp : Uᶜ = W := Set.ext fun x ↦ ⟨fun h ↦ (hUW ▸ Set.mem_univ x).resolve_left h,
      fun hxW hxU ↦ Set.disjoint_right.mp hdisj hxW hxU⟩
    exact IsClopen.eq_univ
      ⟨isOpen_compl_iff.mp (hcomp ▸ isOpen_iUnion fun k ↦ (hF k.val).isOpen_range), hUo⟩ hUne
  by_cases hterm : ∃ n, ¬ (S (G n).val).Nonempty
  · obtain ⟨n₀, hn₀⟩ :=
      hterm; refine ⟨fun _ ↦ (G n₀).val, fun _ ↦ (G n₀).property, fun _ ↦ Subset.rfl, ?_⟩
    rw [iUnion_const]; exact hclopen _
        (G n₀).property.isOpen_range ⟨(G n₀).val 0, 0, rfl⟩ fun k hne ↦ by
      by_contra hnot; exact hn₀ ⟨k, hnot, hne⟩
  · push Not at hterm; let kseq : ℕ → ℕ := fun n ↦ Nat.find (hterm n)
    have hk_mem : ∀ n, kseq n ∈ S (G n).val := fun n ↦ Nat.find_spec (hterm n)
    have hk_inj : Function.Injective kseq := fun m n hmn ↦ by
      wlog hlt : m < n generalizing m n
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
        · rfl
        · exact (this n m hmn.symm hgt).symm
      have hr : Set.range (F (kseq m)) ⊆ Set.range (G (m + 1)).val := by
        change Set.range (F (kseq m)) ⊆ Set.range (step (G m)).val
        rw [hstep_range _ (hterm m)]; exact Set.subset_union_right
      exact False.elim ((hk_mem n).1 (hmn ▸ (hr.trans (hG_mono hlt))))
    refine ⟨fun n ↦ (G n).val, fun n ↦ (G n).property, hG_sub, hclopen _
      (isOpen_iUnion fun m ↦ (G m).property.isOpen_range) ⟨(G 0).val 0, mem_iUnion.mpr ⟨0, 0, rfl⟩⟩
      fun k ⟨x, hxk, hxU⟩ ↦ ?_⟩
    obtain ⟨N, hxN⟩ := mem_iUnion.mp hxU
    obtain ⟨_, ⟨n, hnN, rfl⟩, hkn⟩ := ((Set.Ici_infinite N).image hk_inj.injOn).exists_gt k
    have hk_sub : Set.range (F k) ⊆ Set.range (G n).val := by
      by_contra hnot; exact (Nat.find_min (hterm n) hkn) ⟨hnot, x, hxk, hG_mono hnN hxN⟩
    exact hk_sub.trans (subset_iUnion (fun m ↦ Set.range (G m).val) n)

private structure ArcChainState (M : Type u) [TopologicalSpace M] (g : ℕ → (ℝ → M)) where
  n : ℕ
  a : ℝ
  b : ℝ
  hab : a < b
  e : Set.Ioo a b → M
  he : IsOpenEmbedding e
  hrange : Set.range e = Set.range (g n)

private noncomputable def arcChainStep {M : Type u} [TopologicalSpace M]
    {g : ℕ → (ℝ → M)} (hg : ∀ n, IsOpenEmbedding (g n))
    (hg_sub : ∀ n, Set.range (g n) ⊆ Set.range (g (n + 1))) (s : ArcChainState M g) :
    {s' : ArcChainState M g // s'.n = s.n + 1 ∧ ∃ (ha' : s'.a ≤ s.a) (hb' : s.b ≤ s'.b),
      ∀ t : Set.Ioo s.a s.b, s'.e ⟨t.val, ha'.trans_lt (mem_Ioo.mp t.property).1,
        (mem_Ioo.mp t.property).2.trans_le hb'⟩ = s.e t} :=
  let hex := exists_open_extension_of_openEmbedding_Ioo s.hab s.he (hg (s.n + 1))
    (s.hrange ▸ hg_sub s.n)
  let a' := Classical.choose hex; let h1 := Classical.choose_spec hex
  let b' := Classical.choose h1; let h2 := Classical.choose_spec h1
  let ha' := Classical.choose h2; let h3 := Classical.choose_spec h2
  let hb' := Classical.choose h3; let h4 := Classical.choose_spec h3
  let e' := Classical.choose h4; let h5 := Classical.choose_spec h4
  ⟨⟨s.n + 1, a', b', ha'.trans_lt (s.hab.trans_le hb'), e', h5.1, h5.2.1⟩, rfl, ha', hb', h5.2.2⟩

/-- **Classification of noncompact connected second-countable boundaryless `1`-manifolds**:
every noncompact, connected, Hausdorff, second-countable space covered by open embeddings
`ℝ → M` is homeomorphic to `ℝ`. -/
theorem homeomorph_real_of_noncompact_connected_openArcCover {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] (hnc : ¬ CompactSpace M)
    (hcov : ∀ x : M, ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e) : Nonempty (M ≃ₜ ℝ) := by
  classical
  obtain ⟨F, hF, hF_cov⟩ := exists_countable_openArc_seq hcov
  obtain ⟨g, hg, hg_sub, hg_cov⟩ := exists_nested_openArc_seq hnc hF hF_cov
  let e₀ : Set.Ioo (-1 : ℝ) 1 → M := g 0 ∘ (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
  have hrange₀ : Set.range e₀ = Set.range (g 0) := by
    rw [Set.range_comp, (orderIsoIooNegOneOne ℝ).toHomeomorph.symm.surjective.range_eq,
      Set.image_univ]
  let chain : ℕ → ArcChainState M g := Nat.rec
    ⟨0, -1, 1, by norm_num, e₀,
      (hg 0).comp (orderIsoIooNegOneOne ℝ).toHomeomorph.symm.isOpenEmbedding, hrange₀⟩
    fun _ s ↦ (arcChainStep hg hg_sub s).val
  have hchain_n : ∀ k, (chain k).n = k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => exact (arcChainStep hg hg_sub (chain m)).property.1.trans (congrArg (· + 1) ih)
  let a := fun k ↦ (chain k).a; let b := fun k ↦ (chain k).b; let e := fun k ↦ (chain k).e
  have hstep : ∀ k, ∃ (ha' : a (k + 1) ≤ a k) (hb' : b k ≤ b (k + 1)),
      ∀ t : Set.Ioo (a k) (b k), e (k +
          1) ⟨t.val, ha'.trans_lt t.property.1, t.property.2.trans_le hb'⟩ = e k t :=
    fun k ↦ (arcChainStep hg hg_sub (chain k)).property.2
  have hmono_a : ∀ {m n}, m ≤ n → a n ≤ a m := fun hmn ↦ by
    induction hmn with | refl => exact le_rfl | @step k _ ih => exact (hstep k).1.trans ih
  have hmono_b : ∀ {m n}, m ≤ n → b m ≤ b n := fun hmn ↦ by
    induction hmn with | refl => exact le_rfl | @step k _ ih => exact ih.trans (hstep k).2.1
  have hcompat : ∀ {m n} (hmn : m ≤ n) (t : ℝ) (htm : t ∈ Set.Ioo (a m) (b m)),
      e n ⟨t, (hmono_a hmn).trans_lt htm.1, htm.2.trans_le (hmono_b hmn)⟩ = e m ⟨t, htm⟩ := by
    intro m n hmn; induction hmn with
    | refl => intro _ _; rfl
    | @step k hk ih => intro t htm; exact ((hstep k).2.2 ⟨t, (hmono_a hk).trans_lt htm.1,
        htm.2.trans_le (hmono_b hk)⟩).trans (ih t htm)
  let U : Set ℝ := ⋃ n, Set.Ioo (a n) (b n)
  have hU_ord : U.OrdConnected := Set.ordConnected_iff.mpr fun x hx y hy _ z hz ↦ by
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hx; obtain ⟨n, hyn⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨max m n, Set.ordConnected_Ioo.out
      ⟨(hmono_a (le_max_left m n)).trans_lt hxm.1, hxm.2.trans_le (hmono_b (le_max_left m n))⟩
      ⟨(hmono_a (le_max_right m n)).trans_lt hyn.1, hyn.2.trans_le (hmono_b (le_max_right m n))⟩ hz⟩
  let H : ↥U → M :=
    fun t ↦ e (Nat.find (mem_iUnion.mp t.property)) ⟨t.val, Nat.find_spec
        (mem_iUnion.mp t.property)⟩
  have hH_eq : ∀ (n : ℕ) (t : ↥U) (htn : t.val ∈ Set.Ioo (a n) (b n)), H t = e n ⟨t.val, htn⟩ :=
    fun n t htn ↦ (hcompat (le_max_left _ n) t.val (Nat.find_spec
        (mem_iUnion.mp t.property))).symm.trans
      (hcompat (le_max_right _ n) t.val htn)
  have hH_inj : Function.Injective H := fun t₁ t₂ ht ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.mp t₁.property; obtain ⟨n, hn⟩ := mem_iUnion.mp t₂.property
    rw [hH_eq (max m n) t₁ ⟨(hmono_a (le_max_left m n)).trans_lt hm.1,
        hm.2.trans_le (hmono_b (le_max_left m n))⟩,
      hH_eq (max m n) t₂ ⟨(hmono_a (le_max_right m n)).trans_lt hn.1,
        hn.2.trans_le (hmono_b (le_max_right m n))⟩] at ht
    exact Subtype.ext (congrArg (Subtype.val : Set.Ioo (a (max m n)) (b (max m n)) → ℝ)
      ((chain (max m n)).he.injective ht))
  have hH_surj : Function.Surjective H := fun y ↦ by
    obtain ⟨n, hyn⟩ := mem_iUnion.mp (hg_cov ▸ Set.mem_univ y)
    obtain ⟨t, ht⟩ := ((hchain_n n ▸ (chain n).hrange) ▸ hyn : y ∈ Set.range (e n))
    exact ⟨⟨t.val, mem_iUnion.mpr ⟨n, t.property⟩⟩, (hH_eq n _ t.property).trans ht⟩
  let Vn : ℕ → Set ↥U := fun n ↦ {t : ↥U | t.val ∈ Set.Ioo (a n) (b n)}
  let ιn : ∀ n, ↥(Vn n) ≃ₜ Set.Ioo (a n) (b n) := fun n ↦
    { toFun := fun t ↦ ⟨t.val.val, t.property⟩, invFun :=
        fun s ↦ ⟨⟨s.val, mem_iUnion.mpr ⟨n, s.property⟩⟩, s.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  let eHU : ↥U ≃ₜ M := homeomorphOfOpenCover Vn (fun _ ↦ isOpen_Ioo.preimage continuous_subtypeVal)
    (eq_univ_iff_forall.mpr fun t ↦
      let ⟨n, htn⟩ := mem_iUnion.mp t.property
      mem_iUnion.mpr ⟨n, htn⟩)
    H ⟨hH_inj, hH_surj⟩ fun n ↦ by
      rw [show (fun t : Vn n ↦ H t.val) = e n ∘ ιn n by ext s; exact hH_eq n s.val s.property]
      exact (chain n).he.comp (ιn n).isOpenEmbedding
  obtain ⟨eUR⟩ := nonempty_homeomorph_real_of_isOpen_ordConnected (isOpen_iUnion fun _ ↦ isOpen_Ioo)
    ⟨0, mem_iUnion.mpr ⟨0, by change (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1; norm_num⟩⟩ hU_ord
  exact ⟨eHU.symm.trans eUR⟩

/-- Every noncompact, connected, Hausdorff, second-countable space covered by open embeddings
`ℝ → M` is homeomorphic to `Set.Ioo (0 : ℝ) 1`. -/
theorem homeomorph_Ioo_of_noncompact_connected_openArcCover {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] (hnc : ¬ CompactSpace M)
    (hcov : ∀ x : M, ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e) :
    Nonempty (M ≃ₜ Set.Ioo (0 : ℝ) 1) :=
  let ⟨e⟩ := homeomorph_real_of_noncompact_connected_openArcCover hnc hcov
  ⟨e.trans homeomorphIooReal⟩

/-- Every noncompact, connected, Hausdorff, second-countable topological manifold modelled on a
one-dimensional real normed space `E` is homeomorphic to `ℝ`. -/
theorem homeomorph_real_of_noncompact_connected_finrank_one {E : Type v} {M : Type u}
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    (hnc : ¬ CompactSpace M) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (hE : Module.finrank ℝ E = 1) : Nonempty (M ≃ₜ ℝ) :=
  homeomorph_real_of_noncompact_connected_openArcCover hnc fun x ↦
    let ⟨e, he, hxe, _⟩ := exists_isOpenEmbedding_real_of_finrank_one hE x Filter.univ_mem
    ⟨e, he, hxe⟩

/-- Every noncompact, connected, Hausdorff, second-countable topological manifold modelled on `ℝ`
is homeomorphic to `ℝ`. -/
theorem homeomorph_real_of_noncompact_connected_chart_real {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] (hnc : ¬ CompactSpace M)
    [ChartedSpace ℝ M] : Nonempty (M ≃ₜ ℝ) :=
  homeomorph_real_of_noncompact_connected_finrank_one hnc (Module.finrank_self ℝ)

/-- Every noncompact, connected, Hausdorff, second-countable topological `1`-manifold modelled on
`EuclideanSpace ℝ (Fin 1)` is homeomorphic to `ℝ`. -/
theorem homeomorph_real_of_noncompact_connected_oneManifold {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] (hnc : ¬ CompactSpace M)
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] : Nonempty (M ≃ₜ ℝ) :=
  homeomorph_real_of_noncompact_connected_finrank_one hnc
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))

/-- Every connected, Hausdorff, second-countable space covered by open embeddings `ℝ → M` is
homeomorphic either to `Circle` or to `ℝ`. -/
theorem connected_openArcCover_dichotomy {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M]
    (hcov : ∀ x : M, ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e) :
    Nonempty (M ≃ₜ Circle) ∨ Nonempty (M ≃ₜ ℝ) := by
  by_cases hc : CompactSpace M
  · exact Or.inl (_root_.TopologicalSpace.homeomorph_circle_of_compact_connected_openArcCover hcov)
  · exact Or.inr (homeomorph_real_of_noncompact_connected_openArcCover hc hcov)

/-- Every connected, Hausdorff, second-countable topological manifold modelled on a one-dimensional
real normed space `E` is homeomorphic either to `Circle` or to `ℝ`. -/
theorem connected_finrank_one_dichotomy {E : Type v} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] (hE : Module.finrank ℝ E = 1) :
    Nonempty (M ≃ₜ Circle) ∨ Nonempty (M ≃ₜ ℝ) :=
  connected_openArcCover_dichotomy fun x ↦
    let ⟨e, he, hxe, _⟩ := exists_isOpenEmbedding_real_of_finrank_one hE x Filter.univ_mem
    ⟨e, he, hxe⟩

/-- **Boundaryless connected `1`-manifold dichotomy**: every connected, Hausdorff,
second-countable topological `1`-manifold modelled on `EuclideanSpace ℝ (Fin 1)` is homeomorphic
either to `Circle` or to `ℝ`. -/
theorem connected_boundaryless_oneManifold_dichotomy {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] :
    Nonempty (M ≃ₜ Circle) ∨ Nonempty (M ≃ₜ ℝ) :=
  connected_finrank_one_dichotomy (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))

end NoncompactLine

end PaperLib.TopologicalSpace
