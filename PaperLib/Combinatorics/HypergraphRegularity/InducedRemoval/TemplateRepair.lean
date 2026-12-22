module

public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.GridApprox
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Discretized Template Repair for Hypergraph Limits

This module completes the continuous-to-combinatorial repair step (Austin–Tao 2010) for a
symmetric Borel hypergraphon kernel `W : (LowerFaces r r → ℝ) → ℝ` (`0 ≤ W ≤ 1`) that avoids
all forbidden finite hypergraphs outside a hereditary class `P`:

1. **Compactness (`exists_compactness_bound`)**: since `Template r k` is finite and `P` is
   hereditary, there is a uniform size `M₀ ≥ r` such that checking `P`-safety of a template on
   `Fin M₀` suffices for `IsPSafe P T` on all sizes `m : ℕ`.
2. **Lebesgue density centers (`exists_density_centers`)**: sampling random centers in each grid
   cell produces arity-indexed centers `x₀` at which every arity-wise injective color pattern is a
   Lebesgue density point of its `kernelClass W` fiber while agreeing closely with a dyadic
   approximant `g₀`.
3. **Ramsey template extraction (`exists_pSafe_template`)**: applying multicolor `r`-uniform
   hypergraph Ramsey (`Finset.exists_isHypergraphRamsey`) on a carefully perturbed sample extracts
   a `P`-safe template `T : Template r k` that is `Equiv.Perm (Fin r)`-invariant on `IsFaceInj`
   patterns and agrees with `kernelClass W` on `gridMap hk` outside a set of `lowerMeasure r r`
   measure `< ε`.
-/

open Filter MeasureTheory Topology Finset

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

public section TemplateRepair

/-! ### Compactness bound for hereditary `P`-safety -/

/-- Composing `orderEmbOfFin` with an order embedding equals `orderEmbOfFin` on the mapped
finset. -/
lemma orderEmbOfFin_map_orderEmb {m n r : ℕ} {e : Finset (Fin m)} (he : #e = r)
    (f : Fin m ↪o Fin n) :
    (e.map f.toEmbedding).orderEmbOfFin ((Finset.card_map _).trans he) =
      (e.orderEmbOfFin he).trans f := by
  refine (Finset.orderEmbOfFin_unique' ((Finset.card_map _).trans he) fun a ↦ ?_).symm
  exact Finset.mem_map_of_mem f.toEmbedding (e.orderEmbOfFin_mem he a)

private lemma exists_compactness_bound {r k : ℕ} (hk : 0 < k)
    {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    (hP_hered : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (H : UniformHypergraph r (Fin n)),
      P n H → P m (induceEmb H f)) :
    ∃ M₀ : ℕ, r ≤ M₀ ∧ ∀ T : Template r k,
      (∀ (c : LowerFaces M₀ r → Fin k) (H : UniformHypergraph r (Fin M₀)),
        ConformsTo T c H → P M₀ H) → IsPSafe P T := by
  classical
  have hbad : ∀ T : Template r k, ∃ m : ℕ,
      ¬ IsPSafe P T →
        ∃ (c : LowerFaces m r → Fin k) (H : UniformHypergraph r (Fin m)),
          ConformsTo T c H ∧ ¬ P m H := fun T ↦ by
    by_cases h : IsPSafe P T
    · exact ⟨0, fun hnot ↦ absurd h hnot⟩
    · simp only [isPSafe_iff, not_forall] at h
      rcases h with ⟨m, c, H, hconf, hnotP⟩
      exact ⟨m, fun _ ↦ ⟨c, H, hconf, hnotP⟩⟩
  choose mBad hmBad using hbad
  let M₀ : ℕ := max r ((Finset.univ : Finset (Template r k)).sup mBad)
  refine ⟨M₀, le_max_left _ _, fun T hM₀ ↦ ?_⟩
  by_contra hnotSafe
  obtain ⟨c, H, hconf, hnotP⟩ := hmBad T hnotSafe
  have hm_le : mBad T ≤ M₀ :=
    le_trans (Finset.le_sup (f := mBad) (Finset.mem_univ T)) (le_max_right _ _)
  let emb : Fin (mBad T) ↪o Fin M₀ := Fin.castLEOrderEmb hm_le
  let c' : LowerFaces M₀ r → Fin k := fun S ↦
    if hsub : ∀ v ∈ S.val, v.val < mBad T then
      let S₀ : Finset (Fin (mBad T)) :=
          S.val.attach.image fun v ↦ ⟨v.val.val, hsub v.val v.property⟩
      have hcard : #S₀ = #S.val := by
        have hinj : Function.Injective
            (fun v : {v // v ∈ S.val} ↦ (⟨v.val.val, hsub v.val v.property⟩ : Fin (mBad T))) :=
          fun a b hab ↦ Subtype.ext (Fin.ext (congrArg (fun x : Fin (mBad T) ↦ x.val) hab))
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      c ⟨S₀, hcard ▸ S.property⟩
    else ⟨0, hk⟩
  have hrestrict : ∀ (e : Finset (Fin (mBad T))) (he : #e = r),
      restrictLower (e.map emb.toEmbedding) ((Finset.card_map _).trans he) c' =
        restrictLower e he c := by
    intro e he
    funext S
    simp only [restrictLower_apply, c']
    have hcomp := orderEmbOfFin_map_orderEmb he emb
    have hmap_eq : S.val.map ((e.map emb.toEmbedding).orderEmbOfFin
        ((Finset.card_map _).trans he)).toEmbedding =
        (S.val.map (e.orderEmbOfFin he).toEmbedding).map emb.toEmbedding := by
      rw [hcomp, Finset.map_map]; rfl
    have hsub : ∀ v ∈ S.val.map ((e.map emb.toEmbedding).orderEmbOfFin
        ((Finset.card_map _).trans he)).toEmbedding, v.val < mBad T := by
      intro v hv
      rw [hmap_eq] at hv
      rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
      exact w.isLt
    rw [dite_eq_left hsub]
    congr 1; apply Subtype.ext
    ext w
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, hvw⟩
      rw [hmap_eq] at hv
      rcases Finset.mem_map.mp hv with ⟨w', hw', rfl⟩
      have : w' = w := Fin.ext (congrArg Fin.val hvw)
      rwa [← this]
    · intro hw
      refine ⟨emb w, ?_, Fin.ext rfl⟩
      rw [hmap_eq]; exact Finset.mem_map_of_mem emb.toEmbedding hw
  let H' : UniformHypergraph r (Fin M₀) :=
    { edges := ((Finset.univ : Finset (Fin M₀)).powersetCard r).filter fun e' ↦
        if hsub : ∀ v ∈ e', v.val < mBad T then
          (e'.attach.image fun v ↦ ⟨v.val.val, hsub v.val v.property⟩) ∈ H.edges
        else if he' : #e' = r then T (restrictLower e' he' c') = 1 else False
      edge_card := fun _ he' ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he').1).2 }
  have hconf' : ConformsTo T c' H' := conformsTo_iff.mpr fun e' he' ↦ by
    by_cases hsub : ∀ v ∈ e', v.val < mBad T
    · let e : Finset (Fin (mBad T)) := e'.attach.image fun v ↦ ⟨v.val.val, hsub v.val v.property⟩
      have he_map : e.map emb.toEmbedding = e' := by
        ext v
        simp only [e, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact hw
        · intro hv; exact ⟨⟨v.val, hsub v hv⟩, ⟨v, hv, rfl⟩, Fin.ext rfl⟩
      have he_card : #e = r := by rw [← Finset.card_map emb.toEmbedding, he_map, he']
      have hres : restrictLower e' he' c' = restrictLower e he_card c := by
        have := hrestrict e he_card
        convert this using 2
        exact he_map.symm
      have hmem_iff : e' ∈ H'.edges ↔ e ∈ H.edges := by
        change e' ∈ (((Finset.univ : Finset (Fin M₀)).powersetCard r).filter _) ↔ _
        rw [Finset.mem_filter, Finset.mem_powersetCard, dite_eq_left hsub]
        simp only [Finset.subset_univ, he', and_self, true_and]
        exact Iff.rfl
      rw [hres, hmem_iff]
      exact (conformsTo_iff.mp hconf) e he_card
    · have hmem_iff : e' ∈ H'.edges ↔ T (restrictLower e' he' c') = 1 := by
        change e' ∈ (((Finset.univ : Finset (Fin M₀)).powersetCard r).filter _) ↔ _
        rw [Finset.mem_filter, Finset.mem_powersetCard, dite_eq_right hsub, dite_eq_left he']
        simp only [Finset.subset_univ, he', and_self, true_and]
      rw [hmem_iff]
      exact ⟨fun h0 h1 ↦ by rw [h0] at h1; exact absurd h1 (by decide), id⟩
  have hind : induceEmb H' emb.toEmbedding = H := by
    ext e
    rw [mem_induceEmb_edges]
    change e.map emb.toEmbedding ∈
      (((Finset.univ : Finset (Fin M₀)).powersetCard r).filter _) ↔ _
    rw [Finset.mem_filter, Finset.mem_powersetCard, dite_eq_left]
    swap
    · intro v hv; rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.isLt
    have hsub : ∀ v ∈ e.map emb.toEmbedding, v.val < mBad T := by
      intro v hv; rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.isLt
    have himg : ((e.map emb.toEmbedding).attach.image fun v ↦ ⟨v.val.val, hsub v.val v.property⟩)
        = e := by
      ext w
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨w', hw', rfl⟩, hww'⟩
        have : w' = w := Fin.ext (congrArg Fin.val hww')
        rwa [← this]
      · intro hw; exact ⟨emb w, ⟨w, hw, rfl⟩, Fin.ext rfl⟩
    simp only [Finset.subset_univ, Finset.card_map, true_and]
    rw [himg]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.edge_card e h, h⟩⟩
  have hP' : P M₀ H' := hM₀ c' H' hconf'
  exact hnotP (hind ▸ hP_hered emb.toEmbedding H' hP')

/-! ### Lebesgue density centers and Hypergraph Ramsey template extraction -/

private lemma measure_inter_eq_left_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hB : ∀ᵐ x ∂μ, x ∈ B) : μ (A ∩ B) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun x hx ↦ by
    by_cases hb : x ∈ B
    · exact Or.inl ⟨hx, hb⟩
    · exact Or.inr hb
  have h0 : μ Bᶜ = 0 := ae_iff.mp hB
  calc μ A ≤ μ ((A ∩ B) ∪ Bᶜ) := measure_mono hsub
    _ ≤ μ (A ∩ B) + μ Bᶜ := measure_union_le _ _
    _ = μ (A ∩ B) := by rw [h0, add_zero]

private lemma exists_density_centers {r k : ℕ} (hk : 0 < k)
    {W : (LowerFaces r r → ℝ) → ℝ} (hW_meas : Measurable W)
    {g₀ : Template r k} {η : ℝ} (hη : 0 < η)
    (hg₀ : lowerMeasure r r {u | g₀ (gridMap hk u) ≠ kernelClass W u} < ENNReal.ofReal η) :
    ∃ (x₀ : Fin r × Fin k → ℝ) (badP : Finset (LowerFaces r r → Fin k)),
      (∀ ja, x₀ ja ∈ Set.Ioo ((ja.2 : ℝ) / k) (((ja.2 : ℕ) + 1 : ℝ) / k)) ∧
      (∀ p : LowerFaces r r → Fin k, IsFaceInj p →
        let u₀ : LowerFaces r r → ℝ := fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p S)
        Tendsto (fun δ : ℝ ↦
            volume ({v | kernelClass W v = kernelClass W u₀} ∩ Metric.closedBall u₀ δ) /
              volume (Metric.closedBall u₀ δ)) (𝓝[>] 0) (𝓝 1)) ∧
      (∀ p : LowerFaces r r → Fin k, p ∈ badP ↔
        IsFaceInj p ∧ kernelClass W (fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p S)) ≠ g₀ p) ∧
      ((#badP : ℝ) / (k : ℝ) ^ Fintype.card (LowerFaces r r) < η) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let J := Fin r × Fin k
  let D := LowerFaces r r
  let cellIoo : Fin k → Set ℝ := fun a ↦ Set.Ioo ((a : ℝ) / k) (((a : ℕ) + 1 : ℝ) / k)
  let cellIcc : Fin k → Set ℝ := fun a ↦ Set.Icc ((a : ℝ) / k) (((a : ℕ) + 1 : ℝ) / k)
  have hcell_vol : ∀ a : Fin k, volume (cellIcc a) = ENNReal.ofReal (1 / (k : ℝ)) :=
    fun a ↦ by dsimp only [cellIcc]; rw [Real.volume_Icc]; congr 1; rw [← sub_div]; ring
  have hcell_Ioo_vol : ∀ a : Fin k, volume (cellIoo a) = ENNReal.ofReal (1 / (k : ℝ)) :=
    fun a ↦ by dsimp only [cellIoo]; rw [Real.volume_Ioo]; congr 1; rw [← sub_div]; ring
  let νx : J → Measure ℝ := fun ja ↦ (k : ENNReal) • volume.restrict (cellIcc ja.2)
  have hνx_prob : ∀ ja : J, IsProbabilityMeasure (νx ja) := fun ja ↦ by
    refine ⟨?_⟩
    dsimp only [νx]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      hcell_vol, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hkpos.le,
      mul_one_div_cancel hkpos.ne', ENNReal.ofReal_one]
  let μx : Measure (J → ℝ) := Measure.pi νx
  let evalPat (p : D → Fin k) (x : J → ℝ) : D → ℝ := fun S ↦ x (⟨#S.val, S.property.2⟩, p S)
  have heval_meas : ∀ p, Measurable (evalPat p) := fun p ↦
    measurable_pi_iff.mpr fun S ↦ measurable_pi_apply _
  have heval_map : ∀ p, IsFaceInj p →
      Measure.map (evalPat p) μx =
        (k : ENNReal) ^ Fintype.card D •
          volume.restrict (Set.univ.pi fun S ↦ cellIcc (p S)) := by
    intro p hp
    have hinj : Function.Injective (fun S : D ↦ ((⟨#S.val, S.property.2⟩, p S) : J)) := by
      intro S T hEq
      have h1 : #S.val = #T.val := congrArg (fun z : J ↦ z.1.val) hEq
      have h2 : p S = p T := congrArg Prod.snd hEq
      exact (isFaceInj_iff.mp hp) S T h1 h2
    rw [map_pi_comp_injective _ hinj νx]
    let _ : ∀ S : D, IsFiniteMeasure (volume.restrict (cellIcc (p S))) := fun S ↦
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hcell_vol]
          exact ENNReal.ofReal_lt_top⟩
    rw [measure_pi_smul (k : ENNReal) (ENNReal.natCast_ne_top k), ← Measure.restrict_pi_pi]
    rfl
  -- Full-measure event 1: x ja ∈ cellIoo ja.2 for all ja.
  have hIoo_ae : ∀ᵐ x ∂μx, ∀ ja : J, x ja ∈ cellIoo ja.2 := by
    rw [ae_all_iff]
    intro ja
    have hnull : νx ja (cellIoo ja.2)ᶜ = 0 := by
      dsimp only [νx]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo.compl]
      have hdiff : (cellIoo ja.2)ᶜ ∩ cellIcc ja.2 = cellIcc ja.2 \ cellIoo ja.2 := by
        ext t; simp [Set.mem_sdiff, and_comm]
      rw [hdiff, measure_sdiff Set.Ioo_subset_Icc_self measurableSet_Ioo.nullMeasurableSet
        (by rw [hcell_Ioo_vol]; exact ENNReal.ofReal_ne_top), hcell_vol, hcell_Ioo_vol, tsub_self,
        mul_zero]
    rw [ae_iff]
    change μx {x : J → ℝ | ¬ x ja ∈ cellIoo ja.2} = 0
    have hset : {x : J → ℝ | ¬ x ja ∈ cellIoo ja.2} =
        Set.univ.pi fun jb ↦ if jb = ja then (cellIoo ja.2)ᶜ else Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hx jb; split_ifs with h
        · subst h; exact hx
        · trivial
      · intro h; have hja := h ja; simp only [↓reduceIte] at hja; exact hja
    rw [hset, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ja) (by simp [hnull])
  -- Full-measure event 2: Lebesgue density at evalPat p x for all IsFaceInj p.
  have hvol_dens : ∀ᵐ u ∂(volume : Measure (D → ℝ)),
      Tendsto (fun δ : ℝ ↦
        volume ({v | kernelClass W v = kernelClass W u} ∩ Metric.closedBall u δ) /
          volume (Metric.closedBall u δ)) (𝓝[>] 0) (𝓝 1) := by
    have hkc : Measurable (kernelClass W) := measurable_kernelClass hW_meas
    have hall : ∀ c : Fin 3, ∀ᵐ u ∂(volume : Measure (D → ℝ)),
        kernelClass W u = c →
        Tendsto (fun δ : ℝ ↦
          volume ({v | kernelClass W v = c} ∩ Metric.closedBall u δ) /
            volume (Metric.closedBall u δ)) (𝓝[>] 0) (𝓝 1) := fun c ↦ by
      have hmeas_c : MeasurableSet {v : D → ℝ | kernelClass W v = c} :=
        hkc (measurableSet_singleton c)
      have hd := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
        (μ := (volume : Measure (D → ℝ))) {v | kernelClass W v = c} 0
      rw [ae_restrict_iff' hmeas_c] at hd
      filter_upwards [hd] with u hu huc
      exact (hu huc) (fun _ ↦ u) id tendsto_id (Eventually.of_forall fun _ ↦ by
        simp only [id_eq, zero_mul, Metric.mem_closedBall, dist_self, le_refl])
    filter_upwards [ae_all_iff.mpr hall] with u hu
    exact hu (kernelClass W u) rfl
  have hdens_ae : ∀ᵐ x ∂μx, ∀ p : D → Fin k, IsFaceInj p →
      Tendsto (fun δ : ℝ ↦
        volume ({v | kernelClass W v = kernelClass W (evalPat p x)} ∩
          Metric.closedBall (evalPat p x) δ) /
          volume (Metric.closedBall (evalPat p x) δ)) (𝓝[>] 0) (𝓝 1) := by
    rw [ae_all_iff]
    intro p
    by_cases hp : IsFaceInj p
    · have hqmp : QuasiMeasurePreserving (evalPat p) μx volume := by
        refine ⟨(heval_meas p).aemeasurable, ?_⟩
        rw [heval_map p hp]
        refine Measure.AbsolutelyContinuous.trans
          (Measure.absolutelyContinuous_of_le_smul le_rfl) ?_
        exact Measure.restrict_le_self.absolutelyContinuous
      filter_upwards [hqmp.ae hvol_dens] with x hx _
      exact hx
    · exact Eventually.of_forall fun _ h ↦ absurd h hp
  -- Expected disagreement fraction over IsFaceInj patterns is < η.
  let E_diff : Set (D → ℝ) := {u | g₀ (gridMap hk u) ≠ kernelClass W u}
  have hEdiff_meas : MeasurableSet E_diff :=
    (measurableSet_eq_fun (Measurable.of_discrete.comp (measurable_gridMap hk))
      (measurable_kernelClass hW_meas)).compl
  let badPat (p : D → Fin k) : Set (J → ℝ) := {x | kernelClass W (evalPat p x) ≠ g₀ p}
  have hbad_meas : ∀ p, MeasurableSet (badPat p) := fun p ↦
    ((measurable_kernelClass hW_meas).comp (heval_meas p) (measurableSet_singleton (g₀ p))).compl
  let faceInjFin : Finset (D → Fin k) := Finset.univ.filter IsFaceInj
  have hsum_bad : (∑ p ∈ faceInjFin, μx (badPat p)) <
      (k : ENNReal) ^ Fintype.card D * ENNReal.ofReal η := by
    have hterm : ∀ p ∈ faceInjFin,
        μx (badPat p) ≤ (k : ENNReal) ^ Fintype.card D *
          volume (E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) := by
      intro p hp
      have hp_inj : IsFaceInj p := (Finset.mem_filter.mp hp).2
      have hsub : badPat p ∩ {x | ∀ ja : J, x ja ∈ cellIoo ja.2} ⊆
          evalPat p ⁻¹' (E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) := by
        intro x ⟨hbad, hxIoo⟩
        have hbox : evalPat p x ∈ Set.univ.pi fun S ↦ cellIoo (p S) := fun S _ ↦
          hxIoo (⟨#S.val, S.property.2⟩, p S)
        have hgm : gridMap hk (evalPat p x) = p := by
          funext S; rw [gridMap_apply]
          exact gridCell_eq_of_mem_Ioo hk (hbox S (Set.mem_univ S))
        refine ⟨?_, hbox⟩
        simp only [E_diff, Set.mem_ofPred_eq, hgm]
        exact Ne.symm hbad
      have hμ_eq : μx (badPat p) =
          μx (badPat p ∩ {x | ∀ ja : J, x ja ∈ cellIoo ja.2}) :=
        (measure_inter_eq_left_of_ae hIoo_ae).symm
      rw [hμ_eq]
      calc μx (badPat p ∩ {x | ∀ ja : J, x ja ∈ cellIoo ja.2})
          ≤ μx (evalPat p ⁻¹' (E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S))) :=
            measure_mono hsub
        _ = Measure.map (evalPat p) μx (E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) := by
            rw [Measure.map_apply (heval_meas p)
              (hEdiff_meas.inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo))]
        _ = (k : ENNReal) ^ Fintype.card D *
              volume.restrict (Set.univ.pi fun S ↦ cellIcc (p S))
                (E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) := by
            rw [heval_map p hp_inj, smul_apply, smul_eq_mul]
        _ ≤ (k : ENNReal) ^ Fintype.card D *
              volume (E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) := by
            gcongr; exact Measure.restrict_le_self
    have hdisj : Set.PairwiseDisjoint (faceInjFin : Set (D → Fin k))
        (fun p ↦ E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) := by
      intro p _ q _ hpq
      rw [Function.onFun, Set.disjoint_left]
      intro u ⟨_, hu_p⟩ ⟨_, hu_q⟩
      apply hpq; funext S
      have h1 := gridCell_eq_of_mem_Ioo hk (hu_p S (Set.mem_univ S))
      have h2 := gridCell_eq_of_mem_Ioo hk (hu_q S (Set.mem_univ S))
      exact h1.symm.trans h2
    have hunion_sub : (⋃ p ∈ faceInjFin, E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) ⊆
        E_diff ∩ Set.univ.pi (fun _ : D ↦ Set.Icc (0 : ℝ) 1) := by
      intro u hu
      rcases Set.mem_iUnion.mp hu with ⟨p, hp⟩
      rcases Set.mem_iUnion.mp hp with ⟨_, huE, huB⟩
      refine ⟨huE, fun S _ ↦ ?_⟩
      have hS := huB S (Set.mem_univ S)
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) hS.1.le, ?_⟩
      have hle : (((p S : ℕ) + 1 : ℝ) / k) ≤ 1 := by
        rw [div_le_one hkpos]; exact_mod_cast Nat.succ_le_of_lt (p S).isLt
      exact hS.2.le.trans hle
    have hpow_ne0 : (k : ENNReal) ^ Fintype.card D ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hk.ne')
    have hpow_ne_top : (k : ENNReal) ^ Fintype.card D ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
    calc (∑ p ∈ faceInjFin, μx (badPat p))
        ≤ ∑ p ∈ faceInjFin, (k : ENNReal) ^ Fintype.card D *
            volume (E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) :=
          Finset.sum_le_sum hterm
      _ = (k : ENNReal) ^ Fintype.card D *
            ∑ p ∈ faceInjFin, volume (E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) := by
          rw [Finset.mul_sum]
      _ = (k : ENNReal) ^ Fintype.card D *
            volume (⋃ p ∈ faceInjFin, E_diff ∩ Set.univ.pi fun S ↦ cellIoo (p S)) := by
          rw [measure_biUnion_finset hdisj fun p _ ↦
            hEdiff_meas.inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
      _ ≤ (k : ENNReal) ^ Fintype.card D *
            volume (E_diff ∩ Set.univ.pi (fun _ : D ↦ Set.Icc (0 : ℝ) 1)) := by
          gcongr
      _ = (k : ENNReal) ^ Fintype.card D * lowerMeasure r r E_diff := by
          rw [lowerMeasure_eq_volume_restrict, Measure.restrict_apply hEdiff_meas]
      _ < (k : ENNReal) ^ Fintype.card D * ENNReal.ofReal η := by
          rw [mul_comm, mul_comm ((k : ENNReal) ^ Fintype.card D)]
          exact ENNReal.mul_lt_mul_left hpow_ne0 hpow_ne_top hg₀
  -- Convert expected count into existence of a good point x₀.
  let countBad (x : J → ℝ) : ℕ :=
    #(Finset.univ.filter fun p : D → Fin k ↦
      IsFaceInj p ∧ kernelClass W (evalPat p x) ≠ g₀ p)
  have hlint : ∫⁻ x, (countBad x : ENNReal) ∂μx = ∑ p ∈ faceInjFin, μx (badPat p) := by
    have hfun : (fun x ↦ (countBad x : ENNReal)) =
        fun x ↦ ∑ p ∈ faceInjFin, (badPat p).indicator (fun _ ↦ (1 : ENNReal)) x := by
      funext x
      have hfilt : Finset.univ.filter (fun p : D → Fin k ↦
            IsFaceInj p ∧ kernelClass W (evalPat p x) ≠ g₀ p) =
          faceInjFin.filter fun p ↦ x ∈ badPat p := by
        ext p; simp [faceInjFin, badPat]
      have hcnt : countBad x = #(faceInjFin.filter fun p ↦ x ∈ badPat p) :=
        congrArg Finset.card hfilt
      rw [hcnt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hx : x ∈ badPat p
      · simp [hx]
      · simp [hx]
    rw [hfun, lintegral_finsetSum _ fun p _ ↦ measurable_const.indicator (hbad_meas p)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [lintegral_indicator (hbad_meas p), setLIntegral_one]
  have hgood_pos :
      0 < μx {x | (countBad x : ℝ) / (k : ℝ) ^ Fintype.card D < η} := by
    by_contra h0
    have hzero : μx {x | (countBad x : ℝ) / (k : ℝ) ^ Fintype.card D < η} = 0 :=
      le_antisymm (not_lt.mp h0) zero_le
    have hge_ae : ∀ᵐ x ∂μx,
        (k : ENNReal) ^ Fintype.card D * ENNReal.ofReal η ≤ (countBad x : ENNReal) := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hzero
      simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
      have hpow_pos : (0 : ℝ) < (k : ℝ) ^ Fintype.card D := pow_pos hkpos _
      rw [div_lt_iff₀ hpow_pos, mul_comm]
      have hx' : (countBad x : ENNReal) <
          ENNReal.ofReal ((k : ℝ) ^ Fintype.card D * η) := by
        rwa [ENNReal.ofReal_mul hpow_pos.le, ENNReal.ofReal_pow hkpos.le, ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_natCast] at hx'
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hpow_pos hη)).mp hx'
    have hle_int : (k : ENNReal) ^ Fintype.card D * ENNReal.ofReal η ≤
        ∫⁻ x, (countBad x : ENNReal) ∂μx := by
      calc (k : ENNReal) ^ Fintype.card D * ENNReal.ofReal η
          = ∫⁻ _x, (k : ENNReal) ^ Fintype.card D * ENNReal.ofReal η ∂μx := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ x, (countBad x : ENNReal) ∂μx := lintegral_mono_ae hge_ae
    rw [hlint] at hle_int
    exact not_lt_of_ge hle_int hsum_bad
  have hne : ({x | (countBad x : ℝ) / (k : ℝ) ^ Fintype.card D < η} ∩
      ({x | ∀ ja : J, x ja ∈ cellIoo ja.2} ∩
        {x | ∀ p : D → Fin k, IsFaceInj p →
          Tendsto (fun δ : ℝ ↦
            volume ({v | kernelClass W v = kernelClass W (evalPat p x)} ∩
              Metric.closedBall (evalPat p x) δ) /
              volume (Metric.closedBall (evalPat p x) δ)) (𝓝[>] 0) (𝓝 1)})).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hfull : ∀ᵐ x ∂μx, x ∈ ({x | ∀ ja : J, x ja ∈ cellIoo ja.2} ∩
        {x | ∀ p : D → Fin k, IsFaceInj p →
          Tendsto (fun δ : ℝ ↦
            volume ({v | kernelClass W v = kernelClass W (evalPat p x)} ∩
              Metric.closedBall (evalPat p x) δ) /
              volume (Metric.closedBall (evalPat p x) δ)) (𝓝[>] 0) (𝓝 1)}) :=
      hIoo_ae.and hdens_ae
    have h0 := measure_inter_eq_left_of_ae (A := {x | (countBad x : ℝ) /
      (k : ℝ) ^ Fintype.card D < η}) hfull
    rw [hemp, measure_empty] at h0
    exact hgood_pos.ne' h0.symm
  rcases hne with ⟨x₀, hx_cnt, hx_Ioo, hx_dens⟩
  refine ⟨x₀, Finset.univ.filter (fun p : D → Fin k ↦
      IsFaceInj p ∧ kernelClass W (evalPat p x₀) ≠ g₀ p),
    hx_Ioo, hx_dens,
    fun p ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalPat]; exact Iff.rfl,
    hx_cnt⟩

/-- **Existence of a `P`-safe Symmetric Discretized Template**: for every hereditary class `P`,
symmetric Borel kernel `W : (LowerFaces r r → ℝ) → ℝ` satisfying the forbidden subhypergraph
property `hW_forb`, and `ε > 0`, there exist a grid size `k > 0` and a `P`-safe template
`T : Template r k` that is `Equiv.Perm (Fin r)`-invariant on arity-wise injective patterns and
agrees with `kernelClass W` on `gridMap hk` outside a set of `lowerMeasure r r`-measure `< ε`. -/
theorem exists_pSafe_template {r : ℕ}
    {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    (hP_hered : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (H : UniformHypergraph r (Fin n)),
      P n H → P m (induceEmb H f))
    {W : (LowerFaces r r → ℝ) → ℝ}
    (hW_meas : Measurable W)
    (hW_sym : ∀ (π : Equiv.Perm (Fin r)) u, W (reindexLower π u) = W u)
    (hW_forb : ∀ (m : ℕ) (F : UniformHypergraph r (Fin m)), ¬ P m F →
      ∀ᵐ z ∂(lowerMeasure m r),
        ∃ (e : Finset (Fin m)) (he : #e = r),
          (e ∈ F.edges ∧ W (restrictLower e he z) = 0) ∨
          (e ∉ F.edges ∧ W (restrictLower e he z) = 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (hk : 0 < k) (T : Template r k),
      IsPSafe P T ∧
      (∀ (π : Equiv.Perm (Fin r)) (p : LowerFaces r r → Fin k),
        IsFaceInj p → T (reindexLower π p) = T p) ∧
      lowerMeasure r r
        {u | ¬ IsFaceInj (gridMap hk u) ∨ T (gridMap hk u) ≠ kernelClass W u} <
          ENNReal.ofReal ε := by
  classical
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((Fintype.card (LowerFaces r r) : ℝ) ^ 2 / (ε / 4))
  obtain ⟨k, hk, g₀, hkK₀, hg₀⟩ :=
    exists_grid_approx (measurable_kernelClass hW_meas) hε4 (max 1 K₀)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnotInj_lt :
      lowerMeasure r r {u | ¬ IsFaceInj (gridMap hk u)} < ENNReal.ofReal (ε / 4) := by
    refine lt_of_le_of_lt (lowerMeasure_not_isFaceInj_le hk) ?_
    refine (ENNReal.ofReal_lt_ofReal_iff hε4).mpr ?_
    have hk_gt : (Fintype.card (LowerFaces r r) : ℝ) ^ 2 / (ε / 4) < (k : ℝ) :=
      hK₀.trans_le (by exact_mod_cast (le_max_right 1 K₀).trans hkK₀)
    rwa [div_lt_iff₀ hkpos, ← div_lt_iff₀' hε4]
  obtain ⟨x₀, badP, hx₀_Ioo, hx₀_dens, hbadP_iff, hx₀_cnt⟩ :=
    exists_density_centers hk hW_meas hε4 hg₀
  obtain ⟨M₀, hrM₀, hM₀⟩ := exists_compactness_bound hk hP_hered
  obtain ⟨R, hRamsey⟩ := Finset.exists_isHypergraphRamsey r (fun _ : Template r k ↦ M₀)
  -- Choose δ > 0 small enough for all (j, a) and all IsFaceInj p.
  let J := Fin r × Fin k
  let D := LowerFaces r r
  let Npair : ℕ := R.choose r * k ^ Fintype.card D + 1
  have hNpair_pos : (0 : ℝ) < (Npair : ℝ) := by positivity
  let η₂ : ℝ := 1 / (2 * (Npair : ℝ))
  have hη₂ : 0 < η₂ := by positivity
  have hδ_ja : ∀ ja : J, ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall (x₀ ja) δ ⊆
        Set.Icc ((ja.2 : ℝ) / k) (((ja.2 : ℕ) + 1 : ℝ) / k) := by
    intro ja
    have hIoo := hx₀_Ioo ja
    let δ := min (x₀ ja - (ja.2 : ℝ) / k) ((((ja.2 : ℕ) + 1 : ℝ) / k) - x₀ ja) / 2
    have hδ : 0 < δ := by
      dsimp only [δ]
      have h1 : 0 < x₀ ja - (ja.2 : ℝ) / k := sub_pos.mpr hIoo.1
      have h2 : 0 < (((ja.2 : ℕ) + 1 : ℝ) / k) - x₀ ja := sub_pos.mpr hIoo.2
      exact half_pos (lt_min h1 h2)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    have hle1 : δ ≤ x₀ ja - (ja.2 : ℝ) / k := by
      have h1 := min_le_left (x₀ ja - (ja.2 : ℝ) / k) ((((ja.2 : ℕ) + 1 : ℝ) / k) - x₀ ja)
      have h2 : 0 < x₀ ja - (ja.2 : ℝ) / k := sub_pos.mpr hIoo.1
      dsimp only [δ]; linarith
    have hle2 : δ ≤ (((ja.2 : ℕ) + 1 : ℝ) / k) - x₀ ja := by
      have h1 := min_le_right (x₀ ja - (ja.2 : ℝ) / k) ((((ja.2 : ℕ) + 1 : ℝ) / k) - x₀ ja)
      have h2 : 0 < (((ja.2 : ℕ) + 1 : ℝ) / k) - x₀ ja := sub_pos.mpr hIoo.2
      dsimp only [δ]; linarith
    exact ⟨by linarith, by linarith⟩
  have hδ_pat : ∀ p : D → Fin k, ∃ δ : ℝ, 0 < δ ∧
      (IsFaceInj p → ∀ d : ℝ, 0 < d → d ≤ δ →
        let u₀ : D → ℝ := fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p S)
        volume ({v | kernelClass W v ≠ kernelClass W u₀} ∩ Metric.closedBall u₀ d) /
          volume (Metric.closedBall u₀ d) ≤ ENNReal.ofReal η₂) := by
    intro p
    by_cases hp : IsFaceInj p
    · let u₀ : D → ℝ := fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p S)
      have htend := hx₀_dens p hp
      have hlt1 : 1 - ENNReal.ofReal η₂ < 1 :=
        ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hη₂).ne'
      have hev := (tendsto_order.mp htend).1 _ hlt1
      rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
      refine ⟨δ / 2, by linarith, fun _ d hd hdd ↦ ?_⟩
      have hd_mem : d ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) := by
        refine ⟨?_, hd⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]; linarith
      have hgood_gt := hball hd_mem
      have hvol_pos : volume (Metric.closedBall u₀ d) ≠ 0 := by
        rw [Real.volume_pi_closedBall u₀ hd.le]
        exact (ENNReal.ofReal_pos.mpr (pow_pos (by linarith) _)).ne'
      have hvol_top : volume (Metric.closedBall u₀ d) ≠ ⊤ := by
        rw [Real.volume_pi_closedBall u₀ hd.le]; exact ENNReal.ofReal_ne_top
      have hS_meas : MeasurableSet {v : D → ℝ | kernelClass W v = kernelClass W u₀} :=
        measurable_kernelClass hW_meas (measurableSet_singleton _)
      have hpart :
          volume ({v | kernelClass W v = kernelClass W u₀} ∩ Metric.closedBall u₀ d) +
          volume ({v | kernelClass W v ≠ kernelClass W u₀} ∩ Metric.closedBall u₀ d) =
          volume (Metric.closedBall u₀ d) := by
        rw [← measure_union]
        · congr 1; ext v; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          tauto
        · rw [Set.disjoint_left]; intro v ⟨h1, _⟩ ⟨h2, _⟩; exact h2 h1
        · exact hS_meas.compl.inter measurableSet_closedBall
      have hdiv_add :
          volume ({v | kernelClass W v = kernelClass W u₀} ∩ Metric.closedBall u₀ d) /
            volume (Metric.closedBall u₀ d) +
          volume ({v | kernelClass W v ≠ kernelClass W u₀} ∩ Metric.closedBall u₀ d) /
            volume (Metric.closedBall u₀ d) = 1 := by
        rw [← ENNReal.add_div, hpart, ENNReal.div_self hvol_pos hvol_top]
      have hle_sub : 1 - ENNReal.ofReal η₂ ≤
          volume ({v | kernelClass W v = kernelClass W u₀} ∩ Metric.closedBall u₀ d) /
            volume (Metric.closedBall u₀ d) := hgood_gt.le
      have hη₂_le1 : ENNReal.ofReal η₂ ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [η₂, Npair]
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (R.choose r * k ^ Fintype.card D + 1 : ℕ) := by
          exact_mod_cast Nat.succ_pos _
        linarith
      have hsum_le : (1 - ENNReal.ofReal η₂) +
          volume ({v | kernelClass W v ≠ kernelClass W u₀} ∩ Metric.closedBall u₀ d) /
            volume (Metric.closedBall u₀ d) ≤ 1 := by
        calc _ ≤ volume ({v | kernelClass W v = kernelClass W u₀} ∩
                    Metric.closedBall u₀ d) / volume (Metric.closedBall u₀ d) +
                volume ({v | kernelClass W v ≠ kernelClass W u₀} ∩
                    Metric.closedBall u₀ d) / volume (Metric.closedBall u₀ d) :=
              add_le_add hle_sub le_rfl
          _ = 1 := hdiv_add
      have h1 : (1 - ENNReal.ofReal η₂) + ENNReal.ofReal η₂ = 1 :=
        tsub_add_cancel_of_le hη₂_le1
      have hsum_le' : (1 - ENNReal.ofReal η₂) +
          volume ({v | kernelClass W v ≠ kernelClass W u₀} ∩ Metric.closedBall u₀ d) /
            volume (Metric.closedBall u₀ d) ≤ (1 - ENNReal.ofReal η₂) + ENNReal.ofReal η₂ :=
        hsum_le.trans_eq h1.symm
      exact (ENNReal.add_le_add_iff_left
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp hsum_le'
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hp⟩
  choose δ₁ hδ₁_pos hδ₁_sub using hδ_ja
  choose δ₂ hδ₂_pos hδ₂_bd using hδ_pat
  have hneD : (Finset.univ : Finset (D → Fin k)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
  let δ : ℝ :=
    min (if hJ : (Finset.univ : Finset J).Nonempty then
          (Finset.univ : Finset J).inf' hJ δ₁ else 1)
        ((Finset.univ : Finset (D → Fin k)).inf' hneD δ₂)
  have hδ_pos : 0 < δ := by
    refine lt_min ?_ ((Finset.lt_inf'_iff hneD).mpr fun p _ ↦ hδ₂_pos p)
    split_ifs with hJ
    · exact (Finset.lt_inf'_iff hJ).mpr fun ja _ ↦ hδ₁_pos ja
    · exact zero_lt_one
  have hδ_le₁ : ∀ ja : J, δ ≤ δ₁ ja := fun ja ↦ by
    refine (min_le_left _ _).trans ?_
    have hJ : (Finset.univ : Finset J).Nonempty := ⟨ja, Finset.mem_univ ja⟩
    simp only [hJ, ↓reduceDIte]
    exact Finset.inf'_le δ₁ (Finset.mem_univ ja)
  have hδ_le₂ : ∀ p : D → Fin k, δ ≤ δ₂ p := fun p ↦
    (min_le_right _ _).trans (Finset.inf'_le δ₂ (Finset.mem_univ p))
  have hball_sub_Icc01 : ∀ ja : J, Metric.closedBall (x₀ ja) δ ⊆ Set.Icc (0 : ℝ) 1 := by
    intro ja t ht
    have hmem := hδ₁_sub ja (Metric.closedBall_subset_closedBall (hδ_le₁ ja) ht)
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) hmem.1, ?_⟩
    have hle : (((ja.2 : ℕ) + 1 : ℝ) / k) ≤ 1 := by
      rw [div_le_one hkpos]; exact_mod_cast Nat.succ_le_of_lt ja.2.isLt
    exact hmem.2.trans hle
  -- Build probability measure μz on LowerFaces R r × Fin k → ℝ.
  let ZR := LowerFaces R r × Fin k
  let cδ : ENNReal := (ENNReal.ofReal (2 * δ))⁻¹
  have hcδ_ne_top : cδ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  let νz : ZR → Measure ℝ := fun p ↦
    cδ • volume.restrict (Metric.closedBall (x₀ (⟨#p.1.val, p.1.property.2⟩, p.2)) δ)
  have hνz_prob : ∀ p : ZR, IsProbabilityMeasure (νz p) := fun p ↦ by
    refine ⟨?_⟩
    dsimp only [νz, cδ]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_closedBall]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
  let μz : Measure (ZR → ℝ) := Measure.pi νz
  -- Event 1: for every M₀-subset A ⊆ Fin R, coloring c, and forbidden F on Fin M₀,
  -- z_{A, c} satisfies the forbidden-witness condition (has μz-measure 1).
  let liftFace {m : ℕ} (f : Fin m ↪ Fin R) (S : LowerFaces m r) : LowerFaces R r :=
    ⟨S.val.map f, by rw [Finset.card_map]; exact S.property⟩
  let projAC (A : Finset (Fin R)) (hA : #A = M₀) (c : LowerFaces M₀ r → Fin k)
      (z : ZR → ℝ) : LowerFaces M₀ r → ℝ :=
    fun S ↦ z (liftFace (A.orderEmbOfFin hA).toEmbedding S, c S)
  let _ : Countable (UniformHypergraph r (Fin M₀)) :=
    Function.Injective.countable (f := UniformHypergraph.edges) fun _ _ h ↦ UniformHypergraph.ext h
  have hEvent1 : ∀ᵐ z ∂μz, ∀ (A : Finset (Fin R)) (hA : #A = M₀)
      (c : LowerFaces M₀ r → Fin k) (F : UniformHypergraph r (Fin M₀)), ¬ P M₀ F →
      ∃ (e : Finset (Fin M₀)) (he : #e = r),
        (e ∈ F.edges ∧ W (restrictLower e he (projAC A hA c z)) = 0) ∨
        (e ∉ F.edges ∧ W (restrictLower e he (projAC A hA c z)) = 1) := by
    rw [ae_all_iff]; intro A
    by_cases hA : #A = M₀
    · rw [ae_all_iff]; intro _; rw [ae_all_iff]; intro c; rw [ae_all_iff]; intro F
      by_cases hPF : P M₀ F
      · exact Eventually.of_forall fun _ hnot ↦ absurd hPF hnot
      · have hinj : Function.Injective (fun S : LowerFaces M₀ r ↦
            ((liftFace (A.orderEmbOfFin hA).toEmbedding S, c S) : ZR)) := by
          intro S T hEq
          have h1 : S.val.map (A.orderEmbOfFin hA).toEmbedding =
              T.val.map (A.orderEmbOfFin hA).toEmbedding := congrArg (fun p : ZR ↦ p.1.val) hEq
          exact Subtype.ext ((Finset.mapEmbedding (A.orderEmbOfFin hA).toEmbedding).injective h1)
        have hqmp : QuasiMeasurePreserving (projAC A hA c) μz (lowerMeasure M₀ r) := by
          refine ⟨(measurable_pi_iff.mpr fun S ↦ measurable_pi_apply _).aemeasurable, ?_⟩
          rw [map_pi_comp_injective _ hinj νz]
          let _ : ∀ S : LowerFaces M₀ r, IsFiniteMeasure
              (volume.restrict (Metric.closedBall (x₀ (⟨#S.val, S.property.2⟩, c S)) δ)) := fun S ↦
            ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
                  Real.volume_closedBall]; exact ENNReal.ofReal_lt_top⟩
          have hpi_eq : Measure.pi (fun S : LowerFaces M₀ r ↦
              νz (liftFace (A.orderEmbOfFin hA).toEmbedding S, c S)) =
              cδ ^ Fintype.card (LowerFaces M₀ r) •
                volume.restrict (Set.univ.pi fun S : LowerFaces M₀ r ↦
                  Metric.closedBall (x₀ (⟨#S.val, S.property.2⟩, c S)) δ) := by
            have hfun : (fun S : LowerFaces M₀ r ↦
                νz (liftFace (A.orderEmbOfFin hA).toEmbedding S, c S)) =
                fun S ↦ cδ • volume.restrict
                  (Metric.closedBall (x₀ (⟨#S.val, S.property.2⟩, c S)) δ) := by
              funext S
              dsimp only [νz, liftFace]
              have hcard : (⟨#(S.val.map (A.orderEmbOfFin hA).toEmbedding),
                  by rw [Finset.card_map]; exact S.property.2⟩ : Fin r) = ⟨#S.val, S.property.2⟩ :=
                Fin.ext (Finset.card_map _)
              rw [hcard]
            rw [hfun, measure_pi_smul cδ hcδ_ne_top, ← Measure.restrict_pi_pi]
            rfl
          rw [hpi_eq, lowerMeasure_eq_volume_restrict]
          refine Measure.AbsolutelyContinuous.trans
            (Measure.absolutelyContinuous_of_le_smul le_rfl) ?_
          exact (Measure.restrict_mono
            (Set.pi_mono fun S _ ↦ hball_sub_Icc01 (⟨#S.val, S.property.2⟩, c S))
            le_rfl).absolutelyContinuous
        filter_upwards [hqmp.ae (hW_forb M₀ F hPF)] with z hz _
        exact hz
    · exact Eventually.of_forall fun _ h ↦ absurd h hA
  -- Event 2: for every r-subset e ⊆ Fin R and IsFaceInj p, kernelClass W (u(e, p) z) = c_p.
  let uEP (e : Finset (Fin R)) (he : #e = r) (p : D → Fin k) (z : ZR → ℝ) : D → ℝ :=
    fun S ↦ z (liftFace (e.orderEmbOfFin he).toEmbedding S, p S)
  let Bad2 : Set (ZR → ℝ) :=
    ⋃ e : {e : Finset (Fin R) // #e = r},
      ⋃ p : {p : D → Fin k // IsFaceInj p},
        {z | kernelClass W (uEP e.val e.property p.val z) ≠
          kernelClass W (fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p.val S))}
  have hBad2_lt1 : μz Bad2 < 1 := by
    have hterm : ∀ (e : {e : Finset (Fin R) // #e = r}) (p : {p : D → Fin k // IsFaceInj p}),
        μz {z | kernelClass W (uEP e.val e.property p.val z) ≠
          kernelClass W (fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p.val S))} ≤ ENNReal.ofReal η₂ := by
      intro e p
      let u₀ : D → ℝ := fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p.val S)
      have hinj : Function.Injective (fun S : D ↦
          ((liftFace (e.val.orderEmbOfFin e.property).toEmbedding S, p.val S) : ZR)) := by
        intro S T hEq
        have h1 : S.val.map (e.val.orderEmbOfFin e.property).toEmbedding =
            T.val.map (e.val.orderEmbOfFin e.property).toEmbedding :=
                congrArg (fun q : ZR ↦ q.1.val) hEq
        exact Subtype.ext ((Finset.mapEmbedding
            (e.val.orderEmbOfFin e.property).toEmbedding).injective h1)
      have huEP_meas : Measurable (uEP e.val e.property p.val) :=
        measurable_pi_iff.mpr fun S ↦ measurable_pi_apply _
      have hmap : Measure.map (uEP e.val e.property p.val) μz =
          (volume (Metric.closedBall u₀ δ))⁻¹ •
            volume.restrict (Metric.closedBall u₀ δ) := by
        rw [map_pi_comp_injective _ hinj νz]
        let _ : ∀ S : D, IsFiniteMeasure (volume.restrict (Metric.closedBall (u₀ S) δ)) :=
          fun S ↦ ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_closedBall]; exact ENNReal.ofReal_lt_top⟩
        have hfun : (fun S : D ↦
            νz (liftFace (e.val.orderEmbOfFin e.property).toEmbedding S, p.val S)) =
            fun S ↦ cδ • volume.restrict (Metric.closedBall (u₀ S) δ) := by
          funext S; dsimp only [νz, liftFace, u₀]
          have hcard : (⟨#(S.val.map (e.val.orderEmbOfFin e.property).toEmbedding),
              by rw [Finset.card_map]; exact S.property.2⟩ : Fin r) = ⟨#S.val, S.property.2⟩ :=
            Fin.ext (Finset.card_map _)
          rw [hcard]
        rw [hfun, measure_pi_smul cδ hcδ_ne_top, ← Measure.restrict_pi_pi,
          ← closedBall_pi u₀ hδ_pos.le, Real.volume_pi_closedBall u₀ hδ_pos.le]
        have hcδ_pow : cδ ^ Fintype.card D =
            (ENNReal.ofReal ((2 * δ) ^ Fintype.card D))⁻¹ := by
          dsimp only [cδ]
          rw [ENNReal.ofReal_pow (by linarith), ENNReal.inv_pow]
        rw [hcδ_pow]; rfl
      have hset_meas : MeasurableSet {v : D → ℝ | kernelClass W v ≠ kernelClass W u₀} :=
        (measurable_kernelClass hW_meas (measurableSet_singleton _)).compl
      have hpre_eq : {z | kernelClass W (uEP e.val e.property p.val z) ≠ kernelClass W u₀} =
          uEP e.val e.property p.val ⁻¹' {v | kernelClass W v ≠ kernelClass W u₀} := rfl
      rw [hpre_eq, ← Measure.map_apply huEP_meas hset_meas, hmap, smul_apply, smul_eq_mul,
        Measure.restrict_apply hset_meas, mul_comm, ← div_eq_mul_inv]
      exact hδ₂_bd p.val p.property δ hδ_pos (hδ_le₂ p.val)
    have hcard_e : Fintype.card {e : Finset (Fin R) // #e = r} = R.choose r := by
      have h1 : Fintype.card {e : Finset (Fin R) // #e = r} =
          #((Finset.univ : Finset (Fin R)).powersetCard r) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun e ↦
              ⟨e.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.property⟩⟩
            invFun := fun e ↦ ⟨e.val, (Finset.mem_powersetCard.mp e.property).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcard_p : Fintype.card {p : D → Fin k // IsFaceInj p} ≤ k ^ Fintype.card D := by
      calc Fintype.card {p : D → Fin k // IsFaceInj p}
          ≤ Fintype.card (D → Fin k) := Fintype.card_subtype_le _
        _ = k ^ Fintype.card D := by rw [Fintype.card_fun, Fintype.card_fin]
    calc μz Bad2
        ≤ ∑ e : {e : Finset (Fin R) // #e = r}, ∑ p : {p : D → Fin k // IsFaceInj p},
            μz {z | kernelClass W (uEP e.val e.property p.val z) ≠
              kernelClass W (fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p.val S))} := by
          calc _ ≤ ∑' e : {e : Finset (Fin R) // #e = r},
                μz (⋃ p : {p : D → Fin k // IsFaceInj p},
                  {z | kernelClass W (uEP e.val e.property p.val z) ≠
                    kernelClass W (fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p.val S))}) :=
                        measure_iUnion_le _
            _ = ∑ e : {e : Finset (Fin R) // #e = r},
                μz (⋃ p : {p : D → Fin k // IsFaceInj p},
                  {z | kernelClass W (uEP e.val e.property p.val z) ≠
                    kernelClass W (fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p.val S))}) := tsum_fintype _
            _ ≤ ∑ e : {e : Finset (Fin R) // #e = r},
                ∑ p : {p : D → Fin k // IsFaceInj p},
                  μz {z | kernelClass W (uEP e.val e.property p.val z) ≠
                    kernelClass W (fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p.val S))} :=
              Finset.sum_le_sum fun _ _ ↦ (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _e : {e : Finset (Fin R) // #e = r}, ∑ _p : {p : D → Fin k // IsFaceInj p},
            ENNReal.ofReal η₂ :=
          Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun p _ ↦ hterm e p
      _ = ENNReal.ofReal ((Fintype.card {e : Finset (Fin R) // #e = r} : ℝ) *
            ((Fintype.card {p : D → Fin k // IsFaceInj p} : ℝ) * η₂)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast]
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ < ENNReal.ofReal 1 := by
          refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
          have hprod_le : (Fintype.card {e : Finset (Fin R) // #e = r} : ℝ) *
              (Fintype.card {p : D → Fin k // IsFaceInj p} : ℝ) < (Npair : ℝ) := by
            rw [hcard_e]
            have hle :
                (R.choose r * Fintype.card {p : D → Fin k // IsFaceInj p} : ℕ) < Npair := by
              dsimp only [Npair]
              exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hcard_p)
            exact_mod_cast hle
          dsimp only [η₂]
          calc (Fintype.card {e : Finset (Fin R) // #e = r} : ℝ) *
                  ((Fintype.card {p : D → Fin k // IsFaceInj p} : ℝ) *
                    (1 / (2 * (Npair : ℝ))))
              = ((Fintype.card {e : Finset (Fin R) // #e = r} : ℝ) *
                  (Fintype.card {p : D → Fin k // IsFaceInj p} : ℝ)) /
                  (2 * (Npair : ℝ)) := by ring
            _ < (Npair : ℝ) / (2 * (Npair : ℝ)) :=
                div_lt_div_of_pos_right hprod_le (by positivity)
            _ = 1 / 2 := by field_simp
            _ < 1 := by norm_num
      _ = 1 := ENNReal.ofReal_one
  -- Pick z₀ ∈ Event1 ∩ Bad2ᶜ.
  let Bad1 : Set (ZR → ℝ) :=
    {z | ¬ ∀ (A : Finset (Fin R)) (hA : #A = M₀) (c : LowerFaces M₀ r → Fin k)
      (F : UniformHypergraph r (Fin M₀)), ¬ P M₀ F →
      ∃ (e : Finset (Fin M₀)) (he : #e = r),
        (e ∈ F.edges ∧ W (restrictLower e he (projAC A hA c z)) = 0) ∨
        (e ∉ F.edges ∧ W (restrictLower e he (projAC A hA c z)) = 1)}
  have hz₀_exists : ∃ z₀ : ZR → ℝ, z₀ ∉ Bad2 ∧ z₀ ∉ Bad1 := by
    by_contra hall
    push Not at hall
    have hBad1_null : μz Bad1 = 0 := ae_iff.mp hEvent1
    have huniv : (Set.univ : Set (ZR → ℝ)) ⊆ Bad2 ∪ Bad1 := fun z _ ↦ by
      by_cases hz : z ∈ Bad2
      · exact Or.inl hz
      · exact Or.inr (hall z hz)
    have hle1 : (1 : ENNReal) ≤ μz Bad2 := by
      calc (1 : ENNReal) = μz Set.univ := measure_univ.symm
        _ ≤ μz Bad2 + μz Bad1 := (measure_mono huniv).trans (measure_union_le _ _)
        _ = μz Bad2 := by rw [hBad1_null, add_zero]
    exact not_lt_of_ge hle1 hBad2_lt1
  obtain ⟨z₀, hz₀_2, hz₀_1⟩ := hz₀_exists
  have hz₀_good : ∀ (A : Finset (Fin R)) (hA : #A = M₀) (c : LowerFaces M₀ r → Fin k)
      (F : UniformHypergraph r (Fin M₀)), ¬ P M₀ F →
      ∃ (e : Finset (Fin M₀)) (he : #e = r),
        (e ∈ F.edges ∧ W (restrictLower e he (projAC A hA c z₀)) = 0) ∨
        (e ∉ F.edges ∧ W (restrictLower e he (projAC A hA c z₀)) = 1) :=
    not_not.mp hz₀_1
  -- Apply multicolor Hypergraph Ramsey to Φ(e) p := kernelClass W (uEP e p z₀).
  let Φ : {e : Finset (Fin R) // #e = r} → Template r k :=
    fun e p ↦ kernelClass W (uEP e.val e.property p z₀)
  obtain ⟨T, A, hA, hmono⟩ := (Finset.isHypergraphRamsey_iff.mp hRamsey) Φ
  have hmono' := Finset.isUniformMono_iff.mp hmono
  -- 1. Prove T is P-safe via hM₀ and Event 1.
  have hT_safe : IsPSafe P T := by
    refine hM₀ T fun c H hconf ↦ ?_
    by_contra hnotP
    obtain ⟨e, he, hw⟩ := hz₀_good A hA c H hnotP
    let eR : Finset (Fin R) := e.map (A.orderEmbOfFin hA).toEmbedding
    have heR : #eR = r := (Finset.card_map _).trans he
    have heR_sub : eR ⊆ A := by
      intro v hv; rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
      exact A.orderEmbOfFin_mem hA w
    have hT_eq : T (restrictLower e he c) =
        kernelClass W (restrictLower e he (projAC A hA c z₀)) := by
      have hm := hmono' eR heR heR_sub
      rw [← hm]
      dsimp only [Φ]
      congr 1; funext S
      simp only [uEP, restrictLower_apply, projAC, liftFace]
      have hcomp := orderEmbOfFin_map_orderEmb he (A.orderEmbOfFin hA)
      congr 1; refine Prod.ext (Subtype.ext ?_) rfl
      dsimp only
      rw [hcomp, Finset.map_map]; rfl
    rcases hw with ⟨heH, hW0⟩ | ⟨heH, hW1⟩
    · have h0 : T (restrictLower e he c) = 0 := hT_eq.trans (kernelClass_eq_zero_iff.mpr hW0)
      exact ((conformsTo_iff.mp hconf) e he).1 h0 heH
    · have h1 : T (restrictLower e he c) = 1 := hT_eq.trans (kernelClass_eq_one_iff.mpr hW1)
      exact heH (((conformsTo_iff.mp hconf) e he).2 h1)
  -- 2. On every IsFaceInj p, T p = kernelClass W (evalPat p x₀).
  have hT_inj : ∀ p : D → Fin k, IsFaceInj p →
      T p = kernelClass W (fun S ↦ x₀ (⟨#S.val, S.property.2⟩, p S)) := by
    intro p hp
    obtain ⟨e₀, he₀_sub, he₀_card⟩ := Finset.exists_subset_card_eq (hA ▸ hrM₀)
    have hm := hmono' e₀ he₀_card he₀_sub
    rw [← hm]
    dsimp only [Φ]
    by_contra hne
    exact hz₀_2
      (Set.mem_iUnion.mpr ⟨⟨e₀, he₀_card⟩, Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hne⟩⟩)
  -- 3. Permutation invariance of T on IsFaceInj patterns.
  have hT_sym : ∀ (π : Equiv.Perm (Fin r)) (p : D → Fin k),
      IsFaceInj p → T (reindexLower π p) = T p := by
    intro π p hp
    rw [hT_inj _ (isFaceInj_reindexLower π hp), hT_inj p hp]
    have hre : (fun S : D ↦ x₀ (⟨#S.val, S.property.2⟩, reindexLower π p S)) =
        reindexLower π (fun S : D ↦ x₀ (⟨#S.val, S.property.2⟩, p S)) := by
      funext S
      simp only [reindexLower_apply]
      have hcard : (⟨#S.val, S.property.2⟩ : Fin r) =
          ⟨#(S.val.image π), by rw [Finset.card_image_of_injective _ π.injective]; exact
              S.property.2⟩ :=
        Fin.ext (Finset.card_image_of_injective _ π.injective).symm
      rw [hcard]
    rw [hre, kernelClass_reindexLower hW_sym]
  -- 4. Disagreement measure bound < ε.
  have hbad_lt : lowerMeasure r r
      {u | ¬ IsFaceInj (gridMap hk u) ∨ T (gridMap hk u) ≠ kernelClass W u} <
        ENNReal.ofReal ε := by
    let B₁ : Set (D → ℝ) := {u | ¬ IsFaceInj (gridMap hk u)}
    let B₂ : Set (D → ℝ) :=
      {u | IsFaceInj (gridMap hk u) ∧ T (gridMap hk u) ≠ g₀ (gridMap hk u)}
    let B₃ : Set (D → ℝ) := {u | g₀ (gridMap hk u) ≠ kernelClass W u}
    have hsub : {u : D → ℝ | ¬ IsFaceInj (gridMap hk u) ∨
        T (gridMap hk u) ≠ kernelClass W u} ⊆ B₁ ∪ B₂ ∪ B₃ := by
      intro u hu
      by_cases hi : IsFaceInj (gridMap hk u)
      · by_cases hTg : T (gridMap hk u) = g₀ (gridMap hk u)
        · right
          rcases hu with hni | hne
          · exact absurd hi hni
          · change g₀ (gridMap hk u) ≠ kernelClass W u; rwa [← hTg]
        · exact Or.inl (Or.inr ⟨hi, hTg⟩)
      · exact Or.inl (Or.inl hi)
    have hB₂_lt : lowerMeasure r r B₂ < ENNReal.ofReal (ε / 4) := by
      have hB₂_sub : B₂ ⊆ ⋃ p ∈ badP, gridMap hk ⁻¹' {p} := by
        intro u ⟨hi, hne⟩
        refine Set.mem_iUnion.mpr ⟨gridMap hk u, Set.mem_iUnion.mpr ⟨?_, rfl⟩⟩
        rw [hbadP_iff]
        refine ⟨hi, ?_⟩
        rwa [← hT_inj (gridMap hk u) hi]
      have hcell_meas : ∀ p : D → Fin k,
          lowerMeasure r r (gridMap hk ⁻¹' {p}) =
            ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ Fintype.card D) := fun p ↦ by
        have hpi :
            gridMap hk ⁻¹' {p} = Set.univ.pi fun S : D ↦ gridCell k hk ⁻¹' {p S} := by
          ext u
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff,
            gridMap_apply]
          exact Iff.rfl
        rw [hpi, lowerMeasure_pi]
        simp only [volume_restrict_gridCell_preimage hk, Finset.prod_const, Finset.card_univ]
        dsimp only [D]
        rw [← ENNReal.ofReal_pow (by positivity), one_div_pow]
      calc lowerMeasure r r B₂
          ≤ lowerMeasure r r (⋃ p ∈ badP, gridMap hk ⁻¹' {p}) := measure_mono hB₂_sub
        _ ≤ ∑ p ∈ badP, lowerMeasure r r (gridMap hk ⁻¹' {p}) :=
            measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal ((#badP : ℝ) / (k : ℝ) ^ Fintype.card D) := by
            simp only [hcell_meas, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
        _ < ENNReal.ofReal (ε / 4) := (ENNReal.ofReal_lt_ofReal_iff hε4).mpr hx₀_cnt
    calc lowerMeasure r r {u | ¬ IsFaceInj (gridMap hk u) ∨ T (gridMap hk u) ≠ kernelClass W u}
        ≤ lowerMeasure r r B₁ + lowerMeasure r r B₂ + lowerMeasure r r B₃ :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
      _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hnotInj_lt hB₂_lt) hg₀
      _ < ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hε4.le hε4.le, ← ENNReal.ofReal_add (by linarith) hε4.le]
          exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
  exact ⟨k, hk, T, hT_safe, hT_sym, hbad_lt⟩

end TemplateRepair

end TauCeti.UniformHypergraph.InducedRemoval
