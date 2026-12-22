module

public import PaperLib.MeasureTheory.VectorMeasure.RadonNikodym
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Normed.LEmbedded
import PaperLib.Analysis.Normed.MStructure
import PaperLib.MeasureTheory.Function.BochnerYosidaHewitt
import PaperLib.MeasureTheory.Function.BochnerMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Contractive Bidual Projection on Bochner $L^1(\mu; E)$ via RNP and Yosida--Hewitt

When $(\Omega, \Sigma, \mu)$ is a finite measure space and $E$ is a real Banach space having the
Radon--Nikodým Property (`MeasureTheory.HasRadonNikodymProperty`) and admitting a contractive
projection $Q : E^{**} \to_L E$ (`‖Q‖ ≤ 1`, `Q ∘ J_E = id`), the Bochner space $L^1(\mu; E)$
is $1$-complemented in its continuous bidual $L^1(\mu; E)^{**}$ (Veselý, *Acta Math. Univ.
Comenian. (N.S.)* **66**(1) (1997), Theorem 5.1 at $p = 1$). Moreover, the canonical Yosida--Hewitt
+ Radon--Nikodým projection preserves measurability with respect to any sub-$\sigma$-algebra
$\Sigma' \le \Sigma$ along weak-$*$ closures in $L^1(\mu; E)^{**}$.

## Main declarations

* `MeasureTheory.bochnerL1BidualProj`: contractive linear projection
  `StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) →L[ℝ] Lp E 1 μ`.
* `MeasureTheory.norm_bochnerL1BidualProj_le`: `‖bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP‖ ≤ 1`.
* `MeasureTheory.bochnerL1BidualProj_inclusionInDoubleDual`: left-inverse identity on the canonical
  image `NormedSpace.inclusionInDoubleDual ℝ (Lp E 1 μ) f`.
* `MeasureTheory.bochnerL1BidualProj_mem_lpMeas_of_mem_closure`: if `Φ` lies in the weak-$*$
  closure of `J '' lpMeas E ℝ m' 1 μ` for a sub-$\sigma$-algebra `m' ≤ m0`, then
  `bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP Φ ∈ lpMeas E ℝ m' 1 μ`.

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

universe u v w

/-! ### Additive Vector-Measure Cells and Radon--Nikodým Projection on $L^1(\mu; E)^{**}$ -/

section RadonNikodymProjection

private lemma lp_one_norm_eq_integral {Ω : Type u} {E : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [NormedAddCommGroup E] (f : Lp E 1 μ) :
    ‖f‖ = ∫ ω, ‖f ω‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]

private structure AdditiveCellData {Ω : Type u} {E : Type v} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [NormedAddCommGroup E] where
  cell : ∀ A : Set Ω, MeasurableSet A → E
  hempty : cell ∅ MeasurableSet.empty = 0
  hunion : ∀ {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B),
    Disjoint A B → cell (A ∪ B) (hA.union hB) = cell A hA + cell B hB
  α : ∀ A : Set Ω, MeasurableSet A → ℝ
  hα_nonneg : ∀ {A : Set Ω} (hA : MeasurableSet A), 0 ≤ α A hA
  hα_empty : α ∅ MeasurableSet.empty = 0
  hα_union : ∀ {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B),
    Disjoint A B → α (A ∪ B) (hA.union hB) = α A hA + α B hB
  M : ℝ
  hM : 0 ≤ M
  hα_le : ∀ {A : Set Ω} (hA : MeasurableSet A), α A hA ≤ M
  hα_cont : ∀ ε > 0, ∃ δ > 0, ∀ {A : Set Ω} (hA : MeasurableSet A), μ A < ENNReal.ofReal δ →
    α A hA < ε
  hbound : ∀ {A : Set Ω} (hA : MeasurableSet A), ‖cell A hA‖ ≤ α A hA

private lemma AdditiveCellData.sum_α_biUnion {Ω : Type u} {E : Type v} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] (D : AdditiveCellData μ (E := E)) {ι : Type w}
    (S : Finset ι) {f : ι → Set Ω} (hf : ∀ i ∈ S, MeasurableSet (f i))
    (hdisj : (S : Set ι).PairwiseDisjoint f) :
    ∑ i ∈ S.attach, D.α (f i.val) (hf i.val i.property) =
      D.α (⋃ i ∈ S, f i) (Finset.measurableSet_biUnion S hf) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [D.hα_empty]
  | insert a S ha ih =>
    have hdisj_a : Disjoint (f a) (⋃ i ∈ S, f i) := Set.disjoint_iUnion₂_right.mpr fun b hb ↦
      hdisj (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hb)
        (ne_of_mem_of_not_mem hb ha).symm
    have hmeas_S : MeasurableSet (⋃ i ∈ S, f i) :=
      Finset.measurableSet_biUnion S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have himg : ∑ x ∈ S.attach.image (fun x : {i // i ∈ S} ↦
        (⟨x.val, Finset.mem_insert_of_mem x.property⟩ : {i // i ∈ insert a S})),
          D.α (f x.val) (hf x.val x.property) =
        ∑ x ∈ S.attach, D.α (f x.val) (hf x.val (Finset.mem_insert_of_mem x.property)) :=
      Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), himg,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a S))),
      ← D.hα_union (hf a (Finset.mem_insert_self a S)) hmeas_S hdisj_a]
    congr 1; ext ω; simp

private def AdditiveCellData.toVectorMeasure {Ω : Type u} {E : Type v} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [CompleteSpace E]
    (D : AdditiveCellData μ (E := E)) : MeasureTheory.VectorMeasure Ω E where
  measureOf' A := by classical exact if hA : MeasurableSet A then D.cell A hA else 0
  empty' := by classical simp only [MeasurableSet.empty, ↓reduceDIte, D.hempty]
  not_measurable' _ hA := by classical exact dite_eq_right hA
  m_iUnion' f hf hdisj := by
    classical
    have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
    simp only [hf, hU, ↓reduceDIte]
    have hsum_norm : Summable fun i ↦ ‖D.cell (f i) (hf i)‖ :=
      summable_of_sum_le (c := D.M) (fun _ ↦ norm_nonneg _) fun F ↦
        (Finset.sum_le_sum fun i _ ↦ D.hbound (hf i)).trans <| by
          rw [← Finset.sum_attach F,
            D.sum_α_biUnion F (fun i _ ↦ hf i) (fun i _ j _ hij ↦ hdisj hij)]
          exact D.hα_le _
    let UN : ℕ → Set Ω := fun N ↦ ⋃ i ∈ Finset.range N, f i
    have hUN_meas (N : ℕ) : MeasurableSet (UN N) := Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hfin_sum (N : ℕ) :
        ∑ i ∈ Finset.range N, D.cell (f i) (hf i) = D.cell (UN N) (hUN_meas N) := by
      induction N with
      | zero => simpa [UN] using D.hempty.symm
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisjN : Disjoint (UN N) (f N) :=
          Set.disjoint_iUnion₂_left.mpr fun i hi ↦ hdisj (Finset.mem_range.mp hi).ne
        have hset : UN (N + 1) = UN N ∪ f N := by
          ext ω; simp only [UN, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, mem_union]
          exact ⟨fun ⟨i, hi, hω⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hω⟩) (fun h ↦ Or.inr (h ▸ hω)),
            fun h ↦ h.elim (fun ⟨i, hi, hω⟩ ↦ ⟨i, Or.inl hi, hω⟩) (fun hω ↦ ⟨N, Or.inr rfl, hω⟩)⟩
        rw [← D.hunion (hUN_meas N) (hf N) hdisjN]; congr 1; exact hset.symm
    let RN : ℕ → Set Ω := fun N ↦ (⋃ i, f i) \ UN N
    have hRN_meas (N : ℕ) : MeasurableSet (RN N) := hU.diff (hUN_meas N)
    have hRN_iInter : (⋂ N, RN N) = ∅ := by
      ext ω; simp only [RN, UN, mem_iInter, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false,
        iff_false]
      intro hall; obtain ⟨(i : ℕ), hi⟩ := (hall 0).1
      exact (hall (i + 1)).2 ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩
    have hμ_RN : Tendsto (fun N ↦ μ (RN N)) atTop (𝓝 0) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun N ↦ (hRN_meas N).nullMeasurableSet)
        (fun _ _ hmn ↦ sdiff_subset_sdiff_right
          (Set.biUnion_subset_biUnion_left (Finset.range_mono hmn))) ⟨0, measure_ne_top μ _⟩
      rwa [hRN_iInter, measure_empty] at ht
    have htend : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, D.cell (f i) (hf i))
        atTop (𝓝 (D.cell (⋃ i, f i) hU)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_small⟩ := D.hα_cont ε hε
      obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp hμ_RN) (ENNReal.ofReal (δ / 2))
        (ENNReal.ofReal_pos.mpr (half_pos hδ))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hset : UN N ∪ RN N = ⋃ i, f i :=
        union_sdiff_cancel (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i)
      have h2 :
          D.cell (⋃ i, f i) hU = D.cell (UN N) (hUN_meas N) + D.cell (RN N) (hRN_meas N) := by
        rw [← D.hunion (hUN_meas N) (hRN_meas N) disjoint_sdiff_right]; congr 1; exact hset.symm
      rw [Real.dist_eq, sub_zero, abs_norm, hfin_sum N, norm_sub_rev, h2, add_sub_cancel_left]
      exact (D.hbound (hRN_meas N)).trans_lt (hδ_small (hRN_meas N)
        ((hN₀ N hN).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))))
    exact (tendsto_nhds_unique (Summable.of_norm hsum_norm).hasSum.tendsto_sum_nat htend) ▸
      (Summable.of_norm hsum_norm).hasSum

private lemma AdditiveCellData.apply {Ω : Type u} {E : Type v} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [CompleteSpace E]
    (D : AdditiveCellData μ (E := E)) {A : Set Ω} (hA : MeasurableSet A) :
    D.toVectorMeasure A = D.cell A hA := by
  classical exact dite_eq_left hA

private lemma AdditiveCellData.α_congr {Ω : Type u} {E : Type v} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] (D : AdditiveCellData μ (E := E))
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : A = B) :
    D.α A hA = D.α B hB := by
  subst h; rfl

private lemma AdditiveCellData.ennrealVariation_lt_top {Ω : Type u} {E : Type v}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    [CompleteSpace E] (D : AdditiveCellData μ (E := E)) :
    D.toVectorMeasure.ennrealVariation Set.univ < ⊤ := by
  classical
  rw [MeasureTheory.VectorMeasure.ennrealVariation_apply _ MeasurableSet.univ]
  by_contra! h_top
  have hlt : ENNReal.ofReal D.M < D.toVectorMeasure.variation Set.univ :=
    lt_of_lt_of_le ENNReal.ofReal_lt_top h_top
  obtain ⟨P, _, hP_disj, hP_meas, hP_gt⟩ :=
    MeasureTheory.VectorMeasure.exists_lt_sum_of_lt_variation
      D.toVectorMeasure MeasurableSet.univ hlt
  let emb : P ↪ ℕ := P.equivFin.toEmbedding.trans Fin.valEmbedding
  let S : Finset ℕ := P.attach.map emb
  let f_emb : ℕ → Set Ω := fun k ↦
    if hk : ∃ p : P, emb p = k then (Classical.choose hk).val else ∅
  have hf_emb (k : ℕ) : MeasurableSet (f_emb k) := by
    dsimp [f_emb]; split_ifs with hk
    · exact hP_meas (Classical.choose hk).val (Classical.choose hk).property
    · exact MeasurableSet.empty
  have h_part_eq (p : P) : f_emb (emb p) = p.val := by
    have hk : ∃ q : P, emb q = emb p := ⟨p, rfl⟩
    dsimp [f_emb]; rw [dite_eq_left hk]
    exact congrArg Subtype.val (emb.injective (Classical.choose_spec hk))
  have hdisj_S : (S : Set ℕ).PairwiseDisjoint f_emb := by
    rintro k₁ hk₁ k₂ hk₂ hne
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_map.mp hk₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_map.mp hk₂
    change Disjoint (f_emb (emb p₁)) (f_emb (emb p₂))
    rw [h_part_eq p₁, h_part_eq p₂]
    exact hP_disj p₁.property p₂.property fun h ↦ hne (congrArg emb (Subtype.ext h))
  have hle : ∑ p ∈ P, ‖D.toVectorMeasure p‖ₑ ≤ ENNReal.ofReal D.M := by
    calc ∑ p ∈ P, ‖D.toVectorMeasure p‖ₑ
        = ∑ p ∈ P.attach, ENNReal.ofReal ‖D.cell p.val (hP_meas p.val p.property)‖ := by
          rw [← Finset.sum_attach P fun p ↦ ‖D.toVectorMeasure p‖ₑ]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← ofReal_norm, D.apply (hP_meas p.val p.property)]
      _ ≤ ∑ p ∈ P.attach, ENNReal.ofReal (D.α p.val (hP_meas p.val p.property)) :=
          Finset.sum_le_sum fun p _ ↦ ENNReal.ofReal_le_ofReal (D.hbound (hP_meas p.val p.property))
      _ = ENNReal.ofReal (∑ p ∈ P.attach, D.α p.val (hP_meas p.val p.property)) :=
          (ENNReal.ofReal_sum_of_nonneg fun p _ ↦ D.hα_nonneg _).symm
      _ = ENNReal.ofReal (∑ k ∈ S.attach, D.α (f_emb k.val) (hf_emb k.val)) := by
          congr 1
          rw [Finset.sum_attach S fun k ↦ D.α (f_emb k) (hf_emb k)]
          simp only [S, Finset.sum_map]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact (D.α_congr (hf_emb (emb p)) (hP_meas p.val p.property) (h_part_eq p)).symm
      _ = ENNReal.ofReal (D.α (⋃ k ∈ S, f_emb k)
            (Finset.measurableSet_biUnion S fun k _ ↦ hf_emb k)) := by
          rw [D.sum_α_biUnion S (fun k _ ↦ hf_emb k) hdisj_S]
      _ ≤ ENNReal.ofReal D.M := ENNReal.ofReal_le_ofReal (D.hα_le _)
  exact not_lt_of_ge hle hP_gt

private lemma AdditiveCellData.eq_zero_of_measure_eq_zero {Ω : Type u} {E : Type v}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    [CompleteSpace E] (D : AdditiveCellData μ (E := E)) {A : Set Ω}
    (hA : MeasurableSet A) (hμA : μ A = 0) : D.toVectorMeasure A = 0 := by
  refine norm_le_zero_iff.mp ((D.apply hA).symm ▸ D.hbound hA |>.trans
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_))
  obtain ⟨δ, hδ, hδ_small⟩ := D.hα_cont ε hε
  linarith [hδ_small hA (by simpa [hμA] using ENNReal.ofReal_pos.mpr hδ)]

section CellBidual

variable {Ω : Type u} {E : Type v} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dual functional on `Lp E 1 μ` induced by integrating `ℓ : StrongDual ℝ E`. -/
private def evalUnivDual (ℓ : StrongDual ℝ E) : StrongDual ℝ (Lp E 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ω, ℓ (f ω) ∂μ
      map_add' := fun f g ↦ by
        rw [← integral_add (ℓ.integrable_comp (L1.integrable_coeFn f))
          (ℓ.integrable_comp (L1.integrable_coeFn g))]
        refine integral_congr_ae <| (Lp.coeFn_add f g).mono fun ω hω ↦ ?_
        dsimp only; rw [hω, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae <| (Lp.coeFn_smul c f).mono fun ω hω ↦ ?_
        dsimp only; rw [hω, Pi.smul_apply, map_smul, smul_eq_mul] }
    ‖ℓ‖ fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, lp_one_norm_eq_integral, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono (ℓ.integrable_comp (L1.integrable_coeFn f)).norm
          ((L1.integrable_coeFn f).norm.const_mul ‖ℓ‖) fun ω ↦ ℓ.le_opNorm (f ω))

private lemma evalUnivDual_apply (ℓ : StrongDual ℝ E) (f : Lp E 1 μ) :
    evalUnivDual μ ℓ f = ∫ ω, ℓ (f ω) ∂μ := rfl

private lemma evalUnivDual_add (ℓ₁ ℓ₂ : StrongDual ℝ E) :
    evalUnivDual μ (ℓ₁ + ℓ₂) = evalUnivDual μ ℓ₁ + evalUnivDual μ ℓ₂ := by
  ext f; simp only [evalUnivDual_apply, add_apply]
  exact integral_add (ℓ₁.integrable_comp (L1.integrable_coeFn f))
    (ℓ₂.integrable_comp (L1.integrable_coeFn f))

private lemma evalUnivDual_smul (c : ℝ) (ℓ : StrongDual ℝ E) :
    evalUnivDual μ (c • ℓ) = c • evalUnivDual μ ℓ := by
  ext f; simp only [evalUnivDual_apply, smul_apply, smul_eq_mul, ← integral_const_mul]

private lemma norm_evalUnivDual_le (ℓ : StrongDual ℝ E) : ‖evalUnivDual μ ℓ‖ ≤ ‖ℓ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg ℓ) _

private def evalSetDual (B : Set Ω) (ℓ : StrongDual ℝ E) : StrongDual ℝ (Lp E 1 μ) :=
  (evalUnivDual μ ℓ).comp (bochnerL1Indicator E μ B)

private lemma evalSetDual_apply {B : Set Ω} (hB : MeasurableSet B) (ℓ : StrongDual ℝ E)
    (f : Lp E 1 μ) :
    evalSetDual μ B ℓ f = ∫ ω in B, ℓ (f ω) ∂μ := by
  change evalUnivDual μ ℓ (bochnerL1Indicator E μ B f) = _
  rw [evalUnivDual_apply, ← integral_indicator hB]
  refine integral_congr_ae <| (bochnerL1Indicator_coeFn E μ hB f).mono fun ω hω ↦ ?_
  dsimp only; rw [hω]; by_cases hm : ω ∈ B <;> simp [hm]

private lemma norm_sum_evalSetDual_le_one {ι : Type w} (S : Finset ι)
    {B : ι → Set Ω} (hB : ∀ i ∈ S, MeasurableSet (B i))
    (hdisj : (S : Set ι).PairwiseDisjoint B) (ℓ : ι → StrongDual ℝ E)
    (hℓ : ∀ i ∈ S, ‖ℓ i‖ ≤ 1) :
    ‖∑ i ∈ S, evalSetDual μ (B i) (ℓ i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, sum_apply, Real.norm_eq_abs, lp_one_norm_eq_integral]
  have hterm (i : ι) (hi : i ∈ S) :
      |evalSetDual μ (B i) (ℓ i) f| ≤ ∫ ω in B i, ‖f ω‖ ∂μ := by
    rw [evalSetDual_apply μ (hB i hi)]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (ℓ i |>.integrable_comp (L1.integrable_coeFn f)).norm.integrableOn
      (L1.integrable_coeFn f).norm.integrableOn (hB i hi) fun ω _ ↦ ?_)
    exact ((ℓ i).le_opNorm (f ω)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hℓ i hi))
  have hsum_le : |∑ i ∈ S, evalSetDual μ (B i) (ℓ i) f| ≤ ∑ i ∈ S, ∫ ω in B i, ‖f ω‖ ∂μ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hunion : ∑ i ∈ S, ∫ ω in B i, ‖f ω‖ ∂μ = ∫ ω in ⋃ i ∈ S, B i, ‖f ω‖ ∂μ :=
    (MeasureTheory.integral_biUnion_finset S (fun i hi ↦ hB i hi) hdisj
      (fun _ _ ↦ (L1.integrable_coeFn f).norm.integrableOn)).symm
  refine hsum_le.trans (hunion ▸ ?_)
  exact setIntegral_le_integral (L1.integrable_coeFn f).norm (ae_of_all _ fun _ ↦ norm_nonneg _)

/-- Bidual cell `ℓ ↦ (bochnerL1BidualMul E μ B Ψ) (evalUnivDual μ ℓ)` in `E**`. -/
private def cellBidual (Ψ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) (B : Set Ω) :
    StrongDual ℝ (StrongDual ℝ E) :=
  LinearMap.mkContinuous
    { toFun := fun ℓ ↦ (bochnerL1BidualMul E μ B Ψ) (evalUnivDual μ ℓ)
      map_add' := fun ℓ₁ ℓ₂ ↦ by rw [evalUnivDual_add, map_add]
      map_smul' := fun c ℓ ↦ by rw [RingHom.id_apply, smul_eq_mul, evalUnivDual_smul, map_smul,
        smul_eq_mul] }
    ‖bochnerL1BidualMul E μ B Ψ‖ fun ℓ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact ((bochnerL1BidualMul E μ B Ψ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_evalUnivDual_le μ ℓ) (norm_nonneg _))

private lemma cellBidual_apply (Ψ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) (B : Set Ω)
    (ℓ : StrongDual ℝ E) :
    cellBidual μ Ψ B ℓ = Ψ (evalSetDual μ B ℓ) := by
  change (bochnerL1BidualMul E μ B Ψ) (evalUnivDual μ ℓ) = _
  rw [bochnerL1BidualMul_apply]; rfl

private lemma norm_cellBidual_le (Ψ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) (B : Set Ω) :
    ‖cellBidual μ Ψ B‖ ≤ ‖bochnerL1BidualMul E μ B Ψ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private lemma cellBidual_add_left (Ψ₁ Ψ₂ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))
    (B : Set Ω) :
    cellBidual μ (Ψ₁ + Ψ₂) B = cellBidual μ Ψ₁ B + cellBidual μ Ψ₂ B := by
  ext ℓ; simp [cellBidual_apply]

private lemma cellBidual_smul_left (c : ℝ) (Ψ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))
    (B : Set Ω) :
    cellBidual μ (c • Ψ) B = c • cellBidual μ Ψ B := by
  ext ℓ; simp [cellBidual_apply]

private lemma exists_unit_lt_apply_real {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : StrongDual ℝ Z) {η : ℝ} (hη : 0 < η) : ∃ x : Z, ‖x‖ ≤ 1 ∧ ‖T‖ - η < T x := by
  have hex : ∃ x : Z, ‖x‖ ≤ 1 ∧ ‖T‖ - η < ‖T x‖ := by
    by_contra hall; push Not at hall
    have hη_le : 0 ≤ ‖T‖ - η := by have := hall 0 (by simp); simp at this; linarith
    have hle : ‖T‖ ≤ ‖T‖ - η := ContinuousLinearMap.opNorm_le_bound T hη_le fun x ↦ by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hu1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
            inv_mul_cancel₀ hx_pos.ne']
        have h1 := hall (‖x‖⁻¹ • x) hu1
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_le_iff₀ hx_pos] at h1
        linarith
    linarith
  obtain ⟨x, hx, hTx⟩ := hex
  rw [Real.norm_eq_abs] at hTx
  rcases le_or_gt 0 (T x) with h0 | h0
  · exact ⟨x, hx, by rwa [abs_of_nonneg h0] at hTx⟩
  · exact ⟨-x, by rwa [norm_neg], by rw [map_neg]; rwa [abs_of_neg h0] at hTx⟩

private lemma norm_le_of_forall_setIntegral_eq_Q_cellBidual [IsFiniteMeasure μ] [CompleteSpace E]
    (Q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hQ_norm : ‖Q‖ ≤ 1)
    (Ψ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) (g : Lp E 1 μ)
    (hg_eq : ∀ A : Set Ω, MeasurableSet A →
      ∫ ω in A, g ω ∂μ = Q (cellBidual μ Ψ A)) :
    ‖g‖ ≤ ‖Ψ‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.mp
    (Lp.simpleFunc.denseRange (E := E) (μ := μ) ENNReal.one_ne_top) g (ε / 3) (by positivity)
  rw [dist_eq_norm] at hs
  let s₀ : SimpleFunc Ω E := Lp.simpleFunc.toSimpleFunc s
  have hs_ae : (s : Ω → E) =ᵐ[μ] s₀ := (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
  let rng := s₀.range
  let A : E → Set Ω := fun y ↦ s₀ ⁻¹' {y}
  have hA_meas : ∀ y ∈ rng, MeasurableSet (A y) := fun y _ ↦ s₀.measurableSet_preimage {y}
  have hA_disj : (rng : Set E).PairwiseDisjoint A := fun y₁ _ y₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hA_cov : ⋃ y ∈ rng, A y = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, A, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    exact ⟨s₀ ω, s₀.mem_range_self ω, rfl⟩
  have hs_norm_eq : ‖(s : Lp E 1 μ)‖ = ∑ y ∈ rng, ‖∫ ω in A y, s₀ ω ∂μ‖ := by
    rw [lp_one_norm_eq_integral μ (s : Lp E 1 μ),
      integral_congr_ae (hs_ae.mono fun ω hω ↦ congrArg norm hω), ← setIntegral_univ, ← hA_cov,
      MeasureTheory.integral_biUnion_finset rng hA_meas hA_disj
        (fun _ _ ↦ (s₀.integrable_of_isFiniteMeasure).norm.integrableOn)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hconst : ∫ ω in A y, s₀ ω ∂μ = μ.real (A y) • y := by
      calc ∫ ω in A y, s₀ ω ∂μ = ∫ _ω in A y, y ∂μ :=
            setIntegral_congr_ae (s₀.measurableSet_preimage {y})
              (ae_of_all _ fun ω hω ↦ hω)
        _ = μ.real (A y) • y := by rw [setIntegral_const]
    have hnorm_c : ∫ ω in A y, ‖s₀ ω‖ ∂μ = μ.real (A y) * ‖y‖ := by
      calc ∫ ω in A y, ‖s₀ ω‖ ∂μ = ∫ _ω in A y, ‖y‖ ∂μ :=
            setIntegral_congr_ae (s₀.measurableSet_preimage {y})
              (ae_of_all _ fun ω hω ↦ congrArg norm hω)
        _ = μ.real (A y) * ‖y‖ := by rw [setIntegral_const, smul_eq_mul]
    rw [hconst, hnorm_c, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have herr_sum : ∑ y ∈ rng, ‖∫ ω in A y, s₀ ω ∂μ - ∫ ω in A y, g ω ∂μ‖ < ε / 3 := by
    have hle : ∑ y ∈ rng, ‖∫ ω in A y, s₀ ω ∂μ - ∫ ω in A y, g ω ∂μ‖ ≤
        ∑ y ∈ rng, ∫ ω in A y, ‖s₀ ω - g ω‖ ∂μ := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← integral_sub s₀.integrable_of_isFiniteMeasure.integrableOn
        (L1.integrable_coeFn g).integrableOn]
      exact norm_integral_le_integral_norm _
    have hint_sg : Integrable (fun ω ↦ ‖s₀ ω - g ω‖) μ :=
      (s₀.integrable_of_isFiniteMeasure.sub (L1.integrable_coeFn g)).norm
    have heq_univ : ∑ y ∈ rng, ∫ ω in A y, ‖s₀ ω - g ω‖ ∂μ = ∫ ω, ‖s₀ ω - g ω‖ ∂μ := by
      rw [← MeasureTheory.integral_biUnion_finset rng hA_meas hA_disj
        (fun _ _ ↦ hint_sg.integrableOn), hA_cov, setIntegral_univ]
    have heq_norm : ∫ ω, ‖s₀ ω - g ω‖ ∂μ = ‖g - (s : Lp E 1 μ)‖ := by
      rw [lp_one_norm_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g (s : Lp E 1 μ), hs_ae] with ω hsub hsω
      rw [hsub, Pi.sub_apply, hsω, norm_sub_rev]
    linarith [hle.trans_eq (heq_univ.trans heq_norm)]
  let η : ℝ := (ε / 3) / (rng.card + 1 : ℝ)
  have hη : 0 < η := by positivity
  choose ℓ hℓ_norm hℓ_gt using fun y : E ↦ exists_unit_lt_apply_real (cellBidual μ Ψ (A y)) hη
  have hsum_cell : ∑ y ∈ rng, ‖Q (cellBidual μ Ψ (A y))‖ ≤ ‖Ψ‖ + ε / 3 := by
    have h1 : ∑ y ∈ rng, ‖Q (cellBidual μ Ψ (A y))‖ ≤ ∑ y ∈ rng, ‖cellBidual μ Ψ (A y)‖ :=
      Finset.sum_le_sum fun y _ ↦
        (Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ_norm)
    have h2 : ∑ y ∈ rng, ‖cellBidual μ Ψ (A y)‖ ≤
        ∑ y ∈ rng, (Ψ (evalSetDual μ (A y) (ℓ y)) + η) :=
      Finset.sum_le_sum fun y _ ↦ by linarith [hℓ_gt y, cellBidual_apply μ Ψ (A y) (ℓ y)]
    have h3 : (∑ y ∈ rng, Ψ (evalSetDual μ (A y) (ℓ y))) ≤ ‖Ψ‖ := by
      rw [← map_sum]
      exact (Real.le_norm_self _).trans <| (Ψ.le_opNorm _).trans <|
        mul_le_of_le_one_right (norm_nonneg Ψ)
          (norm_sum_evalSetDual_le_one μ rng hA_meas hA_disj ℓ fun y _ ↦ hℓ_norm y)
    have h4 : (rng.card : ℝ) * η ≤ ε / 3 := by
      dsimp only [η]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have htri_s : ‖(s : Lp E 1 μ)‖ ≤
      ∑ y ∈ rng, (‖∫ ω in A y, s₀ ω ∂μ - ∫ ω in A y, g ω ∂μ‖ + ‖∫ ω in A y, g ω ∂μ‖) := by
    rw [hs_norm_eq]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    simpa [sub_add_cancel] using norm_add_le (∫ ω in A y, s₀ ω ∂μ - ∫ ω in A y, g ω ∂μ)
      (∫ ω in A y, g ω ∂μ)
  rw [Finset.sum_add_distrib] at htri_s
  have hsum_g : ∑ y ∈ rng, ‖∫ ω in A y, g ω ∂μ‖ = ∑ y ∈ rng, ‖Q (cellBidual μ Ψ (A y))‖ :=
    Finset.sum_congr rfl fun y hy ↦ by rw [hg_eq (A y) (hA_meas y hy)]
  have hg_le_s : ‖g‖ ≤ ‖g - (s : Lp E 1 μ)‖ + ‖(s : Lp E 1 μ)‖ := by
    simpa [sub_add_cancel] using norm_add_le (g - (s : Lp E 1 μ)) (s : Lp E 1 μ)
  linarith

omit [NormedSpace ℝ E] in
private lemma exists_pos_setIntegral_norm_lt_lp [IsFiniteMeasure μ]
    (f : Lp E 1 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {B : Set Ω}, MeasurableSet B → μ.real B < δ → ∫ ω in B, ‖f ω‖ ∂μ < ε := by
  set u : Ω → ℝ := fun ω ↦ ‖f ω‖
  have hu_int : Integrable u μ := (L1.integrable_coeFn f).norm
  let a : ℕ → Ω → ℝ := fun n ω ↦ min (u ω) (n : ℝ)
  have ha_meas (n : ℕ) : AEStronglyMeasurable (a n) μ :=
    hu_int.aestronglyMeasurable.inf aestronglyMeasurable_const
  have ha_le (n : ℕ) (ω : Ω) : 0 ≤ a n ω ∧ a n ω ≤ u ω :=
    ⟨le_min (norm_nonneg _) (Nat.cast_nonneg n), min_le_left _ _⟩
  have ha_int (n : ℕ) : Integrable (a n) μ :=
    hu_int.mono' (ha_meas n) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (ha_le n ω).1]; exact (ha_le n ω).2)
  have htend : Tendsto (fun n : ℕ ↦ ∫ ω, a n ω ∂μ) atTop (𝓝 (∫ ω, u ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence u ha_meas hu_int
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (ha_le n ω).1]; exact (ha_le n ω).2)
      (Eventually.of_forall fun ω ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge (u ω)
        exact tendsto_atTop_of_eventually_const fun n hn ↦
          min_eq_left (hN.trans (Nat.cast_le.mpr hn)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  have htail : ∫ ω, (u ω - a N ω) ∂μ < ε / 2 := by
    have hd := hN N le_rfl
    rwa [dist_comm, Real.dist_eq, ← integral_sub hu_int (ha_int N),
      abs_of_nonneg (integral_nonneg fun ω ↦ sub_nonneg.mpr (ha_le N ω).2)] at hd
  refine ⟨(ε / 2) / ((N : ℝ) + 1), by positivity, fun {B} hB hμB ↦ ?_⟩
  have hsub_int : Integrable (fun ω ↦ u ω - a N ω) μ := hu_int.sub (ha_int N)
  have h1 : ∫ ω in B, u ω ∂μ ≤ ∫ ω in B, ((N : ℝ) + (u ω - a N ω)) ∂μ :=
    setIntegral_mono_on hu_int.integrableOn ((integrable_const (N : ℝ)).add hsub_int).integrableOn
      hB fun ω _ ↦ by linarith [min_le_right (u ω) (N : ℝ)]
  have h2 : ∫ ω in B, (u ω - a N ω) ∂μ ≤ ∫ ω, (u ω - a N ω) ∂μ :=
    setIntegral_le_integral hsub_int (ae_of_all _ fun ω ↦ sub_nonneg.mpr (ha_le N ω).2)
  rw [integral_add (integrable_const (N : ℝ)).integrableOn hsub_int.integrableOn] at h1
  have hconst : ∫ _ω in B, (N : ℝ) ∂μ < ε / 2 := by
    rw [setIntegral_const, smul_eq_mul]
    have hm := mul_lt_mul_of_pos_right hμB (show (0 : ℝ) < (N : ℝ) + 1 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hm
    nlinarith [measureReal_nonneg (μ := μ) (s := B)]
  linarith

variable [IsFiniteMeasure μ] [CompleteSpace E]

private lemma exists_bochnerL1BidualProj_rep
    (Q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hQ_norm : ‖Q‖ ≤ 1)
    (hRNP : MeasureTheory.HasRadonNikodymProperty.{0, v, u} ℝ E)
    (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) :
    ∃ g : Lp E 1 μ, ∀ A : Set Ω, MeasurableSet A →
      ∫ ω in A, g ω ∂μ = Q (cellBidual μ (bochnerL1BidualCAProj E μ Φ) A) := by
  let D : AdditiveCellData μ (E := E) :=
    { cell := fun A _ ↦ Q (cellBidual μ (bochnerL1BidualCAProj E μ Φ) A)
      hempty := by
        have hc : cellBidual μ (bochnerL1BidualCAProj E μ Φ) ∅ = 0 := by
          ext ℓ; simp [cellBidual_apply, evalSetDual, bochnerL1Indicator_empty]
        rw [hc, map_zero]
      hunion := fun {A B} hA hB hAB ↦ by
        have hc : cellBidual μ (bochnerL1BidualCAProj E μ Φ) (A ∪ B) =
            cellBidual μ (bochnerL1BidualCAProj E μ Φ) A +
              cellBidual μ (bochnerL1BidualCAProj E μ Φ) B := by
          ext ℓ
          rw [cellBidual_apply, add_apply, cellBidual_apply, cellBidual_apply]
          change (bochnerL1BidualCAProj E μ Φ) ((evalUnivDual μ ℓ).comp
              (bochnerL1Indicator E μ (A ∪ B))) =
            (bochnerL1BidualCAProj E μ Φ) ((evalUnivDual μ ℓ).comp (bochnerL1Indicator E μ A)) +
              (bochnerL1BidualCAProj E μ Φ) ((evalUnivDual μ ℓ).comp (bochnerL1Indicator E μ B))
          rw [bochnerL1Indicator_disjoint_union E μ hA hB hAB, ContinuousLinearMap.comp_add,
            map_add]
        rw [hc, map_add]
      α := fun A _ ↦ ‖bochnerL1BidualMul E μ A (bochnerL1BidualCAProj E μ Φ)‖
      hα_nonneg := fun _ ↦ norm_nonneg _
      hα_empty := by simp [bochnerL1BidualMul_empty]
      hα_union := fun hA hB hAB ↦
        norm_bochnerL1BidualMul_union E μ (bochnerL1BidualCAProj E μ Φ) hA hB hAB
      M := ‖bochnerL1BidualCAProj E μ Φ‖
      hM := norm_nonneg _
      hα_le := fun hA ↦ (isLProjection_bochnerL1BidualMul E μ hA).norm_smul_le _
      hα_cont := fun ε hε ↦ (mem_bochnerL1BidualCA_iff E μ).mp
        (bochnerL1BidualCAProj_mem E μ Φ) ε hε
      hbound := fun _ ↦ (Q.le_opNorm _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) hQ_norm).trans (norm_cellBidual_le μ _ _) }
  obtain ⟨g₀, hg₀_int, hg₀_eq⟩ := hRNP.exists_integrable_eq_setIntegral μ D.toVectorMeasure
    D.ennrealVariation_lt_top fun A hA hμA ↦ D.eq_zero_of_measure_eq_zero hA hμA
  let gMem : MemLp g₀ 1 μ := memLp_one_iff_integrable.mpr hg₀_int
  let g : Lp E 1 μ := gMem.toLp g₀
  refine ⟨g, fun A hA ↦ ?_⟩
  have h1 : ∫ ω in A, g ω ∂μ = ∫ ω in A, g₀ ω ∂μ :=
    setIntegral_congr_ae hA (gMem.coeFn_toLp.mono fun ω hω _ ↦ hω)
  rw [h1, ← hg₀_eq A hA, D.apply hA]

/-- Contractive linear projection `L^1(μ; E)** →L[ℝ] L^1(μ; E)` constructed via Yosida--Hewitt
extraction and Radon--Nikodým differentiation from a contractive projection `Q : E** →L[ℝ] E`
(Veselý 1997, Theorem 5.1 at `p = 1`). -/
def bochnerL1BidualProj
    (Q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hQ_norm : ‖Q‖ ≤ 1)
    (_hQ_inv : ∀ x : E, Q (NormedSpace.inclusionInDoubleDual ℝ E x) = x)
    (hRNP : MeasureTheory.HasRadonNikodymProperty.{0, v, u} ℝ E) :
    StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) →L[ℝ] Lp E 1 μ :=
  let raw : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) → Lp E 1 μ := fun Φ ↦
    Classical.choose (exists_bochnerL1BidualProj_rep μ Q hQ_norm hRNP Φ)
  have hraw (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) (A : Set Ω) (hA : MeasurableSet A) :
      ∫ ω in A, raw Φ ω ∂μ = Q (cellBidual μ (bochnerL1BidualCAProj E μ Φ) A) :=
    Classical.choose_spec (exists_bochnerL1BidualProj_rep μ Q hQ_norm hRNP Φ) A hA
  LinearMap.mkContinuous
    { toFun := raw
      map_add' := fun Φ₁ Φ₂ ↦ Lp.ext <| Integrable.ae_eq_of_forall_setIntegral_eq
        (raw (Φ₁ + Φ₂) : Ω → E) ((raw Φ₁ + raw Φ₂ : Lp E 1 μ) : Ω → E)
        (L1.integrable_coeFn _) (L1.integrable_coeFn _)
        fun A hA _ ↦ by
          have h_add : ((raw Φ₁ + raw Φ₂ : Lp E 1 μ) : Ω → E) =ᵐ[μ]
              fun ω ↦ raw Φ₁ ω + raw Φ₂ ω := Lp.coeFn_add (raw Φ₁) (raw Φ₂)
          have h_rhs : ∫ ω in A, (raw Φ₁ + raw Φ₂ : Lp E 1 μ) ω ∂μ =
              (∫ ω in A, raw Φ₁ ω ∂μ) + ∫ ω in A, raw Φ₂ ω ∂μ :=
            (setIntegral_congr_ae hA (h_add.mono fun ω hω _ ↦ hω)).trans <|
              integral_add (L1.integrable_coeFn _).integrableOn
                (L1.integrable_coeFn _).integrableOn
          rw [h_rhs, hraw (Φ₁ + Φ₂) A hA, hraw Φ₁ A hA, hraw Φ₂ A hA, map_add,
            cellBidual_add_left, map_add]
      map_smul' := fun c Φ ↦ Lp.ext <| Integrable.ae_eq_of_forall_setIntegral_eq
        (raw (c • Φ) : Ω → E) ((c • raw Φ : Lp E 1 μ) : Ω → E)
        (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun A hA _ ↦ by
          have h_smul : ((c • raw Φ : Lp E 1 μ) : Ω → E) =ᵐ[μ] fun ω ↦ c • raw Φ ω :=
            Lp.coeFn_smul c (raw Φ)
          have h_rhs : ∫ ω in A, (c • raw Φ : Lp E 1 μ) ω ∂μ = c • ∫ ω in A, raw Φ ω ∂μ :=
            (setIntegral_congr_ae hA (h_smul.mono fun ω hω _ ↦ hω)).trans
              (integral_smul c (raw Φ : Ω → E))
          rw [h_rhs, hraw (c • Φ) A hA, hraw Φ A hA, map_smul, cellBidual_smul_left, map_smul] }
    1 fun Φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      exact (norm_le_of_forall_setIntegral_eq_Q_cellBidual μ Q hQ_norm
        (bochnerL1BidualCAProj E μ Φ) (raw Φ) (hraw Φ)).trans
        (norm_bochnerL1BidualCAProj_le E μ Φ)

private lemma setIntegral_bochnerL1BidualProj
    (Q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hQ_norm : ‖Q‖ ≤ 1)
    (hQ_inv : ∀ x : E, Q (NormedSpace.inclusionInDoubleDual ℝ E x) = x)
    (hRNP : MeasureTheory.HasRadonNikodymProperty.{0, v, u} ℝ E)
    (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω in A, bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP Φ ω ∂μ =
      Q (cellBidual μ (bochnerL1BidualCAProj E μ Φ) A) :=
  Classical.choose_spec (exists_bochnerL1BidualProj_rep μ Q hQ_norm hRNP Φ) A hA

/-- `bochnerL1BidualProj` has operator norm at most `1`. -/
theorem norm_bochnerL1BidualProj_le
    (Q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hQ_norm : ‖Q‖ ≤ 1)
    (hQ_inv : ∀ x : E, Q (NormedSpace.inclusionInDoubleDual ℝ E x) = x)
    (hRNP : MeasureTheory.HasRadonNikodymProperty.{0, v, u} ℝ E) :
    ‖bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦ ?_
  rw [one_mul]
  exact (norm_le_of_forall_setIntegral_eq_Q_cellBidual μ Q hQ_norm
    (bochnerL1BidualCAProj E μ Φ) _ fun _ hA ↦
      setIntegral_bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP Φ hA).trans
    (norm_bochnerL1BidualCAProj_le E μ Φ)

/-- `bochnerL1BidualProj` acts as a left inverse to
`NormedSpace.inclusionInDoubleDual ℝ (Lp E 1 μ)`. -/
@[simp]
theorem bochnerL1BidualProj_inclusionInDoubleDual
    (Q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hQ_norm : ‖Q‖ ≤ 1)
    (hQ_inv : ∀ x : E, Q (NormedSpace.inclusionInDoubleDual ℝ E x) = x)
    (hRNP : MeasureTheory.HasRadonNikodymProperty.{0, v, u} ℝ E) (f : Lp E 1 μ) :
    bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP
      (NormedSpace.inclusionInDoubleDual ℝ (Lp E 1 μ) f) = f := by
  let J := NormedSpace.inclusionInDoubleDual ℝ (Lp E 1 μ)
  have hca : J f ∈ bochnerL1BidualCA E μ := (mem_bochnerL1BidualCA_iff E μ).mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hδ_small⟩ := exists_pos_setIntegral_norm_lt_lp μ f hε
    refine ⟨δ, hδ, fun {B} hB hμB ↦ ?_⟩
    have hid : bochnerL1BidualMul E μ B (J f) = J (bochnerL1Indicator E μ B f) := by
      ext ψ; rw [bochnerL1BidualMul_apply]; rfl
    rw [hid]
    change ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := Lp E 1 μ)
      (bochnerL1Indicator E μ B f)‖ < ε
    rw [(NormedSpace.inclusionInDoubleDualLi ℝ (E := Lp E 1 μ)).norm_map,
      lp_one_norm_eq_integral]
    have heq : ∫ ω, ‖bochnerL1Indicator E μ B f ω‖ ∂μ = ∫ ω in B, ‖f ω‖ ∂μ := by
      rw [← integral_indicator hB]
      refine integral_congr_ae <| (bochnerL1Indicator_coeFn E μ hB f).mono fun ω hω ↦ ?_
      dsimp only; rw [hω]; by_cases hm : ω ∈ B <;> simp [hm]
    have hμB_real : μ.real B < δ := by
      rw [Measure.real, ← ENNReal.ofReal_lt_ofReal_iff hδ,
        ENNReal.ofReal_toReal (measure_ne_top μ B)]
      exact hμB
    exact heq ▸ hδ_small hB hμB_real
  have hca_eq : bochnerL1BidualCAProj E μ (J f) = J f :=
    bochnerL1BidualCAProj_eq_of_decomp E μ hca (by rw [sub_self]; exact zero_mem _)
  refine Lp.ext <| Integrable.ae_eq_of_forall_setIntegral_eq _ f
    (L1.integrable_coeFn _) (L1.integrable_coeFn f) fun A hA _ ↦ ?_
  rw [setIntegral_bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP (J f) hA, hca_eq]
  have hcell : cellBidual μ (J f) A =
      NormedSpace.inclusionInDoubleDual ℝ E (∫ ω in A, f ω ∂μ) := by
    ext ℓ
    rw [cellBidual_apply]
    change evalSetDual μ A ℓ f = ℓ (∫ ω in A, f ω ∂μ)
    rw [evalSetDual_apply μ hA ℓ f, ℓ.integral_comp_comm (L1.integrable_coeFn f).integrableOn]
  rw [hcell, hQ_inv]

end CellBidual

end RadonNikodymProjection

/-! ### Sub-$\sigma$-Algebra Weak-$*$ Closure Invariance -/

section SubSigmaAlgebraInvariance

variable {Ω : Type u} {E : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma lp_trim_one_norm_eq_integral {Ω : Type u} {F : Type*} [NormedAddCommGroup F]
    {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] (μ : Measure Ω) (hm' : m' ≤ m0)
    (v : Lp F 1 (μ.trim hm')) :
    ‖v‖ = ∫ ω, ‖v ω‖ ∂μ := by
  have hv_sm : StronglyMeasurable[m'] (v : Ω → F) :=
    @Lp.stronglyMeasurable Ω F m' 1 (μ.trim hm') _ v
  rw [@lp_one_norm_eq_integral Ω F m' (μ.trim hm') _ v, ← integral_trim hm' hv_sm.norm]

private lemma condExp_indicator_smul_integral_trim {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm' : m' ≤ m0)
    (A : Set Ω) (hA : MeasurableSet[m0] A) (u : Lp F 1 (μ.trim hm')) :
    let φ : Ω → ℝ := μ[A.indicator (fun _ ↦ (1 : ℝ)) | m']
    ∫ ω in A, u ω ∂μ = ∫ ω, φ ω • u ω ∂μ := by
  intro φ
  have : IsFiniteMeasure (μ.trim hm') :=
    ⟨by rw [trim_measurableSet_eq hm' MeasurableSet.univ]; exact measure_lt_top μ univ⟩
  have hφ_nonneg : 0 ≤ᵐ[μ] φ := condExp_nonneg (ae_of_all _ fun ω ↦ by
    by_cases hω : ω ∈ A <;> simp [hω])
  have hφ_le_one : φ ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
    have h1 := condExp_mono (m := m') (m₀ := m0) (μ := μ)
      ((integrable_const (1 : ℝ)).indicator hA)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
    rwa [condExp_const (m₀ := m0) hm' (1 : ℝ)] at h1
  have hφ_abs_le : ∀ᵐ ω ∂μ, |φ ω| ≤ 1 := by
    filter_upwards [hφ_nonneg, hφ_le_one] with ω h0 h1
    rw [Pi.zero_apply] at h0
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hφ_meas : AEStronglyMeasurable φ μ :=
    ((stronglyMeasurable_condExp (m := m') (m₀ := m0) (μ := μ)
      (f := A.indicator (fun _ ↦ (1 : ℝ)))).mono hm').aestronglyMeasurable
  let T1 : Lp F 1 (μ.trim hm') →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ ω in A, v ω ∂μ
        map_add' := fun v₁ v₂ ↦ by
          have hv1 : Integrable (v₁ : Ω → F) μ :=
            MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn v₁)
          have hv2 : Integrable (v₂ : Ω → F) μ :=
            MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn v₂)
          rw [← integral_add hv1.integrableOn hv2.integrableOn]
          refine setIntegral_congr_ae hA ?_
          filter_upwards [ae_eq_of_ae_eq_trim (Lp.coeFn_add v₁ v₂)] with ω hω _
          rw [hω, Pi.add_apply]
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply, ← integral_smul]
          refine setIntegral_congr_ae hA ?_
          filter_upwards [ae_eq_of_ae_eq_trim (Lp.coeFn_smul c v)] with ω hω _
          rw [hω, Pi.smul_apply] }
      1 fun v ↦ by
        rw [one_mul, lp_trim_one_norm_eq_integral μ hm' v]
        exact (norm_integral_le_integral_norm _).trans <|
          setIntegral_le_integral (MeasureTheory.integrable_of_integrable_trim hm'
            (L1.integrable_coeFn v)).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
  let T2 : Lp F 1 (μ.trim hm') →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ ω, φ ω • v ω ∂μ
        map_add' := fun v₁ v₂ ↦ by
          have hv1 : Integrable (v₁ : Ω → F) μ :=
            MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn v₁)
          have hv2 : Integrable (v₂ : Ω → F) μ :=
            MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn v₂)
          have h1 : Integrable (fun ω ↦ φ ω • v₁ ω) μ :=
            hv1.norm.mono' (hφ_meas.smul hv1.aestronglyMeasurable)
              (hφ_abs_le.mono fun ω hω ↦ by
                rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hω)
          have h2 : Integrable (fun ω ↦ φ ω • v₂ ω) μ :=
            hv2.norm.mono' (hφ_meas.smul hv2.aestronglyMeasurable)
              (hφ_abs_le.mono fun ω hω ↦ by
                rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hω)
          rw [← integral_add h1 h2]
          refine integral_congr_ae ?_
          filter_upwards [ae_eq_of_ae_eq_trim (Lp.coeFn_add v₁ v₂)] with ω hω
          rw [hω, Pi.add_apply, smul_add]
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply, ← integral_smul]
          refine integral_congr_ae ?_
          filter_upwards [ae_eq_of_ae_eq_trim (Lp.coeFn_smul c v)] with ω hω
          rw [hω, Pi.smul_apply, smul_comm] }
      1 fun v ↦ by
        have hv : Integrable (v : Ω → F) μ :=
          MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn v)
        have h1 : Integrable (fun ω ↦ φ ω • v ω) μ :=
          hv.norm.mono' (hφ_meas.smul hv.aestronglyMeasurable)
            (hφ_abs_le.mono fun ω hω ↦ by
              rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hω)
        rw [one_mul, lp_trim_one_norm_eq_integral μ hm' v]
        exact (norm_integral_le_integral_norm _).trans <|
          integral_mono_ae h1.norm hv.norm (hφ_abs_le.mono fun ω hω ↦ by
            dsimp only; rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) hω)
  have hT : T1 u = T2 u := by
    induction u using Lp.induction ENNReal.one_ne_top with
    | @indicatorConst c C hC hμC =>
      change ∫ ω in A, (indicatorConstLp 1 hC hμC.ne c : Ω → F) ω ∂μ =
        ∫ ω, φ ω • (indicatorConstLp 1 hC hμC.ne c : Ω → F) ω ∂μ
      have hae : (indicatorConstLp 1 hC hμC.ne c : Ω → F) =ᵐ[μ] C.indicator (fun _ ↦ c) :=
        ae_eq_of_ae_eq_trim
          (indicatorConstLp_coeFn (p := 1) (hs := hC) (hμs := hμC.ne) (c := c))
      have hL : ∫ ω in A, (indicatorConstLp 1 hC hμC.ne c : Ω → F) ω ∂μ = μ.real (A ∩ C) • c := by
        rw [setIntegral_congr_ae hA (hae.mono fun ω hω _ ↦ hω), ← integral_indicator hA]
        have heq : A.indicator (C.indicator (fun _ ↦ c)) = (A ∩ C).indicator (fun _ ↦ c) := by
          ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ C <;> simp [h1, h2]
        rw [heq, integral_indicator (hA.inter (hm' C hC)), setIntegral_const]
      have hR : ∫ ω, φ ω • (indicatorConstLp 1 hC hμC.ne c : Ω → F) ω ∂μ =
          (∫ ω in C, φ ω ∂μ) • c := by
        rw [integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω])]
        have heq : (fun ω ↦ φ ω • C.indicator (fun _ ↦ c) ω) =
            C.indicator (fun ω ↦ φ ω • c) := by
          ext ω; by_cases hω : ω ∈ C <;> simp [hω]
        rw [heq, integral_indicator (hm' C hC), integral_smul_const]
      rw [hL, hR, setIntegral_condExp hm' ((integrable_const (1 : ℝ)).indicator hA) hC,
        setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm]
    | add _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | isClosed => exact isClosed_eq T1.continuous T2.continuous
  exact hT

private def trimInclusionL1 {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) (hm' : m' ≤ m0) :
    Lp E 1 (μ.trim hm') →L[ℝ] Lp E 1 μ :=
  (lpMeas E ℝ m' 1 μ).subtypeL.comp
    (lpMeasToLpTrimLie (F := E) (𝕜 := ℝ) (m := m') (m0 := m0) (p := 1) (μ := μ)
      hm').symm.toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace E] in
private lemma trimInclusionL1_mem {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) (hm' : m' ≤ m0) (h' : Lp E 1 (μ.trim hm')) :
    trimInclusionL1 μ hm' h' ∈ lpMeas E ℝ m' 1 μ :=
  ((lpMeasToLpTrimLie (F := E) (𝕜 := ℝ) (m := m') (m0 := m0) (p := 1) (μ := μ)
    hm').symm h').property

omit [CompleteSpace E] in
private lemma trimInclusionL1_ae {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) (hm' : m' ≤ m0) (h' : Lp E 1 (μ.trim hm')) :
    (trimInclusionL1 μ hm' h' : Ω → E) =ᵐ[μ] (h' : Ω → E) :=
  lpTrimToLpMeas_ae_eq (𝕜 := ℝ) hm' h'

omit [CompleteSpace E] in
private lemma trimInclusionL1_norm {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) (hm' : m' ≤ m0) (h' : Lp E 1 (μ.trim hm')) :
    ‖trimInclusionL1 μ hm' h'‖ = ‖h'‖ :=
  (lpMeasToLpTrimLie (F := E) (𝕜 := ℝ) (m := m') (m0 := m0) (p := 1) (μ := μ) hm').symm.norm_map h'

private def trimCondExpL1 {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm' : m' ≤ m0) :
    Lp E 1 μ →L[ℝ] Lp E 1 (μ.trim hm') :=
  let eTrim := lpMeasToLpTrimLie (F := E) (𝕜 := ℝ) (m := m') (m0 := m0) (p := 1) (μ := μ) hm'
  let π_lin : Lp E 1 μ →ₗ[ℝ] Lp E 1 (μ.trim hm') :=
    { toFun := fun f ↦ eTrim
        ⟨condExpLp hm' ENNReal.one_ne_top f, condExpLp_mem_lpMeas hm' ENNReal.one_ne_top f⟩
      map_add' := fun f g ↦ by
        rw [← eTrim.map_add]; congr 1
        exact Subtype.ext (map_add (condExpLp hm' ENNReal.one_ne_top) f g)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]; rw [← eTrim.map_smul]; congr 1
        exact Subtype.ext (map_smul (condExpLp hm' ENNReal.one_ne_top) c f) }
  π_lin.mkContinuous 1 fun f ↦ by
    rw [one_mul]; change ‖eTrim _‖ ≤ ‖f‖
    rw [eTrim.norm_map]
    exact norm_condExpLp_apply_le hm' ENNReal.one_ne_top f

private lemma trimInclusionL1_condExpL1 {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm' : m' ≤ m0) (f : Lp E 1 μ) :
    trimInclusionL1 μ hm' (trimCondExpL1 μ hm' f) = condExpLp hm' ENNReal.one_ne_top f :=
  let eTrim := lpMeasToLpTrimLie (F := E) (𝕜 := ℝ) (m := m') (m0 := m0) (p := 1) (μ := μ) hm'
  congrArg Subtype.val (eTrim.symm_apply_apply
    ⟨condExpLp hm' ENNReal.one_ne_top f, condExpLp_mem_lpMeas hm' ENNReal.one_ne_top f⟩)

omit [CompleteSpace E] in
private lemma trimInclusionL1_bochnerL1Indicator {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) (hm' : m' ≤ m0) {C : Set Ω} (hC : MeasurableSet[m'] C)
    (h' : Lp E 1 (μ.trim hm')) :
    bochnerL1Indicator E μ C (trimInclusionL1 μ hm' h') =
      trimInclusionL1 μ hm' (bochnerL1Indicator (m0 := m') E (μ.trim hm') C h') := by
  refine Lp.ext ?_
  filter_upwards [bochnerL1Indicator_coeFn E μ (hm' C hC) (trimInclusionL1 μ hm' h'),
    trimInclusionL1_ae μ hm' h',
    trimInclusionL1_ae μ hm' (bochnerL1Indicator (m0 := m') E (μ.trim hm') C h'),
    ae_eq_of_ae_eq_trim (bochnerL1Indicator_coeFn (m0 := m') E (μ.trim hm') hC h')]
    with ω h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hω : ω ∈ C <;> simp [hω, h2]

omit [CompleteSpace E] in
private lemma trimInclusionL1_bidualMul {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) (hm' : m' ≤ m0) {C : Set Ω} (hC : MeasurableSet[m'] C)
    (Θ : StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm')))) :
    let ι2 : StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm'))) →L[ℝ]
        StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) :=
      ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ (trimInclusionL1 μ hm'))
    bochnerL1BidualMul E μ C (ι2 Θ) =
      ι2 (bochnerL1BidualMul (m0 := m') E (μ.trim hm') C Θ) := by
  intro ι2
  ext ψ
  rw [bochnerL1BidualMul_apply]
  change (ι2 Θ) (ψ.comp (bochnerL1Indicator E μ C)) =
    bochnerL1BidualMul (m0 := m') E (μ.trim hm') C Θ (ψ.comp (trimInclusionL1 μ hm'))
  rw [bochnerL1BidualMul_apply]
  change Θ ((ψ.comp (bochnerL1Indicator E μ C)).comp (trimInclusionL1 μ hm')) =
    Θ ((ψ.comp (trimInclusionL1 μ hm')).comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') C))
  congr 1; ext h'
  exact congrArg ψ (trimInclusionL1_bochnerL1Indicator μ hm' hC h')

omit [CompleteSpace E] in
private lemma trimInclusionL1_bochnerL1CA {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm' : m' ≤ m0)
    (Ψca : StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm'))))
    (hΨca : Ψca ∈ bochnerL1BidualCA (m0 := m') E (μ.trim hm')) :
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ (trimInclusionL1 μ hm')) Ψca ∈
      bochnerL1BidualCA E μ := by
  have : IsFiniteMeasure (μ.trim hm') :=
    ⟨by rw [trim_measurableSet_eq hm' MeasurableSet.univ]; exact measure_lt_top μ univ⟩
  let ι : Lp E 1 (μ.trim hm') →L[ℝ] Lp E 1 μ := trimInclusionL1 μ hm'
  let ι2 : StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm'))) →L[ℝ]
      StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ ι)
  refine (mem_bochnerL1BidualCA_iff E μ).mpr fun ε hε ↦ ?_
  let η : ℝ := ε / (2 * (‖Ψca‖ + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ', hδ', hΨ_small⟩ :=
    (mem_bochnerL1BidualCA_iff (m0 := m') E (μ.trim hm')).mp hΨca (ε / 2) (half_pos hε)
  refine ⟨η * δ', mul_pos hη_pos hδ', fun {B} hB hμB ↦ ?_⟩
  let φB : Ω → ℝ := μ[B.indicator (fun _ ↦ (1 : ℝ)) | m']
  let C : Set Ω := {ω | η ≤ φB ω}
  have hC_meas : MeasurableSet[m'] C := measurableSet_le measurable_const
    (stronglyMeasurable_condExp (m := m') (m₀ := m0) (μ := μ)
      (f := B.indicator (fun _ ↦ (1 : ℝ)))).measurable
  have hφB_nonneg : 0 ≤ᵐ[μ] φB := condExp_nonneg (ae_of_all _ fun ω ↦ by
    by_cases hω : ω ∈ B <;> simp [hω])
  have hφB_le : φB ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
    have h1 := condExp_mono (m := m') (m₀ := m0) (μ := μ)
      ((integrable_const (1 : ℝ)).indicator hB)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ B <;> simp [hω])
    rwa [condExp_const (m₀ := m0) hm' (1 : ℝ)] at h1
  have hμC : (μ.trim hm') C < ENNReal.ofReal δ' := by
    have hμB_real : μ.real B < η * δ' := by
      rw [Measure.real, ← ENNReal.ofReal_lt_ofReal_iff (mul_pos hη_pos hδ'),
        ENNReal.ofReal_toReal (measure_ne_top μ B)]
      exact hμB
    have h_le_int : η * μ.real C ≤ ∫ ω in C, φB ω ∂μ := by
      have hc : η * μ.real C = ∫ _ω in C, η ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hc]
      exact setIntegral_mono_on (integrable_const η).integrableOn
        integrable_condExp.integrableOn (hm' C hC_meas) fun _ hω ↦ hω
    have h_int_eq : ∫ ω in C, φB ω ∂μ = μ.real (B ∩ C) := by
      rw [setIntegral_condExp hm' ((integrable_const (1 : ℝ)).indicator hB) hC_meas,
        setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have h_le_B : μ.real (B ∩ C) ≤ μ.real B := measureReal_mono Set.inter_subset_left
    have htrim : (μ.trim hm').real C = μ.real C := by
      rw [Measure.real, Measure.real, trim_measurableSet_eq hm' hC_meas]
    have hη_lt : η * μ.real C < η * δ' := h_le_int.trans_lt (h_int_eq ▸ h_le_B.trans_lt hμB_real)
    have hC_real : (μ.trim hm').real C < δ' := by
      rw [htrim]
      exact lt_of_mul_lt_mul_left hη_lt hη_pos.le
    rw [Measure.real] at hC_real
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.trim hm') C)]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ').mpr hC_real
  have hC_norm : ‖bochnerL1BidualMul (m0 := m') E (μ.trim hm') C Ψca‖ < ε / 2 :=
    hΨ_small hC_meas hμC
  have hη_bound : ‖Ψca‖ * η < ε / 2 := by
    dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg Ψca]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_).trans_lt
    (show ‖bochnerL1BidualMul (m0 := m') E (μ.trim hm') C Ψca‖ + ‖Ψca‖ * η < ε by linarith)
  rw [Real.norm_eq_abs]
  let ψ_sub : StrongDual ℝ (Lp E 1 (μ.trim hm')) := (ψ.comp (bochnerL1Indicator E μ B)).comp ι
  have hψ_sub_norm : ‖ψ_sub‖ ≤ ‖ψ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun h' ↦ ?_
    change |ψ (bochnerL1Indicator E μ B (ι h'))| ≤ ‖ψ‖ * ‖h'‖
    have h1 : ‖bochnerL1Indicator E μ B (ι h')‖ ≤ ‖ι h'‖ :=
      (isLProjection_bochnerL1Indicator E μ hB).norm_smul_le (ι h')
    exact (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (h1.trans_eq (trimInclusionL1_norm μ hm' h')) (norm_nonneg ψ))
  have h_split : ψ_sub = ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') C) +
      ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ) := by
    ext h'
    simp only [add_apply, ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    have h1 : (bochnerL1Indicator (m0 := m') E (μ.trim hm') C +
        bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ :
        Lp E 1 (μ.trim hm') →L[ℝ] _) = 1 := by
      rw [← bochnerL1Indicator_one_sub (m0 := m') E (μ.trim hm') hC_meas, add_sub_cancel]
    exact (DFunLike.congr_fun h1 h').symm
  have heval : bochnerL1BidualMul E μ B (ι2 Ψca) ψ =
      Ψca (ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') C)) +
        Ψca (ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ)) := by
    rw [bochnerL1BidualMul_apply]
    change Ψca ψ_sub = _
    conv_lhs => rw [h_split, map_add]
  have ht1 : |Ψca (ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') C))| ≤
      ‖bochnerL1BidualMul (m0 := m') E (μ.trim hm') C Ψca‖ * ‖ψ‖ := by
    rw [← bochnerL1BidualMul_apply (m0 := m') E (μ.trim hm') C Ψca ψ_sub]
    exact ((bochnerL1BidualMul (m0 := m') E (μ.trim hm') C Ψca).le_opNorm ψ_sub).trans
      (mul_le_mul_of_nonneg_left hψ_sub_norm (norm_nonneg _))
  have h_comp_Cc :
      ‖ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ)‖ ≤ ‖ψ‖ * η := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg ψ) hη_pos.le)
      fun h' ↦ ?_
    change |ψ (bochnerL1Indicator E μ B
      (ι (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ h')))| ≤ _
    have h_int_u : Integrable[m'] (Cᶜ.indicator fun ω ↦ ‖h' ω‖) (μ.trim hm') :=
      (@L1.integrable_coeFn Ω E m' (μ.trim hm') _ h').norm.indicator hC_meas.compl
    have h_mem_u : MemLp (m0 := m') (Cᶜ.indicator fun ω ↦ ‖h' ω‖) 1 (μ.trim hm') :=
      (memLp_one_iff_integrable (m := m')).mpr h_int_u
    let u_h' : Lp ℝ 1 (μ.trim hm') := h_mem_u.toLp (Cᶜ.indicator fun ω ↦ ‖h' ω‖)
    have hu_ae : (u_h' : Ω → ℝ) =ᵐ[μ] Cᶜ.indicator (fun ω ↦ ‖h' ω‖) :=
      ae_eq_of_ae_eq_trim (MemLp.coeFn_toLp h_mem_u)
    have hnorm_eq :
        ‖bochnerL1Indicator E μ B
          (ι (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ h'))‖ =
          ∫ ω in B, u_h' ω ∂μ := by
      rw [lp_one_norm_eq_integral, ← integral_indicator hB]
      refine integral_congr_ae ?_
      filter_upwards [bochnerL1Indicator_coeFn E μ hB
          (ι (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ h')),
        trimInclusionL1_ae μ hm' (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ h'),
        ae_eq_of_ae_eq_trim
          (bochnerL1Indicator_coeFn (m0 := m') E (μ.trim hm') hC_meas.compl h'),
        hu_ae] with ω h1 h2 h3 h4
      dsimp only [ι] at *
      rw [h1]
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB, Set.indicator_of_mem hωB, h2, h3, h4]
        by_cases hωC : ω ∈ C <;> simp [hωC]
      · simp [hωB]
    have h_int_eq : ∫ ω in B, u_h' ω ∂μ = ∫ ω, φB ω * u_h' ω ∂μ :=
      condExp_indicator_smul_integral_trim μ hm' B hB u_h'
    have h_int_le : ∫ ω, φB ω * u_h' ω ∂μ ≤ η * ‖h'‖ := by
      have h_pt : (fun ω ↦ φB ω * u_h' ω) =ᵐ[μ] Cᶜ.indicator (fun ω ↦ φB ω * ‖h' ω‖) := by
        filter_upwards [hu_ae] with ω hω
        rw [hω]; by_cases hωC : ω ∈ C <;> simp [hωC]
      have h_uh'_int : Integrable (u_h' : Ω → ℝ) μ :=
        MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn u_h')
      have h_lh_int : Integrable (fun ω ↦ ‖h' ω‖) μ :=
        MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn h').norm
      have h_l_int : Integrable (fun ω ↦ φB ω * u_h' ω) μ := by
        refine h_uh'_int.norm.mono'
          (((stronglyMeasurable_condExp (m := m') (m₀ := m0) (μ := μ)
            (f := B.indicator (fun _ ↦ (1 : ℝ)))).mono hm').aestronglyMeasurable.mul
            h_uh'_int.aestronglyMeasurable) ?_
        filter_upwards [hφB_nonneg, hφB_le] with ω h0 h1
        rw [Pi.zero_apply] at h0; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, h1⟩)
      rw [integral_congr_ae h_pt, integral_indicator (hm' Cᶜ hC_meas.compl)]
      have h_on : IntegrableOn (fun ω ↦ φB ω * ‖h' ω‖) Cᶜ μ :=
        (h_l_int.congr h_pt).integrableOn.congr_fun
          (fun _ hω ↦ Set.indicator_of_mem hω _) (hm' Cᶜ hC_meas.compl)
      have h_mono : ∫ ω in Cᶜ, φB ω * ‖h' ω‖ ∂μ ≤ ∫ ω in Cᶜ, η * ‖h' ω‖ ∂μ :=
        setIntegral_mono_on h_on (h_lh_int.const_mul η).integrableOn (hm' Cᶜ hC_meas.compl)
          fun ω hωC ↦ mul_le_mul_of_nonneg_right (not_le.mp hωC).le (norm_nonneg _)
      have h_rhs : ∫ ω in Cᶜ, η * ‖h' ω‖ ∂μ ≤ η * ‖h'‖ := by
        rw [integral_const_mul, lp_trim_one_norm_eq_integral μ hm' h']
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral h_lh_int (ae_of_all _ fun _ ↦ norm_nonneg _)) hη_pos.le
      exact h_mono.trans h_rhs
    calc |ψ (bochnerL1Indicator E μ B
            (ι (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ h')))|
        ≤ ‖ψ‖ * ‖bochnerL1Indicator E μ B
            (ι (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ h'))‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * (η * ‖h'‖) := by
          rw [hnorm_eq, h_int_eq]; exact mul_le_mul_of_nonneg_left h_int_le (norm_nonneg ψ)
      _ = ‖ψ‖ * η * ‖h'‖ := by ring
  have ht2 : |Ψca (ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ))| ≤
      (‖Ψca‖ * η) * ‖ψ‖ := by
    calc |Ψca (ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ))|
        ≤ ‖Ψca‖ * ‖ψ_sub.comp (bochnerL1Indicator (m0 := m') E (μ.trim hm') Cᶜ)‖ :=
            Ψca.le_opNorm _
      _ ≤ ‖Ψca‖ * (‖ψ‖ * η) := mul_le_mul_of_nonneg_left h_comp_Cc (norm_nonneg Ψca)
      _ = (‖Ψca‖ * η) * ‖ψ‖ := by ring
  rw [heval]
  exact (abs_add_le _ _).trans (by linarith)

private lemma setIntegral_bochnerL1BidualProj_eq_trim
    {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hQ_norm : ‖Q‖ ≤ 1)
    (hQ_inv : ∀ x : E, Q (NormedSpace.inclusionInDoubleDual ℝ E x) = x)
    (hRNP : MeasureTheory.HasRadonNikodymProperty.{0, v, u} ℝ E) (hm' : m' ≤ m0)
    (Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)))
    (Ψ : StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm'))))
    (hca_eq : bochnerL1BidualCAProj E μ Φ =
      ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ (trimInclusionL1 μ hm'))
        (bochnerL1BidualCAProj (m0 := m') E (μ.trim hm') Ψ))
    {A : Set Ω} (hA : MeasurableSet[m0] A) :
    let _ : IsFiniteMeasure (μ.trim hm') :=
      ⟨by rw [trim_measurableSet_eq hm' MeasurableSet.univ]; exact measure_lt_top μ univ⟩
    ∫ ω in A, bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP Φ ω ∂μ =
      ∫ ω in A, trimInclusionL1 μ hm'
        (bochnerL1BidualProj (m0 := m') (μ.trim hm') Q hQ_norm hQ_inv hRNP Ψ) ω ∂μ := by
  have : IsFiniteMeasure (μ.trim hm') :=
    ⟨by rw [trim_measurableSet_eq hm' MeasurableSet.univ]; exact measure_lt_top μ univ⟩
  let ι : Lp E 1 (μ.trim hm') →L[ℝ] Lp E 1 μ := trimInclusionL1 μ hm'
  let ι2 : StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm'))) →L[ℝ]
      StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ ι)
  let Ψca := bochnerL1BidualCAProj (m0 := m') E (μ.trim hm') Ψ
  let g' : Lp E 1 (μ.trim hm') :=
    bochnerL1BidualProj (m0 := m') (μ.trim hm') Q hQ_norm hQ_inv hRNP Ψ
  let g : Lp E 1 μ := bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP Φ
  let φA : Ω → ℝ := μ[A.indicator (fun _ ↦ (1 : ℝ)) | m']
  have hφA_nonneg : 0 ≤ᵐ[μ] φA := condExp_nonneg (ae_of_all _ fun ω ↦ by
    by_cases hω : ω ∈ A <;> simp [hω])
  have hφA_le : φA ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
    have h1 := condExp_mono (m := m') (m₀ := m0) (μ := μ)
      ((integrable_const (1 : ℝ)).indicator hA)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
    rwa [condExp_const (m₀ := m0) hm' (1 : ℝ)] at h1
  let ψ₀ : Ω → ℝ := fun ω ↦ max 0 (min 1 (φA ω))
  have hψ₀_meas : Measurable[m'] ψ₀ :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hψ₀_ae : φA =ᵐ[μ] ψ₀ := by
    filter_upwards [hφA_nonneg, hφA_le] with ω h0 h1
    rw [Pi.zero_apply] at h0
    dsimp only [ψ₀]; rw [min_eq_right h1, max_eq_right h0]
  have hψ₀_mem (ω : Ω) : 0 ≤ ψ₀ ω ∧ ψ₀ ω ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h_rhs_eq : ∫ ω in A, (ι g') ω ∂μ = ∫ ω, ψ₀ ω • g' ω ∂μ := by
    rw [setIntegral_congr_ae hA ((trimInclusionL1_ae μ hm' g').mono fun ω hω _ ↦ hω),
      condExp_indicator_smul_integral_trim μ hm' A hA g']
    refine integral_congr_ae ?_
    filter_upwards [hψ₀_ae] with ω hω; dsimp only [φA] at hω; rw [hω]
  have hg'_int_μ : Integrable (g' : Ω → E) μ :=
    MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn g')
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖Ψca‖ + ‖g'‖ + 1) / ε)
  have hN_pos : 0 < N := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
    have : (0 : ℝ) < (‖Ψca‖ + ‖g'‖ + 1) / ε := by positivity
    linarith
  have hN_cast_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let Ek : Fin (N + 1) → Set Ω := fun k ↦
    {ω | (k : ℝ) / (N : ℝ) ≤ ψ₀ ω ∧ ψ₀ ω < ((k : ℝ) + 1) / (N : ℝ)}
  have hEk_meas (k : Fin (N + 1)) : MeasurableSet[m'] (Ek k) :=
    (hψ₀_meas measurableSet_Ici).inter (hψ₀_meas measurableSet_Iio)
  have hEk_disj : Pairwise (Disjoint on Ek) := fun j k hjk ↦
    Set.disjoint_left.mpr fun ω hj hk ↦ by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
        have h1 := (div_le_div_iff_of_pos_right hN_cast_pos).mpr hj1
        linarith [hj.2, hk.1]
      · have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
        have h1 := (div_le_div_iff_of_pos_right hN_cast_pos).mpr hk1
        linarith [hk.2, hj.1]
  have hEk_cov (ω : Ω) : ∃ k : Fin (N + 1), ω ∈ Ek k := by
    let k0 : ℕ := Nat.floor ((N : ℝ) * ψ₀ ω)
    have hk0_le : k0 ≤ N := Nat.floor_le_of_le (by nlinarith [(hψ₀_mem ω).2])
    refine ⟨⟨k0, Nat.lt_succ_of_le hk0_le⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hN_cast_pos, mul_comm]
      exact Nat.floor_le (mul_nonneg hN_cast_pos.le (hψ₀_mem ω).1)
    · rw [lt_div_iff₀ hN_cast_pos, mul_comm]
      exact Nat.lt_floor_add_one _
  let sN : Ω → ℝ := fun ω ↦ ∑ k : Fin (N + 1), (Ek k).indicator (fun _ ↦ (k : ℝ) / (N : ℝ)) ω
  have hsN_diff (ω : Ω) : |ψ₀ ω - sN ω| ≤ 1 / (N : ℝ) := by
    obtain ⟨k, hk⟩ := hEk_cov ω
    have hs_eq : sN ω = (k : ℝ) / (N : ℝ) := by
      dsimp only [sN]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ Set.indicator_of_notMem
        (fun h ↦ Set.disjoint_left.mp (hEk_disj hj) h hk) _)
        (fun h ↦ absurd (Finset.mem_univ k) h), Set.indicator_of_mem hk]
    rw [hs_eq, abs_le]
    have hsub : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
    refine ⟨by linarith [hk.1, show 0 ≤ 1 / (N : ℝ) by positivity], by linarith [hk.2]⟩
  let S_cell : StrongDual ℝ (StrongDual ℝ E) :=
    ∑ k : Fin (N + 1), ((k : ℝ) / (N : ℝ)) • cellBidual (m0 := m') (μ.trim hm') Ψca (Ek k)
  have hS_Q : Q S_cell =
      ∑ k : Fin (N + 1), ((k : ℝ) / (N : ℝ)) • ∫ ω in Ek k, g' ω ∂(μ.trim hm') := by
    simp only [S_cell, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_bochnerL1BidualProj (m0 := m') (μ.trim hm') Q hQ_norm hQ_inv hRNP Ψ
      (hEk_meas k)]
  have h_rhs_approx : ‖∫ ω in A, (ι g') ω ∂μ - Q S_cell‖ ≤ (1 / (N : ℝ)) * ‖g'‖ := by
    rw [h_rhs_eq, hS_Q]
    have hsum_int : ∑ k : Fin (N + 1), ((k : ℝ) / (N : ℝ)) • ∫ ω in Ek k, g' ω ∂(μ.trim hm') =
        ∫ ω, sN ω • g' ω ∂μ := by
      have hterm (k : Fin (N + 1)) :
          ((k : ℝ) / (N : ℝ)) • ∫ ω in Ek k, g' ω ∂(μ.trim hm') =
            ∫ ω, ((Ek k).indicator (fun _ ↦ (k : ℝ) / (N : ℝ)) ω) • g' ω ∂μ := by
        have hg'_sm : StronglyMeasurable[m'] (g' : Ω → E) :=
          @Lp.stronglyMeasurable Ω E m' 1 (μ.trim hm') _ g'
        rw [← setIntegral_trim hm' hg'_sm (hEk_meas k), ← integral_smul,
          ← integral_indicator (hm' (Ek k) (hEk_meas k))]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : ω ∈ Ek k <;> simp [hω]
      simp_rw [hterm]
      have hint_k (k : Fin (N + 1)) :
          Integrable (fun ω ↦ ((Ek k).indicator (fun _ ↦ (k : ℝ) / (N : ℝ)) ω) • g' ω) μ := by
        have heq : (fun ω ↦ ((Ek k).indicator (fun _ ↦ (k : ℝ) / (N : ℝ)) ω) • g' ω) =
            (Ek k).indicator (fun ω ↦ ((k : ℝ) / (N : ℝ)) • g' ω) := by
          ext ω; by_cases hω : ω ∈ Ek k <;> simp [hω]
        rw [heq]
        exact (hg'_int_μ.smul _).indicator (hm' (Ek k) (hEk_meas k))
      rw [← integral_finsetSum _ fun k _ ↦ hint_k k]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [sN]; rw [Finset.sum_smul]
    rw [hsum_int]
    have hψ_int : Integrable (fun ω ↦ ψ₀ ω • g' ω) μ := by
      refine hg'_int_μ.norm.mono'
        ((hψ₀_meas.mono hm' le_rfl).aestronglyMeasurable.smul hg'_int_μ.aestronglyMeasurable) ?_
      exact ae_of_all _ fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ₀_mem ω).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ₀_mem ω).2
    have hs_int : Integrable (fun ω ↦ sN ω • g' ω) μ := by
      have hs_meas : StronglyMeasurable sN := by
        dsimp only [sN]
        exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (stronglyMeasurable_const : StronglyMeasurable fun _ : Ω ↦ (k : ℝ) / (N : ℝ)).indicator
            (hm' (Ek k) (hEk_meas k))
      refine hg'_int_μ.norm.mono'
        (hs_meas.aestronglyMeasurable.smul hg'_int_μ.aestronglyMeasurable) ?_
      exact ae_of_all _ fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        obtain ⟨k, hk⟩ := hEk_cov ω
        have hs_eq : sN ω = (k : ℝ) / (N : ℝ) := by
          dsimp only [sN]
          rw [Finset.sum_eq_single k (fun j _ hj ↦ Set.indicator_of_notMem
            (fun h ↦ Set.disjoint_left.mp (hEk_disj hj) h hk) _)
            (fun h ↦ absurd (Finset.mem_univ k) h), Set.indicator_of_mem hk]
        have hle1 : |sN ω| ≤ 1 := by
          rw [hs_eq, abs_of_nonneg (by positivity)]
          exact (div_le_one hN_cast_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
        exact mul_le_of_le_one_left (norm_nonneg _) hle1
    rw [← integral_sub hψ_int hs_int]
    calc ‖∫ ω, (ψ₀ ω • g' ω - sN ω • g' ω) ∂μ‖
        ≤ ∫ ω, ‖ψ₀ ω • g' ω - sN ω • g' ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (1 / (N : ℝ)) * ‖g' ω‖ ∂μ := by
          refine integral_mono (hψ_int.sub hs_int).norm (hg'_int_μ.norm.const_mul _) fun ω ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hsN_diff ω) (norm_nonneg _)
      _ = (1 / (N : ℝ)) * ‖g'‖ := by
          rw [integral_const_mul, lp_trim_one_norm_eq_integral μ hm' g']
  have h_lhs_approx : ‖∫ ω in A, g ω ∂μ - Q S_cell‖ ≤ (1 / (N : ℝ)) * ‖Ψca‖ := by
    rw [setIntegral_bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP Φ hA, hca_eq, ← map_sub]
    refine (Q.le_opNorm _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hQ_norm).trans ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ℓ ↦ ?_
    have h_cellA : cellBidual μ (ι2 Ψca) A ℓ = Ψca ((evalSetDual μ A ℓ).comp ι) := by
      rw [cellBidual_apply]; rfl
    have h_cellS : S_cell ℓ = Ψca (∑ k : Fin (N + 1),
        ((k : ℝ) / (N : ℝ)) • evalSetDual (m0 := m') (μ.trim hm') (Ek k) ℓ) := by
      dsimp only [S_cell]
      simp only [sum_apply, smul_apply, cellBidual_apply, smul_eq_mul]
      symm
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [sub_apply, h_cellA, h_cellS, ← map_sub]
    refine (Ψca.le_opNorm _).trans ?_
    rw [mul_comm (‖Ψca‖), mul_right_comm (1 / (N : ℝ)) ‖Ψca‖ ‖ℓ‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Ψca)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h' ↦ ?_
    have h1 : ((evalSetDual μ A ℓ).comp ι) h' = ∫ ω, ψ₀ ω * ℓ (h' ω) ∂μ := by
      change evalSetDual μ A ℓ (ι h') = _
      rw [evalSetDual_apply μ hA ℓ (ι h'),
        setIntegral_congr_ae hA ((trimInclusionL1_ae μ hm' h').mono fun ω hω _ ↦ by rw [hω])]
      have hh' : Integrable (h' : Ω → E) μ :=
        MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn h')
      rw [ℓ.integral_comp_comm hh'.integrableOn, condExp_indicator_smul_integral_trim μ hm' A hA h']
      have hφh' : Integrable (fun ω ↦ φA ω • h' ω) μ := by
        refine hh'.norm.mono'
          (((stronglyMeasurable_condExp (m := m') (m₀ := m0) (μ := μ)
            (f := A.indicator (fun _ ↦ (1 : ℝ)))).mono hm').aestronglyMeasurable.smul
            hh'.aestronglyMeasurable) ?_
        filter_upwards [hφA_nonneg, hφA_le] with ω h0 h1
        rw [Pi.zero_apply] at h0; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      rw [← ℓ.integral_comp_comm hφh']
      refine integral_congr_ae ?_
      filter_upwards [hψ₀_ae] with ω hω
      rw [hω, map_smul, smul_eq_mul]
    have h2 :
        (∑ k : Fin (N + 1),
            ((k : ℝ) / (N : ℝ)) • evalSetDual (m0 := m') (μ.trim hm') (Ek k) ℓ) h' =
          ∫ ω, sN ω * ℓ (h' ω) ∂μ := by
      simp only [sum_apply, smul_apply, smul_eq_mul]
      have hterm (k : Fin (N + 1)) :
          ((k : ℝ) / (N : ℝ)) * evalSetDual (m0 := m') (μ.trim hm') (Ek k) ℓ h' =
            ∫ ω, ((Ek k).indicator (fun _ ↦ (k : ℝ) / (N : ℝ)) ω) * ℓ (h' ω) ∂μ := by
        have hh'_sm : StronglyMeasurable[m'] (h' : Ω → E) :=
          @Lp.stronglyMeasurable Ω E m' 1 (μ.trim hm') _ h'
        rw [evalSetDual_apply (m0 := m') (μ.trim hm') (hEk_meas k) ℓ h',
          ← setIntegral_trim hm' (ℓ.continuous.comp_stronglyMeasurable hh'_sm) (hEk_meas k),
          ← integral_const_mul, ← integral_indicator (hm' (Ek k) (hEk_meas k))]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : ω ∈ Ek k <;> simp [hω]
      simp_rw [hterm]
      have hh' : Integrable (h' : Ω → E) μ :=
        MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn h')
      have hint_k (k : Fin (N + 1)) :
          Integrable
            (fun ω ↦ ((Ek k).indicator (fun _ ↦ (k : ℝ) / (N : ℝ)) ω) * ℓ (h' ω)) μ := by
        have heq :
            (fun ω ↦ ((Ek k).indicator (fun _ ↦ (k : ℝ) / (N : ℝ)) ω) * ℓ (h' ω)) =
              (Ek k).indicator (fun ω ↦ ((k : ℝ) / (N : ℝ)) * ℓ (h' ω)) := by
          ext ω; by_cases hω : ω ∈ Ek k <;> simp [hω]
        rw [heq]
        exact ((ℓ.integrable_comp hh').const_mul _).indicator (hm' (Ek k) (hEk_meas k))
      rw [← integral_finsetSum _ fun k _ ↦ hint_k k]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [sN]; rw [Finset.sum_mul]
    rw [sub_apply, h1, h2]
    have hh' : Integrable (h' : Ω → E) μ :=
      MeasureTheory.integrable_of_integrable_trim hm' (L1.integrable_coeFn h')
    have h_lh1 : Integrable (fun ω ↦ ψ₀ ω * ℓ (h' ω)) μ := by
      refine ((ℓ.integrable_comp hh').norm).mono'
        ((hψ₀_meas.mono hm' le_rfl).aestronglyMeasurable.mul
          (ℓ.integrable_comp hh').aestronglyMeasurable) ?_
      exact ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ₀_mem ω).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψ₀_mem ω).2
    have h_lh2 : Integrable (fun ω ↦ sN ω * ℓ (h' ω)) μ := by
      have hs_meas : StronglyMeasurable sN := by
        dsimp only [sN]
        exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (stronglyMeasurable_const : StronglyMeasurable fun _ : Ω ↦ (k : ℝ) / (N : ℝ)).indicator
            (hm' (Ek k) (hEk_meas k))
      refine ((ℓ.integrable_comp hh').norm).mono'
        (hs_meas.aestronglyMeasurable.mul (ℓ.integrable_comp hh').aestronglyMeasurable) ?_
      exact ae_of_all _ fun ω ↦ by
        obtain ⟨k, hk⟩ := hEk_cov ω
        have hs_eq : sN ω = (k : ℝ) / (N : ℝ) := by
          dsimp only [sN]
          rw [Finset.sum_eq_single k (fun j _ hj ↦ Set.indicator_of_notMem
            (fun h ↦ Set.disjoint_left.mp (hEk_disj hj) h hk) _)
            (fun h ↦ absurd (Finset.mem_univ k) h), Set.indicator_of_mem hk]
        rw [Real.norm_eq_abs, abs_mul, hs_eq, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((div_le_one hN_cast_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt))
    rw [← integral_sub h_lh1 h_lh2]
    calc |∫ ω, (ψ₀ ω * ℓ (h' ω) - sN ω * ℓ (h' ω)) ∂μ|
        = ‖∫ ω, (ψ₀ ω * ℓ (h' ω) - sN ω * ℓ (h' ω)) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖ψ₀ ω * ℓ (h' ω) - sN ω * ℓ (h' ω)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (1 / (N : ℝ)) * (‖ℓ‖ * ‖h' ω‖) ∂μ := by
          refine integral_mono (h_lh1.sub h_lh2).norm
            (hh'.norm.const_mul _ |>.const_mul _) fun ω ↦ ?_
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hsN_diff ω) (ℓ.le_opNorm (h' ω)) (abs_nonneg _) (by positivity)
      _ = 1 / (N : ℝ) * ‖ℓ‖ * ‖h'‖ := by
          simp_rw [← mul_assoc]; rw [integral_const_mul, lp_trim_one_norm_eq_integral μ hm' h',
            mul_assoc]
  have h_eps : (1 / (N : ℝ)) * (‖Ψca‖ + ‖g'‖) < ε := by
    rw [one_div, inv_mul_lt_iff₀ hN_cast_pos]
    have hgt := (div_lt_iff₀ hε).mp hN
    nlinarith [norm_nonneg Ψca, norm_nonneg g']
  have h_tri : ‖∫ ω in A, g ω ∂μ - ∫ ω in A, (ι g') ω ∂μ‖ ≤
      ‖∫ ω in A, g ω ∂μ - Q S_cell‖ + ‖∫ ω in A, (ι g') ω ∂μ - Q S_cell‖ := by
    calc ‖∫ ω in A, g ω ∂μ - ∫ ω in A, (ι g') ω ∂μ‖
        = ‖(∫ ω in A, g ω ∂μ - Q S_cell) + (Q S_cell - ∫ ω in A, (ι g') ω ∂μ)‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖∫ ω in A, g ω ∂μ - Q S_cell‖ + ‖Q S_cell - ∫ ω in A, (ι g') ω ∂μ‖ :=
            norm_add_le _ _
      _ = ‖∫ ω in A, g ω ∂μ - Q S_cell‖ + ‖∫ ω in A, (ι g') ω ∂μ - Q S_cell‖ := by
            rw [norm_sub_rev (Q S_cell)]
  linarith

/-- If `Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))` lies in the weak-$*$ closure of the canonical
image of `lpMeas E ℝ m' 1 μ` for a sub-`σ`-algebra `m' ≤ m0`, then `bochnerL1BidualProj μ Q ... Φ`
belongs to `lpMeas E ℝ m' 1 μ`. -/
theorem bochnerL1BidualProj_mem_lpMeas_of_mem_closure
    {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E) (hQ_norm : ‖Q‖ ≤ 1)
    (hQ_inv : ∀ x : E, Q (NormedSpace.inclusionInDoubleDual ℝ E x) = x)
    (hRNP : MeasureTheory.HasRadonNikodymProperty.{0, v, u} ℝ E) (hm' : m' ≤ m0)
    {Φ : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ))}
    (hΦ : StrongDual.toWeakDual Φ ∈ closure (StrongDual.toWeakDual ''
      (NormedSpace.inclusionInDoubleDual ℝ (Lp E 1 μ) ''
        (lpMeas E ℝ m' 1 μ : Set (Lp E 1 μ))))) :
    bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP Φ ∈ lpMeas E ℝ m' 1 μ := by
  have : IsFiniteMeasure (μ.trim hm') :=
    ⟨by rw [trim_measurableSet_eq hm' MeasurableSet.univ]; exact measure_lt_top μ univ⟩
  have hΦ_ann : ∀ ψ : StrongDual ℝ (Lp E 1 μ),
      (∀ y ∈ lpMeas E ℝ m' 1 μ, ψ y = 0) → Φ ψ = 0 :=
    (Submodule.toWeakDual_mem_closure_image_inclusionInDoubleDual_iff
      (lpMeas E ℝ m' 1 μ) Φ).mp hΦ
  let ι : Lp E 1 (μ.trim hm') →L[ℝ] Lp E 1 μ := trimInclusionL1 μ hm'
  let π : Lp E 1 μ →L[ℝ] Lp E 1 (μ.trim hm') := trimCondExpL1 μ hm'
  let ι2 : StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm'))) →L[ℝ]
      StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ ι)
  let π2 : StrongDual ℝ (StrongDual ℝ (Lp E 1 μ)) →L[ℝ]
      StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm'))) :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ π)
  let Ψ : StrongDual ℝ (StrongDual ℝ (Lp E 1 (μ.trim hm'))) := π2 Φ
  have hι2Ψ : ι2 Ψ = Φ := ContinuousLinearMap.ext fun ψ ↦ by
    have hdiff : ∀ y ∈ lpMeas E ℝ m' 1 μ, (ψ - (ψ.comp ι).comp π) y = 0 := fun y hy ↦ by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, sub_eq_zero]
      have hce : ι (π y) = y := by
        rw [trimInclusionL1_condExpL1]
        exact condExpLp_eq_self_of_mem_lpMeas hm' ENNReal.one_ne_top hy
      rw [hce]
    have h0 := hΦ_ann (ψ - (ψ.comp ι).comp π) hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  let Ψca := bochnerL1BidualCAProj (m0 := m') E (μ.trim hm') Ψ
  let Ψsing := Ψ - Ψca
  have hsing_img : ι2 Ψsing ∈ bochnerL1BidualSingular E μ :=
    (mem_bochnerL1BidualSingular_iff E μ).mpr fun ε hε ↦ by
      have hΨ_sing := (mem_bochnerL1BidualSingular_iff (m0 := m') E (μ.trim hm')).mp
        (sub_bochnerL1BidualCAProj_mem (m0 := m') E (μ.trim hm') Ψ)
      obtain ⟨B, hB, hμB, hn⟩ := hΨ_sing ε hε
      refine ⟨B, hm' B hB, ?_, ?_⟩
      · rwa [trim_measurableSet_eq hm' hB] at hμB
      · rw [trimInclusionL1_bidualMul μ hm' hB.compl Ψsing]
        have hι2_le : ‖ι2‖ ≤ 1 := by
          dsimp only [ι2]; rw [ContinuousLinearMap.norm_precomp, ContinuousLinearMap.norm_precomp]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h' ↦ by
            rw [one_mul, trimInclusionL1_norm]
        exact ((ι2.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hι2_le)).trans_lt hn
  have hca_img : ι2 Ψca ∈ bochnerL1BidualCA E μ :=
    trimInclusionL1_bochnerL1CA μ hm' Ψca (bochnerL1BidualCAProj_mem (m0 := m') E (μ.trim hm') Ψ)
  have hca_eq : bochnerL1BidualCAProj E μ Φ = ι2 Ψca := by
    refine bochnerL1BidualCAProj_eq_of_decomp E μ hca_img ?_
    have hdiff : Φ - ι2 Ψca = ι2 Ψsing := by rw [← hι2Ψ, ← map_sub]
    exact hdiff ▸ hsing_img
  let g' : Lp E 1 (μ.trim hm') :=
    bochnerL1BidualProj (m0 := m') (μ.trim hm') Q hQ_norm hQ_inv hRNP Ψ
  have hg_eq : bochnerL1BidualProj μ Q hQ_norm hQ_inv hRNP Φ = ι g' := Lp.ext <|
    Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _) (L1.integrable_coeFn _)
      fun _ hA _ ↦ setIntegral_bochnerL1BidualProj_eq_trim μ Q hQ_norm hQ_inv hRNP hm' Φ Ψ hca_eq hA
  exact hg_eq ▸ trimInclusionL1_mem μ hm' g'

end SubSigmaAlgebraInvariance

end MeasureTheory
