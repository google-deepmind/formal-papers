module

public import PaperLib.ModelTheory.Encoding.LogicAction.CloneExtension
public import PaperLib.ModelTheory.Encoding.LogicAction.OrbitPolish
public import Mathlib.ModelTheory.Graph
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# The Ackerman–Freer–Patel Characterization of Invariant Random Structures

Complete proof of the Ackerman–Freer–Patel theorem characterizing when the isomorphism orbit
`M.isoClass ⊆ StructureSpace L V` of a structure on a countably infinite carrier `V` supports a
`_root_.Equiv.Perm V`-invariant Borel probability measure
(`exists_smulInvariantMeasure_isoClass_iff`, `ackerman_freer_patel_theorem`), together with
finite-carrier sharpness and canonical examples `(ℕ, ∅)`, `(ℚ, <)`, and `(ℤ, S)`.

## Main declarations

- `PaperLib.FirstOrder.Language.StructureSpace.toGraphSpace`,
  `PaperLib.FirstOrder.Language.StructureSpace.measurableEmbedding_toGraphSpace`,
  `PaperLib.FirstOrder.Language.hasNoAlgebraicity_graphExpansion_iff`
- `PaperLib.FirstOrder.Language.CloneCode.halfUnit`,
  `PaperLib.FirstOrder.Language.CloneCode.coinMeasure`,
  `PaperLib.FirstOrder.Language.CloneCode.measure`,
  `PaperLib.FirstOrder.Language.cloneSampleMeasure`,
  `PaperLib.FirstOrder.Language.cloneSampleMeasure_coinSeparated`,
  `PaperLib.FirstOrder.Language.cloneSampleMeasure_menuHit`,
  `PaperLib.FirstOrder.Language.cloneSampleMeasure_goodSample`
- `PaperLib.FirstOrder.Language.exists_smulInvariantMeasure_isoClass_iff`,
  `PaperLib.FirstOrder.Language.ackerman_freer_patel_theorem`
- `PaperLib.FirstOrder.Language.exists_smulInvariantMeasure_isoClass_of_finite`,
  `PaperLib.FirstOrder.Language.exists_smulInvariantMeasure_empty_nat`,
  `PaperLib.FirstOrder.Language.exists_smulInvariantMeasure_rat_order`,
  `PaperLib.FirstOrder.Language.intSuccStructure`,
  `PaperLib.FirstOrder.Language.not_exists_smulInvariantMeasure_int_succ`

## References

* Clinton Conley, Colin Jahel, Aristotelis Panagiotopoulos, *Quasi-invariant measures
  concentrating on countable structures*, arXiv:2408.07454 (2024) (source licensed under CC BY
  4.0).
-/

public section

universe u v w

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
  Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Pointwise Topology PaperLib.FirstOrder.Language.AutGroup

/-! ### 1. Graph-Language Embedding and Automorphism Algebraic Closure Preservation -/

section GraphReduction

variable {L : Language.{u, v}} {M : Type w}

private lemma aut_eq_graphExpansion_aux [L.Structure M] (σ : _root_.Equiv.Perm M) :
    (∃ g : M ≃[L] M, g.toEquiv = σ) ↔
      (∃ g' : @Language.Equiv L.graphLanguage M M (graphExpansion L M) (graphExpansion L M),
        @Language.Equiv.toEquiv L.graphLanguage M M
          (graphExpansion L M) (graphExpansion L M) g' = σ) := by
  let _ := graphExpansion L M
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨@Language.Equiv.mk L.graphLanguage M M
      (graphExpansion L M) (graphExpansion L M) g.toEquiv
      (fun f _ ↦ PEmpty.elim f) (fun {k} R x ↦ ?_), hg⟩,
    fun ⟨g', hg'⟩ ↦ ⟨@Language.Equiv.mk L M M _ _ g'.toEquiv
      (fun {k} f x ↦ ?_) (fun {k} R x ↦ ?_), hg'⟩⟩
  · cases R with
    | base R => simp_rw [graphExpansion_relMap_base]; exact g.map_rel R x
    | graph f =>
      simp_rw [graphExpansion_relMap_graph]
      have hinit : Fin.init (g.toFun ∘ x) = g ∘ Fin.init x := rfl
      rw [hinit, ← g.map_fun]; exact g.injective.eq_iff
  · have h := (g'.map_rel (GraphRelation.graph f)
        (Fin.snoc x (Structure.funMap f x))).mpr (by simp)
    simp only [graphExpansion_relMap_graph, Fin.init_def, Function.comp_apply,
      Fin.snoc_castSucc, Fin.snoc_last] at h
    exact h.symm
  · have h := g'.map_rel (GraphRelation.base R) x
    rwa [graphExpansion_relMap_base, graphExpansion_relMap_base] at h

/-- Passing from an `L`-structure `M` to its relational graph expansion `graphExpansion L M`
preserves and reflects `HasNoAlgebraicity`. -/
theorem hasNoAlgebraicity_graphExpansion_iff (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    @HasNoAlgebraicity L.graphLanguage M (graphExpansion L M) ↔ HasNoAlgebraicity L M := by
  simp only [hasNoAlgebraicity_iff_forall_tuple,
    tupleAutAcl_eq_of_aut_eq (fun σ ↦ (aut_eq_graphExpansion_aux σ).symm)]

namespace StructureSpace

variable {V : Type w}

/-- Canonical relational embedding of `StructureSpace L V` into `StructureSpace L.graphLanguage V`
encoding function graphs as relation symbols. -/
noncomputable def toGraphSpace (S : StructureSpace L V) : StructureSpace L.graphLanguage V :=
  StructureSpace.mkSpace S.toGraphConfiguration isEmptyElim

/-- Unfolding identity for `StructureSpace.toGraphSpace`. -/
theorem toGraphSpace_def (S : StructureSpace L V) :
    S.toGraphSpace = StructureSpace.mkSpace S.toGraphConfiguration isEmptyElim := by rfl

@[simp, grind =] theorem relConfig_toGraphSpace (S : StructureSpace L V) :
    S.toGraphSpace.relConfig = S.toGraphConfiguration := by
  rw [toGraphSpace_def, relConfig_mkSpace]

@[simp] theorem toStructure_toGraphSpace (S : StructureSpace L V) :
    S.toGraphSpace.toStructure = @graphExpansion L V S.toStructure := by
  rw [← toStructure_relConfig, relConfig_toGraphSpace]; exact toStructure_toGraphConfiguration S

@[simp, grind =] theorem toGraphSpace_smul (g : _root_.Equiv.Perm V) (S : StructureSpace L V) :
    (g • S).toGraphSpace = g • S.toGraphSpace := by
  ext n s x
  · rw [relEval_smul, toGraphSpace_def, toGraphSpace_def, relEval_mkSpace, relEval_mkSpace,
      toGraphConfiguration_smul, RelationalConfiguration.eval_perm_smul,
      RelationalConfiguration.Atom.map_atom]
  · exact PEmpty.elim s

theorem toGraphSpace_injective : Function.Injective (toGraphSpace (L := L) (V := V)) :=
  fun _ _ h ↦ toGraphConfiguration_injective
    (by simpa [toGraphSpace_def] using congrArg StructureSpace.relConfig h)

@[simp] theorem preimage_toGraphSpace_isoClass (S : StructureSpace L V) :
    toGraphSpace ⁻¹' (S.toGraphSpace).isoClass = S.isoClass := by
  ext T
  simp only [mem_preimage, isoClass_eq_orbit, _root_.MulAction.mem_orbit_iff, ← toGraphSpace_smul,
    toGraphSpace_injective.eq_iff]

theorem isoClass_toGraphSpace_subset_range (S : StructureSpace L V) :
    (S.toGraphSpace).isoClass ⊆ Set.range (toGraphSpace (L := L) (V := V)) := by
  rintro T hT
  obtain ⟨g, rfl⟩ := _root_.MulAction.mem_orbit_iff.mp (isoClass_eq_orbit S.toGraphSpace ▸ hT)
  exact ⟨g • S, toGraphSpace_smul g S⟩

/-- Over a countable discrete measurable carrier, `toGraphSpace` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_toGraphSpace [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] [∀ n, Countable (L.Functions n)] :
    MeasurableEmbedding (toGraphSpace (L := L) (V := V)) := by
  have heq : (toGraphSpace (L := L) (V := V)) =
      (measurableEquivRelationalConfiguration (L := L.graphLanguage) (V := V)).symm ∘
        Subtype.val ∘ measurableEquivFuncGraphSet := by
    funext S
    simp only [toGraphSpace_def, Function.comp_apply,
      StructureSpace.coe_measurableEquivFuncGraphSet_apply,
      StructureSpace.measurableEquivRelationalConfiguration_symm_apply]
  rw [heq]
  exact ((measurableEquivRelationalConfiguration (L := L.graphLanguage)
      (V := V)).symm.measurableEmbedding).comp
    ((MeasurableEmbedding.subtypeVal measurableSet_funcGraphSet).comp
      (measurableEquivFuncGraphSet (L := L) (V := V)).measurableEmbedding)

end StructureSpace

end GraphReduction

/-! ### 2. Independent Code-Space Product Measure and Almost-Sure Good Samples -/

section SampleMeasure

namespace CloneCode

/-- Parameter `1 / 2` in the unit interval used for geometric arrival/slot and fair coin
distributions on `CloneCode`. -/
noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num⟩

private lemma halfUnit_ne_zero : halfUnit ≠ 0 :=
  Subtype.ext_iff.not.mpr (by norm_num [halfUnit])

private lemma halfUnit_ne_one : halfUnit ≠ 1 :=
  Subtype.ext_iff.not.mpr (by norm_num [halfUnit])

/-- Fair Bernoulli coin measure on `ℕ → Bool`. -/
noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false halfUnit

/-- Product Borel probability measure on `CloneCode` using `geometricMeasure (1 / 2)` for both
`arrival` and `slot` and independent fair coin flips for `coin`. -/
noncomputable def measure : Measure CloneCode :=
  (((ProbabilityTheory.geometricMeasure halfUnit).prod
      (ProbabilityTheory.geometricMeasure halfUnit)).prod
    coinMeasure).map measurableEquiv.symm

/-- `CloneCode.coinMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure := by
  dsimp only [coinMeasure]; infer_instance

/-- `CloneCode.measure` is a probability measure. -/
instance instIsProbabilityMeasure : IsProbabilityMeasure measure :=
  (Measure.isProbabilityMeasure_map_iff measurableEquiv.symm.measurable.aemeasurable).mpr
    inferInstance

@[simp] theorem measure_map_coin : measure.map coin = coinMeasure := by
  have hcomp : coin ∘ measurableEquiv.symm = Prod.snd :=
    funext fun ⟨⟨_, _⟩, _⟩ ↦ by rw [Function.comp_apply, measurableEquiv_symm_apply, coin_mk]
  rw [measure, Measure.map_map measurable_coin measurableEquiv.symm.measurable, hcomp,
    Measure.map_snd_prod, measure_univ, one_smul]

private lemma measurableSet_arrival_slot (N idx : ℕ) :
    MeasurableSet {ξ : CloneCode | ξ.arrival = N ∧ ξ.slot = idx} := by
  have hset : {ξ : CloneCode | ξ.arrival = N ∧ ξ.slot = idx} =
      arrival ⁻¹' {N} ∩ slot ⁻¹' {idx} := rfl
  rw [hset]
  exact (measurable_arrival (measurableSet_singleton N)).inter
    (measurable_slot (measurableSet_singleton idx))

theorem measure_arrival_slot_eq (N idx : ℕ) :
    measure {ξ | ξ.arrival = N ∧ ξ.slot = idx} =
      ProbabilityTheory.geometricMeasure halfUnit {N} *
        ProbabilityTheory.geometricMeasure halfUnit {idx} := by
  rw [measure, Measure.map_apply measurableEquiv.symm.measurable (measurableSet_arrival_slot N idx)]
  have hpre : measurableEquiv.symm ⁻¹' {ξ : CloneCode | ξ.arrival = N ∧ ξ.slot = idx} =
      (({N} : Set ℕ) ×ˢ ({idx} : Set ℕ)) ×ˢ (Set.univ : Set (ℕ → Bool)) := by
    ext ⟨⟨a, s⟩, c⟩; simp [measurableEquiv_symm_apply]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

theorem measure_arrival_slot_pos (N idx : ℕ) :
    0 < measure {ξ | ξ.arrival = N ∧ ξ.slot = idx} := by
  rw [measure_arrival_slot_eq, ProbabilityTheory.geometricMeasure_singleton halfUnit_ne_zero,
    ProbabilityTheory.geometricMeasure_singleton halfUnit_ne_zero]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (ProbabilityTheory.geometricMeasure_pos halfUnit_ne_zero halfUnit_ne_one N)).ne'
    (ENNReal.ofReal_pos.mpr
      (ProbabilityTheory.geometricMeasure_pos halfUnit_ne_zero halfUnit_ne_one idx)).ne'

theorem measure_compl_arrival_slot_lt_one (N idx : ℕ) :
    measure {ξ | ξ.arrival = N ∧ ξ.slot = idx}ᶜ < 1 := by
  rw [prob_compl_eq_one_sub (measurableSet_arrival_slot N idx)]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (measure_arrival_slot_pos N idx).ne'

end CloneCode

/-- I.i.d. product probability measure `(CloneCode.measure)^⊗V` on `V → CloneCode`. -/
noncomputable def cloneSampleMeasure (V : Type w) : Measure (V → CloneCode) :=
  Measure.infinitePi fun _ : V ↦ CloneCode.measure

/-- `cloneSampleMeasure V` is a probability measure on `V → CloneCode`. -/
instance instIsProbabilityMeasureCloneSampleMeasure (V : Type w) :
    IsProbabilityMeasure (cloneSampleMeasure V) := by
  dsimp only [cloneSampleMeasure]; infer_instance

/-- `cloneSampleMeasure V` is invariant under precomposition by every `σ : _root_.Equiv.Perm V`. -/
theorem cloneSampleMeasure_map_perm {V : Type w} (σ : _root_.Equiv.Perm V) :
    (cloneSampleMeasure V).map (fun (ω : V → CloneCode) v ↦ ω (σ.symm v)) =
      cloneSampleMeasure V := by
  have hfn : (fun (ω : V → CloneCode) v ↦ ω (σ.symm v)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : V ↦ CloneCode) σ) := by
    funext ω v; simp [MeasurableEquiv.coe_piCongrLeft, _root_.Equiv.piCongrLeft_apply]
  rw [hfn]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : V ↦ CloneCode.measure) σ

private theorem coinMeasure_agree_block (K m : ℕ) (u : Fin m → Bool) :
    CloneCode.coinMeasure {c : ℕ → Bool | ∀ j : Fin m, c (K + j.val) = u j} =
      (2⁻¹ : ℝ≥0∞) ^ m := by
  classical
  let f : Fin m → ℕ := fun j ↦ K + j.val
  have hf_inj : Function.Injective f := fun i j h ↦ Fin.ext (by dsimp [f] at h; omega)
  let S : Finset ℕ := Finset.univ.image f
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  let t : ℕ → Set Bool := fun n ↦
    if h : ∃ j : Fin m, f j = n then {u h.choose} else Set.univ
  have heq : {c : ℕ → Bool | ∀ j : Fin m, c (K + j.val) = u j} = (S : Set ℕ).pi t := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun h n ⟨j, hj⟩ ↦ ?_, fun h j ↦ ?_⟩
    · have hex : ∃ j' : Fin m, f j' = n := ⟨j, hj⟩
      dsimp only [t]; simp only [hex, ↓reduceDIte]
      have hj' : hex.choose = j := hf_inj (hex.choose_spec.trans hj.symm)
      rw [hj', ← hj]; exact h j
    · have hmem := h (f j) ⟨j, rfl⟩
      have hex : ∃ j' : Fin m, f j' = f j := ⟨j, rfl⟩
      dsimp only [t] at hmem; simp only [hex, ↓reduceDIte] at hmem
      have hj' : hex.choose = j := hf_inj hex.choose_spec
      rwa [hj'] at hmem
  dsimp only [CloneCode.coinMeasure]
  rw [heq, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
  have hterm : ∀ n ∈ S,
      ProbabilityTheory.bernoulliMeasure true false CloneCode.halfUnit (t n) =
        (2⁻¹ : ℝ≥0∞) := by
    intro n hn
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hn
    have hex : ∃ j' : Fin m, f j' = n := ⟨j, hj⟩
    dsimp only [t]; simp only [hex, ↓reduceDIte]
    cases u hex.choose with
    | false =>
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
        (MeasurableSet.singleton false) (by decide) rfl]
      have h2 : unitInterval.toNNReal (unitInterval.symm CloneCode.halfUnit) = (2⁻¹ : NNReal) := by
        ext; norm_num [CloneCode.halfUnit]
      rw [h2]; norm_num
    | true =>
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        (MeasurableSet.singleton true) rfl (by decide)]
      have h2 : unitInterval.toNNReal CloneCode.halfUnit = (2⁻¹ : NNReal) := by
        ext; norm_num [CloneCode.halfUnit]
      rw [h2]; norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, hS_card]

private theorem cloneSampleMeasure_coin_agree_block {V : Type w} {x y : V} (hxy : x ≠ y)
    (K m : ℕ) :
    cloneSampleMeasure V {ω | ∀ j : Fin m, (ω x).coin (K + j.val) = (ω y).coin (K + j.val)} =
      (2⁻¹ : ℝ≥0∞) ^ m := by
  let A (u : Fin m → Bool) : Set CloneCode :=
      {ξ : CloneCode | ∀ j : Fin m, ξ.coin (K + j.val) = u j}
  have hA : ∀ u, MeasurableSet (A u) := fun u ↦ by
    have hAeq : A u = ⋂ j : Fin m, (fun ξ : CloneCode ↦ ξ.coin (K + j.val)) ⁻¹' {u j} := by
      ext ξ; simp [A]
    rw [hAeq]
    exact MeasurableSet.iInter fun j ↦
      (CloneCode.measurable_coin_apply (K + j.val)) (MeasurableSet.singleton (u j))
  let S : (Fin m → Bool) → Set (V → CloneCode) := fun u ↦
    (fun ω ↦ (ω x, ω y)) ⁻¹' (A u ×ˢ A u)
  have hmeas_xy : Measurable (fun ω : V → CloneCode ↦ (ω x, ω y)) :=
    (measurable_pi_apply x).prodMk (measurable_pi_apply y)
  have hS_meas : ∀ u, MeasurableSet (S u) := fun u ↦ ((hA u).prod (hA u)).preimage hmeas_xy
  have hcov : {ω : V → CloneCode | ∀ j : Fin m, (ω x).coin (K + j.val) = (ω y).coin (K + j.val)} =
      ⋃ u : Fin m → Bool, S u := by
    ext ω; simp only [S, A, mem_iUnion, mem_preimage, mem_prod, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun j ↦ (ω x).coin (K + j.val), fun _ ↦ rfl, fun j ↦ (h j).symm⟩,
      fun ⟨u, hx, hy⟩ j ↦ (hx j).trans (hy j).symm⟩
  have hdisj : Pairwise fun u₁ u₂ ↦ Disjoint (S u₁) (S u₂) :=
    fun u₁ u₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne (funext fun j ↦ (h₁.1 j).symm.trans (h₂.1 j))
  rw [hcov, measure_iUnion hdisj hS_meas]
  have heval : ∀ u : Fin m → Bool, cloneSampleMeasure V (S u) =
      (2⁻¹ : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ m := fun u ↦ by
    have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : V ↦ CloneCode.measure) hxy
    dsimp only [S, cloneSampleMeasure]
    rw [← Measure.map_apply hmeas_xy ((hA u).prod (hA u)), hmap, Measure.prod_prod]
    have hcoin : CloneCode.measure (A u) = (2⁻¹ : ℝ≥0∞) ^ m := by
      have hcA : MeasurableSet {c : ℕ → Bool | ∀ j : Fin m, c (K + j.val) = u j} := by
        have hce : {c : ℕ → Bool | ∀ j : Fin m, c (K + j.val) = u j} =
            ⋂ j : Fin m, (fun c : ℕ → Bool ↦ c (K + j.val)) ⁻¹' {u j} := by
          ext c; simp
        rw [hce]
        exact MeasurableSet.iInter fun j ↦
          (measurable_pi_apply (K + j.val)) (MeasurableSet.singleton (u j))
      rw [← coinMeasure_agree_block K m u, ← CloneCode.measure_map_coin,
        Measure.map_apply CloneCode.measurable_coin hcA]
      rfl
    rw [hcoin]
  simp_rw [heval, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_pow, show (2 : ℝ≥0∞) * 2⁻¹ = 1 from
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

private theorem cloneSampleMeasure_coin_agree_tail_null {V : Type w} {x y : V} (hxy : x ≠ y)
    (K : ℕ) :
    cloneSampleMeasure V {ω | ∀ N : ℕ, K ≤ N → (ω x).coin N = (ω y).coin N} = 0 := by
  have hle : ∀ m : ℕ,
      cloneSampleMeasure V {ω | ∀ N : ℕ, K ≤ N → (ω x).coin N = (ω y).coin N} ≤
        (2⁻¹ : ℝ≥0∞) ^ m := fun m ↦ by
    rw [← cloneSampleMeasure_coin_agree_block hxy K m]
    exact measure_mono fun ω hω j ↦ hω (K + j.val) (Nat.le_add_right K j.val)
  have htend : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_bot_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle))

/-- On any countable type `V`, `CoinSeparated` holds `cloneSampleMeasure V`-almost surely. -/
theorem cloneSampleMeasure_coinSeparated {V : Type w} [Countable V] :
    cloneSampleMeasure V {ω : V → CloneCode | CoinSeparated ω} = 1 := by
  rw [← prob_compl_eq_zero_iff measurableSet_coinSeparated]
  have hsub : {ω : V → CloneCode | CoinSeparated ω}ᶜ ⊆
      ⋃ (p : {p : V × V // p.1 ≠ p.2}) (a : ℕ) (b : ℕ),
        {ω | ∀ N : ℕ, max a b + 1 ≤ N → (ω p.val.1).coin N = (ω p.val.2).coin N} := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq, coinSeparated_iff, not_forall, not_exists, not_and,
      Classical.not_not] at hω
    rcases hω with ⟨x, y, hxy, hN⟩
    exact mem_iUnion.mpr ⟨⟨(x, y), hxy⟩, mem_iUnion.mpr ⟨(ω x).arrival,
      mem_iUnion.mpr ⟨(ω y).arrival, hN⟩⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ measure_iUnion_null fun a ↦
    measure_iUnion_null fun b ↦ ?_)
  exact cloneSampleMeasure_coin_agree_tail_null p.property (max a b + 1)

private theorem cloneSampleMeasure_compl_arrival_slot_null {V : Type w} [Infinite V] (S : Set V)
    (hS : S.Finite) (N idx : ℕ) :
    cloneSampleMeasure V {ω : V → CloneCode |
      ∀ y : V, y ∉ S → ¬ ((ω y).arrival = N ∧ (ω y).slot = idx)} = 0 := by
  let q : ℝ≥0∞ := CloneCode.measure {ξ : CloneCode | ξ.arrival = N ∧ ξ.slot = idx}ᶜ
  have hq : q < 1 := CloneCode.measure_compl_arrival_slot_lt_one N idx
  have hle : ∀ m : ℕ,
      cloneSampleMeasure V {ω | ∀ y : V, y ∉ S → ¬ ((ω y).arrival = N ∧ (ω y).slot = idx)} ≤
        q ^ m := fun m ↦ by
    obtain ⟨F, hFS, hFcard⟩ := hS.infinite_compl.exists_subset_card_eq m
    have hsub : {ω : V → CloneCode | ∀ y : V, y ∉ S → ¬ ((ω y).arrival = N ∧ (ω y).slot = idx)} ⊆
        Set.pi F (fun _ ↦ {ξ : CloneCode | ξ.arrival = N ∧ ξ.slot = idx}ᶜ) := by
      intro ω hω y hy
      exact hω y (hFS hy)
    have hm_pi : cloneSampleMeasure V
        (Set.pi F (fun _ ↦ {ξ : CloneCode | ξ.arrival = N ∧ ξ.slot = idx}ᶜ)) = q ^ m := by
      dsimp only [cloneSampleMeasure]
      rw [Measure.infinitePi_pi _ fun _ _ ↦ (CloneCode.measurableSet_arrival_slot N idx).compl]
      simp [q, hFcard]
    exact hm_pi ▸ measure_mono hsub
  have htend : Tendsto (fun m : ℕ ↦ q ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
  exact le_bot_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle))

/-- For each `r` and `x`, `MenuHit hno r x` holds `cloneSampleMeasure V`-almost surely. -/
theorem cloneSampleMeasure_menuHit {L : Language.{u, v}} {V : Type w} [L.Structure V] [Countable V]
    [Infinite V] (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) :
    cloneSampleMeasure V {ω : V → CloneCode | MenuHit hno r x ω} = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_menuHit hno r x)]
  have hsub : {ω : V → CloneCode | MenuHit hno r x ω}ᶜ ⊆
      ⋃ (N : ℕ) (idx : ℕ), {ω | ∀ y : V, y ∉ Set.range x →
        ¬ ((ω y).arrival = N ∧ (ω y).slot = idx)} := by
    intro ω hω
    rw [mem_compl_iff, mem_ofPred_eq, menuHit_def] at hω
    push Not at hω
    exact mem_iUnion.mpr ⟨menuStage hno r x ω,
      mem_iUnion.mpr ⟨menuTargetIdx hno r x ω, fun y hy h ↦ hω.2 y hy h.1 h.2⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null fun N ↦ measure_iUnion_null fun idx ↦
    cloneSampleMeasure_compl_arrival_slot_null (Set.range x) (Set.finite_range x) N idx)

/-- On a countably infinite structure with no algebraicity, `GoodSample hno` has full
`cloneSampleMeasure V`-measure `1`. -/
theorem cloneSampleMeasure_goodSample {L : Language.{u, v}} {V : Type w} [L.Structure V]
    [Countable V] [Infinite V] (hno : HasNoAlgebraicity L V) :
    cloneSampleMeasure V {ω : V → CloneCode | GoodSample hno ω} = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_goodSample hno)]
  have hsub : {ω : V → CloneCode | GoodSample hno ω}ᶜ =
      {ω | CoinSeparated ω}ᶜ ∪
        ⋃ (r : ℕ) (x : {x : Fin (injOrbitEnumeration V r).1 → V // Function.Injective x}),
          {ω | MenuHit hno r x.val ω}ᶜ := by
    ext ω
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, goodSample_iff, not_and_or,
      not_forall, Subtype.exists]
  rw [hsub]
  refine measure_union_null ((prob_compl_eq_zero_iff measurableSet_coinSeparated).mpr
    cloneSampleMeasure_coinSeparated) (measure_iUnion_null fun r ↦ measure_iUnion_null fun x ↦
      (prob_compl_eq_zero_iff (measurableSet_menuHit hno r x.val)).mpr
        (cloneSampleMeasure_menuHit hno r x.val))

end SampleMeasure

/-! ### 3. Ackerman–Freer–Patel Characterization Theorem -/

section MainTheorem

variable {L : Language.{u, v}} {V : Type w}

/-- Converse direction (`←`) for purely relational languages: no algebraicity produces an
`_root_.Equiv.Perm V`-invariant Borel probability measure on `StructureSpace L V` concentrated on
`S.isoClass`. -/
theorem exists_smulInvariantMeasure_isoClass_of_hasNoAlgebraicity_of_isRelational
    [L.IsRelational] [∀ n, Countable (L.Relations n)] [Countable V] [Infinite V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (S : StructureSpace L V) (hno : @HasNoAlgebraicity L V S.toStructure) :
    ∃ μ : Measure (StructureSpace L V),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ ∧
        μ S.isoClass = 1 := by
  let _ : L.Structure V := S.toStructure
  let φ : (V → CloneCode) → StructureSpace L V :=
    fun ω ↦ (StructureSpace.measurableEquivRelationalConfiguration (L := L) (V := V)).symm
      (limitConfig hno ω)
  have hφ_meas : Measurable φ :=
    (StructureSpace.measurableEquivRelationalConfiguration (L := L) (V := V)).symm.measurable.comp
      (measurable_limitConfig hno)
  have hφ_smul : ∀ (σ : _root_.Equiv.Perm V) (ω : V → CloneCode),
      φ (fun v ↦ ω (σ.symm v)) = σ • φ ω := fun σ ω ↦ by
    dsimp only [φ]
    rw [limitConfig_smul hno σ ω, StructureSpace.measurableEquivRelationalConfiguration_symm_apply,
      StructureSpace.measurableEquivRelationalConfiguration_symm_apply]
    ext n s x
    · rw [StructureSpace.relEval_smul, StructureSpace.relEval_mkSpace,
        StructureSpace.relEval_mkSpace, RelationalConfiguration.eval_perm_smul,
        RelationalConfiguration.Atom.map_atom]
    · exact isEmptyElim s
  let μ : Measure (StructureSpace L V) := (cloneSampleMeasure V).map φ
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hinv : SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ := ⟨fun σ s hs ↦ by
    dsimp only [μ]
    rw [Measure.map_apply hφ_meas ((measurable_const_smul σ) hs), Measure.map_apply hφ_meas hs]
    have hfn : (fun (ω : V → CloneCode) v ↦ ω (σ.symm v)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : V ↦ CloneCode) σ) := by
      funext ω v; simp [MeasurableEquiv.coe_piCongrLeft, _root_.Equiv.piCongrLeft_apply]
    have hpre : φ ⁻¹' ((σ • ·) ⁻¹' s) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : V ↦ CloneCode) σ) ⁻¹' (φ ⁻¹' s) := by
      ext ω; simp only [mem_preimage]; rw [← hφ_smul, congrFun hfn ω]
    rw [hpre,
      ← Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ : V ↦ CloneCode) σ).measurable
        (hs.preimage hφ_meas),
      ← hfn, cloneSampleMeasure_map_perm σ]⟩
  have hsub : {ω : V → CloneCode | GoodSample hno ω} ⊆ φ ⁻¹' S.isoClass := fun ω hω ↦ by
    have hmem := goodSample_mem_isoClass hno hω
    rw [StructureSpace.ofStructure_toStructure,
      ← StructureSpace.measurableEquivRelationalConfiguration_symm_apply (L := L) (V := V)] at hmem
    exact hmem
  have hfull : μ S.isoClass = 1 := by
    have hone : cloneSampleMeasure V (φ ⁻¹' S.isoClass) = 1 :=
      le_antisymm (prob_le_one) (cloneSampleMeasure_goodSample hno ▸ measure_mono hsub)
    dsimp only [μ]
    rw [Measure.map_apply hφ_meas (StructureSpace.measurableSet_isoClass S), hone]
  exact ⟨μ, hprob, hinv, hfull⟩

/-- Converse direction (`←`) for arbitrary countable vocabularies via
`StructureSpace.toGraphSpace`. -/
theorem exists_smulInvariantMeasure_isoClass_of_hasNoAlgebraicity
    [Countable V] [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (S : StructureSpace L V) (hno : @HasNoAlgebraicity L V S.toStructure) :
    ∃ μ : Measure (StructureSpace L V),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ ∧
        μ S.isoClass = 1 := by
  have _ : ∀ n, Countable (L.graphLanguage.Relations n) := fun n ↦
    Function.Injective.countable
      (f := fun R : L.graphLanguage.Relations n ↦ (⟨n, R⟩ : Σ k, L.graphLanguage.Relations k))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hno_gr : @HasNoAlgebraicity L.graphLanguage V S.toGraphSpace.toStructure := by
    rw [StructureSpace.toStructure_toGraphSpace, hasNoAlgebraicity_graphExpansion_iff]
    exact hno
  obtain ⟨μgr, hprob_gr, hinv_gr, hfull_gr⟩ :=
    exists_smulInvariantMeasure_isoClass_of_hasNoAlgebraicity_of_isRelational
      S.toGraphSpace hno_gr
  have hemb := StructureSpace.measurableEmbedding_toGraphSpace (L := L) (V := V)
  let μ : Measure (StructureSpace L V) := μgr.comap StructureSpace.toGraphSpace
  have hμ_univ : μ Set.univ = 1 := by
    dsimp only [μ]
    rw [hemb.comap_apply, Set.image_univ]
    exact le_antisymm (prob_le_one)
      (hfull_gr ▸ measure_mono (StructureSpace.isoClass_toGraphSpace_subset_range S))
  have hμ_inv : SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ := ⟨fun g s _ ↦ by
    dsimp only [μ]
    rw [hemb.comap_apply, hemb.comap_apply]
    have himg : StructureSpace.toGraphSpace '' ((g • ·) ⁻¹' s) =
        (g • ·) ⁻¹' (StructureSpace.toGraphSpace '' s) := by
      ext T; refine ⟨?_, ?_⟩
      · rintro ⟨X, hX, rfl⟩
        exact ⟨g • X, hX, StructureSpace.toGraphSpace_smul g X⟩
      · rintro ⟨X, hX, hTX⟩
        refine ⟨g⁻¹ • X, by simpa [Set.mem_preimage] using hX, ?_⟩
        rw [StructureSpace.toGraphSpace_smul, hTX]
        change g⁻¹ • g • T = T
        rw [inv_smul_smul]
    rw [himg]
    exact measure_preimage_smul_of_nullMeasurableSet
      ((hemb.measurableSet_image.mpr ‹MeasurableSet s›).nullMeasurableSet) g⟩
  have hμ_iso : μ S.isoClass = 1 := by
    dsimp only [μ]
    rw [hemb.comap_apply]
    have himg : StructureSpace.toGraphSpace '' S.isoClass = (S.toGraphSpace).isoClass := by
      ext T; refine ⟨?_, ?_⟩
      · rintro ⟨X, hX, rfl⟩
        obtain ⟨g, rfl⟩ :=
          _root_.MulAction.mem_orbit_iff.mp (StructureSpace.isoClass_eq_orbit S ▸ hX)
        rw [StructureSpace.toGraphSpace_smul, StructureSpace.isoClass_eq_orbit,
          _root_.MulAction.mem_orbit_iff]
        exact ⟨g, rfl⟩
      · intro hT
        obtain ⟨g, rfl⟩ := _root_.MulAction.mem_orbit_iff.mp
          (StructureSpace.isoClass_eq_orbit S.toGraphSpace ▸ hT)
        exact ⟨g • S,
          by rw [StructureSpace.isoClass_eq_orbit, _root_.MulAction.mem_orbit_iff]; exact ⟨g, rfl⟩,
          StructureSpace.toGraphSpace_smul g S⟩
    rw [himg, hfull_gr]
  exact ⟨μ, ⟨hμ_univ⟩, hμ_inv, hμ_iso⟩

/-- Forward direction (`→`): any structure admitting an `_root_.Equiv.Perm V`-invariant Borel
probability measure on its isomorphism orbit has no algebraicity. -/
theorem hasNoAlgebraicity_of_exists_smulInvariantMeasure_isoClass
    [Countable V] [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L V)
    (h : ∃ μ : Measure (StructureSpace L V),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ ∧
        μ M.isoClass = 1) :
    @HasNoAlgebraicity L V M.toStructure := by
  let _ : L.Structure V := M.toStructure
  by_contra hnot
  obtain ⟨μ, hprob, hinv, hfull⟩ := h
  rw [hasNoAlgebraicity_iff_forall_tuple, not_forall] at hnot
  rcases hnot with ⟨n, hn⟩
  rw [not_forall] at hn
  rcases hn with ⟨a, ha⟩
  have hex_b : ∃ b : V, b ∈ @tupleAutAcl L V M.toStructure n a ∧ b ∉ Set.range a := by
    by_contra hnone
    push Not at hnone
    exact ha (Set.Subset.antisymm hnone (@subset_autAcl L V M.toStructure (Set.range a)))
  rcases hex_b with ⟨b, hb_acl, hb_not⟩
  let M' := M.orbitCompletion
  let L' := @orbitLanguage L V M.toStructure
  have _ : ∀ m, Countable (L'.Functions m) := fun m ↦ inferInstanceAs (Countable (L.Functions m))
  have _ : ∀ m, Countable (L'.Relations m) :=
    @instCountableOrbitLanguageRelations L V M.toStructure _ _
  have hemb : MeasurableEmbedding (Subtype.val : M.isoClass → StructureSpace L V) :=
    MeasurableEmbedding.subtypeVal (StructureSpace.measurableSet_isoClass M)
  let μN : Measure M.isoClass := μ.comap Subtype.val
  have hμN_univ : μN Set.univ = 1 := by
    dsimp only [μN]
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe, hfull]
  have _ : IsProbabilityMeasure μN := ⟨hμN_univ⟩
  have _ : SMulInvariantMeasure (_root_.Equiv.Perm V) M.isoClass μN := ⟨fun g s _ ↦ by
    dsimp only [μN]
    rw [hemb.comap_apply, hemb.comap_apply]
    have himg : Subtype.val '' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (Subtype.val '' s) := by
      ext T; refine ⟨fun ⟨X, hX, hXT⟩ ↦ ⟨g • X, hX, hXT ▸ rfl⟩, ?_⟩
      rintro ⟨X, hX, hXT⟩
      exact ⟨g⁻¹ • X, by simpa [Set.mem_preimage] using hX, by simp [hXT]⟩
    rw [himg]
    exact measure_preimage_smul_of_nullMeasurableSet
      ((hemb.measurableSet_image.mpr ‹MeasurableSet s›).nullMeasurableSet) g⟩
  let Φ := (StructureSpace.orbitReductIsoClassMeasurableEquiv M).symm
  let μX : Measure M'.isoClass := μN.map Φ
  have hμX_univ : μX Set.univ = 1 := by
    dsimp only [μX]
    rw [Measure.map_apply Φ.measurable MeasurableSet.univ, Set.preimage_univ, hμN_univ]
  have _ : IsProbabilityMeasure μX := ⟨hμX_univ⟩
  have _ : SMulInvariantMeasure (_root_.Equiv.Perm V) M'.isoClass μX :=
    MeasureTheory.smulInvariantMeasure_map μN Φ
      (StructureSpace.orbitReductIsoClassMeasurableEquiv_symm_smul M) Φ.measurable
  have hRUH : @IsRUltrahomogeneous L' V M'.toStructure :=
    StructureSpace.isRUltrahomogeneous_orbitCompletion M
  let _ : L'.Structure V := M'.toStructure
  obtain ⟨P, hP⟩ := (isRUltrahomogeneous_iff.mp hRUH).2 a
  obtain ⟨R, hR⟩ := (isRUltrahomogeneous_iff.mp hRUH).2 (Fin.snoc a b)
  have hM'_P : M'.relEval P a = true := by
    rw [← StructureSpace.toStructure_relMap, capturesQFType_iff.mp hP a]
  have hcov : (Set.univ : Set M'.isoClass) =
      ⋃ c : Fin n → V, {N' : M'.isoClass | N'.val.relEval P c = true} := by
    ext N'
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    have hN'orb : N'.val ∈ _root_.MulAction.orbit (_root_.Equiv.Perm V) M' :=
      StructureSpace.isoClass_eq_orbit M' ▸ N'.property
    obtain ⟨τ, hτ⟩ := _root_.MulAction.mem_orbit_iff.mp hN'orb
    refine ⟨τ ∘ a, ?_⟩
    rw [← hτ, StructureSpace.relEval_smul]
    simpa [Function.comp_def] using hM'_P
  have hex_c : ∃ c : Fin n → V,
      0 < μX {N' : M'.isoClass | N'.val.relEval P c = true} := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ c : Fin n → V,
        μX {N' : M'.isoClass | N'.val.relEval P c = true} = 0 :=
      fun c ↦ le_bot_iff.mp (hnone c)
    have h0 : μX (Set.univ : Set M'.isoClass) = 0 := by
      rw [hcov]; exact measure_iUnion_null hzero
    rw [hμX_univ] at h0
    exact one_ne_zero h0
  rcases hex_c with ⟨c, hc_pos⟩
  let E : Set M'.isoClass := {N' : M'.isoClass | N'.val.relEval P c = true}
  have hE_meas : MeasurableSet E :=
    (StructureSpace.measurableSet_setOf_relEval P c true).preimage measurable_subtypeVal
  have hE_y_meas : ∀ y : V,
      MeasurableSet (E ∩ {N' : M'.isoClass | N'.val.relEval R (Fin.snoc c y) = true}) :=
    fun y ↦ hE_meas.inter
      ((StructureSpace.measurableSet_setOf_relEval R (Fin.snoc c y) true).preimage
        measurable_subtypeVal)
  have hb_acl' : b ∈ @tupleAutAcl L' V M'.toStructure n a := by
    rwa [StructureSpace.tupleAutAcl_orbitCompletion M a]
  rw [mem_tupleAutAcl_iff, mem_autAcl_iff] at hb_acl'
  let O := hb_acl'.toFinset
  have hbO : b ∈ O := hb_acl'.mem_toFinset.mpr (mem_autOrbit_iff.mpr ⟨1, one_mem _, rfl⟩)
  have hk_pos : 0 < O.card := Finset.card_pos.mpr ⟨b, hbO⟩
  have hdisjO : ∀ x ∈ O, x ∉ Set.range a := fun x hx ⟨i, hi⟩ ↦ by
    obtain ⟨σ, hσ_fix, hσ⟩ := mem_autOrbit_iff.mp (hb_acl'.mem_toFinset.mp hx)
    have hfix : σ (a i) = a i := mem_autFixingSubgroup_iff.mp hσ_fix (a i) ⟨i, rfl⟩
    have hbi : b = a i := σ.injective (hσ.trans (hi.symm.trans hfix.symm))
    exact hb_not ⟨i, hbi.symm⟩
  have hfiber (N' : M'.isoClass) (hN' : N' ∈ E) :
      ∃ η : _root_.Equiv.Perm V, η • M' = N'.val ∧ (η : V → V) ∘ a = c ∧
        {y : V | N'.val.relEval R (Fin.snoc c y) = true} = η '' (O : Set V) := by
    have hN'orb : N'.val ∈ _root_.MulAction.orbit (_root_.Equiv.Perm V) M' :=
      StructureSpace.isoClass_eq_orbit M' ▸ N'.property
    obtain ⟨τ, hτ⟩ := _root_.MulAction.mem_orbit_iff.mp hN'orb
    have hτP : M'.relEval P (τ.symm ∘ c) = true := by
      have hN'P : N'.val.relEval P c = true := hN'
      rwa [← hτ, StructureSpace.relEval_smul] at hN'P
    have hqf : SameQFType L' a (τ.symm ∘ c) := (capturesQFType_iff.mp hP _).mp hτP
    obtain ⟨ρ, hρ⟩ := (isUltrahomogeneous_iff_sameQFType.mp hRUH.1 a (τ.symm ∘ c)).mp hqf
    let η : _root_.Equiv.Perm V := τ * ρ.toEquiv
    have hηM : η • M' = N'.val := by
      have hρM : ρ.toEquiv • M' = M' :=
        StructureSpace.smul_eq_self_iff_exists_aut.mpr ⟨ρ, rfl⟩
      rw [mul_smul, hρM, hτ]
    have hηa : (η : V → V) ∘ a = c := funext fun i ↦ by
      change τ (ρ (a i)) = c i
      have := congrFun hρ i
      simp only [Function.comp_apply] at this
      rw [this]; exact τ.apply_symm_apply (c i)
    refine ⟨η, hηM, hηa, ?_⟩
    ext y
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, O, Set.Finite.mem_toFinset,
      mem_autOrbit_iff]
    have hcomp : η.symm ∘ Fin.snoc c y = Fin.snoc a (η.symm y) := funext <| Fin.lastCases
      (by simp) fun i ↦ by
        simp only [Function.comp_apply, Fin.snoc_castSucc]
        rw [← congrFun hηa i]
        exact η.symm_apply_apply (a i)
    rw [← hηM, StructureSpace.relEval_smul]
    change M'.relEval R (η.symm ∘ Fin.snoc c y) = true ↔ _
    rw [hcomp, ← StructureSpace.toStructure_relMap, capturesQFType_iff.mp hR]
    constructor
    · intro hqfy
      obtain ⟨σ, hσ⟩ := (isUltrahomogeneous_iff_sameQFType.mp hRUH.1 _ _).mp hqfy
      have hσ_fix : σ ∈ autFixingSubgroup L' (Set.range a) :=
        mem_autFixingSubgroup_iff.mpr fun _ ⟨i, hi⟩ ↦ by
          simpa [← hi] using congrFun hσ i.castSucc
      have hσ_b : σ b = η.symm y := by simpa using congrFun hσ (Fin.last n)
      exact ⟨η.symm y, ⟨σ, hσ_fix, hσ_b⟩, η.apply_symm_apply y⟩
    · rintro ⟨w, ⟨σ, hσ_fix, hσw⟩, rfl⟩
      have hσeq : σ ∘ Fin.snoc a b = Fin.snoc a w := funext <| Fin.lastCases
        (by simpa using hσw) fun i ↦ by
          simpa using mem_autFixingSubgroup_iff.mp hσ_fix (a i) ⟨i, rfl⟩
      have hww : η.symm (η w) = w := η.symm_apply_apply w
      rw [hww]
      exact (isUltrahomogeneous_iff_sameQFType.mp hRUH.1 _ _).mpr ⟨σ, hσeq⟩
  have hpt : ∀ N' : M'.isoClass,
      ∑' y : ↥(Set.range c)ᶜ,
        ((E ∩ {N'' : M'.isoClass | N''.val.relEval R (Fin.snoc c y.val) = true}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) N') =
        (O.card : ℝ≥0∞) * (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) N') := fun N' ↦ by
    classical
    by_cases hN' : N' ∈ E
    · obtain ⟨η, -, hηa, hfib⟩ := hfiber N' hN'
      rw [Set.indicator_of_mem hN', mul_one]
      let f : O → ↥(Set.range c)ᶜ := fun w ↦ ⟨η w.val, fun ⟨i, hi⟩ ↦
        hdisjO w.val w.property ⟨i, η.injective ((congrFun hηa i).trans hi)⟩⟩
      have hf_inj : Function.Injective f := fun _ _ h ↦
        Subtype.ext (η.injective (congrArg Subtype.val h))
      let s : Finset ↥(Set.range c)ᶜ := Finset.univ.image f
      rw [tsum_eq_sum (s := s)]
      · have hconst_sum : ∑ y ∈ s,
            (E ∩ {N'' : M'.isoClass | N''.val.relEval R (Fin.snoc c y.val) = true}).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) N' = ∑ _ ∈ s, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun y hy ↦ by
            dsimp only [s] at hy
            obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hy
            have hmem_fib : (f w).val ∈ {z : V | N'.val.relEval R (Fin.snoc c z) = true} := by
              rw [hfib]; exact ⟨w.val, w.property, rfl⟩
            exact Set.indicator_of_mem
              (s := E ∩ {N'' : M'.isoClass | N''.val.relEval R (Fin.snoc c (f w).val) = true})
              ⟨hN', hmem_fib⟩ _
        rw [hconst_sum, Finset.sum_const, Finset.card_image_of_injective _ hf_inj,
          Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
      · intro y hy
        by_contra hne
        have hy_mem : N' ∈ E ∩ {N'' : M'.isoClass | N''.val.relEval R (Fin.snoc c y.val) = true} :=
          by_contra fun hnot ↦ hne (Set.indicator_of_notMem hnot _)
        have hyR : y.val ∈ {z : V | N'.val.relEval R (Fin.snoc c z) = true} := hy_mem.2
        rw [hfib] at hyR
        rcases hyR with ⟨w, hwO, hwy⟩
        exact hy (Finset.mem_image.mpr ⟨(⟨w, hwO⟩ : O), Finset.mem_univ _, Subtype.ext hwy⟩)
    · rw [Set.indicator_of_notMem hN', mul_zero]
      have hzero : ∀ y : ↥(Set.range c)ᶜ,
          (E ∩ {N'' : M'.isoClass | N''.val.relEval R (Fin.snoc c y.val) = true}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) N' = 0 := fun y ↦
        Set.indicator_of_notMem
          (s := E ∩ {N'' : M'.isoClass | N''.val.relEval R (Fin.snoc c y.val) = true})
          (fun h ↦ hN' h.1) _
      simp only [hzero, tsum_zero]
  obtain ⟨y₁₀, hy₁₀⟩ := (Set.finite_range c).infinite_compl.nonempty
  let y₁ : ↥(Set.range c)ᶜ := ⟨y₁₀, hy₁₀⟩
  have hconst : ∀ y : ↥(Set.range c)ᶜ,
      μX (E ∩ {N' : M'.isoClass | N'.val.relEval R (Fin.snoc c y.val) = true}) =
        μX (E ∩ {N' : M'.isoClass | N'.val.relEval R (Fin.snoc c y₁.val) = true}) := by
    intro y
    classical
    let σ : _root_.Equiv.Perm V := _root_.Equiv.swap y.val y₁.val
    have hσc : (σ : V → V) ∘ c = c := funext fun i ↦
      _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ y.property ⟨i, h⟩) (fun h ↦ y₁.property ⟨i, h⟩)
    have hσ_snoc : (σ : V → V) ∘ Fin.snoc c y.val = Fin.snoc c y₁.val := funext <| Fin.lastCases
      (by simp [σ]) fun i ↦ by simpa using congrFun hσc i
    have hpre : (σ • · : M'.isoClass → M'.isoClass) ⁻¹'
        (E ∩ {N' : M'.isoClass | N'.val.relEval R (Fin.snoc c y.val) = true}) =
        (E ∩ {N' : M'.isoClass | N'.val.relEval R (Fin.snoc c y₁.val) = true}) := by
      ext N'
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, E,
        StructureSpace.coe_smul_isoClass, StructureSpace.relEval_smul]
      have hσinv : σ.symm = σ := _root_.Equiv.symm_swap y.val y₁.val
      rw [hσinv, show (σ : V → V) ∘ c = c from hσc, hσ_snoc]
    rw [← hpre, measure_preimage_smul]
  have hint :
      ∑' y : ↥(Set.range c)ᶜ,
        μX (E ∩ {N' : M'.isoClass | N'.val.relEval R (Fin.snoc c y.val) = true}) =
        (O.card : ℝ≥0∞) * μX E := by
    have hts : ∫⁻ N', ∑' y : ↥(Set.range c)ᶜ,
        ((E ∩ {N'' : M'.isoClass | N''.val.relEval R (Fin.snoc c y.val) = true}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) N') ∂μX =
        ∫⁻ N', (O.card : ℝ≥0∞) * (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) N') ∂μX :=
      lintegral_congr hpt
    rw [lintegral_tsum
        (f := fun (y : ↥(Set.range c)ᶜ) (N'' : M'.isoClass) ↦
          (E ∩ {N'' : M'.isoClass | N''.val.relEval R (Fin.snoc c y.val) = true}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) N'')
        (fun y ↦ (measurable_const.indicator (hE_y_meas y.val)).aemeasurable),
      lintegral_const_mul _ (measurable_const.indicator hE_meas)] at hts
    simp_rw [lintegral_indicator (hE_y_meas _), lintegral_indicator hE_meas,
      setLIntegral_const, one_mul] at hts
    exact hts
  let q := μX (E ∩ {N' : M'.isoClass | N'.val.relEval R (Fin.snoc c y₁.val) = true})
  have hts_q : ∑' _ : ↥(Set.range c)ᶜ, q = (O.card : ℝ≥0∞) * μX E := by
    dsimp only [q]
    rw [tsum_congr fun y ↦ (hconst y).symm]
    exact hint
  have h_inf : Infinite ↥(Set.range c)ᶜ := (Set.finite_range c).infinite_compl.to_subtype
  by_cases hq0 : q = 0
  · simp only [hq0, tsum_zero] at hts_q
    have hmul0 := hts_q.symm
    rcases mul_eq_zero.mp hmul0 with hk0 | hE0
    · exact hk_pos.ne' (Nat.cast_eq_zero.mp hk0)
    · exact hc_pos.ne' hE0
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hq0] at hts_q
    have hlt : (O.card : ℝ≥0∞) * μX E < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top μX E)
    exact hlt.ne hts_q.symm

/-- **Ackerman–Freer–Patel Characterization:**
over a countably infinite carrier `V` in a countable first-order vocabulary `L`, a structure
`M: StructureSpace L V` admits an `Equiv.Perm V`-invariant Borel probability measure
concentrated on its isomorphism orbit `M.isoClass` iff `M.toStructure` has no algebraicity. -/
theorem exists_smulInvariantMeasure_isoClass_iff
    [Countable V] [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L V) :
    (∃ μ : Measure (StructureSpace L V),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ ∧
        μ M.isoClass = 1) ↔
      @HasNoAlgebraicity L V M.toStructure :=
  ⟨hasNoAlgebraicity_of_exists_smulInvariantMeasure_isoClass M,
    exists_smulInvariantMeasure_isoClass_of_hasNoAlgebraicity M⟩

/-- Structure-type formulation of the Ackerman–Freer–Patel theorem via
`StructureSpace.ofStructure L V`. -/
theorem ackerman_freer_patel_theorem (L : Language.{u, v}) (V : Type w) [L.Structure V]
    [Countable V] [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)] :
    (∃ μ : Measure (StructureSpace L V),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ ∧
        μ (StructureSpace.ofStructure L V).isoClass = 1) ↔
      HasNoAlgebraicity L V := by
  have h := exists_smulInvariantMeasure_isoClass_iff (StructureSpace.ofStructure L V)
  rwa [StructureSpace.toStructure_ofStructure] at h

end MainTheorem

/-! ### 4. Finite-Carrier Sharpness and Canonical Examples -/

section FiniteAndExamples

/-- Finite-carrier sharpness: on every nonempty finite
carrier `V`, every structure `M: StructureSpace L V` admits an `Equiv.Perm V`-invariant Borel
probability measure on `M.isoClass` even though `HasNoAlgebraicity` fails. -/
theorem exists_smulInvariantMeasure_isoClass_of_finite {L : Language.{u, v}} {V : Type w}
    [Finite V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (M : StructureSpace L V) :
    (∃ μ : Measure (StructureSpace L V),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ ∧
        μ M.isoClass = 1) ∧
      ¬ @HasNoAlgebraicity L V M.toStructure := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (_root_.Equiv.Perm V)
  let _ : MeasurableSpace (_root_.Equiv.Perm V) := ⊤
  have _ : DiscreteMeasurableSpace (_root_.Equiv.Perm V) := ⟨fun _ ↦ trivial⟩
  let φ : _root_.Equiv.Perm V → StructureSpace L V := fun σ ↦ σ • M
  have hφ_meas : Measurable φ := Measurable.of_discrete
  let c : ℝ≥0∞ := (Fintype.card (_root_.Equiv.Perm V) : ℝ≥0∞)⁻¹
  let μ : Measure (StructureSpace L V) := c • (Measure.count.map φ)
  have hcard_ne0 : (Fintype.card (_root_.Equiv.Perm V) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hcard_neTop : (Fintype.card (_root_.Equiv.Perm V) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [smul_apply, smul_eq_mul, Measure.map_apply hφ_meas MeasurableSet.univ,
      Set.preimage_univ, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
      ENNReal.inv_mul_cancel hcard_ne0 hcard_neTop]⟩
  have hinv : SMulInvariantMeasure (_root_.Equiv.Perm V) (StructureSpace L V) μ := ⟨fun g s hs ↦ by
    dsimp only [μ]
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [Measure.map_apply hφ_meas ((measurable_const_smul g) hs), Measure.map_apply hφ_meas hs]
    have hpre : φ ⁻¹' ((g • ·) ⁻¹' s) = (g * ·) ⁻¹' (φ ⁻¹' s) := by
      ext σ; simp [φ, mul_smul]
    have hpre' : (g * ·) ⁻¹' (φ ⁻¹' s) = (g⁻¹ * ·) '' (φ ⁻¹' s) := by
      ext σ
      exact ⟨fun h ↦ ⟨g * σ, h, by simp⟩, fun ⟨τ, hτ, h⟩ ↦ h ▸ by simpa using hτ⟩
    rw [hpre, hpre', Measure.count_apply .of_discrete, Measure.count_apply .of_discrete,
      (mul_right_injective g⁻¹).encard_image]⟩
  have hfull : μ M.isoClass = 1 := by
    have hsub : Set.univ ⊆ φ ⁻¹' M.isoClass := fun σ _ ↦ by
      rw [Set.mem_preimage, StructureSpace.isoClass_eq_orbit, _root_.MulAction.mem_orbit_iff]
      exact ⟨σ, rfl⟩
    have hle : (1 : ℝ≥0∞) ≤ μ M.isoClass := by
      have hcnt : Measure.count (φ ⁻¹' M.isoClass) = Fintype.card (_root_.Equiv.Perm V) := by
        rw [Set.eq_univ_iff_forall.mpr (fun σ ↦ hsub (Set.mem_univ σ)), Measure.count_univ,
          ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
      dsimp only [μ]
      rw [smul_apply, smul_eq_mul]
      calc (1 : ℝ≥0∞) = c * Fintype.card (_root_.Equiv.Perm V) :=
            (ENNReal.inv_mul_cancel hcard_ne0 hcard_neTop).symm
        _ = c * Measure.count (φ ⁻¹' M.isoClass) := by rw [hcnt]
        _ ≤ c * (Measure.count.map φ) M.isoClass := by
            gcongr; exact Measure.le_map_apply hφ_meas.aemeasurable M.isoClass
    exact le_antisymm (hprob.measure_univ ▸ measure_mono (Set.subset_univ _)) hle
  exact ⟨⟨μ, hprob, hinv, hfull⟩, @not_hasNoAlgebraicity_of_finite L V M.toStructure _ _⟩

/-- Positive witness: `Language.empty` on `ℕ` admits a `Equiv.Perm ℕ`-invariant Borel probability
measure on its isomorphism class. -/
theorem exists_smulInvariantMeasure_empty_nat :
    ∃ μ : Measure (StructureSpace Language.empty ℕ),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (_root_.Equiv.Perm ℕ) (StructureSpace Language.empty ℕ) μ ∧
        μ (@StructureSpace.ofStructure Language.empty ℕ Language.emptyStructure).isoClass = 1 :=
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  (ackerman_freer_patel_theorem Language.empty ℕ).mpr hasNoAlgebraicity_empty_nat

/-- Positive witness: `(ℚ, ≤)` admits a `Equiv.Perm ℚ`-invariant Borel probability measure on its
isomorphism class. -/
theorem exists_smulInvariantMeasure_rat_order :
    ∃ μ : Measure (StructureSpace Language.order ℚ),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (_root_.Equiv.Perm ℚ) (StructureSpace Language.order ℚ) μ ∧
        μ (@StructureSpace.ofStructure Language.order ℚ
          (Language.orderStructure ℚ)).isoClass = 1 :=
  let _ := Language.orderStructure ℚ
  (ackerman_freer_patel_theorem Language.order ℚ).mpr hasNoAlgebraicity_rat_order

/-- Directed integer successor relation structure `(ℤ, y = x + 1)` in `Language.graph`. -/
@[instance_reducible] def intSuccStructure : Language.graph.Structure ℤ where
  funMap f := Empty.elim f
  RelMap | .adj, x => x 1 = x 0 + 1

private lemma aut_intSuccStructure_eq (g : @Language.Equiv Language.graph ℤ ℤ
    intSuccStructure intSuccStructure) (z : ℤ) : g z = g 0 + z := by
  have hstep : ∀ k : ℤ, g (k + 1) = g k + 1 := fun k ↦
    (@Language.Equiv.map_rel Language.graph ℤ ℤ intSuccStructure intSuccStructure
      g 2 adj ![k, k + 1]).mpr rfl
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← Int.add_assoc, hstep (n : ℤ), ih]
  | pred n ih =>
    have h := hstep (-((n : ℤ) + 1))
    rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) from by ring, ih] at h
    rw [show -(n : ℤ) - 1 = -((n : ℤ) + 1) from by ring]
    omega

private def shiftAut_intSucc (k : ℤ) :
    @Language.Equiv Language.graph ℤ ℤ intSuccStructure intSuccStructure :=
  @Language.Equiv.mk Language.graph ℤ ℤ intSuccStructure intSuccStructure
    (_root_.Equiv.addRight k) (fun f ↦ Empty.elim f) fun {n} R x ↦ by
      rcases R with ⟨⟩
      change x 1 + k = x 0 + k + 1 ↔ x 1 = x 0 + 1
      omega

/-- Negative witness: the integer successor structure
`(ℤ, S)` satisfies `autAcl ∅ = ∅` yet `autAcl {0} = Set.univ`, and hence admits no
`_root_.Equiv.Perm ℤ`-invariant Borel probability measure concentrated on its isomorphism orbit. -/
theorem not_exists_smulInvariantMeasure_int_succ :
    let S := @StructureSpace.ofStructure Language.graph ℤ intSuccStructure
    @autAcl Language.graph ℤ S.toStructure ∅ = ∅ ∧
      @autAcl Language.graph ℤ S.toStructure {0} = Set.univ ∧
      ¬ @HasNoAlgebraicity Language.graph ℤ S.toStructure ∧
      ¬ ∃ μ : Measure (StructureSpace Language.graph ℤ),
        IsProbabilityMeasure μ ∧
          SMulInvariantMeasure (_root_.Equiv.Perm ℤ) (StructureSpace Language.graph ℤ) μ ∧
          μ S.isoClass = 1 := by
  let _ : Language.graph.Structure ℤ := intSuccStructure
  let S := @StructureSpace.ofStructure Language.graph ℤ intSuccStructure
  have hemp : @autAcl Language.graph ℤ S.toStructure ∅ = ∅ := by
    ext z; simp only [mem_autAcl_iff, mem_empty_iff_false, iff_false]
    intro hfin
    rw [StructureSpace.toStructure_ofStructure] at hfin
    let f : ℤ → autOrbit Language.graph (∅ : Set ℤ) z :=
      fun k ↦ ⟨z + k, mem_autOrbit_iff.mpr
        ⟨shiftAut_intSucc k, mem_autFixingSubgroup_iff.mpr fun _ h ↦ False.elim h, rfl⟩⟩
    have hf : Function.Injective f := fun k₁ k₂ h ↦ by
      have := congrArg Subtype.val h; dsimp [f] at this; omega
    have _ : Finite ℤ := @Finite.of_injective _ _ hfin.to_subtype f hf
    exact _root_.not_finite ℤ
  have hzero : @autAcl Language.graph ℤ S.toStructure {0} = Set.univ := by
    rw [StructureSpace.toStructure_ofStructure]
    refine Set.eq_univ_of_forall fun z ↦ mem_autAcl_iff.mpr ?_
    refine Set.Finite.subset (Set.finite_singleton z) ?_
    rintro w ⟨g, hg, rfl⟩
    have hg0 : g 0 = 0 := mem_autFixingSubgroup_iff.mp hg 0 rfl
    have hgz := aut_intSuccStructure_eq g z
    rw [hg0, zero_add] at hgz
    exact hgz
  have hnot : ¬ @HasNoAlgebraicity Language.graph ℤ S.toStructure := fun h ↦ by
    have h0 := h {0}
    rw [Finset.coe_singleton, hzero] at h0
    exact Set.infinite_univ ((Set.finite_singleton (0 : ℤ)).subset h0.subset)
  refine ⟨hemp, hzero, hnot, fun h ↦ hnot ?_⟩
  exact hasNoAlgebraicity_of_exists_smulInvariantMeasure_isoClass S h

end FiniteAndExamples

end PaperLib.FirstOrder.Language
