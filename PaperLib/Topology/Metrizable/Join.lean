module

public import PaperLib.Topology.BorsukUlam.TopologicalJoin
public import PaperLib.Topology.Metrizable.JoinMetric

import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences

/-!
# Metrizable Joins: Topology, Metric Independence, Embeddings, and Functoriality

This module equips `TopologicalSpace.MetrizableJoin M N` with Melikhov's metrizable join
topology, proves metric independence via sequence-convergence uniqueness for metrizable spaces,
compares $M \star N$ with the classical topological join `TopJoin X Y` (including compact
homeomorphism and a noncompact counterexample $\mathbb{N} *_{\mathrm{top}} \{0\}$ failing first
countability), and establishes closed/open embeddings and functorial preservation laws.

## Main declarations

- `TopologicalSpace.eq_of_tendsto_seq_iff`: two metrizable topologies with the same convergent
  sequences coincide.
- `TopologicalSpace.MetrizableJoin.instTopologicalSpace`,
  `TopologicalSpace.MetrizableJoin.topologicalSpace_eq_joinMetricSpace`,
  `TopologicalSpace.MetrizableJoin.metrizableSpace`: metrizable join topology and its independence
  of compatible metrics.
- `TopologicalSpace.MetrizableJoin.tendsto_left_iff_seq`,
  `TopologicalSpace.MetrizableJoin.tendsto_right_iff_seq`,
  `TopologicalSpace.MetrizableJoin.tendsto_mid_iff_seq`: topological sequence-convergence
  characterizations.
- `TopologicalSpace.MetrizableJoin.isClosedEmbedding_left`,
  `TopologicalSpace.MetrizableJoin.isClosedEmbedding_right`,
  `TopologicalSpace.MetrizableJoin.isOpenEmbedding_mid`: canonical endpoint and interior embeddings.
- `TopologicalSpace.MetrizableJoin.fromTopJoin`,
  `TopologicalSpace.MetrizableJoin.continuous_fromTopJoin`,
  `TopologicalSpace.MetrizableJoin.topJoinHomeomorph`: comparison with `TopJoin`.
- `TopologicalSpace.MetrizableJoin.continuous_map`,
  `TopologicalSpace.MetrizableJoin.isEmbedding_map`,
  `TopologicalSpace.MetrizableJoin.isClosedEmbedding_map`: functorial continuity and embedding
  preservation.
- `TopologicalSpace.MetrizableJoin.topJoinHomeomorphUnitInterval`,
  `TopologicalSpace.MetrizableJoin.not_firstCountableTopology_topJoin_nat_unit`,
  `TopologicalSpace.MetrizableJoin.not_metrizableSpace_topJoin_nat_unit`: compact agreement and
  noncompact failure of metrizability for `TopJoin`.

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology

universe u v

namespace TopologicalSpace

/-! ### 1. Sequence-Convergence Uniqueness and the Metrizable Join Topology -/

/-- Any two metrizable topologies on the same carrier sharing all convergent sequences coincide. -/
theorem eq_of_tendsto_seq_iff {X : Type*} (t₁ t₂ : TopologicalSpace X)
    (h₁ : @MetrizableSpace X t₁) (h₂ : @MetrizableSpace X t₂)
    (hseq : ∀ (u : ℕ → X) (x : X),
      @Tendsto ℕ X u atTop (@nhds X t₁ x) ↔ @Tendsto ℕ X u atTop (@nhds X t₂ x)) :
    t₁ = t₂ := by
  have hf₁ : @FirstCountableTopology X t₁ :=
    @PseudoMetrizableSpace.firstCountableTopology X t₁ h₁.toPseudoMetrizableSpace
  have hf₂ : @FirstCountableTopology X t₂ :=
    @PseudoMetrizableSpace.firstCountableTopology X t₂ h₂.toPseudoMetrizableSpace
  have hc : ∀ (ta tb : TopologicalSpace X),
      @FirstCountableTopology X ta → @FirstCountableTopology X tb →
      (∀ u x, @Tendsto ℕ X u atTop (@nhds X ta x) → @Tendsto ℕ X u atTop (@nhds X tb x)) →
      ∀ s : Set X, @IsClosed X tb s → @IsClosed X ta s := by
    intro ta tb hfa hfb hlim s hbs
    have hseq_ta : @SequentialSpace X ta := by
      let _ : TopologicalSpace X := ta
      infer_instance
    refine @IsSeqClosed.isClosed X ta hseq_ta s ?_
    intro u x hus hux
    exact (@IsClosed.isSeqClosed X tb s hbs) hus (hlim u x hux)
  ext s
  rw [← @isClosed_compl_iff X t₁ s, ← @isClosed_compl_iff X t₂ s]
  exact ⟨fun hs ↦ hc t₂ t₁ hf₂ hf₁ (fun u x ↦ (hseq u x).mpr) sᶜ hs,
    fun hs ↦ hc t₁ t₂ hf₁ hf₂ (fun u x ↦ (hseq u x).mp) sᶜ hs⟩

namespace MetrizableJoin

section SequenceAndTopology

variable {M : Type u} {N : Type v}

/-- Metrizable join topology on `MetrizableJoin M N`: when `M` and `N` are metrizable, induced
from the canonical metric `joinMetricSpace` built using `TopologicalSpace.metrizableSpaceMetric`;
otherwise the discrete topology. -/
@[no_expose]
noncomputable instance instTopologicalSpace [TopologicalSpace M] [TopologicalSpace N] :
    TopologicalSpace (MetrizableJoin M N) := by
  classical
  exact if h : MetrizableSpace M ∧ MetrizableSpace N then
    let _ : MetrizableSpace M := h.1
    let _ : MetrizableSpace N := h.2
    let _ : MetricSpace M := metrizableSpaceMetric M
    let _ : MetricSpace N := metrizableSpaceMetric N
    joinMetricSpace.toUniformSpace.toTopologicalSpace
  else
    ⊤

private lemma instTopologicalSpace_eq_joinMetricSpace [MetricSpace M] [MetricSpace N] :
    (instTopologicalSpace : TopologicalSpace (MetrizableJoin M N)) =
      (joinMetricSpace (M := M) (N := N)).toUniformSpace.toTopologicalSpace := by
  let t₁ := (instTopologicalSpace : TopologicalSpace (MetrizableJoin M N))
  let t₂ := (joinMetricSpace (M := M) (N := N)).toUniformSpace.toTopologicalSpace
  have hdef₁ : t₁ =
      (@joinMetricSpace M N (metrizableSpaceMetric M)
        (metrizableSpaceMetric N)).toUniformSpace.toTopologicalSpace := by
    change (by
      classical
      exact if h : MetrizableSpace M ∧ MetrizableSpace N then
        (@joinMetricSpace M N (@metrizableSpaceMetric M _ h.1)
          (@metrizableSpaceMetric N _ h.2)).toUniformSpace.toTopologicalSpace
      else ⊤) = _
    classical
    rw [dite_eq_left ⟨inferInstance, inferInstance⟩]
  have ht₁ : @MetrizableSpace (MetrizableJoin M N) t₁ := by
    rw [hdef₁]
    let _ : MetricSpace (MetrizableJoin M N) :=
      @joinMetricSpace M N (metrizableSpaceMetric M) (metrizableSpaceMetric N)
    infer_instance
  have ht₂ : @MetrizableSpace (MetrizableJoin M N) t₂ := by
    let _ : MetricSpace (MetrizableJoin M N) := joinMetricSpace (M := M) (N := N)
    infer_instance
  refine eq_of_tendsto_seq_iff t₁ t₂ ht₁ ht₂ fun u p ↦ ?_
  have hseq₁ : @Tendsto ℕ (MetrizableJoin M N) u atTop (@nhds _ t₁ p) ↔
      @Tendsto ℕ ℝ
        (fun k ↦ @joinDist M N (metrizableSpaceMetric M) (metrizableSpaceMetric N) p (u k))
        atTop (𝓝 0) := by
    rw [hdef₁]
    let mM := metrizableSpaceMetric M
    let mN := metrizableSpaceMetric N
    let _ := @joinMetricSpace M N mM mN
    rw [@tendsto_iff_dist_tendsto_zero (MetrizableJoin M N) ℕ
      (@joinMetricSpace M N mM mN).toPseudoMetricSpace u atTop p]
    simp only [joinMetricSpace_dist_eq]
    constructor <;> intro h <;> simpa [joinDist_comm] using h
  have hseq₂ : @Tendsto ℕ (MetrizableJoin M N) u atTop (@nhds _ t₂ p) ↔
      Tendsto (fun k ↦ joinDist p (u k)) atTop (𝓝 0) := by
    let _ := joinMetricSpace (M := M) (N := N)
    rw [@tendsto_iff_dist_tendsto_zero (MetrizableJoin M N) ℕ
      (joinMetricSpace (M := M) (N := N)).toPseudoMetricSpace u atTop p]
    simp only [joinMetricSpace_dist_eq]
    constructor <;> intro h <;> simpa [joinDist_comm] using h
  rw [hseq₁, hseq₂]
  rcases p with m | ⟨m, s, n⟩ | n
  · rw [@tendsto_joinMetric_left_iff M N (metrizableSpaceMetric M) (metrizableSpaceMetric N),
      tendsto_joinMetric_left_iff]
  · rw [@tendsto_joinMetric_mid_iff M N (metrizableSpaceMetric M) (metrizableSpaceMetric N),
      tendsto_joinMetric_mid_iff]
  · rw [@tendsto_joinMetric_right_iff M N (metrizableSpaceMetric M) (metrizableSpaceMetric N),
      tendsto_joinMetric_right_iff]

/-- The topology of `MetrizableJoin M N` agrees with the topology induced by `joinMetricSpace`
for any choice of compatible metrics on `M` and `N`. -/
theorem topologicalSpace_eq_joinMetricSpace [MetricSpace M] [MetricSpace N] :
    (instTopologicalSpace : TopologicalSpace (MetrizableJoin M N)) =
      (joinMetricSpace (M := M) (N := N)).toUniformSpace.toTopologicalSpace :=
  instTopologicalSpace_eq_joinMetricSpace

end SequenceAndTopology

/-! ### 2. Metrizability, Sequence Convergence, and Canonical Embeddings -/

section TopologicalProperties

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- The metrizable join of two metrizable spaces is metrizable. -/
instance metrizableSpace [MetrizableSpace M] [MetrizableSpace N] :
    MetrizableSpace (MetrizableJoin M N) := by
  let _ : MetricSpace M := metrizableSpaceMetric M
  let _ : MetricSpace N := metrizableSpaceMetric N
  rw [instTopologicalSpace_eq_joinMetricSpace]
  let _ : MetricSpace (MetrizableJoin M N) := joinMetricSpace
  infer_instance

private lemma tendsto_iff_joinDist_tendsto_zero [MetrizableSpace M] [MetrizableSpace N]
    {u : ℕ → MetrizableJoin M N} {p : MetrizableJoin M N} :
    Tendsto u atTop (𝓝 p) ↔
      Tendsto (fun k ↦ @joinDist M N (metrizableSpaceMetric M) (metrizableSpaceMetric N) p (u k))
        atTop (𝓝 0) := by
  let _ : MetricSpace M := metrizableSpaceMetric M
  let _ : MetricSpace N := metrizableSpaceMetric N
  rw [instTopologicalSpace_eq_joinMetricSpace]
  let _ : MetricSpace (MetrizableJoin M N) := joinMetricSpace
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [joinMetricSpace_dist_eq]
  constructor <;> intro h <;> simpa [joinDist_comm] using h

/-- Metric-independence and sequence-convergence characterization at left endpoint `left m`. -/
theorem tendsto_left_iff_seq [MetrizableSpace M] [MetrizableSpace N]
    {u : ℕ → MetrizableJoin M N} {m : M} :
    Tendsto u atTop (𝓝 (left m : MetrizableJoin M N)) ↔
      Tendsto (fun k ↦ (u k).coord) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (u k).leftProj m) atTop (𝓝 m) :=
  tendsto_iff_joinDist_tendsto_zero.trans
    (@tendsto_joinMetric_left_iff M N (metrizableSpaceMetric M) (metrizableSpaceMetric N) u m)

/-- Metric-independence and sequence-convergence characterization at right endpoint `right n`. -/
theorem tendsto_right_iff_seq [MetrizableSpace M] [MetrizableSpace N]
    {u : ℕ → MetrizableJoin M N} {n : N} :
    Tendsto u atTop (𝓝 (right n : MetrizableJoin M N)) ↔
      Tendsto (fun k ↦ (u k).coord) atTop (𝓝 (-1)) ∧
      Tendsto (fun k ↦ (u k).rightProj n) atTop (𝓝 n) :=
  tendsto_iff_joinDist_tendsto_zero.trans
    (@tendsto_joinMetric_right_iff M N (metrizableSpaceMetric M) (metrizableSpaceMetric N) u n)

/-- Metric-independence and sequence-convergence characterization at interior point `mid m s n`. -/
theorem tendsto_mid_iff_seq [MetrizableSpace M] [MetrizableSpace N]
    {u : ℕ → MetrizableJoin M N} {m : M} {s : Ioo (-1 : ℝ) 1} {n : N} :
    Tendsto u atTop (𝓝 (mid m s n : MetrizableJoin M N)) ↔
      Tendsto (fun k ↦ (u k).coord) atTop (𝓝 s.val) ∧
      Tendsto (fun k ↦ (u k).leftProj m) atTop (𝓝 m) ∧
      Tendsto (fun k ↦ (u k).rightProj n) atTop (𝓝 n) :=
  tendsto_iff_joinDist_tendsto_zero.trans
    (@tendsto_joinMetric_mid_iff M N (metrizableSpaceMetric M) (metrizableSpaceMetric N) u m s n)

private lemma continuous_of_seq {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → MetrizableJoin M N}
    (hf : ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x))) :
    Continuous f :=
  SeqContinuous.continuous (fun u x h ↦ hf u x h)

private lemma continuous_to_of_seq {X : Type*} [TopologicalSpace X] [MetrizableSpace M]
    [MetrizableSpace N] {f : MetrizableJoin M N → X}
    (hf : ∀ (u : ℕ → MetrizableJoin M N) (p : MetrizableJoin M N),
      Tendsto u atTop (𝓝 p) → Tendsto (f ∘ u) atTop (𝓝 (f p))) :
    Continuous f :=
  SeqContinuous.continuous (fun u p h ↦ hf u p h)

/-- Closed embedding of `M` into `M ⋆ N` via `left`. -/
lemma isClosedEmbedding_left [MetrizableSpace M] [MetrizableSpace N] :
    IsClosedEmbedding (left : M → MetrizableJoin M N) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ (fun _ _ ↦ left_inj.mp) ?_
  · refine continuous_of_seq fun u m hm ↦ tendsto_left_iff_seq.mpr
      ⟨by simp only [Function.comp_apply, coord_left]; exact tendsto_const_nhds,
       by simp only [Function.comp_apply, leftProj_left]; exact hm⟩
  · intro s hs
    refine IsSeqClosed.isClosed fun u p hu hup ↦ ?_
    have hpL : p ∈ Set.range (left : M → MetrizableJoin M N) := by
      rcases p with m | ⟨m, s', n⟩ | n
      · exact ⟨m, rfl⟩
      · have hcoord := (tendsto_mid_iff_seq.mp hup).1
        have hc1 : Tendsto (fun k ↦ (u k).coord) atTop (𝓝 (1 : ℝ)) :=
          tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by
            obtain ⟨m', _, hkm⟩ := hu k
            dsimp
            rw [← hkm, coord_left])
        exact False.elim (s'.property.2.ne (tendsto_nhds_unique hcoord hc1))
      · have hcoord := (tendsto_right_iff_seq.mp hup).1
        have hc1 : Tendsto (fun k ↦ (u k).coord) atTop (𝓝 (1 : ℝ)) :=
          tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by
            obtain ⟨m', _, hkm⟩ := hu k
            dsimp
            rw [← hkm, coord_left])
        exact False.elim (by linarith [tendsto_nhds_unique hcoord hc1])
    obtain ⟨m, rfl⟩ := hpL
    choose v hvs hv using hu
    have hv_lim : Tendsto v atTop (𝓝 m) := by
      have hlp := (tendsto_left_iff_seq.mp hup).2
      exact hlp.congr fun k ↦ by rw [← hv k, leftProj_left]
    exact ⟨m, hs.isSeqClosed hvs hv_lim, rfl⟩

/-- Closed embedding of `N` into `M ⋆ N` via `right`. -/
lemma isClosedEmbedding_right [MetrizableSpace M] [MetrizableSpace N] :
    IsClosedEmbedding (right : N → MetrizableJoin M N) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ (fun _ _ ↦ right_inj.mp) ?_
  · refine continuous_of_seq fun u n hn ↦ tendsto_right_iff_seq.mpr
      ⟨by simp only [Function.comp_apply, coord_right]; exact tendsto_const_nhds,
       by simp only [Function.comp_apply, rightProj_right]; exact hn⟩
  · intro s hs
    refine IsSeqClosed.isClosed fun u p hu hup ↦ ?_
    have hpR : p ∈ Set.range (right : N → MetrizableJoin M N) := by
      rcases p with m | ⟨m, s', n⟩ | n
      · have hcoord := (tendsto_left_iff_seq.mp hup).1
        have hc1 : Tendsto (fun k ↦ (u k).coord) atTop (𝓝 (-1 : ℝ)) :=
          tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by
            obtain ⟨n', _, hkn⟩ := hu k
            dsimp
            rw [← hkn, coord_right])
        exact False.elim (by linarith [tendsto_nhds_unique hcoord hc1])
      · have hcoord := (tendsto_mid_iff_seq.mp hup).1
        have hc1 : Tendsto (fun k ↦ (u k).coord) atTop (𝓝 (-1 : ℝ)) :=
          tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by
            obtain ⟨n', _, hkn⟩ := hu k
            dsimp
            rw [← hkn, coord_right])
        exact False.elim (s'.property.1.ne' (tendsto_nhds_unique hcoord hc1))
      · exact ⟨n, rfl⟩
    obtain ⟨n, rfl⟩ := hpR
    choose v hvs hv using hu
    have hv_lim : Tendsto v atTop (𝓝 n) := by
      have hrp := (tendsto_right_iff_seq.mp hup).2
      exact hrp.congr fun k ↦ by rw [← hv k, rightProj_right]
    exact ⟨n, hs.isSeqClosed hvs hv_lim, rfl⟩

lemma isClosed_range_left [MetrizableSpace M] [MetrizableSpace N] :
    IsClosed (Set.range (left : M → MetrizableJoin M N)) :=
  isClosedEmbedding_left.isClosed_range

lemma isClosed_range_right [MetrizableSpace M] [MetrizableSpace N] :
    IsClosed (Set.range (right : N → MetrizableJoin M N)) :=
  isClosedEmbedding_right.isClosed_range

/-- Open embedding of the interior product $M \times (-1, 1) \times N$ into $M \star N$. -/
lemma isOpenEmbedding_mid [MetrizableSpace M] [MetrizableSpace N] :
    IsOpenEmbedding (fun p : M × Ioo (-1 : ℝ) 1 × N ↦ mid p.1 p.2.1 p.2.2) := by
  let emb : M × Ioo (-1 : ℝ) 1 × N → MetrizableJoin M N := fun p ↦ mid p.1 p.2.1 p.2.2
  have hemb_cont : Continuous emb := by
    refine continuous_of_seq fun u ⟨m, s, n⟩ hu ↦ tendsto_mid_iff_seq.mpr ?_
    have hcoord : Continuous (fun p : M × Ioo (-1 : ℝ) 1 × N ↦ p.2.1.val) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
    refine ⟨?_, ?_, ?_⟩
    · simp only [emb, Function.comp_apply, coord_mid]
      exact hcoord.continuousAt.tendsto.comp hu
    · simp only [emb, Function.comp_apply, leftProj_mid]
      exact continuous_fst.continuousAt.tendsto.comp hu
    · simp only [emb, Function.comp_apply, rightProj_mid]
      exact (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hu
  have hemb_inj : Injective emb := by
    rintro ⟨m₁, s₁, n₁⟩ ⟨m₂, s₂, n₂⟩ h
    obtain ⟨rfl, rfl, rfl⟩ := mid_inj.mp h
    rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hemb_cont hemb_inj ?_
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨⟨m, s, n⟩, hpU, rfl⟩
  have hcompl : IsClosed (emb '' U)ᶜ := by
    refine IsSeqClosed.isClosed fun u q hu hqu ↦ ?_
    intro hmem
    obtain ⟨⟨m', s', n'⟩, hU', hq⟩ := hmem
    subst hq
    have hmid := tendsto_mid_iff_seq.mp hqu
    have hIoo : ∀ᶠ k in atTop, (u k).coord ∈ Ioo (-1 : ℝ) 1 :=
        hmid.1 (isOpen_Ioo.mem_nhds s'.property)
    let seq : ℕ → M × Ioo (-1 : ℝ) 1 × N := fun k ↦
      if h : (u k).coord ∈ Ioo (-1 : ℝ) 1 then
        ((u k).leftProj m', ⟨(u k).coord, h⟩, (u k).rightProj n')
      else (m', s', n')
    have hseq_lim : Tendsto seq atTop (𝓝 (m', s', n')) := by
      rw [nhds_prod_eq, nhds_prod_eq, tendsto_prod_iff', tendsto_prod_iff']
      refine ⟨?_, ?_, ?_⟩
      · refine hmid.2.1.congr' (hIoo.mono fun k hk ↦ ?_)
        dsimp [seq]
        rw [dite_eq_left hk]
      · rw [tendsto_subtype_rng]
        refine hmid.1.congr' (hIoo.mono fun k hk ↦ ?_)
        dsimp [seq]
        rw [dite_eq_left hk]
      · refine hmid.2.2.congr' (hIoo.mono fun k hk ↦ ?_)
        dsimp [seq]
        rw [dite_eq_left hk]
    have hU_mem : ∀ᶠ k in atTop, seq k ∈ U := hseq_lim (hU.mem_nhds hU')
    obtain ⟨k, hkIoo, hkU⟩ := (hIoo.and hU_mem).exists
    have huk : u k = emb (seq k) := by
      rcases hu_k : u k with mk | ⟨mk, sk, nk⟩ | nk
      · exfalso; rw [hu_k, coord_left] at hkIoo; linarith [hkIoo.2]
      · dsimp [seq, emb]
        have hsk : (mid mk sk nk : MetrizableJoin M N).coord ∈ Ioo (-1 : ℝ) 1 := by
          rw [coord_mid]; exact sk.property
        rw [hu_k, dite_eq_left hsk]
        simp only [leftProj_mid, rightProj_mid, coord_mid, Subtype.coe_eta]
      · exfalso; rw [hu_k, coord_right] at hkIoo; linarith [hkIoo.1]
    have hnot : u k ∉ emb '' U := hu k
    exact hnot (huk ▸ ⟨seq k, hkU, rfl⟩)
  have hopen : IsOpen (emb '' U) := isClosed_compl_iff.mp hcompl
  exact hopen.mem_nhds ⟨(m, s, n), hpU, rfl⟩

end TopologicalProperties

/-! ### 3. Comparison with the Classical Topological Join `TopJoin` -/

section TopJoinComparison

variable {X : Type u} {Y : Type u}

/-- Canonical map $X *_{\mathrm{top}} Y \to X \star Y$ sending `inl x ↦ left x`, `inr y ↦ right y`,
and `seg t x y` ($t \in (0, 1)$) to `mid x (1 - 2t) y` (reversing `[0, 1]` to `[1, -1]`). -/
noncomputable def fromTopJoin : TopJoin X Y → MetrizableJoin X Y :=
  Quotient.lift
    (fun raw ↦ match raw with
      | .inl x => left x
      | .inr (.inl y) => right y
      | .inr (.inr (t, x, y)) => by
          classical
          exact if h0 : (t : ℝ) = 0 then left x
          else if h1 : (t : ℝ) = 1 then right y
          else mid x ⟨1 - 2 * (t : ℝ),
            by constructor <;> [linarith [lt_of_le_of_ne t.property.2 h1];
              linarith [lt_of_le_of_ne t.property.1 (Ne.symm h0)]]⟩ y)
    (fun a b hab ↦ by
      classical
      rcases a with x₁ | (y₁ | ⟨t₁, x₁, y₁⟩) <;> rcases b with x₂ | (y₂ | ⟨t₂, x₂, y₂⟩)
      · exact congrArg left hab
      · exact False.elim hab
      · rcases hab with ⟨rfl, rfl⟩; simp
      · exact False.elim hab
      · exact congrArg right hab
      · rcases hab with ⟨rfl, rfl⟩; simp
      · rcases hab with ⟨rfl, rfl⟩; simp
      · rcases hab with ⟨rfl, rfl⟩; simp
      · rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp
        · simp
        · rfl)

@[simp] lemma fromTopJoin_inl (x : X) :
    (fromTopJoin (TopJoin.inl x : TopJoin X Y)) = left x := by rfl

@[simp] lemma fromTopJoin_inr (y : Y) :
    (fromTopJoin (TopJoin.inr y : TopJoin X Y)) = right y := by rfl

lemma fromTopJoin_seg_of_mem {t : unitInterval} (ht : t.val ∈ Ioo (0 : ℝ) 1) (x : X) (y : Y) :
    fromTopJoin (TopJoin.seg t x y) =
      mid x ⟨1 - 2 * t.val, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩ y := by
  classical
  change (if h0 : t.val = 0 then left x
    else if h1 : t.val = 1 then right y
    else mid x ⟨1 - 2 * t.val, _⟩ y) = _
  rw [dite_eq_right ht.1.ne', dite_eq_right ht.2.ne]

lemma fromTopJoin_bijective : Bijective (@fromTopJoin X Y) := by
  let inv : MetrizableJoin X Y → TopJoin X Y
    | left x => TopJoin.inl x
    | right y => TopJoin.inr y
    | mid x s y => TopJoin.seg ⟨(1 -
        s.val) / 2, by constructor <;> linarith [s.property.1, s.property.2]⟩ x y
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z ↦ ?_, fun p ↦ ?_⟩
  · induction z using TopJoin.ind with
    | hinl x => rfl
    | hinr y => rfl
    | hseg t x y =>
      by_cases ht0 : t.val = 0
      · have ht : t = 0 := Subtype.ext ht0
        subst ht
        simp [inv]
      · by_cases ht1 : t.val = 1
        · have ht : t = 1 := Subtype.ext ht1
          subst ht
          simp [inv]
        · have ht : t.val ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
          rw [fromTopJoin_seg_of_mem ht]
          simp only [inv]
          congr 1
          ext1
          ring
  · rcases p with x | ⟨x, s, y⟩ | y
    · rfl
    · have ht : ((1 - s.val) / 2) ∈ Ioo (0 : ℝ) 1 := by
        constructor <;> linarith [s.property.1, s.property.2]
      change fromTopJoin (TopJoin.seg ⟨(1 - s.val) / 2, _⟩ x y) = mid x s y
      rw [fromTopJoin_seg_of_mem ht]
      congr 1
      ext1
      ring
    · rfl

private lemma fromTopJoin_seg_coord (t : unitInterval) (x : X) (y : Y) :
    (fromTopJoin (TopJoin.seg t x y)).coord = 1 - 2 * t.val := by
  by_cases h0 : t.val = 0
  · have h0' : t = 0 := Subtype.ext h0
    simp [h0', TopJoin.seg_zero]
  · by_cases h1 : t.val = 1
    · have h1' : t = 1 := Subtype.ext h1
      simp [h1', TopJoin.seg_one]; norm_num
    · have hk : t.val ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩
      rw [fromTopJoin_seg_of_mem hk, coord_mid]

private lemma fromTopJoin_seg_leftProj_of_lt {t : unitInterval} (ht : t.val < 1) (x₀ x : X)
    (y : Y) :
    (fromTopJoin (TopJoin.seg t x y)).leftProj x₀ = x := by
  by_cases h0 : t.val = 0
  · have h0' : t = 0 := Subtype.ext h0
    simp [h0', TopJoin.seg_zero]
  · have hk : t.val ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), ht⟩
    rw [fromTopJoin_seg_of_mem hk, leftProj_mid]

private lemma fromTopJoin_seg_rightProj_of_pos {t : unitInterval} (ht : 0 < t.val) (y₀ : Y) (x : X)
    (y : Y) :
    (fromTopJoin (TopJoin.seg t x y)).rightProj y₀ = y := by
  by_cases h1 : t.val = 1
  · have h1' : t = 1 := Subtype.ext h1
    simp [h1', TopJoin.seg_one]
  · have hk : t.val ∈ Ioo (0 : ℝ) 1 := ⟨ht, lt_of_le_of_ne t.property.2 h1⟩
    rw [fromTopJoin_seg_of_mem hk, rightProj_mid]

/-- The canonical bijection `TopJoin X Y → MetrizableJoin X Y` is always continuous when `X` and
`Y` are metrizable. -/
theorem continuous_fromTopJoin [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] :
    Continuous (@fromTopJoin X Y) := by
  change Continuous (Quotient.lift _ _)
  refine Continuous.quotient_lift ?_ _
  rw [continuous_sum_dom]
  refine ⟨isClosedEmbedding_left.continuous, ?_⟩
  rw [continuous_sum_dom]
  refine ⟨isClosedEmbedding_right.continuous, ?_⟩
  refine continuous_of_seq fun u ⟨t, x, y⟩ hu ↦ ?_
  have ht : Tendsto (fun k ↦ ((u k).1 : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt.tendsto.comp hu
  have hx := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hu
  have hy := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hu
  change Tendsto (fun k ↦ fromTopJoin (TopJoin.seg (u k).1 (u k).2.1 (u k).2.2)) atTop
    (𝓝 (fromTopJoin (TopJoin.seg t x y)))
  have hcoord : Tendsto (fun k ↦ (fromTopJoin (TopJoin.seg (u k).1 (u k).2.1 (u k).2.2)).coord)
      atTop (𝓝 (1 - 2 * t.val)) := by
    simp_rw [fromTopJoin_seg_coord]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)
  by_cases h0 : t.val = 0
  · have h0' : t = 0 := Subtype.ext h0
    rw [h0', TopJoin.seg_zero, fromTopJoin_inl]
    refine tendsto_left_iff_seq.mpr ⟨by simpa [h0] using hcoord, ?_⟩
    have hlt1 : ∀ᶠ k in atTop, ((u k).1 : ℝ) < 1 := ht (Iio_mem_nhds (by linarith))
    exact hx.congr' (hlt1.mono fun k hk ↦ (fromTopJoin_seg_leftProj_of_lt hk x _ _).symm)
  · by_cases h1 : t.val = 1
    · have h1' : t = 1 := Subtype.ext h1
      rw [h1', TopJoin.seg_one, fromTopJoin_inr]
      have hcoord' :
          Tendsto (fun k ↦ (fromTopJoin (TopJoin.seg (u k).1 (u k).2.1 (u k).2.2)).coord)
            atTop (𝓝 (-1)) := by
        have hval : (1 : ℝ) - 2 * t.val = -1 := by rw [h1]; norm_num
        rwa [hval] at hcoord
      refine tendsto_right_iff_seq.mpr ⟨hcoord', ?_⟩
      have hgt0 : ∀ᶠ k in atTop, 0 < ((u k).1 : ℝ) := ht (Ioi_mem_nhds (by linarith))
      exact hy.congr' (hgt0.mono fun k hk ↦ (fromTopJoin_seg_rightProj_of_pos hk y _ _).symm)
    · have hmem : t.val ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩
      rw [fromTopJoin_seg_of_mem hmem]
      have hIoo : ∀ᶠ k in atTop, ((u k).1 : ℝ) ∈ Ioo (0 : ℝ) 1 := ht (isOpen_Ioo.mem_nhds hmem)
      refine tendsto_mid_iff_seq.mpr ⟨hcoord, ?_, ?_⟩
      · exact hx.congr' (hIoo.mono fun k hk ↦ (fromTopJoin_seg_leftProj_of_lt hk.2 x _ _).symm)
      · exact hy.congr' (hIoo.mono fun k hk ↦ (fromTopJoin_seg_rightProj_of_pos hk.1 y _ _).symm)

/-- For compact metrizable spaces `X` and `Y`, the classical topological join $X *_{\mathrm{top}} Y$
is homeomorphic to the metrizable join $X \star Y$. -/
noncomputable def topJoinHomeomorph [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y] :
    TopJoin X Y ≃ₜ MetrizableJoin X Y :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _
    (by
      have : CompactSpace (TopJoin.Raw X Y) := inferInstance
      exact Quotient.compactSpace)
    inferInstance
    (Equiv.ofBijective fromTopJoin fromTopJoin_bijective)
    continuous_fromTopJoin

end TopJoinComparison

/-! ### 4. Functoriality and Embedding Preservation -/

section Functoriality

variable {M : Type u} {N : Type v} {M' N' : Type*}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace M'] [TopologicalSpace N']

/-- Functorial continuity of `MetrizableJoin.map f g`. -/
theorem continuous_map [MetrizableSpace M] [MetrizableSpace N]
    [MetrizableSpace M'] [MetrizableSpace N'] {f : M → M'} {g : N → N'}
    (hf : Continuous f) (hg : Continuous g) : Continuous (map f g) := by
  refine continuous_to_of_seq fun u p hu ↦ ?_
  rcases p with m | ⟨m, s, n⟩ | n
  · obtain ⟨hc, hl⟩ := tendsto_left_iff_seq.mp hu
    rw [map_left]
    refine tendsto_left_iff_seq.mpr ⟨?_, ?_⟩
    · simpa only [Function.comp_def, coord_map] using hc
    · simpa only [Function.comp_def, leftProj_map, map_left] using
        hf.continuousAt.tendsto.comp hl
  · obtain ⟨hc, hl, hr⟩ := tendsto_mid_iff_seq.mp hu
    rw [map_mid]
    refine tendsto_mid_iff_seq.mpr ⟨?_, ?_, ?_⟩
    · simpa only [Function.comp_def, coord_map] using hc
    · simpa only [Function.comp_def, leftProj_map, map_mid] using
        hf.continuousAt.tendsto.comp hl
    · simpa only [Function.comp_def, rightProj_map, map_mid] using
        hg.continuousAt.tendsto.comp hr
  · obtain ⟨hc, hr⟩ := tendsto_right_iff_seq.mp hu
    rw [map_right]
    refine tendsto_right_iff_seq.mpr ⟨?_, ?_⟩
    · simpa only [Function.comp_def, coord_map] using hc
    · simpa only [Function.comp_def, rightProj_map, map_right] using
        hg.continuousAt.tendsto.comp hr

private lemma isInducing_of_seq_reflect {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    [FirstCountableTopology Y'] {h : X' → Y'} (hc : Continuous h)
    (hrefl : ∀ (u : ℕ → X') (x : X'), Tendsto (h ∘ u) atTop (𝓝 (h x)) → Tendsto u atTop (𝓝 x)) :
    Topology.IsInducing h := by
  refine ⟨TopologicalSpace.ext (funext fun U ↦ propext ?_)⟩
  rw [← isClosed_compl_iff, ← @isClosed_compl_iff X' (TopologicalSpace.induced h inferInstance) U,
    isClosed_induced_iff]
  constructor
  · intro hUc
    refine ⟨closure (h '' Uᶜ), isClosed_closure, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hx
      choose u hu hyu using hy
      exact hUc.isSeqClosed hu (hrefl u x (hlim.congr fun k ↦ (hyu k).symm))
    · exact subset_closure ⟨x, hx, rfl⟩
  · rintro ⟨T, hT, hTU⟩
    have hEq : Uᶜ = h ⁻¹' T := hTU.symm
    rw [hEq]
    exact hT.preimage hc

/-- Functoriality preserves topological embeddings. -/
theorem isEmbedding_map [MetrizableSpace M] [MetrizableSpace N]
    [MetrizableSpace M'] [MetrizableSpace N'] {f : M → M'} {g : N → N'}
    (hf : IsEmbedding f) (hg : IsEmbedding g) : IsEmbedding (map f g) := by
  have hinj := map_injective hf.injective hg.injective
  have hcont := continuous_map hf.continuous hg.continuous
  refine ⟨isInducing_of_seq_reflect hcont fun u p hu ↦ ?_, hinj⟩
  rcases p with m | ⟨m, s, n⟩ | n
  · rw [map_left, tendsto_left_iff_seq] at hu
    refine tendsto_left_iff_seq.mpr ⟨?_, ?_⟩
    · simpa only [Function.comp_def, coord_map] using hu.1
    · rw [hf.tendsto_nhds_iff]
      simpa only [Function.comp_def, leftProj_map] using hu.2
  · rw [map_mid, tendsto_mid_iff_seq] at hu
    refine tendsto_mid_iff_seq.mpr ⟨?_, ?_, ?_⟩
    · simpa only [Function.comp_def, coord_map] using hu.1
    · rw [hf.tendsto_nhds_iff]
      simpa only [Function.comp_def, leftProj_map] using hu.2.1
    · rw [hg.tendsto_nhds_iff]
      simpa only [Function.comp_def, rightProj_map] using hu.2.2
  · rw [map_right, tendsto_right_iff_seq] at hu
    refine tendsto_right_iff_seq.mpr ⟨?_, ?_⟩
    · simpa only [Function.comp_def, coord_map] using hu.1
    · rw [hg.tendsto_nhds_iff]
      simpa only [Function.comp_def, rightProj_map] using hu.2

/-- Functoriality preserves closed topological embeddings. -/
theorem isClosedEmbedding_map [MetrizableSpace M] [MetrizableSpace N]
    [MetrizableSpace M'] [MetrizableSpace N'] {f : M → M'} {g : N → N'}
    (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g) : IsClosedEmbedding (map f g) := by
  refine ⟨isEmbedding_map hf.isEmbedding hg.isEmbedding, ?_⟩
  refine IsSeqClosed.isClosed fun u q hu hqu ↦ ?_
  choose p hp using hu
  have hcoord : ∀ k, (u k).coord = (p k).coord := fun k ↦ by rw [← hp k, coord_map]
  rcases q with m' | ⟨m', s, n'⟩ | n'
  · have hseq := tendsto_left_iff_seq.mp hqu
    have hgt0 : ∀ᶠ k in atTop, (0 : ℝ) < (p k).coord := by
      filter_upwards [hseq.1 (Ioi_mem_nhds zero_lt_one)] with k hk
      rwa [← hcoord k]
    obtain ⟨k₀, hk₀⟩ := hgt0.exists
    have hm₀ : M := (p k₀).leftProj (by
      rcases hpk : p k₀ with mk | ⟨mk, _, _⟩ | nk
      · exact mk
      · exact mk
      · exfalso; rw [hpk, coord_right] at hk₀; linarith)
    have hlim_fm : Tendsto (fun k ↦ f ((p k).leftProj hm₀)) atTop (𝓝 m') := by
      refine hseq.2.congr' ?_
      filter_upwards [hgt0] with k hk
      rcases hpk : p k with mk | ⟨mk, sk, nk⟩ | nk
      · rw [← hp k, hpk, map_left, leftProj_left, leftProj_left]
      · rw [← hp k, hpk, map_mid, leftProj_mid, leftProj_mid]
      · exfalso; rw [hpk, coord_right] at hk; linarith
    have hm'_mem : m' ∈ Set.range f :=
      hf.isClosed_range.mem_of_tendsto hlim_fm (Eventually.of_forall fun k ↦ mem_range_self _)
    obtain ⟨m, rfl⟩ := hm'_mem
    exact ⟨left m, map_left f g m⟩
  · have hseq := tendsto_mid_iff_seq.mp hqu
    have hIoo : ∀ᶠ k in atTop, (p k).coord ∈ Ioo (-1 : ℝ) 1 := by
      filter_upwards [hseq.1 (isOpen_Ioo.mem_nhds s.property)] with k hk
      rwa [← hcoord k]
    obtain ⟨k₀, hk₀⟩ := hIoo.exists
    rcases hpk₀ : p k₀ with mk | ⟨mk, _, nk⟩ | nk
    · exfalso; rw [hpk₀, coord_left] at hk₀; linarith [hk₀.2]
    · have hlim_fm : Tendsto (fun k ↦ f ((p k).leftProj mk)) atTop (𝓝 m') := by
        refine hseq.2.1.congr' ?_
        filter_upwards [hIoo] with k hk
        rcases hpk : p k with m₁ | ⟨m₁, _, _⟩ | n₁
        · exfalso; rw [hpk, coord_left] at hk; linarith [hk.2]
        · rw [← hp k, hpk, map_mid, leftProj_mid, leftProj_mid]
        · exfalso; rw [hpk, coord_right] at hk; linarith [hk.1]
      have hlim_gn : Tendsto (fun k ↦ g ((p k).rightProj nk)) atTop (𝓝 n') := by
        refine hseq.2.2.congr' ?_
        filter_upwards [hIoo] with k hk
        rcases hpk : p k with m₁ | ⟨m₁, _, n₁⟩ | n₁
        · exfalso; rw [hpk, coord_left] at hk; linarith [hk.2]
        · rw [← hp k, hpk, map_mid, rightProj_mid, rightProj_mid]
        · exfalso; rw [hpk, coord_right] at hk; linarith [hk.1]
      obtain ⟨m, rfl⟩ :=
        hf.isClosed_range.mem_of_tendsto hlim_fm (Eventually.of_forall fun _ ↦ mem_range_self _)
      obtain ⟨n, rfl⟩ :=
        hg.isClosed_range.mem_of_tendsto hlim_gn (Eventually.of_forall fun _ ↦ mem_range_self _)
      exact ⟨mid m s n, map_mid f g m s n⟩
    · exfalso; rw [hpk₀, coord_right] at hk₀; linarith [hk₀.1]
  · have hseq := tendsto_right_iff_seq.mp hqu
    have hlt0 : ∀ᶠ k in atTop, (p k).coord < 0 := by
      filter_upwards [hseq.1 (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with k hk
      rwa [← hcoord k]
    obtain ⟨k₀, hk₀⟩ := hlt0.exists
    have hn₀ : N := (p k₀).rightProj (by
      rcases hpk : p k₀ with mk | ⟨_, _, nk⟩ | nk
      · exfalso; rw [hpk, coord_left] at hk₀; linarith
      · exact nk
      · exact nk)
    have hlim_gn : Tendsto (fun k ↦ g ((p k).rightProj hn₀)) atTop (𝓝 n') := by
      refine hseq.2.congr' ?_
      filter_upwards [hlt0] with k hk
      rcases hpk : p k with mk | ⟨mk, sk, nk⟩ | nk
      · exfalso; rw [hpk, coord_left] at hk; linarith
      · rw [← hp k, hpk, map_mid, rightProj_mid, rightProj_mid]
      · rw [← hp k, hpk, map_right, rightProj_right, rightProj_right]
    obtain ⟨n, rfl⟩ :=
      hg.isClosed_range.mem_of_tendsto hlim_gn (Eventually.of_forall fun _ ↦ mem_range_self _)
    exact ⟨right n, map_right f g n⟩

end Functoriality

/-! ### 5. Compact Agreement and Noncompact Failure Witnesses -/

section Witnesses

/-- Positive compact witness: `[0, 1] *_{top} [0, 1]` is homeomorphic to `[0, 1] ⋆ [0, 1]`. -/
noncomputable def topJoinHomeomorphUnitInterval :
    TopJoin (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ≃ₜ
      MetrizableJoin (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
  topJoinHomeomorph

private lemma topJoin_seg_eq_inr_iff {X Y : Type u} {t : unitInterval} {x : X} {y y' : Y} :
    TopJoin.seg t x y = TopJoin.inr y' ↔ t = 1 ∧ y = y' := by
  constructor
  · intro h
    have hq : Quotient.mk (TopJoin.setoid X Y) (.inr (.inr (t, x, y))) =
        Quotient.mk (TopJoin.setoid X Y) (.inr (.inl y')) := h
    rw [Quotient.eq] at hq
    exact hq
  · rintro ⟨rfl, rfl⟩
    exact TopJoin.seg_one x y

private lemma topJoin_seg_eq_inl_iff {X Y : Type u} {t : unitInterval} {x x' : X} {y : Y} :
    TopJoin.seg t x y = TopJoin.inl x' ↔ t = 0 ∧ x = x' := by
  constructor
  · intro h
    have hq : Quotient.mk (TopJoin.setoid X Y) (.inr (.inr (t, x, y))) =
        Quotient.mk (TopJoin.setoid X Y) (.inl x') := h
    rw [Quotient.eq] at hq
    exact hq
  · rintro ⟨rfl, rfl⟩
    exact TopJoin.seg_zero x y

private lemma topJoin_seg_eq_seg_iff {X Y : Type u} {t₁ t₂ : unitInterval} {x₁ x₂ : X}
    {y₁ y₂ : Y} :
    TopJoin.seg t₁ x₁ y₁ = TopJoin.seg t₂ x₂ y₂ ↔
      (t₁ = 0 ∧ t₂ = 0 ∧ x₁ = x₂) ∨
      (t₁ = 1 ∧ t₂ = 1 ∧ y₁ = y₂) ∨
      (t₁ = t₂ ∧ x₁ = x₂ ∧ y₁ = y₂) := by
  constructor
  · intro h
    have hq : Quotient.mk (TopJoin.setoid X Y) (.inr (.inr (t₁, x₁, y₁))) =
        Quotient.mk (TopJoin.setoid X Y) (.inr (.inr (t₂, x₂, y₂))) := h
    rw [Quotient.eq] at hq
    exact hq
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [TopJoin.seg_zero, TopJoin.seg_zero]
    · rw [TopJoin.seg_one, TopJoin.seg_one]
    · rfl

private lemma isOpen_coneHood (ε : ℕ → ℝ) (hε : ∀ n, ε n ∈ Ioo (0 : ℝ) 1) :
    IsOpen ({TopJoin.inr ()} ∪
      {z : TopJoin ℕ Unit | ∃ (n : ℕ) (t : unitInterval),
        1 - ε n < (t : ℝ) ∧ z = TopJoin.seg t n ()}) := by
  let V : Set (TopJoin ℕ Unit) := {TopJoin.inr ()} ∪
    {z : TopJoin ℕ Unit | ∃ (n : ℕ) (t : unitInterval),
      1 - ε n < (t : ℝ) ∧ z = TopJoin.seg t n ()}
  change IsOpen (Quotient.mk (TopJoin.setoid ℕ Unit) ⁻¹' V)
  rw [isOpen_sum_iff]
  refine ⟨?_, ?_⟩
  · have hpre : (Sum.inl ⁻¹' (Quotient.mk (TopJoin.setoid ℕ Unit) ⁻¹' V) : Set ℕ) = ∅ := by
      ext n
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      rintro (h | ⟨m, t, ht, hm⟩)
      · exact TopJoin.inl_ne_inr n () h
      · obtain ⟨ht0, _⟩ := topJoin_seg_eq_inl_iff.mp hm.symm
        have ht_val : (t : ℝ) = 0 := congrArg Subtype.val ht0
        linarith [(hε m).2]
    rw [hpre]
    exact isOpen_empty
  · rw [isOpen_sum_iff]
    refine ⟨isOpen_discrete _, ?_⟩
    have hpre_seg : (fun p : unitInterval × ℕ × Unit ↦ TopJoin.seg p.1 p.2.1 p.2.2) ⁻¹' V =
        {p : unitInterval × ℕ × Unit | 1 - ε p.2.1 < (p.1 : ℝ)} := by
      ext ⟨t, n, ⟨⟩⟩
      simp only [mem_preimage, Set.mem_ofPred_eq, V, mem_union, mem_singleton_iff]
      constructor
      · rintro (h | ⟨m, s, hs, hseg⟩)
        · obtain ⟨rfl, _⟩ := topJoin_seg_eq_inr_iff.mp h
          simp only [Set.Icc.coe_one]
          linarith [(hε n).1]
        · rcases topJoin_seg_eq_seg_iff.mp hseg with
            ⟨-, hs0, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, -⟩
          · exfalso
            have hs_val : (s : ℝ) = 0 := by simp [hs0]
            linarith [(hε m).2]
          · simp only [Set.Icc.coe_one]
            linarith [(hε n).1]
          · exact hs
      · intro ht
        right
        exact ⟨n, t, ht, rfl⟩
    change IsOpen ((fun p : unitInterval × ℕ × Unit ↦ TopJoin.seg p.1 p.2.1 p.2.2) ⁻¹' V)
    rw [hpre_seg]
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, n, ⟨⟩⟩ ht
    refine Filter.mem_of_superset (prod_mem_nhds
      ((isOpen_Ioi.preimage continuous_subtypeVal).mem_nhds ht)
      (prod_mem_nhds ((isOpen_discrete ({n} : Set ℕ)).mem_nhds rfl) univ_mem)) ?_
    rintro ⟨t', n', ⟨⟩⟩ ⟨ht', hn', -⟩
    change 1 - ε n' < (t' : ℝ)
    have hn'' : n' = n := mem_singleton_iff.mp hn'
    rw [hn'']
    exact ht'

/-- Negative noncompact witness: the classical topological join $\mathbb{N} *_{\mathrm{top}} \{0\}$
is not first-countable (and hence not metrizable). -/
theorem not_firstCountableTopology_topJoin_nat_unit :
    ¬ FirstCountableTopology (TopJoin ℕ Unit) := by
  intro hfc
  obtain ⟨U, _, hU⟩ := (𝓝 (TopJoin.inr () : TopJoin ℕ Unit)).exists_antitone_seq
  have hdelta : ∀ k : ℕ, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ t : unitInterval, 1 - δ < (t : ℝ) → TopJoin.seg t k () ∈ U k := by
    intro k
    have hcont : Continuous (fun t : unitInterval ↦ TopJoin.seg t k ()) :=
      TopJoin.continuous_seg.comp (continuous_id.prodMk (continuous_const (y := (k, ()))))
    have hmem : (fun t : unitInterval ↦ TopJoin.seg t k ()) ⁻¹' U k ∈ 𝓝 (1 : unitInterval) := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [TopJoin.seg_one]
      exact hU.mpr ⟨k, subset_rfl⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨min (δ / 2) (1 / 2), ⟨lt_min (by positivity) (by norm_num),
      min_lt_of_right_lt (by norm_num)⟩, fun t ht ↦ hδ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    simp only [Set.Icc.coe_one]
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have hδ_le : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith
  choose δ hδ_mem hδ using hdelta
  let ε : ℕ → ℝ := fun k ↦ δ k / 2
  have hε_mem : ∀ k, ε k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    dsimp only [ε]
    exact ⟨by linarith [(hδ_mem k).1], by linarith [(hδ_mem k).2]⟩
  let V : Set (TopJoin ℕ Unit) := {TopJoin.inr ()} ∪
    {z : TopJoin ℕ Unit | ∃ (n : ℕ) (t : unitInterval),
      1 - ε n < (t : ℝ) ∧ z = TopJoin.seg t n ()}
  have hV_open : IsOpen V := isOpen_coneHood ε hε_mem
  have hV_nhds : V ∈ 𝓝 (TopJoin.inr () : TopJoin ℕ Unit) := hV_open.mem_nhds (Or.inl rfl)
  obtain ⟨k, hkV⟩ := hU.mp hV_nhds
  let t : unitInterval := ⟨1 - 3 * δ k / 4,
    ⟨by linarith [(hδ_mem k).2], by linarith [(hδ_mem k).1]⟩⟩
  have ht_in_Uk : TopJoin.seg t k () ∈ U k :=
    hδ k t (by dsimp [t]; linarith [(hδ_mem k).1])
  have ht_in_V : TopJoin.seg t k () ∈ V := hkV ht_in_Uk
  rcases ht_in_V with h_inr | ⟨n, s, hs, hseg⟩
  · obtain ⟨ht1, _⟩ := topJoin_seg_eq_inr_iff.mp h_inr
    have : (t : ℝ) = 1 := congrArg Subtype.val ht1
    dsimp [t] at this
    linarith [(hδ_mem k).1]
  · rcases topJoin_seg_eq_seg_iff.mp hseg with ⟨ht0, -, -⟩ | ⟨ht1, -, -⟩ | ⟨hts, hkn, -⟩
    · have : (t : ℝ) = 0 := congrArg Subtype.val ht0
      dsimp [t] at this
      linarith [(hδ_mem k).2]
    · have : (t : ℝ) = 1 := congrArg Subtype.val ht1
      dsimp [t] at this
      linarith [(hδ_mem k).1]
    · subst hkn
      have hval : (t : ℝ) = (s : ℝ) := congrArg Subtype.val hts
      dsimp [t, ε] at hval hs
      linarith [(hδ_mem k).1]

/-- Negative noncompact witness: $\mathbb{N} *_{\mathrm{top}} \{0\}$ is not metrizable, whereas
the metrizable join $\mathbb{N} \star \{0\}$ is metrizable. -/
theorem not_metrizableSpace_topJoin_nat_unit :
    ¬ MetrizableSpace (TopJoin ℕ Unit) := fun hmet ↦
  not_firstCountableTopology_topJoin_nat_unit
    (@PseudoMetrizableSpace.firstCountableTopology _ _ hmet.toPseudoMetrizableSpace)

/-- Positive noncompact witness: the metrizable join $\mathbb{N} \star \{0\}$ is metrizable. -/
theorem metrizableSpace_metrizableJoin_nat_unit :
    MetrizableSpace (MetrizableJoin ℕ Unit) :=
  inferInstance

end Witnesses

end MetrizableJoin

end TopologicalSpace
