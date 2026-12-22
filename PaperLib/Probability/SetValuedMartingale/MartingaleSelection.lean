module

public import PaperLib.Probability.SetValuedMartingale.CondExp

import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import PaperLib.Probability.SetValuedMartingale.BochnerReflexive
import PaperLib.Probability.SetValuedMartingale.Decomposable

/-!
# Tychonoff Martingale Selection and Martingale Selector Density

This module proves the martingale selection and selector-density theorems for set-valued
submartingales and martingales in separable reflexive real Banach spaces:

1. **Tychonoff Martingale Selection
   (`MeasureTheory.IsSetValuedSubmartingale.exists_martingale_selection_from`,
   `MeasureTheory.IsSetValuedMartingale.exists_martingale_selection_through`)**:
   given a filtration $\mathbb{F} = (\mathcal{F}_t)_{t \in \iota}$ indexed by a linearly ordered
   set $\iota$, a separable reflexive real Banach space $E$, $1 \le p < \infty$, an
   $L^p$-integrably bounded set-valued $\mathbb{F}$-submartingale $F = (F_t)_{t \in \iota}$, an
   anchor time $r \in \iota$, and $\xi \in S_{F_r}^p(\mathcal{F}_r)$, constructs an $E$-valued
   $L^p$-integrable $\mathbb{F}$-martingale $(M_t)_{t \in \iota}$ with $M_r = \xi$ $P$-a.s. and
   $M_t(\omega) \in F_t(\omega)$ $P$-a.s. for all $t \ge r$ (and for all $t \in \iota$ when $F$ is
   a set-valued martingale).
2. **Submartingale Castaing Martingale-Selector System
   (`MeasureTheory.IsSetValuedSubmartingale.exists_castaing_martingale_family`)**:
   constructs a doubly indexed countable family $(f_{r, t}^k)_{r, t \ge 0,\, k \in \mathbb{N}}$ of
   $E$-valued $L^p$-martingales such that $f_{r, t}^k \in S_{F_t}^p(\mathcal{F}_t)$ for $r \le t$,
   $F_t(\omega) = \overline{\{f_{t, t}^k(\omega) : k \in \mathbb{N}\}}$ everywhere, and
   $S_{F_t}^p(\mathcal{F}_t) = \overline{\mathrm{dec}}_{\mathcal{F}_t}\{[f_{r, t}^k] :
   0 \le r \le t,\, k \in \mathbb{N}\}$.
3. **Kisielewicz's Martingale Selector Density (`MeasureTheory.martingaleSelectionsL2`,
   `IsSetValuedMartingale.lpSelections_two_eq_decomposableClosure_martingaleSelectionsL2`)**:
   for an $L^2$-integrably bounded set-valued $\mathbb{F}$-martingale $M = (M_t)_{t \in \iota}$,
   the time-$t$ cross-section of all $L^2$-integrable $\mathbb{F}$-martingale selections of $M$ has
   $\mathcal{F}_t$-decomposable closure equal to $S_{M_t}^2(\mathcal{F}_t)$.

## Main declarations

* `MeasureTheory.IsSetValuedSubmartingale.exists_martingale_selection_from`
* `MeasureTheory.IsSetValuedMartingale.exists_martingale_selection_through`
* `MeasureTheory.IsSetValuedSubmartingale.exists_castaing_martingale_family`
* `MeasureTheory.martingaleSelectionsL2`
* `MeasureTheory.IsSetValuedMartingale.`
  `lpSelections_two_eq_decomposableClosure_martingaleSelectionsL2`

## References

* Luc Tri Tuyen, Vu Thai Luan, *A representation theorem for set-valued submartingales*,
  arXiv:2312.04006 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset NormedSpace TopologicalSpace
open scoped NNReal ENNReal Topology

namespace MeasureTheory

section Helpers

variable {Ω E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma condExp_ae_eq_condExpL1CLM_ms {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] (f : Lp E 1 P) :
    P[(f : Ω → E) | 𝒜] =ᵐ[P] (condExpL1CLM E h𝒜 P f : Ω → E) := by
  have hf_int : Integrable (f : Ω → E) P := L1.integrable_coeFn f
  have hto : hf_int.toL1 (f : Ω → E) = f := by
    ext1
    exact hf_int.coeFn_toL1
  simpa only [hto] using condExp_ae_eq_condExpL1CLM h𝒜 hf_int

private lemma condExpL1CLM_tower {𝒜 ℬ mΩ : MeasurableSpace Ω} (h𝒜ℬ : 𝒜 ≤ ℬ) (hℬ : ℬ ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] (f : Lp E 1 P) :
    condExpL1CLM E (h𝒜ℬ.trans hℬ) P (condExpL1CLM E hℬ P f) =
      condExpL1CLM E (h𝒜ℬ.trans hℬ) P f := by
  have h𝒜 : 𝒜 ≤ mΩ := h𝒜ℬ.trans hℬ
  let g := condExpL1CLM E hℬ P f
  have hce_g : P[(f : Ω → E) | ℬ] =ᵐ[P] (g : Ω → E) := condExp_ae_eq_condExpL1CLM_ms hℬ f
  have hce_1 : P[(g : Ω → E) | 𝒜] =ᵐ[P] (condExpL1CLM E h𝒜 P g : Ω → E) :=
    condExp_ae_eq_condExpL1CLM_ms h𝒜 g
  have hce_2 : P[(f : Ω → E) | 𝒜] =ᵐ[P] (condExpL1CLM E h𝒜 P f : Ω → E) :=
    condExp_ae_eq_condExpL1CLM_ms h𝒜 f
  have htower : P[(g : Ω → E) | 𝒜] =ᵐ[P] P[(f : Ω → E) | 𝒜] :=
    (condExp_congr_ae hce_g.symm).trans (condExp_condExp_of_le h𝒜ℬ hℬ)
  ext1
  exact hce_1.symm.trans (htower.trans hce_2)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma memLp_of_mem_lpSelections_one {𝒜 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ≥0∞} {F : Ω → Set E} (hF_ib : IsIntegrablyBounded 𝒜 P p F)
    {f : Lp E 1 P} (hf : f ∈ lpSelections 𝒜 P 1 F) :
    MemLp (f : Ω → E) p P := by
  obtain ⟨_, ρ, _, hρ_lp, hρ_bd⟩ := hF_ib
  refine hρ_lp.of_le_mul (c := 1) (Lp.aestronglyMeasurable f) ?_
  filter_upwards [hf.2] with ω hω
  rw [one_mul, Real.norm_eq_abs]
  exact (hρ_bd ω (f ω) hω).trans (le_abs_self (ρ ω))

end Helpers

/-! ### Tychonoff Martingale Selection Theorem -/

section TychonoffMartingaleSelection

variable {Ω E ι : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]

/-- **Tychonoff Martingale Selection Theorem for Reflexive Set-Valued Submartingales**:
on a finite measure space $(\Omega, m_\Omega, P)$ with filtration
$\mathbb{F} = (\mathcal{F}_t)_{t \in \iota}$ indexed by a linearly ordered type $\iota$, let $E$
be a separable reflexive real Banach space, let $1 \le p < \infty$, and let
$F = (F_t)_{t \in \iota}$ be an $L^p$-integrably bounded set-valued $\mathbb{F}$-submartingale.
For every anchor time $r \in \iota$ and every selection $\xi \in S_{F_r}^p(\mathcal{F}_r)$, there
exists an $E$-valued $L^p$-integrable $\mathbb{F}$-martingale $(M_t)_{t \in \iota}$ such that
$M_r = \xi$ $P$-a.s. and $M_t(\omega) \in F_t(\omega)$ $P$-a.s. for every $t \ge r$. -/
theorem IsSetValuedSubmartingale.exists_martingale_selection_from
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ℱ : Filtration ι mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ι → Ω → Set E}
    (hF : IsSetValuedSubmartingale F ℱ P)
    (hF_ib : ∀ t : ι, IsIntegrablyBounded (ℱ t) P p (F t))
    (r : ι) {ξ : Lp E p P} (hξ : ξ ∈ lpSelections (ℱ r) P p (F r)) :
    ∃ M : ι → Ω → E, Martingale M ℱ P ∧ (M r =ᵐ[P] (ξ : Ω → E)) ∧
      (∀ t : ι, MemLp (M t) p P) ∧
      ∀ t : ι, r ≤ t → ∀ᵐ ω ∂P, M t ω ∈ F t ω := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  let T := {t : ι // r ≤ t}
  let t₀ : T := ⟨r, le_rfl⟩
  have hF_ib1 : ∀ t : ι, IsIntegrablyBounded (ℱ t) P 1 (F t) := fun t ↦ by
    obtain ⟨hr, ρ, hρ_aem, hρ_lp, hρ_bd⟩ := hF_ib t
    exact ⟨hr, ρ, hρ_aem, hρ_lp.mono_exponent hp1, hρ_bd⟩
  have hξ_lp1 : MemLp (ξ : Ω → E) 1 P := (Lp.memLp ξ).mono_exponent hp1
  let ξ₁ : Lp E 1 P := hξ_lp1.toLp ξ
  have hξ₁_mem : ξ₁ ∈ lpSelections (ℱ r) P 1 (F r) := by
    refine ⟨hξ.1.congr hξ_lp1.coeFn_toLp.symm, ?_⟩
    filter_upwards [hξ_lp1.coeFn_toLp, hξ.2] with ω h1 h2; rwa [h1]
  let S₁ : T → Set (Lp E 1 P) := fun t ↦ lpSelections (ℱ t.val) P 1 (F t.val)
  have hS₁_ne : ∀ t : T, (S₁ t).Nonempty := fun t ↦ hF.2.2.1 t.val
  choose z_base hz_base using hS₁_ne
  let eW : Lp E 1 P ≃ₗ[ℝ] WeakSpace ℝ (Lp E 1 P) := toWeakSpace ℝ (Lp E 1 P)
  let K₁ : T → Set (WeakSpace ℝ (Lp E 1 P)) := fun t ↦ eW '' S₁ t
  have hK₁_comp : ∀ t : T, IsCompact (K₁ t) := fun t ↦ by
    obtain ⟨_, ρ, _, hρ_lp1, hρ_bd⟩ := hF_ib1 t.val
    have hρ_int : Integrable ρ P := memLp_one_iff_integrable.mp hρ_lp1
    have hF_ae : ∀ᵐ ω ∂P,
        IsClosed (F t.val ω) ∧ Convex ℝ (F t.val ω) ∧ ∀ x ∈ F t.val ω, ‖x‖ ≤ ρ ω :=
      Eventually.of_forall fun ω ↦ ⟨(hF.2.1 t.val ω).2.1, (hF.2.1 t.val ω).2.2, hρ_bd ω⟩
    exact Lp.isCompact_toWeakSpace_aestronglyMeasurable_ae_mem hE (ℱ.le t.val) hρ_int hF_ae
  let 𝒦 : Set (∀ t : T, WeakSpace ℝ (Lp E 1 P)) := Set.pi Set.univ K₁
  have h𝒦_comp : IsCompact 𝒦 := isCompact_univ_pi hK₁_comp
  let Λ := {I : Finset T // t₀ ∈ I}
  let 𝒞 : Λ → Set (∀ t : T, WeakSpace ℝ (Lp E 1 P)) := fun I ↦
    {w | w t₀ = eW ξ₁} ∩
      ⋂ s ∈ I.val, ⋂ t ∈ I.val, ⋂ (_ : s.val ≤ t.val),
        {w | eW (condExpL1CLM E (ℱ.le s.val) P (eW.symm (w t))) = w s}
  have h𝒞_closed : ∀ I : Λ, IsClosed (𝒞 I) := fun I ↦ by
    refine (isClosed_eq (continuous_apply t₀) continuous_const).inter ?_
    refine isClosed_biInter fun s _ ↦ isClosed_biInter fun t _ ↦ isClosed_iInter fun _ ↦ ?_
    have hcont_lhs : Continuous fun w : ∀ u : T, WeakSpace ℝ (Lp E 1 P) ↦
        eW (condExpL1CLM E (ℱ.le s.val) P (eW.symm (w t))) :=
      (WeakSpace.map (condExpL1CLM E (ℱ.le s.val) P)).continuous.comp (continuous_apply t)
    exact isClosed_eq hcont_lhs (continuous_apply s)
  have hstep : ∀ {s t : T}, s.val ≤ t.val → ∀ y ∈ S₁ s, ∃ z ∈ S₁ t,
      condExpL1CLM E (ℱ.le s.val) P z = y := by
    intro s t hst y hy
    have hsub_ae : ∀ᵐ ω ∂P, F s.val ω ⊆ setCondExp (ℱ s.val) P (F t.val) ω :=
      hF.2.2.2 s.val t.val hst
    have hy_in_CE : y ∈ lpSelections (ℱ s.val) P 1 (setCondExp (ℱ s.val) P (F t.val)) := by
      refine ⟨hy.1, ?_⟩
      filter_upwards [hy.2, hsub_ae] with ω hyω hsubω
      exact hsubω hyω
    have hF_conv_t : ∀ᵐ ω ∂P, Convex ℝ (F t.val ω) :=
      Eventually.of_forall fun ω ↦ (hF.2.1 t.val ω).2.2
    rw [lpSelections_setCondExp_eq_condExp_image hE (ℱ.mono hst) (ℱ.le t.val) (hF_ib1 t.val)
      hF_conv_t] at hy_in_CE
    obtain ⟨z, hz_mem, hz_ce⟩ := hy_in_CE
    have hce1 : P[(z : Ω → E) | ℱ s.val] =ᵐ[P] (condExpL1CLM E (ℱ.le s.val) P z : Ω → E) :=
      condExp_ae_eq_condExpL1CLM_ms (ℱ.le s.val) z
    exact ⟨z, hz_mem, Lp.ext (hce1.symm.trans hz_ce)⟩
  have h𝒞_nonempty_finset : ∀ u : Finset Λ, (𝒦 ∩ ⋂ I ∈ u, 𝒞 I).Nonempty := by
    intro u
    let J : Finset T := insert t₀ (u.biUnion fun I ↦ I.val)
    have ht₀_J : t₀ ∈ J := mem_insert_self t₀ _
    let k : ℕ := J.card
    have hk_pos : 0 < k := Finset.card_pos.mpr ⟨t₀, ht₀_J⟩
    let emb : Fin k ↪o T := J.orderEmbOfFin rfl
    have hemb_zero : emb ⟨0, hk_pos⟩ = t₀ := by
      rw [Finset.orderEmbOfFin_zero (s := J) rfl hk_pos]
      refine le_antisymm (J.min'_le t₀ ht₀_J) ?_
      change r ≤ (J.min' ⟨t₀, ht₀_J⟩).val
      exact (J.min' ⟨t₀, ht₀_J⟩).property
    let chain : ∀ m : ℕ, {y : Lp E 1 P // ∀ hm : m < k, y ∈ S₁ (emb ⟨m, hm⟩)} :=
      Nat.rec ⟨ξ₁, fun hm ↦ by
        have h0 : emb ⟨0, hm⟩ = t₀ := hemb_zero
        rw [h0]
        exact hξ₁_mem⟩ fun m prev ↦
        if hm1 : m + 1 < k then
          let hm : m < k := Nat.lt_of_succ_lt hm1
          let hex : ∃ z ∈ S₁ (emb ⟨m + 1, hm1⟩),
              condExpL1CLM E (ℱ.le (emb ⟨m, hm⟩).val) P z = prev.val :=
            hstep (emb.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))) prev.val (prev.property hm)
          ⟨Classical.choose hex, fun _ ↦ (Classical.choose_spec hex).1⟩
        else ⟨ξ₁, fun hm1' ↦ absurd hm1' hm1⟩
    have hbuild_step : ∀ (m : ℕ) (hm1 : m + 1 < k),
        condExpL1CLM E (ℱ.le (emb ⟨m, Nat.lt_of_succ_lt hm1⟩).val) P (chain (m + 1)).val =
          (chain m).val := fun m hm1 ↦ by
      have hm : m < k := Nat.lt_of_succ_lt hm1
      let hex : ∃ z ∈ S₁ (emb ⟨m + 1, hm1⟩),
          condExpL1CLM E (ℱ.le (emb ⟨m, hm⟩).val) P z = (chain m).val :=
        hstep (emb.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))) (chain m).val
          ((chain m).property hm)
      have hchain_eq : (chain (m + 1)).val = Classical.choose hex := by
        change (if hm1' : m + 1 < k then
          let hm' : m < k := Nat.lt_of_succ_lt hm1'
          let hex' : ∃ z ∈ S₁ (emb ⟨m + 1, hm1'⟩),
              condExpL1CLM E (ℱ.le (emb ⟨m, hm'⟩).val) P z = (chain m).val :=
            hstep (emb.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))) (chain m).val
              ((chain m).property hm')
          (⟨Classical.choose hex', fun _ ↦ (Classical.choose_spec hex').1⟩ :
            {y : Lp E 1 P // ∀ hm : m + 1 < k, y ∈ S₁ (emb ⟨m + 1, hm⟩)})
        else ⟨ξ₁, fun hm1'' ↦ absurd hm1'' hm1'⟩).val = Classical.choose hex
        split_ifs
        rfl
      rw [hchain_eq]
      exact (Classical.choose_spec hex).2
    have hbuild_le : ∀ (i j : Fin k) (hij : i ≤ j),
        condExpL1CLM E (ℱ.le (emb i).val) P (chain j.val).val = (chain i.val).val := by
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change i ≤ j at hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero =>
        simp only [Nat.add_zero]
        have hce_id : P[((chain i).val : Ω → E) | ℱ (emb ⟨i, hi⟩).val] =ᵐ[P]
            ((chain i).val : Ω → E) :=
          condExp_of_aestronglyMeasurable' (ℱ.le (emb ⟨i, hi⟩).val) ((chain i).property hi).1
            (L1.integrable_coeFn _)
        have hce_ms := condExp_ae_eq_condExpL1CLM_ms (ℱ.le (emb ⟨i, hi⟩).val) (chain i).val
        exact Lp.ext (hce_ms.symm.trans hce_id)
      | succ d ih =>
        have hid : i + d < k := Nat.lt_of_succ_lt hj
        have hle1 : (emb ⟨i, hi⟩).val ≤ (emb ⟨i + d, hid⟩).val :=
          emb.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right i d))
        have hstep_d := hbuild_step (i + d) hj
        calc
          condExpL1CLM E (ℱ.le (emb ⟨i, hi⟩).val) P (chain (i + d + 1)).val
              = condExpL1CLM E (ℱ.le (emb ⟨i, hi⟩).val) P
                  (condExpL1CLM E (ℱ.le (emb ⟨i + d, hid⟩).val) P (chain (i + d + 1)).val) :=
                (condExpL1CLM_tower (ℱ.mono hle1) (ℱ.le (emb ⟨i + d, hid⟩).val) _).symm
          _ = condExpL1CLM E (ℱ.le (emb ⟨i, hi⟩).val) P (chain (i + d)).val := by
                rw [hstep_d]
          _ = (chain i).val := ih hid (Nat.le_add_right i d)
    have hmem_iff_emb : ∀ t : T, t ∈ J ↔ ∃ idx : Fin k, emb idx = t := by
      intro t
      constructor
      · intro ht
        let l := J.sort (· ≤ ·)
        have hmem_l : t ∈ l := (J.mem_sort (· ≤ ·)).mpr ht
        have hlt_l : l.idxOf t < l.length := List.idxOf_lt_length_iff.mpr hmem_l
        let idx : Fin k := ⟨l.idxOf t, by
          change l.idxOf t < J.card
          rw [← J.length_sort (· ≤ ·)]
          exact hlt_l⟩
        refine ⟨idx, ?_⟩
        rw [Finset.orderEmbOfFin_apply]
        exact List.getElem_idxOf hlt_l
      · rintro ⟨idx, rfl⟩
        exact J.orderEmbOfFin_mem rfl idx
    classical
    let z_fin : T → Lp E 1 P := fun t ↦
      if h : ∃ idx : Fin k, emb idx = t then (chain (Classical.choose h).val).val
      else z_base t
    have hz_fin_emb : ∀ idx : Fin k, z_fin (emb idx) = (chain idx.val).val := by
      intro idx
      dsimp only [z_fin]
      split_ifs with h
      · have hidx_eq : Classical.choose h = idx := emb.injective (Classical.choose_spec h)
        rw [hidx_eq]
      · exact absurd ⟨idx, rfl⟩ h
    have hz_fin_mem : ∀ t : T, z_fin t ∈ S₁ t := fun t ↦ by
      by_cases h : ∃ idx : Fin k, emb idx = t
      · obtain ⟨idx, rfl⟩ := h
        rw [hz_fin_emb idx]
        exact (chain idx.val).property idx.isLt
      · dsimp only [z_fin]
        rw [dite_eq_right h]
        exact hz_base t
    let w_fin : ∀ t : T, WeakSpace ℝ (Lp E 1 P) := fun t ↦ eW (z_fin t)
    refine ⟨w_fin, ?_, mem_iInter.mpr fun I ↦ mem_iInter.mpr fun hIu ↦ ?_⟩
    · intro t _
      exact ⟨z_fin t, hz_fin_mem t, rfl⟩
    · refine ⟨?_, mem_iInter.mpr fun s ↦ mem_iInter.mpr fun hsI ↦
        mem_iInter.mpr fun t ↦ mem_iInter.mpr fun htI ↦ mem_iInter.mpr fun hst ↦ ?_⟩
      · change eW (z_fin t₀) = eW ξ₁
        rw [← hemb_zero, hz_fin_emb ⟨0, hk_pos⟩]
        rfl
      · have hsJ : s ∈ J := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨I, hIu, hsI⟩)
        have htJ : t ∈ J := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨I, hIu, htI⟩)
        obtain ⟨is, rfl⟩ := (hmem_iff_emb s).mp hsJ
        obtain ⟨it, rfl⟩ := (hmem_iff_emb t).mp htJ
        have hist : is ≤ it := emb.le_iff_le.mp hst
        change eW (condExpL1CLM E (ℱ.le (emb is).val) P (eW.symm (eW (z_fin (emb it))))) =
          eW (z_fin (emb is))
        rw [eW.symm_apply_apply]
        congr 1
        rw [hz_fin_emb is, hz_fin_emb it]
        exact hbuild_le is it hist
  obtain ⟨w_lim, hw_𝒦, hw_all⟩ := h𝒦_comp.inter_iInter_nonempty 𝒞 h𝒞_closed h𝒞_nonempty_finset
  have hw_mem_S₁ : ∀ t : T, eW.symm (w_lim t) ∈ S₁ t := fun t ↦ by
    obtain ⟨z, hz, hzw⟩ := hw_𝒦 t trivial
    rw [← hzw, eW.symm_apply_apply]
    exact hz
  have hw_r : eW.symm (w_lim t₀) = ξ₁ := by
    have h0 := (mem_iInter.mp hw_all ⟨{t₀}, Finset.mem_singleton_self t₀⟩).1
    change w_lim t₀ = eW ξ₁ at h0
    rw [h0, eW.symm_apply_apply]
  have hw_mart_ge : ∀ s t : T, s.val ≤ t.val →
      condExpL1CLM E (ℱ.le s.val) P (eW.symm (w_lim t)) = eW.symm (w_lim s) := by
    intro s t hst
    let I : Λ := ⟨{t₀, s, t}, Finset.mem_insert_self t₀ _⟩
    have hsI : s ∈ I.val := Finset.mem_insert_of_mem (Finset.mem_insert_self s _)
    have htI : t ∈ I.val :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
    have hrel := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp
      (mem_iInter.mp hw_all I).2 s) hsI) t) htI
    have hrel' := mem_iInter.mp hrel hst
    change eW (condExpL1CLM E (ℱ.le s.val) P (eW.symm (w_lim t))) = w_lim s at hrel'
    rw [← hrel', eW.symm_apply_apply]
  let W_lp : ι → Lp E 1 P := fun t ↦
    if hrt : r ≤ t then eW.symm (w_lim ⟨t, hrt⟩) else condExpL1CLM E (ℱ.le t) P ξ₁
  have hW_lp_r : W_lp r = ξ₁ := by
    dsimp only [W_lp]
    rw [dite_eq_left le_rfl]
    exact hw_r
  have hW_lp_ge : ∀ {t : ι} (hrt : r ≤ t), W_lp t = eW.symm (w_lim ⟨t, hrt⟩) := fun hrt ↦ by
    dsimp only [W_lp]
    split_ifs
    rfl
  have hW_lp_lt : ∀ {t : ι} (hrt : ¬ r ≤ t), W_lp t = condExpL1CLM E (ℱ.le t) P ξ₁ := fun hrt ↦ by
    dsimp only [W_lp]
    split_ifs
    rfl
  have hW_aem : ∀ t : ι, AEStronglyMeasurable[ℱ t] (W_lp t) P := fun t ↦ by
    by_cases hrt : r ≤ t
    · rw [hW_lp_ge hrt]; exact (hw_mem_S₁ ⟨t, hrt⟩).1
    · rw [hW_lp_lt hrt]; exact aestronglyMeasurable_condExpL1CLM ξ₁
  have hW_ce : ∀ s t : ι, s ≤ t → condExpL1CLM E (ℱ.le s) P (W_lp t) = W_lp s := by
    intro s t hst
    by_cases hrs : r ≤ s
    · have hrt : r ≤ t := hrs.trans hst
      rw [hW_lp_ge hrs, hW_lp_ge hrt]
      exact hw_mart_ge ⟨s, hrs⟩ ⟨t, hrt⟩ hst
    · by_cases hrt : r ≤ t
      · rw [hW_lp_lt hrs, hW_lp_ge hrt]
        have hce_t : condExpL1CLM E (ℱ.le r) P (eW.symm (w_lim ⟨t, hrt⟩)) = ξ₁ := by
          simpa only [hw_r] using hw_mart_ge t₀ ⟨t, hrt⟩ hrt
        calc
          condExpL1CLM E (ℱ.le s) P (eW.symm (w_lim ⟨t, hrt⟩))
              = condExpL1CLM E (ℱ.le s) P
                  (condExpL1CLM E (ℱ.le r) P (eW.symm (w_lim ⟨t, hrt⟩))) :=
                (condExpL1CLM_tower (ℱ.mono (le_of_not_ge hrs)) (ℱ.le r) _).symm
          _ = condExpL1CLM E (ℱ.le s) P ξ₁ := by rw [hce_t]
      · rw [hW_lp_lt hrs, hW_lp_lt hrt]
        exact condExpL1CLM_tower (ℱ.mono hst) (ℱ.le t) ξ₁
  let M : ι → Ω → E := fun t ↦ (hW_aem t).mk (W_lp t)
  have hM_ae : ∀ t : ι, M t =ᵐ[P] (W_lp t : Ω → E) := fun t ↦ (hW_aem t).ae_eq_mk.symm
  refine ⟨M, ⟨fun t ↦ (hW_aem t).stronglyMeasurable_mk, fun {s t} hst ↦ ?_⟩, ?_, ?_, ?_⟩
  · have hce1 : P[M t | ℱ s] =ᵐ[P] P[(W_lp t : Ω → E) | ℱ s] := condExp_congr_ae (hM_ae t)
    have hce2 : P[(W_lp t : Ω → E) | ℱ s] =ᵐ[P] (condExpL1CLM E (ℱ.le s) P (W_lp t) : Ω → E) :=
      condExp_ae_eq_condExpL1CLM_ms (ℱ.le s) (W_lp t)
    have hce3 : (condExpL1CLM E (ℱ.le s) P (W_lp t) : Ω → E) = (W_lp s : Ω → E) := by
      rw [hW_ce s t hst]
    exact hce1.trans (hce2.trans (by rw [hce3]; exact (hM_ae s).symm))
  · filter_upwards [hM_ae r, hξ_lp1.coeFn_toLp] with ω h1 h2
    rw [h1, hW_lp_r]
    exact h2
  · intro t
    by_cases hrt : r ≤ t
    · have hmem1 : W_lp t ∈ lpSelections (ℱ t) P 1 (F t) := by
        rw [hW_lp_ge hrt]; exact hw_mem_S₁ ⟨t, hrt⟩
      exact (memLp_of_mem_lpSelections_one (hF_ib t) hmem1).ae_eq (hM_ae t).symm
    · have hξ_lp : MemLp (ξ : Ω → E) p P := Lp.memLp ξ
      have hce_lp : MemLp (P[(ξ : Ω → E) | ℱ t]) p P := hξ_lp.condExp Fact.out
      have hce_eq : (W_lp t : Ω → E) =ᵐ[P] P[(ξ : Ω → E) | ℱ t] := by
        rw [hW_lp_lt hrt]
        have h1 := (condExp_ae_eq_condExpL1CLM_ms (ℱ.le t) ξ₁).symm
        have h2 : P[(ξ₁ : Ω → E) | ℱ t] =ᵐ[P] P[(ξ : Ω → E) | ℱ t] :=
          condExp_congr_ae hξ_lp1.coeFn_toLp
        exact h1.trans h2
      exact hce_lp.ae_eq ((hM_ae t).trans hce_eq).symm
  · intro t hrt
    have hmem1 : W_lp t ∈ lpSelections (ℱ t) P 1 (F t) := by
      rw [hW_lp_ge hrt]; exact hw_mem_S₁ ⟨t, hrt⟩
    filter_upwards [hM_ae t, hmem1.2] with ω h1 h2
    rwa [h1]

/-- **Tychonoff Martingale Selection Theorem for Reflexive Set-Valued Martingales**:
under the hypotheses of `IsSetValuedSubmartingale.exists_martingale_selection_from`, when
$F = (F_t)_{t \in \iota}$ is a set-valued $\mathbb{F}$-martingale, the constructed $E$-valued
$L^p$-integrable $\mathbb{F}$-martingale $(M_t)_{t \in \iota}$ satisfies
$M_t(\omega) \in F_t(\omega)$ $P$-a.s. for \emph{all} $t \in \iota$. -/
theorem IsSetValuedMartingale.exists_martingale_selection_through
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ℱ : Filtration ι mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ι → Ω → Set E}
    (hF : IsSetValuedMartingale F ℱ P)
    (hF_ib : ∀ t : ι, IsIntegrablyBounded (ℱ t) P p (F t))
    (r : ι) {ξ : Lp E p P} (hξ : ξ ∈ lpSelections (ℱ r) P p (F r)) :
    ∃ M : ι → Ω → E, Martingale M ℱ P ∧ (M r =ᵐ[P] (ξ : Ω → E)) ∧
      (∀ t : ι, MemLp (M t) p P) ∧
      ∀ t : ι, ∀ᵐ ω ∂P, M t ω ∈ F t ω := by
  obtain ⟨M, hM_mart, hMr, hM_lp, hM_ge⟩ :=
    hF.isSetValuedSubmartingale.exists_martingale_selection_from hE hF_ib r hξ
  refine ⟨M, hM_mart, hMr, hM_lp, fun t ↦ ?_⟩
  by_cases hrt : r ≤ t
  · exact hM_ge t hrt
  · have htr : t ≤ r := le_of_not_ge hrt
    have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hξ_lp1 : MemLp (ξ : Ω → E) 1 P := (Lp.memLp ξ).mono_exponent hp1
    let ξ₁ : Lp E 1 P := hξ_lp1.toLp ξ
    have hξ₁_mΩ : ξ₁ ∈ lpSelections mΩ P 1 (F r) := by
      refine ⟨(hξ.1.mono (ℱ.le r)).congr hξ_lp1.coeFn_toLp.symm, ?_⟩
      filter_upwards [hξ_lp1.coeFn_toLp, hξ.2] with ω h1 h2; rwa [h1]
    have hce_in : condExpL1CLM E (ℱ.le t) P ξ₁ ∈ lpSelections (ℱ t) P 1 (F t) := by
      rw [← lpSelections_congr_ae (hF.2.2.2 t r htr),
        lpSelections_one_setCondExp (ℱ.le t) ⟨ξ₁, hξ₁_mΩ⟩]
      exact subset_closure ((mem_condExpSelectionImage_iff (ℱ.le t)).mpr ⟨ξ₁, hξ₁_mΩ, rfl⟩)
    have hMt_ce : M t =ᵐ[P] P[M r | ℱ t] := (hM_mart.condExp_ae_eq htr).symm
    have hce_r : P[M r | ℱ t] =ᵐ[P] P[(ξ : Ω → E) | ℱ t] := condExp_congr_ae hMr
    have hce_ξ₁ : P[(ξ : Ω → E) | ℱ t] =ᵐ[P] P[(ξ₁ : Ω → E) | ℱ t] :=
      condExp_congr_ae hξ_lp1.coeFn_toLp.symm
    have hce_clm : P[(ξ₁ : Ω → E) | ℱ t] =ᵐ[P] (condExpL1CLM E (ℱ.le t) P ξ₁ : Ω → E) :=
      condExp_ae_eq_condExpL1CLM_ms (ℱ.le t) ξ₁
    filter_upwards [hMt_ce.trans (hce_r.trans (hce_ξ₁.trans hce_clm)), hce_in.2] with ω h1 h2
    rwa [h1]

end TychonoffMartingaleSelection

/-! ### Submartingale Castaing Family and Kisielewicz's Martingale Selector Density -/

section CastaingAndSelectorDensity

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]

/-- **Submartingale Castaing martingale-selector family**: for an $L^p$-integrably bounded
set-valued $\mathbb{F}$-submartingale $F = (F_t)_{t \ge 0}$ in a separable reflexive real Banach
space $E$ ($1 \le p < \infty$), there exists a doubly indexed family
$(f_{r, t}^k)_{r, t \ge 0,\, k \in \mathbb{N}}$ of $E$-valued $L^p$-martingales such that:
1. for each $r \ge 0$ and $k \in \mathbb{N}$, $t \mapsto f_{r, t}^k$ is an $\mathbb{F}$-martingale;
2. $f_{r, t}^k(\omega) \in F_t(\omega)$ for all $0 \le r \le t$, $k \in \mathbb{N}$, and
   $\omega \in \Omega$, with $[f_{r, t}^k] \in S_{F_t}^p(\mathcal{F}_t)$ and
   $F_t(\omega) = \overline{\{f_{t, t}^k(\omega) : k \in \mathbb{N}\}}$ everywhere;
3. for every $t \ge 0$ and **every** $\omega \in \Omega$,
   $F_t(\omega) = \overline{\{f_{r, t}^k(\omega) : 0 \le r \le t,\, k \in \mathbb{N}\}}$,
   $S_{F_t}^p(\mathcal{F}_t) = \overline{\mathrm{dec}}_{\mathcal{F}_t}
   \{[f_{r, t}^k] : 0 \le r \le t,\, k \in \mathbb{N}\}$, and
   $S_{F_t}^1(\mathcal{F}_t) = \overline{\mathrm{dec}}_{\mathcal{F}_t}
   \{[f_{r, t}^k]_1 : 0 \le r \le t,\, k \in \mathbb{N}\}$. -/
theorem IsSetValuedSubmartingale.exists_castaing_martingale_family
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {F : ℝ≥0 → Ω → Set E}
    (hF : IsSetValuedSubmartingale F ℱ P)
    (hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P p (F t)) :
    ∃ (f : ℝ≥0 → ℝ≥0 → ℕ → Ω → E) (hLp : ∀ r t k, MemLp (f r t k) p P),
      (∀ r k, Martingale (fun t ↦ f r t k) ℱ P) ∧
      (∀ r t k, r ≤ t → (hLp r t k).toLp (f r t k) ∈ lpSelections (ℱ t) P p (F t)) ∧
      (∀ r t k ω, r ≤ t → f r t k ω ∈ F t ω) ∧
      (∀ t ω, F t ω = closure (Set.range fun k ↦ f t t k ω)) ∧
      (∀ t ω, F t ω = closure {x : E | ∃ (r : ℝ≥0) (_ : r ≤ t) (k : ℕ), f r t k ω = x}) ∧
      (∀ t, lpSelections (ℱ t) P p (F t) =
        decomposableClosure (ℱ t)
          {u : Lp E p P | ∃ (r : ℝ≥0) (_ : r ≤ t) (k : ℕ), (hLp r t k).toLp (f r t k) = u}) ∧
      ∀ t, lpSelections (ℱ t) P 1 (F t) =
        decomposableClosure (ℱ t)
          {u : Lp E 1 P | ∃ (r : ℝ≥0) (_ : r ≤ t) (k : ℕ),
            ((hLp r t k).mono_exponent (Fact.out : 1 ≤ p)).toLp (f r t k) = u} := by
  have hex_g : ∀ r : ℝ≥0, ∃ (g : ℕ → Ω → E) (hg_lp : ∀ k, MemLp (g k) p P),
      (∀ k, StronglyMeasurable[ℱ r] (g k)) ∧
      (∀ k ω, g k ω ∈ F r ω) ∧
      (∀ ω, F r ω = closure (Set.range fun k ↦ g k ω)) ∧
      lpSelections (ℱ r) P p (F r) =
        decomposableClosure (ℱ r) (Set.range fun k ↦ (hg_lp k).toLp (g k)) :=
    fun r ↦ exists_lp_castaing_seq (ℱ.le r) hp_top (hF.1 r)
      ((hF_ib r).lpSelections_nonempty (ℱ.le r))
  choose g hg_lp hg_sm hg_mem hg_dense hg_dec using hex_g
  have hex_M : ∀ idx : ℝ≥0 × ℕ, ∃ M : ℝ≥0 → Ω → E,
      Martingale M ℱ P ∧ (M idx.1 =ᵐ[P] g idx.1 idx.2) ∧ (∀ t, MemLp (M t) p P) ∧
      ∀ t, idx.1 ≤ t → ∀ᵐ ω ∂P, M t ω ∈ F t ω := fun ⟨r, k⟩ ↦ by
    have hξ_sel : (hg_lp r k).toLp (g r k) ∈ lpSelections (ℱ r) P p (F r) := by
      refine ⟨((hg_sm r k).aestronglyMeasurable).congr (hg_lp r k).coeFn_toLp.symm, ?_⟩
      filter_upwards [(hg_lp r k).coeFn_toLp] with ω hω
      rw [hω]; exact hg_mem r k ω
    obtain ⟨M, hM_mart, hMr, hM_lp, hM_ge⟩ :=
      hF.exists_martingale_selection_from hE hF_ib r hξ_sel
    exact ⟨M, hM_mart, hMr.trans (hg_lp r k).coeFn_toLp, hM_lp, hM_ge⟩
  choose M hM_mart hMr hM_lp hM_ge using hex_M
  let mE : MeasurableSpace E := borel E
  have hBE : @BorelSpace E _ mE := ⟨rfl⟩
  let G_mem : ℝ≥0 → ℝ≥0 → ℕ → Set Ω := fun r t k ↦ {ω : Ω | M (r, k) t ω ∈ F t ω}
  have hG_meas : ∀ r t k, MeasurableSet[ℱ t] (G_mem r t k) := fun r t k ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    let _ : MeasurableSpace E := mE
    have hgraph : MeasurableSet (SetValuedMap.graph (F t)) :=
      (hF.1 t).2.measurableSet_graph fun ω ↦ ((hF.1 t).1 ω).2
    exact measurable_id.prodMk ((hM_mart (r, k)).stronglyAdapted t).measurable hgraph
  classical
  let f : ℝ≥0 → ℝ≥0 → ℕ → Ω → E := fun r t k ↦
    if t = r then g r k
    else if r ≤ t then (G_mem r t k).piecewise (M (r, k) t) (g t 0)
    else M (r, k) t
  have hf_ae_M : ∀ r t k, f r t k =ᵐ[P] M (r, k) t := fun r t k ↦ by
    dsimp only [f]
    split_ifs with htr hrt
    · rw [htr]; exact (hMr (r, k)).symm
    · filter_upwards [hM_ge (r, k) t hrt] with ω hω
      exact Set.piecewise_eq_of_mem _ _ _ hω
    · exact EventuallyEq.rfl
  have hf_lp : ∀ r t k, MemLp (f r t k) p P := fun r t k ↦
    (hM_lp (r, k) t).ae_eq (hf_ae_M r t k).symm
  have hf_diag : ∀ t k, f t t k = g t k := fun t k ↦ by
    dsimp only [f]
    simp
  have hf_sm : ∀ r t k, StronglyMeasurable[ℱ t] (f r t k) := fun r t k ↦ by
    dsimp only [f]
    split_ifs with htr hrt
    · exact (hg_sm r k).mono (ℱ.mono (le_of_eq htr.symm))
    · exact ((hM_mart (r, k)).stronglyAdapted t).piecewise (hG_meas r t k) (hg_sm t 0)
    · exact (hM_mart (r, k)).stronglyAdapted t
  have hf_mem_all : ∀ r t k ω, r ≤ t → f r t k ω ∈ F t ω := fun r t k ω hrt ↦ by
    dsimp only [f]
    split_ifs with htr
    · rw [htr]; exact hg_mem r k ω
    · by_cases hω : ω ∈ G_mem r t k
      · rw [Set.piecewise_eq_of_mem _ _ _ hω]; exact hω
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω]; exact hg_mem t 0 ω
  have hF_ib1 : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 1 (F t) := fun t ↦ by
    obtain ⟨hr, ρ, hρm, hρlp, hρbd⟩ := hF_ib t
    exact ⟨hr, ρ, hρm, hρlp.mono_exponent (Fact.out : 1 ≤ p), hρbd⟩
  have hex_g1 : ∀ t : ℝ≥0, ∃ (g1 : ℕ → Ω → E) (hg1_lp : ∀ k, MemLp (g1 k) 1 P),
      (∀ k, StronglyMeasurable[ℱ t] (g1 k)) ∧
      (∀ k ω, g1 k ω ∈ F t ω) ∧
      (∀ ω, F t ω = closure (Set.range fun k ↦ g1 k ω)) ∧
      lpSelections (ℱ t) P 1 (F t) =
        decomposableClosure (ℱ t) (Set.range fun k ↦ (hg1_lp k).toLp (g1 k)) :=
    fun t ↦ exists_lp_castaing_seq (ℱ.le t) ENNReal.one_ne_top (hF.1 t)
      ((hF_ib1 t).lpSelections_nonempty (ℱ.le t))
  choose g1 hg1_lp hg1_sm hg1_mem hg1_dense hg1_dec using hex_g1
  refine ⟨f, hf_lp, ?_, ?_, hf_mem_all, ?_, ?_, ?_, ?_⟩
  · intro r k
    refine ⟨fun t ↦ hf_sm r t k, fun {s t} hst ↦ ?_⟩
    have h1 : P[f r t k | ℱ s] =ᵐ[P] P[M (r, k) t | ℱ s] := condExp_congr_ae (hf_ae_M r t k)
    have h2 : P[M (r, k) t | ℱ s] =ᵐ[P] M (r, k) s := (hM_mart (r, k)).condExp_ae_eq hst
    exact h1.trans (h2.trans (hf_ae_M r s k).symm)
  · intro r t k hrt
    refine ⟨(hf_sm r t k).aestronglyMeasurable.congr (hf_lp r t k).coeFn_toLp.symm, ?_⟩
    filter_upwards [(hf_lp r t k).coeFn_toLp] with ω hω
    rw [hω]; exact hf_mem_all r t k ω hrt
  · intro t ω
    simp only [hf_diag t]
    exact hg_dense t ω
  · intro t ω
    refine Set.Subset.antisymm ?_
      ((hF.2.1 t ω).2.1.closure_subset_iff.mpr ?_)
    · rw [hg_dense t ω]
      refine closure_mono ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨t, le_rfl, k, congrFun (hf_diag t k) ω⟩
    · rintro _ ⟨r, hrt, k, rfl⟩
      exact hf_mem_all r t k ω hrt
  · intro t
    have hcl_F : IsClosed (lpSelections (ℱ t) P p (F t)) :=
      isClosed_lpSelections (ℱ.le t) (Eventually.of_forall fun ω ↦ (hF.2.1 t ω).2.1)
    refine Set.Subset.antisymm ?_ ?_
    · rw [hg_dec t]
      refine closure_mono (decomposableHull_min ?_ (isDecomposable_decomposableHull _))
      rintro _ ⟨k, rfl⟩
      refine subset_decomposableHull _ ⟨t, le_rfl, k, ?_⟩
      ext1
      filter_upwards [(hf_lp t t k).coeFn_toLp, (hg_lp t k).coeFn_toLp] with ω h1 h2
      rw [h1, h2, hf_diag t k]
    · refine hcl_F.closure_subset_iff.mpr ?_
      refine decomposableHull_min ?_ (isDecomposable_lpSelections (ℱ.le t) (F t))
      rintro _ ⟨r, hrt, k, rfl⟩
      refine ⟨(hf_sm r t k).aestronglyMeasurable.congr (hf_lp r t k).coeFn_toLp.symm, ?_⟩
      filter_upwards [(hf_lp r t k).coeFn_toLp] with ω hω
      rw [hω]; exact hf_mem_all r t k ω hrt
  · intro t
    have hcl_F1 : IsClosed (lpSelections (ℱ t) P 1 (F t)) :=
      isClosed_lpSelections (ℱ.le t) (Eventually.of_forall fun ω ↦ (hF.2.1 t ω).2.1)
    refine Set.Subset.antisymm ?_ ?_
    · rw [hg1_dec t]
      refine (isClosed_decomposableClosure (𝒜 := ℱ t) (P := P) (p := 1) _).closure_subset_iff.mpr
        (decomposableHull_min ?_ (isDecomposable_decomposableClosure (ℱ.le t) _))
      rintro _ ⟨k, rfl⟩
      have hg1_lp_p : MemLp (g1 t k) p P := by
        obtain ⟨_, ρ, _, hρlp, hρbd⟩ := hF_ib t
        exact hρlp.of_le_mul (c := 1) ((hg1_sm t k).mono (ℱ.le t)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [one_mul]
            exact (hρbd ω (g1 t k ω) (hg1_mem t k ω)).trans (le_abs_self _))
      have hg1_sel_p : hg1_lp_p.toLp (g1 t k) ∈ lpSelections (ℱ t) P p (F t) := by
        refine ⟨(hg1_sm t k).aestronglyMeasurable.congr hg1_lp_p.coeFn_toLp.symm, ?_⟩
        filter_upwards [hg1_lp_p.coeFn_toLp] with ω hω
        rw [hω]; exact hg1_mem t k ω
      rw [hg_dec t, decomposableClosure_def, Metric.mem_closure_iff] at hg1_sel_p
      rw [decomposableClosure_def, Metric.mem_closure_iff]
      intro ε hε
      let C : ℝ := (P Set.univ).toReal ^ ((1 : ℝ) - 1 / p.toReal) + 1
      have hC_pos : 0 < C := by
        have hnn : 0 ≤ (P Set.univ).toReal ^ ((1 : ℝ) - 1 / p.toReal) :=
          Real.rpow_nonneg ENNReal.toReal_nonneg _
        linarith
      obtain ⟨v, hv_hull, hv_dist⟩ := hg1_sel_p (ε / C) (div_pos hε hC_pos)
      have h_hull_map : ∀ u ∈ decomposableHull (ℱ t)
          (Set.range fun j ↦ (hg_lp t j).toLp (g t j)),
          ∃ w ∈ decomposableHull (ℱ t)
            {w : Lp E 1 P | ∃ (r : ℝ≥0) (hr : r ≤ t) (j : ℕ),
              ((hf_lp r t j).mono_exponent (Fact.out : 1 ≤ p)).toLp (f r t j) = w},
            (w : Ω → E) =ᵐ[P] (u : Ω → E) := by
        intro u hu
        refine decomposableHull_min
          (N := {u : Lp E p P | ∃ w ∈ decomposableHull (ℱ t)
            {w : Lp E 1 P | ∃ (r : ℝ≥0) (hr : r ≤ t) (j : ℕ),
              ((hf_lp r t j).mono_exponent (Fact.out : 1 ≤ p)).toLp (f r t j) = w},
            (w : Ω → E) =ᵐ[P] (u : Ω → E)}) ?_ ?_ hu
        · rintro _ ⟨j, rfl⟩
          refine ⟨((hf_lp t t j).mono_exponent (Fact.out : 1 ≤ p)).toLp (f t t j),
            subset_decomposableHull _ ⟨t, le_rfl, j, rfl⟩, ?_⟩
          filter_upwards [((hf_lp t t j).mono_exponent (Fact.out : 1 ≤ p)).coeFn_toLp,
            (hg_lp t j).coeFn_toLp] with ω h1 h2
          rw [h1, h2, hf_diag t j]
        · rintro u₁ ⟨w₁, hw₁, hae₁⟩ u₂ ⟨w₂, hw₂, hae₂⟩ A hA
          refine ⟨piecewiseLp P 1 A w₁ w₂,
            isDecomposable_decomposableHull _ hw₁ hw₂ hA, ?_⟩
          have hAnull : NullMeasurableSet A P := (ℱ.le t _ hA).nullMeasurableSet
          filter_upwards [piecewiseLp_coeFn_indicator hAnull w₁ w₂,
            piecewiseLp_coeFn_indicator hAnull u₁ u₂, hae₁, hae₂] with ω h1 h2 h3 h4
          rw [h1, h2]
          by_cases hωA : ω ∈ A
          · simp [hωA, h3]
          · simp [hωA, h4]
      obtain ⟨w, hw_hull, hw_ae⟩ := h_hull_map v hv_hull
      refine ⟨w, hw_hull, ?_⟩
      have hdist_le : dist ((hg1_lp t k).toLp (g1 t k)) w ≤
          dist (hg1_lp_p.toLp (g1 t k)) v * C := by
        have heq_eLp : eLpNorm (↑↑(w - (hg1_lp t k).toLp (g1 t k))) 1 P =
            eLpNorm (↑↑(v - hg1_lp_p.toLp (g1 t k))) 1 P := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub w ((hg1_lp t k).toLp (g1 t k)),
            Lp.coeFn_sub v (hg1_lp_p.toLp (g1 t k)),
            hw_ae, (hg1_lp t k).coeFn_toLp, hg1_lp_p.coeFn_toLp] with ω h1 h2 h3 h4 h5
          rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5]
        rw [Lp.dist_eq_norm, Lp.dist_eq_norm, neg_add_eq_sub, neg_add_eq_sub,
          Lp.norm_def, Lp.norm_def, heq_eLp]
        have hprob_le : eLpNorm (↑↑(v - hg1_lp_p.toLp (g1 t k))) 1 P ≤
            eLpNorm (↑↑(v - hg1_lp_p.toLp (g1 t k))) p P *
              (P Set.univ) ^ ((1 : ℝ) / 1 - (1 : ℝ) / p.toReal) := by
          simpa [ENNReal.toReal_one] using
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
              (Lp.aestronglyMeasurable (v - hg1_lp_p.toLp (g1 t k)))
        have hfin_p : eLpNorm (↑↑(v - hg1_lp_p.toLp (g1 t k))) p P ≠ ⊤ :=
          (Lp.memLp (v - hg1_lp_p.toLp (g1 t k))).eLpNorm_lt_top.ne
        have hfin_u : (P Set.univ) ^ ((1 : ℝ) / 1 - (1 : ℝ) / p.toReal) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by
            have hp1 : (1 : ℝ) ≤ p.toReal := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
            have hinv : (1 : ℝ) / p.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
            linarith) (measure_ne_top P Set.univ)
        have htoReal_le := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_p hfin_u) hprob_le
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htoReal_le
        have hpow_eq : ((1 : ℝ) / 1 - (1 : ℝ) / p.toReal) = (1 : ℝ) - 1 / p.toReal := by ring
        rw [hpow_eq] at htoReal_le
        have hnorm_nn : 0 ≤ (eLpNorm (fun ω ↦ (v - hg1_lp_p.toLp (g1 t k)) ω) p P).toReal :=
          ENNReal.toReal_nonneg
        calc
          (eLpNorm (fun ω ↦ (v - hg1_lp_p.toLp (g1 t k)) ω) 1 P).toReal
            ≤ (eLpNorm (fun ω ↦ (v - hg1_lp_p.toLp (g1 t k)) ω) p P).toReal *
                (P Set.univ).toReal ^ ((1 : ℝ) - 1 / p.toReal) := htoReal_le
          _ ≤ (eLpNorm (fun ω ↦ (v - hg1_lp_p.toLp (g1 t k)) ω) p P).toReal * C := by
              refine mul_le_mul_of_nonneg_left ?_ hnorm_nn
              dsimp only [C]; linarith
      calc
        dist ((hg1_lp t k).toLp (g1 t k)) w
          ≤ dist (hg1_lp_p.toLp (g1 t k)) v * C := hdist_le
        _ < (ε / C) * C := mul_lt_mul_of_pos_right hv_dist hC_pos
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    · refine hcl_F1.closure_subset_iff.mpr ?_
      refine decomposableHull_min ?_ (isDecomposable_lpSelections (ℱ.le t) (F t))
      rintro _ ⟨r, hrt, k, rfl⟩
      have hlp1 := (hf_lp r t k).mono_exponent (Fact.out : 1 ≤ p)
      refine ⟨(hf_sm r t k).aestronglyMeasurable.congr hlp1.coeFn_toLp.symm, ?_⟩
      filter_upwards [hlp1.coeFn_toLp] with ω hω
      rw [hω]; exact hf_mem_all r t k ω hrt

/-- The family $\mathrm{MS}^2(M)$ of all $E$-valued $L^2$-integrable $\mathbb{F}$-martingale
selectors of a set-valued process $M = (M_t)_{t \in \iota}$. -/
def martingaleSelectionsL2 {ι : Type*} [Preorder ι] (M : ι → Ω → Set E) (ℱ : Filtration ι mΩ)
    (P : Measure Ω) : Set (ι → Ω → E) :=
  {f : ι → Ω → E | Martingale f ℱ P ∧ (∀ t : ι, MemLp (f t) 2 P) ∧
    ∀ t : ι, ∀ᵐ ω ∂P, f t ω ∈ M t ω}

omit [CompleteSpace E] [SeparableSpace E] in
/-- Membership characterization for `MeasureTheory.martingaleSelectionsL2`. -/
@[simp, grind =]
lemma mem_martingaleSelectionsL2_iff {ι : Type*} [Preorder ι] {M : ι → Ω → Set E}
    {ℱ : Filtration ι mΩ} {P : Measure Ω} {f : ι → Ω → E} :
    f ∈ martingaleSelectionsL2 M ℱ P ↔
      Martingale f ℱ P ∧ (∀ t : ι, MemLp (f t) 2 P) ∧ ∀ t : ι, ∀ᵐ ω ∂P, f t ω ∈ M t ω :=
  Iff.rfl

/-- **Kisielewicz's martingale selector density theorem**: on a finite measure space
$(\Omega, m_\Omega, P)$ with filtration $\mathbb{F} = (\mathcal{F}_t)_{t \in \iota}$ indexed by
a linearly ordered type $\iota$, for any $L^2$-integrably bounded set-valued
$\mathbb{F}$-martingale $M = (M_t)_{t \in \iota}$ in a separable reflexive real Banach space $E$
and every $t \in \iota$,
$$S_{M_t}^2(\mathcal{F}_t) = \overline{\mathrm{dec}}_{\mathcal{F}_t}
  \bigl\{[f_t] \in L^2(P; E) \;\big|\; f \in \mathrm{MS}^2(M)\bigr\}.$$ -/
theorem IsSetValuedMartingale.lpSelections_two_eq_decomposableClosure_martingaleSelectionsL2
    {ι : Type*} [LinearOrder ι]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ℱ : Filtration ι mΩ} {P : Measure Ω} [IsFiniteMeasure P] {M : ι → Ω → Set E}
    (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ι, IsIntegrablyBounded (ℱ t) P 2 (M t)) (t : ι) :
    lpSelections (ℱ t) P 2 (M t) =
      decomposableClosure (ℱ t)
        {g : Lp E 2 P | ∃ f ∈ martingaleSelectionsL2 M ℱ P, (g : Ω → E) =ᵐ[P] f t} := by
  let P_t : Set (Lp E 2 P) :=
    {g : Lp E 2 P | ∃ f ∈ martingaleSelectionsL2 M ℱ P, (g : Ω → E) =ᵐ[P] f t}
  have hP_eq : P_t = lpSelections (ℱ t) P 2 (M t) := by
    ext g
    constructor
    · rintro ⟨f, hf_ms, hgf⟩
      refine ⟨((hf_ms.1.stronglyAdapted t).aestronglyMeasurable).congr hgf.symm, ?_⟩
      filter_upwards [hgf, hf_ms.2.2 t] with ω h1 h2
      rwa [h1]
    · intro hg
      obtain ⟨f, hf_mart, hft, hf_lp, hf_mem⟩ :=
        hM.exists_martingale_selection_through hE hM_ib t hg
      exact ⟨f, ⟨hf_mart, hf_lp, hf_mem⟩, hft.symm⟩
  change lpSelections (ℱ t) P 2 (M t) = decomposableClosure (ℱ t) P_t
  rw [hP_eq]
  have hcl_M : IsClosed (lpSelections (ℱ t) P 2 (M t)) :=
    isClosed_lpSelections (ℱ.le t) (Eventually.of_forall fun ω ↦ (hM.2.1 t ω).2.1)
  refine Set.Subset.antisymm
    ((subset_closure (s := lpSelections (ℱ t) P 2 (M t))).trans
      (closure_mono (subset_decomposableHull _)))
    (hcl_M.closure_subset_iff.mpr
      (decomposableHull_min Set.Subset.rfl (isDecomposable_lpSelections (ℱ.le t) (M t))))

end CastaingAndSelectorDensity

end MeasureTheory
