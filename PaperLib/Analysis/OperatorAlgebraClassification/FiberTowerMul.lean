/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberTowerGluing

/-!
# Multiplicative Relations and Tower Compatibility for Glued Matrix Units

This module proves the remaining matrix-unit tower relations for `gluedMatUnit`:
* `sum_diag_gluedMatUnit` and `gluedMatUnit_incl`;
* norm convergence `gluedMatUnit_norm_approx_v0` of Condition-(9) approximations on `sk.v₀ m`;
* the matrix-unit multiplication law `gluedMatUnit_mul`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section GluedMatUnitTowerOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma integrable_finset_sum_priv {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hfi := hf i (Finset.mem_insert_self i s)
      have hfs : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ :=
        integrable_finset_sum_priv s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      rw [integral_add hfi hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_finset_sum_restrict {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E]
    {F : Set α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, IntegrableOn (f i) F μ) :
    IntegrableOn (fun a ↦ ∑ i ∈ s, f i a) F μ :=
  integrable_finset_sum_priv s hf

lemma sum_diag_gluedMatUnit (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ)) :
    (∑ r : Fin R, ∑ i : Fin (d r), gluedMatUnit sk hF hσ hσ_mem n r.val i.val i.val) =
      cantorProj sk hF := by
  refine ext_of_forall_inner_v0 sk fun m l ↦ ?_
  rw [sum_apply, sum_inner]
  have hint : ∀ (r : Fin R) (i : Fin (d r)),
      IntegrableOn (fun x ↦ matEntry (σ x) n r.val i.val i.val m l) F (skMeasure sk) := fun r i ↦ by
    have hi := integrableOn_gramForm_mat sk hF (measurable_matEntry_sigma hσ n r.val i.val i.val)
      (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r.val i.val i.val f g)
      (Finsupp.single m 1) (Finsupp.single l 1)
    simpa [gramForm_single] using hi
  have hr : ∀ r : Fin R,
      ⟪(∑ i : Fin (d r), gluedMatUnit sk hF hσ hσ_mem n r.val i.val i.val) (sk.v₀ m),
        sk.v₀ l⟫_ℂ =
        ∫ x in F, ∑ i : Fin (d r), matEntry (σ x) n r.val i.val i.val m l ∂skMeasure sk := by
    intro r
    rw [sum_apply, sum_inner]
    simp_rw [inner_gluedMatUnit_v0]
    exact (integral_finset_sum' Finset.univ fun i _ ↦ hint r i).symm
  simp_rw [hr]
  rw [← integral_finset_sum' Finset.univ fun r _ ↦
    integrable_finset_sum_restrict Finset.univ fun i _ ↦ hint r i]
  rw [inner_cantorProj_eq sk hF]
  refine setIntegral_congr_fun hF fun x hx ↦ ?_
  exact (hσ_mem x hx).2.2.2.2.2.2.1 n R d (hR x hx) (hd x hx) m l

lemma gluedMatUnit_incl (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R₁ R₂ : ℕ} {d₁ : Fin R₁ → ℕ} {d₂ : Fin R₂ → ℕ}
    (hR₁ : ∀ x ∈ F, σ x 0 (codeR n) = (R₁ : ℂ))
    (hR₂ : ∀ x ∈ F, σ x 0 (codeR (n + 1)) = (R₂ : ℂ))
    (hd₁ : ∀ x ∈ F, ∀ r : Fin R₁, σ x 0 (codeD n r) = (d₁ r : ℂ))
    (hd₂ : ∀ x ∈ F, ∀ s : Fin R₂, σ x 0 (codeD (n + 1) s) = (d₂ s : ℂ))
    (r : Fin R₁) (i j : Fin (d₁ r))
    (c_incl : (s : Fin R₂) → Fin (d₂ s) → Fin (d₂ s) → ℂ)
    (hc_star : ∀ s a b, star (c_incl s a b) = c_incl s a b)
    (hc_incl : ∀ x ∈ F, ∀ (s : Fin R₂) (a b : Fin (d₂ s)),
      σ x 0 (codeIncl n r.val i.val j.val s.val a.val b.val) = c_incl s a b) :
    gluedMatUnit sk hF hσ hσ_mem n r.val i.val j.val =
      ∑ s : Fin R₂, ∑ a : Fin (d₂ s), ∑ b : Fin (d₂ s),
        c_incl s a b • gluedMatUnit sk hF hσ hσ_mem (n + 1) s.val a.val b.val := by
  refine ext_of_forall_inner_v0 sk fun m l ↦ ?_
  rw [inner_gluedMatUnit_v0, sum_apply, sum_inner]
  have hint_b : ∀ (s : Fin R₂) (a b : Fin (d₂ s)),
      IntegrableOn (fun x ↦ c_incl s a b * matEntry (σ x) (n + 1) s.val a.val b.val m l)
        F (skMeasure sk) := fun s a b ↦ by
    have hi :
        IntegrableOn (fun x ↦ matEntry (σ x) (n + 1) s.val a.val b.val m l) F (skMeasure sk) := by
      have h0 := integrableOn_gramForm_mat sk hF
        (measurable_matEntry_sigma hσ (n + 1) s.val a.val b.val)
        (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 (n + 1) s.val a.val b.val f g)
        (Finsupp.single m 1) (Finsupp.single l 1)
      simpa [gramForm_single] using h0
    exact hi.const_mul (c_incl s a b)
  have hs : ∀ s : Fin R₂,
      ⟪(∑ a : Fin (d₂ s), ∑ b : Fin (d₂ s),
          c_incl s a b • gluedMatUnit sk hF hσ hσ_mem (n + 1) s.val a.val b.val) (sk.v₀ m),
        sk.v₀ l⟫_ℂ =
        ∫ x in F, ∑ a : Fin (d₂ s), ∑ b : Fin (d₂ s),
          c_incl s a b * matEntry (σ x) (n + 1) s.val a.val b.val m l ∂skMeasure sk := by
    intro s
    rw [sum_apply, sum_inner]
    have ha : ∀ a : Fin (d₂ s),
        ⟪(∑ b : Fin (d₂ s),
            c_incl s a b • gluedMatUnit sk hF hσ hσ_mem (n + 1) s.val a.val b.val) (sk.v₀ m),
          sk.v₀ l⟫_ℂ =
          ∫ x in F, ∑ b : Fin (d₂ s),
            c_incl s a b * matEntry (σ x) (n + 1) s.val a.val b.val m l ∂skMeasure sk := by
      intro a
      rw [sum_apply, sum_inner]
      have hterm : ∀ b : Fin (d₂ s),
          ⟪(c_incl s a b • gluedMatUnit sk hF hσ hσ_mem (n + 1) s.val a.val b.val) (sk.v₀ m),
            sk.v₀ l⟫_ℂ =
            ∫ x in F, c_incl s a b * matEntry (σ x) (n +
                1) s.val a.val b.val m l ∂skMeasure sk := by
        intro b
        rw [smul_apply, inner_smul_left, inner_gluedMatUnit_v0,
          ← integral_const_mul, starRingEnd_apply, hc_star s a b]
      simp_rw [hterm]
      exact (integral_finset_sum' Finset.univ fun b _ ↦ hint_b s a b).symm
    simp_rw [ha]
    exact (integral_finset_sum' Finset.univ fun a _ ↦
      integrable_finset_sum_restrict Finset.univ fun b _ ↦ hint_b s a b).symm
  simp_rw [hs]
  rw [← integral_finset_sum' Finset.univ fun s _ ↦
    integrable_finset_sum_restrict Finset.univ fun a _ ↦
      integrable_finset_sum_restrict Finset.univ fun b _ ↦ hint_b s a b]
  refine setIntegral_congr_fun hF fun x hx ↦ ?_
  rw [(hσ_mem x hx).2.2.2.2.2.2.2.1 n R₁ R₂ d₁ d₂ (hR₁ x hx) (hR₂ x hx)
    (hd₁ x hx) (hd₂ x hx) r i j m l]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hc_incl x hx s a b]

private lemma norm_sq_sum_cantorProj_of_disjoint (sk : CountableSkeleton H N)
    {ι : Type*} (s : Finset ι) (B : ι → Set CantorSpace) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : (s : Set ι).Pairwise fun i j ↦ Disjoint (B i) (B j)) (u : ι → H) :
    ‖∑ i ∈ s, cantorProj sk (hB i) (u i)‖ ^ 2 =
      ∑ i ∈ s, ‖cantorProj sk (hB i) (u i)‖ ^ 2 := by
  have hc : ((‖∑ i ∈ s, cantorProj sk (hB i) (u i)‖ ^ 2 : ℝ) : ℂ) =
      ⟪∑ i ∈ s, cantorProj sk (hB i) (u i),
        ∑ i ∈ s, cantorProj sk (hB i) (u i)⟫_ℂ := by
    simp
  have hc2 :
      ⟪∑ i ∈ s, cantorProj sk (hB i) (u i), ∑ i ∈ s, cantorProj sk (hB i) (u i)⟫_ℂ =
      ∑ i ∈ s, ((‖cantorProj sk (hB i) (u i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      exact cantorProj_inner_eq_zero_of_disjoint sk (hB i) (hB j) (hdisj hi hj hji.symm) _ _
    · intro hi'; exact absurd hi hi'
  exact Complex.ofReal_inj.mp (hc.trans (hc2.trans (by push_cast; rfl)))

private lemma cantorProj_biUnion_finset_apply (sk : CountableSkeleton H N)
    {ι : Type*} (s : Finset ι) (B : ι → Set CantorSpace) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : (s : Set ι).Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hU : MeasurableSet (⋃ i ∈ s, B i)) (u : H) :
    cantorProj sk hU u = ∑ i ∈ s, cantorProj sk (hB i) u := by
  classical
  revert hU
  induction s using Finset.induction_on with
  | empty =>
      intro hU
      have hem : (⋃ i ∈ (∅ : Finset ι), B i) = ∅ := by simp
      rw [cantorProj_congr sk hU MeasurableSet.empty hem, cantorProj_empty sk, zero_apply,
        Finset.sum_empty]
  | insert i s hi ih =>
      intro hU
      have hUs : MeasurableSet (⋃ j ∈ s, B j) :=
        MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hB j
      have heq : (⋃ j ∈ insert i s, B j) = B i ∪ ⋃ j ∈ s, B j := by
        ext x; simp
      have hdisj_i : Disjoint (B i) (⋃ j ∈ s, B j) := by
        rw [Set.disjoint_iUnion₂_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (fun h ↦ hi (h ▸ hj))
      rw [cantorProj_congr sk hU ((hB i).union hUs) heq,
        cantorProj_union_disjoint sk (hB i) hUs hdisj_i, add_apply,
        ih (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert i s))) hUs,
        Finset.sum_insert hi]

private lemma norm_sq_cantorProj_skSpanVec (sk : CountableSkeleton H N)
    {B : Set CantorSpace} (hB : MeasurableSet B) (f : ℕ →₀ ℂ) :
    ‖cantorProj sk hB (skSpanVec sk f)‖ ^ 2 =
      ∫ x in B, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := by
  rw [norm_sq_cantorProj sk hB]
  have hae := cantorRealDensity_skSpanVec sk f
  refine setIntegral_congr_ae hB (hae.mono fun x hx _ ↦ ?_)
  have hre := congrArg Complex.re hx
  simpa using hre

lemma gluedMatUnit_norm_approx_v0 (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) (m : ℕ) :
    ∃ K : ℕ → ℕ,
      (∀ k, ∀ m' < m + 1 + k,
        ∫ x in F \ ⋃ a ∈ Finset.range (K k),
          disj9Set sk F σ n r.val i.val j.val (m + 1 + k) k a,
          (1 + (fiberKernel sk x m' m').re) ∂skMeasure sk < (k + 1 : ℝ)⁻¹) ∧
      Tendsto (fun k ↦ ∑ a ∈ Finset.range (K k),
        cantorProj sk (measurableSet_disj9Set sk hF hσ n r.val i.val j.val (m + 1 + k) k a)
          (sk.a₀ a (sk.v₀ m)))
        atTop (𝓝 (gluedMatUnit sk hF hσ hσ_mem n r.val i.val j.val (sk.v₀ m))) := by
  let D := fun k a ↦ disj9Set sk F σ n r.val i.val j.val (m + 1 + k) k a
  let hD := fun k a ↦ measurableSet_disj9Set sk hF hσ n r.val i.val j.val (m + 1 + k) k a
  have hex : ∀ k : ℕ, ∃ K : ℕ,
      (∀ m' < m + 1 + k,
        ∫ x in F \ ⋃ a ∈ Finset.range K, D k a,
          (1 + (fiberKernel sk x m' m').re) ∂skMeasure sk <
          ((m + 1 + k : ℕ) + 1 : ℝ)⁻¹) ∧
      (∀ m' < m + 1 + k, ∀ l' < m + 1 + k,
        ∫ x in F \ ⋃ a ∈ Finset.range K, D k a,
          ‖matEntry (σ x) n r.val i.val j.val m' l'‖ ∂skMeasure sk <
            ((m + 1 + k : ℕ) + 1 : ℝ)⁻¹) := fun k ↦
    exists_tail_lt_of_disj9 sk hF hσ hσ_mem hR hd r i j (m + 1 + k) k (by positivity)
  choose K hK1' hK2 using hex
  have hK1 : ∀ k, ∀ m' < m + 1 + k,
      ∫ x in F \ ⋃ a ∈ Finset.range (K k), D k a,
        (1 + (fiberKernel sk x m' m').re) ∂skMeasure sk < (k + 1 : ℝ)⁻¹ :=
    fun k m' hm' ↦ by
      refine (hK1' k m' hm').trans_le ?_
      gcongr
      exact_mod_cast (by omega : k ≤ m + 1 + k)
  let u : ℕ → H := fun k ↦
    ∑ a ∈ Finset.range (K k), cantorProj sk (hD k a) (sk.a₀ a (sk.v₀ m))
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let μU : ℝ := (skMeasure sk Set.univ).toReal
    have hμU_nn : 0 ≤ μU := ENNReal.toReal_nonneg
    let C : ℝ := Real.sqrt μU + 2
    have hC_pos : 0 < C := by positivity
    obtain ⟨N0, hN0⟩ :=
      exists_nat_one_div_lt (show (0 : ℝ) < (ε / (2 * C)) ^ 2 by positivity)
    refine ⟨N0 + 1, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    let G₁ := ⋃ a ∈ Finset.range (K k₁), D k₁ a
    let G₂ := ⋃ b ∈ Finset.range (K k₂), D k₂ b
    have hG₁ : MeasurableSet G₁ :=
      MeasurableSet.biUnion (Finset.range (K k₁)).countable_toSet fun a _ ↦ hD k₁ a
    have hG₂ : MeasurableSet G₂ :=
      MeasurableSet.biUnion (Finset.range (K k₂)).countable_toSet fun b _ ↦ hD k₂ b
    have hdisj₁ : Pairwise fun a b ↦ Disjoint (D k₁ a) (D k₁ b) :=
      disj9Set_pairwiseDisjoint sk F σ n r.val i.val j.val (m + 1 + k₁) k₁
    have hdisj₂ : Pairwise fun a b ↦ Disjoint (D k₂ a) (D k₂ b) :=
      disj9Set_pairwiseDisjoint sk F σ n r.val i.val j.val (m + 1 + k₂) k₂
    let B₁₂ := fun p : ℕ × ℕ ↦ D k₁ p.1 ∩ D k₂ p.2
    have hB₁₂ : ∀ p, MeasurableSet (B₁₂ p) := fun p ↦ (hD k₁ p.1).inter (hD k₂ p.2)
    let R₁ := fun a ↦ D k₁ a \ G₂
    have hR₁ : ∀ a, MeasurableSet (R₁ a) := fun a ↦ (hD k₁ a).diff hG₂
    let R₂ := fun b ↦ D k₂ b \ G₁
    have hR₂ : ∀ b, MeasurableSet (R₂ b) := fun b ↦ (hD k₂ b).diff hG₁
    let S := (Finset.range (K k₁)).product (Finset.range (K k₂))
    have hB₁₂_disj :
        (S : Set (ℕ × ℕ)).Pairwise fun p q ↦ Disjoint (B₁₂ p) (B₁₂ q) := by
      intro p _ q _ hpq
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        exact (hdisj₂ h2).mono Set.inter_subset_right Set.inter_subset_right
      · exact (hdisj₁ h1).mono Set.inter_subset_left Set.inter_subset_left
    have hR₁_disj :
        ((Finset.range (K k₁) : Set ℕ)).Pairwise fun a b ↦ Disjoint (R₁ a) (R₁ b) :=
      fun a _ b _ hab ↦ (hdisj₁ hab).mono Set.sdiff_subset Set.sdiff_subset
    have hR₂_disj :
        ((Finset.range (K k₂) : Set ℕ)).Pairwise fun a b ↦ Disjoint (R₂ a) (R₂ b) :=
      fun a _ b _ hab ↦ (hdisj₂ hab).mono Set.sdiff_subset Set.sdiff_subset
    have hsplit₁ : ∀ a : ℕ, ∀ v : H,
        cantorProj sk (hD k₁ a) v =
          (∑ b ∈ Finset.range (K k₂), cantorProj sk (hB₁₂ (a, b)) v) +
            cantorProj sk (hR₁ a) v := fun a v ↦ by
      have hU_b : MeasurableSet (⋃ b ∈ Finset.range (K k₂), D k₁ a ∩ D k₂ b) :=
        MeasurableSet.biUnion (Finset.range (K k₂)).countable_toSet fun b _ ↦ hB₁₂ (a, b)
      have heq_a :
          D k₁ a = (⋃ b ∈ Finset.range (K k₂), D k₁ a ∩ D k₂ b) ∪ R₁ a := by
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
          Set.mem_sdiff, R₁, G₂]
        constructor
        · intro hx
          by_cases h : ∃ b, ∃ _ : b < K k₂, x ∈ D k₂ b
          · rcases h with ⟨b, hb, hxb⟩; exact Or.inl ⟨b, hb, hx, hxb⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨_, _, hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hdisj_ab : (Finset.range (K k₂) : Set ℕ).Pairwise
          fun b₁ b₂ ↦ Disjoint (B₁₂ (a, b₁)) (B₁₂ (a, b₂)) :=
        fun b₁ _ b₂ _ hb ↦ (hdisj₂ hb).mono Set.inter_subset_right Set.inter_subset_right
      have hdisj_U : Disjoint (⋃ b ∈ Finset.range (K k₂), B₁₂ (a, b)) (R₁ a) := by
        rw [Set.disjoint_iUnion₂_left]
        intro b hb
        rw [Set.disjoint_left]
        intro x hx hxR
        exact hxR.2 (Set.mem_biUnion hb hx.2)
      rw [cantorProj_congr sk (hD k₁ a) (hU_b.union (hR₁ a)) heq_a,
        cantorProj_union_disjoint sk hU_b (hR₁ a) hdisj_U, add_apply,
        cantorProj_biUnion_finset_apply sk (Finset.range (K k₂)) (fun b ↦ B₁₂ (a, b))
          (fun b ↦ hB₁₂ (a, b)) hdisj_ab hU_b v]
    have hsplit₂ : ∀ b : ℕ, ∀ v : H,
        cantorProj sk (hD k₂ b) v =
          (∑ a ∈ Finset.range (K k₁), cantorProj sk (hB₁₂ (a, b)) v) +
            cantorProj sk (hR₂ b) v := fun b v ↦ by
      have hU_a : MeasurableSet (⋃ a ∈ Finset.range (K k₁), D k₁ a ∩ D k₂ b) :=
        MeasurableSet.biUnion (Finset.range (K k₁)).countable_toSet fun a _ ↦ hB₁₂ (a, b)
      have heq_b :
          D k₂ b = (⋃ a ∈ Finset.range (K k₁), D k₁ a ∩ D k₂ b) ∪ R₂ b := by
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
          Set.mem_sdiff, R₂, G₁]
        constructor
        · intro hx
          by_cases h : ∃ a, ∃ _ : a < K k₁, x ∈ D k₁ a
          · rcases h with ⟨a, ha, hxa⟩; exact Or.inl ⟨a, ha, hxa, hx⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨_, _, _, hx⟩ | ⟨hx, _⟩) <;> exact hx
      have hdisj_ab : (Finset.range (K k₁) : Set ℕ).Pairwise
          fun a₁ a₂ ↦ Disjoint (B₁₂ (a₁, b)) (B₁₂ (a₂, b)) :=
        fun a₁ _ a₂ _ ha ↦ (hdisj₁ ha).mono Set.inter_subset_left Set.inter_subset_left
      have hdisj_U : Disjoint (⋃ a ∈ Finset.range (K k₁), B₁₂ (a, b)) (R₂ b) := by
        rw [Set.disjoint_iUnion₂_left]
        intro a ha
        rw [Set.disjoint_left]
        intro x hx hxR
        exact hxR.2 (Set.mem_biUnion ha hx.1)
      rw [cantorProj_congr sk (hD k₂ b) (hU_a.union (hR₂ b)) heq_b,
        cantorProj_union_disjoint sk hU_a (hR₂ b) hdisj_U, add_apply,
        cantorProj_biUnion_finset_apply sk (Finset.range (K k₁)) (fun a ↦ B₁₂ (a, b))
          (fun a ↦ hB₁₂ (a, b)) hdisj_ab hU_a v]
    let diff12 := ∑ p ∈ S,
      cantorProj sk (hB₁₂ p) (sk.a₀ p.1 (sk.v₀ m) - sk.a₀ p.2 (sk.v₀ m))
    let rem1 := ∑ a ∈ Finset.range (K k₁), cantorProj sk (hR₁ a) (sk.a₀ a (sk.v₀ m))
    let rem2 := ∑ b ∈ Finset.range (K k₂), cantorProj sk (hR₂ b) (sk.a₀ b (sk.v₀ m))
    have hdecomp : u k₁ - u k₂ = diff12 + rem1 - rem2 := by
      dsimp only [u, diff12, rem1, rem2, S]
      rw [Finset.product_eq_sprod, Finset.sum_product]
      simp_rw [hsplit₁, hsplit₂, Finset.sum_add_distrib, map_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Finset.range (K k₂))]
      abel
    have hdiff12_bd : ‖diff12‖ ≤
        (Real.sqrt (k₁ + 1 : ℝ)⁻¹ + Real.sqrt (k₂ + 1 : ℝ)⁻¹) * Real.sqrt μU := by
      have hsq : ‖diff12‖ ^ 2 ≤
          ((Real.sqrt (k₁ + 1 : ℝ)⁻¹ +
            Real.sqrt (k₂ + 1 : ℝ)⁻¹) * Real.sqrt μU) ^ 2 := by
        dsimp only [diff12]
        rw [norm_sq_sum_cantorProj_of_disjoint sk S B₁₂ hB₁₂ hB₁₂_disj]
        have hterm : ∀ p ∈ S,
            ‖cantorProj sk (hB₁₂ p)
                (sk.a₀ p.1 (sk.v₀ m) - sk.a₀ p.2 (sk.v₀ m))‖ ^ 2 ≤
              ∫ x in B₁₂ p, (Real.sqrt (k₁ + 1 : ℝ)⁻¹ +
                Real.sqrt (k₂ + 1 : ℝ)⁻¹) ^ 2 ∂skMeasure sk := by
          intro p hp
          let f : ℕ →₀ ℂ :=
            Finsupp.single (sk.actIdx p.1 m) 1 - Finsupp.single (sk.actIdx p.2 m) 1
          have hfv : skSpanVec sk f = sk.a₀ p.1 (sk.v₀ m) - sk.a₀ p.2 (sk.v₀ m) := by
            dsimp only [f]
            rw [map_sub, skSpanVec_single, skSpanVec_single, sk.hactIdx, sk.hactIdx]
          rw [← hfv, norm_sq_cantorProj_skSpanVec sk (hB₁₂ p) f]
          have hint_L : IntegrableOn (fun x ↦ (gramForm (fiberKernel sk x) f f).re)
              (B₁₂ p) (skMeasure sk) :=
            (integrable_gramForm_fiberKernel sk f f).re.integrableOn
          have hint_R : IntegrableOn
              (fun _ ↦ (Real.sqrt (k₁ + 1 : ℝ)⁻¹ + Real.sqrt (k₂ + 1 : ℝ)⁻¹) ^ 2)
              (B₁₂ p) (skMeasure sk) := by
            have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
            exact (integrable_const _).integrableOn
          refine integral_mono_ae hint_L hint_R ?_
          refine (ae_restrict_iff' (hB₁₂ p)).mpr ?_
          filter_upwards [ae_goodFiber sk] with x hgood hxB
          have hxF : x ∈ F := hxB.1.1.1
          let Q := fiberMatOp hgood ((hσ_mem x hxF).2.2.2.1 n r.val i.val j.val)
          let vm := fiberSpanVec sk x (Finsupp.single m 1)
          have hgf : (gramForm (fiberKernel sk x) f f).re =
              ‖fiberOp sk x hgood p.1 vm - fiberOp sk x hgood p.2 vm‖ ^ 2 := by
            have h1 : ‖fiberSpanVec sk x f‖ ^ 2 = (gramForm (fiberKernel sk x) f f).re := by
              rw [show ‖fiberSpanVec sk x f‖ = ‖fiberSpanMap sk x f‖ from rfl]
              exact norm_sq_fiberSpanMap hgood f
            have h2 : fiberSpanVec sk x f =
                fiberOp sk x hgood p.1 vm - fiberOp sk x hgood p.2 vm := by
              dsimp only [f, vm]
              rw [fiberOp_apply_single hgood p.1 m, fiberOp_apply_single hgood p.2 m]
              exact Subtype.ext (map_sub (fiberSpanMap sk x) _ _)
            rw [← h1, h2]
          have h9₁ :
              ‖fiberOp sk x hgood p.1 vm - Q vm‖ ≤ Real.sqrt (k₁ + 1 : ℝ)⁻¹ := by
            refine Real.le_sqrt_of_sq_le ?_
            rw [cond9_fiber_dist_sq hgood (hσ_mem x hxF) (hR x hxF) (hd x hxF) r i j p.1 m]
            exact (hxB.1.1.2.2 m (by omega)).le
          have h9₂ :
              ‖fiberOp sk x hgood p.2 vm - Q vm‖ ≤ Real.sqrt (k₂ + 1 : ℝ)⁻¹ := by
            refine Real.le_sqrt_of_sq_le ?_
            rw [cond9_fiber_dist_sq hgood (hσ_mem x hxF) (hR x hxF) (hd x hxF) r i j p.2 m]
            exact (hxB.2.1.2.2 m (by omega)).le
          have htri : ‖fiberOp sk x hgood p.1 vm - fiberOp sk x hgood p.2 vm‖ ≤
              Real.sqrt (k₁ + 1 : ℝ)⁻¹ + Real.sqrt (k₂ + 1 : ℝ)⁻¹ := by
            calc ‖fiberOp sk x hgood p.1 vm - fiberOp sk x hgood p.2 vm‖
                = ‖(fiberOp sk x hgood p.1 vm - Q vm) -
                    (fiberOp sk x hgood p.2 vm - Q vm)‖ := by congr 1; abel
              _ ≤ ‖fiberOp sk x hgood p.1 vm - Q vm‖ +
                    ‖fiberOp sk x hgood p.2 vm - Q vm‖ := norm_sub_le _ _
              _ ≤ Real.sqrt (k₁ + 1 : ℝ)⁻¹ + Real.sqrt (k₂ + 1 : ℝ)⁻¹ :=
                    add_le_add h9₁ h9₂
          rw [hgf]
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hint_c : Integrable (fun _ : CantorSpace ↦
            (Real.sqrt (k₁ + 1 : ℝ)⁻¹ + Real.sqrt (k₂ + 1 : ℝ)⁻¹) ^ 2)
            (skMeasure sk) := by
          have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
          exact integrable_const _
        calc ∑ p ∈ S,
              ‖cantorProj sk (hB₁₂ p)
                (sk.a₀ p.1 (sk.v₀ m) - sk.a₀ p.2 (sk.v₀ m))‖ ^ 2
            ≤ ∑ p ∈ S, ∫ x in B₁₂ p, (Real.sqrt (k₁ + 1 : ℝ)⁻¹ +
                Real.sqrt (k₂ + 1 : ℝ)⁻¹) ^ 2 ∂skMeasure sk := Finset.sum_le_sum hterm
          _ = ∫ x in ⋃ p ∈ S, B₁₂ p, (Real.sqrt (k₁ + 1 : ℝ)⁻¹ +
                Real.sqrt (k₂ + 1 : ℝ)⁻¹) ^ 2 ∂skMeasure sk := by
              symm
              exact integral_biUnion_finset S (fun p _ ↦ hB₁₂ p) hB₁₂_disj
                (fun p _ ↦ hint_c.integrableOn)
          _ ≤ ∫ _ : CantorSpace, (Real.sqrt (k₁ + 1 : ℝ)⁻¹ +
                Real.sqrt (k₂ + 1 : ℝ)⁻¹) ^ 2 ∂skMeasure sk :=
              setIntegral_le_integral hint_c (Eventually.of_forall fun _ ↦ sq_nonneg _)
          _ = ((Real.sqrt (k₁ + 1 : ℝ)⁻¹ +
                Real.sqrt (k₂ + 1 : ℝ)⁻¹) * Real.sqrt μU) ^ 2 := by
              have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
              rw [integral_const, smul_eq_mul, measureReal_def, mul_pow, Real.sq_sqrt hμU_nn]
              ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hrem1_bd : ‖rem1‖ ≤ 2 * Real.sqrt (k₂ + 1 : ℝ)⁻¹ := by
      have hsq : ‖rem1‖ ^ 2 ≤ (2 * Real.sqrt (k₂ + 1 : ℝ)⁻¹) ^ 2 := by
        dsimp only [rem1]
        rw [norm_sq_sum_cantorProj_of_disjoint sk (Finset.range (K k₁)) R₁ hR₁ hR₁_disj]
        have hterm : ∀ a ∈ Finset.range (K k₁),
            ‖cantorProj sk (hR₁ a) (sk.a₀ a (sk.v₀ m))‖ ^ 2 ≤
              ∫ x in R₁ a, 4 * (1 + (fiberKernel sk x m m).re) ∂skMeasure sk := fun a _ ↦ by
          rw [← sk.hactIdx, ← skSpanVec_single, norm_sq_cantorProj_skSpanVec sk (hR₁ a)]
          have hint_L : IntegrableOn
              (fun x ↦ (gramForm (fiberKernel sk x)
                (Finsupp.single (sk.actIdx a m) 1) (Finsupp.single (sk.actIdx a m) 1)).re)
              (R₁ a) (skMeasure sk) :=
            (integrable_gramForm_fiberKernel sk _ _).re.integrableOn
          have hint_R : IntegrableOn
              (fun x ↦ 4 * (1 + (fiberKernel sk x m m).re)) (R₁ a) (skMeasure sk) := by
            have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
            have hk := (integrable_gramForm_fiberKernel sk
              (Finsupp.single m 1) (Finsupp.single m 1)).re
            simp only [gramForm_single] at hk
            exact (((integrable_const (1 : ℝ)).add hk).const_mul 4).integrableOn
          refine integral_mono_ae hint_L hint_R ?_
          refine (ae_restrict_iff' (hR₁ a)).mpr ?_
          filter_upwards [ae_goodFiber sk] with x hgood hxR
          have h5a := hxR.1.1.2.1 (Finsupp.single m (1, 0))
          have hrat :
              ratToComplexFinsupp (Finsupp.single m (1, 0)) = Finsupp.single m (1 : ℂ) :=
            ratToComplexFinsupp_single_one_zero m
          rw [hrat] at h5a
          have hgf : ((Finsupp.single m (1 : ℂ)).mapDomain (sk.actIdx a)) =
              Finsupp.single (sk.actIdx a m) 1 := Finsupp.mapDomain_single
          rw [hgf, gramForm_single, gramForm_single] at h5a
          simp only [gramForm_single]
          linarith
        have hint_4 : IntegrableOn
            (fun x ↦ 4 * (1 + (fiberKernel sk x m m).re)) F (skMeasure sk) := by
          have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
          have hk := (integrable_gramForm_fiberKernel sk
            (Finsupp.single m 1) (Finsupp.single m 1)).re
          simp only [gramForm_single] at hk
          exact (((integrable_const (1 : ℝ)).add hk).const_mul 4).integrableOn
        have hU_sub : ⋃ a ∈ Finset.range (K k₁), R₁ a ⊆ F \ G₂ := by
          intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨a, _, hxa⟩
          exact ⟨hxa.1.1.1, hxa.2⟩
        have hnn : ∀ᵐ x ∂(skMeasure sk), 0 ≤ 4 * (1 + (fiberKernel sk x m m).re) := by
          filter_upwards [ae_goodFiber sk] with x hgood
          have h := hgood.psd (Finsupp.single m 1)
          simp only [gramForm_single] at h
          linarith
        calc ∑ a ∈ Finset.range (K k₁),
              ‖cantorProj sk (hR₁ a) (sk.a₀ a (sk.v₀ m))‖ ^ 2
            ≤ ∑ a ∈ Finset.range (K k₁),
                ∫ x in R₁ a, 4 * (1 + (fiberKernel sk x m m).re) ∂skMeasure sk :=
              Finset.sum_le_sum hterm
          _ = ∫ x in ⋃ a ∈ Finset.range (K k₁), R₁ a,
                4 * (1 + (fiberKernel sk x m m).re) ∂skMeasure sk := by
              symm
              exact integral_biUnion_finset (Finset.range (K k₁)) (fun a _ ↦ hR₁ a) hR₁_disj
                fun a _ ↦ hint_4.mono_set (fun x hx ↦ hx.1.1.1)
          _ ≤ ∫ x in F \ G₂, 4 * (1 + (fiberKernel sk x m m).re) ∂skMeasure sk :=
              setIntegral_mono_set (hint_4.mono_set Set.sdiff_subset)
                (ae_restrict_of_ae hnn) hU_sub.eventuallySubset
          _ = 4 * ∫ x in F \ G₂, (1 + (fiberKernel sk x m m).re) ∂skMeasure sk :=
              integral_const_mul _ _
          _ ≤ 4 * (k₂ + 1 : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (hK1 k₂ m (by omega)).le (by norm_num)
          _ = (2 * Real.sqrt (k₂ + 1 : ℝ)⁻¹) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hrem2_bd : ‖rem2‖ ≤ 2 * Real.sqrt (k₁ + 1 : ℝ)⁻¹ := by
      have hsq : ‖rem2‖ ^ 2 ≤ (2 * Real.sqrt (k₁ + 1 : ℝ)⁻¹) ^ 2 := by
        dsimp only [rem2]
        rw [norm_sq_sum_cantorProj_of_disjoint sk (Finset.range (K k₂)) R₂ hR₂ hR₂_disj]
        have hterm : ∀ b ∈ Finset.range (K k₂),
            ‖cantorProj sk (hR₂ b) (sk.a₀ b (sk.v₀ m))‖ ^ 2 ≤
              ∫ x in R₂ b, 4 * (1 + (fiberKernel sk x m m).re) ∂skMeasure sk := fun b _ ↦ by
          rw [← sk.hactIdx, ← skSpanVec_single, norm_sq_cantorProj_skSpanVec sk (hR₂ b)]
          have hint_L : IntegrableOn
              (fun x ↦ (gramForm (fiberKernel sk x)
                (Finsupp.single (sk.actIdx b m) 1) (Finsupp.single (sk.actIdx b m) 1)).re)
              (R₂ b) (skMeasure sk) :=
            (integrable_gramForm_fiberKernel sk _ _).re.integrableOn
          have hint_R : IntegrableOn
              (fun x ↦ 4 * (1 + (fiberKernel sk x m m).re)) (R₂ b) (skMeasure sk) := by
            have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
            have hk := (integrable_gramForm_fiberKernel sk
              (Finsupp.single m 1) (Finsupp.single m 1)).re
            simp only [gramForm_single] at hk
            exact (((integrable_const (1 : ℝ)).add hk).const_mul 4).integrableOn
          refine integral_mono_ae hint_L hint_R ?_
          refine (ae_restrict_iff' (hR₂ b)).mpr ?_
          filter_upwards [ae_goodFiber sk] with x hgood hxR
          have h5a := hxR.1.1.2.1 (Finsupp.single m (1, 0))
          have hrat :
              ratToComplexFinsupp (Finsupp.single m (1, 0)) = Finsupp.single m (1 : ℂ) :=
            ratToComplexFinsupp_single_one_zero m
          rw [hrat] at h5a
          have hgf : ((Finsupp.single m (1 : ℂ)).mapDomain (sk.actIdx b)) =
              Finsupp.single (sk.actIdx b m) 1 := Finsupp.mapDomain_single
          rw [hgf, gramForm_single, gramForm_single] at h5a
          simp only [gramForm_single]
          linarith
        have hint_4 : IntegrableOn
            (fun x ↦ 4 * (1 + (fiberKernel sk x m m).re)) F (skMeasure sk) := by
          have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
          have hk := (integrable_gramForm_fiberKernel sk
            (Finsupp.single m 1) (Finsupp.single m 1)).re
          simp only [gramForm_single] at hk
          exact (((integrable_const (1 : ℝ)).add hk).const_mul 4).integrableOn
        have hU_sub : ⋃ b ∈ Finset.range (K k₂), R₂ b ⊆ F \ G₁ := by
          intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨b, _, hxb⟩
          exact ⟨hxb.1.1.1, hxb.2⟩
        have hnn : ∀ᵐ x ∂(skMeasure sk), 0 ≤ 4 * (1 + (fiberKernel sk x m m).re) := by
          filter_upwards [ae_goodFiber sk] with x hgood
          have h := hgood.psd (Finsupp.single m 1)
          simp only [gramForm_single] at h
          linarith
        calc ∑ b ∈ Finset.range (K k₂),
              ‖cantorProj sk (hR₂ b) (sk.a₀ b (sk.v₀ m))‖ ^ 2
            ≤ ∑ b ∈ Finset.range (K k₂),
                ∫ x in R₂ b, 4 * (1 + (fiberKernel sk x m m).re) ∂skMeasure sk :=
              Finset.sum_le_sum hterm
          _ = ∫ x in ⋃ b ∈ Finset.range (K k₂), R₂ b,
                4 * (1 + (fiberKernel sk x m m).re) ∂skMeasure sk := by
              symm
              exact integral_biUnion_finset (Finset.range (K k₂)) (fun b _ ↦ hR₂ b) hR₂_disj
                fun b _ ↦ hint_4.mono_set (fun x hx ↦ hx.1.1.1)
          _ ≤ ∫ x in F \ G₁, 4 * (1 + (fiberKernel sk x m m).re) ∂skMeasure sk :=
              setIntegral_mono_set (hint_4.mono_set Set.sdiff_subset)
                (ae_restrict_of_ae hnn) hU_sub.eventuallySubset
          _ = 4 * ∫ x in F \ G₁, (1 + (fiberKernel sk x m m).re) ∂skMeasure sk :=
              integral_const_mul _ _
          _ ≤ 4 * (k₁ + 1 : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (hK1 k₁ m (by omega)).le (by norm_num)
          _ = (2 * Real.sqrt (k₁ + 1 : ℝ)⁻¹) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hrt₁ : Real.sqrt (k₁ + 1 : ℝ)⁻¹ < ε / (2 * C) := by
      have h1 : (k₁ + 1 : ℝ)⁻¹ < (ε / (2 * C)) ^ 2 := by
        calc (k₁ + 1 : ℝ)⁻¹ ≤ (N0 + 1 : ℝ)⁻¹ := by
              gcongr; exact_mod_cast (by omega : N0 ≤ k₁)
          _ < (ε / (2 * C)) ^ 2 := by simpa [one_div] using hN0
      exact (Real.sqrt_lt' (by positivity)).mpr h1
    have hrt₂ : Real.sqrt (k₂ + 1 : ℝ)⁻¹ < ε / (2 * C) := by
      have h2 : (k₂ + 1 : ℝ)⁻¹ < (ε / (2 * C)) ^ 2 := by
        calc (k₂ + 1 : ℝ)⁻¹ ≤ (N0 + 1 : ℝ)⁻¹ := by
              gcongr; exact_mod_cast (by omega : N0 ≤ k₂)
          _ < (ε / (2 * C)) ^ 2 := by simpa [one_div] using hN0
      exact (Real.sqrt_lt' (by positivity)).mpr h2
    rw [dist_eq_norm, hdecomp]
    calc ‖diff12 + rem1 - rem2‖
        ≤ ‖diff12‖ + ‖rem1‖ + ‖rem2‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (Real.sqrt (k₁ + 1 : ℝ)⁻¹ + Real.sqrt (k₂ + 1 : ℝ)⁻¹) * Real.sqrt μU +
            2 * Real.sqrt (k₂ + 1 : ℝ)⁻¹ + 2 * Real.sqrt (k₁ + 1 : ℝ)⁻¹ := by linarith
      _ = C * Real.sqrt (k₁ + 1 : ℝ)⁻¹ + C * Real.sqrt (k₂ + 1 : ℝ)⁻¹ := by
          dsimp only [C]; ring
      _ < C * (ε / (2 * C)) + C * (ε / (2 * C)) :=
          add_lt_add (mul_lt_mul_of_pos_left hrt₁ hC_pos) (mul_lt_mul_of_pos_left hrt₂ hC_pos)
      _ = ε := by field_simp [hC_pos.ne']; ring
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hweq : w = gluedMatUnit sk hF hσ hσ_mem n r.val i.val j.val (sk.v₀ m) := by
    let U := gluedMatUnit sk hF hσ hσ_mem n r.val i.val j.val
    have hinner : ∀ l : ℕ,
        ⟪w, sk.v₀ l⟫_ℂ = ⟪U (sk.v₀ m), sk.v₀ l⟫_ℂ := fun l ↦ by
      have hL : Tendsto (fun k ↦ ⟪u k, sk.v₀ l⟫_ℂ) atTop (𝓝 ⟪w, sk.v₀ l⟫_ℂ) :=
        hw.inner tendsto_const_nhds
      have hR' : Tendsto (fun k ↦ ⟪u k, sk.v₀ l⟫_ℂ) atTop
          (𝓝 ⟪U (sk.v₀ m), sk.v₀ l⟫_ℂ) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let μU : ℝ := (skMeasure sk Set.univ).toReal
        let B : ℝ := μU + ‖sk.v₀ l‖ ^ 2 + 1
        have hB_pos : 0 < B := by positivity
        obtain ⟨K0, hK0⟩ :=
          exists_nat_one_div_lt (show (0 : ℝ) < (ε / (2 * B)) ^ 2 by positivity)
        obtain ⟨K1, hK1_lt⟩ := exists_nat_one_div_lt (half_pos hε)
        refine ⟨max (max l (K0 + 1)) (K1 + 1), fun k hk ↦ ?_⟩
        have hlu : u k =
            (∑ a ∈ Finset.range (K k), cantorProj sk (hD k a) * sk.a₀ a) (sk.v₀ m) := by
          dsimp only [u]; rw [FunLike.coe_sum, Finset.sum_apply]; rfl
        have hk_l : l < m + 1 + k := by
          have : l ≤ k := (le_max_left l (K0 + 1)).trans ((le_max_left _ _).trans hk)
          omega
        have hk_m : m < m + 1 + k := by omega
        have hbd := inner_disj9_approx_diff_le sk hF hσ hσ_mem hR hd r i j
          (m + 1 + k) k (K k) m l hk_m (hK2 k m hk_m l hk_l)
        have h1 : Real.sqrt (k + 1 : ℝ)⁻¹ * (μU + ‖sk.v₀ l‖ ^ 2) < ε / 2 := by
          have hk0 : K0 + 1 ≤ k := (le_max_right l (K0 + 1)).trans ((le_max_left _ _).trans hk)
          have hrt : Real.sqrt (k + 1 : ℝ)⁻¹ < ε / (2 * B) := by
            refine (Real.sqrt_lt' (by positivity)).mpr ?_
            calc (k + 1 : ℝ)⁻¹ ≤ (K0 + 1 : ℝ)⁻¹ := by
                  gcongr; exact_mod_cast (by omega : K0 ≤ k)
              _ < (ε / (2 * B)) ^ 2 := by simpa [one_div] using hK0
          calc Real.sqrt (k + 1 : ℝ)⁻¹ * (μU + ‖sk.v₀ l‖ ^ 2)
              ≤ Real.sqrt (k + 1 : ℝ)⁻¹ * B := by
                gcongr; dsimp only [B]; linarith
            _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_right hrt hB_pos
            _ = ε / 2 := by field_simp [hB_pos.ne']
        have h2 : (((m + 1 + k : ℕ) : ℝ) + 1)⁻¹ < ε / 2 := by
          have hk1 : K1 + 1 ≤ k := (le_max_right _ _).trans hk
          calc (((m + 1 + k : ℕ) : ℝ) + 1)⁻¹ ≤ (K1 + 1 : ℝ)⁻¹ := by
                gcongr; exact_mod_cast (by omega : K1 ≤ m + 1 + k)
            _ < ε / 2 := by simpa [one_div] using hK1_lt
        rw [dist_eq_norm, hlu]
        exact hbd.trans_lt (by linarith)
      exact tendsto_nhds_unique hL hR'
    have hzero : ∀ v : H, ⟪w - U (sk.v₀ m), v⟫_ℂ = 0 := fun v ↦ by
      refine DenseRange.induction_on (denseRange_sk_v0 sk) v
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun l ↦ ?_
      rw [inner_sub_left, hinner l, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero (w - U (sk.v₀ m))))
  exact ⟨K, hK1, hweq ▸ hw⟩

private lemma gluedMatUnit_mul_tail_bd (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (r₁ r₂ : Fin R) (i₁ j₁ : Fin (d r₁)) (i₂ j₂ : Fin (d r₂)) (m l : ℕ)
    (k K₂ K₁ : ℕ)
    (hK₂ : ∀ m' < m + 1 + k,
      ∫ x in F \ ⋃ a ∈ Finset.range K₂,
        disj9Set sk F σ n r₂.val i₂.val j₂.val (m + 1 + k) k a,
        (1 + (fiberKernel sk x m' m').re) ∂skMeasure sk < (k + 1 : ℝ)⁻¹)
    (hK₁ : ∀ m' < l + 1 + k,
      ∫ x in F \ ⋃ b ∈ Finset.range K₁,
        disj9Set sk F σ n r₁.val j₁.val i₁.val (l + 1 + k) k b,
        (1 + (fiberKernel sk x m' m').re) ∂skMeasure sk < (k + 1 : ℝ)⁻¹)
    (hk_ml : max m l ≤ k) {ε : ℝ} (hinv : (k + 1 : ℝ)⁻¹ < ε / 8)
    {target : CantorSpace → ℂ}
    (htarg : target = fun x ↦
      if r₁.val = r₂.val ∧ j₁.val = i₂.val then matEntry (σ x) n r₁.val i₁.val j₂.val m l else 0)
    (hint_t : IntegrableOn target F (skMeasure sk)) :
    ‖∫ x in F \ ⋃ p ∈ (Finset.range K₂).product (Finset.range K₁),
        disj9Set sk F σ n r₂.val i₂.val j₂.val (m + 1 + k) k p.1 ∩
          disj9Set sk F σ n r₁.val j₁.val i₁.val (l + 1 + k) k p.2,
        target x ∂skMeasure sk‖ < ε / 2 := by
  let D₂ := fun a ↦ disj9Set sk F σ n r₂.val i₂.val j₂.val (m + 1 + k) k a
  let D₁ := fun b ↦ disj9Set sk F σ n r₁.val j₁.val i₁.val (l + 1 + k) k b
  let hD₂ := fun a ↦ measurableSet_disj9Set sk hF hσ n r₂.val i₂.val j₂.val (m + 1 + k) k a
  let hD₁ := fun b ↦ measurableSet_disj9Set sk hF hσ n r₁.val j₁.val i₁.val (l + 1 + k) k b
  let G₂ := ⋃ a ∈ Finset.range K₂, D₂ a
  let G₁ := ⋃ b ∈ Finset.range K₁, D₁ b
  have hG₂ : MeasurableSet G₂ :=
    MeasurableSet.biUnion (Finset.range K₂).countable_toSet fun a _ ↦ hD₂ a
  have hG₁ : MeasurableSet G₁ :=
    MeasurableSet.biUnion (Finset.range K₁).countable_toSet fun b _ ↦ hD₁ b
  let BU := ⋃ p ∈ (Finset.range K₂).product (Finset.range K₁), D₂ p.1 ∩ D₁ p.2
  have hBU_meas : MeasurableSet BU :=
    MeasurableSet.biUnion ((Finset.range K₂).product (Finset.range K₁)).countable_toSet
      fun p _ ↦ (hD₂ p.1).inter (hD₁ p.2)
  have hBU_eq : BU = G₂ ∩ G₁ := by
    ext x
    dsimp only [BU, G₂, G₁]
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.product_eq_sprod,
      Finset.mem_product]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨⟨p.1, hp.1, h.1⟩, ⟨p.2, hp.2, h.2⟩⟩,
      fun ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, hxa, hxb⟩⟩
  have hdiff_sub : F \ BU ⊆ (F \ G₂) ∪ (F \ G₁) := by
    rw [hBU_eq]; intro x hx; by_cases hx₂ : x ∈ G₂
    · exact Or.inr ⟨hx.1, fun hx₁ ↦ hx.2 ⟨hx₂, hx₁⟩⟩
    · exact Or.inl ⟨hx.1, hx₂⟩
  have hre_m : Integrable (fun x ↦ (fiberKernel sk x m m).re) (skMeasure sk) := by
    have h0 := (integrable_gramForm_fiberKernel sk
      (Finsupp.single m 1) (Finsupp.single m 1)).re
    simpa [gramForm_single] using h0
  have hre_l : Integrable (fun x ↦ (fiberKernel sk x l l).re) (skMeasure sk) := by
    have h0 := (integrable_gramForm_fiberKernel sk
      (Finsupp.single l 1) (Finsupp.single l 1)).re
    simpa [gramForm_single] using h0
  let g : CantorSpace → ℝ := fun x ↦
    (1 + (fiberKernel sk x m m).re) + (1 + (fiberKernel sk x l l).re)
  have hint_m : Integrable (fun x ↦ 1 + (fiberKernel sk x m m).re) (skMeasure sk) := by
    have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    exact (integrable_const (1 : ℝ)).add hre_m
  have hint_l : Integrable (fun x ↦ 1 + (fiberKernel sk x l l).re) (skMeasure sk) := by
    have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    exact (integrable_const (1 : ℝ)).add hre_l
  have hg_int : Integrable g (skMeasure sk) := hint_m.add hint_l
  have hpt : ∀ᵐ x ∂(skMeasure sk).restrict (F \ BU), ‖target x‖ ≤ g x := by
    refine (ae_restrict_iff' (hF.diff hBU_meas)).mpr ?_
    filter_upwards [ae_goodFiber sk] with x hgood hxF
    have hm0 := hgood.psd (Finsupp.single m 1)
    have hl0 := hgood.psd (Finsupp.single l 1)
    simp only [gramForm_single] at hm0 hl0
    rw [htarg]
    dsimp only [g]
    split_ifs with h
    · have h4 := (hσ_mem x hxF.1).2.2.2.1 n r₁.val i₁.val j₂.val
        (Finsupp.single m (1, 0)) (Finsupp.single l (1, 0))
      have hrm :
          ratToComplexFinsupp (Finsupp.single m (1, 0)) = Finsupp.single m (1 : ℂ) :=
        ratToComplexFinsupp_single_one_zero m
      have hrl :
          ratToComplexFinsupp (Finsupp.single l (1, 0)) = Finsupp.single l (1 : ℂ) :=
        ratToComplexFinsupp_single_one_zero l
      rw [hrm, hrl, gramForm_single, gramForm_single, gramForm_single] at h4
      have hsq : ‖matEntry (σ x) n r₁.val i₁.val j₂.val m l‖ ^ 2 ≤
          ((fiberKernel sk x m m).re + (fiberKernel sk x l l).re) ^ 2 := by nlinarith
      have hle := le_of_sq_le_sq hsq (by linarith)
      linarith
    · rw [norm_zero]; linarith
  have hg_nn : ∀ᵐ x ∂skMeasure sk, 0 ≤ g x := by
    filter_upwards [ae_goodFiber sk] with x hgood
    have hm0 := hgood.psd (Finsupp.single m 1)
    have hl0 := hgood.psd (Finsupp.single l 1)
    simp only [gramForm_single] at hm0 hl0
    dsimp only [g]; linarith
  have hsplit_union :
      (F \ G₂) ∪ (F \ G₁) = (F \ G₂) ∪ ((F \ G₁) \ (F \ G₂)) :=
    (Set.union_sdiff_self).symm
  have hG2_bd : ∫ x in F \ G₂, g x ∂skMeasure sk < 2 * (k + 1 : ℝ)⁻¹ := by
    rw [show ∫ x in F \ G₂, g x ∂skMeasure sk =
        (∫ x in F \ G₂, (1 + (fiberKernel sk x m m).re) ∂skMeasure sk) +
          ∫ x in F \ G₂, (1 + (fiberKernel sk x l l).re) ∂skMeasure sk from
        integral_add hint_m.integrableOn hint_l.integrableOn]
    have hm_bd := hK₂ m (by omega)
    have hl_bd := hK₂ l (by omega)
    linarith
  have hG1_bd : ∫ x in F \ G₁, g x ∂skMeasure sk < 2 * (k + 1 : ℝ)⁻¹ := by
    rw [show ∫ x in F \ G₁, g x ∂skMeasure sk =
        (∫ x in F \ G₁, (1 + (fiberKernel sk x m m).re) ∂skMeasure sk) +
          ∫ x in F \ G₁, (1 + (fiberKernel sk x l l).re) ∂skMeasure sk from
        integral_add hint_m.integrableOn hint_l.integrableOn]
    have hm_bd := hK₁ m (by omega)
    have hl_bd := hK₁ l (by omega)
    linarith
  calc ‖∫ x in F \ BU, target x ∂skMeasure sk‖
      ≤ ∫ x in F \ BU, ‖target x‖ ∂skMeasure sk := norm_integral_le_integral_norm _
    _ ≤ ∫ x in F \ BU, g x ∂skMeasure sk :=
        integral_mono_ae (hint_t.mono_set Set.sdiff_subset).norm hg_int.integrableOn hpt
    _ ≤ ∫ x in (F \ G₂) ∪ (F \ G₁), g x ∂skMeasure sk :=
        setIntegral_mono_set hg_int.integrableOn
          (ae_restrict_of_ae hg_nn) hdiff_sub.eventuallySubset
    _ = (∫ x in F \ G₂, g x ∂skMeasure sk) +
          ∫ x in (F \ G₁) \ (F \ G₂), g x ∂skMeasure sk := by
        rw [hsplit_union]
        exact setIntegral_union disjoint_sdiff_self_right
          ((hF.diff hG₁).diff (hF.diff hG₂))
          hg_int.integrableOn hg_int.integrableOn
    _ ≤ (∫ x in F \ G₂, g x ∂skMeasure sk) + ∫ x in F \ G₁, g x ∂skMeasure sk :=
        add_le_add le_rfl (setIntegral_mono_set hg_int.integrableOn
          (ae_restrict_of_ae hg_nn) Set.sdiff_subset.eventuallySubset)
    _ < 2 * (k + 1 : ℝ)⁻¹ + 2 * (k + 1 : ℝ)⁻¹ := add_lt_add hG2_bd hG1_bd
    _ < 4 * (ε / 8) := by linarith
    _ = ε / 2 := by ring

lemma gluedMatUnit_mul (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ F, IsFiberAFDTowerMatrix sk x (σ x))
    {n R : ℕ} {d : Fin R → ℕ}
    (hR : ∀ x ∈ F, σ x 0 (codeR n) = (R : ℂ))
    (hd : ∀ x ∈ F, ∀ r : Fin R, σ x 0 (codeD n r) = (d r : ℂ))
    (r₁ r₂ : Fin R) (i₁ j₁ : Fin (d r₁)) (i₂ j₂ : Fin (d r₂)) :
    gluedMatUnit sk hF hσ hσ_mem n r₁.val i₁.val j₁.val *
        gluedMatUnit sk hF hσ hσ_mem n r₂.val i₂.val j₂.val =
      if r₁.val = r₂.val ∧ j₁.val = i₂.val then
        gluedMatUnit sk hF hσ hσ_mem n r₁.val i₁.val j₂.val
      else 0 := by
  let U₁ := gluedMatUnit sk hF hσ hσ_mem n r₁.val i₁.val j₁.val
  let U₁s := gluedMatUnit sk hF hσ hσ_mem n r₁.val j₁.val i₁.val
  let U₂ := gluedMatUnit sk hF hσ hσ_mem n r₂.val i₂.val j₂.val
  let U := if r₁.val = r₂.val ∧ j₁.val = i₂.val then
    gluedMatUnit sk hF hσ hσ_mem n r₁.val i₁.val j₂.val else 0
  refine ext_of_forall_inner_v0 sk fun m l ↦ ?_
  have hlhs :
      ⟪(U₁ * U₂) (sk.v₀ m), sk.v₀ l⟫_ℂ =
        ⟪U₂ (sk.v₀ m), U₁s (sk.v₀ l)⟫_ℂ := by
    rw [mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    rw [gluedMatUnit_star]
  rw [hlhs]
  obtain ⟨K₂, hK₂, hu₂⟩ :=
    gluedMatUnit_norm_approx_v0 sk hF hσ hσ_mem hR hd r₂ i₂ j₂ m
  obtain ⟨K₁, hK₁, hu₁⟩ :=
    gluedMatUnit_norm_approx_v0 sk hF hσ hσ_mem hR hd r₁ j₁ i₁ l
  let D₂ := fun k a ↦ disj9Set sk F σ n r₂.val i₂.val j₂.val (m + 1 + k) k a
  let hD₂ := fun k a ↦ measurableSet_disj9Set sk hF hσ n r₂.val i₂.val j₂.val (m + 1 + k) k a
  let D₁ := fun k b ↦ disj9Set sk F σ n r₁.val j₁.val i₁.val (l + 1 + k) k b
  let hD₁ := fun k b ↦ measurableSet_disj9Set sk hF hσ n r₁.val j₁.val i₁.val (l + 1 + k) k b
  let u₂ : ℕ → H := fun k ↦
    ∑ a ∈ Finset.range (K₂ k), cantorProj sk (hD₂ k a) (sk.a₀ a (sk.v₀ m))
  let u₁ : ℕ → H := fun k ↦
    ∑ b ∈ Finset.range (K₁ k), cantorProj sk (hD₁ k b) (sk.a₀ b (sk.v₀ l))
  have hL : Tendsto (fun k ↦ ⟪u₂ k, u₁ k⟫_ℂ) atTop
      (𝓝 ⟪U₂ (sk.v₀ m), U₁s (sk.v₀ l)⟫_ℂ) :=
    hu₂.inner hu₁
  let target : CantorSpace → ℂ := fun x ↦
    if r₁.val = r₂.val ∧ j₁.val = i₂.val then matEntry (σ x) n r₁.val i₁.val j₂.val m l else 0
  have hU_in : ⟪U (sk.v₀ m), sk.v₀ l⟫_ℂ = ∫ x in F, target x ∂skMeasure sk := by
    dsimp only [U, target]
    split_ifs with h
    · exact inner_gluedMatUnit_v0 sk hF hσ hσ_mem n r₁.val i₁.val j₂.val m l
    · rw [zero_apply, inner_zero_left, integral_zero]
  have hint_t : IntegrableOn target F (skMeasure sk) := by
    dsimp only [target]
    split_ifs with h
    · have h0 := integrableOn_gramForm_mat sk hF
        (measurable_matEntry_sigma hσ n r₁.val i₁.val j₂.val)
        (fun x hx _ f g ↦ (hσ_mem x hx).2.2.2.1 n r₁.val i₁.val j₂.val f g)
        (Finsupp.single m 1) (Finsupp.single l 1)
      simpa [gramForm_single] using h0
    · exact integrableOn_zero
  have hR' : Tendsto (fun k ↦ ⟪u₂ k, u₁ k⟫_ℂ) atTop
      (𝓝 ⟪U (sk.v₀ m), sk.v₀ l⟫_ℂ) := by
    rw [hU_in, Metric.tendsto_atTop]
    intro ε hε
    let hrt_m := (integrable_gramForm_fiberKernel sk
      (Finsupp.single m 1) (Finsupp.single m 1)).re
    let hrt_l := (integrable_gramForm_fiberKernel sk
      (Finsupp.single l 1) (Finsupp.single l 1)).re
    have hre_m : Integrable (fun x ↦ (fiberKernel sk x m m).re) (skMeasure sk) := by
      simpa [gramForm_single] using hrt_m
    have hre_l : Integrable (fun x ↦ (fiberKernel sk x l l).re) (skMeasure sk) := by
      simpa [gramForm_single] using hrt_l
    let C : ℝ :=
      ∫ x, (3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) ∂skMeasure sk + 1
    have hC_int : Integrable
        (fun x ↦ 3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) (skMeasure sk) := by
      have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
      exact ((integrable_const (3 : ℝ)).add hre_m).add hre_l
    have hC_pos : 0 < C := by
      have hnn : ∀ᵐ x ∂skMeasure sk,
          0 ≤ 3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re := by
        filter_upwards [ae_goodFiber sk] with x hgood
        have hm0 := hgood.psd (Finsupp.single m 1)
        have hl0 := hgood.psd (Finsupp.single l 1)
        simp only [gramForm_single] at hm0 hl0
        linarith
      have hi_nn : 0 ≤
          ∫ x, (3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) ∂skMeasure sk :=
        integral_nonneg_of_ae hnn
      dsimp only [C]; linarith
    obtain ⟨K0, hK0⟩ :=
      exists_nat_one_div_lt (show (0 : ℝ) < (ε / (2 * C)) ^ 2 by positivity)
    obtain ⟨K1, hK1_lt⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 8 by positivity)
    refine ⟨max (max m l) (max (K0 + 1) (K1 + 1)), fun k hk ↦ ?_⟩
    let S := (Finset.range (K₂ k)).product (Finset.range (K₁ k))
    let B := fun p : ℕ × ℕ ↦ D₂ k p.1 ∩ D₁ k p.2
    have hB : ∀ p, MeasurableSet (B p) := fun p ↦ (hD₂ k p.1).inter (hD₁ k p.2)
    have hdisj₂ := disj9Set_pairwiseDisjoint sk F σ n r₂.val i₂.val j₂.val (m + 1 + k) k
    have hdisj₁ := disj9Set_pairwiseDisjoint sk F σ n r₁.val j₁.val i₁.val (l + 1 + k) k
    have hB_disj : (S : Set (ℕ × ℕ)).Pairwise fun p q ↦ Disjoint (B p) (B q) := by
      intro p _ q _ hpq
      by_cases h1 : p.1 = q.1
      · exact (hdisj₁ (fun h2 ↦ hpq (Prod.ext h1 h2))).mono
          Set.inter_subset_right Set.inter_subset_right
      · exact (hdisj₂ h1).mono Set.inter_subset_left Set.inter_subset_left
    have hB_sub : ∀ p, B p ⊆ F := fun p x hx ↦ hx.1.1.1
    have hu_eq : ⟪u₂ k, u₁ k⟫_ℂ = ∑ p ∈ S,
        ∫ x in B p, fiberKernel sk x (sk.actIdx p.1 m) (sk.actIdx p.2 l) ∂skMeasure sk := by
      dsimp only [u₂, u₁, S]
      rw [Finset.product_eq_sprod, Finset.sum_product, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        cantorProj_star sk (hD₁ k b)]
      change ⟪(cantorProj sk (hD₁ k b) * cantorProj sk (hD₂ k a)) (sk.a₀ a (sk.v₀ m)),
          sk.a₀ b (sk.v₀ l)⟫_ℂ = _
      rw [cantorProj_mul sk (hD₁ k b) (hD₂ k a),
        cantorProj_congr sk ((hD₁ k b).inter (hD₂ k a)) (hB (a, b)) (Set.inter_comm _ _),
        ← sk.hactIdx, ← sk.hactIdx, inner_cantorProj_eq sk (hB (a, b))]
      have hae := fiberDensity_skSpanVec sk
        (Finsupp.single (sk.actIdx a m) 1) (Finsupp.single (sk.actIdx b l) 1)
      simp only [skSpanVec_single, gramForm_single] at hae
      exact setIntegral_congr_ae (hB (a, b)) (hae.mono fun _ hx _ ↦ hx)
    have hterm_bd : ∀ p ∈ S,
        ‖(∫ x in B p, fiberKernel sk x (sk.actIdx p.1 m) (sk.actIdx p.2 l) ∂skMeasure sk) -
            (∫ x in B p, target x ∂skMeasure sk)‖ ≤
          ∫ x in B p, Real.sqrt (k + 1 : ℝ)⁻¹ * (3 + (fiberKernel sk x m m).re +
            (fiberKernel sk x l l).re) ∂skMeasure sk := fun p _ ↦ by
      have hk_int : IntegrableOn
          (fun x ↦ fiberKernel sk x (sk.actIdx p.1 m) (sk.actIdx p.2 l))
          (B p) (skMeasure sk) := by
        have h0 := integrable_gramForm_fiberKernel sk
          (Finsupp.single (sk.actIdx p.1 m) 1) (Finsupp.single (sk.actIdx p.2 l) 1)
        simpa [gramForm_single] using h0.integrableOn
      have hdiff_int : IntegrableOn
          (fun x ↦ fiberKernel sk x (sk.actIdx p.1 m) (sk.actIdx p.2 l) - target x)
          (B p) (skMeasure sk) :=
        hk_int.sub (hint_t.mono_set (hB_sub p))
      rw [← integral_sub hk_int (hint_t.mono_set (hB_sub p))]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hdiff_int.norm (hC_int.const_mul _).integrableOn ?_)
      refine (ae_restrict_iff' (hB p)).mpr ?_
      filter_upwards [ae_goodFiber sk] with x hgood hxB
      have hxF : x ∈ F := hB_sub p hxB
      let vm := fiberSpanVec sk x (Finsupp.single m 1)
      let vl := fiberSpanVec sk x (Finsupp.single l 1)
      let e₁ := fiberMatOp hgood ((hσ_mem x hxF).2.2.2.1 n r₁.val i₁.val j₁.val)
      let e₁s := fiberMatOp hgood ((hσ_mem x hxF).2.2.2.1 n r₁.val j₁.val i₁.val)
      let e₂ := fiberMatOp hgood ((hσ_mem x hxF).2.2.2.1 n r₂.val i₂.val j₂.val)
      have he_star : star e₁ = e₁s :=
        fiberTowerMatOp_star hgood (hσ_mem x hxF) n r₁.val i₁.val j₁.val
      have he_mul : e₁ * e₂ = if r₁.val = r₂.val ∧ j₁.val = i₂.val then
          fiberMatOp hgood ((hσ_mem x hxF).2.2.2.1 n r₁.val i₁.val j₂.val) else 0 :=
        fiberTowerMatOp_mul hgood (hσ_mem x hxF)
          (hR x hxF) (hd x hxF) r₁ r₂ i₁ j₁ i₂ j₂
      have ht_eq : target x = ⟪e₂ vm, e₁s vl⟫_ℂ := by
        have h1 : ⟪e₂ vm, e₁s vl⟫_ℂ = ⟪(e₁ * e₂) vm, vl⟫_ℂ := by
          calc ⟪e₂ vm, e₁s vl⟫_ℂ
              = ⟪e₂ vm, (star e₁) vl⟫_ℂ := by rw [he_star]
            _ = ⟪e₁ (e₂ vm), vl⟫_ℂ := by
                rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
            _ = ⟪(e₁ * e₂) vm, vl⟫_ℂ := rfl
        rw [h1, he_mul]
        dsimp only [target, vm, vl]
        split_ifs with h
        · exact (inner_fiberMatOp_single
            hgood ((hσ_mem x hxF).2.2.2.1 n r₁.val i₁.val j₂.val) m l).symm
        · rw [zero_apply, inner_zero_left]
      have hk_eq : fiberKernel sk x (sk.actIdx p.1 m) (sk.actIdx p.2 l) =
          ⟪fiberOp sk x hgood p.1 vm, fiberOp sk x hgood p.2 vl⟫_ℂ := by
        dsimp only [vm, vl]
        rw [fiberOp_apply_single hgood p.1 m, fiberOp_apply_single hgood p.2 l,
          inner_fiberSpanVec_eq_kernel hgood]
      have h9₂ : ‖fiberOp sk x hgood p.1 vm - e₂ vm‖ ≤ Real.sqrt (k + 1 : ℝ)⁻¹ := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [cond9_fiber_dist_sq hgood (hσ_mem x hxF) (hR x hxF) (hd x hxF) r₂ i₂ j₂ p.1 m]
        exact (hxB.1.1.2.2 m (by omega)).le
      have h9₁ : ‖fiberOp sk x hgood p.2 vl - e₁s vl‖ ≤ Real.sqrt (k + 1 : ℝ)⁻¹ := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [cond9_fiber_dist_sq hgood (hσ_mem x hxF) (hR x hxF) (hd x hxF) r₁ j₁ i₁ p.2 l]
        exact (hxB.2.1.2.2 l (by omega)).le
      have hvl_sq : ‖vl‖ ^ 2 = (fiberKernel sk x l l).re := by
        rw [show ‖vl‖ = ‖fiberSpanMap sk x (Finsupp.single l 1)‖ from rfl,
          norm_sq_fiberSpanMap hgood (Finsupp.single l 1), gramForm_single]
      have hvm_sq : ‖vm‖ ^ 2 = (fiberKernel sk x m m).re := by
        rw [show ‖vm‖ = ‖fiberSpanMap sk x (Finsupp.single m 1)‖ from rfl,
          norm_sq_fiberSpanMap hgood (Finsupp.single m 1), gramForm_single]
      have hvl_le : ‖vl‖ ≤ 1 + (fiberKernel sk x l l).re := by
        nlinarith [sq_nonneg (‖vl‖ - 1), hvl_sq]
      have hvm_le : ‖vm‖ ≤ 1 + (fiberKernel sk x m m).re := by
        nlinarith [sq_nonneg (‖vm‖ - 1), hvm_sq]
      have he₂_le : ‖e₂ vm‖ ≤ ‖vm‖ := by
        calc ‖e₂ vm‖ ≤ ‖e₂‖ * ‖vm‖ := e₂.le_opNorm vm
          _ ≤ 1 * ‖vm‖ := mul_le_mul_of_nonneg_right
              (norm_fiberMatOp_le hgood ((hσ_mem x hxF).2.2.2.1 n r₂.val i₂.val j₂.val))
              (norm_nonneg _)
          _ = ‖vm‖ := one_mul _
      have hfb_le : ‖fiberOp sk x hgood p.2 vl‖ ≤ ‖vl‖ + 1 := by
        have hle1 : ‖e₁s vl‖ ≤ ‖vl‖ := by
          calc ‖e₁s vl‖ ≤ ‖e₁s‖ * ‖vl‖ := e₁s.le_opNorm vl
            _ ≤ 1 * ‖vl‖ := mul_le_mul_of_nonneg_right
                (norm_fiberMatOp_le hgood ((hσ_mem x hxF).2.2.2.1 n r₁.val j₁.val i₁.val))
                (norm_nonneg _)
            _ = ‖vl‖ := one_mul _
        have hrt1 : Real.sqrt (k + 1 : ℝ)⁻¹ ≤ 1 := by
          refine Real.sqrt_le_one.mpr ?_
          exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 1))
        calc ‖fiberOp sk x hgood p.2 vl‖
            ≤ ‖fiberOp sk x hgood p.2 vl - e₁s vl‖ + ‖e₁s vl‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ 1 + ‖vl‖ := add_le_add (h9₁.trans hrt1) hle1
          _ = ‖vl‖ + 1 := add_comm _ _
      rw [hk_eq, ht_eq]
      have hspl :
          ⟪fiberOp sk x hgood p.1 vm, fiberOp sk x hgood p.2 vl⟫_ℂ -
            ⟪e₂ vm, e₁s vl⟫_ℂ =
          ⟪fiberOp sk x hgood p.1 vm - e₂ vm, fiberOp sk x hgood p.2 vl⟫_ℂ +
            ⟪e₂ vm, fiberOp sk x hgood p.2 vl - e₁s vl⟫_ℂ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hspl]
      calc ‖⟪fiberOp sk x hgood p.1 vm - e₂ vm, fiberOp sk x hgood p.2 vl⟫_ℂ +
              ⟪e₂ vm, fiberOp sk x hgood p.2 vl - e₁s vl⟫_ℂ‖
          ≤ ‖⟪fiberOp sk x hgood p.1 vm - e₂ vm, fiberOp sk x hgood p.2 vl⟫_ℂ‖ +
              ‖⟪e₂ vm, fiberOp sk x hgood p.2 vl - e₁s vl⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖fiberOp sk x hgood p.1 vm - e₂ vm‖ * ‖fiberOp sk x hgood p.2 vl‖ +
              ‖e₂ vm‖ * ‖fiberOp sk x hgood p.2 vl - e₁s vl‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ Real.sqrt (k + 1 : ℝ)⁻¹ * (‖vl‖ + 1) +
              ‖vm‖ * Real.sqrt (k + 1 : ℝ)⁻¹ := by gcongr
        _ = Real.sqrt (k + 1 : ℝ)⁻¹ * (‖vl‖ + ‖vm‖ + 1) := by ring
        _ ≤ Real.sqrt (k + 1 : ℝ)⁻¹ *
              (3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    let BU := ⋃ p ∈ S, B p
    have hBU_meas : MeasurableSet BU := MeasurableSet.biUnion S.countable_toSet fun p _ ↦ hB p
    have hBU_sub : BU ⊆ F := Set.iUnion₂_subset fun p _ ↦ hB_sub p
    have hsum_t : ∑ p ∈ S, ∫ x in B p, target x ∂skMeasure sk =
        ∫ x in BU, target x ∂skMeasure sk := by
      symm
      exact integral_biUnion_finset S (fun p _ ↦ hB p) hB_disj
        fun p _ ↦ hint_t.mono_set (hB_sub p)
    have hF_split : ∫ x in F, target x ∂skMeasure sk =
        (∫ x in BU, target x ∂skMeasure sk) + ∫ x in F \ BU, target x ∂skMeasure sk := by
      conv_lhs => rw [← Set.union_sdiff_cancel hBU_sub]
      exact setIntegral_union disjoint_sdiff_self_right (hF.diff hBU_meas)
        (hint_t.mono_set hBU_sub) (hint_t.mono_set Set.sdiff_subset)
    have h1_bd :
        ‖⟪u₂ k, u₁ k⟫_ℂ - ∫ x in BU, target x ∂skMeasure sk‖ < ε / 2 := by
      have hbd1 : ‖⟪u₂ k, u₁ k⟫_ℂ - ∫ x in BU, target x ∂skMeasure sk‖ ≤
          Real.sqrt (k + 1 : ℝ)⁻¹ *
            ∫ x, (3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) ∂skMeasure sk := by
        rw [hu_eq, ← hsum_t, ← Finset.sum_sub_distrib]
        calc ‖∑ p ∈ S,
                ((∫ x in B p, fiberKernel sk x (sk.actIdx p.1 m)
                  (sk.actIdx p.2 l) ∂skMeasure sk) -
                  ∫ x in B p, target x ∂skMeasure sk)‖
            ≤ ∑ p ∈ S,
                ‖(∫ x in B p, fiberKernel sk x (sk.actIdx p.1 m)
                  (sk.actIdx p.2 l) ∂skMeasure sk) -
                  ∫ x in B p, target x ∂skMeasure sk‖ := norm_sum_le _ _
          _ ≤ ∑ p ∈ S, ∫ x in B p, Real.sqrt (k + 1 : ℝ)⁻¹ *
                (3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) ∂skMeasure sk :=
              Finset.sum_le_sum hterm_bd
          _ = ∫ x in BU, Real.sqrt (k + 1 : ℝ)⁻¹ *
                (3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) ∂skMeasure sk := by
              symm
              exact integral_biUnion_finset S (fun p _ ↦ hB p) hB_disj
                fun _ _ ↦ (hC_int.const_mul _).integrableOn
          _ ≤ ∫ x, Real.sqrt (k + 1 : ℝ)⁻¹ *
                (3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) ∂skMeasure sk := by
              refine setIntegral_le_integral (hC_int.const_mul _) ?_
              filter_upwards [ae_goodFiber sk] with x hgood
              have hm0 := hgood.psd (Finsupp.single m 1)
              have hl0 := hgood.psd (Finsupp.single l 1)
              simp only [gramForm_single] at hm0 hl0
              exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
          _ = Real.sqrt (k + 1 : ℝ)⁻¹ *
                ∫ x, (3 + (fiberKernel sk x m m).re +
                  (fiberKernel sk x l l).re) ∂skMeasure sk :=
              integral_const_mul _ _
      have hk0 : K0 + 1 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
      have hrt : Real.sqrt (k + 1 : ℝ)⁻¹ < ε / (2 * C) := by
        refine (Real.sqrt_lt' (by positivity)).mpr ?_
        calc (k + 1 : ℝ)⁻¹ ≤ (K0 + 1 : ℝ)⁻¹ := by
              gcongr; exact_mod_cast (by omega : K0 ≤ k)
          _ < (ε / (2 * C)) ^ 2 := by simpa [one_div] using hK0
      have hleC : ∫ x,
          (3 + (fiberKernel sk x m m).re + (fiberKernel sk x l l).re) ∂skMeasure sk ≤ C := by
        dsimp only [C]; linarith
      calc ‖⟪u₂ k, u₁ k⟫_ℂ - ∫ x in BU, target x ∂skMeasure sk‖
          ≤ Real.sqrt (k + 1 : ℝ)⁻¹ * ∫ x, (3 + (fiberKernel sk x m m).re +
              (fiberKernel sk x l l).re) ∂skMeasure sk := hbd1
        _ ≤ Real.sqrt (k + 1 : ℝ)⁻¹ * C :=
            mul_le_mul_of_nonneg_left hleC (Real.sqrt_nonneg _)
        _ < (ε / (2 * C)) * C := mul_lt_mul_of_pos_right hrt hC_pos
        _ = ε / 2 := by field_simp [hC_pos.ne']
    have h2_bd : ‖∫ x in F \ BU, target x ∂skMeasure sk‖ < ε / 2 := by
      have hk1 : K1 + 1 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
      have hk_ml : max m l ≤ k := (le_max_left _ _).trans hk
      have hinv : (k + 1 : ℝ)⁻¹ < ε / 8 := by
        calc (k + 1 : ℝ)⁻¹ ≤ (K1 + 1 : ℝ)⁻¹ := by
              gcongr; exact_mod_cast (by omega : K1 ≤ k)
          _ < ε / 8 := by simpa [one_div] using hK1_lt
      exact gluedMatUnit_mul_tail_bd sk hF hσ hσ_mem r₁ r₂ i₁ j₁ i₂ j₂
        m l k (K₂ k) (K₁ k) (hK₂ k) (hK₁ k) hk_ml hinv rfl hint_t
    rw [dist_eq_norm, hF_split]
    calc ‖⟪u₂ k, u₁ k⟫_ℂ - ((∫ x in BU, target x ∂skMeasure sk) +
            ∫ x in F \ BU, target x ∂skMeasure sk)‖
        = ‖(⟪u₂ k, u₁ k⟫_ℂ - ∫ x in BU, target x ∂skMeasure sk) -
            ∫ x in F \ BU, target x ∂skMeasure sk‖ := by ring_nf
      _ ≤ ‖⟪u₂ k, u₁ k⟫_ℂ - ∫ x in BU, target x ∂skMeasure sk‖ +
            ‖∫ x in F \ BU, target x ∂skMeasure sk‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_bd h2_bd
      _ = ε := by ring
  exact tendsto_nhds_unique hL hR'

end GluedMatUnitTowerOps

end VonNeumannAlgebra
