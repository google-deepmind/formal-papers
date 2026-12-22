module

public import PaperLib.Analysis.EllipticPDE.DirichletBoundary

import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Gluing

/-!
# Global Calderón–Zygmund `W^{2,p}` Regularity Bootstrap on Bounded `C^{1,1}` Domains

This module combines the local interior bootstrap from `DirichletLocal` with a `C^{1,1}`-flattened
half-space boundary bootstrap, finite-cover `W^{2,s}` gluing, a division-free smooth partition of
unity for `W^{1,s}_0(Ω)`, and reciprocal-exponent iteration to prove:

* `TauCeti.PDE.DirichletW2p.exists_wkp2_bootstrap`: for any `1 < p < ∞` and `1 < Q < ∞`, if
  `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies `strongNonDivergenceOp a b c u = f` a.e. on a bounded
  `C^{1,1}` domain `Ω ⊆ ℝⁿ` with `f ∈ L^Q(Ω)`, then `u` admits a `W^{2,Q}(Ω) ∩ W^{1,Q}_0(Ω)`
  representative with the same almost-everywhere value.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace
open scoped ENNReal NNReal Real RealInnerProductSpace Gradient ContDiff

namespace TauCeti.PDE.DirichletW2p

/-! ### Global one-step gluing and iterated bootstrap -/

section GlobalBootstrap

private lemma exists_wkp2_bootstrap_step {n : ℕ} (hn : 0 < n) {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (s : ℝ≥0∞))]
    (hp : 1 < (p : ℝ≥0∞)) (hs : 1 < (s : ℝ≥0∞))
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_s : MemLp f (s : ℝ≥0∞) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (p : ℝ≥0∞) 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega (p : ℝ≥0∞))
    (hPDE : strongNonDivergenceOp a b c u =ᵐ[volume.restrict (Omega : Set _)] f) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (s : ℝ≥0∞) 2,
      Wkp.firstOrder 1 v ∈ w1p0Submodule volume Omega (s : ℝ≥0∞) ∧
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
        Wkp.value 2 u := by
  have hcl_cpt : IsCompact (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isCompact_closure
  have hloc : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ∃ W : Opens (EuclideanSpace ℝ (Fin n)), x ∈ (W : Set _) ∧
        (∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (Omega ⊓ W) (s : ℝ≥0∞) 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict ((Omega ⊓ W : Opens _) : Set _)] Wkp.value 2 u) ∧
        (W ≤ Omega ∨
          ∃ g : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (s : ℝ≥0∞),
            g ∈ w1p0Submodule volume Omega (s : ℝ≥0∞) ∧
            (W1p.value g : EuclideanSpace ℝ (Fin n) → ℝ)
              =ᵐ[volume.restrict ((Omega ⊓ W : Opens _) : Set _)] Wkp.value 2 u) := by
    intro x hx
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · obtain ⟨W, hxW, hWΩ, w, hw⟩ := exists_interior_bootstrap_step hp hs hps hgap
        ha_cont ha_ell hb hbβ hc hcγ hf_s u hPDE hxΩ
      refine ⟨W, hxW, ⟨Wkp.restrictL (inf_le_right : Omega ⊓ W ≤ W) 2 w, ?_⟩, Or.inl hWΩ⟩
      exact (Wkp.value_restrictL_ae (inf_le_right : Omega ⊓ W ≤ W) 2 w).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_right) hw)
    · have hxfr : x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
      obtain ⟨ch⟩ := exists_c11Chart hn hΩ hxfr
      obtain ⟨W, hxW, -, hw, hg⟩ := exists_boundary_bootstrap_step hp hs hps hgap hxfr ch
        ha_cont ha_ell hb hbβ hc hcγ hf_s u hu0 hPDE
      exact ⟨W, hxW, hw, Or.inr hg⟩
  choose W hxW hw hzero using fun x : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ↦
    hloc x.val x.property
  obtain ⟨t, ht⟩ := hcl_cpt.elim_finite_subcover
    (fun x : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ↦
      (W x : Set (EuclideanSpace ℝ (Fin n))))
    (fun x ↦ (W x).isOpen) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  let eFin := t.equivFin
  let m := t.card
  let U : Fin m → Opens (EuclideanSpace ℝ (Fin n)) := fun i ↦ W (eFin.symm i).val
  have hcov_cl : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i, (U i : Set _) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨eFin ⟨y, hy⟩, by simpa [U] using hxy⟩
  have hcov_Ω : Omega ≤ ⨆ i : Fin m, (Omega ⊓ U i) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov_cl (subset_closure hx))
    exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
  choose wloc hwloc using fun i : Fin m ↦ hw (eFin.symm i).val
  obtain ⟨v, hv_val, -⟩ := Wkp.exists_glue (mu := volume) (Omega := Omega)
    (V := fun i : Fin m ↦ Omega ⊓ U i) (fun _ ↦ inf_le_left) hcov_Ω 2 wloc hwloc
  obtain ⟨ψ, hψ_cd, hψ_cpt, hψ_supp, hψ_sum⟩ :=
    exists_smooth_partition_of_compact hcl_cpt hcov_cl
  choose M hM hψM hgψM using fun i : Fin m ↦
    ((hψ_cd i).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hψ_cpt i)
  have hsplit : Wkp.firstOrder 1 v =
      ∑ i : Fin m, W1p.contDiffSMul (ψ i) (hψ_cd i) (hM i) (fun x _ ↦ hψM i x)
        (fun x _ ↦ hgψM i x) (Wkp.firstOrder 1 v) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_finsetSum_ae Finset.univ (fun i : Fin m ↦
        W1p.contDiffSMul (ψ i) (hψ_cd i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgψM i x)
          (Wkp.firstOrder 1 v)),
      ae_all_iff.2 fun i : Fin m ↦ W1p.value_contDiffSMul_ae (hψ_cd i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgψM i x) (Wkp.firstOrder 1 v),
      ae_restrict_mem Omega.isOpen.measurableSet] with x hsum hi hxΩ
    rw [hsum]
    simp only [hi, smul_eq_mul, ← Finset.sum_mul, hψ_sum x (subset_closure hxΩ), one_mul]
  have hv0 : Wkp.firstOrder 1 v ∈ w1p0Submodule volume Omega (s : ℝ≥0∞) := by
    rw [hsplit]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases hzero (eFin.symm i).val with hUΩ | ⟨g, hg0, hgu⟩
    · exact W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.coe_ne_top
        (hψ_cd i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgψM i x) (hψ_cpt i)
        ((hψ_supp i).trans hUΩ) (Wkp.firstOrder 1 v)
    · have heq : W1p.contDiffSMul (ψ i) (hψ_cd i) (hM i) (fun x _ ↦ hψM i x)
          (fun x _ ↦ hgψM i x) (Wkp.firstOrder 1 v) =
          W1p.contDiffSMul (ψ i) (hψ_cd i) (hM i) (fun x _ ↦ hψM i x)
            (fun x _ ↦ hgψM i x) g := by
        refine W1p.ext_value (Lp.ext ?_)
        filter_upwards [W1p.value_contDiffSMul_ae (hψ_cd i) (hM i) (fun x _ ↦ hψM i x)
            (fun x _ ↦ hgψM i x) (Wkp.firstOrder 1 v),
          W1p.value_contDiffSMul_ae (hψ_cd i) (hM i) (fun x _ ↦ hψM i x)
            (fun x _ ↦ hgψM i x) g,
          hv_val,
          ae_restrict_of_ae ((ae_restrict_iff' (Omega ⊓ U i).isOpen.measurableSet).1 hgu),
          ae_restrict_mem Omega.isOpen.measurableSet] with x h1 h2 h3 h4 hxΩ
        rw [h1, h2, smul_eq_mul, smul_eq_mul, Wkp.value_firstOrder, h3]
        by_cases hxU : x ∈ (U i : Set (EuclideanSpace ℝ (Fin n)))
        · rw [h4 ⟨hxΩ, hxU⟩]
        · have hxK : x ∉ tsupport (ψ i) := fun hx ↦ hxU (hψ_supp i hx)
          simp [image_eq_zero_of_notMem_tsupport hxK]
      rw [heq]
      exact W1p.contDiffSMul_mem_w1p0Submodule (hψ_cd i) (hM i) (fun x _ ↦ hψM i x)
        (fun x _ ↦ hgψM i x) hg0
  exact ⟨v, hv0, hv_val⟩

/-- **Global `W^{2,p} → W^{2,Q}` Calderón–Zygmund bootstrap on bounded `C^{1,1}` domains.**
For any `1 < p < ∞`, `1 < Q < ∞`, if `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies
`strongNonDivergenceOp a b c u = f` a.e. on `Ω` with `f ∈ L^Q(Ω)`, then `u` admits a
`W^{2,Q}(Ω) ∩ W^{1,Q}_0(Ω)` representative with the same a.e. value. -/
theorem exists_wkp2_bootstrap
    {n : ℕ} (hn : 0 < n) {p Q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ Q)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hQ : 1 < Q) (hQ_top : Q ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f Q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (hPDE : strongNonDivergenceOp a b c u =ᵐ[volume.restrict (Omega : Set _)] f) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega Q 2,
      Wkp.firstOrder 1 v ∈ w1p0Submodule volume Omega Q ∧
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
        Wkp.value 2 u := by
  by_cases hQp : Q ≤ p
  · obtain ⟨v, hv, hv0⟩ := exists_wkp2_of_le_of_isBounded hΩ.isBounded hQp u
    exact ⟨v, hv0 hu0, hv⟩
  · push Not at hQp
    have hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := hΩ.isBounded.measure_lt_top
    let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    let p₀ : ℝ := p.toReal
    let Q₀ : ℝ := Q.toReal
    have hp₀_gt : 1 < p₀ := by
      have : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hp
      simpa [p₀] using this
    have hQ₀_gt : 1 < Q₀ := by
      have : (1 : ℝ≥0∞).toReal < Q.toReal := ENNReal.toReal_strict_mono hQ_top hQ
      simpa [Q₀] using this
    have hpQ₀ : p₀ < Q₀ := ENNReal.toReal_strict_mono hQ_top hQp
    let invR : ℕ → ℝ := fun k ↦ max Q₀⁻¹ (p₀⁻¹ - (k : ℝ) / (2 * (n : ℝ)))
    have hinvR_pos : ∀ k, 0 < invR k := fun k ↦
      lt_of_lt_of_le (inv_pos.2 (by linarith)) (le_max_left _ _)
    have hinvR_lt1 : ∀ k, invR k < 1 := fun k ↦ by
      refine max_lt (inv_lt_one_of_one_lt₀ hQ₀_gt) ?_
      have h1 : p₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp₀_gt
      have h2 : 0 ≤ (k : ℝ) / (2 * (n : ℝ)) := by positivity
      linarith
    let rNN : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (invR k)⁻¹
    have hrNN_coe : ∀ k, (rNN k : ℝ) = (invR k)⁻¹ := fun k ↦
      Real.coe_toNNReal _ (inv_nonneg.2 (hinvR_pos k).le)
    have hrNN_gt1 : ∀ k, 1 < (rNN k : ℝ≥0∞) := fun k ↦ by
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
      exact_mod_cast (by rw [hrNN_coe k]; exact one_lt_inv_iff₀.2 ⟨hinvR_pos k, hinvR_lt1 k⟩ :
        (1 : ℝ) < (rNN k : ℝ))
    have hrNN_le_Q : ∀ k, (rNN k : ℝ≥0∞) ≤ Q := fun k ↦ by
      rw [← ENNReal.ofReal_toReal hQ_top, ENNReal.ofReal_eq_coe_nnreal (by linarith),
        ENNReal.coe_le_coe]
      change (rNN k : ℝ) ≤ Q₀
      rw [hrNN_coe k]
      exact (inv_le_comm₀ (hinvR_pos k) (by linarith)).2 (le_max_left _ _)
    have hstep : ∀ k : ℕ,
        let _ : Fact (1 ≤ (rNN k : ℝ≥0∞)) := Fact.mk (hrNN_gt1 k).le
        ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (rNN k : ℝ≥0∞) 2,
          Wkp.firstOrder 1 v ∈ w1p0Submodule volume Omega (rNN k : ℝ≥0∞) ∧
          (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
            Wkp.value 2 u := by
      intro k
      induction k with
      | zero =>
        let _ : Fact (1 ≤ (rNN 0 : ℝ≥0∞)) := Fact.mk (hrNN_gt1 0).le
        have hr0 : (rNN 0 : ℝ≥0∞) ≤ p := by
          have hinv0 : invR 0 = p₀⁻¹ := by
            simp only [invR, Nat.cast_zero, zero_div, sub_zero]
            exact max_eq_right (inv_anti₀ (by linarith) hpQ₀.le)
          rw [← ENNReal.ofReal_toReal hp_top, ENNReal.ofReal_eq_coe_nnreal (by linarith),
            ENNReal.coe_le_coe]
          change (rNN 0 : ℝ) ≤ p₀
          rw [hrNN_coe 0, hinv0, inv_inv]
        obtain ⟨v0, hv0_val, hv0_tr⟩ := exists_wkp2_of_le_of_isBounded hΩ.isBounded hr0 u
        exact ⟨v0, hv0_tr hu0, hv0_val⟩
      | succ k ih =>
        let _ : Fact (1 ≤ (rNN k : ℝ≥0∞)) := Fact.mk (hrNN_gt1 k).le
        let _ : Fact (1 ≤ (rNN (k + 1) : ℝ≥0∞)) := Fact.mk (hrNN_gt1 (k + 1)).le
        obtain ⟨vk, hvk0, hvk_val⟩ := ih
        have hle : rNN k ≤ rNN (k + 1) := by
          change (rNN k : ℝ) ≤ (rNN (k + 1) : ℝ)
          rw [hrNN_coe k, hrNN_coe (k + 1)]
          refine inv_anti₀ (hinvR_pos (k + 1)) (max_le_max_left _ ?_)
          have : (k : ℝ) / (2 * (n : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
            gcongr; omega
          linarith
        have hgap : ((rNN k : ℝ))⁻¹ - ((rNN (k + 1) : ℝ))⁻¹ < (n : ℝ)⁻¹ := by
          rw [hrNN_coe k, hrNN_coe (k + 1), inv_inv, inv_inv]
          have h1 : invR k - invR (k + 1) ≤ (2 * (n : ℝ))⁻¹ := by
            dsimp only [invR]
            have hdiff : (p₀⁻¹ - (k : ℝ) / (2 * (n : ℝ))) -
                (p₀⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) = (2 * (n : ℝ))⁻¹ := by
              push_cast
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
              field_simp [hn0]; ring
            rcases max_cases Q₀⁻¹ (p₀⁻¹ - (k : ℝ) / (2 * (n : ℝ))) with ⟨hL, _⟩ | ⟨hL, _⟩
            · rw [hL]
              have hge : Q₀⁻¹ ≤ max Q₀⁻¹ (p₀⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) :=
                le_max_left _ _
              have : (0 : ℝ) ≤ (2 * (n : ℝ))⁻¹ := by positivity
              linarith
            · rw [hL]
              have hge : p₀⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) ≤
                  max Q₀⁻¹ (p₀⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) := le_max_right _ _
              linarith
          have hlt : (2 * (n : ℝ))⁻¹ < (n : ℝ)⁻¹ := by
            have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
            rw [inv_lt_inv₀ (by positivity) hn0]
            linarith
          linarith
        have hvk_PDE : strongNonDivergenceOp a b c vk =ᵐ[volume.restrict (Omega : Set _)] f := by
          obtain ⟨hgr, hhe⟩ := wkp2_ae_eq_of_value_ae_eq hvk_val
          filter_upwards [hvk_val, hgr, hhe, hPDE] with x h1 h2 h3 h4
          rw [strongNonDivergenceOp_apply, ← h4, strongNonDivergenceOp_apply, h1, h2, h3]
        obtain ⟨vk1, hvk10, hvk1_val⟩ := exists_wkp2_bootstrap_step hn (hrNN_gt1 k)
          (hrNN_gt1 (k + 1)) hle hgap hΩ ha_cont ha_ell hb hbβ hc hcγ
          (hf.mono_exponent (hrNN_le_Q (k + 1))) vk hvk0 hvk_PDE
        exact ⟨vk1, hvk10, hvk1_val.trans hvk_val⟩
    let _ : Fact (1 ≤ (rNN (2 * n) : ℝ≥0∞)) := Fact.mk (hrNN_gt1 (2 * n)).le
    have hrN : Q ≤ (rNN (2 * n) : ℝ≥0∞) := by
      have hinvN : invR (2 * n) = Q₀⁻¹ := by
        dsimp only [invR]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        have hdiv : ((2 * n : ℕ) : ℝ) / (2 * (n : ℝ)) = 1 := by push_cast; field_simp [hn0]
        rw [hdiv]
        have h1 : p₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp₀_gt
        have h2 : 0 < Q₀⁻¹ := inv_pos.2 (by linarith)
        exact max_eq_left (by linarith)
      rw [← ENNReal.ofReal_toReal hQ_top, ENNReal.ofReal_eq_coe_nnreal (by linarith),
        ENNReal.coe_le_coe]
      change Q₀ ≤ (rNN (2 * n) : ℝ)
      rw [hrNN_coe (2 * n), hinvN, inv_inv]
    obtain ⟨vN, hvN0, hvN_val⟩ := hstep (2 * n)
    obtain ⟨vQ, hvQ_val, hvQ_tr⟩ := exists_wkp2_of_le_of_isBounded hΩ.isBounded hrN vN
    exact ⟨vQ, hvQ_tr hvN0, hvQ_val.trans hvN_val⟩

end GlobalBootstrap

end TauCeti.PDE.DirichletW2p
