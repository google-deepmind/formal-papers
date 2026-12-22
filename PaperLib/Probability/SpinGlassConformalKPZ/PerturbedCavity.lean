module

public import PaperLib.Probability.SpinGlassConformalKPZ.CavitySplit
public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraBound
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedGG

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Perturbed SK Cavity Lower Bound and Proof of the Talagrand–Panchenko Parisi Formula

Combines Guerra's RSB upper bound, global free-energy Lipschitz bounds, mesoscopic block
telescoping via `CavitySplit.integral_cavityPolyMap_pertExtOverlapLawAt_le`, empirical mixtures
of `pertExtOverlapLawAt` over `(N, m)` blocks and uniform perturbations `u`, weak-$*$
compactness on `ProbabilityMeasure (ProbabilityMeasure OverlapArray)`, weak-$*$ preservation of
exchangeability / PSD cone / GG support, and `parisiInf_le_integral_cavityPolyMap_add` to prove
`talagrand_panchenko_parisi_formula_aux`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped NNReal Topology ENNReal Polynomial

namespace ProbabilityTheory

section GuerraAndGlobalBounds

private lemma guerraStep_eq_parisiStep (β m Δq : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    guerraStep β m Δq ϕ x = parisiStep β m Δq ϕ x := by
  rw [guerraStep_def, parisiStep_def]

private lemma guerraCascade_eq_parisiCascade (β : ℝ) :
    ∀ (k : ℕ) (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ) (x : ℝ),
      guerraCascade β k m q x = parisiCascade β k m q x
  | 0, m, q, x => by rw [guerraCascade_zero, parisiCascade_zero]
  | k + 1, m, q, x => by
    rw [guerraCascade_succ, parisiCascade_succ, guerraStep_eq_parisiStep]
    congr 1
    ext y
    exact guerraCascade_eq_parisiCascade β k (fun i ↦ m i.succ) (fun i ↦ q i.succ) y

private lemma logSumExp_skField_eq (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ) :
    Finset.univ.logSumExp (skField N β h g) = Real.log (skPartition N β h g) := by
  rw [Finset.logSumExp_def]
  congr 1
  rw [skPartition_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [skField_def, add_comm, ← skHamiltonian_def]

theorem skQuenchedFreeEnergy_le_parisiDiscreteFunctional {N : ℕ} (hN : 0 < N) (β h : ℝ)
    {k : ℕ} {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ} (hmq : IsParisiStepParam m q) :
    skQuenchedFreeEnergy N β h ≤ parisiDiscreteFunctional β h k m q := by
  have hguerra := guerra_sk_upper_bound hN β h hmq.1 hmq.2.1 hmq.2.2.1 hmq.2.2.2.1 hmq.2.2.2.2
  simp_rw [logSumExp_skField_eq, guerraCascade_eq_parisiCascade] at hguerra
  rw [skQuenchedFreeEnergy_def, skCouplingMeasure_def, parisiDiscreteFunctional_def]
  exact hguerra

theorem skQuenchedFreeEnergy_le_parisiInf {N : ℕ} (hN : 0 < N) (β h : ℝ) :
    skQuenchedFreeEnergy N β h ≤ parisiInf β h := by
  rw [parisiInf_def]
  refine le_csInf (nonempty_parisiFunctionalValueSet β h) ?_
  rintro v ⟨k, m, q, hmq, rfl⟩
  exact skQuenchedFreeEnergy_le_parisiDiscreteFunctional hN β h hmq

lemma abs_integral_log_skPartition_le (N : ℕ) (β h : ℝ) :
    |∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N| ≤
      (N : ℝ) * (Real.log (2 * Real.cosh h) + 2 * β ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let S (n : ℕ) : ℝ := ∫ g, Real.log (skPartition n β h g) ∂skCouplingMeasure n
    have hstep := abs_integral_log_skPartition_succ_sub_le N β h
    change |S (N + 1) - S N| ≤ Real.log (2 * Real.cosh h) + 2 * β ^ 2 at hstep
    calc |S (N + 1)| = |(S (N + 1) - S N) + S N| := by ring_nf
      _ ≤ |S (N + 1) - S N| + |S N| := abs_add_le _ _
      _ ≤ (Real.log (2 * Real.cosh h) + 2 * β ^ 2) +
          (N : ℝ) * (Real.log (2 * Real.cosh h) + 2 * β ^ 2) := add_le_add hstep ih
      _ = ((N + 1 : ℕ) : ℝ) * (Real.log (2 * Real.cosh h) + 2 * β ^ 2) := by
          push_cast; ring

lemma abs_integral_log_skPartition_sub_le (β h : ℝ) :
    ∀ m n : ℕ, m ≤ n →
      |(∫ g, Real.log (skPartition n β h g) ∂skCouplingMeasure n) -
        (∫ g, Real.log (skPartition m β h g) ∂skCouplingMeasure m)| ≤
        ((n - m : ℕ) : ℝ) * (Real.log (2 * Real.cosh h) + 2 * β ^ 2)
  | m, n, hmn => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsub : m + d - m = d := by omega
    rw [hsub]
    clear hmn hsub
    induction d with
    | zero => simp
    | succ d ih =>
      let S (k : ℕ) : ℝ := ∫ g, Real.log (skPartition k β h g) ∂skCouplingMeasure k
      have hstep := abs_integral_log_skPartition_succ_sub_le (m + d) β h
      change |S (m + d + 1) - S (m + d)| ≤ Real.log (2 * Real.cosh h) + 2 * β ^ 2 at hstep
      calc |S (m + (d + 1)) - S m|
          = |(S (m + d + 1) - S (m + d)) + (S (m + d) - S m)| := by
              rw [Nat.add_assoc]; ring_nf
        _ ≤ |S (m + d + 1) - S (m + d)| + |S (m + d) - S m| := abs_add_le _ _
        _ ≤ (Real.log (2 * Real.cosh h) + 2 * β ^ 2) +
            (d : ℝ) * (Real.log (2 * Real.cosh h) + 2 * β ^ 2) := add_le_add hstep ih
        _ = ((d + 1 : ℕ) : ℝ) * (Real.log (2 * Real.cosh h) + 2 * β ^ 2) := by
            push_cast; ring

lemma abs_skQuenchedFreeEnergy_le (N : ℕ) (β h : ℝ) :
    |skQuenchedFreeEnergy N β h| ≤ Real.log (2 * Real.cosh h) + 2 * β ^ 2 := by
  have hC : 0 ≤ Real.log (2 * Real.cosh h) + 2 * β ^ 2 :=
    add_nonneg (Real.log_nonneg (by linarith [Real.one_le_cosh h])) (by positivity)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hC
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [skQuenchedFreeEnergy_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (Real.log (2 * Real.cosh h) + 2 * β ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_integral_log_skPartition_le N β h) (by positivity)
      _ = Real.log (2 * Real.cosh h) + 2 * β ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

end GuerraAndGlobalBounds

section CavityBlockTelescope

lemma cavStepSize_mono : Monotone cavStepSize := by
  intro a b hab
  have ha : cavStepSize a = Nat.floor ((a : ℝ) ^ ((7 : ℝ) / 8)) := rfl
  have hb : cavStepSize b = Nat.floor ((b : ℝ) ^ ((7 : ℝ) / 8)) := rfl
  rw [ha, hb]
  exact Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg a)
    (Nat.cast_le.mpr hab) (by norm_num))

lemma skBaseEffTemp_sq_le (K : ℕ) (β : ℝ) :
    (skBaseEffTemp K β) ^ 2 ≤ β ^ 2 := by
  have hdef : skBaseEffTemp K β = β * Real.sqrt ((K : ℝ) / ((K : ℝ) + 1)) := rfl
  rw [hdef, mul_pow]
  have hnonneg : 0 ≤ (K : ℝ) / ((K : ℝ) + 1) := by positivity
  rw [Real.sq_sqrt hnonneg]
  have hle1 : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  exact mul_le_of_le_one_right (sq_nonneg β) hle1

/-- Auxiliary fuel-bounded mesoscopic block start list covering `[k, target]`. -/
private noncomputable def cavBlocksAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, k, target =>
    if 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target then
      k :: cavBlocksAux fuel (k + cavStepSize k) target
    else []

/-- Mesoscopic block start list covering `[k, target]`. -/
private noncomputable def cavBlocks (k target : ℕ) : List ℕ :=
  cavBlocksAux (target - k + 1) k target

/-- Right endpoint after stepping through all blocks in `L` starting at `k`. -/
private noncomputable def cavEnd (k : ℕ) (L : List ℕ) : ℕ :=
  match L.getLast? with
  | none => k
  | some x => x + cavStepSize x

private lemma cavBlocksAux_spec (fuel k target : ℕ) (hfuel : target - k < fuel)
    (hkt : k ≤ target) (hpos : ∀ j ≥ k, 1 ≤ cavStepSize j) :
    k ≤ cavEnd k (cavBlocksAux fuel k target) ∧
      cavEnd k (cavBlocksAux fuel k target) ≤ target ∧
      target < cavEnd k (cavBlocksAux fuel k target) +
        cavStepSize (cavEnd k (cavBlocksAux fuel k target)) ∧
      (∀ x ∈ cavBlocksAux fuel k target, k ≤ x ∧ 1 ≤ cavStepSize x) ∧
      ((cavBlocksAux fuel k target).map cavStepSize).sum =
        cavEnd k (cavBlocksAux fuel k target) - k := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    unfold cavBlocksAux
    by_cases hcond : 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target
    · simp only [hcond, and_self, ↓reduceIte]
      have hkt' : k + cavStepSize k ≤ target := hcond.2
      have hfuel' : target - (k + cavStepSize k) < fuel := by omega
      have hpos' : ∀ j ≥ k + cavStepSize k, 1 ≤ cavStepSize j := fun j hj ↦
        hpos j (le_trans (Nat.le_add_right k _) hj)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (k + cavStepSize k) hfuel' hkt' hpos'
      let L' := cavBlocksAux fuel (k + cavStepSize k) target
      have hend_eq : cavEnd k (k :: L') = cavEnd (k + cavStepSize k) L' := by
        cases hL : L' with
        | nil => simp [cavEnd]
        | cons a tl =>
          simp only [cavEnd, List.getLast?_cons_of_ne_nil (List.cons_ne_nil a tl)]
          cases hlast : (a :: tl).getLast? <;> simp_all [List.getLast?_eq_none_iff]
      rw [hend_eq]
      refine ⟨le_trans (Nat.le_add_right k _) h1, h2, h3, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨le_rfl, hcond.1⟩
        · exact ⟨le_trans (Nat.le_add_right k _) (h4 x hx').1, (h4 x hx').2⟩
      · rw [List.map_cons, List.sum_cons]
        change cavStepSize k + (L'.map cavStepSize).sum = cavEnd (k + cavStepSize k) L' - k
        rw [h5]
        dsimp only [L']
        omega
    · simp only [hcond, ↓reduceIte]
      have hge1 : 1 ≤ cavStepSize k := hpos k le_rfl
      have hlt : target < k + cavStepSize k := by omega
      simp [cavEnd, hkt, hlt]

private lemma cavBlocksAux_sum_telescope (f : ℕ → ℝ) :
    ∀ (fuel k target : ℕ),
      ((cavBlocksAux fuel k target).map (fun x ↦ f (x + cavStepSize x) - f x)).sum =
        f (cavEnd k (cavBlocksAux fuel k target)) - f k
  | 0, k, target => by simp [cavBlocksAux, cavEnd]
  | fuel + 1, k, target => by
    unfold cavBlocksAux
    by_cases hcond : 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target
    · simp only [hcond, and_self, ↓reduceIte, List.map_cons, List.sum_cons]
      let L' := cavBlocksAux fuel (k + cavStepSize k) target
      have hend_eq : cavEnd k (k :: L') = cavEnd (k + cavStepSize k) L' := by
        cases hL : L' with
        | nil => simp [cavEnd]
        | cons a tl =>
          simp only [cavEnd, List.getLast?_cons_of_ne_nil (List.cons_ne_nil a tl)]
          cases hlast : (a :: tl).getLast? <;> simp_all [List.getLast?_eq_none_iff]
      rw [hend_eq, cavBlocksAux_sum_telescope f fuel (k + cavStepSize k) target]
      ring
    · simp only [hcond, ↓reduceIte]
      simp [cavEnd]

private lemma cavBlocks_spec {k target : ℕ} (hkt : k ≤ target)
    (hpos : ∀ j ≥ k, 1 ≤ cavStepSize j) :
    k ≤ cavEnd k (cavBlocks k target) ∧
      cavEnd k (cavBlocks k target) ≤ target ∧
      target - cavEnd k (cavBlocks k target) < cavStepSize target ∧
      (∀ x ∈ cavBlocks k target, k ≤ x ∧ 1 ≤ cavStepSize x) ∧
      ((cavBlocks k target).map cavStepSize).sum = cavEnd k (cavBlocks k target) - k := by
  have h := cavBlocksAux_spec (target - k + 1) k target (Nat.lt_succ_self _) hkt hpos
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  have hlt := lt_of_lt_of_le h.2.2.1 (Nat.add_le_add_left (cavStepSize_mono h.2.1) _)
  dsimp only [cavBlocks]
  omega

private lemma cavBlocks_sum_telescope (f : ℕ → ℝ) (k target : ℕ) :
    ((cavBlocks k target).map (fun x ↦ f (x + cavStepSize x) - f x)).sum =
      f (cavEnd k (cavBlocks k target)) - f k :=
  cavBlocksAux_sum_telescope f (target - k + 1) k target

private lemma integral_u_integral_gz_log_pertExtPartition (N k : ℕ) (β h : ℝ) :
    Integrable (fun u : Fin N → ℝ ↦
        ∫ q, Real.log (pertExtPartition N k β h (pertScale N) u q.1 q.2)
          ∂pertExtGZMeasure N k) (pertParamMeasure N) ∧
      (∫ u, (∫ q, Real.log (pertExtPartition N k β h (pertScale N) u q.1 q.2)
          ∂pertExtGZMeasure N k) ∂pertParamMeasure N) =
        ∫ ω, Real.log (pertExtPartition N k β h (pertScale N) ω.2.2 ω.1 ω.2.1)
          ∂pertExtJointMeasure N k := by
  have hint_J := integrable_log_pertExtPartition N k β h (pertScale N)
  have hmp := measurePreserving_prodAssoc
    (skCouplingMeasure (N + k)) (pertCouplingMeasure N N) (pertParamMeasure N)
  let f : ((Fin (N + k) × Fin (N + k) → ℝ) × (PertSpinIdx N N → ℝ)) ×
      (Fin N → ℝ) → ℝ :=
    fun qu ↦ Real.log (pertExtPartition N k β h (pertScale N) qu.2 qu.1.1 qu.1.2)
  have hint_qu : Integrable f ((pertExtGZMeasure N k).prod (pertParamMeasure N)) := by
    change Integrable (fun qu ↦
      Real.log (pertExtPartition N k β h (pertScale N)
        (MeasurableEquiv.prodAssoc qu).2.2
        (MeasurableEquiv.prodAssoc qu).1
        (MeasurableEquiv.prodAssoc qu).2.1))
      (((skCouplingMeasure (N + k)).prod (pertCouplingMeasure N N)).prod (pertParamMeasure N))
    exact hmp.integrable_comp_of_integrable hint_J
  refine ⟨hint_qu.integral_prod_right, ?_⟩
  rw [← integral_prod_symm f hint_qu]
  change (∫ qu, Real.log (pertExtPartition N k β h (pertScale N)
      (MeasurableEquiv.prodAssoc qu).2.2
      (MeasurableEquiv.prodAssoc qu).1
      (MeasurableEquiv.prodAssoc qu).2.1)
    ∂(((skCouplingMeasure (N + k)).prod (pertCouplingMeasure N N)).prod (pertParamMeasure N))) = _
  rw [hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding
    (fun ω ↦ Real.log (pertExtPartition N k β h (pertScale N) ω.2.2 ω.1 ω.2.1))]
  rfl

private lemma integrable_u_integral_cavityPolyMap (N m : ℕ) (β h L : ℝ) (Pz Py : ℝ[X]) :
    Integrable (fun u : Fin N → ℝ ↦
      ∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q
        ∂(pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray))
      (pertParamMeasure N) := by
  have hcont : Continuous (fun u : Fin N → ℝ ↦
      ∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q
        ∂(pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray)) :=
    (ProbabilityMeasure.continuous_integral
      (cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py)).comp
      (continuous_pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h)
  refine Integrable.of_bound hcont.aestronglyMeasurable (cavityPolyBound h L Pz Py)
    (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  have hint_Q : Integrable (fun Q ↦ cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q)
      (pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray) :=
    (cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py).integrable _
  calc |∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q
          ∂(pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray)|
      ≤ ∫ Q, |cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q|
          ∂(pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun Q ↦ cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q)
          (μ := (pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray))
    _ ≤ ∫ _Q, cavityPolyBound h L Pz Py
          ∂(pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray) :=
        integral_mono hint_Q.abs (integrable_const _)
          (fun Q ↦ abs_cavityPolyMap_le _ _ h L Pz Py Q)
    _ = cavityPolyBound h L Pz Py := by simp [integral_const, probReal_univ]

lemma sum_integral_cavityPolyMap_block_le {N : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ cavStepSize N)
    (β h : ℝ) {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy) :
    (∑ m ∈ Finset.range (cavStepSize N),
      ∫ u, (∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q
          ∂(pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray))
        ∂pertParamMeasure N) ≤
      ((∫ g, Real.log (skPartition (N + cavStepSize N) β h g)
          ∂skCouplingMeasure (N + cavStepSize N)) -
        (∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N)) +
      (cavStepSize N : ℝ) *
        (2 / 3 * ((pertScale N) ^ 2 / (cavStepSize N : ℝ)) +
          4 * β ^ 2 * ((cavStepSize N : ℝ) / (N : ℝ)) +
          (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
            8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)))) := by
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
    8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2))
  let F (k : ℕ) : ℝ :=
    ∫ ω, Real.log (pertExtPartition N k β h (pertScale N) ω.2.2 ω.1 ω.2.1)
      ∂pertExtJointMeasure N k
  have hstep (m : ℕ) (hm : m ∈ Finset.range (cavStepSize N)) :
      (∫ u, (∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q
          ∂(pertExtOverlapLawAt N m (skBaseEffTemp (N + m) β) h u : Measure OverlapArray))
        ∂pertParamMeasure N) ≤
        (F (m + 1) - F m) + (4 * β ^ 2 * ((cavStepSize N : ℝ) / (N : ℝ)) + err) := by
    obtain ⟨hint1, heq1⟩ := integral_u_integral_gz_log_pertExtPartition N (m + 1) β h
    obtain ⟨hint0, heq0⟩ := integral_u_integral_gz_log_pertExtPartition N m β h
    have hpt (u : Fin N → ℝ) :=
      integral_cavityPolyMap_pertExtOverlapLawAt_le hN m β h u hL hPz hPy
    have hint_lhs := integrable_u_integral_cavityPolyMap N m β h L Pz Py
    have hsub : Integrable (fun u : Fin N → ℝ ↦
        (∫ q, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u q.1 q.2)
            ∂pertExtGZMeasure N (m + 1)) -
          (∫ q, Real.log (pertExtPartition N m β h (pertScale N) u q.1 q.2)
            ∂pertExtGZMeasure N m)) (pertParamMeasure N) := hint1.sub hint0
    have hint_rhs : Integrable (fun u : Fin N → ℝ ↦
        ((∫ q, Real.log (pertExtPartition N (m + 1) β h (pertScale N) u q.1 q.2)
            ∂pertExtGZMeasure N (m + 1)) -
          (∫ q, Real.log (pertExtPartition N m β h (pertScale N) u q.1 q.2)
            ∂pertExtGZMeasure N m)) +
          (4 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) + err)) (pertParamMeasure N) :=
      hsub.add (integrable_const _)
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add hsub (integrable_const _), integral_sub hint1 hint0,
      heq1, heq0, integral_const, probReal_univ, one_smul] at hmono
    have hm_le : (m : ℝ) + 1 ≤ (cavStepSize N : ℝ) := by
      have hm_lt : m + 1 ≤ cavStepSize N := Finset.mem_range.mp hm
      exact_mod_cast hm_lt
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have herr_step : 4 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) ≤
        4 * β ^ 2 * ((cavStepSize N : ℝ) / (N : ℝ)) := by
      rw [mul_div_assoc]
      gcongr
    change _ ≤ (F (m + 1) - F m) + (4 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) + err) at hmono
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_range_sub F (cavStepSize N), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hpertM := pertExt_sub_sk_bounds hN (cavStepSize N) β h
  have hpert0 := pertExt_sub_sk_bounds hN 0 β h
  change 0 ≤ F 0 - (∫ g, Real.log (skPartition (N + 0) β h g) ∂skCouplingMeasure (N + 0)) ∧
      F 0 - (∫ g, Real.log (skPartition (N + 0) β h g) ∂skCouplingMeasure (N + 0)) ≤
        2 / 3 * (pertScale N) ^ 2 at hpert0
  change 0 ≤ F (cavStepSize N) -
      (∫ g, Real.log (skPartition (N + cavStepSize N) β h g)
        ∂skCouplingMeasure (N + cavStepSize N)) ∧
      F (cavStepSize N) -
      (∫ g, Real.log (skPartition (N + cavStepSize N) β h g)
        ∂skCouplingMeasure (N + cavStepSize N)) ≤ 2 / 3 * (pertScale N) ^ 2 at hpertM
  simp only [Nat.add_zero] at hpert0
  have hMpos : (0 : ℝ) < (cavStepSize N : ℝ) := Nat.cast_pos.mpr hM
  have hscale_eq :
      (cavStepSize N : ℝ) * (2 / 3 * ((pertScale N) ^ 2 / (cavStepSize N : ℝ))) =
        2 / 3 * (pertScale N) ^ 2 := by
    field_simp [hMpos.ne']
  linarith

end CavityBlockTelescope

section EmpiricalMixture

/-- List of `(N, m)` cavity-step pairs generated by `cavBlocks`. -/
private noncomputable def cavPairs (L : List ℕ) : List (ℕ × ℕ) :=
  L.flatMap fun x ↦ (List.range (cavStepSize x)).map fun m ↦ (x, m)

private lemma cavPairs_length_eq (L : List ℕ) :
    (cavPairs L).length = (L.map cavStepSize).sum := by
  induction L with
  | nil => simp [cavPairs]
  | cons a tl ih =>
    simp only [cavPairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma mem_cavPairs_iff {L : List ℕ} {p : ℕ × ℕ} :
    p ∈ cavPairs L ↔ p.1 ∈ L ∧ p.2 < cavStepSize p.1 := by
  simp only [cavPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, m, hm, rfl⟩
    exact ⟨hx, hm⟩
  · rintro ⟨hx, hm⟩
    exact ⟨p.1, hx, p.2, hm, rfl⟩

/-- Empirical mixture measure on `ProbabilityMeasure OverlapArray` averaging the pushforwards of
`pertParamMeasure p.1` under `pertExtOverlapLawAt p.1 p.2 (skBaseEffTemp (p.1 + p.2) β) h`
over `p ∈ pairs`. -/
private noncomputable def empLawMeas (β h : ℝ) (pairs : List (ℕ × ℕ)) :
    Measure (ProbabilityMeasure OverlapArray) :=
  (pairs.length : ℝ≥0∞)⁻¹ •
    ∑ j : Fin pairs.length,
      (pertParamMeasure pairs[j].1).map
        (pertExtOverlapLawAt pairs[j].1 pairs[j].2
          (skBaseEffTemp (pairs[j].1 + pairs[j].2) β) h)

private lemma isProbabilityMeasure_empLawMeas (β h : ℝ) {pairs : List (ℕ × ℕ)}
    (hp : 0 < pairs.length) : IsProbabilityMeasure (empLawMeas β h pairs) := by
  refine ⟨?_⟩
  rw [empLawMeas, smul_apply, smul_eq_mul]
  have hterm (j : Fin pairs.length) :
      ((pertParamMeasure pairs[j].1).map
        (pertExtOverlapLawAt pairs[j].1 pairs[j].2
          (skBaseEffTemp (pairs[j].1 + pairs[j].2) β) h)) Set.univ = 1 := by
    rw [Measure.map_apply
      (continuous_pertExtOverlapLawAt pairs[j].1 pairs[j].2 _ h).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _)

/-- ProbabilityMeasure wrapper around `empLawMeas β h pairs`. -/
private noncomputable def empLaw (β h : ℝ) {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length) :
    ProbabilityMeasure (ProbabilityMeasure OverlapArray) :=
  ⟨empLawMeas β h pairs, isProbabilityMeasure_empLawMeas β h hp⟩

private lemma integral_empLaw (β h : ℝ) {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length)
    (F : C(ProbabilityMeasure OverlapArray, ℝ)) :
    (∫ μ, F μ ∂(empLaw β h hp : Measure (ProbabilityMeasure OverlapArray))) =
      (pairs.length : ℝ)⁻¹ *
        ∑ j : Fin pairs.length,
          ∫ u, F (pertExtOverlapLawAt pairs[j].1 pairs[j].2
            (skBaseEffTemp (pairs[j].1 + pairs[j].2) β) h u)
            ∂pertParamMeasure pairs[j].1 := by
  let μj (j : Fin pairs.length) : Measure (ProbabilityMeasure OverlapArray) :=
    (pertParamMeasure pairs[j].1).map
      (pertExtOverlapLawAt pairs[j].1 pairs[j].2
        (skBaseEffTemp (pairs[j].1 + pairs[j].2) β) h)
  have hprobj (j : Fin pairs.length) : IsProbabilityMeasure (μj j) :=
    ⟨by
      dsimp only [μj]
      rw [Measure.map_apply
        (continuous_pertExtOverlapLawAt pairs[j].1 pairs[j].2 _ h).measurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨C, hC⟩ :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ F.continuous.continuousOn
  have hintj (j : Fin pairs.length) : Integrable F (μj j) :=
    Integrable.of_bound F.continuous.aestronglyMeasurable C
      (.of_forall fun μ ↦ hC μ (Set.mem_univ μ))
  change (∫ μ, F μ
    ∂((pairs.length : ℝ≥0∞)⁻¹ • ∑ j : Fin pairs.length, μj j)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun j _ ↦ hintj j),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [μj]
  exact integral_map
    (continuous_pertExtOverlapLawAt pairs[j].1 pairs[j].2 _ h).measurable.aemeasurable
    F.continuous.aestronglyMeasurable

private lemma empLaw_set_eq_one (β h : ℝ) {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length)
    {S : Set (ProbabilityMeasure OverlapArray)} (hS : MeasurableSet S)
    (hmem : ∀ j : Fin pairs.length, ∀ u : Fin pairs[j].1 → ℝ,
      pertExtOverlapLawAt pairs[j].1 pairs[j].2
        (skBaseEffTemp (pairs[j].1 + pairs[j].2) β) h u ∈ S) :
    (empLaw β h hp : Measure (ProbabilityMeasure OverlapArray)) S = 1 := by
  change ((pairs.length : ℝ≥0∞)⁻¹ • ∑ j : Fin pairs.length,
    (pertParamMeasure pairs[j].1).map
      (pertExtOverlapLawAt pairs[j].1 pairs[j].2
        (skBaseEffTemp (pairs[j].1 + pairs[j].2) β) h)) S = 1
  rw [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  have hterm (j : Fin pairs.length) :
      ((pertParamMeasure pairs[j].1).map
        (pertExtOverlapLawAt pairs[j].1 pairs[j].2
          (skBaseEffTemp (pairs[j].1 + pairs[j].2) β) h)) S = 1 := by
    rw [Measure.map_apply
      (continuous_pertExtOverlapLawAt pairs[j].1 pairs[j].2 _ h).measurable hS]
    have hpre : pertExtOverlapLawAt pairs[j].1 pairs[j].2
        (skBaseEffTemp (pairs[j].1 + pairs[j].2) β) h ⁻¹' S = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ hmem j u
    rw [hpre, measure_univ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _)

end EmpiricalMixture

section WeakStarSecondLevel

/-- Finite-support extension of `σ : Equiv.Perm (Fin n)` to `Equiv.Perm ℕ`. -/
private def extendPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ where
  toFun k := if hk : k < n then (σ ⟨k, hk⟩).val else k
  invFun k := if hk : k < n then (σ.symm ⟨k, hk⟩).val else k
  left_inv k := by
    by_cases hk : k < n
    · have hs : (σ ⟨k, hk⟩).val < n := (σ ⟨k, hk⟩).isLt
      simp [hk, hs]
    · simp [hk]
  right_inv k := by
    by_cases hk : k < n
    · have hs : (σ.symm ⟨k, hk⟩).val < n := (σ.symm ⟨k, hk⟩).isLt
      simp [hk, hs]
    · simp [hk]

private lemma finite_support_extendPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    {k | extendPerm n σ k ≠ k}.Finite := by
  refine (Finset.finite_toSet (Finset.range n)).subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hk' : ¬ k < n := hge
  exact hk (by simp [extendPerm, hk'])

private lemma exists_extendPerm_eq {τ : Equiv.Perm ℕ} (hτ : {k | τ k ≠ k}.Finite) :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)), τ = extendPerm n σ := by
  obtain ⟨m, hm⟩ := hτ.bddAbove
  let n := m + 1
  have hfix : ∀ k, n ≤ k → τ k = k := fun k hk ↦ by
    by_contra hne
    have hle := hm hne
    omega
  have hlt (k : ℕ) (hk : k < n) : τ k < n := by
    by_contra hge
    have hk' : n ≤ τ k := Nat.le_of_not_lt hge
    have hfix' : τ (τ k) = τ k := hfix (τ k) hk'
    have hkeq : τ k = k := τ.injective hfix'
    omega
  have hsymm_lt (k : ℕ) (hk : k < n) : τ.symm k < n := by
    by_contra hge
    have hk' : n ≤ τ.symm k := Nat.le_of_not_lt hge
    have hfix' : τ (τ.symm k) = τ.symm k := hfix (τ.symm k) hk'
    rw [τ.apply_symm_apply] at hfix'
    omega
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨τ i.val, hlt i.val i.isLt⟩
      invFun := fun i ↦ ⟨τ.symm i.val, hsymm_lt i.val i.isLt⟩
      left_inv := fun i ↦ Fin.ext (τ.symm_apply_apply i.val)
      right_inv := fun i ↦ Fin.ext (τ.apply_symm_apply i.val) }
  refine ⟨n, σ, Equiv.ext fun k ↦ ?_⟩
  by_cases hk : k < n
  · simp [extendPerm, σ, hk]
  · simp [extendPerm, hk, hfix k (Nat.le_of_not_lt hk)]

lemma ae_isWeaklyExchangeable_of_tendsto
    {Λs : ℕ → ProbabilityMeasure (ProbabilityMeasure OverlapArray)}
    {Λ : ProbabilityMeasure (ProbabilityMeasure OverlapArray)}
    (hlim : Tendsto Λs atTop (𝓝 Λ))
    (hexch : ∀ r, ∀ᵐ μ ∂(Λs r : Measure (ProbabilityMeasure OverlapArray)),
      IsWeaklyExchangeable μ) :
    ∀ᵐ μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)), IsWeaklyExchangeable μ := by
  have hall : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ∀ᵐ μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)),
        μ.map (permOverlap (extendPerm n σ)) = μ := by
    intro n σ
    let τ := extendPerm n σ
    let F : Set (ProbabilityMeasure OverlapArray) := {μ | μ.map (permOverlap τ) = μ}
    have hF_closed : IsClosed F :=
      isClosed_eq (ProbabilityMeasure.continuous_map (continuous_permOverlap τ)) continuous_id
    have hone (r : ℕ) : (Λs r : Measure (ProbabilityMeasure OverlapArray)) F = 1 := by
      refine (mem_ae_iff_prob_eq_one hF_closed.measurableSet).mp ?_
      filter_upwards [hexch r] with μ hμ
      exact isWeaklyExchangeable_iff.mp hμ τ (finite_support_extendPerm n σ)
    have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF_closed
    simp_rw [hone, limsup_const] at hle
    have hF_eq : (Λ : Measure (ProbabilityMeasure OverlapArray)) F = 1 :=
      le_antisymm prob_le_one hle
    exact (mem_ae_iff_prob_eq_one hF_closed.measurableSet).mpr hF_eq
  have hae : ∀ᵐ μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)),
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), μ.map (permOverlap (extendPerm n σ)) = μ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    exact fun σ ↦ hall n σ
  filter_upwards [hae] with μ hμ
  rw [isWeaklyExchangeable_iff]
  intro τ hτ
  obtain ⟨n, σ, rfl⟩ := exists_extendPerm_eq hτ
  exact hμ n σ

lemma isClosed_prob_eq_one_of_isClosed {K : Set OverlapArray} (hK : IsClosed K) :
    IsClosed {μ : ProbabilityMeasure OverlapArray | (μ : Measure OverlapArray) K = 1} := by
  let S : Set (ProbabilityMeasure OverlapArray) := {μ | (μ : Measure OverlapArray) K = 1}
  refine IsSeqClosed.isClosed fun μs μ hmem hlim ↦ ?_
  have hone (k : ℕ) : (μs k : Measure OverlapArray) K = 1 := hmem k
  exact measure_closed_eq_one_of_tendsto_overlapArray hlim hK hone

lemma ae_measure_closed_eq_one_of_tendsto
    {Λs : ℕ → ProbabilityMeasure (ProbabilityMeasure OverlapArray)}
    {Λ : ProbabilityMeasure (ProbabilityMeasure OverlapArray)}
    (hlim : Tendsto Λs atTop (𝓝 Λ)) {K : Set OverlapArray} (hK : IsClosed K)
    (hone : ∀ r, (Λs r : Measure (ProbabilityMeasure OverlapArray))
      ({μ : ProbabilityMeasure OverlapArray | (μ : Measure OverlapArray) K = 1} :
        Set (ProbabilityMeasure OverlapArray)) = 1) :
    ∀ᵐ (μ : ProbabilityMeasure OverlapArray)
      ∂(Λ : Measure (ProbabilityMeasure OverlapArray)),
      (μ : Measure OverlapArray) K = 1 := by
  let S : Set (ProbabilityMeasure OverlapArray) := {μ | (μ : Measure OverlapArray) K = 1}
  have hS_closed : IsClosed S := isClosed_prob_eq_one_of_isClosed hK
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hS_closed
  have hone' (r : ℕ) : (Λs r : Measure (ProbabilityMeasure OverlapArray)) S = 1 := hone r
  simp_rw [hone', limsup_const] at hle
  exact (mem_ae_iff_prob_eq_one hS_closed.measurableSet).mpr (le_antisymm prob_le_one hle)

private lemma ghirlandaGuerraDefect_abs_sub_psi_le {n : ℕ} (hn : 1 ≤ n)
    (μ : ProbabilityMeasure OverlapArray)
    (Ψ₁ Ψ₂ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    {δ : ℝ} (hΨ : ∀ A, |Ψ₁ A - Ψ₂ A| ≤ δ) :
    |ghirlandaGuerraDefect n μ Ψ₁ f - ghirlandaGuerraDefect n μ Ψ₂ f| ≤
      3 * ‖f‖ * δ := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  have hint_bnd {φ : OverlapArray → ℝ} (hφ : Continuous φ) : Integrable φ μ0 := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hφ.continuousOn
    exact Integrable.of_bound hφ.aestronglyMeasurable C
      (.of_forall fun Q ↦ hC Q (Set.mem_univ Q))
  have hΨQ (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) :
      Continuous (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q)) :=
    Ψ.continuous.comp (continuous_overlapPrincipal n)
  have hfQ (ℓ : ℕ) : Continuous (fun Q : OverlapArray ↦ f (Q (0, ℓ))) :=
    f.continuous.comp (continuous_apply (0, ℓ))
  have hprod_bound (ℓ : ℕ) :
      |(∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0) -
        (∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0)| ≤ ‖f‖ * δ := by
    have h1 : Integrable (fun Q ↦ Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ))) μ0 :=
      hint_bnd ((hΨQ Ψ₁).mul (hfQ ℓ))
    have h2 : Integrable (fun Q ↦ Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ))) μ0 :=
      hint_bnd ((hΨQ Ψ₂).mul (hfQ ℓ))
    have hsub_eq :
        (∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0) -
          (∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0) =
          ∫ Q, (Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) -
            Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ))) ∂μ0 := (integral_sub h1 h2).symm
    rw [hsub_eq]
    have hnorm :
        |∫ Q, (Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) -
            Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ))) ∂μ0| ≤
          ∫ Q, |Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) -
            Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ))| ∂μ0 := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun Q ↦ Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) -
          Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ))) (μ := μ0)
    refine hnorm.trans
      ((integral_mono (h1.sub h2).abs (integrable_const (‖f‖ * δ)) fun Q ↦ ?_
        ).trans_eq (by simp [integral_const, probReal_univ]))
    dsimp only [Pi.sub_apply]
    have hfac : Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) -
        Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) =
        f (Q (0, ℓ)) * (Ψ₁ (overlapPrincipal n Q) - Ψ₂ (overlapPrincipal n Q)) := by ring
    rw [hfac, abs_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (hΨ _)
      (abs_nonneg _) (norm_nonneg f)
  have hΨ_bound :
      |(∫ Q, Ψ₁ (overlapPrincipal n Q) ∂μ0) -
        (∫ Q, Ψ₂ (overlapPrincipal n Q) ∂μ0)| ≤ δ := by
    have h1 := hint_bnd (hΨQ Ψ₁)
    have h2 := hint_bnd (hΨQ Ψ₂)
    have hsub_eq :
        (∫ Q, Ψ₁ (overlapPrincipal n Q) ∂μ0) -
          (∫ Q, Ψ₂ (overlapPrincipal n Q) ∂μ0) =
          ∫ Q, (Ψ₁ (overlapPrincipal n Q) - Ψ₂ (overlapPrincipal n Q)) ∂μ0 :=
      (integral_sub h1 h2).symm
    rw [hsub_eq]
    have hnorm : |∫ Q, (Ψ₁ (overlapPrincipal n Q) - Ψ₂ (overlapPrincipal n Q)) ∂μ0| ≤
        ∫ Q, |Ψ₁ (overlapPrincipal n Q) - Ψ₂ (overlapPrincipal n Q)| ∂μ0 := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun Q ↦ Ψ₁ (overlapPrincipal n Q) - Ψ₂ (overlapPrincipal n Q)) (μ := μ0)
    exact hnorm.trans ((integral_mono (h1.sub h2).abs (integrable_const δ) fun Q ↦ hΨ _
      ).trans_eq (by simp [integral_const, probReal_univ]))
  have hf1_bound : |∫ Q, f (Q (0, 1)) ∂μ0| ≤ ‖f‖ := by
    have h1 := hint_bnd (hfQ 1)
    have hnorm : |∫ Q, f (Q (0, 1)) ∂μ0| ≤ ∫ Q, |f (Q (0, 1))| ∂μ0 := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun Q ↦ f (Q (0, 1))) (μ := μ0)
    refine hnorm.trans ?_
    exact (integral_mono h1.abs (integrable_const ‖f‖)
      fun Q ↦ ContinuousMap.norm_coe_le_norm f _).trans_eq
        (by simp [integral_const, probReal_univ])
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hΨ (fun _ ↦ ⟨0, by norm_num, by norm_num⟩))
  have hterm2 :
      |(1 / (n : ℝ)) * (∫ Q, Ψ₁ (overlapPrincipal n Q) ∂μ0) *
          (∫ Q, f (Q (0, 1)) ∂μ0) -
        (1 / (n : ℝ)) * (∫ Q, Ψ₂ (overlapPrincipal n Q) ∂μ0) *
          (∫ Q, f (Q (0, 1)) ∂μ0)| ≤
        ‖f‖ * δ := by
    have hfac :
        (1 / (n : ℝ)) * (∫ Q, Ψ₁ (overlapPrincipal n Q) ∂μ0) *
            (∫ Q, f (Q (0, 1)) ∂μ0) -
          (1 / (n : ℝ)) * (∫ Q, Ψ₂ (overlapPrincipal n Q) ∂μ0) *
            (∫ Q, f (Q (0, 1)) ∂μ0) =
        (1 / (n : ℝ)) * ((∫ Q, f (Q (0, 1)) ∂μ0) *
          ((∫ Q, Ψ₁ (overlapPrincipal n Q) ∂μ0) -
            (∫ Q, Ψ₂ (overlapPrincipal n Q) ∂μ0))) := by
      ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    have hn1 : (1 / (n : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
    calc (1 / (n : ℝ)) * (|∫ Q, f (Q (0, 1)) ∂μ0| *
          |(∫ Q, Ψ₁ (overlapPrincipal n Q) ∂μ0) -
            (∫ Q, Ψ₂ (overlapPrincipal n Q) ∂μ0)|)
        ≤ 1 * (‖f‖ * δ) :=
          mul_le_mul hn1 (mul_le_mul hf1_bound hΨ_bound (abs_nonneg _) (norm_nonneg f))
            (by positivity) zero_le_one
      _ = ‖f‖ * δ := one_mul _
  have hterm3 :
      |(1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0 -
        (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0| ≤
        ‖f‖ * δ := by
    have hfac :
        (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0 -
          (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0 =
        (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
          ((∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0) -
            (∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0)) := by
      rw [← mul_sub, Finset.sum_sub_distrib]
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    have hsum_le :
        |∑ ℓ ∈ Finset.Ico 1 n,
          ((∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0) -
            (∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0))| ≤
          ((n - 1 : ℕ) : ℝ) * (‖f‖ * δ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun ℓ _ ↦ hprod_bound ℓ).trans_eq
          (by simp [Finset.sum_const, Nat.card_Ico]))
    have hdiv_le : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    calc (1 / (n : ℝ)) * |∑ ℓ ∈ Finset.Ico 1 n,
          ((∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0) -
            (∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0))|
        ≤ (1 / (n : ℝ)) * (((n - 1 : ℕ) : ℝ) * (‖f‖ * δ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (‖f‖ * δ) := by ring
      _ ≤ 1 * (‖f‖ * δ) :=
          mul_le_mul_of_nonneg_right hdiv_le (mul_nonneg (norm_nonneg f) hδ0)
      _ = ‖f‖ * δ := one_mul _
  rw [ghirlandaGuerraDefect_def, ghirlandaGuerraDefect_def]
  let d1 : ℝ :=
    (∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, n)) ∂μ0) -
      (∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, n)) ∂μ0)
  let d2 : ℝ :=
    (1 / (n : ℝ)) * (∫ Q, Ψ₁ (overlapPrincipal n Q) ∂μ0) *
        (∫ Q, f (Q (0, 1)) ∂μ0) -
      (1 / (n : ℝ)) * (∫ Q, Ψ₂ (overlapPrincipal n Q) ∂μ0) *
        (∫ Q, f (Q (0, 1)) ∂μ0)
  let d3 : ℝ :=
    (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
        ∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0 -
      (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
        ∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0
  have hsplit :
      ((∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, n)) ∂μ0) -
        1 / (n : ℝ) * (∫ Q, Ψ₁ (overlapPrincipal n Q) ∂μ0) *
          (∫ Q, f (Q (0, 1)) ∂μ0) -
        1 / (n : ℝ) * ∑ ℓ ∈ Finset.Ico 1 n,
          ∫ Q, Ψ₁ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0) -
      ((∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, n)) ∂μ0) -
        1 / (n : ℝ) * (∫ Q, Ψ₂ (overlapPrincipal n Q) ∂μ0) *
          (∫ Q, f (Q (0, 1)) ∂μ0) -
        1 / (n : ℝ) * ∑ ℓ ∈ Finset.Ico 1 n,
          ∫ Q, Ψ₂ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂μ0) = d1 - d2 - d3 := by
    dsimp only [d1, d2, d3]
    ring
  rw [hsplit]
  calc |d1 - d2 - d3|
      ≤ |d1 - d2| + |d3| := abs_sub _ _
    _ ≤ (|d1| + |d2|) + |d3| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (‖f‖ * δ + ‖f‖ * δ) + ‖f‖ * δ :=
        add_le_add (add_le_add (hprod_bound n) hterm2) hterm3
    _ = 3 * ‖f‖ * δ := by ring

lemma ae_satisfiesGhirlandaGuerra_of_tendsto
    {Λs : ℕ → ProbabilityMeasure (ProbabilityMeasure OverlapArray)}
    {Λ : ProbabilityMeasure (ProbabilityMeasure OverlapArray)}
    (hlim : Tendsto Λs atTop (𝓝 Λ))
    (hasymp : ∀ n : ℕ, 1 ≤ n →
      ∀ (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)),
        Tendsto (fun r ↦
          ∫ μ, |ghirlandaGuerraDefect n μ Ψ f|
            ∂(Λs r : Measure (ProbabilityMeasure OverlapArray))) atTop (𝓝 0)) :
    ∀ᵐ μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)), SatisfiesGhirlandaGuerra μ := by
  have hzero (n : ℕ) (hn : 1 ≤ n)
      (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
      ∀ᵐ μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)),
        ghirlandaGuerraDefect n μ Ψ f = 0 := by
    let G : C(ProbabilityMeasure OverlapArray, ℝ) :=
      ⟨fun μ ↦ |ghirlandaGuerraDefect n μ Ψ f|,
        (continuous_ghirlandaGuerraDefect_measure Ψ f).abs⟩
    let Gb : ProbabilityMeasure OverlapArray →ᵇ ℝ := mkOfCompact G
    have hGb_lim :
        Tendsto (fun r ↦ ∫ μ, Gb μ ∂(Λs r : Measure (ProbabilityMeasure OverlapArray)))
          atTop (𝓝 (∫ μ, Gb μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) Gb
    have hGb_eq : ∫ μ, Gb μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)) = 0 :=
      tendsto_nhds_unique hGb_lim (hasymp n hn Ψ f)
    have hGb_int : Integrable Gb (Λ : Measure (ProbabilityMeasure OverlapArray)) :=
      Gb.integrable _
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun μ ↦ abs_nonneg _) hGb_int).mp hGb_eq
    filter_upwards [hae0] with μ hμ
    exact abs_eq_zero.mp hμ
  let X (n : ℕ) := Fin n × Fin n → Set.Icc (-1 : ℝ) 1
  have hae_dense : ∀ᵐ μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)),
      ∀ (n : ℕ), 2 ≤ n → ∀ (j k : ℕ),
        ghirlandaGuerraDefect n μ
          (TopologicalSpace.denseSeq C(X n, ℝ) j)
          (TopologicalSpace.denseSeq C(Set.Icc (-1 : ℝ) 1, ℝ) k) = 0 := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 2 ≤ n
    · refine Eventually.mono ?_ fun μ hμ _ ↦ hμ
      rw [ae_all_iff]
      intro j
      rw [ae_all_iff]
      intro k
      exact hzero n (le_trans (by decide) hn) _ _
    · exact .of_forall fun μ h ↦ absurd h hn
  filter_upwards [hae_dense] with μ hμ
  rw [satisfiesGhirlandaGuerra_iff_continuous]
  intro n hn Ψ f
  refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  let δψ : ℝ := ε / (6 * (‖f‖ + 1))
  have hδψ : 0 < δψ := by positivity
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp
    (TopologicalSpace.denseRange_denseSeq C(X n, ℝ)) Ψ δψ hδψ
  let Ψj := TopologicalSpace.denseSeq C(X n, ℝ) j
  let δf : ℝ := ε / (6 * (‖Ψj‖ + 1))
  have hδf : 0 < δf := by positivity
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp
    (TopologicalSpace.denseRange_denseSeq C(Set.Icc (-1 : ℝ) 1, ℝ)) f δf hδf
  let fk := TopologicalSpace.denseSeq C(Set.Icc (-1 : ℝ) 1, ℝ) k
  have hjA (A : X n) : |Ψ A - Ψj A| ≤ δψ := by
    have hdist : dist (mkOfCompact Ψ) (mkOfCompact Ψj) = dist Ψ Ψj :=
      BoundedContinuousFunction.dist_mkOfCompact Ψ Ψj
    exact (BoundedContinuousFunction.dist_coe_le_dist A).trans
      (hdist.trans_lt hj).le
  have hkX (x : Set.Icc (-1 : ℝ) 1) : |fk x - f x| ≤ δf := by
    have hdist : dist (mkOfCompact fk) (mkOfCompact f) = dist fk f :=
      BoundedContinuousFunction.dist_mkOfCompact fk f
    have hk' : dist fk f < δf := by simpa [dist_comm] using hk
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans
      (hdist.trans_lt hk').le
  have hdiff1 := ghirlandaGuerraDefect_abs_sub_psi_le hn1 μ Ψ Ψj f hjA
  have hdiff2 := ghirlandaGuerraDefect_abs_sub_le hn1 μ Ψj.continuous
    (fun A ↦ by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm Ψj A)
    fk.continuous f.continuous hkX
  have h0 : ghirlandaGuerraDefect n μ Ψj fk = 0 := hμ n hn j k
  have h1 : 3 * ‖f‖ * δψ < ε / 2 := by
    dsimp only [δψ]
    have hne : (‖f‖ + 1 : ℝ) ≠ 0 := by linarith [norm_nonneg f]
    have hlt : ‖f‖ < ‖f‖ + 1 := by linarith
    calc 3 * ‖f‖ * (ε / (6 * (‖f‖ + 1)))
        < 3 * (‖f‖ + 1) * (ε / (6 * (‖f‖ + 1))) := by gcongr
      _ = ε / 2 := by field_simp [hne]; ring
  have h2 : 3 * ‖Ψj‖ * δf < ε / 2 := by
    dsimp only [δf]
    have hne : (‖Ψj‖ + 1 : ℝ) ≠ 0 := by linarith [norm_nonneg Ψj]
    have hlt : ‖Ψj‖ < ‖Ψj‖ + 1 := by linarith
    calc 3 * ‖Ψj‖ * (ε / (6 * (‖Ψj‖ + 1)))
        < 3 * (‖Ψj‖ + 1) * (ε / (6 * (‖Ψj‖ + 1))) := by gcongr
      _ = ε / 2 := by field_simp [hne]; ring
  have hdiff2' : |ghirlandaGuerraDefect n μ Ψj f -
      ghirlandaGuerraDefect n μ Ψj fk| ≤ 3 * ‖Ψj‖ * δf := by
    rw [abs_sub_comm]
    exact hdiff2
  calc |ghirlandaGuerraDefect n μ Ψ f|
      = |(ghirlandaGuerraDefect n μ Ψ f - ghirlandaGuerraDefect n μ Ψj f) +
          ((ghirlandaGuerraDefect n μ Ψj f - ghirlandaGuerraDefect n μ Ψj fk) +
            ghirlandaGuerraDefect n μ Ψj fk)| := by ring_nf
    _ ≤ |ghirlandaGuerraDefect n μ Ψ f - ghirlandaGuerraDefect n μ Ψj f| +
          (|ghirlandaGuerraDefect n μ Ψj f - ghirlandaGuerraDefect n μ Ψj fk| +
            |ghirlandaGuerraDefect n μ Ψj fk|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ 3 * ‖f‖ * δψ + (3 * ‖Ψj‖ * δf + 0) := by
        refine add_le_add hdiff1 (add_le_add hdiff2' ?_)
        rw [h0, abs_zero]
    _ ≤ ε := by linarith

end WeakStarSecondLevel

section ParisiFormulaProof

private lemma exists_seq_skQuenchedFreeEnergy_lt_of_not_tendsto (β h : ℝ)
    (hnot :
      ¬ Tendsto (fun N : ℕ ↦ skQuenchedFreeEnergy N β h) atTop (𝓝 (parisiInf β h))) :
    ∃ (η : ℝ) (N_seq : ℕ → ℕ), 0 < η ∧ StrictMono N_seq ∧
      ∀ s : ℕ, skQuenchedFreeEnergy (N_seq s) β h ≤ parisiInf β h - η := by
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let P : ℕ → Prop :=
    fun N ↦ 1 ≤ N ∧ ε ≤ |skQuenchedFreeEnergy N β h - parisiInf β h|
  have hfreqP : ∃ᶠ N in atTop, P N := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨N, hNa, hNε⟩ := hfreq (max a 1)
    exact ⟨N, le_trans (le_max_left a 1) hNa, le_trans (le_max_right a 1) hNa, hNε⟩
  obtain ⟨N_seq, hmono, hP⟩ := Filter.extraction_of_frequently_atTop hfreqP
  refine ⟨ε, N_seq, hε, hmono, fun s ↦ ?_⟩
  have hle := skQuenchedFreeEnergy_le_parisiInf (hP s).1 β h
  have habs := (hP s).2
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at habs
  linarith

private lemma tendsto_natSqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun _n hn ↦ Nat.le_sqrt.mpr hn⟩

private lemma tendsto_natSqrt_div_atTop :
    Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun N : ℕ ↦ ((Nat.sqrt N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_natSqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun N ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hs_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hN
  have hsq : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le N
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
  calc (Nat.sqrt N : ℝ)
      = ((Nat.sqrt N : ℝ))⁻¹ * ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) := by
        field_simp [hs_pos.ne']
    _ ≤ ((Nat.sqrt N : ℝ))⁻¹ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hs_pos.le)

private lemma tail_bound_L (β h η : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧
      4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
        8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)) < η / 8 := by
  have hlim : Tendsto (fun L : ℝ ↦
      4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
        8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2))) atTop (𝓝 0) := by
    have hL : Tendsto (fun L : ℝ ↦ -(L / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h1 :
        Tendsto (fun L : ℝ ↦ 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2)) atTop (𝓝 0) := by
      have he1 :
          Tendsto (fun L : ℝ ↦ Real.exp (|h| + 9 / 8 * β ^ 2 + -(L / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ hL)
      have hmul :
          Tendsto (fun L : ℝ ↦ 4 * Real.exp (|h| + 9 / 8 * β ^ 2 + -(L / 2)))
            atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul he1
      refine hmul.congr fun L ↦ ?_
      ring_nf
    have h2 :
        Tendsto (fun L : ℝ ↦ 8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2))) atTop (𝓝 0) := by
      have he2 :
          Tendsto (fun L : ℝ ↦ Real.exp (-(L / 2) + 9 / 2 * (β ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ hL)
      have hmul :
          Tendsto (fun L : ℝ ↦ 8 * Real.exp (-(L / 2) + 9 / 2 * (β ^ 2 / 2)))
            atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul he2
      refine hmul.congr fun L ↦ ?_
      rw [neg_div]
    simpa using h1.add h2
  have hev_lt : ∀ᶠ L : ℝ in atTop,
      4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
        8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)) < η / 8 :=
    (tendsto_order.1 hlim).2 (η / 8) (by positivity)
  obtain ⟨L, hL⟩ := (hev_lt.and (eventually_ge_atTop (0 : ℝ))).exists
  exact ⟨L, hL.2, hL.1⟩

private lemma sum_map_cavPairs (g : ℕ × ℕ → ℝ) (blk : List ℕ) :
    ((cavPairs blk).map g).sum =
      (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum := by
  have hrange : ∀ a n : ℕ, ((List.range n).map fun m ↦ g (a, m)).sum =
      ∑ m ∈ Finset.range n, g (a, m) := fun a n ↦ by
    induction n with
    | zero => simp
    | succ n ihn => simp [List.range_succ, Finset.sum_range_succ, ihn]
  induction blk with
  | nil => simp [cavPairs]
  | cons a tl ih =>
    simp only [cavPairs, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    have h1 : (List.map (g ∘ fun m ↦ (a, m)) (List.range (cavStepSize a))).sum =
        ∑ m ∈ Finset.range (cavStepSize a), g (a, m) := by
      change (List.map (fun m ↦ g (a, m)) (List.range (cavStepSize a))).sum = _
      exact hrange a (cavStepSize a)
    rw [ih, h1]

private lemma empLaw_cavityPolyMap_le {β h L εz εy η : ℝ} {Pz Py : ℝ[X]}
    (hL : 0 ≤ L)
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy)
    {N₁ N_s T : ℕ} (hNs_le : N_s + cavStepSize T + 1 ≤ T)
    (hF_le : skQuenchedFreeEnergy T β h ≤ parisiInf β h - η)
    (hN₁ : ∀ j ≥ N₁, 1 ≤ j ∧ 1 ≤ cavStepSize j ∧
      2 / 3 * ((pertScale j) ^ 2 / (cavStepSize j : ℝ)) +
        4 * β ^ 2 * ((cavStepSize j : ℝ) / (j : ℝ)) < η / 16)
    (hN1_le : N₁ ≤ N_s)
    (hfe_err :
      2 * (Real.log (2 * Real.cosh h) + 2 * β ^ 2) *
          (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
        (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) < η / 16)
    (herr_lt :
      εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
        8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)) < η / 4)
    (hp : 0 < (cavPairs (cavBlocks N_s T)).length) :
    (∫ μ, (∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q ∂(μ : Measure OverlapArray))
        ∂(empLaw β h hp : Measure (ProbabilityMeasure OverlapArray))) ≤
      parisiInf β h - (5 / 8) * η := by
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
    8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2))
  let C_fe : ℝ := Real.log (2 * Real.cosh h) + 2 * β ^ 2
  have hC_fe : 0 ≤ C_fe :=
    add_nonneg (Real.log_nonneg (by linarith [Real.one_le_cosh h])) (by positivity)
  let F_cav : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦
        ∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q ∂(μ : Measure OverlapArray),
      ProbabilityMeasure.continuous_integral
        (cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py)⟩
  let blk := cavBlocks N_s T
  let pairs := cavPairs blk
  let k₁ := cavEnd N_s blk
  have hkt : N_s ≤ T := by omega
  have hpos : ∀ j ≥ N_s, 1 ≤ cavStepSize j := fun j hj ↦ (hN₁ j (le_trans hN1_le hj)).2.1
  have hspec := cavBlocks_spec hkt hpos
  have hk₁_gt : N_s < k₁ := by
    have : 0 < (cavPairs (cavBlocks N_s T)).length := hp
    rw [cavPairs_length_eq, hspec.2.2.2.2] at this
    change N_s < cavEnd N_s (cavBlocks N_s T)
    omega
  have hk₁_sub_pos : (0 : ℝ) < (k₁ : ℝ) - (N_s : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hk₁_gt)
  have hsum_blk (x : ℕ) (hx : x ∈ blk) :
      (∑ m ∈ Finset.range (cavStepSize x),
        ∫ u, F_cav (pertExtOverlapLawAt x m (skBaseEffTemp (x + m) β) h u)
          ∂pertParamMeasure x) ≤
        ((∫ g, Real.log (skPartition (x + cavStepSize x) β h g)
            ∂skCouplingMeasure (x + cavStepSize x)) -
          (∫ g, Real.log (skPartition x β h g) ∂skCouplingMeasure x)) +
          (cavStepSize x : ℝ) * (η / 16 + err) := by
    have hx₁ : N₁ ≤ x := le_trans hN1_le (hspec.2.2.2.1 x hx).1
    have hN1x := hN₁ x hx₁
    have h1 := sum_integral_cavityPolyMap_block_le hN1x.1 hN1x.2.1 β h hL hPz hPy
    have h2 :
        (cavStepSize x : ℝ) *
          (2 / 3 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
            4 * β ^ 2 * ((cavStepSize x : ℝ) / (x : ℝ)) + err) ≤
          (cavStepSize x : ℝ) * (η / 16 + err) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith [hN1x.2.2]
    exact h1.trans (add_le_add le_rfl h2)
  let g : ℕ × ℕ → ℝ := fun p ↦
    ∫ u, F_cav (pertExtOverlapLawAt p.1 p.2
      (skBaseEffTemp (p.1 + p.2) β) h u) ∂pertParamMeasure p.1
  have hsum_list :
      (∑ j : Fin pairs.length, g pairs[j]) =
        (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum := by
    have hfin : (∑ j : Fin pairs.length, g pairs[j]) = (pairs.map g).sum :=
      (List.sum_ofFn).symm.trans (by simp)
    rw [hfin]
    exact sum_map_cavPairs g blk
  have hlist_le :
      (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum ≤
        (blk.map fun x ↦
          ((∫ q, Real.log (skPartition (x + cavStepSize x) β h q)
              ∂skCouplingMeasure (x + cavStepSize x)) -
            (∫ q, Real.log (skPartition x β h q) ∂skCouplingMeasure x)) +
            (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
    have hgen : ∀ l : List ℕ, (∀ x ∈ l,
        (∑ m ∈ Finset.range (cavStepSize x), g (x, m)) ≤
          ((∫ q, Real.log (skPartition (x + cavStepSize x) β h q)
              ∂skCouplingMeasure (x + cavStepSize x)) -
            (∫ q, Real.log (skPartition x β h q) ∂skCouplingMeasure x)) +
            (cavStepSize x : ℝ) * (η / 16 + err)) →
        (l.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum ≤
          (l.map fun x ↦
            ((∫ q, Real.log (skPartition (x + cavStepSize x) β h q)
                ∂skCouplingMeasure (x + cavStepSize x)) -
              (∫ q, Real.log (skPartition x β h q) ∂skCouplingMeasure x)) +
              (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        exact add_le_add (hl a List.mem_cons_self)
          (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    exact hgen blk hsum_blk
  let S_k (k : ℕ) : ℝ := ∫ q, Real.log (skPartition k β h q) ∂skCouplingMeasure k
  have hrhs_split :
      (blk.map fun x ↦
        (S_k (x + cavStepSize x) - S_k x) + (cavStepSize x : ℝ) * (η / 16 + err)).sum =
        (S_k k₁ - S_k N_s) + (pairs.length : ℝ) * (η / 16 + err) := by
    have htel := cavBlocks_sum_telescope S_k N_s T
    have hmap_add : ∀ l : List ℕ,
        (l.map fun x ↦ (S_k (x + cavStepSize x) - S_k x) +
            (cavStepSize x : ℝ) * (η / 16 + err)).sum =
          (l.map fun x ↦ S_k (x + cavStepSize x) - S_k x).sum +
            (l.map fun x ↦ (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
      intro l; induction l with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    have hlen : (pairs.length : ℝ) = (blk.map fun x ↦ (cavStepSize x : ℝ)).sum := by
      dsimp only [pairs]; rw [cavPairs_length_eq]
      induction blk with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    have hmul :
        (blk.map fun x ↦ (cavStepSize x : ℝ) * (η / 16 + err)).sum =
          (blk.map fun x ↦ (cavStepSize x : ℝ)).sum * (η / 16 + err) := by
      induction blk with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmap_add blk, hmul, ← hlen]
    change _ = (S_k (cavEnd N_s blk) - S_k N_s) + _
    rw [htel]
  have hlen_eq : (pairs.length : ℝ) = (k₁ : ℝ) - (N_s : ℝ) := by
    have hlenN : pairs.length = k₁ - N_s := by
      dsimp only [pairs]
      rw [cavPairs_length_eq, hspec.2.2.2.2]
    rw [hlenN, Nat.cast_sub hspec.1]
  have hS_T := abs_integral_log_skPartition_sub_le β h k₁ T hspec.2.1
  have hS_0 := abs_integral_log_skPartition_le N_s β h
  have hT_pos : 1 ≤ T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_k₁ : (T - k₁ : ℕ) ≤ cavStepSize T := hspec.2.2.1.le
  have hS_T' : |S_k k₁ - S_k T| ≤ (cavStepSize T : ℝ) * C_fe := by
    rw [abs_sub_comm]
    exact hS_T.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT_k₁) hC_fe)
  have hF_abs : |skQuenchedFreeEnergy T β h| ≤ C_fe := abs_skQuenchedFreeEnergy_le T β h
  have hS_eq : S_k T = (T : ℝ) * skQuenchedFreeEnergy T β h := by
    dsimp only [S_k]
    rw [skQuenchedFreeEnergy_def, ← mul_assoc, mul_inv_cancel₀ hT_posR.ne', one_mul]
  have hden_ge : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) ≤
      (k₁ : ℝ) - (N_s : ℝ) := by
    have hsub : ((T - k₁ : ℕ) : ℝ) ≤ (cavStepSize T : ℝ) := by exact_mod_cast hT_k₁
    rw [Nat.cast_sub hspec.2.1] at hsub
    have hdiv : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
        (T : ℝ) - ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
      field_simp [hT_posR.ne']
    linarith
  have hdiff_free : (S_k k₁ - S_k N_s) / (pairs.length : ℝ) - skQuenchedFreeEnergy T β h ≤
      η / 16 := by
    rw [hlen_eq]
    let den : ℝ := (k₁ : ℝ) - (N_s : ℝ)
    have hden_ne : den ≠ 0 := hk₁_sub_pos.ne'
    have hid : (S_k k₁ - S_k N_s) / den - skQuenchedFreeEnergy T β h =
        ((S_k k₁ - S_k T) - S_k N_s + ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) *
          skQuenchedFreeEnergy T β h) / den := by
      have hST : S_k T = (T : ℝ) * skQuenchedFreeEnergy T β h := hS_eq
      field_simp [hden_ne]
      rw [hST]
      ring
    rw [hid]
    have hsub_le : ((T : ℝ) - (k₁ : ℝ)) ≤ (cavStepSize T : ℝ) := by
      have h1 : ((T - k₁ : ℕ) : ℝ) ≤ (cavStepSize T : ℝ) := by exact_mod_cast hT_k₁
      rwa [Nat.cast_sub hspec.2.1] at h1
    have hnum_le : (S_k k₁ - S_k T) - S_k N_s +
        ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * skQuenchedFreeEnergy T β h ≤
        2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
      have h1 := (abs_le.mp hS_T').2
      have h2 := (abs_le.mp hS_0).1
      have h3 : ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * skQuenchedFreeEnergy T β h ≤
          ((N_s : ℝ) + (cavStepSize T : ℝ)) * C_fe := by
        have hn1 : 0 ≤ (N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ)) := by
          have : (k₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hspec.2.1
          linarith [Nat.cast_nonneg (α := ℝ) N_s]
        calc ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * skQuenchedFreeEnergy T β h
            ≤ ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * C_fe :=
              mul_le_mul_of_nonneg_left (abs_le.mp hF_abs).2 hn1
          _ ≤ ((N_s : ℝ) + (cavStepSize T : ℝ)) * C_fe :=
              mul_le_mul_of_nonneg_right (by linarith) hC_fe
      linarith
    have hden_pos : 0 < (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := by
      have hdiv : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
          (T : ℝ) - ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
        field_simp [hT_posR.ne']
      rw [hdiv]
      have hltR : (N_s : ℝ) + (cavStepSize T : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hNs_le
      linarith
    have hfrac_le :
        (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) / den ≤
          2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := by
      have heq_rhs :
          2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
            (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) /
              ((T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ))) := by
        field_simp [hT_posR.ne']
      rw [heq_rhs]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    calc ((S_k k₁ - S_k T) - S_k N_s + ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) *
            skQuenchedFreeEnergy T β h) / den
        ≤ (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) / den :=
          div_le_div_of_nonneg_right hnum_le hk₁_sub_pos.le
      _ ≤ 2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := hfrac_le
      _ ≤ η / 16 := hfe_err.le
  change (∫ μ, F_cav μ ∂(empLaw β h hp : Measure (ProbabilityMeasure OverlapArray))) ≤ _
  rw [integral_empLaw β h hp F_cav]
  change (pairs.length : ℝ)⁻¹ * ∑ j : Fin pairs.length, g pairs[j] ≤ _
  rw [hsum_list]
  have htot := hlist_le.trans_eq hrhs_split
  have hp_posR : (0 : ℝ) < (pairs.length : ℝ) := Nat.cast_pos.mpr hp
  calc (pairs.length : ℝ)⁻¹ * _
      ≤ (pairs.length : ℝ)⁻¹ *
          ((S_k k₁ - S_k N_s) + (pairs.length : ℝ) * (η / 16 + err)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hp_posR.le)
    _ = (S_k k₁ - S_k N_s) / (pairs.length : ℝ) + (η / 16 + err) := by
        field_simp [hp_posR.ne']
    _ ≤ (skQuenchedFreeEnergy T β h + η / 16) + (η / 16 + err) := by linarith
    _ ≤ (parisiInf β h - η) + η / 16 + η / 16 + η / 4 := by linarith [hF_le, herr_lt]
    _ = parisiInf β h - (5 / 8) * η := by ring

private lemma ae_isWeaklyExchangeable_empLaw (β h : ℝ) {pairs : List (ℕ × ℕ)}
    (hp : 0 < pairs.length) :
    ∀ᵐ μ ∂(empLaw β h hp : Measure (ProbabilityMeasure OverlapArray)),
      IsWeaklyExchangeable μ := by
  have hwe : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ∀ᵐ μ ∂(empLaw β h hp : Measure (ProbabilityMeasure OverlapArray)),
        μ.map (permOverlap (extendPerm n σ)) = μ := by
    intro n σ
    let F : Set (ProbabilityMeasure OverlapArray) :=
      {μ | μ.map (permOverlap (extendPerm n σ)) = μ}
    have hFc : IsClosed F := isClosed_eq
      (ProbabilityMeasure.continuous_map (continuous_permOverlap (extendPerm n σ)))
      continuous_id
    refine (mem_ae_iff_prob_eq_one hFc.measurableSet).mpr
      (empLaw_set_eq_one β h hp hFc.measurableSet fun j u ↦ ?_)
    exact isWeaklyExchangeable_iff.mp
      (isReplicaOverlapLaw_iff.mp (isReplicaOverlapLaw_pertExtOverlapLawAt
        pairs[j].1 pairs[j].2 _ h u)).1
      (extendPerm n σ) (finite_support_extendPerm n σ)
  have hall : ∀ᵐ μ ∂(empLaw β h hp : Measure (ProbabilityMeasure OverlapArray)),
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), μ.map (permOverlap (extendPerm n σ)) = μ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    exact fun σ ↦ hwe n σ
  filter_upwards [hall] with μ hμ
  rw [isWeaklyExchangeable_iff]
  intro τ hτ
  obtain ⟨n, σ, rfl⟩ := exists_extendPerm_eq hτ
  exact hμ n σ

private lemma tendsto_empLaw_ghirlandaGuerra (β h : ℝ)
    {pairsAt : ℕ → List (ℕ × ℕ)} (hp : ∀ s, 0 < (pairsAt s).length)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {N_start : ℕ → ℕ} (hN_start_atTop : Tendsto N_start atTop atTop)
    (hmem_spec : ∀ s (p : ℕ × ℕ), p ∈ pairsAt s → N_start s ≤ p.1 ∧ p.2 ≤ p.1)
    {n : ℕ} (hn : 1 ≤ n)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Tendsto (fun k ↦
      ∫ μ, |ghirlandaGuerraDefect n μ Ψ f|
        ∂(empLaw β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ :=
    eventually_forall_integral_abs_ghirlandaGuerraDefect_lt hn β h Ψ f hε
  obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.mp hN_start_atTop N₀
  obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop t₀
  refine ⟨k₀, fun k hk ↦ ?_⟩
  let F_gg : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦ |ghirlandaGuerraDefect n μ Ψ f|,
      (continuous_ghirlandaGuerraDefect_measure Ψ f).abs⟩
  have h_eq := integral_empLaw β h (hp (φ k)) F_gg
  have hnonneg : 0 ≤
      ∫ μ, F_gg μ ∂(empLaw β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray)) := by
    rw [h_eq]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  have hterm_lt (j : Fin (pairsAt (φ k)).length) :
      (∫ u, F_gg (pertExtOverlapLawAt (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2
          (skBaseEffTemp ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) β) h u)
        ∂pertParamMeasure (pairsAt (φ k))[j].1) < ε := by
    have hspec := hmem_spec (φ k) _ (List.getElem_mem j.isLt)
    have hN₀_le : N₀ ≤ (pairsAt (φ k))[j].1 := le_trans (ht₀ _ (hk₀ k hk)) hspec.1
    exact hN₀ _ hN₀_le _ hspec.2 _ (skBaseEffTemp_sq_le _ β)
  have hlt : (∫ μ, F_gg μ
      ∂(empLaw β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray))) < ε := by
    rw [h_eq]
    have hp_posR : (0 : ℝ) < ((pairsAt (φ k)).length : ℝ) :=
      Nat.cast_pos.mpr (hp (φ k))
    have hne : (Finset.univ : Finset (Fin (pairsAt (φ k)).length)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp (φ k)))
    have hsum_lt :
        (∑ j : Fin (pairsAt (φ k)).length,
          ∫ u, F_gg (pertExtOverlapLawAt (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2
              (skBaseEffTemp ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) β) h u)
            ∂pertParamMeasure (pairsAt (φ k))[j].1) <
          ((pairsAt (φ k)).length : ℝ) * ε := by
      calc _ < ∑ _j : Fin (pairsAt (φ k)).length, ε :=
            Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ hterm_lt j)
        _ = ((pairsAt (φ k)).length : ℝ) * ε := by simp
    calc ((pairsAt (φ k)).length : ℝ)⁻¹ * _
        < ((pairsAt (φ k)).length : ℝ)⁻¹ * (((pairsAt (φ k)).length : ℝ) * ε) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hp_posR)
      _ = ε := by field_simp [hp_posR.ne']
  change dist (∫ μ, F_gg μ
    ∂(empLaw β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray))) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hlt

/-- Pure-proof under standard Lean axioms of `talagrand_panchenko_parisi_formula`. -/
theorem talagrand_panchenko_parisi_formula_aux (β h : ℝ) :
    Tendsto (fun N : ℕ ↦ skQuenchedFreeEnergy N β h) atTop (𝓝 (parisiInf β h)) := by
  by_contra hnot
  obtain ⟨η, N_seq, hη, hmono_N, hF_le⟩ :=
    exists_seq_skQuenchedFreeEnergy_lt_of_not_tendsto β h hnot
  obtain ⟨L, hL, htail⟩ := tail_bound_L β h η hη
  let εz : ℝ := η / 16
  let εy : ℝ := η / 16
  obtain ⟨Pz, Py, hPz, hPy⟩ := exists_cavityPoly_approx h L (by positivity : 0 < εz)
    (by positivity : 0 < εy)
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
    8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2))
  have herr_lt : err < η / 4 := by dsimp only [err, εz, εy]; linarith
  let C_fe : ℝ := Real.log (2 * Real.cosh h) + 2 * β ^ 2
  have herr_blk_lim :
      Tendsto (fun x : ℕ ↦
        2 / 3 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
          4 * β ^ 2 * ((cavStepSize x : ℝ) / (x : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul tendsto_pertScale_sq_div_cavStepSize).add
      (tendsto_const_nhds.mul tendsto_cavStepSize_div_atTop))
  have hev_blk : ∀ᶠ x : ℕ in atTop,
      2 / 3 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
        4 * β ^ 2 * ((cavStepSize x : ℝ) / (x : ℝ)) < η / 16 :=
    (tendsto_order.1 herr_blk_lim).2 (η / 16) (by positivity)
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((eventually_ge_atTop 1).and (eventually_one_le_cavStepSize.and hev_blk))
  let N_start (s : ℕ) : ℕ := max N₁ (Nat.sqrt (N_seq s))
  have hN_start_atTop : Tendsto N_start atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨s₀, hs₀⟩ := tendsto_atTop_atTop.mp
        (tendsto_natSqrt_atTop.comp hmono_N.tendsto_atTop) B
      exact ⟨s₀, fun s hs ↦ le_trans (hs₀ s hs) (le_max_right _ _)⟩
  have hratio_zero :
      Tendsto (fun s : ℕ ↦
        ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) atTop (𝓝 0) := by
    have hNseq_atTop : Tendsto N_seq atTop atTop := hmono_N.tendsto_atTop
    have h1 : Tendsto (fun s : ℕ ↦
        ((N₁ : ℝ) / (N_seq s : ℝ)) + ((Nat.sqrt (N_seq s) : ℝ) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hNseq_atTop)).add
        (tendsto_natSqrt_div_atTop.comp hNseq_atTop)
    have h2 : Tendsto (fun s : ℕ ↦ (cavStepSize (N_seq s) : ℝ) / (N_seq s : ℝ))
        atTop (𝓝 0) := tendsto_cavStepSize_div_atTop.comp hNseq_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using h1.add h2) (.of_forall fun s ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hNs : 1 ≤ N_seq s := le_trans hs (hmono_N.id_le s)
    have hNs_pos : (0 : ℝ) < (N_seq s : ℝ) := Nat.cast_pos.mpr hNs
    have hmax : (N_start s : ℝ) ≤ (N₁ : ℝ) + (Nat.sqrt (N_seq s) : ℝ) := by
      dsimp only [N_start]
      exact_mod_cast Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    rw [add_div]
    refine add_le_add ?_ le_rfl
    rw [← add_div]
    exact div_le_div_of_nonneg_right hmax hNs_pos.le
  have hfe_err_lim :
      Tendsto (fun s : ℕ ↦
        2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) /
          (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by
    have hnum : Tendsto (fun s : ℕ ↦
        2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hratio_zero
    have hden : Tendsto (fun s : ℕ ↦
        1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hratio_zero
    have hdiv : Tendsto (fun s : ℕ ↦
        (2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ))) /
          (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 (0 / 1)) := hnum.div hden one_ne_zero
    rwa [zero_div] at hdiv
  have hev_start_le :
      ∀ᶠ s : ℕ in atTop, N_start s + cavStepSize (N_seq s) + 1 ≤ N_seq s := by
    have hr_lt : ∀ᶠ s : ℕ in atTop,
        ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ) < 1 / 2 :=
      (tendsto_order.1 hratio_zero).2 (1 / 2) (by norm_num)
    refine (hr_lt.and (hmono_N.tendsto_atTop.eventually_ge_atTop 4)).mono fun s ⟨hr, hN4⟩ ↦ ?_
    have hNs_pos : (0 : ℝ) < (N_seq s : ℝ) := by positivity
    rw [div_lt_iff₀ hNs_pos] at hr
    have hleR : (N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ) + 1 ≤ (N_seq s : ℝ) := by
      have hN4' : (4 : ℝ) ≤ (N_seq s : ℝ) := by exact_mod_cast hN4
      linarith
    exact_mod_cast hleR
  have hev_fe_err : ∀ᶠ s : ℕ in atTop,
      2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) /
        (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) < η / 16 :=
    (tendsto_order.1 hfe_err_lim).2 (η / 16) (by positivity)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hev_start_le.and hev_fe_err)
  let pairsAt (s : ℕ) : List (ℕ × ℕ) :=
    cavPairs (cavBlocks (N_start (s + s₀)) (N_seq (s + s₀)))
  have hp_pos (s : ℕ) : 0 < (pairsAt s).length := by
    let t := s + s₀
    have ht_spec := hs₀ t (Nat.le_add_left s₀ s)
    have hpos : ∀ j ≥ N_start t, 1 ≤ cavStepSize j := fun j hj ↦
      (hN₁ j (le_trans (le_max_left _ _) hj)).2.1
    have hspec := cavBlocks_spec (by omega : N_start t ≤ N_seq t) hpos
    rw [cavPairs_length_eq, hspec.2.2.2.2]
    omega
  let Λs (s : ℕ) : ProbabilityMeasure (ProbabilityMeasure OverlapArray) :=
    empLaw β h (hp_pos s)
  obtain ⟨Λ_lim, -, φ, hφ_mono, hΛ_lim⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ : IsCompact
      (Set.univ : Set (ProbabilityMeasure (ProbabilityMeasure OverlapArray))))
      (fun s ↦ Set.mem_univ (Λs s))
  let F_cav : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦
        ∫ Q, cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py Q ∂(μ : Measure OverlapArray),
      ProbabilityMeasure.continuous_integral
        (cavityPolyMap (β ^ 2) (β ^ 2 / 2) h L Pz Py)⟩
  let F_cav_b : ProbabilityMeasure OverlapArray →ᵇ ℝ := mkOfCompact F_cav
  have hΛs_bound (s : ℕ) :
      (∫ μ, F_cav μ ∂(Λs s : Measure (ProbabilityMeasure OverlapArray))) ≤
        parisiInf β h - (5 / 8) * η := by
    let t := s + s₀
    have ht := hs₀ t (Nat.le_add_left s₀ s)
    exact empLaw_cavityPolyMap_le hL hPz hPy ht.1 (hF_le t) hN₁ (le_max_left _ _) ht.2
      herr_lt (hp_pos s)
  have hΛ_lim_le :
      (∫ μ, F_cav μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray))) ≤
        parisiInf β h - (5 / 8) * η := by
    have hF_lim :
        Tendsto
          (fun k ↦ ∫ μ, F_cav_b μ ∂(Λs (φ k) : Measure (ProbabilityMeasure OverlapArray)))
          atTop
          (𝓝 (∫ μ, F_cav_b μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ_lim) F_cav_b
    exact le_of_tendsto hF_lim (.of_forall fun k ↦ hΛs_bound (φ k))
  have hae_exch : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      IsWeaklyExchangeable μ :=
    ae_isWeaklyExchangeable_of_tendsto hΛ_lim fun k ↦
      ae_isWeaklyExchangeable_empLaw β h (hp_pos (φ k))
  have hae_psd : ∀ᵐ (μ : ProbabilityMeasure OverlapArray)
      ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      (μ : Measure OverlapArray) psdOverlapCone = 1 :=
    ae_measure_closed_eq_one_of_tendsto hΛ_lim isClosed_psdOverlapCone fun k ↦
      empLaw_set_eq_one β h (hp_pos (φ k))
        (isClosed_prob_eq_one_of_isClosed isClosed_psdOverlapCone).measurableSet
        fun j u ↦ (isReplicaOverlapLaw_iff.mp
          (isReplicaOverlapLaw_pertExtOverlapLawAt
            (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2 _ h u)).2
  have hmem_spec :
      ∀ s (p : ℕ × ℕ), p ∈ pairsAt s → N_start (s + s₀) ≤ p.1 ∧ p.2 ≤ p.1 := by
    intro s p hp_mem
    obtain ⟨hx, hm⟩ := mem_cavPairs_iff.mp hp_mem
    have ht := hs₀ (s + s₀) (Nat.le_add_left s₀ s)
    have hpos : ∀ q ≥ N_start (s + s₀), 1 ≤ cavStepSize q := fun q hq ↦
      (hN₁ q (le_trans (le_max_left _ _) hq)).2.1
    exact ⟨((cavBlocks_spec (by omega) hpos).2.2.2.1 _ hx).1, hm.le.trans (cavStepSize_le _)⟩
  have hae_unit : ∀ᵐ (μ : ProbabilityMeasure OverlapArray)
      ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      (μ : Measure OverlapArray) unitPsdOverlapCone = 1 :=
    ae_measure_closed_eq_one_of_tendsto hΛ_lim isClosed_unitPsdOverlapCone fun k ↦
      empLaw_set_eq_one β h (hp_pos (φ k))
        (isClosed_prob_eq_one_of_isClosed isClosed_unitPsdOverlapCone).measurableSet
        fun j u ↦ pertExtOverlapLawAt_unitPsdOverlapCone_eq_one
          (hN₁ _ (le_trans (le_max_left _ _)
            (hmem_spec (φ k) _ (List.getElem_mem j.isLt)).1)).1
          (pairsAt (φ k))[j].2 _ h u
  have hN_start_shift : Tendsto (fun s ↦ N_start (s + s₀)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.mp hN_start_atTop B
      exact ⟨t₀, fun s hs ↦ ht₀ _ (le_trans hs (Nat.le_add_right s s₀))⟩
  have hae_gg : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      SatisfiesGhirlandaGuerra μ :=
    ae_satisfiesGhirlandaGuerra_of_tendsto hΛ_lim fun n hn Ψ f ↦
      tendsto_empLaw_ghirlandaGuerra β h hp_pos hφ_mono hN_start_shift hmem_spec hn Ψ f
  have hae_lower : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      parisiInf β h - err ≤ F_cav μ := by
    filter_upwards [hae_exch, hae_psd, hae_unit, hae_gg] with μ hexch hpsd hunit hgg
    have hlow := parisiInf_le_integral_cavityPolyMap_add β h hL hPz hPy
      (isReplicaOverlapLaw_iff.mpr ⟨hexch, hpsd⟩) hunit hgg
    change parisiInf β h ≤ F_cav μ + err at hlow
    linarith
  have hbot_le : parisiInf β h - err ≤
      ∫ μ, F_cav μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)) := by
    change _ ≤ ∫ μ, F_cav_b μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray))
    have hmono := integral_mono_ae (integrable_const _) (F_cav_b.integrable _) hae_lower
    simpa [integral_const, probReal_univ] using hmono
  linarith

end ParisiFormulaProof

end ProbabilityTheory
