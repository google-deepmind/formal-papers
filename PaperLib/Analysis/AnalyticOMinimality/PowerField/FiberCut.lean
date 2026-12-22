module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.YMinor

/-!
# Nonsingular `y`-Projection Reduction (Piece A of Gabrielov–Miller)

This module proves Piece A of the Gabrielov–Miller projection theorem: the `x`-projection of any
`SmoothPowerPiece` (and hence of any `basicPowerSet`) in `(-1, 1)^n × (1/2, 2)^m` equals a finite
union of `x`-projections of `NonsingYPowerPiece`s — smooth pieces equipped with `m` defining
equations whose `m × m` `y`-Jacobian determinant is nowhere zero on the piece.

Main results:
- `Real.boundaryBarrierPoly`, `Real.exists_fiber_critical_point`,
  `Real.empty_of_open_const_boundaryBarrierPoly`: fiber barrier maximization and real-analytic
  continuation killing top-dimensional critical pieces.
- `Real.exists_nonsingular_y_decomp_piece`, `Real.exists_nonsingular_y_decomp_basicPowerSet`:
  strong induction on piece dimension reducing any `basicPowerSet` projection to finitely many
  nonsingular-in-`y` pieces.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### 3. Barrier Maximization and Empty Top Critical Piece -/

/-- Boundary barrier polynomial for a smooth piece `Q`: strictly positive on `Q.toSet` and zero on
`closure Q.toSet ∩ {x ∈ openUnitCube n} \ Q.toSet`. -/
noncomputable def boundaryBarrierPoly {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : SmoothPowerPiece (n := n) (m := m) exps d) :
    MvPolynomial (PowerVar n m s) ℝ :=
  (jacDetPoly exps Q.e Q.H) ^ 2 *
    (∏ j : Fin m, (2 * MvPolynomial.X (Sum.inr (Sum.inl j)) - 1) *
      (2 - MvPolynomial.X (Sum.inr (Sum.inl j)))) *
    Q.ineqs.prod

lemma boundaryBarrierPoly_def {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : SmoothPowerPiece (n := n) (m := m) exps d) :
    boundaryBarrierPoly Q =
      (jacDetPoly exps Q.e Q.H) ^ 2 *
        (∏ j : Fin m, (2 * MvPolynomial.X (Sum.inr (Sum.inl j)) - 1) *
          (2 - MvPolynomial.X (Sum.inr (Sum.inl j)))) *
        Q.ineqs.prod := rfl

lemma evalPowerPolyVec_list_prod {n m s : ℕ} (exps : Fin s → ℝ)
    (l : List (MvPolynomial (PowerVar n m s) ℝ)) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps l.prod z = (l.map fun g ↦ evalPowerPolyVec exps g z).prod := by
  induction l with
  | nil => simp [evalPowerPolyVec_one]
  | cons g gs ih => simp [evalPowerPolyVec_mul, ih]

lemma eval_boundaryBarrierPoly_pos_of_mem {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : SmoothPowerPiece (n := n) (m := m) exps d)
    {z : Fin (n + m) → ℝ} (hz : z ∈ Q.toSet) :
    0 < evalPowerPolyVec exps (boundaryBarrierPoly Q) z := by
  rw [boundaryBarrierPoly_def, evalPowerPolyVec_mul, evalPowerPolyVec_mul, evalPowerPolyVec_pow,
    evalPowerPolyVec_prod, evalPowerPolyVec_list_prod]
  refine mul_pos (mul_pos (sq_pos_of_ne_zero hz.2.2.2.1) ?_) ?_
  · refine Finset.prod_pos fun j _ ↦ ?_
    have hy := hz.1.2 j
    have hval : evalPowerPolyVec exps
        ((2 * MvPolynomial.X (Sum.inr (Sum.inl j)) - 1) *
          (2 - MvPolynomial.X (Sum.inr (Sum.inl j)))) z =
        (2 * z (Fin.natAdd n j) - 1) * (2 - z (Fin.natAdd n j)) := by
      simp [evalPowerPolyVec_def, evalPowerPoly_def]
    rw [hval]
    exact mul_pos (by linarith [hy.1]) (by linarith [hy.2])
  · exact List.prod_pos fun x hx ↦ by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact hz.2.2.2.2 g hg

lemma mem_closedHalfTwo_of_mem_closure_powerBox {n m : ℕ} {S : Set (Fin (n + m) → ℝ)}
    (hS : S ⊆ powerBox n m) {z : Fin (n + m) → ℝ} (hz : z ∈ closure S) :
    ∀ j : Fin m, (1 / 2 : ℝ) ≤ z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) ≤ 2 := by
  intro j
  have hcl : IsClosed {w : Fin (n + m) → ℝ |
      (1 / 2 : ℝ) ≤ w (Fin.natAdd n j) ∧ w (Fin.natAdd n j) ≤ 2} :=
    (isClosed_le continuous_const (continuous_apply (Fin.natAdd n j))).inter
      (isClosed_le (continuous_apply (Fin.natAdd n j)) continuous_const)
  have hsub : S ⊆ {w : Fin (n + m) → ℝ |
      (1 / 2 : ℝ) ≤ w (Fin.natAdd n j) ∧ w (Fin.natAdd n j) ≤ 2} :=
    fun w hw ↦ ⟨(hS hw).2 j |>.1.le, (hS hw).2 j |>.2.le⟩
  exact closure_minimal hsub hcl hz

lemma eval_boundaryBarrierPoly_eq_zero_of_closure_diff {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : SmoothPowerPiece (n := n) (m := m) exps d)
    {z : Fin (n + m) → ℝ} (hz_cl : z ∈ closure Q.toSet)
    (hz_x : xCoord z ∈ openUnitCube n) (hz_not : z ∉ Q.toSet) :
    evalPowerPolyVec exps (boundaryBarrierPoly Q) z = 0 := by
  have hy_cl := mem_closedHalfTwo_of_mem_closure_powerBox Q.subset_powerBox hz_cl
  have hz_pos : z ∈ posYDomain n m := fun j ↦ by linarith [(hy_cl j).1]
  have hlim_zero : ∀ f : MvPolynomial (PowerVar n m s) ℝ,
      (∀ w ∈ Q.toSet, evalPowerPolyVec exps f w = 0) → evalPowerPolyVec exps f z = 0 := by
    intro f hf
    by_contra hne
    have hcont := (differentiableAt_evalPowerPolyVec exps f hz_pos).continuousAt
    obtain ⟨w, hw_ne, hwQ⟩ :=
      mem_closure_iff_nhds.mp hz_cl {w | evalPowerPolyVec exps f w ≠ 0}
        (hcont.eventually (isOpen_ne.mem_nhds hne))
    exact hw_ne (hf w hwQ)
  have hlim_nonneg : ∀ g : MvPolynomial (PowerVar n m s) ℝ,
      (∀ w ∈ Q.toSet, 0 < evalPowerPolyVec exps g w) → 0 ≤ evalPowerPolyVec exps g z := by
    intro g hg
    by_contra hlt
    push Not at hlt
    have hcont := (differentiableAt_evalPowerPolyVec exps g hz_pos).continuousAt
    obtain ⟨w, hw_lt, hwQ⟩ :=
      mem_closure_iff_nhds.mp hz_cl {w | evalPowerPolyVec exps g w < 0}
        (hcont.eventually (Iio_mem_nhds hlt))
    have hlt_w : evalPowerPolyVec exps g w < 0 := hw_lt
    linarith [hg w hwQ, hlt_w]
  have hH0 : ∀ r : Fin Q.c, evalPowerPolyVec exps (Q.H r) z = 0 :=
    fun r ↦ hlim_zero (Q.H r) fun w hw ↦ hw.2.1 r
  have hEx0 : ∀ f ∈ Q.extraEqs, evalPowerPolyVec exps f z = 0 :=
    fun f hf ↦ hlim_zero f fun w hw ↦ hw.2.2.1 f hf
  have hIn_nn : ∀ g ∈ Q.ineqs, 0 ≤ evalPowerPolyVec exps g z :=
    fun g hg ↦ hlim_nonneg g fun w hw ↦ hw.2.2.2.2 g hg
  rw [boundaryBarrierPoly_def, evalPowerPolyVec_mul, evalPowerPolyVec_mul, evalPowerPolyVec_pow,
    evalPowerPolyVec_prod, evalPowerPolyVec_list_prod]
  by_cases hdet : evalPowerPolyVec exps (jacDetPoly exps Q.e Q.H) z = 0
  · simp [hdet]
  · by_cases hy_open : ∀ j : Fin m, (1 / 2 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 2
    · have hbox : z ∈ powerBox n m := ⟨hz_x, hy_open⟩
      have hnot_in : ¬ ∀ g ∈ Q.ineqs, 0 < evalPowerPolyVec exps g z :=
        fun hall ↦ hz_not ⟨hbox, hH0, hEx0, hdet, hall⟩
      push Not at hnot_in
      obtain ⟨g, hg, hgle⟩ := hnot_in
      have hg0 : evalPowerPolyVec exps g z = 0 := le_antisymm hgle (hIn_nn g hg)
      have hprod0 : (Q.ineqs.map fun p ↦ evalPowerPolyVec exps p z).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, hg0⟩)
      rw [hprod0, mul_zero]
    · push Not at hy_open
      obtain ⟨j, hj⟩ := hy_open
      have hfac0 : evalPowerPolyVec exps
          ((2 * MvPolynomial.X (Sum.inr (Sum.inl j)) - 1) *
            (2 - MvPolynomial.X (Sum.inr (Sum.inl j)))) z = 0 := by
        have hval : evalPowerPolyVec exps
            ((2 * MvPolynomial.X (Sum.inr (Sum.inl j)) - 1) *
              (2 - MvPolynomial.X (Sum.inr (Sum.inl j)))) z =
            (2 * z (Fin.natAdd n j) - 1) * (2 - z (Fin.natAdd n j)) := by
          simp [evalPowerPolyVec_def, evalPowerPoly_def]
        rw [hval]
        by_cases h1 : (1 / 2 : ℝ) < z (Fin.natAdd n j)
        · have h2 : z (Fin.natAdd n j) = 2 := le_antisymm (hy_cl j).2 (hj h1)
          rw [h2]; ring
        · have h2 : z (Fin.natAdd n j) = 1 / 2 :=
            le_antisymm (not_lt.mp h1) (hy_cl j).1
          rw [h2]; ring
      have hprod0 : (∏ j' : Fin m, evalPowerPolyVec exps
          ((2 * MvPolynomial.X (Sum.inr (Sum.inl j')) - 1) *
            (2 - MvPolynomial.X (Sum.inr (Sum.inl j')))) z) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hfac0
      rw [hprod0, mul_zero, zero_mul]

/-- If `tangentDerivPoly exps e H a f` vanishes along the slice `t ↦ Ψ (update u₀ a t)`
over an open interval `Ioo t₁ t₂`, then `eval f (Ψ (update u₀ a t))` is constant on `Ioo t₁ t₂`. -/
lemma evalPowerPolyVec_const_on_slice_Ioo {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hΨ_diff : ∀ u ∈ U, DifferentiableAt ℝ Ψ u)
    (hΨ_pos : ∀ u ∈ U, Ψ u ∈ posYDomain n m)
    (hΨ_free : ∀ u ∈ U, ∀ j : Fin d, Ψ u (e (Sum.inr j)) = u j)
    (hΨ_H : ∀ u ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u) = 0)
    (hΨ_det : ∀ u ∈ U, evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) ≠ 0)
    (u₀ : Fin d → ℝ) (a : Fin d) (t₁ t₂ : ℝ)
    (hI_sub : ∀ t ∈ Ioo t₁ t₂, Function.update u₀ a t ∈ U)
    (f : MvPolynomial (PowerVar n m s) ℝ)
    (hTD0 : ∀ t ∈ Ioo t₁ t₂,
      evalPowerPolyVec exps (tangentDerivPoly exps e H a f) (Ψ (Function.update u₀ a t)) = 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo t₁ t₂) (hs₂ : s₂ ∈ Ioo t₁ t₂) :
    evalPowerPolyVec exps f (Ψ (Function.update u₀ a s₁)) =
      evalPowerPolyVec exps f (Ψ (Function.update u₀ a s₂)) := by
  let g : ℝ → ℝ := fun t ↦ evalPowerPolyVec exps f (Ψ (Function.update u₀ a t))
  have hg_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt g 0 t := by
    intro t ht
    let u := Function.update u₀ a t
    have huU : u ∈ U := hI_sub t ht
    obtain ⟨D, hD, hmul⟩ := hasDerivAt_evalPowerPolyVec_comp_chart exps e H hU huU
      (hΨ_diff u huU) (hΨ_pos u huU) hΨ_free hΨ_H a f
    rw [hTD0 t ht] at hmul
    have hD0 : D = 0 := (mul_eq_zero.mp hmul).resolve_left (hΨ_det u huU)
    rw [hD0] at hD
    have hEq : (fun τ ↦ evalPowerPolyVec exps f (Ψ (Function.update u a τ))) = g := by
      ext τ; simp [g, u]
    have hua : u a = t := Function.update_self a t u₀
    rwa [hEq, hua] at hD
  change g s₁ = g s₂
  refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ioo t₁ t₂) ?_ ?_ hs₁ hs₂
  · intro t ht
    exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hg_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (isOpen_Ioo.uniqueDiffWithinAt ht)]
    ext; simp

/-- Compactness of a single `x`-fiber inside `closure Q.toSet`. -/
lemma isCompact_fiber_closure_piece {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : SmoothPowerPiece (n := n) (m := m) exps d) (x₀ : Fin n → ℝ) :
    IsCompact (closure Q.toSet ∩ {z : Fin (n + m) → ℝ | xCoord z = x₀}) := by
  let Ibox : Fin (n + m) → Set ℝ :=
    Fin.addCases (fun i ↦ Icc (x₀ i) (x₀ i)) (fun _ ↦ Icc (1 / 2 : ℝ) 2)
  let box : Set (Fin (n + m) → ℝ) := Set.univ.pi Ibox
  have hbox_cpt : IsCompact box :=
    isCompact_univ_pi fun k ↦
      Fin.addCases (motive := fun k ↦ IsCompact (Ibox k))
        (fun i ↦ by simp only [Ibox, Fin.addCases_left]; exact isCompact_Icc)
        (fun j ↦ by simp only [Ibox, Fin.addCases_right]; exact isCompact_Icc) k
  have hcl : IsClosed (closure Q.toSet ∩ {z : Fin (n + m) → ℝ | xCoord z = x₀}) :=
    isClosed_closure.inter (isClosed_eq
      (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)) continuous_const)
  refine hbox_cpt.of_isClosed_subset hcl fun z ⟨hz_cl, hzx⟩ k _ ↦ ?_
  have hy_cl := mem_closedHalfTwo_of_mem_closure_powerBox Q.subset_powerBox hz_cl
  refine Fin.addCases (motive := fun t ↦ z t ∈ Ibox t) (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Ibox, Fin.addCases_left, mem_Icc]
    have hi : z (Fin.castAdd m i) = x₀ i := congrFun hzx i
    exact ⟨hi.ge, hi.le⟩
  · simp only [Ibox, Fin.addCases_right, mem_Icc]
    exact hy_cl j

/-- **Fiber Barrier Maximization**: if every free `y`-direction of `Q` annihilates `xCoord`, then
for every `z ∈ Q.toSet` there is a point `z_max ∈ Q.toSet` in the same `x`-fiber where every free
`y`-derivative of `boundaryBarrierPoly Q` vanishes. -/
theorem exists_fiber_critical_point {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : SmoothPowerPiece (n := n) (m := m) exps d)
    (hx_const : ∀ z ∈ Q.toSet, ∀ (a : Fin d), (∃ j : Fin m, Q.e (Sum.inr a) = Fin.natAdd n j) →
      ∀ i : Fin n,
        evalPowerPolyVec exps (tangentDerivPoly exps Q.e Q.H a (MvPolynomial.X (Sum.inl i))) z = 0)
    {z : Fin (n + m) → ℝ} (hz : z ∈ Q.toSet) :
    ∃ z_max ∈ Q.toSet, xCoord z_max = xCoord z ∧
      ∀ (a : Fin d), (∃ j : Fin m, Q.e (Sum.inr a) = Fin.natAdd n j) →
        evalPowerPolyVec exps
          (tangentDerivPoly exps Q.e Q.H a (boundaryBarrierPoly Q)) z_max = 0 := by
  let K : Set (Fin (n + m) → ℝ) :=
    closure Q.toSet ∩ {w : Fin (n + m) → ℝ | xCoord w = xCoord z}
  have hK_cpt : IsCompact K := isCompact_fiber_closure_piece Q (xCoord z)
  have hK_ne : K.Nonempty := ⟨z, subset_closure hz, rfl⟩
  have hK_pos : K ⊆ posYDomain n m := fun w hw j ↦ by
    linarith [(mem_closedHalfTwo_of_mem_closure_powerBox Q.subset_powerBox hw.1 j).1]
  have hφ_cont : ContinuousOn (evalPowerPolyVec exps (boundaryBarrierPoly Q)) K :=
    (continuousOn_evalPowerPolyVec exps (boundaryBarrierPoly Q)).mono hK_pos
  obtain ⟨z_max, hz_max_K, hz_max_isMax⟩ := hK_cpt.exists_isMaxOn hK_ne hφ_cont
  have hz_max_pos_val : 0 < evalPowerPolyVec exps (boundaryBarrierPoly Q) z_max :=
    lt_of_lt_of_le (eval_boundaryBarrierPoly_pos_of_mem Q hz)
      (hz_max_isMax ⟨subset_closure hz, rfl⟩)
  have hz_max_Q : z_max ∈ Q.toSet := by
    by_contra hnot
    have h0 := eval_boundaryBarrierPoly_eq_zero_of_closure_diff Q hz_max_K.1
      (by rw [hz_max_K.2]; exact hz.1.1) hnot
    linarith
  refine ⟨z_max, hz_max_Q, hz_max_K.2, fun a ha ↦ ?_⟩
  obtain ⟨Ψ, U, W_ch, hU_open, hW_ch_open, hu₀_U, hz_W_ch, hW_ch_pos, hΨ_an, hΨ_u₀,
    hΨ_props, _⟩ :=
    exists_analytic_chart_of_jacDet_ne_zero exps Q.e Q.H (Q.subset_posYDomain hz_max_Q)
      (Q.H_zero z_max hz_max_Q) (Q.det_ne_zero z_max hz_max_Q)
  obtain ⟨W_op, hW_op_open, hz_W_op, hW_op⟩ := Q.hopen z_max hz_max_Q
  let u₀ : Fin d → ℝ := fun b ↦ z_max (Q.e (Sum.inr b))
  have hΨ_u₀' : Ψ u₀ = z_max := hΨ_u₀
  let U₀ : Set (Fin d → ℝ) := U ∩ Ψ ⁻¹' W_op
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact Filter.inter_mem (hU_open.mem_nhds hu.1)
      ((hΨ_an u hu.1).differentiableAt.continuousAt.preimage_mem_nhds (hW_op_open.mem_nhds hu.2))
  have hu₀_U₀ : u₀ ∈ U₀ := ⟨hu₀_U, by simp only [mem_preimage, hΨ_u₀']; exact hz_W_op⟩
  have hΨ_Q : ∀ u ∈ U₀, Ψ u ∈ Q.toSet := fun u hu ↦
    hW_op (Ψ u) hu.2 (hΨ_props u hu.1).2.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₀_open u₀ hu₀_U₀
  have hI_sub : ∀ t ∈ Ioo (u₀ a - δ) (u₀ a + δ), Function.update u₀ a t ∈ U₀ := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro b
    by_cases hba : b = a
    · subst hba
      simp only [Function.update_self, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp only [Function.update_of_ne hba, dist_self]; exact hδ
  have hγ_x : ∀ t ∈ Ioo (u₀ a - δ) (u₀ a + δ),
      xCoord (Ψ (Function.update u₀ a t)) = xCoord z := fun t ht ↦ by
    rw [← hz_max_K.2]
    ext i
    have hu₀_in : u₀ a ∈ Ioo (u₀ a - δ) (u₀ a + δ) := ⟨by linarith, by linarith⟩
    have hconst := evalPowerPolyVec_const_on_slice_Ioo exps Q.e Q.H hU₀_open
      (fun u hu ↦ (hΨ_an u hu.1).differentiableAt)
      (fun u hu ↦ hW_ch_pos (hΨ_props u hu.1).1)
      (fun u hu ↦ (hΨ_props u hu.1).2.1)
      (fun u hu ↦ (hΨ_props u hu.1).2.2.1)
      (fun u hu ↦ (hΨ_props u hu.1).2.2.2)
      u₀ a (u₀ a - δ) (u₀ a + δ) hI_sub (MvPolynomial.X (Sum.inl i))
      (fun τ hτ ↦ hx_const _ (hΨ_Q _ (hI_sub τ hτ)) a ha i) ht hu₀_in
    have h1 : evalPowerPolyVec exps (MvPolynomial.X (Sum.inl i))
        (Ψ (Function.update u₀ a t)) = Ψ (Function.update u₀ a t) (Fin.castAdd m i) := by
      simp [evalPowerPolyVec_def, evalPowerPoly_def]
    have h2 : evalPowerPolyVec exps (MvPolynomial.X (Sum.inl i))
        (Ψ (Function.update u₀ a (u₀ a))) = z_max (Fin.castAdd m i) := by
      rw [Function.update_eq_self, hΨ_u₀']
      simp [evalPowerPolyVec_def, evalPowerPoly_def]
    simpa only [xCoord_def, h1, h2] using hconst
  have hloc_max : IsLocalMax (fun t ↦ evalPowerPolyVec exps (boundaryBarrierPoly Q)
      (Ψ (Function.update u₀ a t))) (u₀ a) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : u₀ a - δ < u₀ a)
      (by linarith : u₀ a < u₀ a + δ)) fun t ht ↦ ?_
    have hmemK : Ψ (Function.update u₀ a t) ∈ K :=
      ⟨subset_closure (hΨ_Q _ (hI_sub t ht)), hγ_x t ht⟩
    have hle : evalPowerPolyVec exps (boundaryBarrierPoly Q) (Ψ (Function.update u₀ a t)) ≤
        evalPowerPolyVec exps (boundaryBarrierPoly Q) z_max := hz_max_isMax hmemK
    dsimp only
    rwa [Function.update_eq_self, hΨ_u₀']
  obtain ⟨D, hD, hmul⟩ := hasDerivAt_evalPowerPolyVec_comp_chart exps Q.e Q.H hU₀_open hu₀_U₀
    (hΨ_an u₀ hu₀_U).differentiableAt (by rw [hΨ_u₀']; exact Q.subset_posYDomain hz_max_Q)
    (fun u hu ↦ (hΨ_props u hu.1).2.1) (fun u hu ↦ (hΨ_props u hu.1).2.2.1)
    a (boundaryBarrierPoly Q)
  have hD0 : D = 0 := hloc_max.hasDerivAt_eq_zero hD
  rw [hD0, mul_zero, hΨ_u₀'] at hmul
  exact hmul.symm

/-- **Real-Analytic Barrier Dichotomy**: if `Q_top` is a `d`-dimensional smooth sub-piece of `Q`
with the exact same `(c, e, H, ineqs)` on which some free `y`-direction `a` annihilates
`boundaryBarrierPoly Q`, then `Q_top.toSet = ∅`. -/
theorem empty_of_open_const_boundaryBarrierPoly {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : SmoothPowerPiece (n := n) (m := m) exps d)
    (extraEqs' : List (MvPolynomial (PowerVar n m s) ℝ))
    (hsub : ∀ f ∈ Q.extraEqs, f ∈ extraEqs')
    (hopen_top : ∀ z₀ ∈ smoothPieceSet exps Q.e Q.H extraEqs' Q.ineqs,
      ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₀ ∈ W ∧
        ∀ z ∈ W, (∀ r : Fin Q.c, evalPowerPolyVec exps (Q.H r) z = 0) →
          z ∈ smoothPieceSet exps Q.e Q.H extraEqs' Q.ineqs)
    (hx_const : ∀ z ∈ Q.toSet, ∀ (a : Fin d), (∃ j : Fin m, Q.e (Sum.inr a) = Fin.natAdd n j) →
      ∀ i : Fin n,
        evalPowerPolyVec exps (tangentDerivPoly exps Q.e Q.H a (MvPolynomial.X (Sum.inl i))) z = 0)
    (a : Fin d) (j_free : Fin m) (ha : Q.e (Sum.inr a) = Fin.natAdd n j_free)
    (hDφ0 : ∀ z ∈ smoothPieceSet exps Q.e Q.H extraEqs' Q.ineqs,
      evalPowerPolyVec exps (tangentDerivPoly exps Q.e Q.H a (boundaryBarrierPoly Q)) z = 0) :
    smoothPieceSet exps Q.e Q.H extraEqs' Q.ineqs = ∅ := by
  classical
  let V_top : Set (Fin (n + m) → ℝ) := smoothPieceSet exps Q.e Q.H extraEqs' Q.ineqs
  have hV_sub_Q : V_top ⊆ Q.toSet := fun z hz ↦
    ⟨hz.1, hz.2.1, fun f hf ↦ hz.2.2.1 f (hsub f hf), hz.2.2.2.1, hz.2.2.2.2⟩
  by_contra hne
  obtain ⟨z₁, hz₁_top⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hz₁_Q : z₁ ∈ Q.toSet := hV_sub_Q hz₁_top
  let φ := boundaryBarrierPoly Q
  let v₀ : ℝ := evalPowerPolyVec exps φ z₁
  have hv₀_pos : 0 < v₀ := eval_boundaryBarrierPoly_pos_of_mem Q hz₁_Q
  let S₁ : Set (Fin (n + m) → ℝ) :=
    {z ∈ Q.toSet | ∀ b : Fin d, b ≠ a → z (Q.e (Sum.inr b)) = z₁ (Q.e (Sum.inr b))}
  have hz₁_S₁ : z₁ ∈ S₁ := ⟨hz₁_Q, fun _ _ ↦ rfl⟩
  let C : Set (Fin (n + m) → ℝ) := connectedComponentIn S₁ z₁
  have hz₁_C : z₁ ∈ C := mem_connectedComponentIn hz₁_S₁
  have hC_sub_S₁ : C ⊆ S₁ := connectedComponentIn_subset S₁ z₁
  have hC_pre : IsPreconnected C := isPreconnected_connectedComponentIn
  let A : Set (Fin (n + m) → ℝ) :=
    {z ∈ C | ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z ∈ W ∧
      ∀ w ∈ W ∩ S₁, xCoord w = xCoord z₁ ∧ evalPowerPolyVec exps φ w = v₀}
  have hz₁_A : z₁ ∈ A := by
    refine ⟨hz₁_C, ?_⟩
    obtain ⟨Ψ, U, W_ch, hU_open, hW_ch_open, hu₁_U, hz₁_W_ch, hW_ch_pos, hΨ_an, hΨ_u₁,
      hΨ_props, hW_ch_inv⟩ :=
      exists_analytic_chart_of_jacDet_ne_zero exps Q.e Q.H (Q.subset_posYDomain hz₁_Q)
        (Q.H_zero z₁ hz₁_Q) (Q.det_ne_zero z₁ hz₁_Q)
    obtain ⟨W_top, hW_top_open, hz₁_W_top, hW_top⟩ := hopen_top z₁ hz₁_top
    let u₁ : Fin d → ℝ := fun b ↦ z₁ (Q.e (Sum.inr b))
    have hΨ_u₁' : Ψ u₁ = z₁ := hΨ_u₁
    let U₀ : Set (Fin d → ℝ) := U ∩ Ψ ⁻¹' W_top
    have hU₀_open : IsOpen U₀ := by
      rw [isOpen_iff_mem_nhds]
      intro u hu
      exact Filter.inter_mem (hU_open.mem_nhds hu.1)
        ((hΨ_an u hu.1).differentiableAt.continuousAt.preimage_mem_nhds
          (hW_top_open.mem_nhds hu.2))
    have hu₁_U₀ : u₁ ∈ U₀ := ⟨hu₁_U, by simp only [mem_preimage, hΨ_u₁']; exact hz₁_W_top⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₀_open u₁ hu₁_U₀
    have hI_sub : ∀ t ∈ Ioo (u₁ a - δ) (u₁ a + δ), Function.update u₁ a t ∈ U₀ := fun t ht ↦ by
      refine hball ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro b
      by_cases hba : b = a
      · subst hba
        simp only [Function.update_self, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · simp only [Function.update_of_ne hba, dist_self]; exact hδ
    let W : Set (Fin (n + m) → ℝ) :=
      W_ch ∩ W_top ∩ {w | w (Q.e (Sum.inr a)) ∈ Ioo (u₁ a - δ) (u₁ a + δ)}
    have hW_open : IsOpen W :=
      (hW_ch_open.inter hW_top_open).inter
        (isOpen_Ioo.preimage (continuous_apply (Q.e (Sum.inr a))))
    have hz₁_W : z₁ ∈ W := ⟨⟨hz₁_W_ch, hz₁_W_top⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨W, hW_open, hz₁_W, fun w ⟨hwW, hwS₁⟩ ↦ ?_⟩
    obtain ⟨_, hΨw⟩ := hW_ch_inv w hwW.1.1 (Q.H_zero w hwS₁.1)
    have huw : (fun b : Fin d ↦ w (Q.e (Sum.inr b))) =
        Function.update u₁ a (w (Q.e (Sum.inr a))) := by
      ext b
      by_cases hba : b = a
      · subst hba; simp
      · simp only [Function.update_of_ne hba, u₁]; exact hwS₁.2 b hba
    have hΨw' : Ψ (Function.update u₁ a (w (Q.e (Sum.inr a)))) = w := by rwa [← huw]
    have ht_mem : w (Q.e (Sum.inr a)) ∈ Ioo (u₁ a - δ) (u₁ a + δ) := hwW.2
    have ht₁_mem : u₁ a ∈ Ioo (u₁ a - δ) (u₁ a + δ) := ⟨by linarith, by linarith⟩
    have hΨ_top : ∀ u ∈ U₀, Ψ u ∈ V_top := fun u hu ↦
      hW_top (Ψ u) hu.2 (hΨ_props u hu.1).2.2.1
    constructor
    · ext i
      have hconst := evalPowerPolyVec_const_on_slice_Ioo exps Q.e Q.H hU₀_open
        (fun u hu ↦ (hΨ_an u hu.1).differentiableAt)
        (fun u hu ↦ hW_ch_pos (hΨ_props u hu.1).1)
        (fun u hu ↦ (hΨ_props u hu.1).2.1)
        (fun u hu ↦ (hΨ_props u hu.1).2.2.1)
        (fun u hu ↦ (hΨ_props u hu.1).2.2.2)
        u₁ a (u₁ a - δ) (u₁ a + δ) hI_sub (MvPolynomial.X (Sum.inl i))
        (fun τ hτ ↦ hx_const _ (hV_sub_Q (hΨ_top _ (hI_sub τ hτ))) a ⟨j_free, ha⟩ i)
        ht_mem ht₁_mem
      rw [hΨw', Function.update_eq_self, hΨ_u₁] at hconst
      simpa only [xCoord_def, evalPowerPolyVec_def, evalPowerPoly_def, MvPolynomial.eval_X,
        Sum.elim_inl] using hconst
    · have hconst := evalPowerPolyVec_const_on_slice_Ioo exps Q.e Q.H hU₀_open
        (fun u hu ↦ (hΨ_an u hu.1).differentiableAt)
        (fun u hu ↦ hW_ch_pos (hΨ_props u hu.1).1)
        (fun u hu ↦ (hΨ_props u hu.1).2.1)
        (fun u hu ↦ (hΨ_props u hu.1).2.2.1)
        (fun u hu ↦ (hΨ_props u hu.1).2.2.2)
        u₁ a (u₁ a - δ) (u₁ a + δ) hI_sub φ
        (fun τ hτ ↦ hDφ0 _ (hΨ_top _ (hI_sub τ hτ))) ht_mem ht₁_mem
      rwa [hΨw', Function.update_eq_self, hΨ_u₁] at hconst
  have hA_closed_in_C : ∀ z₂ ∈ C, z₂ ∉ A →
      ∃ W : Set (Fin (n + m) → ℝ), IsOpen W ∧ z₂ ∈ W ∧ Disjoint W A := by
    intro z₂ hz₂_C hz₂_notA
    by_contra hcl
    push Not at hcl
    have hz₂_S₁ : z₂ ∈ S₁ := hC_sub_S₁ hz₂_C
    have hz₂_Q : z₂ ∈ Q.toSet := hz₂_S₁.1
    obtain ⟨Ψ, U, W_ch, hU_open, hW_ch_open, hu₂_U, hz₂_W_ch, hW_ch_pos, hΨ_an, hΨ_u₂,
      hΨ_props, hW_ch_inv⟩ :=
      exists_analytic_chart_of_jacDet_ne_zero exps Q.e Q.H (Q.subset_posYDomain hz₂_Q)
        (Q.H_zero z₂ hz₂_Q) (Q.det_ne_zero z₂ hz₂_Q)
    obtain ⟨W_op, hW_op_open, hz₂_W_op, hW_op⟩ := Q.hopen z₂ hz₂_Q
    let u₂ : Fin d → ℝ := fun b ↦ z₂ (Q.e (Sum.inr b))
    have hΨ_u₂' : Ψ u₂ = z₂ := hΨ_u₂
    let U₀ : Set (Fin d → ℝ) := U ∩ Ψ ⁻¹' W_op
    have hU₀_open : IsOpen U₀ := by
      rw [isOpen_iff_mem_nhds]
      intro u hu
      exact Filter.inter_mem (hU_open.mem_nhds hu.1)
        ((hΨ_an u hu.1).differentiableAt.continuousAt.preimage_mem_nhds
          (hW_op_open.mem_nhds hu.2))
    have hu₂_U₀ : u₂ ∈ U₀ := ⟨hu₂_U, by simp only [mem_preimage, hΨ_u₂']; exact hz₂_W_op⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₀_open u₂ hu₂_U₀
    let I : Set ℝ := Ioo (u₂ a - δ) (u₂ a + δ)
    have hI_sub : ∀ t ∈ I, Function.update u₂ a t ∈ U₀ := fun t ht ↦ by
      refine hball ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro b
      by_cases hba : b = a
      · subst hba
        simp only [Function.update_self, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · simp only [Function.update_of_ne hba, dist_self]; exact hδ
    let W₀ : Set (Fin (n + m) → ℝ) :=
      W_ch ∩ W_op ∩ {w | w (Q.e (Sum.inr a)) ∈ I}
    have hW₀_open : IsOpen W₀ :=
      (hW_ch_open.inter hW_op_open).inter
        (isOpen_Ioo.preimage (continuous_apply (Q.e (Sum.inr a))))
    have hz₂_W₀ : z₂ ∈ W₀ := ⟨⟨hz₂_W_ch, hz₂_W_op⟩, ⟨by linarith, by linarith⟩⟩
    have hne_W₀ : (W₀ ∩ A).Nonempty :=
      Set.not_disjoint_iff_nonempty_inter.mp (hcl W₀ hW₀_open hz₂_W₀)
    obtain ⟨z₃, hz₃_W₀, hz₃_C, W₃, hW₃_open, hz₃_W₃, hW₃⟩ := hne_W₀
    let γ : ℝ → Fin (n + m) → ℝ := fun t ↦ Ψ (Function.update u₂ a t)
    have hγ_S₁ : ∀ t ∈ I, γ t ∈ S₁ := fun t ht ↦ by
      have hQ := hW_op (γ t) (hI_sub t ht).2 (hΨ_props _ (hI_sub t ht).1).2.2.1
      refine ⟨hQ, fun b hba ↦ ?_⟩
      dsimp only [γ]
      rw [(hΨ_props _ (hI_sub t ht).1).2.1 b, Function.update_of_ne hba]
      exact hz₂_S₁.2 b hba
    let t₃ : ℝ := z₃ (Q.e (Sum.inr a))
    have ht₃_I : t₃ ∈ I := hz₃_W₀.2
    have hγ_t₃ : γ t₃ = z₃ := by
      have hz₃_S₁ : z₃ ∈ S₁ := hC_sub_S₁ hz₃_C
      obtain ⟨_, hΨ₃⟩ := hW_ch_inv z₃ hz₃_W₀.1.1 (Q.H_zero z₃ hz₃_S₁.1)
      have hu₃ : (fun b : Fin d ↦ z₃ (Q.e (Sum.inr b))) = Function.update u₂ a t₃ := by
        ext b
        by_cases hba : b = a
        · subst hba; simp [t₃]
        · simp only [Function.update_of_ne hba, u₂]
          rw [hz₃_S₁.2 b hba, hz₂_S₁.2 b hba]
      dsimp only [γ]
      rwa [← hu₃]
    let g : ℝ → ℝ := fun t ↦ evalPowerPolyVec exps φ (γ t) - v₀
    have hg_an : AnalyticOnNhd ℝ g I := fun t ht ↦ by
      have hupd : AnalyticAt ℝ (fun τ : ℝ ↦ Function.update u₂ a τ) t := by
        have hEq : (fun τ : ℝ ↦ Function.update u₂ a τ) =
            fun τ ↦ u₂ + (τ - u₂ a) • Pi.single a (1 : ℝ) := by
          ext τ b
          by_cases hba : b = a
          · subst hba; simp [Pi.single_eq_same]
          · simp [Function.update_of_ne hba, Pi.single_eq_of_ne hba]
        rw [hEq]
        exact analyticAt_const.add
          ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
      have hΨγ : AnalyticAt ℝ γ t :=
        (hΨ_an _ (hI_sub t ht).1).comp_of_eq hupd rfl
      have hφ_an :=
        analyticAt_evalPowerPolyVec exps φ (hW_ch_pos (hΨ_props _ (hI_sub t ht).1).1)
      exact (hφ_an.comp_of_eq hΨγ rfl).sub analyticAt_const
    have hg_ev : g =ᶠ[𝓝 t₃] 0 := by
      have hγ_cont : ContinuousAt γ t₃ := by
        have hupd_cont : ContinuousAt (fun τ : ℝ ↦ Function.update u₂ a τ) t₃ := by
          have hEq : (fun τ : ℝ ↦ Function.update u₂ a τ) =
              fun τ ↦ u₂ + (τ - u₂ a) • Pi.single a (1 : ℝ) := by
            ext τ b
            by_cases hba : b = a
            · subst hba; simp [Pi.single_eq_same]
            · simp [Function.update_of_ne hba, Pi.single_eq_of_ne hba]
          rw [hEq]; fun_prop
        exact (hΨ_an _ (hI_sub t₃ ht₃_I).1).differentiableAt.continuousAt.comp hupd_cont
      have hnhd : I ∩ γ ⁻¹' W₃ ∈ 𝓝 t₃ :=
        Filter.inter_mem (isOpen_Ioo.mem_nhds ht₃_I)
          (hγ_cont.preimage_mem_nhds (by rw [hγ_t₃]; exact hW₃_open.mem_nhds hz₃_W₃))
      filter_upwards [hnhd] with t ⟨htI, htW₃⟩
      have hEq := (hW₃ (γ t) ⟨htW₃, hγ_S₁ t htI⟩).2
      simp [g, hEq]
    have hg0 : ∀ t ∈ I, g t = 0 := fun t ht ↦
      hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo ht₃_I hg_ev ht
    refine hz₂_notA ⟨hz₂_C, W₀, hW₀_open, hz₂_W₀, fun w ⟨hwW₀, hwS₁⟩ ↦ ?_⟩
    obtain ⟨_, hΨw⟩ := hW_ch_inv w hwW₀.1.1 (Q.H_zero w hwS₁.1)
    have huw : (fun b : Fin d ↦ w (Q.e (Sum.inr b))) =
        Function.update u₂ a (w (Q.e (Sum.inr a))) := by
      ext b
      by_cases hba : b = a
      · subst hba; simp
      · simp only [Function.update_of_ne hba, u₂]
        rw [hwS₁.2 b hba, hz₂_S₁.2 b hba]
    have hγw : γ (w (Q.e (Sum.inr a))) = w := by dsimp only [γ]; rwa [← huw]
    have htI : w (Q.e (Sum.inr a)) ∈ I := hwW₀.2
    constructor
    · have hz₃_x : xCoord z₃ = xCoord z₁ := (hW₃ z₃ ⟨hz₃_W₃, hC_sub_S₁ hz₃_C⟩).1
      rw [← hz₃_x, ← hγ_t₃, ← hγw]
      ext i
      have hconst := evalPowerPolyVec_const_on_slice_Ioo exps Q.e Q.H hU₀_open
        (fun u hu ↦ (hΨ_an u hu.1).differentiableAt)
        (fun u hu ↦ hW_ch_pos (hΨ_props u hu.1).1)
        (fun u hu ↦ (hΨ_props u hu.1).2.1)
        (fun u hu ↦ (hΨ_props u hu.1).2.2.1)
        (fun u hu ↦ (hΨ_props u hu.1).2.2.2)
        u₂ a (u₂ a - δ) (u₂ a + δ) hI_sub (MvPolynomial.X (Sum.inl i))
        (fun τ hτ ↦ hx_const _ (hγ_S₁ τ hτ).1 a ⟨j_free, ha⟩ i) htI ht₃_I
      simpa only [xCoord_def, γ, evalPowerPolyVec_def, evalPowerPoly_def, MvPolynomial.eval_X,
        Sum.elim_inl] using hconst
    · have h0 := hg0 _ htI
      dsimp only [g] at h0
      rw [hγw] at h0
      linarith
  have hC_sub_A : C ⊆ A := by
    let U₁ : Set (Fin (n + m) → ℝ) :=
      ⋃ z : A, (z.property.2).choose
    have hU₁_open : IsOpen U₁ := isOpen_iUnion fun z ↦ (z.property.2).choose_spec.1
    have hA_sub_U₁ : A ⊆ U₁ := fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hz⟩, (hz.2).choose_spec.2.1⟩
    have hU₁_cap_C : U₁ ∩ C ⊆ A := fun w ⟨hwU₁, hwC⟩ ↦ by
      obtain ⟨⟨z, hz⟩, hwWz⟩ := mem_iUnion.mp hwU₁
      exact ⟨hwC, (hz.2).choose, (hz.2).choose_spec.1, hwWz, (hz.2).choose_spec.2.2⟩
    let U₂ : Set (Fin (n + m) → ℝ) :=
      ⋃ z : {w // w ∈ C ∧ w ∉ A}, (hA_closed_in_C z.val z.property.1 z.property.2).choose
    have hU₂_open : IsOpen U₂ :=
      isOpen_iUnion fun z ↦ (hA_closed_in_C z.val z.property.1 z.property.2).choose_spec.1
    have hU₂_disj : Disjoint U₂ A := by
      rw [Set.disjoint_iUnion_left]
      exact fun z ↦ (hA_closed_in_C z.val z.property.1 z.property.2).choose_spec.2.2
    intro z hzC
    by_contra hz_notA
    have hC_cov : C ⊆ U₁ ∪ U₂ := fun w hwC ↦ by
      by_cases hwA : w ∈ A
      · exact Or.inl (hA_sub_U₁ hwA)
      · exact Or.inr (mem_iUnion.mpr
          ⟨⟨w, hwC, hwA⟩, (hA_closed_in_C w hwC hwA).choose_spec.2.1⟩)
    have hne₁ : (C ∩ U₁).Nonempty := ⟨z₁, hz₁_C, hA_sub_U₁ hz₁_A⟩
    have hne₂ : (C ∩ U₂).Nonempty :=
      ⟨z, hzC, mem_iUnion.mpr ⟨⟨z, hzC, hz_notA⟩, (hA_closed_in_C z hzC hz_notA).choose_spec.2.1⟩⟩
    obtain ⟨w, hwC, hwU₁, hwU₂⟩ := hC_pre U₁ U₂ hU₁_open hU₂_open hC_cov hne₁ hne₂
    exact Set.disjoint_left.mp hU₂_disj hwU₂ (hU₁_cap_C ⟨hwU₁, hwC⟩)
  have hC_const : ∀ z ∈ C, xCoord z = xCoord z₁ ∧ evalPowerPolyVec exps φ z = v₀ := fun z hzC ↦ by
    obtain ⟨_, W, _, hzW, hW⟩ := hC_sub_A hzC
    exact hW z ⟨hzW, hC_sub_S₁ hzC⟩
  let T : Set ℝ := (fun z : Fin (n + m) → ℝ ↦ z (Q.e (Sum.inr a))) '' C
  have hT_ne : T.Nonempty := ⟨z₁ (Q.e (Sum.inr a)), z₁, hz₁_C, rfl⟩
  have hT_bdd : BddAbove T := ⟨2, by
    rintro _ ⟨z, hzC, rfl⟩
    rw [ha]
    exact ((Q.subset_powerBox (hC_sub_S₁ hzC).1).2 j_free).2.le⟩
  let t_sup : ℝ := sSup T
  have hseq : ∀ k : ℕ, ∃ z ∈ C, t_sup - 1 / ((k : ℝ) + 1) < z (Q.e (Sum.inr a)) := fun k ↦ by
    have hlt : t_sup - 1 / ((k : ℝ) + 1) < t_sup := by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨t, ⟨z, hzC, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hT_ne hlt
    exact ⟨z, hzC, ht⟩
  choose seq hseq_C hseq_gt using hseq
  let K : Set (Fin (n + m) → ℝ) :=
    closure Q.toSet ∩ {w : Fin (n + m) → ℝ | xCoord w = xCoord z₁}
  have hK_cpt : IsCompact K := isCompact_fiber_closure_piece Q (xCoord z₁)
  have hseq_K : ∀ k, seq k ∈ K := fun k ↦
    ⟨subset_closure (hC_sub_S₁ (hseq_C k)).1, (hC_const (seq k) (hseq_C k)).1⟩
  obtain ⟨z_inf, hz_inf_K, ψ, hψ_mono, hψ_lim⟩ := hK_cpt.tendsto_subseq hseq_K
  have hcoord_lim : Tendsto (fun k ↦ seq (ψ k) (Q.e (Sum.inr a))) atTop
      (𝓝 (z_inf (Q.e (Sum.inr a)))) :=
    ((continuous_apply (Q.e (Sum.inr a))).tendsto z_inf).comp hψ_lim
  have ht_sup_eq : z_inf (Q.e (Sum.inr a)) = t_sup := by
    have hle : ∀ k, seq (ψ k) (Q.e (Sum.inr a)) ≤ t_sup := fun k ↦
      le_csSup hT_bdd ⟨seq (ψ k), hseq_C (ψ k), rfl⟩
    have hge : ∀ k, t_sup - 1 / ((ψ k : ℝ) + 1) ≤ seq (ψ k) (Q.e (Sum.inr a)) := fun k ↦
      (hseq_gt (ψ k)).le
    have hlow_lim : Tendsto (fun k : ℕ ↦ t_sup - 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 t_sup) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.comp hψ_mono.tendsto_atTop
      simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := t_sup)).sub h2
    exact le_antisymm (le_of_tendsto hcoord_lim (Filter.Eventually.of_forall hle))
      (le_of_tendsto_of_tendsto hlow_lim hcoord_lim (Filter.Eventually.of_forall hge))
  have hz_inf_pos : z_inf ∈ posYDomain n m := fun j ↦ by
    linarith [(mem_closedHalfTwo_of_mem_closure_powerBox Q.subset_powerBox hz_inf_K.1 j).1]
  have hφ_inf : evalPowerPolyVec exps φ z_inf = v₀ := by
    have hlim_φ : Tendsto (fun k ↦ evalPowerPolyVec exps φ (seq (ψ k))) atTop
        (𝓝 (evalPowerPolyVec exps φ z_inf)) :=
      ((differentiableAt_evalPowerPolyVec exps φ hz_inf_pos).continuousAt.tendsto).comp hψ_lim
    have hconst_φ : (fun k ↦ evalPowerPolyVec exps φ (seq (ψ k))) = fun _ ↦ v₀ :=
      funext fun k ↦ (hC_const (seq (ψ k)) (hseq_C (ψ k))).2
    rw [hconst_φ] at hlim_φ
    exact tendsto_nhds_unique hlim_φ tendsto_const_nhds
  have hz_inf_Q : z_inf ∈ Q.toSet := by
    by_contra hnot
    have h0 := eval_boundaryBarrierPoly_eq_zero_of_closure_diff Q hz_inf_K.1
      (by rw [hz_inf_K.2]; exact hz₁_Q.1.1) hnot
    linarith
  have hz_inf_S₁ : z_inf ∈ S₁ := by
    refine ⟨hz_inf_Q, fun b hba ↦ ?_⟩
    have hlim_b : Tendsto (fun k ↦ seq (ψ k) (Q.e (Sum.inr b))) atTop
        (𝓝 (z_inf (Q.e (Sum.inr b)))) :=
      ((continuous_apply (Q.e (Sum.inr b))).tendsto z_inf).comp hψ_lim
    have hconst_b : (fun k ↦ seq (ψ k) (Q.e (Sum.inr b))) = fun _ ↦ z₁ (Q.e (Sum.inr b)) :=
      funext fun k ↦ (hC_sub_S₁ (hseq_C (ψ k))).2 b hba
    rw [hconst_b] at hlim_b
    exact tendsto_nhds_unique hlim_b tendsto_const_nhds
  obtain ⟨Ψ, U, W_ch, hU_open, hW_ch_open, hu_inf_U, hz_inf_W_ch, _, hΨ_an, hΨ_u_inf,
    hΨ_props, hW_ch_inv⟩ :=
    exists_analytic_chart_of_jacDet_ne_zero exps Q.e Q.H (Q.subset_posYDomain hz_inf_Q)
      (Q.H_zero z_inf hz_inf_Q) (Q.det_ne_zero z_inf hz_inf_Q)
  obtain ⟨W_op, hW_op_open, hz_inf_W_op, hW_op⟩ := Q.hopen z_inf hz_inf_Q
  let u_inf : Fin d → ℝ := fun b ↦ z_inf (Q.e (Sum.inr b))
  have hΨ_u_inf' : Ψ u_inf = z_inf := hΨ_u_inf
  let U₀ : Set (Fin d → ℝ) := U ∩ Ψ ⁻¹' W_op
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact Filter.inter_mem (hU_open.mem_nhds hu.1)
      ((hΨ_an u hu.1).differentiableAt.continuousAt.preimage_mem_nhds (hW_op_open.mem_nhds hu.2))
  have hu_inf_U₀ : u_inf ∈ U₀ :=
    ⟨hu_inf_U, by simp only [mem_preimage, hΨ_u_inf']; exact hz_inf_W_op⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₀_open u_inf hu_inf_U₀
  let I : Set ℝ := Ioo (t_sup - δ) (t_sup + δ)
  let γ : ℝ → Fin (n + m) → ℝ := fun t ↦ Ψ (Function.update u_inf a t)
  have hI_sub : ∀ t ∈ I, Function.update u_inf a t ∈ U₀ := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro b
    by_cases hba : b = a
    · subst hba
      simp only [Function.update_self, Real.dist_eq, abs_lt, u_inf, ht_sup_eq]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp only [Function.update_of_ne hba, dist_self]; exact hδ
  have hγ_S₁ : γ '' I ⊆ S₁ := by
    rintro _ ⟨t, ht, rfl⟩
    have hQ := hW_op (γ t) (hI_sub t ht).2 (hΨ_props _ (hI_sub t ht).1).2.2.1
    refine ⟨hQ, fun b hba ↦ ?_⟩
    dsimp only [γ]
    rw [(hΨ_props _ (hI_sub t ht).1).2.1 b, Function.update_of_ne hba]
    exact hz_inf_S₁.2 b hba
  have hγ_cont : ContinuousOn γ I := fun t ht ↦ by
    have hupd : ContinuousAt (fun τ : ℝ ↦ Function.update u_inf a τ) t := by
      have hEq : (fun τ : ℝ ↦ Function.update u_inf a τ) =
          fun τ ↦ u_inf + (τ - u_inf a) • Pi.single a (1 : ℝ) := by
        ext τ b
        by_cases hba : b = a
        · subst hba; simp [Pi.single_eq_same]
        · simp [Function.update_of_ne hba, Pi.single_eq_of_ne hba]
      rw [hEq]; fun_prop
    exact ((hΨ_an _ (hI_sub t ht).1).differentiableAt.continuousAt.comp hupd).continuousWithinAt
  have hγ_pre : IsPreconnected (γ '' I) := isPreconnected_Ioo.image γ hγ_cont
  have hev_W : ∀ᶠ k in atTop, seq (ψ k) ∈ W_ch ∧ seq (ψ k) (Q.e (Sum.inr a)) ∈ I :=
    (hψ_lim.eventually (hW_ch_open.mem_nhds hz_inf_W_ch)).and
      (hcoord_lim.eventually (isOpen_Ioo.mem_nhds
        (by rw [ht_sup_eq]; exact ⟨by linarith, by linarith⟩)))
  obtain ⟨k₀, hk₀_W, hk₀_I⟩ := hev_W.exists
  have hseq_eq_γ : γ (seq (ψ k₀) (Q.e (Sum.inr a))) = seq (ψ k₀) := by
    obtain ⟨_, hΨk⟩ := hW_ch_inv _ hk₀_W (Q.H_zero _ (hC_sub_S₁ (hseq_C (ψ k₀))).1)
    have huk : (fun b : Fin d ↦ seq (ψ k₀) (Q.e (Sum.inr b))) =
        Function.update u_inf a (seq (ψ k₀) (Q.e (Sum.inr a))) := by
      ext b
      by_cases hba : b = a
      · subst hba; simp
      · simp only [Function.update_of_ne hba, u_inf]
        rw [(hC_sub_S₁ (hseq_C (ψ k₀))).2 b hba, hz_inf_S₁.2 b hba]
    dsimp only [γ]
    rwa [← huk]
  have hγ_sub_C : γ '' I ⊆ C := by
    have hcomp_eq : C = connectedComponentIn S₁ (seq (ψ k₀)) :=
      connectedComponentIn_eq (hseq_C (ψ k₀))
    rw [hcomp_eq]
    exact hγ_pre.subset_connectedComponentIn ⟨_, hk₀_I, hseq_eq_γ⟩ hγ_S₁
  have hgt_mem : γ (t_sup + δ / 2) ∈ C :=
    hγ_sub_C ⟨t_sup + δ / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hcoord_gt : γ (t_sup + δ / 2) (Q.e (Sum.inr a)) = t_sup + δ / 2 := by
    have h1 := (hΨ_props _ (hI_sub (t_sup + δ / 2) ⟨by linarith, by linarith⟩).1).2.1 a
    simpa only [γ, Function.update_self] using h1
  have hle_sup : t_sup + δ / 2 ≤ t_sup := by
    rw [← hcoord_gt]
    exact le_csSup hT_bdd ⟨γ (t_sup + δ / 2), hgt_mem, rfl⟩
  linarith

/-! ### 4. Nonsingular-in-`y` Piece Decomposition -/

/-- A `SmoothPowerPiece` equipped with `m` selected defining equations `piece.H (rowEmb a)` whose
`m × m` `y`-Jacobian determinant is nowhere zero on `piece.toSet`. -/
structure NonsingYPowerPiece {n m s : ℕ} (exps : Fin s → ℝ) (d : ℕ) where
  /-- Underlying smooth power manifold piece. -/
  piece : SmoothPowerPiece (n := n) (m := m) exps d
  /-- Selection of `m` defining equations from `piece.H`. -/
  rowEmb : Fin m → Fin piece.c
  /-- Nonvanishing of the `m × m` `y`-Jacobian determinant of the selected equations on `piece`. -/
  hyDet : ∀ z ∈ piece.toSet,
    evalPowerPolyVec exps (yJacDetPoly exps (fun a ↦ piece.H (rowEmb a))) z ≠ 0

/-- The `m` selected `y`-nonsingular defining equations of a `NonsingYPowerPiece`. -/
def NonsingYPowerPiece.h {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : NonsingYPowerPiece (n := n) (m := m) exps d) :
    Fin m → MvPolynomial (PowerVar n m s) ℝ :=
  fun a ↦ Q.piece.H (Q.rowEmb a)

lemma NonsingYPowerPiece.h_def {n m s d : ℕ} {exps : Fin s → ℝ}
    (Q : NonsingYPowerPiece (n := n) (m := m) exps d) :
    Q.h = fun a ↦ Q.piece.H (Q.rowEmb a) := rfl

/-- Cast the dimension index of a `NonsingYPowerPiece`. -/
def NonsingYPowerPiece.castDim {n m s d₁ d₂ : ℕ} {exps : Fin s → ℝ} (h : d₁ = d₂)
    (Q : NonsingYPowerPiece (n := n) (m := m) exps d₁) :
    NonsingYPowerPiece (n := n) (m := m) exps d₂ :=
  h ▸ Q

lemma NonsingYPowerPiece.castDim_def {n m s d₁ d₂ : ℕ} {exps : Fin s → ℝ} (h : d₁ = d₂)
    (Q : NonsingYPowerPiece (n := n) (m := m) exps d₁) :
    Q.castDim h = h ▸ Q := rfl

@[simp] lemma NonsingYPowerPiece.castDim_toSet {n m s d₁ d₂ : ℕ} {exps : Fin s → ℝ} (h : d₁ = d₂)
    (Q : NonsingYPowerPiece (n := n) (m := m) exps d₁) :
    (Q.castDim h).piece.toSet = Q.piece.toSet := by
  subst h; rfl

lemma exists_fin_nonsingY_empty {n m s : ℕ} {exps : Fin s → ℝ} :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      (∅ : Set (Fin n → ℝ)) = ⋃ a, xCoord '' (Q a).piece.toSet :=
  ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a, by simp⟩

lemma exists_fin_nonsingY_union {n m s : ℕ} {exps : Fin s → ℝ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      S₁ = ⋃ a, xCoord '' (Q a).piece.toSet)
    (h₂ : ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      S₂ = ⋃ a, xCoord '' (Q a).piece.toSet) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      S₁ ∪ S₂ = ⋃ a, xCoord '' (Q a).piece.toSet := by
  rcases h₁ with ⟨N₁, dim₁, Q₁, hS₁⟩
  rcases h₂ with ⟨N₂, dim₂, Q₂, hS₂⟩
  let Q : ∀ k : Fin (N₁ + N₂), NonsingYPowerPiece (n := n) (m := m) exps
      (Fin.addCases dim₁ dim₂ k) :=
    Fin.addCases (motive := fun k ↦ NonsingYPowerPiece exps (Fin.addCases dim₁ dim₂ k))
      (fun i ↦ (Q₁ i).castDim (by simp only [Fin.addCases_left]))
      (fun j ↦ (Q₂ j).castDim (by simp only [Fin.addCases_right]))
  refine ⟨N₁ + N₂, Fin.addCases dim₁ dim₂, Q, ?_⟩
  rw [hS₁, hS₂]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨Fin.castAdd N₂ a, by
        simpa only [Q, Fin.addCases_left, NonsingYPowerPiece.castDim_toSet] using ha⟩
    · exact ⟨Fin.natAdd N₁ b, by
        simpa only [Q, Fin.addCases_right, NonsingYPowerPiece.castDim_toSet] using hb⟩
  · rintro ⟨k, hk⟩
    refine Fin.addCases
      (motive := fun t ↦ x ∈ xCoord '' (Q t).piece.toSet →
        (∃ a, x ∈ xCoord '' (Q₁ a).piece.toSet) ∨ ∃ b, x ∈ xCoord '' (Q₂ b).piece.toSet)
      (fun a ha ↦ Or.inl ⟨a, by
        simpa only [Q, Fin.addCases_left, NonsingYPowerPiece.castDim_toSet] using ha⟩)
      (fun b hb ↦ Or.inr ⟨b, by
        simpa only [Q, Fin.addCases_right, NonsingYPowerPiece.castDim_toSet] using hb⟩) k hk

lemma exists_fin_nonsingY_iUnion {n m s M : ℕ} {exps : Fin s → ℝ}
    {S : Fin M → Set (Fin n → ℝ)}
    (hS : ∀ k : Fin M, ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      S k = ⋃ a, xCoord '' (Q a).piece.toSet) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      (⋃ k : Fin M, S k) = ⋃ a, xCoord '' (Q a).piece.toSet := by
  induction M with
  | zero =>
    simpa only [iUnion_of_empty] using exists_fin_nonsingY_empty (exps := exps)
  | succ M ih =>
    have hunion := exists_fin_nonsingY_union
      (ih (S := fun k : Fin M ↦ S k.castSucc) fun k ↦ hS k.castSucc) (hS (Fin.last M))
    rcases hunion with ⟨N, dim, Q, hEq⟩
    refine ⟨N, dim, Q, ?_⟩
    rw [← hEq]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact Fin.lastCases
        (motive := fun t ↦ x ∈ S t → (∃ a : Fin M, x ∈ S a.castSucc) ∨ x ∈ S (Fin.last M))
        (fun h ↦ Or.inr h) (fun a ha ↦ Or.inl ⟨a, ha⟩) k hk
    · rintro (⟨a, ha⟩ | hlast)
      · exact ⟨a.castSucc, ha⟩
      · exact ⟨Fin.last M, hlast⟩

lemma exists_fin_nonsingY_iUnion_finite {n m s : ℕ} {exps : Fin s → ℝ}
    {ι : Type} [Finite ι] {S : ι → Set (Fin n → ℝ)}
    (hS : ∀ k : ι, ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      S k = ⋃ a, xCoord '' (Q a).piece.toSet) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      (⋃ k : ι, S k) = ⋃ a, xCoord '' (Q a).piece.toSet := by
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨N, dim, Q, hEq⟩ :=
    exists_fin_nonsingY_iUnion (S := fun k : Fin M ↦ S (e.symm k)) fun k ↦ hS (e.symm k)
  refine ⟨N, dim, Q, ?_⟩
  rw [← hEq]
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, by simpa only [Equiv.symm_apply_apply] using hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩⟩

/-- **Piece A Main Theorem (Smooth Piece Form)**: the `x`-projection of any `SmoothPowerPiece`
equals a finite union of `x`-projections of `NonsingYPowerPiece`s. -/
theorem exists_nonsingular_y_decomp_piece {n m s d : ℕ} (exps : Fin s → ℝ)
    (P : SmoothPowerPiece (n := n) (m := m) exps d) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      xCoord '' P.toSet = ⋃ a : Fin N, xCoord '' (Q a).piece.toSet := by
  classical
  revert P
  induction d using Nat.strong_induction_on with
  | _ d ih_d =>
    intro P
    let IdxFull := Fin m → Fin P.c
    let SFull : IdxFull → Set (Fin (n + m) → ℝ) := fun rowEmb ↦
      (P.addIneqs [(yJacMinorPoly exps P.H rowEmb id) ^ 2]).toSet
    have hFull_ok : ∃ (N : ℕ) (dim : Fin N → ℕ)
        (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
        (⋃ rowEmb : IdxFull, xCoord '' SFull rowEmb) =
          ⋃ a, xCoord '' (Q a).piece.toSet := by
      refine exists_fin_nonsingY_iUnion_finite (S := fun rowEmb : IdxFull ↦
        xCoord '' SFull rowEmb) fun rowEmb ↦ ?_
      let P_row := P.addIneqs [(yJacMinorPoly exps P.H rowEmb id) ^ 2]
      have hyDet : ∀ z ∈ P_row.toSet,
          evalPowerPolyVec exps (yJacDetPoly exps (fun a ↦ P_row.H (rowEmb a))) z ≠ 0 := by
        intro z hz
        have hsq : 0 < evalPowerPolyVec exps ((yJacMinorPoly exps P.H rowEmb id) ^ 2) z :=
          ((P.addIneqs_toSet _).subset hz).2 _ List.mem_cons_self
        rw [evalPowerPolyVec_pow] at hsq
        intro h0
        have hH : P_row.H = P.H := rfl
        have h0' : evalPowerPolyVec exps (yJacMinorPoly exps P.H rowEmb id) z = 0 := by
          simpa only [hH, yJacDetPoly_def, yJacMinorPoly_def, id_eq] using h0
        rw [h0'] at hsq
        norm_num at hsq
      refine ⟨1, fun _ ↦ d, fun _ ↦ ⟨P_row, rowEmb, hyDet⟩, (iUnion_const _).symm⟩
    let IdxDrop := Σ (r : Fin m), (Fin r.val → Fin P.c) × (Fin r.val → Fin m)
    let SDrop : IdxDrop → Set (Fin (n + m) → ℝ) := fun idx ↦
      (P.addIneqs [(yJacMinorPoly exps P.H idx.2.1 idx.2.2) ^ 2]).toSet ∩
        {z | ∀ p ∈ allYJacMinorPolys exps P.H (idx.1.val + 1), evalPowerPolyVec exps p z = 0}
    have hDrop_ok : ∃ (N : ℕ) (dim : Fin N → ℕ)
        (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
        (⋃ idx : IdxDrop, xCoord '' SDrop idx) =
          ⋃ a, xCoord '' (Q a).piece.toSet := by
      refine exists_fin_nonsingY_iUnion_finite (S := fun idx : IdxDrop ↦
        xCoord '' SDrop idx) fun idx ↦ ?_
      rcases idx with ⟨r, rowEmb, colEmb⟩
      let P_sub := P.addIneqs [(yJacMinorPoly exps P.H rowEmb colEmb) ^ 2]
      obtain ⟨ex₁, hop₁, N₁, dim₁, Q₁, _, hdim₁, hEq₁⟩ :=
        exists_smoothDecomp_piece exps P_sub (allYJacMinorPolys exps P.H (r.val + 1))
      let P_top : SmoothPowerPiece (n := n) (m := m) exps d :=
        ⟨P_sub.c, P_sub.e, P_sub.H, ex₁, P_sub.ineqs, hop₁⟩
      have hP_top_sub : P_top.toSet ⊆ SDrop ⟨r, rowEmb, colEmb⟩ := by
        intro z hz
        rw [show SDrop ⟨r, rowEmb, colEmb⟩ =
          P_sub.toSet ∩ {z | ∀ p ∈ allYJacMinorPolys exps P.H (r.val + 1),
            evalPowerPolyVec exps p z = 0} from rfl, hEq₁]
        exact Or.inl hz
      have hQ₁_ok : ∃ (N : ℕ) (dim : Fin N → ℕ)
          (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
          (⋃ a : Fin N₁, xCoord '' (Q₁ a).toSet) = ⋃ a, xCoord '' (Q a).piece.toSet :=
        exists_fin_nonsingY_iUnion (S := fun a : Fin N₁ ↦ xCoord '' (Q₁ a).toSet)
          fun a ↦ ih_d (dim₁ a) (hdim₁ a) (Q₁ a)
      let GoodEquiv := {e' : Fin P.c ⊕ Fin d ≃ Fin (n + m) //
        (∀ b : Fin r.val, ∃ k : Fin P.c, e' (Sum.inl k) = Fin.natAdd n (colEmb b)) ∧
        (∃ (a : Fin d) (j : Fin m), e' (Sum.inr a) = Fin.natAdd n j)}
      have hP_top_cov : P_top.toSet = ⋃ ge : GoodEquiv, (P_top.changeCoordEquiv ge.val).toSet := by
        refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun ge z hz ↦
          ((P_top.mem_changeCoordEquiv_toSet_iff ge.val z).mp hz).1)
        have hz_drop := hP_top_sub hz
        have hyDet : evalPowerPolyVec exps (yJacMinorPoly exps P.H rowEmb colEmb) z ≠ 0 := by
          have hsq : 0 < evalPowerPolyVec exps ((yJacMinorPoly exps P.H rowEmb colEmb) ^ 2) z :=
            ((P.addIneqs_toSet _).subset hz_drop.1).2 _ List.mem_cons_self
          rw [evalPowerPolyVec_pow] at hsq
          intro h0; rw [h0] at hsq; norm_num at hsq
        obtain ⟨e', hdet', hpiv, hfree⟩ :=
          exists_coordEquiv_extend_yCols exps P.e P.H z hz.2.2.2.1 r.isLt rowEmb colEmb hyDet
              hz_drop.2
        exact mem_iUnion.mpr ⟨⟨e', hpiv, hfree⟩,
          (P_top.mem_changeCoordEquiv_toSet_iff e' z).mpr ⟨hz, hdet'⟩⟩
      have hP_top_ok : ∃ (N : ℕ) (dim : Fin N → ℕ)
          (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
          xCoord '' P_top.toSet = ⋃ a, xCoord '' (Q a).piece.toSet := by
        rw [hP_top_cov, image_iUnion]
        refine exists_fin_nonsingY_iUnion_finite (S := fun ge : GoodEquiv ↦
          xCoord '' (P_top.changeCoordEquiv ge.val).toSet) fun ge ↦ ?_
        let Q_e := P_top.changeCoordEquiv ge.val
        have hx_const : ∀ z ∈ Q_e.toSet, ∀ (a : Fin d),
            (∃ j : Fin m, Q_e.e (Sum.inr a) = Fin.natAdd n j) → ∀ i : Fin n,
            evalPowerPolyVec exps
              (tangentDerivPoly exps Q_e.e Q_e.H a (MvPolynomial.X (Sum.inl i))) z = 0 := by
          intro z hz a ⟨j_free, ha⟩ i
          have hz_drop : z ∈ SDrop ⟨r, rowEmb, colEmb⟩ :=
            hP_top_sub ((P_top.mem_changeCoordEquiv_toSet_iff ge.val z).mp hz).1
          have hyDet : evalPowerPolyVec exps (yJacMinorPoly exps P.H rowEmb colEmb) z ≠ 0 := by
            have hsq : 0 < evalPowerPolyVec exps ((yJacMinorPoly exps P.H rowEmb colEmb) ^ 2) z :=
              ((P.addIneqs_toSet _).subset hz_drop.1).2 _ List.mem_cons_self
            rw [evalPowerPolyVec_pow] at hsq
            intro h0; rw [h0] at hsq; norm_num at hsq
          exact eval_tangentDerivPoly_xCoord_eq_zero exps ge.val P.H z rowEmb colEmb hyDet
            hz_drop.2 ge.property.1 a j_free ha i
        let critEqs : List (MvPolynomial (PowerVar n m s) ℝ) :=
          ((List.finRange d).filter fun a ↦
              decide (∃ j : Fin m, Q_e.e (Sum.inr a) = Fin.natAdd n j)).map
            fun a ↦ tangentDerivPoly exps Q_e.e Q_e.H a (boundaryBarrierPoly Q_e)
        have hx_eq_crit : xCoord '' Q_e.toSet =
            xCoord '' (Q_e.toSet ∩ {z | ∀ f ∈ critEqs, evalPowerPolyVec exps f z = 0}) := by
          refine Subset.antisymm ?_ (image_mono inter_subset_left)
          rintro _ ⟨z, hz, rfl⟩
          obtain ⟨z_max, hz_max, hzx, hcrit⟩ := exists_fiber_critical_point Q_e hx_const hz
          refine ⟨z_max, ⟨hz_max, fun f hf ↦ ?_⟩, hzx⟩
          obtain ⟨a, ha_filt, rfl⟩ := List.mem_map.mp hf
          have ha_free : ∃ j : Fin m, Q_e.e (Sum.inr a) = Fin.natAdd n j :=
            of_decide_eq_true (List.mem_filter.mp ha_filt).2
          exact hcrit a ha_free
        obtain ⟨ex₂, hop₂, N₂, dim₂, Q₂, hsub₂, hdim₂, hEq₂⟩ :=
          exists_smoothDecomp_piece exps Q_e critEqs
        obtain ⟨a₀, j₀, ha₀⟩ := ge.property.2
        have hDφ0 : ∀ z ∈ smoothPieceSet exps Q_e.e Q_e.H ex₂ Q_e.ineqs,
            evalPowerPolyVec exps
              (tangentDerivPoly exps Q_e.e Q_e.H a₀ (boundaryBarrierPoly Q_e)) z = 0 := by
          intro z hz
          have hmem : z ∈ Q_e.toSet ∩ {w | ∀ f ∈ critEqs, evalPowerPolyVec exps f w = 0} := by
            rw [hEq₂]; exact Or.inl hz
          refine hmem.2 _ (List.mem_map.mpr ⟨a₀, List.mem_filter.mpr
            ⟨List.mem_finRange a₀, decide_eq_true ⟨j₀, ha₀⟩⟩, rfl⟩)
        have htop_empty : smoothPieceSet exps Q_e.e Q_e.H ex₂ Q_e.ineqs = ∅ :=
          empty_of_open_const_boundaryBarrierPoly Q_e ex₂ hsub₂ hop₂ hx_const a₀ j₀ ha₀ hDφ0
        rw [hx_eq_crit, hEq₂, htop_empty, empty_union, image_iUnion]
        exact exists_fin_nonsingY_iUnion (S := fun b : Fin N₂ ↦ xCoord '' (Q₂ b).toSet)
          fun b ↦ ih_d (dim₂ b) (hdim₂ b) (Q₂ b)
      have hEq_SDrop : xCoord '' SDrop ⟨r, rowEmb, colEmb⟩ =
          xCoord '' P_top.toSet ∪ ⋃ a : Fin N₁, xCoord '' (Q₁ a).toSet := by
        change xCoord '' (P_sub.toSet ∩ {z | ∀ p ∈ allYJacMinorPolys exps P.H (r.val + 1),
          evalPowerPolyVec exps p z = 0}) = _
        rw [hEq₁, image_union, image_iUnion]
        rfl
      rw [hEq_SDrop]
      exact exists_fin_nonsingY_union hP_top_ok hQ₁_ok
    have hP_cov : P.toSet = (⋃ rowEmb : IdxFull, SFull rowEmb) ∪ ⋃ idx : IdxDrop, SDrop idx := by
      refine Subset.antisymm (fun z hz ↦ ?_) (union_subset
        (iUnion_subset fun rowEmb w hw ↦ ((P.addIneqs_toSet _).subset hw).1)
        (iUnion_subset fun idx w hw ↦ ((P.addIneqs_toSet _).subset hw.1).1))
      have hex_r : ∃ r : ℕ, r ≤ m ∧
          ∃ (rowEmb : Fin r → Fin P.c) (colEmb : Fin r → Fin m),
            evalPowerPolyVec exps (yJacMinorPoly exps P.H rowEmb colEmb) z ≠ 0 :=
        ⟨0, Nat.zero_le m, Fin.elim0, Fin.elim0, by
          simp [yJacMinorPoly_def]⟩
      let S_r : Finset ℕ := (Finset.range (m + 1)).filter fun r ↦
        ∃ (rowEmb : Fin r → Fin P.c) (colEmb : Fin r → Fin m),
          evalPowerPolyVec exps (yJacMinorPoly exps P.H rowEmb colEmb) z ≠ 0
      have hSr_ne : S_r.Nonempty := by
        obtain ⟨r, hrm, hrow⟩ := hex_r
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrm), hrow⟩⟩
      obtain ⟨r_max, hr_mem_fin, hr_max⟩ : ∃ r ∈ S_r, ∀ r' ∈ S_r, r' ≤ r :=
        ⟨S_r.max' hSr_ne, Finset.max'_mem S_r hSr_ne, fun r' hr' ↦ Finset.le_max' S_r r' hr'⟩
      have hr_mem := Finset.mem_filter.mp hr_mem_fin
      have hr_le : r_max ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem.1)
      obtain ⟨rowEmb, colEmb, hne⟩ := hr_mem.2
      by_cases hrm : r_max = m
      · subst r_max
        left
        have hcol_inj : Function.Injective colEmb := by
          intro a b hab
          by_contra hnab
          apply hne
          rw [yJacMinorPoly_def, evalPowerPolyVec_det]
          exact Matrix.det_zero_of_column_eq hnab fun row ↦ by simp [hab]
        let eCol : Fin m ≃ Fin m :=
          Equiv.ofBijective colEmb (Finite.injective_iff_bijective.mp hcol_inj)
        have hdet_id : evalPowerPolyVec exps (yJacMinorPoly exps P.H rowEmb id) z ≠ 0 := by
          intro h0
          apply hne
          rw [yJacMinorPoly_def, evalPowerPolyVec_det] at h0 ⊢
          simp only [Matrix.of_apply, id_eq] at h0 ⊢
          have hsub : (Matrix.of fun a b : Fin m ↦
              evalPowerPolyVec exps
                (pderivPower exps (Fin.natAdd n (colEmb b)) (P.H (rowEmb a))) z) =
              (Matrix.of fun a b : Fin m ↦
                evalPowerPolyVec exps
                  (pderivPower exps (Fin.natAdd n b) (P.H (rowEmb a))) z).submatrix
                id eCol := by
            ext a b; simp [eCol]
          rw [hsub, Matrix.det_permute', h0, mul_zero]
        refine mem_iUnion.mpr ⟨rowEmb, ?_⟩
        have hSFull_eq : SFull rowEmb =
            (P.addIneqs [(yJacMinorPoly exps P.H rowEmb id) ^ 2]).toSet := rfl
        rw [hSFull_eq, P.addIneqs_toSet]
        refine ⟨hz, fun g hg ↦ ?_⟩
        rw [List.mem_singleton.mp hg, evalPowerPolyVec_pow]
        exact sq_pos_of_ne_zero hdet_id
      · right
        have hr_lt : r_max < m := lt_of_le_of_ne hr_le hrm
        refine mem_iUnion.mpr ⟨⟨⟨r_max, hr_lt⟩, rowEmb, colEmb⟩, ?_, fun p hp ↦ ?_⟩
        · rw [P.addIneqs_toSet]
          refine ⟨hz, fun g hg ↦ ?_⟩
          rw [List.mem_singleton.mp hg, evalPowerPolyVec_pow]
          exact sq_pos_of_ne_zero hne
        · obtain ⟨rowEmb', colEmb', rfl⟩ :=
            (mem_allYJacMinorPolys_iff exps P.H (r_max + 1) p).mp hp
          by_contra hne'
          have hmem' : r_max + 1 ∈ S_r := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr_lt), rowEmb', colEmb', hne'⟩
          have hle' := hr_max (r_max + 1) hmem'
          omega
    rw [hP_cov, image_union, image_iUnion, image_iUnion]
    exact exists_fin_nonsingY_union hFull_ok hDrop_ok

/-- **Piece A Main Theorem (`basicPowerSet` Form)**: the `x`-projection of any `basicPowerSet` in
`(-1, 1)^n × (1/2, 2)^m` equals a finite union of `x`-projections of `NonsingYPowerPiece`s. -/
theorem exists_nonsingular_y_decomp_basicPowerSet {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)) :
    ∃ (N : ℕ) (dim : Fin N → ℕ)
      (Q : ∀ a : Fin N, NonsingYPowerPiece (n := n) (m := m) exps (dim a)),
      Prod.fst '' basicPowerSet exps eqs ineqs =
        ⋃ a : Fin N, xCoord '' (Q a).piece.toSet := by
  obtain ⟨M, dimP, P, hEq⟩ := exists_smoothDecomp_basicPowerSet (n := n) (m := m) exps eqs ineqs
  rw [hEq, image_iUnion]
  have h1 : (⋃ a : Fin M, Prod.fst '' (vecToPair '' (P a).toSet)) =
      ⋃ a : Fin M, xCoord '' (P a).toSet := by
    congr 1; funext a; exact prod_fst_image_vecToPair (P a).toSet
  rw [h1]
  exact exists_fin_nonsingY_iUnion (S := fun a : Fin M ↦ xCoord '' (P a).toSet)
    fun a ↦ exists_nonsingular_y_decomp_piece exps (P a)

end Real
