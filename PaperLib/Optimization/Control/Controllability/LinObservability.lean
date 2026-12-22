module

public import PaperLib.Optimization.Control.Controllability.StructuralObservability

/-!
# General Lin-Type Structural Observability via Cycle Contraction

This module establishes the general Lin-type structural observability sufficiency theorem for
finite structurally full-rank digraphs under standard Lean axioms:

- **General nonsingular observable realization**:
  `Matrix.exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable` constructs a
  nonsingular real state matrix `A` supported on any structurally full-rank finite digraph `G` in
  which every vertex reaches a sensed vertex of `H`, using `1`-factor cycle contraction, a
  spanning reachability in-forest on the cycle quotient, separated cycle radii, Cauchy-bounded
  sensed-cycle weights, and the Popov–Belevitch–Hautus (PBH) criterion.
- **Structural observability and sink-SCC corollaries**:
  `Matrix.isStructurallyObservable_of_isStructurallyFullRank_of_reachable`,
  `Matrix.isStructurallyObservable_of_scc_sensed`, and
  `Matrix.isStructurallyObservable_of_isReflexive_of_scc_sensed`.
- **Concrete non-reflexive witness**: `Matrix.exists_structurallyObservable_cycle_fin_two`.

## References

* Mohammadreza Doostmohammadian, Themistoklis Charalambous, Miadreza Shafie-khah, Nader Meskin,
  Usman A. Khan, *Simultaneous Distributed Estimation and Attack Detection/Isolation in Social
  Networks: Structural Observability, Kronecker-Product Network, and Chi-Square Detector*,
  arXiv:2105.10639 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

private lemma det_ne_zero_of_mulVec_injective {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {A : Matrix V V K} (hinj : Function.Injective A.mulVec) : A.det ≠ 0 := fun hdet ↦ by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (hinj (by rw [hAv, Matrix.mulVec_zero]))

/-! ### Private Cycle-Orbit and Cauchy-Bound Helpers -/

section CycleHelpers

variable {V : Type*} (σ : Equiv.Perm V)
include σ

private def permCycleSetoid : Setoid V where
  r := σ.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl σ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma sameCycle_iterate (k : ℕ) (v : V) : σ.SameCycle (σ^[k] v) v :=
  Equiv.Perm.SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

private lemma minimalPeriod_pos_of_finite [Finite V] (v : V) :
    0 < Function.minimalPeriod σ v := by
  have hlen : 0 < (Digraph.permCycleList σ v).length := List.length_pos_of_mem
    ((Digraph.mem_permCycleList_iff_sameCycle σ v v).mpr (Equiv.Perm.SameCycle.refl σ v))
  rwa [Digraph.permCycleList_length] at hlen

private lemma minimalPeriod_eq_of_sameCycle [Finite V] {v w : V} (h : σ.SameCycle v w) :
    Function.minimalPeriod σ v = Function.minimalPeriod σ w := by
  classical
  have heq : (Digraph.permCycleList σ v).toFinset = (Digraph.permCycleList σ w).toFinset := by
    ext x; simp only [List.mem_toFinset, Digraph.mem_permCycleList_iff_sameCycle]
    exact ⟨fun hvx ↦ h.symm.trans hvx, fun hwx ↦ h.trans hwx⟩
  have hv := List.toFinset_card_of_nodup (Digraph.permCycleList_nodup σ v)
  have hw := List.toFinset_card_of_nodup (Digraph.permCycleList_nodup σ w)
  rw [Digraph.permCycleList_length] at hv hw; rw [← hv, ← hw, heq]

private lemma mem_cycle_iff_exists_lt_minimalPeriod [Finite V] (v w : V) :
    σ.SameCycle v w ↔ ∃ j < Function.minimalPeriod σ v, σ^[j] v = w := by
  rw [← Digraph.mem_permCycleList_iff_sameCycle, Digraph.permCycleList_def]
  simp only [List.mem_map, List.mem_range]

private lemma iterate_inj_lt_minimalPeriod (v : V) {j₁ j₂ : ℕ}
    (h₁ : j₁ < Function.minimalPeriod σ v) (h₂ : j₂ < Function.minimalPeriod σ v)
    (heq : σ^[j₁] v = σ^[j₂] v) : j₁ = j₂ := by
  have hnodup := Digraph.permCycleList_nodup σ v
  rw [Digraph.permCycleList_def, List.nodup_map_iff_inj_on List.nodup_range] at hnodup
  exact hnodup _ (List.mem_range.mpr h₁) _ (List.mem_range.mpr h₂) heq

private lemma sum_cycle_eq_sum_range {M : Type*} [Finite V] [AddCommMonoid M] (v₀ : V)
    (s : Finset V) (hs : ∀ v, v ∈ s ↔ σ.SameCycle v₀ v) (g : V → M) :
    ∑ v ∈ s, g v = ∑ j ∈ Finset.range (Function.minimalPeriod σ v₀), g (σ^[j] v₀) :=
  (Finset.sum_bij (fun j _ ↦ σ^[j] v₀)
    (fun j hj ↦ (hs _).mpr ((mem_cycle_iff_exists_lt_minimalPeriod σ v₀ _).mpr
      ⟨j, Finset.mem_range.mp hj, rfl⟩))
    (fun _ h₁ _ h₂ ↦ iterate_inj_lt_minimalPeriod σ v₀ (Finset.mem_range.mp h₁)
      (Finset.mem_range.mp h₂))
    (fun v hv ↦
      let ⟨j, hj, h⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ v₀ v).mp ((hs v).mp hv)
      ⟨j, Finset.mem_range.mpr hj, h⟩)
    (fun _ _ ↦ rfl)).symm

private lemma prod_cycle_eq_prod_range {M : Type*} [Finite V] [CommMonoid M] (v₀ : V)
    (s : Finset V) (hs : ∀ v, v ∈ s ↔ σ.SameCycle v₀ v) (g : V → M) :
    ∏ v ∈ s, g v = ∏ j ∈ Finset.range (Function.minimalPeriod σ v₀), g (σ^[j] v₀) :=
  (Finset.prod_bij (fun j _ ↦ σ^[j] v₀)
    (fun j hj ↦ (hs _).mpr ((mem_cycle_iff_exists_lt_minimalPeriod σ v₀ _).mpr
      ⟨j, Finset.mem_range.mp hj, rfl⟩))
    (fun _ h₁ _ h₂ ↦ iterate_inj_lt_minimalPeriod σ v₀ (Finset.mem_range.mp h₁)
      (Finset.mem_range.mp h₂))
    (fun v hv ↦
      let ⟨j, hj, h⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ v₀ v).mp ((hs v).mp hv)
      ⟨j, Finset.mem_range.mpr hj, h⟩)
    (fun _ _ ↦ rfl)).symm

private lemma cycle_unforced_recurrence (w : V → ℝ) (x : V → ℂ) (lam : ℂ) (v₀ : V) (N : ℕ)
    (heq : ∀ j < N, (w (σ^[j] v₀) : ℂ) * x (σ^[j] v₀) = lam * x (σ^[j + 1] v₀)) :
    ∀ j ≤ N, lam ^ j * x (σ^[j] v₀) =
      ((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) * x v₀ := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj; have hprev := ih (Nat.le_of_succ_le hj); have hstep := heq j hj
    calc lam ^ (j + 1) * x (σ^[j + 1] v₀)
        = lam ^ j * ((w (σ^[j] v₀) : ℂ) * x (σ^[j] v₀)) := by
            rw [pow_succ, mul_assoc, ← hstep]
      _ = (w (σ^[j] v₀) : ℂ) *
            (((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) * x v₀) := by
            rw [← hprev]; ring
      _ = ((∏ t ∈ Finset.range (j + 1), w (σ^[t] v₀) : ℝ) : ℂ) * x v₀ := by
            rw [Finset.prod_range_succ, Complex.ofReal_mul]; ring

private lemma cycle_forced_recurrence [Finite V] (w : V → ℝ) (x : V → ℂ) (lam c : ℂ) (v₀ : V)
    (R : ℝ)
    (hprod : ∏ t ∈ Finset.range (Function.minimalPeriod σ v₀), w (σ^[t] v₀) =
      R ^ (Function.minimalPeriod σ v₀)) (hlam : lam ≠ 0)
    (hstep : ∀ j < Function.minimalPeriod σ v₀ - 1,
      (w (σ^[j] v₀) : ℂ) * x (σ^[j] v₀) = lam * x (σ^[j + 1] v₀))
    (hlast : (w (σ^[Function.minimalPeriod σ v₀ - 1] v₀) : ℂ) *
        x (σ^[Function.minimalPeriod σ v₀ - 1] v₀) + c = lam * x v₀) :
    ∀ j < Function.minimalPeriod σ v₀,
      (lam ^ (Function.minimalPeriod σ v₀) - (R : ℂ) ^ (Function.minimalPeriod σ v₀)) *
        x (σ^[j] v₀) =
        ((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) *
          lam ^ (Function.minimalPeriod σ v₀ - 1 - j) * c := by
  let L := Function.minimalPeriod σ v₀
  have hLpos : 0 < L := minimalPeriod_pos_of_finite σ v₀
  have hrec := cycle_unforced_recurrence σ w x lam v₀ (L - 1) hstep
  have hbase : (lam ^ L - (R : ℂ) ^ L) * x v₀ = lam ^ (L - 1) * c := by
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hLpos
    have hprod' : (w (σ^[L - 1] v₀) : ℂ) *
        ((∏ t ∈ Finset.range (L - 1), w (σ^[t] v₀) : ℝ) : ℂ) = (R : ℂ) ^ L := by
      rw [← Complex.ofReal_mul, mul_comm, ← Finset.prod_range_succ, hL1, hprod,
        Complex.ofReal_pow]
    have hmul := congrArg (lam ^ (L - 1) * ·) hlast
    have hpow : lam ^ (L - 1) * lam = lam ^ L := by rw [← pow_succ, hL1]
    have h1 := hrec (L - 1) le_rfl
    linear_combination -hmul + (w (σ^[L - 1] v₀) : ℂ) * h1 + x v₀ * hprod' - x v₀ * hpow
  intro j hj
  have hpowj : lam ^ j * lam ^ (L - 1 - j) = lam ^ (L - 1) := by
    rw [← pow_add]; congr 1; omega
  have h1 := hrec j (by omega)
  refine mul_left_cancel₀ (pow_ne_zero j hlam) ?_
  linear_combination (lam ^ L - (R : ℂ) ^ L) * h1 +
    ((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) * hbase -
    ((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) * c * hpowj

end CycleHelpers

private lemma prod_sensed_pattern {L : ℕ} (hL : 2 ≤ L) {eps R : ℝ} (heps : eps ≠ 0) :
    ∏ j ∈ Finset.range L, (if j = 0 then eps else if j = L - 1 then R ^ L / eps else 1) =
      R ^ L := by
  have hsplit : Finset.range L = insert (L - 1) (Finset.range (L - 1)) := by
    rw [← Finset.range_add_one, Nat.sub_add_cancel (by omega)]
  rw [hsplit, Finset.prod_insert (by simp), Finset.prod_eq_single 0]
  · simp [show L - 1 ≠ 0 by omega]; field_simp [heps]
  · intro j hj hj0; have := Finset.mem_range.mp hj; simp [hj0, this.ne]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

private lemma poly_sum_ne_zero_of_cauchy {L j₀ : ℕ} (c : ℕ → ℝ) (lam : ℂ)
    (hj₀ : j₀ < L) (hc₀ : c j₀ ≠ 0) (hmin : ∀ j < j₀, c j = 0) (hlam1 : 1 < ‖lam‖)
    (hcauchy : (∑ j ∈ Finset.range L, |c j|) / |c j₀| < ‖lam‖) :
    ∑ j ∈ Finset.range L, (c j : ℂ) * lam ^ (L - 1 - j) ≠ 0 := by
  intro hpoly0
  have ha₀_pos : 0 < |c j₀| := abs_pos.mpr hc₀
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsplit : ∑ j ∈ Finset.range L, (c j : ℂ) * lam ^ (L - 1 - j) =
      (c j₀ : ℂ) * lam ^ (L - 1 - j₀) +
        ∑ j ∈ (Finset.range L).filter (j₀ < ·), (c j : ℂ) * lam ^ (L - 1 - j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj₀)]; congr 1; symm
    refine Finset.sum_subset (fun j hj ↦ by
      rw [Finset.mem_filter] at hj; exact Finset.mem_erase.mpr ⟨hj.2.ne', hj.1⟩) fun j hj hn ↦ by
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have hlt : j < j₀ := by
        by_contra hge
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.2, by omega⟩)
      simp [hmin j hlt]
  rw [hsplit] at hpoly0
  have hnorm_eq : |c j₀| * ‖lam‖ ^ (L - 1 - j₀) =
      ‖∑ j ∈ (Finset.range L).filter (j₀ < ·), (c j : ℂ) * lam ^ (L - 1 - j)‖ := by
    simpa [norm_mul, norm_pow, Complex.norm_real] using
      congrArg norm (eq_neg_of_add_eq_zero_left hpoly0)
  by_cases hlast : j₀ = L - 1
  · have hemp : (Finset.range L).filter (j₀ < ·) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty, norm_zero] at hnorm_eq
    linarith [mul_pos ha₀_pos (pow_pos (norm_pos_iff.mpr hlam_ne) (L - 1 - j₀))]
  · have htail :
        ‖∑ j ∈ (Finset.range L).filter (j₀ < ·), (c j : ℂ) * lam ^ (L - 1 - j)‖ ≤
          (∑ j ∈ (Finset.range L).filter (j₀ < ·), |c j|) * ‖lam‖ ^ (L - 2 - j₀) := by
      calc _ ≤ ∑ j ∈ (Finset.range L).filter (j₀ < ·),
              ‖(c j : ℂ) * lam ^ (L - 1 - j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ (Finset.range L).filter (j₀ < ·), |c j| * ‖lam‖ ^ (L - 2 - j₀) :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [Finset.mem_filter, Finset.mem_range] at hj
              rw [norm_mul, norm_pow, Complex.norm_real]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hlam1.le (by omega)) (abs_nonneg _)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hsub : ∑ j ∈ (Finset.range L).filter (j₀ < ·), |c j| ≤
        ∑ j ∈ Finset.range L, |c j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
    have hlt : ∑ j ∈ Finset.range L, |c j| < |c j₀| * ‖lam‖ := by
      rwa [div_lt_iff₀ ha₀_pos, mul_comm] at hcauchy
    have hpow : ‖lam‖ ^ (L - 1 - j₀) = ‖lam‖ * ‖lam‖ ^ (L - 2 - j₀) := by
      rw [show L - 1 - j₀ = (L - 2 - j₀) + 1 by omega, pow_succ']
    have hstr : (∑ j ∈ (Finset.range L).filter (j₀ < ·), |c j|) * ‖lam‖ ^ (L - 2 - j₀) <
        |c j₀| * ‖lam‖ ^ (L - 1 - j₀) := by
      rw [hpow, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hsub hlt) (pow_pos (by linarith) _)
    linarith

/-! ### General Lin-Type Structural Observability Theorems -/

/-- **General Lin-type structural observability**: every structurally full-rank finite digraph in
which every vertex reaches a sensed vertex admits a nonsingular real state matrix `A` supported on
`G` such that `(A, H)` is observable. -/
theorem exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable
    {S V : Type*} [Fintype V] [DecidableEq V] [Finite S] {G : Digraph V} {H : Matrix S V ℝ}
    (hrank : G.IsStructurallyFullRank)
    (hreach : ∀ v : V, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u) :
    ∃ A : Matrix V V ℝ, A.IsSupportedOnDigraph G ∧ A.det ≠ 0 ∧ A.IsObservable H := by
  classical
  by_cases hV : IsEmpty V
  · exact ⟨1, isSupportedOnDigraph_iff.mpr fun u ↦ hV.elim u, by simp,
      Matrix.isObservable_real_iff_pbh.mpr fun _ v hv ↦
      absurd (funext fun u ↦ hV.elim u) hv⟩
  have : Nonempty V := not_isEmpty_iff.mp hV; have : Fintype S := Fintype.ofFinite S
  obtain ⟨σ, hσ⟩ := Digraph.isStructurallyFullRank_iff.mp hrank
  let Q := Quotient (permCycleSetoid σ); let π : V → Q := Quotient.mk (permCycleSetoid σ)
  have : Fintype Q := Fintype.ofSurjective π Quotient.mk_surjective
  have hpi_iter : ∀ (v : V) (k : ℕ), π (σ^[k] v) = π v :=
    fun v k ↦ Quotient.sound (sameCycle_iterate σ k v)
  have hpi_apply : ∀ v : V, π (σ v) = π v := fun v ↦ hpi_iter v 1
  let G_Q : Digraph Q := ⟨fun q₁ q₂ ↦ ∃ u v : V, π u = q₁ ∧ π v = q₂ ∧ G.Adj u v⟩
  let U_Q : Set Q := {q : Q | ∃ v : V, π v = q ∧ v ∈ sensedVertices H}
  have hreachQ : ∀ q : Q, ∃ q' ∈ U_Q, Relation.ReflTransGen G_Q.Adj q q' := fun q ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q; obtain ⟨u, hu, hvu⟩ := hreach v
    refine ⟨π u, ⟨u, rfl, hu⟩, ?_⟩
    induction hvu using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head hab _ ih => exact .head ⟨_, _, rfl, rfl, hab⟩ ih
  obtain ⟨F⟩ := G_Q.exists_reachabilityForest U_Q hreachQ
  have hbridge_ex : ∀ q : Q, q ∉ U_Q →
      ∃ p : V × V, π p.1 = q ∧ π p.2 = F.parent q ∧ G.Adj p.1 p.2 :=
    fun q hq ↦ let ⟨u, v, hu, hv, hadj⟩ := F.parent_adj hq; ⟨(u, v), hu, hv, hadj⟩
  let src : Q → V := fun q ↦
    if h : q ∉ U_Q then (hbridge_ex q h).choose.1 else Classical.arbitrary V
  let dst : Q → V := fun q ↦
    if h : q ∉ U_Q then (hbridge_ex q h).choose.2 else Classical.arbitrary V
  have hsrc_pi : ∀ {q : Q}, q ∉ U_Q → π (src q) = q := fun hq ↦ by
    simp only [src, hq, not_false_eq_true, ↓reduceDIte]; exact (hbridge_ex _ hq).choose_spec.1
  have hdst_pi : ∀ {q : Q}, q ∉ U_Q → π (dst q) = F.parent q := fun hq ↦ by
    simp only [dst, hq, not_false_eq_true, ↓reduceDIte]; exact (hbridge_ex _ hq).choose_spec.2.1
  have hsd_adj : ∀ {q : Q}, q ∉ U_Q → G.Adj (src q) (dst q) := fun hq ↦ by
    simp only [src, dst, hq, not_false_eq_true, ↓reduceDIte]
    exact (hbridge_ex _ hq).choose_spec.2.2
  have hsensed_ex : ∀ q : Q, q ∈ U_Q → ∃ p : V × S, π p.1 = q ∧ H p.2 p.1 ≠ 0 :=
    fun _ ⟨v, hv, hs⟩ ↦ let ⟨i, hi⟩ := mem_sensedVertices_iff.mp hs; ⟨(v, i), hv, hi⟩
  let eqQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let R_sensed : Q → ℝ := fun q ↦ (eqQ q : ℕ) + 1
  have hRs_ge1 : ∀ q : Q, 1 ≤ R_sensed q := fun q ↦ by
    dsimp only [R_sensed]; linarith [Nat.cast_nonneg (α := ℝ) (eqQ q : ℕ)]
  let MH : ℝ := ∑ i : S, ∑ v : V, |H i v|
  have hMH_nn : 0 ≤ MH :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let epsOf : ∀ q : Q, q ∈ U_Q → ℝ := fun q hq ↦
    |H (hsensed_ex q hq).choose.2 (hsensed_ex q hq).choose.1| / (2 * MH + 1)
  have heps_pos : ∀ (q : Q) (hq : q ∈ U_Q), 0 < epsOf q hq := fun q hq ↦
    div_pos (abs_pos.mpr (hsensed_ex q hq).choose_spec.2) (by linarith)
  let w_sensed : V → ℝ := fun v ↦
    if hq : π v ∈ U_Q then
      let u₀ := (hsensed_ex (π v) hq).choose.1; let L := Function.minimalPeriod σ u₀
      if L = 1 then R_sensed (π v) else if v = u₀ then epsOf (π v) hq
      else if σ v = u₀ then (R_sensed (π v)) ^ L / epsOf (π v) hq else 1
    else 1
  have hws_pos : ∀ v : V, 0 < w_sensed v := fun v ↦ by
    dsimp only [w_sensed]; split_ifs with hq
    · linarith [hRs_ge1 (π v)]
    · exact heps_pos _ hq
    · exact div_pos (pow_pos (by linarith [hRs_ge1 (π v)]) _) (heps_pos _ hq)
    · norm_num
    · norm_num
  let cauchyTerm : V → S → ℝ := fun v₀ i ↦
    if hex : ∃ j < Function.minimalPeriod σ v₀, H i (σ^[j] v₀) ≠ 0 then
      let j₀ := Nat.find hex
      (∑ j ∈ Finset.range (Function.minimalPeriod σ v₀),
        |H i (σ^[j] v₀) * ∏ t ∈ Finset.range j, w_sensed (σ^[t] v₀)|) /
        |H i (σ^[j₀] v₀) * ∏ t ∈ Finset.range j₀, w_sensed (σ^[t] v₀)|
    else 0
  have hcauchy_nn : ∀ v₀ i, 0 ≤ cauchyTerm v₀ i := fun v₀ i ↦ by
    dsimp only [cauchyTerm]; split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
    · exact le_rfl
  let M : ℝ := 1 + (∑ q : Q, R_sensed q) + ∑ v₀ : V, ∑ i : S, cauchyTerm v₀ i
  have hsum_Rs_nn : 0 ≤ ∑ q : Q, R_sensed q :=
    Finset.sum_nonneg fun q _ ↦ by linarith [hRs_ge1 q]
  have hsum_c_nn : 0 ≤ ∑ v₀ : V, ∑ i : S, cauchyTerm v₀ i :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hcauchy_nn _ _
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith
  have hRs_lt_M : ∀ q : Q, R_sensed q < M := fun q ↦ by
    have := Finset.single_le_sum (f := R_sensed)
      (fun q' _ ↦ by linarith [hRs_ge1 q']) (Finset.mem_univ q)
    dsimp only [M]; linarith
  have hcauchy_lt_M : ∀ v₀ i, cauchyTerm v₀ i < M := fun v₀ i ↦ by
    have := Finset.single_le_sum (f := fun j ↦ cauchyTerm v₀ j)
      (fun j _ ↦ hcauchy_nn v₀ j) (Finset.mem_univ i)
    have := Finset.single_le_sum (f := fun v ↦ ∑ j : S, cauchyTerm v j)
      (fun v _ ↦ Finset.sum_nonneg fun j _ ↦ hcauchy_nn v j) (Finset.mem_univ v₀)
    dsimp only [M]; linarith
  let R : Q → ℝ := fun q ↦ if q ∈ U_Q then R_sensed q else M + (eqQ q : ℕ) + 1
  have hR_pos : ∀ q : Q, 0 < R q := fun q ↦ by
    dsimp only [R]; split_ifs
    · linarith [hRs_ge1 q]
    · linarith [hM_ge1, Nat.cast_nonneg (α := ℝ) (eqQ q : ℕ)]
  have hR_gt_M : ∀ {q : Q}, q ∉ U_Q → M < R q := fun {q} hq ↦ by
    dsimp only [R]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    linarith [Nat.cast_nonneg (α := ℝ) (eqQ q : ℕ)]
  have hR_inj : Function.Injective R := fun q₁ q₂ heq ↦ by
    by_cases h₁ : q₁ ∈ U_Q <;> by_cases h₂ : q₂ ∈ U_Q
    · simp only [R, h₁, h₂, ↓reduceIte, R_sensed] at heq
      exact eqQ.injective (Fin.ext (by exact_mod_cast add_right_cancel heq))
    · have : R q₁ < R q₂ := by
        simp only [R, h₁, ↓reduceIte]; exact (hRs_lt_M q₁).trans (hR_gt_M h₂)
      linarith
    · have : R q₂ < R q₁ := by
        simp only [R, h₂, ↓reduceIte]; exact (hRs_lt_M q₂).trans (hR_gt_M h₁)
      linarith
    · simp only [R, h₁, h₂, ↓reduceIte] at heq
      have hcast : ((eqQ q₁ : ℕ) : ℝ) = ((eqQ q₂ : ℕ) : ℝ) := by linarith
      exact eqQ.injective (Fin.ext (by exact_mod_cast hcast))
  let w : V → ℝ := fun v ↦ if π v ∈ U_Q then w_sensed v else R (π v)
  have hw_pos : ∀ v : V, 0 < w v := fun v ↦ by
    dsimp only [w]; split_ifs
    · exact hws_pos v
    · exact hR_pos _
  have hw_sensed_iter : ∀ (q : Q) (hq : q ∈ U_Q),
      let u₀ := (hsensed_ex q hq).choose.1; let L := Function.minimalPeriod σ u₀
      L ≠ 1 → ∀ j < L, w (σ^[j] u₀) =
        if j = 0 then epsOf q hq
        else if j = L - 1 then (R_sensed q) ^ L / epsOf q hq else 1 := by
    intro q hq u₀ L hL1 j hj
    have hu₀_pi : π u₀ = q := (hsensed_ex q hq).choose_spec.1
    have hpi : π (σ^[j] u₀) = q := (hpi_iter u₀ j).trans hu₀_pi
    have hLpos : 0 < L := minimalPeriod_pos_of_finite σ u₀
    have h1 : w (σ^[j] u₀) = if σ^[j] u₀ = u₀ then epsOf q hq
        else if σ (σ^[j] u₀) = u₀ then (R_sensed q) ^ L / epsOf q hq else 1 := by
      simp only [w, w_sensed, hpi, hq, ↓reduceDIte, ↓reduceIte]
      change (if L = 1 then R_sensed q else _) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL1]
    rw [h1]; by_cases hj0 : j = 0
    · subst hj0; simp
    · have hne0 : σ^[j] u₀ ≠ u₀ := fun h ↦ hj0 (iterate_inj_lt_minimalPeriod σ u₀ hj hLpos h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
      by_cases hjl : j = L - 1
      · subst hjl
        have hsig : σ (σ^[L - 1] u₀) = u₀ := by
          rw [← Function.iterate_succ_apply' σ (L - 1) u₀, show (L - 1).succ = L by omega]
          exact Function.isPeriodicPt_minimalPeriod σ u₀
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsig h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hnesig : σ (σ^[j] u₀) ≠ u₀ := by
          rw [← Function.iterate_succ_apply' σ j u₀]
          intro h; have := iterate_inj_lt_minimalPeriod σ u₀ (by omega) hLpos h; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnesig),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjl)]
  have hcycle_prod : ∀ v₀ : V,
      ∏ j ∈ Finset.range (Function.minimalPeriod σ v₀), w (σ^[j] v₀) =
        R (π v₀) ^ (Function.minimalPeriod σ v₀) := fun v₀ ↦ by
    by_cases hq : π v₀ ∈ U_Q
    · let u₀ := (hsensed_ex (π v₀) hq).choose.1
      have hu₀_pi : π u₀ = π v₀ := (hsensed_ex (π v₀) hq).choose_spec.1
      have hsc : σ.SameCycle v₀ u₀ := (Quotient.exact hu₀_pi).symm
      let s : Finset V := Finset.univ.filter fun v ↦ σ.SameCycle v₀ v
      rw [← prod_cycle_eq_prod_range σ v₀ s (fun _ ↦ by simp [s]) w,
        prod_cycle_eq_prod_range σ u₀ s (fun v ↦ by
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ hsc.symm.trans h, fun h ↦ hsc.trans h⟩) w,
        minimalPeriod_eq_of_sameCycle σ hsc,
        show R (π v₀) = R_sensed (π v₀) by simp only [R, hq, ↓reduceIte]]
      by_cases hL1 : Function.minimalPeriod σ u₀ = 1
      · rw [hL1, Finset.prod_range_one, pow_one, Function.iterate_zero_apply]
        simp only [w, w_sensed, hu₀_pi, hq, ↓reduceDIte, ↓reduceIte]
        change (if Function.minimalPeriod σ u₀ = 1 then R_sensed (π v₀) else _) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hL1 h]
      · have hLge2 : 2 ≤ Function.minimalPeriod σ u₀ := by
          have := minimalPeriod_pos_of_finite σ u₀; omega
        rw [Finset.prod_congr rfl fun j hj ↦
          hw_sensed_iter (π v₀) hq hL1 j (Finset.mem_range.mp hj)]
        exact prod_sensed_pattern hLge2 (heps_pos _ hq).ne'
    · have hterm : ∀ j : ℕ, w (σ^[j] v₀) = R (π v₀) := fun j ↦ by
        simp only [w, hpi_iter v₀ j, hq, ↓reduceIte]
      simp [hterm]
  let A : Matrix V V ℝ := Matrix.of fun u v ↦ (if u = σ v then w v else 0) +
    (if π v ∉ U_Q ∧ v = src (π v) ∧ u = dst (π v) then 1 else 0)
  have hsupp : A.IsSupportedOnDigraph G := isSupportedOnDigraph_iff.mpr fun u v huv ↦ by
    change (if u = σ v then w v else 0) +
      (if π v ∉ U_Q ∧ v = src (π v) ∧ u = dst (π v) then 1 else 0) ≠ 0 at huv
    by_cases h1 : u = σ v
    · subst h1; exact hσ v
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_add] at huv
      split_ifs at huv with h2
      · rw [h2.2.1, h2.2.2]; exact hsd_adj h2.1
      · exact absurd rfl huv
  have hAmul : ∀ (x : V → ℂ) (v : V), (A.map (algebraMap ℝ ℂ) *ᵥ x) (σ v) = (w v : ℂ) * x v +
      ∑ v' : V, (if π v' ∉ U_Q ∧ v' = src (π v') ∧ σ v = dst (π v') then x v' else 0) := by
    intro x v
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply,
      Complex.coe_algebraMap, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'
        have hne : σ v ≠ σ v' := fun h ↦ hv' (σ.injective h).symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Complex.ofReal_zero, zero_mul]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · refine Finset.sum_congr rfl fun v' _ ↦ ?_; split_ifs <;> simp
  have hpbh : ∀ (lam : ℂ) (x : V → ℂ), x ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ x = lam • x →
      lam ≠ 0 ∧ (H.map (algebraMap ℝ ℂ)) *ᵥ x ≠ 0 := by
    intro lam x hx heig
    let nzQ : Finset Q := Finset.univ.filter fun q ↦ ∃ v : V, π v = q ∧ x v ≠ 0
    have hnzQ : nzQ.Nonempty := by
      obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      exact ⟨π v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, hv⟩⟩
    obtain ⟨q₀, hq₀, hmax⟩ := Finset.exists_max_image nzQ F.dist hnzQ
    obtain ⟨v₀, hv₀_pi, hxv₀⟩ := (Finset.mem_filter.mp hq₀).2
    have hrec_of_zero_in : ∀ (q : Q),
        (∀ v' : V, π v' ∉ U_Q → F.parent (π v') = q → x v' = 0) →
        ∀ v : V, π v = q → (w v : ℂ) * x v = lam * x (σ v) := fun q hch v hv ↦ by
      have h1 := congr_fun heig (σ v); rw [hAmul, Pi.smul_apply, smul_eq_mul] at h1
      have hsum0 : ∑ v' : V,
          (if π v' ∉ U_Q ∧ v' = src (π v') ∧ σ v = dst (π v') then x v' else 0) = 0 :=
        Finset.sum_eq_zero fun v' _ ↦ by
          split_ifs with hc
          · exact hch v' hc.1 (by rw [← hdst_pi hc.1, ← hc.2.2, hpi_apply v, hv])
          · rfl
      rw [hsum0, add_zero] at h1; exact h1
    have hunforced_zero : ∀ (q : Q) (u : V), π u = q → ‖lam‖ ≠ R q →
        (∀ v : V, π v = q → (w v : ℂ) * x v = lam * x (σ v)) → ∀ v : V, π v = q → x v = 0 := by
      intro q u hu hnorm hrec v hv
      by_cases hlam0 : lam = 0
      · have h1 := hrec v hv; rw [hlam0, zero_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (hw_pos v).ne')
      · let L := Function.minimalPeriod σ u
        have hLpos : 0 < L := minimalPeriod_pos_of_finite σ u
        have hiter := cycle_unforced_recurrence σ w x lam u L fun j _ ↦ by
          rw [Function.iterate_succ_apply']; exact hrec (σ^[j] u) ((hpi_iter u j).trans hu)
        have hL := hiter L le_rfl
        rw [Function.isPeriodicPt_minimalPeriod σ u, hcycle_prod u, hu, Complex.ofReal_pow] at hL
        have hpow_ne : lam ^ L ≠ (R q : ℂ) ^ L := fun hpeq ↦ by
          have hn := congrArg norm hpeq
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR_pos q).le] at hn
          exact hnorm ((pow_left_inj₀ (norm_nonneg lam) (hR_pos q).le hLpos.ne').mp hn)
        have hxu0 : x u = 0 := (mul_eq_zero.mp (by linear_combination hL :
          (lam ^ L - (R q : ℂ) ^ L) * x u = 0)).resolve_left (sub_ne_zero.mpr hpow_ne)
        obtain ⟨j, hj, rfl⟩ :=
          (mem_cycle_iff_exists_lt_minimalPeriod σ u v).mp (Quotient.exact (hu.trans hv.symm))
        have hj_eq := hiter j hj.le; rw [hxu0, mul_zero] at hj_eq
        exact (mul_eq_zero.mp hj_eq).resolve_left (pow_ne_zero j hlam0)
    have hq₀_unforced : ∀ v : V, π v = q₀ → (w v : ℂ) * x v = lam * x (σ v) :=
      hrec_of_zero_in q₀ fun v' hnot hpar ↦ by
        have hs := F.dist_parent hnot; rw [hpar] at hs
        by_contra hvne
        have := hmax (π v') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v', rfl, hvne⟩); omega
    have hnorm_lam : ‖lam‖ = R q₀ := by
      by_contra hne; exact hxv₀ (hunforced_zero q₀ v₀ hv₀_pi hne hq₀_unforced v₀ hv₀_pi)
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm_lam; linarith [hR_pos q₀]
    refine ⟨hlam_ne, ?_⟩
    have hoff : ∀ v : V, π v ∉ F.path q₀ → x v = 0 := by
      have hoffQ := F.downward_induction q₀ (fun q ↦ ∀ v : V, π v = q → x v = 0)
        fun q hq hch v hv ↦
          hunforced_zero q v hv (by
            rw [hnorm_lam]; exact fun heq ↦ by
              have hq0 : q = q₀ := hR_inj heq.symm
              subst hq0; exact hq (F.self_mem_path q))
            (hrec_of_zero_in q fun v' hnot hpar ↦ hch (π v') hnot hpar v' rfl) v hv
      exact fun v hv ↦ hoffQ (π v) hv v rfl
    have hsum_on_cycle : ∀ (u_b : V) (i₀ : S),
        (∀ v : V, ¬ σ.SameCycle u_b v → (H i₀ v : ℂ) * x v = 0) →
        ∑ v : V, (H i₀ v : ℂ) * x v = ∑ j ∈ Finset.range (Function.minimalPeriod σ u_b),
          (H i₀ (σ^[j] u_b) : ℂ) * x (σ^[j] u_b) := fun u_b i₀ hout ↦ by
      let s : Finset V := Finset.univ.filter fun v ↦ σ.SameCycle u_b v
      rw [show ∑ v : V, (H i₀ v : ℂ) * x v = ∑ v ∈ s, (H i₀ v : ℂ) * x v from
        (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦
          hout v fun hsc ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsc⟩)).symm]
      exact sum_cycle_eq_sum_range σ u_b s (fun _ ↦ by simp [s]) _
    by_cases hcd0 : F.dist q₀ = 0
    · have hq₀U : q₀ ∈ U_Q := (F.dist_eq_zero_iff q₀).mp hcd0
      let u₀ := (hsensed_ex q₀ hq₀U).choose.1; let i₀ := (hsensed_ex q₀ hq₀U).choose.2
      have hu₀_pi : π u₀ = q₀ := (hsensed_ex q₀ hq₀U).choose_spec.1
      have hi₀ : H i₀ u₀ ≠ 0 := (hsensed_ex q₀ hq₀U).choose_spec.2
      let L := Function.minimalPeriod σ u₀
      have hLpos : 0 < L := minimalPeriod_pos_of_finite σ u₀
      have hiter := cycle_unforced_recurrence σ w x lam u₀ L fun j _ ↦ by
        rw [Function.iterate_succ_apply']; exact hq₀_unforced _ ((hpi_iter u₀ j).trans hu₀_pi)
      have hxu₀ : x u₀ ≠ 0 := fun h0 ↦ by
        obtain ⟨j, hj, rfl⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ u₀ v₀).mp
          (Quotient.exact (hu₀_pi.trans hv₀_pi.symm))
        have hj_eq := hiter j hj.le; rw [h0, mul_zero] at hj_eq
        exact hxv₀ ((mul_eq_zero.mp hj_eq).resolve_left (pow_ne_zero j hlam_ne))
      intro hHx; have h0 := congr_fun hHx i₀
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.zero_apply] at h0
      rw [hsum_on_cycle u₀ i₀ fun v hnot ↦ by
        rw [hoff v fun hmem ↦ by
          obtain ⟨j, hj, heq⟩ := (F.mem_path_iff q₀ (π v)).mp hmem
          have hj0 : j = 0 := by omega
          subst hj0; exact hnot (Quotient.exact (hu₀_pi.trans heq)), mul_zero]] at h0
      change ∑ j ∈ Finset.range L, (H i₀ (σ^[j] u₀) : ℂ) * x (σ^[j] u₀) = 0 at h0
      by_cases hL1 : L = 1
      · rw [hL1, Finset.sum_range_one, Function.iterate_zero_apply] at h0
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hi₀) hxu₀ h0
      · let eps := epsOf q₀ hq₀U
        have hnorm_lam' : 1 ≤ ‖lam‖ := by
          rw [hnorm_lam]; simp only [R, hq₀U, ↓reduceIte]; exact hRs_ge1 q₀
        have hp_eps : ∀ j ∈ (Finset.range L).erase 0,
            ∏ t ∈ Finset.range j, w (σ^[t] u₀) = eps := by
          intro j hj; rw [Finset.mem_erase, Finset.mem_range] at hj
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.1; rw [Finset.prod_range_succ']
          have hw0 : w (σ^[0] u₀) = eps := by
            have h := hw_sensed_iter q₀ hq₀U hL1 0 hLpos; simp only [↓reduceIte] at h; exact h
          have hw1 : ∏ k ∈ Finset.range j', w (σ^[k + 1] u₀) = 1 :=
            Finset.prod_eq_one fun k hk ↦ by
              have hlt : k < j' := Finset.mem_range.mp hk
              have h := hw_sensed_iter q₀ hq₀U hL1 (k + 1) (show k + 1 < L by omega)
              change w (σ^[k + 1] u₀) =
                if k + 1 = 0 then eps else if k + 1 = L - 1 then _ else 1 at h
              rw [ite_eq_right_iff.mpr fun e ↦ absurd e (Nat.succ_ne_zero k),
                ite_eq_right_iff.mpr fun e ↦ absurd e (by omega)] at h
              exact h
          rw [hw0, hw1, one_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hLpos),
          Function.iterate_zero_apply] at h0
        have hnorm_eq : |H i₀ u₀| * ‖x u₀‖ =
            ‖∑ j ∈ (Finset.range L).erase 0, (H i₀ (σ^[j] u₀) : ℂ) * x (σ^[j] u₀)‖ := by
          simpa [norm_mul, Complex.norm_real] using
            congrArg norm (eq_neg_of_add_eq_zero_left h0)
        let s : Finset V := Finset.univ.filter fun v ↦ σ.SameCycle u₀ v
        have hsum_le_MH : ∑ j ∈ (Finset.range L).erase 0, |H i₀ (σ^[j] u₀)| ≤ MH :=
          calc _ ≤ ∑ j ∈ Finset.range L, |H i₀ (σ^[j] u₀)| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  fun _ _ _ ↦ abs_nonneg _
            _ = ∑ v ∈ s, |H i₀ v| :=
                (sum_cycle_eq_sum_range σ u₀ s (fun _ ↦ by simp [s]) fun v ↦ |H i₀ v|).symm
            _ ≤ ∑ v : V, |H i₀ v| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                  fun _ _ _ ↦ abs_nonneg _
            _ ≤ MH := Finset.single_le_sum (f := fun i ↦ ∑ v : V, |H i v|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
        have htail_le :
            ‖∑ j ∈ (Finset.range L).erase 0, (H i₀ (σ^[j] u₀) : ℂ) * x (σ^[j] u₀)‖ ≤
              eps * MH * ‖x u₀‖ :=
          calc _ ≤ ∑ j ∈ (Finset.range L).erase 0,
                ‖(H i₀ (σ^[j] u₀) : ℂ) * x (σ^[j] u₀)‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ (Finset.range L).erase 0, |H i₀ (σ^[j] u₀)| * (eps * ‖x u₀‖) :=
                Finset.sum_le_sum fun j hj ↦ by
                  rw [norm_mul, Complex.norm_real]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  have h1 := congrArg norm
                    (hiter j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)).le)
                  rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, hp_eps j hj,
                    Real.norm_of_nonneg (heps_pos q₀ hq₀U).le] at h1
                  have : 1 ≤ ‖lam‖ ^ j := one_le_pow₀ hnorm_lam'
                  nlinarith [norm_nonneg (x (σ^[j] u₀))]
            _ = (∑ j ∈ (Finset.range L).erase 0, |H i₀ (σ^[j] u₀)|) * (eps * ‖x u₀‖) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ MH * (eps * ‖x u₀‖) := mul_le_mul_of_nonneg_right hsum_le_MH
                (mul_nonneg (heps_pos q₀ hq₀U).le (norm_nonneg _))
            _ = eps * MH * ‖x u₀‖ := by ring
        have hstrict : eps * MH < |H i₀ u₀| := by
          have hdiv : eps * MH = |H i₀ u₀| * MH / (2 * MH + 1) := by
            simp only [eps, epsOf, u₀, i₀]; ring
          rw [hdiv, div_lt_iff₀ (by linarith)]; nlinarith [abs_pos.mpr hi₀]
        nlinarith [norm_pos_iff.mpr hxu₀]
    · have hcd_pos : 0 < F.dist q₀ := Nat.pos_of_ne_zero hcd0
      have hq₀_notU : q₀ ∉ U_Q := fun h ↦ hcd0 ((F.dist_eq_zero_iff q₀).mpr h)
      have hlam_gt_M : M < ‖lam‖ := by rw [hnorm_lam]; exact hR_gt_M hq₀_notU
      have hstep_forced : ∀ (j : ℕ) (hj : j < F.dist q₀),
          let qprev := F.parent^[j] q₀; let qcur := F.parent^[j + 1] q₀; let u_in := dst qprev
          ∀ k < Function.minimalPeriod σ u_in,
            (lam ^ Function.minimalPeriod σ u_in -
              (R qcur : ℂ) ^ Function.minimalPeriod σ u_in) * x (σ^[k] u_in) =
              ((∏ t ∈ Finset.range k, w (σ^[t] u_in) : ℝ) : ℂ) *
                lam ^ (Function.minimalPeriod σ u_in - 1 - k) * x (src qprev) := by
        intro j hj qprev qcur u_in
        have hqprev_notU : qprev ∉ U_Q := F.iterate_parent_not_mem hj
        have hu_pi : π u_in = qcur := by
          rw [hdst_pi hqprev_notU, ← Function.iterate_succ_apply' F.parent j q₀]
        have hbridge : ∀ u : V, π u = qcur →
            ∑ v' : V, (if π v' ∉ U_Q ∧ v' = src (π v') ∧ u = dst (π v') then x v' else 0) =
              if u = u_in then x (src qprev) else 0 := fun u hu ↦ by
          rw [Finset.sum_eq_single (src qprev)]
          · simp [hsrc_pi hqprev_notU, hqprev_notU, u_in]
          · intro v' _ hvne; split_ifs with hc
            · have hpar : F.parent (π v') = qcur := by rw [← hdst_pi hc.1, ← hc.2.2, hu]
              exact hoff v' fun hm ↦ hvne (hc.2.1.trans (congrArg src
                (F.unique_child_on_path hj hc.1 hpar hm)))
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        let L := Function.minimalPeriod σ u_in
        have hLpos : 0 < L := minimalPeriod_pos_of_finite σ u_in
        refine cycle_forced_recurrence σ w x lam (x (src qprev)) u_in (R qcur)
          (by rw [hcycle_prod u_in, hu_pi]) hlam_ne (fun k hk ↦ ?_) ?_
        · have h1 := congr_fun heig (σ (σ^[k] u_in))
          rw [hAmul, Pi.smul_apply, smul_eq_mul, ← Function.iterate_succ_apply' σ k u_in,
            hbridge _ ((hpi_iter u_in (k + 1)).trans hu_pi)] at h1
          have hne : σ^[k + 1] u_in ≠ u_in := fun h ↦ by
            have := iterate_inj_lt_minimalPeriod σ u_in (by omega) hLpos h; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_zero] at h1; exact h1
        · have h1 := congr_fun heig (σ (σ^[L - 1] u_in))
          rw [hAmul, Pi.smul_apply, smul_eq_mul,
            ← Function.iterate_succ_apply' σ (L - 1) u_in] at h1
          have hper : σ^[(L - 1).succ] u_in = u_in := by
            rw [show (L - 1).succ = L by omega]; exact Function.isPeriodicPt_minimalPeriod σ u_in
          rw [hper, hbridge u_in hu_pi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1; exact h1
      have hon_src : ∀ j < F.dist q₀, x (src (F.parent^[j] q₀)) ≠ 0 := by
        intro j; induction j with
        | zero =>
          intro _
          have hiter := cycle_unforced_recurrence σ w x lam v₀ (Function.minimalPeriod σ v₀)
            fun k _ ↦ by
              rw [Function.iterate_succ_apply']
              exact hq₀_unforced _ ((hpi_iter v₀ k).trans hv₀_pi)
          obtain ⟨k, hk, hkeq⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ v₀ (src q₀)).mp
            (Quotient.exact (hv₀_pi.trans (hsrc_pi hq₀_notU).symm))
          have hke := hiter k hk.le; rw [hkeq] at hke
          intro hz; simp only [Function.iterate_zero_apply] at hz; rw [hz, mul_zero] at hke
          exact mul_ne_zero
            (Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun _ _ ↦ hw_pos _).ne')
            hxv₀ hke.symm
        | succ j ih =>
          intro hj; have hcne := ih (Nat.lt_of_succ_lt hj)
          let qprev := F.parent^[j] q₀; let qcur := F.parent^[j + 1] q₀
          have hu_pi : π (dst qprev) = qcur := by
            rw [hdst_pi (F.iterate_parent_not_mem (Nat.lt_of_succ_lt hj)),
              ← Function.iterate_succ_apply' F.parent j q₀]
          obtain ⟨k, hk, hkeq⟩ :=
            (mem_cycle_iff_exists_lt_minimalPeriod σ (dst qprev) (src qcur)).mp
              (Quotient.exact (hu_pi.trans
                (hsrc_pi (F.iterate_parent_not_mem hj)).symm))
          have hfk := hstep_forced j (Nat.lt_of_succ_lt hj) k hk; rw [hkeq] at hfk
          intro hz; rw [hz, mul_zero] at hfk
          exact mul_ne_zero (mul_ne_zero
            (Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun _ _ ↦ hw_pos _).ne')
            (pow_ne_zero _ hlam_ne)) hcne hfk.symm
      let m := F.dist q₀; let qprev := F.parent^[m - 1] q₀
      let qm := F.parent^[m] q₀; let u_in := dst qprev
      have hqmU : qm ∈ U_Q := F.iterate_parent_mem q₀
      have hcne : x (src qprev) ≠ 0 := hon_src (m - 1) (by omega)
      have hu_pi : π u_in = qm := by
        rw [hdst_pi (F.iterate_parent_not_mem (by omega)),
          ← Function.iterate_succ_apply' F.parent (m - 1) q₀, show (m - 1).succ = m by omega]
      have hforced := hstep_forced (m - 1) (by omega); rw [Nat.sub_add_cancel hcd_pos] at hforced
      let L := Function.minimalPeriod σ u_in
      obtain ⟨v_s, hv_s_pi, hvs_sensed⟩ := hqmU
      obtain ⟨i₀, hi₀_vs⟩ := mem_sensedVertices_iff.mp hvs_sensed
      have hex_j : ∃ j < L, H i₀ (σ^[j] u_in) ≠ 0 :=
        let ⟨j, hj, heq⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ u_in v_s).mp
          (Quotient.exact (hu_pi.trans hv_s_pi.symm)); ⟨j, hj, heq ▸ hi₀_vs⟩
      let j₀ := Nat.find hex_j
      have hj₀_spec : j₀ < L ∧ H i₀ (σ^[j₀] u_in) ≠ 0 := Nat.find_spec hex_j
      have hj₀_min : ∀ j < j₀, H i₀ (σ^[j] u_in) = 0 := fun j hj ↦ by
        by_contra hne; exact Nat.find_min hex_j hj ⟨lt_trans hj hj₀_spec.1, hne⟩
      intro hHx; have h0 := congr_fun hHx i₀
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.zero_apply] at h0
      rw [hsum_on_cycle u_in i₀ fun v hnot ↦ by
        by_cases hvU : π v ∈ U_Q
        · rw [hoff v fun hm ↦ hnot (Quotient.exact (hu_pi.trans
            (F.eq_root_of_mem_target_of_mem_path hvU hm).symm)), mul_zero]
        · have hH0 : H i₀ v = 0 := by
            by_contra hne; exact hvU ⟨v, rfl, mem_sensedVertices_iff.mpr ⟨i₀, hne⟩⟩
          rw [hH0, Complex.ofReal_zero, zero_mul]] at h0
      let coeff : ℕ → ℝ := fun j ↦
        H i₀ (σ^[j] u_in) * ∏ t ∈ Finset.range j, w_sensed (σ^[t] u_in)
      have hpoly0 : ∑ j ∈ Finset.range L, (coeff j : ℂ) * lam ^ (L - 1 - j) = 0 := by
        have hmul0 : (lam ^ L - (R qm : ℂ) ^ L) *
            ∑ j ∈ Finset.range L, (H i₀ (σ^[j] u_in) : ℂ) * x (σ^[j] u_in) = 0 := by
          rw [h0, mul_zero]
        rw [Finset.mul_sum] at hmul0
        have hrew : ∑ j ∈ Finset.range L,
            (lam ^ L - (R qm : ℂ) ^ L) * ((H i₀ (σ^[j] u_in) : ℂ) * x (σ^[j] u_in)) =
            x (src qprev) * ∑ j ∈ Finset.range L, (coeff j : ℂ) * lam ^ (L - 1 - j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hfj := hforced j (Finset.mem_range.mp hj)
          have hw_eq : ∏ t ∈ Finset.range j, w (σ^[t] u_in) =
              ∏ t ∈ Finset.range j, w_sensed (σ^[t] u_in) := Finset.prod_congr rfl fun t _ ↦ by
            have hm : π (σ^[t] u_in) ∈ U_Q := by
              rw [(hpi_iter u_in t).trans hu_pi]
              exact ⟨v_s, hv_s_pi, mem_sensedVertices_iff.mpr ⟨i₀, hi₀_vs⟩⟩
            simp only [w, hm, ↓reduceIte]
          rw [hw_eq] at hfj
          calc _ = (H i₀ (σ^[j] u_in) : ℂ) *
                ((lam ^ L - (R qm : ℂ) ^ L) * x (σ^[j] u_in)) := by ring
            _ = (H i₀ (σ^[j] u_in) : ℂ) *
                  (((∏ t ∈ Finset.range j, w_sensed (σ^[t] u_in) : ℝ) : ℂ) *
                    lam ^ (L - 1 - j) * x (src qprev)) := by rw [hfj]
            _ = x (src qprev) * ((coeff j : ℂ) * lam ^ (L - 1 - j)) := by
                simp only [coeff, Complex.ofReal_mul]; ring
        rw [hrew] at hmul0; exact (mul_eq_zero.mp hmul0).resolve_left hcne
      have hcauchy_eq : cauchyTerm u_in i₀ = (∑ j ∈ Finset.range L, |coeff j|) / |coeff j₀| := by
        dsimp only [cauchyTerm]; split_ifs with h
        · rfl
        · exact absurd hex_j h
      exact poly_sum_ne_zero_of_cauchy coeff lam hj₀_spec.1
        (mul_ne_zero hj₀_spec.2 (Finset.prod_pos fun _ _ ↦ hws_pos _).ne')
        (fun j hj ↦ by simp [coeff, hj₀_min j hj]) (by linarith)
        (by rw [← hcauchy_eq]; exact (hcauchy_lt_M u_in i₀).trans hlam_gt_M) hpoly0
  refine ⟨A, hsupp, det_ne_zero_of_mulVec_injective fun x y hxy ↦ by
    by_contra hne
    have hsub : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    let z : V → ℂ := fun v ↦ ((x - y) v : ℂ)
    have hz : z ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (funext fun v ↦ Complex.ofReal_injective (congr_fun h0 v)))
    have hAz : (A.map (algebraMap ℝ ℂ)) *ᵥ z = (0 : ℂ) • z := by
      ext u
      simpa [Matrix.mulVec, dotProduct, z] using congrArg (algebraMap ℝ ℂ) (congr_fun hsub u)
    exact (hpbh 0 z hz hAz).1 rfl,
    Matrix.isObservable_real_iff_pbh.mpr fun lam x hx heig ↦ (hpbh lam x hx heig).2⟩

/-- Any structurally full-rank finite digraph in which every vertex reaches a sensed vertex is
structurally observable. -/
theorem isStructurallyObservable_of_isStructurallyFullRank_of_reachable
    {S V : Type*} [Fintype V] [DecidableEq V] [Finite S] {G : Digraph V} {H : Matrix S V ℝ}
    (hrank : G.IsStructurallyFullRank)
    (hreach : ∀ v : V, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u) :
    IsStructurallyObservable G H :=
  let ⟨A, hsupp, _, hobs⟩ :=
    exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable hrank hreach
  isStructurallyObservable_iff.mpr ⟨A, hsupp, hobs⟩

/-- Any structurally full-rank finite digraph in which every sink strongly connected component
contains a sensed vertex is structurally observable. -/
theorem isStructurallyObservable_of_scc_sensed
    {S V : Type*} [Fintype V] [DecidableEq V] [Finite S] {G : Digraph V} {H : Matrix S V ℝ}
    (hrank : G.IsStructurallyFullRank)
    (hsink : ∀ C : G.SCC, C.IsSink → (C.carrier ∩ sensedVertices H).Nonempty) :
    IsStructurallyObservable G H := by
  refine isStructurallyObservable_of_isStructurallyFullRank_of_reachable hrank fun v ↦ ?_
  obtain ⟨C, hCsink, hle⟩ := G.exists_isSink_le (G.toSCC v)
  obtain ⟨u, huC, huS⟩ := hsink C hCsink
  exact ⟨u, huS, by rw [← Digraph.toSCC_le_iff, Digraph.SCC.mem_carrier.mp huC]; exact hle⟩

/-- Any reflexive finite digraph in which every sink strongly connected component contains a sensed
vertex is structurally observable. -/
theorem isStructurallyObservable_of_isReflexive_of_scc_sensed
    {S V : Type*} [Fintype V] [DecidableEq V] [Finite S] {G : Digraph V} {H : Matrix S V ℝ}
    (hrefl : G.IsReflexive)
    (hsink : ∀ C : G.SCC, C.IsSink → (C.carrier ∩ sensedVertices H).Nonempty) :
    IsStructurallyObservable G H :=
  isStructurallyObservable_of_scc_sensed (Digraph.IsStructurallyFullRank.of_isReflexive hrefl) hsink

/-! ### Concrete Non-Reflexive Witness -/

/-- Concrete witness: the non-reflexive directed `2`-cycle on `Fin 2` with a single sensor at
vertex `0` is structurally full-rank and structurally observable. -/
theorem exists_structurallyObservable_cycle_fin_two :
    ∃ (G : Digraph (Fin 2)) (H : Matrix Unit (Fin 2) ℝ),
      ¬ G.IsReflexive ∧ G.IsStructurallyFullRank ∧ IsStructurallyObservable G H := by
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
  let H : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ v ↦ if v = 0 then 1 else 0
  have hnotrefl : ¬ G.IsReflexive := fun h ↦ h.adj_self 0 rfl
  have hrank : G.IsStructurallyFullRank :=
    Digraph.isStructurallyFullRank_iff.mpr ⟨Equiv.swap 0 1, fun v ↦ by fin_cases v <;> decide⟩
  have hreach : ∀ v : Fin 2, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u := fun v ↦
    ⟨0, mem_sensedVertices_iff.mpr ⟨(), by simp [H]⟩, by
      fin_cases v
      · exact .refl
      · exact .single (by decide)⟩
  exact ⟨G, H, hnotrefl, hrank,
    isStructurallyObservable_of_isStructurallyFullRank_of_reachable hrank hreach⟩

end Matrix

end
