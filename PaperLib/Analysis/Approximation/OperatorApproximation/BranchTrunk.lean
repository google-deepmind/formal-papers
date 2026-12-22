module

public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Branch–Trunk (DeepONet) and Chen–Chen Operator Universal Approximation

Develops the abstract and constructive universal approximation theory for nonlinear continuous
operators `G : V → C(K₂, ℝ)` between function spaces under standard Lean axioms:

1. Schauder tent partition-of-unity finite-rank operator approximation
   (`PaperLib.ContinuousMap.exists_schauder_partition_approx`,
   `PaperLib.ContinuousMap.exists_pos_finite_rank_approx`,
   `PaperLib.ContinuousMap.exists_finite_rank_approx`) for compact spaces `V` and `Y`.
2. Stone–Weierstrass characterization and uniform density of the sensor-evaluation polynomial
   subalgebra `PaperLib.ContinuousMap.sensorEvalSubalgebra`
   (`PaperLib.ContinuousMap.mem_sensorEvalSubalgebra_iff`,
   `PaperLib.ContinuousMap.dense_sensorEvalSubalgebra`,
   `PaperLib.ContinuousMap.exists_sensor_mvPolynomial_approx`,
   `PaperLib.ContinuousMap.exists_pos_sensor_mvPolynomial_approx`).
3. The Branch–Trunk (DeepONet) Universal Approximation Theorem (`G u x ≈ ⟪g(u(y)), f(x)⟫_ℝ`) with
   continuous Euclidean branch and trunk maps
   (`PaperLib.ContinuousMap.exists_pos_branch_trunk_approx`,
   `PaperLib.ContinuousMap.exists_branch_trunk_approx`).
4. Chen & Chen's (1995) Tauber–Wiener Operator Universal Approximation Theorem for arbitrary
   (continuous or discontinuous, bounded or unbounded) Tauber–Wiener activations `g : ℝ → ℝ`
   (`PaperLib.Real.IsTauberWiener.exists_pos_operator_approx`,
   `PaperLib.Real.IsTauberWiener.exists_operator_approx`), establishing both pointwise `< ε` and
   uniform supremum `sSup < ε` bounds on `V × K₂`.

## Main definitions

* `PaperLib.ContinuousMap.sensorEvalMap`: point-evaluation functional `u ↦ u y` on `V ⊆ C(K₁, ℝ)`.
* `PaperLib.ContinuousMap.sensorEvalSubalgebra`: the unital `ℝ`-subalgebra of `C(V, ℝ)` generated
  by point-evaluation functionals.

## Main results

* `PaperLib.ContinuousMap.exists_schauder_partition_approx`,
  `PaperLib.ContinuousMap.exists_pos_finite_rank_approx`,
  `PaperLib.ContinuousMap.exists_finite_rank_approx`: Schauder tent partition of unity and
  finite-rank operator approximation.
* `PaperLib.ContinuousMap.mem_sensorEvalSubalgebra_iff`,
  `PaperLib.ContinuousMap.dense_sensorEvalSubalgebra`,
  `PaperLib.ContinuousMap.exists_sensor_mvPolynomial_approx`,
  `PaperLib.ContinuousMap.exists_pos_sensor_mvPolynomial_approx`: algebraic characterization and
  Stone–Weierstrass density of sensor-evaluation polynomials.
* `PaperLib.ContinuousMap.exists_pos_branch_trunk_approx`,
  `PaperLib.ContinuousMap.exists_branch_trunk_approx`: Branch–Trunk (DeepONet) universal
  approximation theorem.
* `PaperLib.Real.IsTauberWiener.exists_pos_operator_approx`,
  `PaperLib.Real.IsTauberWiener.exists_operator_approx`: Chen–Chen Tauber–Wiener operator
  universal approximation theorem.

## References

* T. Chen and H. Chen, *Universal approximation to nonlinear operators by neural networks with
  arbitrary activation functions and its application to dynamical systems*, IEEE Transactions on
  Neural Networks **6** (1995), no. 4, 911–917. DOI: `10.1109/72.392253`.
* L. Lu, P. Jin, G. Pang, Z. Zhang, and G. E. Karniadakis, *Learning nonlinear operators via
  DeepONet based on the universal approximation theorem of operators*, Nature Machine Intelligence
  **3** (2021), 218–229. DOI: `10.1038/s42256-021-00302-5`.
* S. Lanthaler, S. Mishra, and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning
  framework in infinite dimensions*, Transactions of Mathematics and Its Applications **6** (2022),
  no. 1, tnac001. DOI: `10.1093/imatrm/tnac001`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften, Springer, Berlin, 1993. DOI: `10.1007/978-3-662-02888-9`.
* Zecheng Zhang, Wing Tat Leung, Hayden Schaeffer, *BelNet: Basis enhanced learning, a mesh-free
  neural operator*, arXiv:2212.07336 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.ContinuousMap

/-! ### 1. Schauder Tent Partition-of-Unity Finite-Rank Operator Approximation -/

/-- **Schauder tent partition-of-unity operator approximation** on a nonempty compact space `V`:
for any compact spaces `V` (`Nonempty V`) and `Y`, continuous `G : V → C(Y, ℝ)`, and `δ > 0`,
there exist a positive rank `R`, a `δ`-net `w : Fin R → C(Y, ℝ)` in `Set.range G`, and a
nonnegative continuous partition of unity `γ : Fin R → C(V, ℝ)` (`∑ r, γ r u = 1`) such that
`‖G u - ∑ r, γ r u • w r‖ < δ` for all `u : V` and `sSup < δ` over `V`. -/
theorem exists_schauder_partition_approx {V Y : Type*} [TopologicalSpace V] [CompactSpace V]
    [Nonempty V] [TopologicalSpace Y] [CompactSpace Y] {G : V → C(Y, ℝ)} (hG : Continuous G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (_ : 0 < R) (w : Fin R → C(Y, ℝ)) (γ : Fin R → C(V, ℝ)),
      (∀ r, w r ∈ Set.range G) ∧
        (∀ u : V, ∃ r, ‖G u - w r‖ < δ) ∧
        (∀ r u, 0 ≤ γ r u) ∧
        (∀ u, ∑ r, γ r u = 1) ∧
        (∀ u : V, ‖G u - ∑ r, γ r u • w r‖ < δ) ∧
        BddAbove (Set.range fun u : V ↦ ‖G u - ∑ r, γ r u • w r‖) ∧
        sSup (Set.range fun u : V ↦ ‖G u - ∑ r, γ r u • w r‖) < δ := by
  classical
  have hK : IsCompact (Set.range G) := isCompact_range hG
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun v : V ↦ Metric.ball (G v) δ)
    (fun _ ↦ Metric.isOpen_ball) (by
      rintro _ ⟨u, rfl⟩
      exact Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self hδ⟩)
  have hs_mem : ∀ u : V, ∃ v ∈ s, ‖G u - G v‖ < δ := fun u ↦ by
    rcases Set.mem_iUnion₂.mp (hs_cov (Set.mem_range_self u)) with ⟨v, hvs, hv_ball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hv_ball
    exact ⟨v, hvs, hv_ball⟩
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨v₀, hv₀s, -⟩ := hs_mem u₀
  let R : ℕ := s.card
  have hR : 0 < R := Finset.card_pos.mpr ⟨v₀, hv₀s⟩
  let e : Fin R ≃ s := (Fintype.equivFinOfCardEq (by simp [R])).symm
  let w : Fin R → C(Y, ℝ) := fun r ↦ G (e r).val
  let tent : Fin R → C(V, ℝ) := fun r ↦
    ⟨fun u ↦ max 0 (δ - ‖G u - w r‖),
      continuous_const.max (continuous_const.sub (hG.sub continuous_const).norm)⟩
  have htent_nonneg : ∀ (r : Fin R) (u : V), 0 ≤ tent r u := fun _ _ ↦ le_max_left 0 _
  have hex_pos : ∀ u : V, ∃ r : Fin R, ‖G u - w r‖ < δ ∧ 0 < tent r u := fun u ↦ by
    obtain ⟨v, hvs, hlt⟩ := hs_mem u
    let r : Fin R := e.symm ⟨v, hvs⟩
    have her : w r = G v := by simp [w, r]
    refine ⟨r, her ▸ hlt, ?_⟩
    change 0 < max 0 (δ - ‖G u - w r‖)
    rw [her]
    exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right 0 _)
  let denom : C(V, ℝ) := ∑ r : Fin R, tent r
  have hdenom_pos : ∀ u : V, 0 < denom u := fun u ↦ by
    obtain ⟨r₀, -, hr₀⟩ := hex_pos u
    have hsum : denom u = ∑ r : Fin R, tent r u := by simp [denom]
    rw [hsum]
    exact lt_of_lt_of_le hr₀
      (Finset.single_le_sum (fun r _ ↦ htent_nonneg r u) (Finset.mem_univ r₀))
  let γ : Fin R → C(V, ℝ) := fun r ↦
    ⟨fun u ↦ tent r u / denom u,
      (tent r).continuous.div denom.continuous fun u ↦ (hdenom_pos u).ne'⟩
  have hγ_nonneg : ∀ (r : Fin R) (u : V), 0 ≤ γ r u :=
    fun r u ↦ div_nonneg (htent_nonneg r u) (hdenom_pos u).le
  have hγ_sum : ∀ u : V, ∑ r : Fin R, γ r u = 1 := fun u ↦ by
    have hsum : ∑ r : Fin R, tent r u = denom u := by simp [denom]
    calc ∑ r : Fin R, γ r u
        = (∑ r : Fin R, tent r u) / denom u := (Finset.sum_div _ _ _).symm
      _ = denom u / denom u := by rw [hsum]
      _ = 1 := div_self (hdenom_pos u).ne'
  have hnorm_lt : ∀ u : V, ‖G u - ∑ r : Fin R, γ r u • w r‖ < δ := fun u ↦ by
    have hdiff : G u - ∑ r : Fin R, γ r u • w r = ∑ r : Fin R, γ r u • (G u - w r) := by
      calc G u - ∑ r : Fin R, γ r u • w r
          = (∑ r : Fin R, γ r u) • G u - ∑ r : Fin R, γ r u • w r := by rw [hγ_sum u, one_smul]
        _ = ∑ r : Fin R, (γ r u • G u - γ r u • w r) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        _ = ∑ r : Fin R, γ r u • (G u - w r) :=
            Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
    obtain ⟨r₀, hr₀_norm, hr₀_tent⟩ := hex_pos u
    have hr₀_γ : 0 < γ r₀ u := div_pos hr₀_tent (hdenom_pos u)
    rw [hdiff]
    calc ‖∑ r : Fin R, γ r u • (G u - w r)‖
        ≤ ∑ r : Fin R, ‖γ r u • (G u - w r)‖ := norm_sum_le _ _
      _ = ∑ r : Fin R, γ r u * ‖G u - w r‖ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ_nonneg r u)]
      _ < ∑ r : Fin R, γ r u * δ := by
          refine Finset.sum_lt_sum (fun r _ ↦ ?_)
            ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left hr₀_norm hr₀_γ⟩
          rcases eq_or_lt_of_le (htent_nonneg r u) with h0 | hpos
          · have hγ0 : γ r u = 0 := by change tent r u / denom u = 0; rw [← h0, zero_div]
            simp [hγ0]
          · have hlt : ‖G u - w r‖ < δ := by
              change 0 < max 0 (δ - ‖G u - w r‖) at hpos
              have hsub : 0 < δ - ‖G u - w r‖ := by
                by_contra hle; push Not at hle
                rw [max_eq_left hle] at hpos; exact lt_irrefl 0 hpos
              exact sub_pos.mp hsub
            exact mul_le_mul_of_nonneg_left hlt.le (hγ_nonneg r u)
      _ = δ := by rw [← Finset.sum_mul, hγ_sum u, one_mul]
  let err : V → ℝ := fun u ↦ ‖G u - ∑ r : Fin R, γ r u • w r‖
  have herr_cont : Continuous err := by
    have hsum_cont : Continuous (fun u : V ↦ ∑ r : Fin R, γ r u • w r) :=
      Finset.induction_on (Finset.univ : Finset (Fin R)) (by simpa using continuous_const)
        fun r t hrt ih ↦ by
          simp_rw [Finset.sum_insert hrt]
          exact ((γ r).continuous.smul (continuous_const (y := w r))).add ih
    exact (hG.sub hsum_cont).norm
  obtain ⟨u_max, -, hu_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty herr_cont.continuousOn
  have hbdd : BddAbove (Set.range err) :=
    ⟨err u_max, by rintro _ ⟨u, rfl⟩; exact hu_max (Set.mem_univ u)⟩
  have hsup : sSup (Set.range err) < δ :=
    (csSup_le (Set.range_nonempty err)
      (by rintro _ ⟨u, rfl⟩; exact hu_max (Set.mem_univ u))).trans_lt (hnorm_lt u_max)
  exact ⟨R, hR, w, γ, fun r ↦ ⟨(e r).val, rfl⟩,
    fun u ↦ by obtain ⟨r, hr, -⟩ := hex_pos u; exact ⟨r, hr⟩,
    hγ_nonneg, hγ_sum, hnorm_lt, hbdd, hsup⟩

/-- **Schauder tent finite-rank operator approximation** (positive-rank form, arbitrary compact
`V`): for any compact topological spaces `V` and `Y`, continuous operator `G : V → C(Y, ℝ)`, and
`ε > 0`, there exist `R > 0`, `γ : Fin R → C(V, ℝ)`, and `w : Fin R → C(Y, ℝ)` such that
`|G u x - ∑ r, γ r u * w r x| < ε` for all `u : V` and `x : Y`. -/
theorem exists_pos_finite_rank_approx {V Y : Type*} [TopologicalSpace V] [CompactSpace V]
    [TopologicalSpace Y] [CompactSpace Y] {G : V → C(Y, ℝ)} (hG : Continuous G) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (R : ℕ) (_ : 0 < R) (γ : Fin R → C(V, ℝ)) (w : Fin R → C(Y, ℝ)),
      ∀ (u : V) (x : Y), |G u x - ∑ r : Fin R, γ r u * w r x| < ε := by
  by_cases hV : Nonempty V
  · obtain ⟨R, hR, w, γ, -, -, -, -, hnorm, -, -⟩ := exists_schauder_partition_approx hG hε
    refine ⟨R, hR, γ, w, fun u x ↦ ?_⟩
    have hpt : |(G u - ∑ r : Fin R, γ r u • w r) x| ≤ ‖G u - ∑ r : Fin R, γ r u • w r‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (G u - ∑ r, γ r u • w r) x
    have heq : (G u - ∑ r : Fin R, γ r u • w r) x = G u x - ∑ r : Fin R, γ r u * w r x := by
      simp
    rw [heq] at hpt
    exact hpt.trans_lt (hnorm u)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact ⟨1, Nat.one_pos, 0, 0, fun u ↦ isEmptyElim u⟩

/-- **Schauder tent finite-rank operator approximation**: for any compact topological spaces `V`
and `Y`, continuous `G : V → C(Y, ℝ)`, and `ε > 0`, `G` is uniformly approximated within `ε` on
`V × Y` by a finite tensor sum `∑ r : Fin R, γ r u * w r x`. -/
theorem exists_finite_rank_approx {V Y : Type*} [TopologicalSpace V] [CompactSpace V]
    [TopologicalSpace Y] [CompactSpace Y] {G : V → C(Y, ℝ)} (hG : Continuous G) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (R : ℕ) (γ : Fin R → C(V, ℝ)) (w : Fin R → C(Y, ℝ)),
      ∀ (u : V) (x : Y), |G u x - ∑ r : Fin R, γ r u * w r x| < ε := by
  obtain ⟨R, -, γ, w, h⟩ := exists_pos_finite_rank_approx hG hε
  exact ⟨R, γ, w, h⟩

/-! ### 2. Sensor-Evaluation Subalgebra and Finite-Sensor Polynomial Density -/

/-- Point-evaluation functional `u ↦ u y` restricted to `V ⊆ C(K₁, ℝ)` as an element of
`C(V, ℝ)`. -/
def sensorEvalMap {X : Type*} [TopologicalSpace X] {K₁ : Set X} (V : Set C(K₁, ℝ)) (y : K₁) :
    C(V, ℝ) :=
  ⟨fun u : V ↦ (u : C(K₁, ℝ)) y, (continuous_eval_const y).comp continuous_subtypeVal⟩

/-- Definitional unfolding of `PaperLib.ContinuousMap.sensorEvalMap`. -/
theorem sensorEvalMap_def {X : Type*} [TopologicalSpace X] {K₁ : Set X} (V : Set C(K₁, ℝ))
    (y : K₁) :
    sensorEvalMap V y =
      ⟨fun u : V ↦ (u : C(K₁, ℝ)) y, (continuous_eval_const y).comp continuous_subtypeVal⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.ContinuousMap.sensorEvalMap`. -/
@[simp, grind =]
theorem sensorEvalMap_apply {X : Type*} [TopologicalSpace X] {K₁ : Set X} (V : Set C(K₁, ℝ))
    (y : K₁) (u : V) : sensorEvalMap V y u = (u : C(K₁, ℝ)) y := by rfl

/-- The unital `ℝ`-subalgebra $\mathcal{A}_{\mathrm{ev}} \subseteq C(V, \mathbb{R})$ generated by
the point-evaluation functionals `{sensorEvalMap V y | y : K₁}`. -/
def sensorEvalSubalgebra {X : Type*} [TopologicalSpace X] {K₁ : Set X} (V : Set C(K₁, ℝ)) :
    Subalgebra ℝ C(V, ℝ) :=
  Algebra.adjoin ℝ (Set.range (sensorEvalMap V))

/-- Definitional unfolding of `PaperLib.ContinuousMap.sensorEvalSubalgebra`. -/
theorem sensorEvalSubalgebra_def {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (V : Set C(K₁, ℝ)) :
    sensorEvalSubalgebra V = Algebra.adjoin ℝ (Set.range (sensorEvalMap V)) := by rfl

private lemma aeval_continuousMap_apply {α σ : Type*} [TopologicalSpace α]
    (ev : σ → C(α, ℝ)) (p : MvPolynomial σ ℝ) (u : α) :
    (MvPolynomial.aeval ev p) u = MvPolynomial.eval (fun s ↦ ev s u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p₁ s ih => simp [ih]

private lemma continuous_mvPolynomial_eval {ι : Type*} (p : MvPolynomial ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ MvPolynomial.eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have heq : (fun v : ι → ℝ ↦ MvPolynomial.eval v (MvPolynomial.C a)) = fun _ ↦ a :=
        funext fun _ ↦ MvPolynomial.eval_C a
      rw [heq]; exact continuous_const
  | add p₁ p₂ ih₁ ih₂ =>
      have heq : (fun v : ι → ℝ ↦ MvPolynomial.eval v (p₁ + p₂)) =
          fun v ↦ MvPolynomial.eval v p₁ + MvPolynomial.eval v p₂ :=
        funext fun v ↦ map_add (MvPolynomial.eval v) p₁ p₂
      rw [heq]; fun_prop
  | mul_X p₁ j ih =>
      have heq : (fun v : ι → ℝ ↦ MvPolynomial.eval v (p₁ * MvPolynomial.X j)) =
          fun v ↦ MvPolynomial.eval v p₁ * v j :=
        funext fun v ↦ by simp
      rw [heq]; fun_prop

/-- **Algebraic characterization of `PaperLib.ContinuousMap.sensorEvalSubalgebra`**: `Φ : C(V, ℝ)`
belongs to `sensorEvalSubalgebra V` if and only if `Φ` is given by evaluating a multivariate
polynomial `P` at finitely many sensor points `y : Fin N → K₁`. -/
theorem mem_sensorEvalSubalgebra_iff {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {V : Set C(K₁, ℝ)} {Φ : C(V, ℝ)} :
    Φ ∈ sensorEvalSubalgebra V ↔
      ∃ (N : ℕ) (y : Fin N → K₁) (P : MvPolynomial (Fin N) ℝ),
        ∀ u : V, Φ u = MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) P := by
  classical
  rw [sensorEvalSubalgebra_def, ← MvPolynomial.aeval_range (R := ℝ), AlgHom.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨p₀, rfl⟩
    let S : Finset K₁ := p₀.vars
    let S_set : Set K₁ := (S : Set K₁)
    have hmem : p₀ ∈ MvPolynomial.supported ℝ S_set := MvPolynomial.mem_supported_vars p₀
    rw [MvPolynomial.supported_eq_range_rename, AlgHom.mem_range] at hmem
    obtain ⟨p₁, hp₁⟩ := hmem
    let e : Fin S.card ≃ S_set := (Fintype.equivFinOfCardEq (by simp [S_set])).symm
    refine ⟨S.card, fun j ↦ (e j).val, MvPolynomial.rename e.symm p₁, fun u ↦ ?_⟩
    rw [MvPolynomial.eval_rename]
    have hcomp : ((fun j : Fin S.card ↦ (u : C(K₁, ℝ)) (e j).val) ∘ e.symm) =
        ((fun pt : K₁ ↦ (u : C(K₁, ℝ)) pt) ∘ (Subtype.val : S_set → K₁)) := by
      ext s; simp
    rw [hcomp, ← MvPolynomial.eval_rename, hp₁, aeval_continuousMap_apply]
    rfl
  · rintro ⟨N, y, P, hΦ⟩
    refine ⟨MvPolynomial.rename y P, ?_⟩
    ext u
    rw [aeval_continuousMap_apply]
    have hsensor : (fun s : K₁ ↦ sensorEvalMap V s u) = fun s : K₁ ↦ (u : C(K₁, ℝ)) s := rfl
    rw [hsensor, MvPolynomial.eval_rename, hΦ u]
    rfl

private lemma sensorEvalSubalgebra_separatesPoints {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (V : Set C(K₁, ℝ)) : (sensorEvalSubalgebra V).SeparatesPoints := by
  intro u₁ u₂ hu
  obtain ⟨pt, hpt⟩ := DFunLike.ne_iff.mp (Subtype.coe_ne_coe.mpr hu)
  exact ⟨sensorEvalMap V pt,
    ⟨sensorEvalMap V pt, Algebra.subset_adjoin ⟨pt, rfl⟩, rfl⟩, hpt⟩

/-- **Stone–Weierstrass density of sensor-evaluation polynomials**: for any compact subset
`V ⊆ C(K₁, ℝ)`, `PaperLib.ContinuousMap.sensorEvalSubalgebra V` is norm-dense in `C(V, ℝ)`. -/
theorem dense_sensorEvalSubalgebra {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) : Dense (sensorEvalSubalgebra V : Set C(V, ℝ)) := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  refine Metric.dense_iff.mpr fun Φ δ hδ ↦ ?_
  obtain ⟨⟨q, hq⟩, hdist⟩ :=
    _root_.ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (sensorEvalSubalgebra V) (sensorEvalSubalgebra_separatesPoints V) Φ δ hδ
  exact ⟨q, by simpa [Metric.mem_ball, dist_eq_norm] using hdist, hq⟩

private lemma exists_sensor_mvPolynomial_approx_aux {X : Type*} [TopologicalSpace X]
    {K₁ : Set X} {V : Set C(K₁, ℝ)} (hV : IsCompact V) {R : ℕ}
    (γ : Fin R → C(V, ℝ)) {δ : ℝ} (hδ : 0 < δ) (extra : Finset K₁) :
    ∃ (S : Finset K₁), extra ⊆ S ∧ ∃ (P : Fin R → MvPolynomial (Fin S.card) ℝ)
      (e : Fin S.card ≃ S),
      (∀ (r : Fin R) (u : V),
        |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (e j).val) (P r)| < δ) ∧
      (∀ r : Fin R,
        BddAbove (Set.range fun u : V ↦
          |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (e j).val) (P r)|) ∧
        sSup (Set.range fun u : V ↦
          |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (e j).val) (P r)|) < δ) := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have hnear : ∀ r : Fin R, ∃ p : MvPolynomial K₁ ℝ,
      ‖MvPolynomial.aeval (sensorEvalMap V) p - γ r‖ < δ / 2 := fun r ↦ by
    obtain ⟨⟨q, hqA⟩, hq_lt⟩ :=
      _root_.ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (sensorEvalSubalgebra V) (sensorEvalSubalgebra_separatesPoints V) (γ r) (δ / 2)
        (half_pos hδ)
    have hq_range : q ∈ (MvPolynomial.aeval (R := ℝ) (sensorEvalMap V)).range := by
      rwa [MvPolynomial.aeval_range (R := ℝ), ← sensorEvalSubalgebra_def]
    obtain ⟨p, rfl⟩ := hq_range
    exact ⟨p, hq_lt⟩
  choose p₀ hp₀ using hnear
  let S : Finset K₁ := (Finset.univ.biUnion fun r : Fin R ↦ (p₀ r).vars) ∪ extra
  let S_set : Set K₁ := (S : Set K₁)
  have hextra : extra ⊆ S := Finset.subset_union_right
  have hp_supp : ∀ r : Fin R, ∃ p₁ : MvPolynomial S_set ℝ,
      MvPolynomial.rename (Subtype.val : S_set → K₁) p₁ = p₀ r := fun r ↦ by
    have hvars : ((p₀ r).vars : Set K₁) ⊆ S_set := by
      exact_mod_cast (Finset.subset_biUnion_of_mem (fun i ↦ (p₀ i).vars)
        (Finset.mem_univ r)).trans Finset.subset_union_left
    have hmem : p₀ r ∈ MvPolynomial.supported ℝ S_set :=
      (MvPolynomial.mem_supported (R := ℝ)).mpr hvars
    rw [MvPolynomial.supported_eq_range_rename, AlgHom.mem_range] at hmem
    exact hmem
  choose p₁ hp₁ using hp_supp
  let e : Fin S.card ≃ S_set := (Fintype.equivFinOfCardEq (by simp [S_set])).symm
  let P : Fin R → MvPolynomial (Fin S.card) ℝ := fun r ↦ MvPolynomial.rename e.symm (p₁ r)
  have hhalf : ∀ (r : Fin R) (u : V),
      |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (e j).val) (P r)| < δ / 2 := fun r u ↦ by
    have heval : MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (e j).val) (P r) =
        (MvPolynomial.aeval (sensorEvalMap V) (p₀ r)) u := by
      dsimp only [P]
      rw [MvPolynomial.eval_rename]
      have hcomp : ((fun j : Fin S.card ↦ (u : C(K₁, ℝ)) (e j).val) ∘ e.symm) =
          ((fun pt : K₁ ↦ (u : C(K₁, ℝ)) pt) ∘ (Subtype.val : S_set → K₁)) := by
        ext s; simp
      rw [hcomp, ← MvPolynomial.eval_rename, hp₁ r, aeval_continuousMap_apply]
      rfl
    rw [heval, abs_sub_comm]
    have hle : |(MvPolynomial.aeval (sensorEvalMap V) (p₀ r) - γ r) u| ≤
        ‖MvPolynomial.aeval (sensorEvalMap V) (p₀ r) - γ r‖ := by
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (MvPolynomial.aeval (sensorEvalMap V) (p₀ r) - γ r) u
    exact hle.trans_lt (hp₀ r)
  refine ⟨S, hextra, P, e, fun r u ↦ (hhalf r u).trans (half_lt_self hδ), fun r ↦ ?_⟩
  exact (PaperLib.Real.forall_lt_and_sSup_range_lt_of_forall_lt_half hδ (hhalf r)).2

/-- **Finite-sensor evaluation polynomial density**: for any topological space `X`, subset
`K₁ ⊆ X`, compact subset `V ⊆ C(K₁, ℝ)`, finite family `γ : Fin R → C(V, ℝ)`, and `δ > 0`, there
exist finitely many shared sensor points `y : Fin N → K₁` and multivariate polynomials
`P : Fin R → MvPolynomial (Fin N) ℝ` uniformly approximating every `γ r` within `δ` on `V` (both
pointwise and in `sSup`). -/
theorem exists_sensor_mvPolynomial_approx {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {R : ℕ} (γ : Fin R → C(V, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (y : Fin N → K₁) (P : Fin R → MvPolynomial (Fin N) ℝ),
      (∀ (r : Fin R) (u : V),
        |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r)| < δ) ∧
      (∀ r : Fin R,
        BddAbove (Set.range fun u : V ↦
          |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r)|) ∧
        sSup (Set.range fun u : V ↦
          |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r)|) < δ) := by
  classical
  obtain ⟨S, -, P, e, hpt, hsup⟩ := exists_sensor_mvPolynomial_approx_aux hV γ hδ ∅
  exact ⟨S.card, fun j ↦ (e j).val, P, hpt, hsup⟩

/-- Positive-sensor form of `PaperLib.ContinuousMap.exists_sensor_mvPolynomial_approx`: when
`K₁.Nonempty`, the number of sensors `N` can be chosen strictly positive (`0 < N`). -/
theorem exists_pos_sensor_mvPolynomial_approx {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) {V : Set C(K₁, ℝ)} (hV : IsCompact V) {R : ℕ} (γ : Fin R → C(V, ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (_ : 0 < N) (y : Fin N → K₁) (P : Fin R → MvPolynomial (Fin N) ℝ),
      (∀ (r : Fin R) (u : V),
        |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r)| < δ) ∧
      (∀ r : Fin R,
        BddAbove (Set.range fun u : V ↦
          |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r)|) ∧
        sSup (Set.range fun u : V ↦
          |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r)|) < δ) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hK₁
  let pt₀ : K₁ := ⟨y₀, hy₀⟩
  obtain ⟨S, hextra, P, e, hpt, hsup⟩ := exists_sensor_mvPolynomial_approx_aux hV γ hδ {pt₀}
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨pt₀, hextra (Finset.mem_singleton_self pt₀)⟩
  exact ⟨S.card, hS_pos, fun j ↦ (e j).val, P, hpt, hsup⟩

/-! ### 3. Branch–Trunk (DeepONet) Universal Approximation Theorem -/

private lemma exists_branch_trunk_from_sensors {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    {d N K : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    {V : Set C(K₁, ℝ)} {G : V → C(K₂, ℝ)} (γ : Fin K → C(V, ℝ)) (w : Fin K → C(K₂, ℝ))
    (y : Fin N → K₁) (P : Fin K → MvPolynomial (Fin N) ℝ) {ε : ℝ} (hε : 0 < ε)
    (hrank : ∀ (u : V) (x : K₂), |G u x - ∑ r : Fin K, γ r u * w r x| < ε / 2)
    (hpoly : ∀ [CompactSpace K₂] (r : Fin K) (u : V),
      |γ r u - MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r)| <
        (ε / 2) / (1 + ∑ s : Fin K, ‖w s‖)) :
    ∃ (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
      (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)),
      Continuous g ∧ Continuous f ∧
        ∀ (u : V) (x : K₂),
          |G u x -
            ⟪g (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
              f (x : EuclideanSpace ℝ (Fin d))⟫_ℝ| < ε := by
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  let B : ℝ := 1 + ∑ r : Fin K, ‖w r‖
  have hB_pos : 0 < B := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ norm_nonneg (w r)]
  let δ : ℝ := (ε / 2) / B
  have hδ_pos : 0 < δ := div_pos (half_pos hε) hB_pos
  choose wExt hwExt using fun r : Fin K ↦ ContinuousMap.exists_restrict_eq hK₂.isClosed (w r)
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K) :=
    fun z ↦ WithLp.toLp 2 fun r ↦ MvPolynomial.eval z.ofLp (P r)
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K) :=
    fun x ↦ WithLp.toLp 2 fun r ↦ wExt r x
  have hg_cont : Continuous g :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun r ↦
      (continuous_mvPolynomial_eval (P r)).comp (PiLp.continuous_ofLp 2 _)
  have hf_cont : Continuous f :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun r ↦ (wExt r).continuous
  refine ⟨g, f, hg_cont, hf_cont, fun u x ↦ ?_⟩
  have hwExt_eq : ∀ r : Fin K, wExt r (x : EuclideanSpace ℝ (Fin d)) = w r x := fun r ↦ by
    simpa using DFunLike.congr_fun (hwExt r) x
  have hinner : ⟪g (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
      f (x : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ∑ r : Fin K, MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r) * w r x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [g, f, dotProduct, hwExt_eq, mul_comm]
  rw [hinner]
  have hdiff : |(∑ r : Fin K, γ r u * w r x) -
      ∑ r : Fin K, MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r) * w r x| < ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ r : Fin K, (γ r u * w r x -
            MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r) * w r x)|
        ≤ ∑ r : Fin K, |γ r u -
            MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r)| * |w r x| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [← sub_mul, abs_mul]
      _ ≤ ∑ r : Fin K, δ * ‖w r‖ := by
          gcongr with r
          · exact (hpoly r u).le
          · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (w r) x
      _ = δ * ∑ r : Fin K, ‖w r‖ := (Finset.mul_sum _ _ _).symm
      _ < δ * B := mul_lt_mul_of_pos_left (by dsimp only [B]; linarith) hδ_pos
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hB_pos.ne'
  have h1 := hrank u x
  have htri := abs_sub_le (G u x) (∑ r : Fin K, γ r u * w r x)
    (∑ r : Fin K, MvPolynomial.eval (fun j ↦ (u : C(K₁, ℝ)) (y j)) (P r) * w r x)
  linarith

/-- **Branch–Trunk (DeepONet) Universal Approximation Theorem** (positive sensor and latent-width
form): for any topological space `X`, nonempty `K₁ ⊆ X`, compact `K₂ ⊆ EuclideanSpace ℝ (Fin d)`,
compact `V ⊆ C(K₁, ℝ)`, continuous operator `G : V → C(K₂, ℝ)`, and `ε > 0`, there exist positive
sensor count `N > 0`, latent dimension `K > 0`, sensors `y : Fin N → K₁`, a continuous branch map
`g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)`, and a continuous trunk map
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)` uniformly approximating `G` within `ε`
on `V × K₂`. -/
theorem exists_pos_branch_trunk_approx {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) {d : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < N) (_ : 0 < K) (y : Fin N → K₁)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
      (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)),
      Continuous g ∧ Continuous f ∧
        ∀ (u : V) (x : K₂),
          |G u x -
            ⟪g (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
              f (x : EuclideanSpace ℝ (Fin d))⟫_ℝ| < ε := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  obtain ⟨K, hK_pos, γ, w, hrank⟩ := exists_pos_finite_rank_approx hG (half_pos hε)
  have hB_pos : 0 < 1 + ∑ r : Fin K, ‖w r‖ := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ norm_nonneg (w r)]
  obtain ⟨N, hN_pos, y, P, hpoly, -⟩ :=
    exists_pos_sensor_mvPolynomial_approx hK₁ hV γ (div_pos (half_pos hε) hB_pos)
  obtain ⟨g, f, hg_cont, hf_cont, happrox⟩ :=
    exists_branch_trunk_from_sensors hK₂ γ w y P hε hrank fun r u ↦ by convert hpoly r u
  exact ⟨N, K, hN_pos, hK_pos, y, g, f, hg_cont, hf_cont, happrox⟩

/-- **Branch–Trunk (DeepONet) Universal Approximation Theorem** (general `K₁` form, allowing empty
`K₁` while retaining positive latent width `0 < K`): for any topological space `X`, `K₁ ⊆ X`,
compact `K₂ ⊆ EuclideanSpace ℝ (Fin d)`, compact `V ⊆ C(K₁, ℝ)`, continuous `G : V → C(K₂, ℝ)`,
and `ε > 0`, there exist `N : ℕ`, `K > 0`, sensors `y : Fin N → K₁`, and continuous maps
`g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)` and
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)` uniformly approximating `G` within `ε`. -/
theorem exists_branch_trunk_approx {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂) {V : Set C(K₁, ℝ)}
    (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < K) (y : Fin N → K₁)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
      (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)),
      Continuous g ∧ Continuous f ∧
        ∀ (u : V) (x : K₂),
          |G u x -
            ⟪g (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
              f (x : EuclideanSpace ℝ (Fin d))⟫_ℝ| < ε := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  obtain ⟨K, hK_pos, γ, w, hrank⟩ := exists_pos_finite_rank_approx hG (half_pos hε)
  have hB_pos : 0 < 1 + ∑ r : Fin K, ‖w r‖ := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ norm_nonneg (w r)]
  obtain ⟨N, y, P, hpoly, -⟩ :=
    exists_sensor_mvPolynomial_approx hV γ (div_pos (half_pos hε) hB_pos)
  obtain ⟨g, f, hg_cont, hf_cont, happrox⟩ :=
    exists_branch_trunk_from_sensors hK₂ γ w y P hε hrank fun r u ↦ by convert hpoly r u
  exact ⟨N, K, hK_pos, y, g, f, hg_cont, hf_cont, happrox⟩

end PaperLib.ContinuousMap

/-! ### 4. Chen–Chen Tauber–Wiener Operator Universal Approximation -/

namespace PaperLib.Real

private lemma exists_chen_chen_from_branch_trunk {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d N R : ℕ} (hR : 0 < R)
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (y : Fin N → K₁)
    {gBr : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin R)} (hgBr : Continuous gBr)
    {fTr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin R)} (hfTr : Continuous fTr)
    {η : ℝ} (hη : 0 < η)
    (hbt : ∀ (u : V) (x : K₂),
      |G u x - ⟪gBr (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
        fTr (x : EuclideanSpace ℝ (Fin d))⟫_ℝ| < η / 3) :
    ∃ (M K : ℕ) (_ : 0 < M) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d)),
      ∀ (u : V) (x : K₂),
        |G u x - ∑ k : Fin K, ∑ i : Fin M,
          c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
            g (⟪ω k, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ k)| < η := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  let samp : V → EuclideanSpace ℝ (Fin N) :=
    fun u ↦ WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)
  have hsamp : Continuous samp :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
      (continuous_eval_const (y j)).comp continuous_subtypeVal
  let brCont : Fin R → C(V, ℝ) := fun r ↦
    ⟨fun u ↦ (gBr (samp u)).ofLp r,
      (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp (hgBr.comp hsamp)⟩
  let trCont : Fin R → C(K₂, ℝ) := fun r ↦
    ⟨fun x ↦ (fTr (x : EuclideanSpace ℝ (Fin d))).ofLp r,
      (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp (hfTr.comp continuous_subtypeVal)⟩
  have hbt_sum : ∀ (u : V) (x : K₂),
      |G u x - ∑ r : Fin R, brCont r u * trCont r x| < η / 3 := fun u x ↦ by
    have hinner : ⟪gBr (samp u), fTr (x : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        ∑ r : Fin R, brCont r u * trCont r x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    have h0 := hbt u x
    change |G u x - ⟪gBr (samp u), fTr (x : EuclideanSpace ℝ (Fin d))⟫_ℝ| < η / 3 at h0
    rwa [hinner] at h0
  let B_br : ℝ := 1 + ∑ r : Fin R, ‖brCont r‖
  have hB_br_pos : 0 < B_br := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ norm_nonneg (brCont r)]
  let δ_tr : ℝ := (η / 3) / B_br
  have hδ_tr_pos : 0 < δ_tr := div_pos (div_pos hη three_pos) hB_br_pos
  have htr_ex : ∀ r : Fin R, ∃ (S : ℕ) (_ : 0 < S) (β ζ' : Fin S → ℝ)
      (ω' : Fin S → EuclideanSpace ℝ (Fin d)),
      ∀ x : K₂,
        |trCont r x - ∑ s : Fin S, β s * g (⟪ω' s, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ' s)| <
          δ_tr := fun r ↦ by
    obtain ⟨S, hS, β, ζ', ω', hpt, -, -⟩ :=
      hg.exists_euclidean_ridge_approx hK₂ (trCont r) hδ_tr_pos
    exact ⟨S, hS, β, ζ', ω', hpt⟩
  choose S hS β ζ' ω' htr_approx using htr_ex
  let trApprox : Fin R → K₂ → ℝ := fun r x ↦
    ∑ s : Fin (S r), β r s * g (⟪ω' r s, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ' r s)
  have htrApprox_le : ∀ (r : Fin R) (x : K₂), |trApprox r x| ≤ δ_tr + ‖trCont r‖ := fun r x ↦ by
    have h1 : |trApprox r x - trCont r x| < δ_tr := by
      rw [abs_sub_comm]; exact htr_approx r x
    have h2 : |trCont r x| ≤ ‖trCont r‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (trCont r) x
    have htri : |trApprox r x| ≤ |trApprox r x - trCont r x| + |trCont r x| := by
      calc |trApprox r x| = |(trApprox r x - trCont r x) + trCont r x| := by ring_nf
        _ ≤ |trApprox r x - trCont r x| + |trCont r x| := abs_add_le _ _
    linarith
  let B_tr : ℝ := 1 + ∑ r : Fin R, (δ_tr + ‖trCont r‖)
  have hB_tr_pos : 0 < B_tr := by
    have hsum0 : 0 ≤ ∑ r : Fin R, (δ_tr + ‖trCont r‖) :=
      Finset.sum_nonneg fun r _ ↦ add_nonneg hδ_tr_pos.le (norm_nonneg (trCont r))
    linarith
  let δ_br : ℝ := (η / 3) / B_tr
  have hδ_br_pos : 0 < δ_br := div_pos (div_pos hη three_pos) hB_tr_pos
  have hKsamp : IsCompact (Set.range samp) := isCompact_range hsamp
  have hbr_ex : ∀ r : Fin R, ∃ (M_r : ℕ) (_ : 0 < M_r) (c_r θ_r : Fin M_r → ℝ)
      (εVec : Fin M_r → EuclideanSpace ℝ (Fin N)),
      ∀ z ∈ Set.range samp,
        |(gBr z).ofLp r - ∑ i : Fin M_r, c_r i * g (⟪εVec i, z⟫_ℝ + θ_r i)| < δ_br := fun r ↦ by
    obtain ⟨M_r, hM_r, c_r, θ_r, εVec, hpt, -, -⟩ :=
      hg.exists_euclidean_ridge_approx_of_continuousOn hKsamp
        (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp hgBr).continuousOn) hδ_br_pos
    exact ⟨M_r, hM_r, c_r, θ_r, εVec, hpt⟩
  choose M_r hM_r c_r θ_r εVec hbr_approx using hbr_ex
  let r₀ : Fin R := ⟨0, hR⟩
  let M : ℕ := Finset.univ.sup' ⟨r₀, Finset.mem_univ r₀⟩ M_r
  have hMr_le : ∀ r : Fin R, M_r r ≤ M := fun r ↦ Finset.le_sup' M_r (Finset.mem_univ r)
  have hM_pos : 0 < M := lt_of_lt_of_le (hM_r r₀) (hMr_le r₀)
  let cPad : Fin R → Fin M → ℝ := fun r i ↦
    if hi : i.val < M_r r then c_r r ⟨i.val, hi⟩ else 0
  let θPad : Fin R → Fin M → ℝ := fun r i ↦
    if hi : i.val < M_r r then θ_r r ⟨i.val, hi⟩ else 0
  let εPad : Fin R → Fin M → Fin N → ℝ := fun r i j ↦
    if hi : i.val < M_r r then (εVec r ⟨i.val, hi⟩).ofLp j else 0
  let brApprox : Fin R → V → ℝ := fun r u ↦
    ∑ i : Fin M, cPad r i * g (∑ j : Fin N, εPad r i j * (u : C(K₁, ℝ)) (y j) + θPad r i)
  have hbrPad_eq : ∀ (r : Fin R) (u : V), brApprox r u =
      ∑ i₀ : Fin (M_r r), c_r r i₀ * g (⟪εVec r i₀, samp u⟫_ℝ + θ_r r i₀) := fun r u ↦ by
    have hmap : ∑ i ∈ Finset.univ.map (Fin.castLEEmb (hMr_le r)),
          cPad r i * g (∑ j : Fin N, εPad r i j * (u : C(K₁, ℝ)) (y j) + θPad r i) =
        brApprox r u := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hge : M_r r ≤ i.val := by
        by_contra hlt; push Not at hlt
        exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [cPad, not_lt.mpr hge]
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    have hc : cPad r (Fin.castLE (hMr_le r) i₀) = c_r r i₀ := by simp [cPad]
    have hθ : θPad r (Fin.castLE (hMr_le r) i₀) = θ_r r i₀ := by simp [θPad]
    have hε_eq : ∀ j : Fin N, εPad r (Fin.castLE (hMr_le r) i₀) j = (εVec r i₀).ofLp j :=
      fun j ↦ by simp [εPad]
    change cPad r (Fin.castLE (hMr_le r) i₀) *
        g (∑ j : Fin N, εPad r (Fin.castLE (hMr_le r) i₀) j * (u : C(K₁, ℝ)) (y j) +
          θPad r (Fin.castLE (hMr_le r) i₀)) = _
    rw [hc, hθ]
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hε_eq j]; exact mul_comm _ _
  let Idx := Σ r : Fin R, Fin (S r)
  have : Nonempty Idx := ⟨⟨r₀, ⟨0, hS r₀⟩⟩⟩
  let K : ℕ := Fintype.card Idx
  have hK_pos : 0 < K := Fintype.card_pos
  let e : Fin K ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨M, K, hM_pos, hK_pos,
    fun k i ↦ β (e k).1 (e k).2 * cPad (e k).1 i,
    fun k ↦ ζ' (e k).1 (e k).2,
    fun k i ↦ θPad (e k).1 i,
    fun k i j ↦ εPad (e k).1 i j,
    fun k ↦ ω' (e k).1 (e k).2, fun u x ↦ ?_⟩
  have hprod : (∑ k : Fin K, ∑ i : Fin M,
        (β (e k).1 (e k).2 * cPad (e k).1 i) *
          g (∑ j : Fin N, εPad (e k).1 i j * (u : C(K₁, ℝ)) (y j) + θPad (e k).1 i) *
          g (⟪ω' (e k).1 (e k).2, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ' (e k).1 (e k).2)) =
      ∑ r : Fin R, brApprox r u * trApprox r x := by
    calc (∑ k : Fin K, ∑ i : Fin M,
            (β (e k).1 (e k).2 * cPad (e k).1 i) *
              g (∑ j : Fin N, εPad (e k).1 i j * (u : C(K₁, ℝ)) (y j) + θPad (e k).1 i) *
              g (⟪ω' (e k).1 (e k).2, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ' (e k).1 (e k).2))
        = ∑ p : Idx, ∑ i : Fin M,
            (β p.1 p.2 * cPad p.1 i) *
              g (∑ j : Fin N, εPad p.1 i j * (u : C(K₁, ℝ)) (y j) + θPad p.1 i) *
              g (⟪ω' p.1 p.2, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ' p.1 p.2) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ r : Fin R, ∑ s : Fin (S r), ∑ i : Fin M,
            (cPad r i * g (∑ j : Fin N, εPad r i j * (u : C(K₁, ℝ)) (y j) + θPad r i)) *
              (β r s * g (⟪ω' r s, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ' r s)) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ r : Fin R, brApprox r u * trApprox r x := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rfl
  rw [hprod]
  have h1 : |G u x - ∑ r : Fin R, brCont r u * trCont r x| < η / 3 := hbt_sum u x
  have h2 : |(∑ r : Fin R, brCont r u * trCont r x) -
      ∑ r : Fin R, brCont r u * trApprox r x| < η / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ r : Fin R, (brCont r u * trCont r x - brCont r u * trApprox r x)|
        ≤ ∑ r : Fin R, |brCont r u| * |trCont r x - trApprox r x| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ r : Fin R, ‖brCont r‖ * δ_tr := by
          gcongr with r
          · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (brCont r) u
          · exact (htr_approx r x).le
      _ = (∑ r : Fin R, ‖brCont r‖) * δ_tr := (Finset.sum_mul _ _ _).symm
      _ < B_br * δ_tr := mul_lt_mul_of_pos_right (by dsimp only [B_br]; linarith) hδ_tr_pos
      _ = η / 3 := mul_div_cancel₀ (η / 3) hB_br_pos.ne'
  have h3 : |(∑ r : Fin R, brCont r u * trApprox r x) -
      ∑ r : Fin R, brApprox r u * trApprox r x| < η / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ r : Fin R, (brCont r u * trApprox r x - brApprox r u * trApprox r x)|
        ≤ ∑ r : Fin R, |brCont r u - brApprox r u| * |trApprox r x| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [← sub_mul, abs_mul]
      _ ≤ ∑ r : Fin R, δ_br * (δ_tr + ‖trCont r‖) := by
          gcongr with r
          · rw [hbrPad_eq r u]
            exact (hbr_approx r (samp u) (Set.mem_range_self u)).le
          · exact htrApprox_le r x
      _ = δ_br * ∑ r : Fin R, (δ_tr + ‖trCont r‖) := (Finset.mul_sum _ _ _).symm
      _ < δ_br * B_tr := mul_lt_mul_of_pos_left (by dsimp only [B_tr]; linarith) hδ_br_pos
      _ = η / 3 := div_mul_cancel₀ (η / 3) hB_tr_pos.ne'
  have htri₁ := abs_sub_le (G u x) (∑ r : Fin R, brCont r u * trCont r x)
    (∑ r : Fin R, brApprox r u * trApprox r x)
  have htri₂ := abs_sub_le (∑ r : Fin R, brCont r u * trCont r x)
    (∑ r : Fin R, brCont r u * trApprox r x) (∑ r : Fin R, brApprox r u * trApprox r x)
  linarith

/-- **Chen–Chen Tauber–Wiener Operator Universal Approximation Theorem** (positive-dimension form):
for any Tauber–Wiener activation `g : ℝ → ℝ` (continuous or discontinuous, bounded or unbounded),
topological space `X`, nonempty `K₁ ⊆ X`, compact `K₂ ⊆ EuclideanSpace ℝ (Fin d)`, compact
`V ⊆ C(K₁, ℝ)`, continuous operator `G : V → C(K₂, ℝ)`, and `ε > 0`, there exist positive widths
`M, N, K > 0`, sensors `y : Fin N → K₁`, and parameters `c, ζ, θ, εCoeff, ω` uniformly
approximating `G` within `ε` on `V × K₂` both pointwise and in `sSup`. -/
theorem IsTauberWiener.exists_pos_operator_approx {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} (hK₁ : K₁.Nonempty) {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁),
      (∀ (u : V) (x : K₂),
        |G u x - ∑ k : Fin K, ∑ i : Fin M,
          c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
            g (⟪ω k, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ k)| < ε) ∧
        BddAbove (Set.range fun ux : V × K₂ ↦
          |G ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
            c k i * g (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
              g (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ k)|) ∧
        sSup (Set.range fun ux : V × K₂ ↦
          |G ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
            c k i * g (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
              g (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ k)|) < ε := by
  obtain ⟨N, R, hN, hR, y, gBr, fTr, hgBr, hfTr, hbt⟩ :=
    ContinuousMap.exists_pos_branch_trunk_approx hK₁ hK₂ hV hG (div_pos (half_pos hε) three_pos)
  obtain ⟨M, K, hM, hK, c, ζ, θ, εCoeff, ω, hhalf⟩ :=
    exists_chen_chen_from_branch_trunk hg hR hK₂ hV y hgBr hfTr (half_pos hε) hbt
  obtain ⟨hpt, hbdd, hsup⟩ :=
    forall_lt_and_sSup_range_lt_of_forall_lt_half hε fun ux : V × K₂ ↦ hhalf ux.1 ux.2
  exact ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, fun u x ↦ hpt (u, x), hbdd, hsup⟩

/-- **Chen–Chen Tauber–Wiener Operator Universal Approximation Theorem** (general `K₁` form,
allowing empty `K₁` while retaining positive widths `0 < M` and `0 < K`): every continuous operator
`G : V → C(K₂, ℝ)` on compact `V ⊆ C(K₁, ℝ)` and compact `K₂ ⊆ EuclideanSpace ℝ (Fin d)` is
uniformly approximated within `ε` (both pointwise and in `sSup`) by a finite two-layer `g`-operator
network. -/
theorem IsTauberWiener.exists_operator_approx {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁),
      (∀ (u : V) (x : K₂),
        |G u x - ∑ k : Fin K, ∑ i : Fin M,
          c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
            g (⟪ω k, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ k)| < ε) ∧
        BddAbove (Set.range fun ux : V × K₂ ↦
          |G ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
            c k i * g (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
              g (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ k)|) ∧
        sSup (Set.range fun ux : V × K₂ ↦
          |G ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
            c k i * g (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
              g (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ k)|) < ε := by
  obtain ⟨N, R, hR, y, gBr, fTr, hgBr, hfTr, hbt⟩ :=
    ContinuousMap.exists_branch_trunk_approx hK₂ hV hG (div_pos (half_pos hε) three_pos)
  obtain ⟨M, K, hM, hK, c, ζ, θ, εCoeff, ω, hhalf⟩ :=
    exists_chen_chen_from_branch_trunk hg hR hK₂ hV y hgBr hfTr (half_pos hε) hbt
  obtain ⟨hpt, hbdd, hsup⟩ :=
    forall_lt_and_sSup_range_lt_of_forall_lt_half hε fun ux : V × K₂ ↦ hhalf ux.1 ux.2
  exact ⟨M, N, K, hM, hK, c, ζ, θ, εCoeff, ω, y, fun u x ↦ hpt (u, x), hbdd, hsup⟩

end PaperLib.Real
