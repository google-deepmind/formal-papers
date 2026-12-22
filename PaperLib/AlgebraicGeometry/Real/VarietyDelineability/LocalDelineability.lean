module

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.AnalyticOrder
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.LocalBranch
import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.MultiplicityConservation

/-!
# Local Analytic Variety Delineability for Two-Variable Polynomial Systems

Combines local real analytic branch continuation (`LocalBranch`) and local lower semicontinuity of
complex intersection multiplicity (`MultiplicityConservation`) to establish local analytic variety
delineability for two-equation real polynomial systems `(f, g)` over a real analytic submanifold
`S ⊆ ℝ^d` along which `(f, g)` has constant finite total complex multiplicity `N`, a nonzero
generalized discriminant `D` has constant ambient order, and every real common zero is regular in
at least one fiber partial derivative.

## Main declarations

- `PaperLib.AlgebraicGeometry.exists_local_analyticVarietyDelineable_of_constant_multiplicity`:
  every point `x₀ ∈ S` admits an open neighborhood `U ⊆ ℝ^d` such that `![f, g]` is analytic
  variety delineable over `S ∩ U`.

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open AlgebraicGeometry Filter Function Metric Set Topology

namespace PaperLib.AlgebraicGeometry

private lemma exists_pairwise_disjoint_balls_finset {α : Type*} [MetricSpace α]
    (s : Finset α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Disjoint (Metric.ball u ε) (Metric.ball v ε) := by
  classical
  let δ : α × α → ℝ := fun p ↦ if p.1 = p.2 then 1 else dist p.1 p.2 / 2
  have hδ_pos : ∀ p ∈ s ×ˢ s, 0 < δ p := by
    rintro ⟨u, v⟩ _
    dsimp only [δ]
    split_ifs with h
    · exact one_pos
    · exact half_pos (dist_pos.2 h)
  let vals : Finset ℝ := insert 1 ((s ×ˢ s).image δ)
  let ε : ℝ := vals.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr'
    · exact one_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr'
      exact hδ_pos p hp
  refine ⟨ε, hε_pos, fun u hu v hv huv ↦ Set.disjoint_left.2 fun z hzu hzv ↦ ?_⟩
  have hle : ε ≤ dist u v / 2 := by
    have hmem : δ (u, v) ∈ vals :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_product.2 ⟨hu, hv⟩))
    have hmin := Finset.min'_le vals _ hmem
    simpa only [δ, huv, ↓reduceIte] using hmin
  rw [Metric.mem_ball] at hzu hzv
  have htri : dist u v ≤ dist u z + dist z v := dist_triangle u z v
  rw [dist_comm u z] at htri
  linarith

private lemma ofReal_eval_eq_eval_specializeBase {d t : ℕ} (x : Fin d → ℝ) (y : Fin t → ℝ)
    (h : MvPolynomial (Fin d ⊕ Fin t) ℝ) :
    (MvPolynomial.eval (Sum.elim x y) h : ℂ) =
      MvPolynomial.eval (fun j ↦ (y j : ℂ))
        (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) h) := by
  rw [eval_specializeBase]
  have hsum : Sum.elim (fun i ↦ (x i : ℂ)) (fun j ↦ (y j : ℂ)) =
      fun k ↦ (algebraMap ℝ ℂ) (Sum.elim x y k) := by
    ext k; cases k <;> rfl
  rw [hsum]
  simpa using MvPolynomial.hom_eval₂ h (RingHom.id ℝ) (algebraMap ℝ ℂ) (Sum.elim x y)

/-- **Local analytic variety delineability for two-variable polynomial systems**:
let `f, g ∈ ℝ[x_0, …, x_{d-1}, y_0, y_1]` admit a nonzero generalized discriminant `D ∈ ℝ[x]`.
Let `S ⊆ ℝ^d` be a `dim`-dimensional real analytic submanifold over which `![f, g]` has constant
finite total complex multiplicity `N`, `D` has constant `orderAt`, and every real common zero
`(x, y) ∈ S × ℝ^2` has at least one nonzero fiber partial derivative. Then every `x₀ ∈ S` has an
open neighborhood `U ⊆ ℝ^d` such that `![f, g]` is analytic variety delineable over `S ∩ U`. -/
theorem exists_local_analyticVarietyDelineable_of_constant_multiplicity {d dim N : ℕ}
    {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ} {D : MvPolynomial (Fin d) ℝ}
    (hD : IsGeneralizedDiscriminant ![f, g] D) (hD_ne : D ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S)
    (hN : HasConstantTotalComplexMultiplicity ![f, g] S N)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    (hreg : ∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) g = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ S) :
    ∃ U : Set (Fin d → ℝ), IsOpen U ∧ x₀ ∈ U ∧ IsAnalyticVarietyDelineable dim ![f, g] (S ∩ U) := by
  classical
  let spec (x : Fin d → ℝ) (h : MvPolynomial (Fin d ⊕ Fin 2) ℝ) : MvPolynomial (Fin 2) ℂ :=
    specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) h
  let sys (x : Fin d → ℝ) : Fin 2 → MvPolynomial (Fin 2) ℂ := ![spec x f, spec x g]
  have hsys_eq (x : Fin d → ℝ) :
      (fun i : Fin 2 ↦ specializeBase (algebraMap ℝ ℂ) (fun r ↦ (x r : ℂ)) (![f, g] i)) =
        sys x := by
    ext i; fin_cases i <;> rfl
  have hzero_set_eq (x : Fin d → ℝ) :
      {w : Fin 2 → ℂ | ∀ i : Fin 2, MvPolynomial.eval w (sys x i) = 0} =
        {w : Fin 2 → ℂ | MvPolynomial.eval w (spec x f) = 0 ∧
          MvPolynomial.eval w (spec x g) = 0} := by
    ext w; simp [sys, Fin.forall_fin_two]
  obtain ⟨W₀, hW₀_set_raw, hW₀_sum_raw⟩ := hasConstantTotalComplexMultiplicity_iff.1 hN x₀ hx₀
  have hW₀_set : (↑W₀ : Set (Fin 2 → ℂ)) =
      {w : Fin 2 → ℂ | MvPolynomial.eval w (spec x₀ f) = 0 ∧
        MvPolynomial.eval w (spec x₀ g) = 0} := by
    rw [hW₀_set_raw, ← hzero_set_eq x₀]
    ext w; exact forall_congr' fun i ↦ by rw [← congrFun (hsys_eq x₀) i]
  have hW₀_sum : ∑ w ∈ W₀, complexIntersectionMult (sys x₀) w = (N : ℕ∞) := by
    rw [← hW₀_sum_raw]; exact Finset.sum_congr rfl fun w _ ↦ by rw [hsys_eq x₀]
  have hmult_ne_top : ∀ w ∈ W₀, complexIntersectionMult (sys x₀) w ≠ ⊤ := fun w hw htop ↦ by
    have hle : complexIntersectionMult (sys x₀) w ≤ ∑ u ∈ W₀, complexIntersectionMult (sys x₀) u :=
      Finset.single_le_sum (fun _ _ ↦ bot_le) hw
    rw [htop, hW₀_sum, top_le_iff] at hle
    exact ENat.natCast_ne_top N hle
  let m : (Fin 2 → ℂ) → ℕ := fun w ↦ (complexIntersectionMult (sys x₀) w).toNat
  have hm_eq : ∀ w ∈ W₀, (m w : ℕ∞) = complexIntersectionMult (sys x₀) w := fun w hw ↦
    ENat.natCast_toNat (hmult_ne_top w hw)
  have hm_pos : ∀ w ∈ W₀, 0 < m w := fun w hw ↦ by
    have hmem : w ∈ (↑W₀ : Set (Fin 2 → ℂ)) := hw
    rw [hW₀_set] at hmem
    have hpos : 0 < complexIntersectionMult (sys x₀) w :=
      complexIntersectionMult_pos_iff.2 fun i ↦ by fin_cases i <;> [exact hmem.1; exact hmem.2]
    rw [← hm_eq w hw] at hpos
    exact_mod_cast hpos
  obtain ⟨ε, hε_pos, hε_disj⟩ := exists_pairwise_disjoint_balls_finset W₀
  let isReal : (Fin 2 → ℂ) → Prop := fun w ↦ ∀ j : Fin 2, (w j).im = 0
  let W₀_real : Finset (Fin 2 → ℂ) := W₀.filter isReal
  have hbranch_real : ∀ w : W₀_real,
      ∃ (U_w : Set (Fin d → ℝ)) (V_w : Set (Fin 2 → ℂ)) (θ_w : (Fin d → ℝ) → Fin 2 → ℝ),
        IsOpen U_w ∧ x₀ ∈ U_w ∧ IsOpen V_w ∧ w.val ∈ V_w ∧
        V_w ⊆ Metric.ball w.val ε ∧ AnalyticOnNhd ℝ θ_w U_w ∧
        (∀ x ∈ U_w, (fun j ↦ (θ_w x j : ℂ)) ∈ V_w) ∧
        (∀ x ∈ S ∩ U_w, ∀ z ∈ V_w,
          (MvPolynomial.eval z (spec x f) = 0 ∧ MvPolynomial.eval z (spec x g) = 0) ↔
          z = fun j ↦ (θ_w x j : ℂ)) ∧
        (∀ x ∈ S ∩ U_w,
          complexIntersectionMult (sys x) (fun j ↦ (θ_w x j : ℂ)) = (m w.val : ℕ∞)) := by
    rintro ⟨w, hw_filt⟩
    obtain ⟨hw₀, hwr⟩ := Finset.mem_filter.1 hw_filt
    let y₀ : Fin 2 → ℝ := fun j ↦ (w j).re
    have hy₀_eq : (fun j ↦ (y₀ j : ℂ)) = w := funext fun j ↦ Complex.ext rfl (hwr j).symm
    have hw_zero : MvPolynomial.eval w (spec x₀ f) = 0 ∧ MvPolynomial.eval w (spec x₀ g) = 0 := by
      have hmem : w ∈ (↑W₀ : Set (Fin 2 → ℂ)) := hw₀
      rwa [hW₀_set] at hmem
    have hf0 : MvPolynomial.eval (Sum.elim x₀ y₀) f = 0 := Complex.ofReal_eq_zero.1 <| by
      rw [ofReal_eval_eq_eval_specializeBase, hy₀_eq]; exact hw_zero.1
    have hg0 : MvPolynomial.eval (Sum.elim x₀ y₀) g = 0 := Complex.ofReal_eq_zero.1 <| by
      rw [ofReal_eval_eq_eval_specializeBase, hy₀_eq]; exact hw_zero.2
    obtain ⟨U₁, V₁, θ, hU₁, hx₀U₁, hV₁, hy₀V₁, hθ_an, hθ0, hiff₁, hmult₁⟩ :=
      exists_local_analytic_real_branch_of_pderiv_ne_zero hD hD_ne hS hD_ord hx₀ (hm_pos w hw₀)
        hf0 hg0 (by rw [hy₀_eq]; exact (hm_eq w hw₀).symm) (hreg x₀ hx₀ y₀ hf0 hg0)
    let V' : Set (Fin 2 → ℂ) := V₁ ∩ Metric.ball w ε
    have hV'_open : IsOpen V' := hV₁.inter Metric.isOpen_ball
    have hwV' : w ∈ V' := ⟨hy₀_eq ▸ hy₀V₁, Metric.mem_ball_self hε_pos⟩
    have hcont_lift : ContinuousOn (fun x ↦ (fun j ↦ (θ x j : ℂ))) U₁ :=
      continuousOn_pi.2 fun j ↦ Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply j).comp_continuousOn hθ_an.continuousOn)
    let U' : Set (Fin d → ℝ) := U₁ ∩ (fun x ↦ (fun j ↦ (θ x j : ℂ))) ⁻¹' V'
    have hU'_open : IsOpen U' := hcont_lift.isOpen_inter_preimage hU₁ hV'_open
    have hx₀U' : x₀ ∈ U' := ⟨hx₀U₁, by change (fun j ↦ (θ x₀ j : ℂ)) ∈ V'; rwa [hθ0, hy₀_eq]⟩
    refine ⟨U', V', θ, hU'_open, hx₀U', hV'_open, hwV', Set.inter_subset_right,
      hθ_an.mono Set.inter_subset_left, fun x hx ↦ hx.2,
      fun x hx z hz ↦ hiff₁ x ⟨hx.1, hx.2.1⟩ z hz.1,
      fun x hx ↦ hmult₁ x ⟨hx.1, hx.2.1⟩⟩
  choose U_real V_real θ_real hU_real hU_real_mem hV_real hV_real_mem hV_real_ball
    hθ_real_an hθ_real_in hθ_real_iff hθ_real_mult using hbranch_real
  have hnbhd_all : ∀ w : W₀,
      ∃ (U_w : Set (Fin d → ℝ)) (V_w : Set (Fin 2 → ℂ)),
        IsOpen U_w ∧ x₀ ∈ U_w ∧ IsOpen V_w ∧ w.val ∈ V_w ∧
        V_w ⊆ Metric.ball w.val ε ∧
        (isReal w.val → ∀ (hr : w.val ∈ W₀_real),
          V_w = V_real ⟨w.val, hr⟩ ∧ U_w = U_real ⟨w.val, hr⟩) ∧
        (¬ isReal w.val → ∀ z ∈ V_w, ∃ j : Fin 2, (z j).im ≠ 0) ∧
        (∀ x ∈ S ∩ U_w, ∀ (W WV : Finset (Fin 2 → ℂ)),
          (↑W : Set (Fin 2 → ℂ)) = {z : Fin 2 → ℂ |
            MvPolynomial.eval z (spec x f) = 0 ∧ MvPolynomial.eval z (spec x g) = 0} →
          (∀ z, z ∈ WV ↔ z ∈ W ∧ z ∈ V_w) →
          (m w.val : ℕ∞) ≤ ∑ z ∈ WV, complexIntersectionMult (sys x) z) := by
    rintro ⟨w, hw₀⟩
    by_cases hwr : isReal w
    · have hw_filt : w ∈ W₀_real := Finset.mem_filter.2 ⟨hw₀, hwr⟩
      let wr : W₀_real := ⟨w, hw_filt⟩
      refine ⟨U_real wr, V_real wr, hU_real wr, hU_real_mem wr, hV_real wr, hV_real_mem wr,
        hV_real_ball wr, fun _ _ ↦ ⟨rfl, rfl⟩, fun hnr ↦ absurd hwr hnr, ?_⟩
      intro x hx W WV hW hWV
      let z_x : Fin 2 → ℂ := fun j ↦ (θ_real wr x j : ℂ)
      have hz_inV : z_x ∈ V_real wr := hθ_real_in wr x hx.2
      have hz_zero : MvPolynomial.eval z_x (spec x f) = 0 ∧ MvPolynomial.eval z_x (spec x g) = 0 :=
        (hθ_real_iff wr x hx z_x hz_inV).2 rfl
      have hz_W : z_x ∈ W := by
        have : z_x ∈ (↑W : Set (Fin 2 → ℂ)) := hW.symm ▸ hz_zero
        exact this
      have hz_WV : z_x ∈ WV := (hWV z_x).2 ⟨hz_W, hz_inV⟩
      rw [← hθ_real_mult wr x hx]
      exact Finset.single_le_sum (fun _ _ ↦ bot_le) hz_WV
    · let nonRealSet : Set (Fin 2 → ℂ) := {z : Fin 2 → ℂ | ∃ j : Fin 2, (z j).im ≠ 0}
      have hnr_open : IsOpen nonRealSet := by
        have heq : nonRealSet = ⋃ j : Fin 2, (fun z : Fin 2 → ℂ ↦ (z j).im) ⁻¹' {0}ᶜ := by
          ext z; simp [nonRealSet]
        rw [heq]
        exact isOpen_iUnion fun j ↦
          isOpen_ne.preimage (Complex.continuous_im.comp (continuous_apply j))
      have hw_nr : w ∈ nonRealSet := by
        change ∃ j : Fin 2, (w j).im ≠ 0
        by_contra! hall
        exact hwr hall
      let V_w : Set (Fin 2 → ℂ) := nonRealSet ∩ Metric.ball w ε
      have hV_w_open : IsOpen V_w := hnr_open.inter Metric.isOpen_ball
      have hw_Vw : w ∈ V_w := ⟨hw_nr, Metric.mem_ball_self hε_pos⟩
      have hfin₀ : {z : Fin 2 → ℂ |
          MvPolynomial.eval z (spec x₀ f) = 0 ∧ MvPolynomial.eval z (spec x₀ g) = 0}.Finite := by
        rw [← hW₀_set]; exact W₀.finite_toSet
      have hev := exists_lower_bound_sum_complexIntersectionMult_in_nhds f g hfin₀
        (hm_eq w hw₀).symm (hm_pos w hw₀) hV_w_open hw_Vw
      obtain ⟨U_w, hU_sub, hU_open, hx₀U⟩ := _root_.eventually_nhds_iff.1 hev
      refine ⟨U_w, V_w, hU_open, hx₀U, hV_w_open, hw_Vw, Set.inter_subset_right,
        fun hr ↦ absurd hr hwr, fun _ z hz ↦ hz.1, fun x hx W WV hW hWV ↦ hU_sub x hx.2 W WV hW hWV⟩
  choose U_all V_all hU_all hU_all_mem _ _ hV_all_ball hV_all_real hV_all_nonreal
    hlower_all using hnbhd_all
  let U : Set (Fin d → ℝ) := ⋂ w : W₀, U_all w
  have hU_open : IsOpen U := isOpen_iInter_of_finite hU_all
  have hx₀U : x₀ ∈ U := Set.mem_iInter.2 hU_all_mem
  have hU_sub_real (wr : W₀_real) : U ⊆ U_real wr := by
    let w : W₀ := ⟨wr.val, (Finset.mem_filter.1 wr.property).1⟩
    have hEq := (hV_all_real w (Finset.mem_filter.1 wr.property).2 wr.property).2
    exact (Set.iInter_subset U_all w).trans hEq.subset
  have hcover_complex : ∀ x ∈ S ∩ U, ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval z (spec x f) = 0 → MvPolynomial.eval z (spec x g) = 0 →
      ∃ w : W₀, z ∈ V_all w := by
    intro x hx z hzf hzg
    obtain ⟨W, hW_raw, hW_sum_raw⟩ := hasConstantTotalComplexMultiplicity_iff.1 hN x hx.1
    have hW_set : (↑W : Set (Fin 2 → ℂ)) =
        {u : Fin 2 → ℂ | MvPolynomial.eval u (spec x f) = 0 ∧
          MvPolynomial.eval u (spec x g) = 0} := by
      rw [hW_raw, ← hzero_set_eq x]
      ext u; exact forall_congr' fun i ↦ by rw [← congrFun (hsys_eq x) i]
    have hW_sum : ∑ u ∈ W, complexIntersectionMult (sys x) u = (N : ℕ∞) := by
      rw [← hW_sum_raw]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hsys_eq x]
    let WV (w : W₀) : Finset (Fin 2 → ℂ) := W.filter (· ∈ V_all w)
    have hdisj_WV : (↑(Finset.univ : Finset W₀) : Set W₀).PairwiseDisjoint WV := by
      intro w₁ _ w₂ _ hne
      change Disjoint (WV w₁) (WV w₂)
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have hu₁V : u ∈ Metric.ball w₁.val ε := hV_all_ball w₁ (Finset.mem_filter.1 hu₁).2
      have hu₂V : u ∈ Metric.ball w₂.val ε := hV_all_ball w₂ (Finset.mem_filter.1 hu₂).2
      exact Set.disjoint_left.1
        (hε_disj w₁.val w₁.property w₂.val w₂.property (Subtype.coe_ne_coe.2 hne)) hu₁V hu₂V
    let W_union : Finset (Fin 2 → ℂ) := (Finset.univ : Finset W₀).biUnion WV
    have hsub_union : W_union ⊆ W := by
      intro u hu
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.1 hu
      exact (Finset.mem_filter.1 huw).1
    have hsum_N : (N : ℕ∞) = ∑ w : W₀, (m w.val : ℕ∞) := by
      rw [← hW₀_sum, ← Finset.sum_attach W₀]
      exact Finset.sum_congr rfl fun w _ ↦ (hm_eq w.val w.property).symm
    have hle_union : (N : ℕ∞) ≤ ∑ u ∈ W_union, complexIntersectionMult (sys x) u := by
      calc (N : ℕ∞) = ∑ w : W₀, (m w.val : ℕ∞) := hsum_N
        _ ≤ ∑ w : W₀, ∑ u ∈ WV w, complexIntersectionMult (sys x) u :=
            Finset.sum_le_sum fun w _ ↦
              hlower_all w x ⟨hx.1, Set.mem_iInter.1 hx.2 w⟩ W (WV w) hW_set
                (fun u ↦ Finset.mem_filter)
        _ = ∑ u ∈ W_union, complexIntersectionMult (sys x) u :=
            (Finset.sum_biUnion hdisj_WV).symm
    have hle_W : ∑ u ∈ W_union, complexIntersectionMult (sys x) u ≤ (N : ℕ∞) := by
      rw [← hW_sum]
      exact Finset.sum_le_sum_of_subset hsub_union
    have heq_union : ∑ u ∈ W_union, complexIntersectionMult (sys x) u = (N : ℕ∞) :=
      le_antisymm hle_W hle_union
    have hsum_split : ∑ u ∈ W_union, complexIntersectionMult (sys x) u +
        ∑ u ∈ W \ W_union, complexIntersectionMult (sys x) u = (N : ℕ∞) := by
      rw [add_comm, Finset.sum_sdiff hsub_union, hW_sum]
    have hsdiff_zero : ∑ u ∈ W \ W_union, complexIntersectionMult (sys x) u = 0 := by
      rw [heq_union] at hsum_split
      have hadd : (N : ℕ∞) + ∑ u ∈ W \ W_union, complexIntersectionMult (sys x) u = (N : ℕ∞) + 0 :=
        hsum_split.trans (add_zero _).symm
      exact WithTop.add_left_cancel (ENat.natCast_ne_top N) hadd
    have hz_W : z ∈ W := by
      have : z ∈ (↑W : Set (Fin 2 → ℂ)) := hW_set.symm ▸ ⟨hzf, hzg⟩
      exact this
    have hz_in_union : z ∈ W_union := by
      by_contra hz_not
      have hz_diff : z ∈ W \ W_union := Finset.mem_sdiff.2 ⟨hz_W, hz_not⟩
      have hpos : 0 < complexIntersectionMult (sys x) z :=
        complexIntersectionMult_pos_iff.2 fun i ↦ by fin_cases i <;> assumption
      have hle0 : complexIntersectionMult (sys x) z ≤ 0 := by
        rw [← hsdiff_zero]
        exact Finset.single_le_sum (fun _ _ ↦ bot_le) hz_diff
      exact not_lt_of_ge hle0 hpos
    obtain ⟨w, _, hzw⟩ := Finset.mem_biUnion.1 hz_in_union
    exact ⟨w, (Finset.mem_filter.1 hzw).2⟩
  let k : ℕ := W₀_real.card
  let e : Fin k ≃ W₀_real := (Finset.equivFin W₀_real).symm
  let θ : Fin k → (Fin d → ℝ) → (Fin 2 → ℝ) := fun j ↦ θ_real (e j)
  let m_sec : Fin k → ℕ := fun j ↦ m (e j).val
  refine ⟨U, hU_open, hx₀U, ?_⟩
  rw [isAnalyticVarietyDelineable_iff]
  refine ⟨k, θ, m_sec, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hSU_sub : S ∩ U ⊆ U_real (e j) := Set.inter_subset_right.trans (hU_sub_real (e j))
    exact ((hθ_real_an (e j)).mono hSU_sub).analyticOnSubmanifold
      (hS.inter hU_open ⟨x₀, hx₀, hx₀U⟩)
  · intro i j hij x hx hEq
    have hi_ball : (fun l ↦ (θ i x l : ℂ)) ∈ Metric.ball (e i).val ε :=
      hV_real_ball (e i) (hθ_real_in (e i) x (hU_sub_real (e i) hx.2))
    have hj_ball : (fun l ↦ (θ j x l : ℂ)) ∈ Metric.ball (e j).val ε :=
      hV_real_ball (e j) (hθ_real_in (e j) x (hU_sub_real (e j) hx.2))
    rw [hEq] at hi_ball
    have hne : (e i).val ≠ (e j).val := Subtype.coe_ne_coe.2 (e.injective.ne hij)
    exact Set.disjoint_left.1
      (hε_disj (e i).val (Finset.mem_filter.1 (e i).property).1
        (e j).val (Finset.mem_filter.1 (e j).property).1 hne) hi_ball hj_ball
  · intro x hx y
    constructor
    · intro hy
      let z : Fin 2 → ℂ := fun l ↦ (y l : ℂ)
      have hzf : MvPolynomial.eval z (spec x f) = 0 := by
        rw [← ofReal_eval_eq_eval_specializeBase]; exact_mod_cast hy 0
      have hzg : MvPolynomial.eval z (spec x g) = 0 := by
        rw [← ofReal_eval_eq_eval_specializeBase]; exact_mod_cast hy 1
      obtain ⟨w, hzw⟩ := hcover_complex x hx z hzf hzg
      have hwr : isReal w.val := by
        by_contra hnr
        obtain ⟨l, hl⟩ := hV_all_nonreal w hnr z hzw
        simp [z] at hl
      have hw_filt : w.val ∈ W₀_real := Finset.mem_filter.2 ⟨w.property, hwr⟩
      let wr : W₀_real := ⟨w.val, hw_filt⟩
      have hz_Vr : z ∈ V_real wr := (hV_all_real w hwr hw_filt).1 ▸ hzw
      have hz_eq : z = fun l ↦ (θ_real wr x l : ℂ) :=
        (hθ_real_iff wr x ⟨hx.1, hU_sub_real wr hx.2⟩ z hz_Vr).1 ⟨hzf, hzg⟩
      refine ⟨e.symm wr, funext fun l ↦ Complex.ofReal_injective ?_⟩
      change (θ (e.symm wr) x l : ℂ) = z l
      simp only [θ, e.apply_symm_apply]
      exact (congrFun hz_eq l).symm
    · rintro ⟨j, rfl⟩ l
      have hmemV : (fun r ↦ (θ j x r : ℂ)) ∈ V_real (e j) :=
        hθ_real_in (e j) x (hU_sub_real (e j) hx.2)
      have hzeros := (hθ_real_iff (e j) x ⟨hx.1, hU_sub_real (e j) hx.2⟩ _ hmemV).2 rfl
      fin_cases l
      · exact Complex.ofReal_eq_zero.1 <| by
          rw [ofReal_eval_eq_eval_specializeBase]; exact hzeros.1
      · exact Complex.ofReal_eq_zero.1 <| by
          rw [ofReal_eval_eq_eval_specializeBase]; exact hzeros.2
  · intro j
    exact hm_pos (e j).val (Finset.mem_filter.1 (e j).property).1
  · intro j x hx
    change complexIntersectionMult
        (fun i : Fin 2 ↦ specializeBase (algebraMap ℝ ℂ) (fun r ↦ (x r : ℂ)) (![f, g] i))
        (fun r ↦ (θ j x r : ℂ)) = (m_sec j : ℕ∞)
    rw [hsys_eq x]
    exact hθ_real_mult (e j) x ⟨hx.1, hU_sub_real (e j) hx.2⟩

end PaperLib.AlgebraicGeometry
