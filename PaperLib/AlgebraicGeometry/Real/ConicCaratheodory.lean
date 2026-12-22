module

public import Mathlib.Analysis.Convex.Cone.Dual

import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Convex.Cone.Relations
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Conic Carathéodory Bounds, Closed Homogeneous Quadratic Sums, and Bipolar Cone Duality

This module proves the finite-dimensional conic Carathéodory theorem, closedness and the
`Module.finrank` term bound for sums of degree-`2` homogeneous maps generating salient cones,
strict Hahn–Banach separation of a salient closed pointed cone from a disjoint linear subspace,
bipolar cone duality under `Module.Dual.eval`, and planar quadratic-map witnesses.

## Main declarations

* `PointedCone.exists_linearIndependent_pos_sum_of_mem_hull`: every element of
  `PointedCone.hull ℝ S`
  in a finite-dimensional real vector space `V` is a positive linear combination of at most
  `Module.finrank ℝ V` linearly independent vectors from `S`.
* `PointedCone.quadSumSet`: the `k`-fold sum set `{w | ∃ u : Fin k → V, ∑ i, Φ (u i) = w}` of a
  map `Φ : V → W`.
* `PointedCone.isClosed_quadSumSet_of_salient`, `PointedCone.hull_range_eq_quadSumSet_finrank`,
  `PointedCone.isClosed_hull_range_of_salient`: closedness of `quadSumSet Φ k` and identification
  of `PointedCone.hull ℝ (Set.range Φ)` with `quadSumSet Φ (Module.finrank ℝ W)` as a closed salient
  cone.
* `PointedCone.dual_dual_flip_eq_closure`, `PointedCone.dual_flip_dual_eq_of_isClosed`:
  finite-dimensional bipolar cone duality under `Module.Dual.eval ℝ V`.
* `PointedCone.exists_linearMap_vanishing_subspace_pos_on_salient_cone`,
  `PointedCone.isOpen_forall_ne_zero_notMem_of_isClosed`: strict Hahn–Banach separation of a closed
  salient pointed cone from a trivially intersecting subspace, and open perturbation stability for
  bilinear products avoiding a closed pointed cone.
* `PointedCone.fstSqSndSq`, `PointedCone.diffSqZero`: planar positive and negative salience
  witnesses on `ℝ × ℝ`.

## References

* Stefan Kuhlmann, Timm Oertel, Robert Weismantel, *Sparse Approximation in Lattices and
  Semigroups*, arXiv:2410.23990 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PointedCone

section ConicCaratheodory

private lemma exists_linearIndependent_pos_sum_of_finset {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} :
    ∀ (n : ℕ) (I : Finset V), I.card = n → (I : Set V) ⊆ S →
      ∀ (w : V → ℝ), (∀ y ∈ I, 0 ≤ w y) →
        ∃ (J : Finset V) (w' : V → ℝ),
          J ⊆ I ∧ (∀ y ∈ J, 0 < w' y) ∧
            LinearIndependent ℝ ((↑) : J → V) ∧ ∑ y ∈ J, w' y • y = ∑ y ∈ I, w y • y := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hcard hIS w hw
    by_cases hzero : ∃ y ∈ I, w y = 0
    · rcases hzero with ⟨y₀, hy₀, hwy₀⟩
      have hcard' : (I.erase y₀).card < n := hcard ▸ Finset.card_erase_lt_of_mem hy₀
      have hsub' : ((I.erase y₀ : Finset V) : Set V) ⊆ S :=
        (Finset.coe_subset.mpr (Finset.erase_subset y₀ I)).trans hIS
      obtain ⟨J, w', hJI, hw'_pos, hli, hsum⟩ :=
        ih (I.erase y₀).card hcard' (I.erase y₀) rfl hsub' w
          (fun y hy ↦ hw y (Finset.mem_of_mem_erase hy))
      refine ⟨J, w', hJI.trans (Finset.erase_subset y₀ I), hw'_pos, hli, ?_⟩
      rw [hsum, ← Finset.sum_erase_add _ _ hy₀, hwy₀, zero_smul, add_zero]
    · have hw_pos : ∀ y ∈ I, 0 < w y := fun y hy ↦
        (hw y hy).lt_of_ne fun h0 ↦ hzero ⟨y, hy, h0.symm⟩
      by_cases hli : LinearIndependent ℝ ((↑) : I → V)
      · exact ⟨I, w, Finset.Subset.rfl, hw_pos, hli, rfl⟩
      · rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        rcases hli with ⟨μ, hμ_sum, i₀, hi₀_ne⟩
        have hex_pos : ∃ k : I → ℝ, ∑ i : I, k i • (i : V) = 0 ∧ ∃ i : I, 0 < k i := by
          rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
          · refine ⟨-μ, ?_, i₀, neg_pos.mpr hneg⟩
            simpa [neg_smul, Finset.sum_neg_distrib] using neg_eq_zero.mpr hμ_sum
          · exact ⟨μ, hμ_sum, i₀, hpos⟩
        rcases hex_pos with ⟨k, hk_sum, i₁, hi₁_pos⟩
        let c : I → ℝ := fun i ↦ w i
        have hc : 0 ≤ c := fun i ↦ hw i i.property
        have hsupp_c : Function.support c = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun i ↦ (hw_pos i i.property).ne'
        obtain ⟨s, _, hc_sub, hss⟩ :=
          TauCeti.exists_pos_sub_smul_nonneg_support_ssubset hc (Set.toFinite _)
            (fun i hi ↦ False.elim ((hw_pos i i.property).ne' hi)) ⟨i₁, hi₁_pos⟩
        have hnot_univ : ¬Set.univ ⊆ Function.support (c - s • k) := by
          rw [← hsupp_c]
          exact hss.not_subset
        rw [Set.not_subset] at hnot_univ
        rcases hnot_univ with ⟨i_min, -, hi_min_zero⟩
        rw [Function.notMem_support] at hi_min_zero
        let w₁ : V → ℝ := fun y ↦ if hy : y ∈ I then (c - s • k) ⟨y, hy⟩ else 0
        have hw₁_nonneg : ∀ y ∈ I, 0 ≤ w₁ y := by
          intro y hy
          simpa [w₁, hy] using hc_sub ⟨y, hy⟩
        have hw₁_imin : w₁ i_min = 0 := by
          simpa [w₁, i_min.property] using hi_min_zero
        have hsum_eq : ∑ y ∈ I.erase i_min, w₁ y • y = ∑ y ∈ I, w y • y := by
          have hsum_w₁ : ∑ y ∈ I, w₁ y • y = ∑ y ∈ I, w y • y := by
            rw [← Finset.sum_attach (s := I), ← Finset.sum_attach (s := I)]
            have hcongr : ∑ x ∈ I.attach, w₁ x • (x : V) = ∑ x : I, (w x - s * k x) • (x : V) :=
              Finset.sum_congr rfl fun x _ ↦ by simp [w₁, c, x.property]
            rw [hcongr]
            simp_rw [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hk_sum,
              smul_zero, sub_zero]
            rfl
          rw [← hsum_w₁, ← Finset.sum_erase_add _ _ i_min.property, hw₁_imin, zero_smul, add_zero]
        have hcard' : (I.erase i_min).card < n := hcard ▸ Finset.card_erase_lt_of_mem i_min.property
        have hsub' : ((I.erase i_min : Finset V) : Set V) ⊆ S :=
          (Finset.coe_subset.mpr (Finset.erase_subset (i_min : V) I)).trans hIS
        obtain ⟨J, w', hJI, hw'_pos, hli', hsum'⟩ :=
          ih (I.erase i_min).card hcard' (I.erase i_min) rfl hsub' w₁
            (fun y hy ↦ hw₁_nonneg y (Finset.mem_of_mem_erase hy))
        exact ⟨J, w', hJI.trans (Finset.erase_subset _ _), hw'_pos, hli', hsum'.trans hsum_eq⟩

/-- **Conic Carathéodory theorem**: in a finite-dimensional real vector space `V`, every element
`x ∈ PointedCone.hull ℝ S` is a positive linear combination of at most `Module.finrank ℝ V`
linearly independent elements of `S`. -/
theorem exists_linearIndependent_pos_sum_of_mem_hull {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} {x : V} (hx : x ∈ PointedCone.hull ℝ S) :
    ∃ (m : ℕ) (_ : m ≤ Module.finrank ℝ V) (c : Fin m → ℝ) (v : Fin m → V),
      (∀ i, 0 < c i) ∧ (∀ i, v i ∈ S) ∧ LinearIndependent ℝ v ∧ ∑ i, c i • v i = x := by
  rw [PointedCone.mem_hull_set] at hx
  rcases hx with ⟨f, hf_sub, hf_nonneg, hf_sum⟩
  obtain ⟨J, w', hJ_sub, hw'_pos, hli, hsum⟩ :=
    exists_linearIndependent_pos_sum_of_finset f.support.card f.support rfl hf_sub f
      (fun y _ ↦ hf_nonneg y)
  let e : Fin J.card ≃ J := J.equivFin.symm
  have hli_e : LinearIndependent ℝ (fun i : Fin J.card ↦ ((e i : J) : V)) :=
    hli.comp e e.injective
  have hcard_le : J.card ≤ Module.finrank ℝ V := by
    simpa using hli_e.fintype_card_le_finrank
  refine ⟨J.card, hcard_le, fun i ↦ w' (e i), fun i ↦ (e i : V),
    fun i ↦ hw'_pos (e i) (e i).property, fun i ↦ hf_sub (hJ_sub (e i).property), hli_e, ?_⟩
  have heq : ∑ i : Fin J.card, w' (e i) • ((e i : J) : V) = ∑ y ∈ J, w' y • y := by
    rw [← Finset.sum_attach (s := J)]
    exact Equiv.sum_comp e fun y : J ↦ w' y • (y : V)
  rw [heq, hsum]
  exact hf_sum

end ConicCaratheodory

section ClosedQuadraticSums

/-- Continuous linear equivalence between any finite-dimensional real vector space `V` equipped
with its module topology and Euclidean space `EuclideanSpace ℝ (Fin (Module.finrank ℝ V))`. -/
private noncomputable def finDimEuclideanCLE (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] :
    V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
  have : IsModuleTopology ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) :=
    isModuleTopologyOfFiniteDimensional
  let e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (Module.finBasis ℝ V).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ V) → ℝ)).symm
  e.toContinuousLinearEquivOfIsModuleTopology

/-- The `k`-fold sum set `Σ_k(Φ) := {w : W | ∃ u : Fin k → V, ∑ i, Φ (u i) = w}` of a map
`Φ : V → W`. -/
def quadSumSet {V W : Type*} [AddCommMonoid W] (Φ : V → W) (k : ℕ) : Set W :=
  {w : W | ∃ u : Fin k → V, ∑ i, Φ (u i) = w}

/-- Definitional unfolding of `PointedCone.quadSumSet`. -/
theorem quadSumSet_def {V W : Type*} [AddCommMonoid W] (Φ : V → W) (k : ℕ) :
    quadSumSet Φ k = {w : W | ∃ u : Fin k → V, ∑ i, Φ (u i) = w} :=
  rfl

/-- Membership characterization of `PointedCone.quadSumSet`. -/
@[grind =]
theorem mem_quadSumSet_iff {V W : Type*} [AddCommMonoid W] (Φ : V → W) (k : ℕ) (w : W) :
    w ∈ quadSumSet Φ k ↔ ∃ u : Fin k → V, ∑ i, Φ (u i) = w :=
  Iff.rfl

private lemma isClosed_quadSumSet_euclidean {d n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hcont : Continuous Φ)
    (hhom : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin d)), Φ (t • v) = (t ^ 2) • Φ v)
    (haniso : ∀ v, Φ v = 0 → v = 0)
    (hsal : (PointedCone.hull ℝ (Set.range Φ) : ConvexCone ℝ (EuclideanSpace ℝ (Fin n))).Salient)
    (k : ℕ) : IsClosed (quadSumSet Φ k) := by
  let U := PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)
  let Ψ : U → EuclideanSpace ℝ (Fin n) := fun u ↦ ∑ i, Φ (u i)
  have hΨ_cont : Continuous Ψ :=
    continuous_finsetSum Finset.univ fun i _ ↦ hcont.comp (PiLp.continuous_apply 2 _ i)
  have hrange : quadSumSet Φ k = Set.range Ψ := by
    ext w
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨WithLp.toLp 2 u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u.ofLp, hu⟩⟩
  rw [hrange]
  by_cases hU : Subsingleton U
  · exact (Set.finite_range Ψ).isClosed
  · have : Nontrivial U := not_subsingleton_iff_nontrivial.mp hU
    have hΨ_hom : ∀ (t : ℝ) (u : U), Ψ (t • u) = (t ^ 2) • Ψ u := by
      intro t u
      dsimp [Ψ]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hhom t (u i)
    have hΨ_aniso : ∀ u : U, Ψ u = 0 → u = 0 := by
      intro u hu
      ext i j
      suffices hui : u i = 0 by simp [hui]
      apply haniso
      by_contra hΦ_ne
      apply hsal (Φ (u i)) (PointedCone.subset_hull ⟨u i, rfl⟩) hΦ_ne
      have hneg : -Φ (u i) = ∑ m ∈ Finset.univ.erase i, Φ (u m) := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun m ↦ Φ (u m)) (Finset.mem_univ i)
        have h0 : ∑ x, Φ (u x) = 0 := hu
        rw [h0] at hsplit
        exact (eq_neg_of_add_eq_zero_right hsplit).symm
      rw [hneg]
      exact Submodule.sum_mem (PointedCone.hull ℝ (Set.range Φ))
        fun m _ ↦ PointedCone.subset_hull ⟨u m, rfl⟩
    obtain ⟨u_ne, hu_ne⟩ := exists_ne (0 : U)
    have hnorm_ne : ‖u_ne‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
    let S : Set U := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_nonempty : S.Nonempty := by
      refine ⟨‖u_ne‖⁻¹ • u_ne, ?_⟩
      simp [S, norm_smul, inv_mul_cancel₀ hnorm_ne]
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      hS_comp.exists_isMinOn hS_nonempty hΨ_cont.norm.continuousOn
    let δ : ℝ := ‖Ψ u₀‖
    have hδ_pos : 0 < δ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hu₀_zero : u₀ = 0 := hΨ_aniso u₀ h0
      have h1 : ‖u₀‖ = 1 := by simpa [S] using hu₀S
      simp [hu₀_zero] at h1
    have hcoercive : ∀ u : U, δ * ‖u‖ ^ 2 ≤ ‖Ψ u‖ := by
      intro u
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
        have hhat : ‖u‖⁻¹ • u ∈ S := by
          simp [S, norm_smul, inv_mul_cancel₀ hnu]
        have hmin : δ ≤ ‖Ψ (‖u‖⁻¹ • u)‖ := hu₀_min hhat
        have hscale : u = ‖u‖ • (‖u‖⁻¹ • u) := by
          rw [smul_smul, mul_inv_cancel₀ hnu, one_smul]
        calc
          δ * ‖u‖ ^ 2 = ‖u‖ ^ 2 * δ := mul_comm _ _
          _ ≤ ‖u‖ ^ 2 * ‖Ψ (‖u‖⁻¹ • u)‖ :=
            mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖u‖)
          _ = ‖(‖u‖ ^ 2) • Ψ (‖u‖⁻¹ • u)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖u‖)]
          _ = ‖Ψ u‖ := by rw [← hΨ_hom, ← hscale]
    rw [← isSeqClosed_iff_isClosed]
    intro seq w hseq hlim
    choose u hu using hseq
    have hbdd_seq : Bornology.IsBounded (Set.range seq) :=
      Metric.isBounded_range_of_tendsto seq hlim
    obtain ⟨M, hM⟩ := hbdd_seq.subset_closedBall 0
    let R : ℝ := Real.sqrt (max M 0 / δ)
    have hu_ball : ∀ r : ℕ, u r ∈ Metric.closedBall (0 : U) R := by
      intro r
      rw [Metric.mem_closedBall, dist_zero_right]
      have hwr : ‖Ψ (u r)‖ ≤ max M 0 := by
        have hMr : ‖seq r‖ ≤ M := by
          simpa using hM ⟨r, rfl⟩
        rw [hu r]
        exact hMr.trans (le_max_left M 0)
      have hsq : ‖u r‖ ^ 2 ≤ max M 0 / δ := by
        rw [le_div_iff₀ hδ_pos]
        linarith [hcoercive (u r)]
      exact (Real.le_sqrt (norm_nonneg _) (div_nonneg (le_max_right M 0) hδ_pos.le)).mpr hsq
    have hcomp_ball : IsCompact (Metric.closedBall (0 : U) R) := isCompact_closedBall 0 R
    obtain ⟨u_star, _, φ, hφ_mono, hφ_lim⟩ := hcomp_ball.tendsto_subseq hu_ball
    have hΨ_lim : Filter.Tendsto (fun r ↦ Ψ (u (φ r))) Filter.atTop (nhds (Ψ u_star)) :=
      (hΨ_cont.tendsto u_star).comp hφ_lim
    have hseq_lim : Filter.Tendsto (fun r ↦ seq (φ r)) Filter.atTop (nhds w) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hΨ_eq : (fun r ↦ Ψ (u (φ r))) = fun r ↦ seq (φ r) := funext fun r ↦ hu (φ r)
    rw [hΨ_eq] at hΨ_lim
    exact tendsto_nhds_unique hseq_lim hΨ_lim ▸ ⟨u_star, rfl⟩

/-- **Closedness of `k`-fold homogeneous quadratic sums**: if `Φ : V → W` between
finite-dimensional real vector spaces is continuous, satisfies `Φ (t • v) = t ^ 2 • Φ v` and
`Φ v = 0 → v = 0`, and generates a salient pointed cone in `W`, then `quadSumSet Φ k` is closed in
`W` for every `k : ℕ`. -/
theorem isClosed_quadSumSet_of_salient {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace W] [IsModuleTopology ℝ W]
    {Φ : V → W} (hcont : Continuous Φ) (hhom : ∀ (t : ℝ) (v : V), Φ (t • v) = (t ^ 2) • Φ v)
    (haniso : ∀ v, Φ v = 0 → v = 0)
    (hsal : (PointedCone.hull ℝ (Set.range Φ) : ConvexCone ℝ W).Salient) (k : ℕ) :
    IsClosed (quadSumSet Φ k) := by
  let eV := finDimEuclideanCLE V
  let eW := finDimEuclideanCLE W
  let Φ' : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    fun x ↦ eW (Φ (eV.symm x))
  have hcont' : Continuous Φ' := eW.continuous.comp (hcont.comp eV.symm.continuous)
  have hhom' : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
      Φ' (t • x) = (t ^ 2) • Φ' x := fun t x ↦ by
    dsimp [Φ']
    rw [map_smul, hhom, map_smul]
  have haniso' : ∀ x, Φ' x = 0 → x = 0 := fun x hx ↦ by
    have hΦ0 : Φ (eV.symm x) = 0 := eW.injective (by simpa [Φ'] using hx)
    exact eV.symm.injective (by simpa using haniso (eV.symm x) hΦ0)
  have hsal' : (PointedCone.hull ℝ (Set.range Φ') :
      ConvexCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)))).Salient := by
    intro y hy hne hny
    have hsub :
        (PointedCone.hull ℝ (Set.range Φ') : Set _) ⊆
          eW '' (PointedCone.hull ℝ (Set.range Φ) : Set W) := by
      intro z hz
      rw [SetLike.mem_coe, PointedCone.mem_hull_set] at hz
      rcases hz with ⟨f, hf_sub, hf_nonneg, rfl⟩
      refine ⟨f.sum fun m r ↦ r • eW.symm m, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun m hm ↦ ?_
        rcases hf_sub hm with ⟨x, rfl⟩
        have hmem : Φ (eV.symm x) ∈ PointedCone.hull ℝ (Set.range Φ) :=
          PointedCone.subset_hull ⟨eV.symm x, rfl⟩
        simpa [Φ'] using (PointedCone.hull ℝ (Set.range Φ)).smul_mem (hf_nonneg _) hmem
      · simp [Finsupp.sum, map_sum, map_smul]
    rcases hsub hy with ⟨w₁, hw₁, hw₁_eq⟩
    rcases hsub hny with ⟨w₂, hw₂, hw₂_eq⟩
    have hw₁_ne : w₁ ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hw₁_eq.symm)
    have hw₂_neg : w₂ = -w₁ := eW.injective (by simp [hw₂_eq, hw₁_eq])
    rw [hw₂_neg] at hw₂
    exact hsal w₁ hw₁ hw₁_ne hw₂
  have hclosed' : IsClosed (quadSumSet Φ' k) :=
    isClosed_quadSumSet_euclidean hcont' hhom' haniso' hsal' k
  have hpre : quadSumSet Φ k = eW ⁻¹' quadSumSet Φ' k := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun i ↦ eV (u i), ?_⟩
      simp [Φ']
    · rintro ⟨x, hx⟩
      refine ⟨fun i ↦ eV.symm (x i), eW.injective ?_⟩
      simpa [Φ'] using hx
  rw [hpre]
  exact hclosed'.preimage eW.continuous

/-- For a degree-`2` homogeneous map `Φ : V → W` into a finite-dimensional real vector space `W`,
the pointed conic hull of `Set.range Φ` equals `quadSumSet Φ (Module.finrank ℝ W)`. -/
theorem hull_range_eq_quadSumSet_finrank {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {Φ : V → W}
    (hhom : ∀ (t : ℝ) (v : V), Φ (t • v) = (t ^ 2) • Φ v) :
    (PointedCone.hull ℝ (Set.range Φ) : Set W) = quadSumSet Φ (Module.finrank ℝ W) := by
  have hΦ0 : Φ 0 = 0 := by simpa using hhom 0 0
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨m, hm, c, z, hc_pos, hz_mem, _, rfl⟩ :=
      exists_linearIndependent_pos_sum_of_mem_hull hw
    choose v hv using hz_mem
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    let u : Fin (m + d) → V := Fin.append (fun i ↦ Real.sqrt (c i) • v i) (fun _ ↦ 0)
    refine ⟨u ∘ Fin.cast hd, ?_⟩
    dsimp only [Function.comp_apply]
    have hcast :
        ∑ j : Fin (Module.finrank ℝ W), Φ (u (Fin.cast hd j)) = ∑ j : Fin (m + d), Φ (u j) :=
      Equiv.sum_comp (Fin.castOrderIso hd).toEquiv fun j ↦ Φ (u j)
    rw [hcast, Fin.sum_univ_add]
    simp only [u, Fin.append_left, Fin.append_right, hΦ0, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hhom, Real.sq_sqrt (hc_pos i).le, hv i]
  · rintro _ ⟨u, rfl⟩
    exact Submodule.sum_mem (PointedCone.hull ℝ (Set.range Φ))
      fun i _ ↦ PointedCone.subset_hull ⟨u i, rfl⟩

/-- If `Φ : V → W` between finite-dimensional real vector spaces equipped with their module
topologies is continuous, satisfies `Φ (t • v) = t ^ 2 • Φ v` and `Φ v = 0 → v = 0`, and generates
a salient pointed cone in `W`, then `PointedCone.hull ℝ (Set.range Φ)` is closed in `W`. -/
theorem isClosed_hull_range_of_salient {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace W] [IsModuleTopology ℝ W]
    {Φ : V → W} (hcont : Continuous Φ) (hhom : ∀ (t : ℝ) (v : V), Φ (t • v) = (t ^ 2) • Φ v)
    (haniso : ∀ v, Φ v = 0 → v = 0)
    (hsal : (PointedCone.hull ℝ (Set.range Φ) : ConvexCone ℝ W).Salient) :
    IsClosed (PointedCone.hull ℝ (Set.range Φ) : Set W) := by
  rw [hull_range_eq_quadSumSet_finrank hhom]
  exact isClosed_quadSumSet_of_salient hcont hhom haniso hsal (Module.finrank ℝ W)

end ClosedQuadraticSums

section BipolarAndSeparation

private lemma locallyConvexSpace_of_isModuleTopology (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] :
    LocallyConvexSpace ℝ V :=
  have := IsModuleTopology.toContinuousAdd ℝ V
  (finDimEuclideanCLE V).toHomeomorph.isInducing.locallyConvexSpace

private lemma isContPerfPair_dual_eval (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V]
    [TopologicalSpace (Module.Dual ℝ V)] [IsModuleTopology ℝ (Module.Dual ℝ V)] :
    (Module.Dual.eval ℝ V).IsContPerfPair where
  continuous_uncurry := IsModuleTopology.continuous_bilinear_of_finite_left (Module.Dual.eval ℝ V)
  bijective_left := by
    have := IsModuleTopology.isTopologicalAddGroup ℝ (Module.Dual ℝ V)
    have : T2Space (Module.Dual ℝ V) :=
      TauCeti.ModuleTopology.t2Space (Module.finBasis ℝ (Module.Dual ℝ V))
    convert! (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ (Module.Dual ℝ V) ≃ₗ[ℝ] StrongDual ℝ (Module.Dual ℝ V)).bijective.comp
        (Module.evalEquiv ℝ V).bijective
  bijective_right := by
    have := IsModuleTopology.isTopologicalAddGroup ℝ V
    have : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis ℝ V)
    convert! (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V).bijective

/-- In a finite-dimensional real vector space `V` with `Module.Dual ℝ V` carrying its module
topology, the double dual of any pointed cone `K` in `Module.Dual ℝ V` under `Module.Dual.eval ℝ V`
equals `closure (K : Set (Module.Dual ℝ V))`. -/
theorem dual_dual_flip_eq_closure {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V]
    [TopologicalSpace (Module.Dual ℝ V)] [IsModuleTopology ℝ (Module.Dual ℝ V)]
    (K : PointedCone ℝ (Module.Dual ℝ V)) :
    (PointedCone.dual (Module.Dual.eval ℝ V)
      (PointedCone.dual (Module.Dual.eval ℝ V).flip (K : Set _) : Set V) :
        Set (Module.Dual ℝ V)) = closure (K : Set (Module.Dual ℝ V)) := by
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have := IsModuleTopology.isTopologicalAddGroup ℝ (Module.Dual ℝ V)
  have := locallyConvexSpace_of_isModuleTopology (Module.Dual ℝ V)
  have := isContPerfPair_dual_eval V
  let C : ProperCone ℝ (Module.Dual ℝ V) :=
    { toSubmodule := K.closure
      isClosed' := isClosed_closure }
  have hbipolar := ProperCone.dual_dual_flip (Module.Dual.eval ℝ V) C
  have hflip_eq :
      (ProperCone.dual (Module.Dual.eval ℝ V).flip (C : Set _) : Set V) =
        (PointedCone.dual (Module.Dual.eval ℝ V).flip (K : Set _) : Set V) := by
    ext v
    simp only [SetLike.mem_coe, ProperCone.mem_dual, PointedCone.mem_dual, C]
    refine ⟨fun hv f hf ↦ hv (subset_closure hf), fun hv f hf ↦ ?_⟩
    have hclosed : IsClosed {g : Module.Dual ℝ V | 0 ≤ (Module.Dual.eval ℝ V).flip g v} :=
      isClosed_Ici.preimage
        (IsModuleTopology.continuous_of_linearMap (Module.Dual.eval ℝ V v))
    exact closure_minimal (fun x hx ↦ hv hx) hclosed hf
  ext ℓ
  have hmem : ℓ ∈ PointedCone.dual (Module.Dual.eval ℝ V)
      (ProperCone.dual (Module.Dual.eval ℝ V).flip (C : Set _) : Set V) ↔
      ℓ ∈ closure (K : Set (Module.Dual ℝ V)) :=
    SetLike.ext_iff.mp hbipolar ℓ
  rwa [hflip_eq] at hmem

/-- In a finite-dimensional real vector space `V` carrying its module topology, any closed pointed
cone `K` in `V` equals its double dual under `Module.Dual.eval ℝ V`. -/
theorem dual_flip_dual_eq_of_isClosed {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V]
    [TopologicalSpace (Module.Dual ℝ V)] [IsModuleTopology ℝ (Module.Dual ℝ V)]
    (K : PointedCone ℝ V) (hclosed : IsClosed (K : Set V)) :
    (PointedCone.dual (Module.Dual.eval ℝ V).flip
      (PointedCone.dual (Module.Dual.eval ℝ V) (K : Set V) : Set (Module.Dual ℝ V)) : Set V) =
      (K : Set V) := by
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have := IsModuleTopology.isTopologicalAddGroup ℝ (Module.Dual ℝ V)
  have := locallyConvexSpace_of_isModuleTopology V
  have := isContPerfPair_dual_eval V
  let C : ProperCone ℝ V :=
    { toSubmodule := K
      isClosed' := hclosed }
  have hbipolar := ProperCone.dual_flip_dual (Module.Dual.eval ℝ V) C
  ext v
  exact SetLike.ext_iff.mp hbipolar v

/-- **Strict Hahn–Banach separation for salient closed cones**: if `C` is a closed salient pointed
cone in a finite-dimensional real vector space `V` intersecting a linear subspace `W` only at `0`,
there exists a linear functional `ℓ ∈ Module.Dual ℝ V` vanishing on `W` and strictly positive on
`C \ {0}`. -/
theorem exists_linearMap_vanishing_subspace_pos_on_salient_cone {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V]
    (C : PointedCone ℝ V) (W : Submodule ℝ V) (hclosed : IsClosed (C : Set V))
    (hsal : (C : ConvexCone ℝ V).Salient) (hdisj : ∀ x ∈ C, x ∈ W → x = 0) :
    ∃ ℓ : Module.Dual ℝ V, (∀ w ∈ W, ℓ w = 0) ∧ ∀ v ∈ C, v ≠ 0 → 0 < ℓ v := by
  let e := finDimEuclideanCLE V
  let C' : ProperCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) :=
    { carrier := e.symm ⁻¹' (C : Set V)
      zero_mem' := by simp [C.zero_mem]
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_preimage, SetLike.mem_coe, map_add] at hx hy ⊢
        exact C.add_mem hx hy
      smul_mem' := fun r {x} hx ↦ by
        simp only [Set.mem_preimage, SetLike.mem_coe] at hx ⊢
        have hsmul : e.symm (r • x) = (r : ℝ) • e.symm x := map_smul e.symm (r : ℝ) x
        rw [hsmul]
        exact C.smul_mem r.val_nonneg hx
      isClosed' := hclosed.preimage e.symm.continuous }
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) :=
    W.comap e.symm.toLinearMap
  let W_cone : ProperCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) :=
    { carrier := (W' : Set _)
      zero_mem' := W'.zero_mem
      add_mem' := fun hx hy ↦ W'.add_mem hx hy
      smul_mem' := fun r _ hx ↦ W'.smul_mem (r : ℝ) hx
      isClosed' := W'.isClosed_of_finiteDimensional }
  have hsal' : ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), x ∈ C' → -x ∈ C' → x = 0 := by
    intro x hx hnx
    by_contra hne
    have hxV : e.symm x ∈ (C : Set V) := hx
    have hneV : e.symm x ≠ 0 := fun h0 ↦ hne (e.symm.injective (h0.trans (map_zero _).symm))
    have hnxV : -e.symm x ∈ (C : Set V) := by
      rw [← map_neg]
      exact hnx
    exact hsal (e.symm x) hxV hneV hnxV
  let S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) := (C' : Set _) ∩ Metric.sphere 0 1
  have hS_comp : IsCompact S := (isCompact_sphere 0 1).inter_left C'.isClosed
  have hconv_comp : IsCompact (convexHull ℝ S) := hS_comp.convexHull
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) ∉ convexHull ℝ S := by
    intro h0
    obtain ⟨ι, _, z, w, hz, _, hw_pos, hw_sum, hw_comb⟩ := eq_pos_convex_span_of_mem_convexHull h0
    have hne : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp at hw_sum
    obtain ⟨i₀⟩ := hne
    have hzi₀_S : z i₀ ∈ S := hz ⟨i₀, rfl⟩
    have hzi₀_ne : z i₀ ≠ 0 := by
      intro hzero
      have h1 : ‖z i₀‖ = 1 := by simpa [S] using hzi₀_S.2
      simp [hzero] at h1
    have hmem_pos : w i₀ • z i₀ ∈ C' := C'.smul_mem hzi₀_S.1 (hw_pos i₀).le
    have hmem_neg : -(w i₀ • z i₀) ∈ C' := by
      classical
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i) (Finset.mem_univ i₀)
      rw [hw_comb] at hsplit
      have hneg_eq : -(w i₀ • z i₀) = ∑ i ∈ Finset.univ.erase i₀, w i • z i :=
        (eq_neg_of_add_eq_zero_right hsplit).symm
      rw [hneg_eq]
      exact Submodule.sum_mem C'.toPointedCone fun i _ ↦
        C'.smul_mem (hz ⟨i, rfl⟩).1 (hw_pos i).le
    exact smul_ne_zero (hw_pos i₀).ne' hzi₀_ne (hsal' _ hmem_pos hmem_neg)
  have hKW_disj : Disjoint (convexHull ℝ S) (W_cone : Set _) := by
    rw [Set.disjoint_left]
    intro x hxK hxW
    have hxC' : x ∈ C' :=
      convexHull_min (s := S) (t := (C' : Set _)) Set.inter_subset_left C'.convex hxK
    have hx0 : e.symm x = 0 := hdisj (e.symm x) hxC' hxW
    have hx_eq0 : x = 0 := e.symm.injective (by simpa using hx0)
    exact h0_not_mem (hx_eq0 ▸ hxK)
  obtain ⟨f, hfW, hfK⟩ :=
    W_cone.hyperplane_separation (convex_convexHull ℝ S) hconv_comp hKW_disj
  let ℓ : Module.Dual ℝ V := ((-f).comp (e : V →L[ℝ] _)).toLinearMap
  refine ⟨ℓ, fun w hw ↦ ?_, fun x hx hx0 ↦ ?_⟩
  · have hw' : e w ∈ W_cone := by simpa [W_cone, W'] using hw
    have hnw' : -(e w) ∈ W_cone := by simpa [W_cone, W'] using W.neg_mem hw
    have h1 := hfW (e w) hw'
    have h2 : f (-(e w)) = -f (e w) := map_neg f (e w)
    have h3 := hfW (-(e w)) hnw'
    dsimp [ℓ]
    linarith
  · have hx' : e x ≠ 0 := fun h ↦ hx0 (e.injective (by simpa using h))
    have hnorm_pos : 0 < ‖e x‖ := norm_pos_iff.mpr hx'
    have hunit_S : ‖e x‖⁻¹ • e x ∈ S := by
      refine ⟨?_, ?_⟩
      · simpa [C', map_smul] using C.smul_mem (inv_nonneg.mpr hnorm_pos.le) hx
      · simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hpos_unit : 0 < -f (‖e x‖⁻¹ • e x) :=
      neg_pos.mpr (hfK _ (subset_convexHull ℝ S hunit_S))
    have hscale : e x = ‖e x‖ • (‖e x‖⁻¹ • e x) := by
      rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    dsimp [ℓ]
    rw [hscale, map_smul, smul_eq_mul, ← mul_neg]
    exact mul_pos hnorm_pos hpos_unit

/-- In a finite-dimensional real vector space `W` equipped with its module topology, every closed
pointed cone `C ⊆ W` is stable under small perturbations of bilinear products against nonzero
elements of another finite-dimensional real vector space `V`: the set
`{u : U | ∀ v : V, v ≠ 0 → B u v ∉ C}` is open in `U` for any continuous bilinear map
`B : U →ₗ[ℝ] V →ₗ[ℝ] W`. -/
theorem isOpen_forall_ne_zero_notMem_of_isClosed {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace V]
    [IsModuleTopology ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {C : PointedCone ℝ W} (hclosed : IsClosed (C : Set W))
    {B : U →ₗ[ℝ] V →ₗ[ℝ] W} (hB : Continuous fun p : U × V ↦ B p.1 p.2) :
    IsOpen {u : U | ∀ v : V, v ≠ 0 → B u v ∉ C} := by
  let eV := finDimEuclideanCLE V
  let K : Set V := eV.symm '' Metric.sphere 0 1
  have hK_comp : IsCompact K := (isCompact_sphere 0 1).image eV.symm.continuous
  have hK_ne : ∀ v ∈ K, v ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩ h0
    have hnorm : ‖y‖ = 1 := by simpa using hy
    have hy0 : y = 0 := eV.symm.injective (h0.trans (map_zero _).symm)
    simp [hy0] at hnorm
  have hK_scale : ∀ v : V, v ≠ 0 → ∃ r : ℝ, 0 < r ∧ r • v ∈ K := by
    intro v hv
    have hnorm_pos : 0 < ‖eV v‖ :=
      norm_pos_iff.mpr fun h0 ↦ hv (eV.injective (h0.trans (map_zero _).symm))
    refine ⟨‖eV v‖⁻¹, inv_pos.mpr hnorm_pos, ‖eV v‖⁻¹ • eV v,
      by simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne'], ?_⟩
    rw [map_smul, eV.symm_apply_apply]
  have hN_open : IsOpen ((fun p : U × V ↦ B p.1 p.2) ⁻¹' (C : Set W)ᶜ) :=
    hclosed.isOpen_compl.preimage hB
  rw [isOpen_iff_forall_mem_open]
  intro u₀ hu₀
  have hprod_sub : ({u₀} : Set U) ×ˢ K ⊆ (fun p : U × V ↦ B p.1 p.2) ⁻¹' (C : Set W)ᶜ := by
    rintro ⟨_, v⟩ ⟨rfl, hvK⟩
    exact hu₀ v (hK_ne v hvK)
  obtain ⟨O, _, hO_open, _, hu₀O, hKV, hOV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_comp hN_open hprod_sub
  refine ⟨O, fun u hu v hv0 hmem ↦ ?_, hO_open, hu₀O rfl⟩
  obtain ⟨r, hr_pos, hrv_K⟩ := hK_scale v hv0
  have hnot_unit : B u (r • v) ∉ C := @hOV_sub (u, r • v) ⟨hu, hKV hrv_K⟩
  apply hnot_unit
  rw [map_smul]
  exact C.smul_mem hr_pos.le hmem

end BipolarAndSeparation

section PlanarWitnesses

/-- The coordinatewise squaring map `(x, y) ↦ (x^2, y^2)` on `ℝ × ℝ`, serving as a positive
witness whose conic hull is the salient closed first quadrant. -/
def fstSqSndSq (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2, p.2 ^ 2)

/-- Definitional unfolding of `PointedCone.fstSqSndSq`. -/
theorem fstSqSndSq_def (p : ℝ × ℝ) : fstSqSndSq p = (p.1 ^ 2, p.2 ^ 2) :=
  rfl

/-- First coordinate of `PointedCone.fstSqSndSq p`. -/
@[simp, grind =]
theorem fstSqSndSq_apply_fst (p : ℝ × ℝ) : (fstSqSndSq p).1 = p.1 ^ 2 :=
  rfl

/-- Second coordinate of `PointedCone.fstSqSndSq p`. -/
@[simp, grind =]
theorem fstSqSndSq_apply_snd (p : ℝ × ℝ) : (fstSqSndSq p).2 = p.2 ^ 2 :=
  rfl

/-- The pointed conic hull of `Set.range fstSqSndSq` in `ℝ × ℝ` is salient. -/
theorem salient_hull_range_fstSqSndSq :
    (PointedCone.hull ℝ (Set.range fstSqSndSq) : ConvexCone ℝ (ℝ × ℝ)).Salient := by
  have hnonneg : ∀ w ∈ PointedCone.hull ℝ (Set.range fstSqSndSq), 0 ≤ w.1 ∧ 0 ≤ w.2 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨p, rfl⟩
      exact ⟨sq_nonneg _, sq_nonneg _⟩
    | zero => exact ⟨le_rfl, le_rfl⟩
    | add x y _ _ hx hy => exact ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩
    | smul r x _ hx => exact ⟨mul_nonneg r.val_nonneg hx.1, mul_nonneg r.val_nonneg hx.2⟩
  intro w hw hne hnw
  obtain ⟨h1, h2⟩ := hnonneg w hw
  obtain ⟨hn1, hn2⟩ := hnonneg (-w) hnw
  change 0 ≤ -w.1 at hn1
  change 0 ≤ -w.2 at hn2
  have hw1 : w.1 = 0 := by linarith
  have hw2 : w.2 = 0 := by linarith
  exact hne (Prod.ext hw1 hw2)

/-- The pointed conic hull of `Set.range fstSqSndSq` in `ℝ × ℝ` is closed. -/
theorem isClosed_hull_range_fstSqSndSq :
    IsClosed (PointedCone.hull ℝ (Set.range fstSqSndSq) : Set (ℝ × ℝ)) := by
  have : IsModuleTopology ℝ (ℝ × ℝ) := isModuleTopologyOfFiniteDimensional
  have hcont : Continuous fstSqSndSq :=
    (continuous_fst.pow 2).prodMk (continuous_snd.pow 2)
  refine isClosed_hull_range_of_salient hcont (fun t p ↦ ?_) (fun p hp ↦ ?_)
    salient_hull_range_fstSqSndSq
  · ext <;> simp [fstSqSndSq, mul_pow]
  · have h1 : p.1 ^ 2 = 0 := congrArg Prod.fst hp
    have h2 : p.2 ^ 2 = 0 := congrArg Prod.snd hp
    exact Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)

/-- The indefinite quadratic map `(x, y) ↦ (x^2 - y^2, 0)` on `ℝ × ℝ`, serving as a negative
witness whose conic hull is the full horizontal axis and therefore not salient. -/
def diffSqZero (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 - p.2 ^ 2, 0)

/-- Definitional unfolding of `PointedCone.diffSqZero`. -/
theorem diffSqZero_def (p : ℝ × ℝ) : diffSqZero p = (p.1 ^ 2 - p.2 ^ 2, 0) :=
  rfl

/-- First coordinate of `PointedCone.diffSqZero p`. -/
@[simp, grind =]
theorem diffSqZero_apply_fst (p : ℝ × ℝ) : (diffSqZero p).1 = p.1 ^ 2 - p.2 ^ 2 :=
  rfl

/-- Second coordinate of `PointedCone.diffSqZero p`. -/
@[simp, grind =]
theorem diffSqZero_apply_snd (p : ℝ × ℝ) : (diffSqZero p).2 = 0 :=
  rfl

/-- The pointed conic hull of `Set.range diffSqZero` in `ℝ × ℝ` is not salient. -/
theorem not_salient_hull_range_diffSqZero :
    ¬(PointedCone.hull ℝ (Set.range diffSqZero) : ConvexCone ℝ (ℝ × ℝ)).Salient := by
  intro hsal
  have hpos : ((1 : ℝ), (0 : ℝ)) ∈ PointedCone.hull ℝ (Set.range diffSqZero) := by
    refine PointedCone.subset_hull ⟨(1, 0), ?_⟩
    ext <;> simp [diffSqZero]
  have hneg : -((1 : ℝ), (0 : ℝ)) ∈ PointedCone.hull ℝ (Set.range diffSqZero) := by
    refine PointedCone.subset_hull ⟨(0, 1), ?_⟩
    ext <;> simp [diffSqZero]
  exact hsal (1, 0) hpos (by simp) hneg

end PlanarWitnesses

end PointedCone
