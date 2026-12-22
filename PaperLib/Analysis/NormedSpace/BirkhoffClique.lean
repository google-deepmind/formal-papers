module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.Analysis.NormedSpace.Auerbach
import PaperLib.Analysis.NormedSpace.DualityMap
import PaperLib.Topology.BorsukUlam.OctahedralTucker
import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Normed.Module.Dual.BishopPhelps
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Birkhoff--James Cliques, Tournaments, and Infinite Auerbach Systems

This module develops structural existence, norm-attainment, and infinite-orthogonality results
around Birkhoff--James orthogonality, duality sets, and projective cliques and tournaments over
`𝕜 ∈ {ℝ, ℂ}`:

1. **Finite-dimensional smooth unit vectors**: every nontrivial finite-dimensional normed space
   over `ℝ` or `ℂ` has a unit vector whose normalized duality set is a singleton, proved via
   Rademacher's theorem for convex functions (`ConvexOn.ae_differentiableAt_of_mem`) applied to
   the norm.
2. **Reflexive norm-attainment**: every continuous linear functional on a reflexive normed space
   attains its operator norm at a unit vector (`f x = ‖f‖`), via weak compactness of the closed
   unit ball (`TauCeti.isCompact_toWeakSpace_closedBall`).
3. **Quotient Bishop--Phelps norm-attaining annihilators**: for any finite-dimensional subspace `M`
   of a Banach space `E` and any `u ∉ M`, there exists a unit-norm functional `g` annihilating `M`
   with `g u ≠ 0` that attains its norm at a unit vector `x₀ : E`.
4. **Infinite Auerbach systems and Birkhoff--James orthogonal sequences**: every
   infinite-dimensional normed space over `ℝ` or `ℂ` admits a countable infinite Auerbach
   biorthogonal system `(x, f)` and hence an infinite sequence of unit vectors pairwise
   Birkhoff--James orthogonal in both directions, proved by strictly convex dual perturbation,
   smooth bidual renorming, continuity of the duality map, Borsuk--Ulam on finite-dimensional
   spheres, and passage to a compact limit.
5. **Projective clique and tournament characterizations of infinite dimensionality**: in a
   finite-dimensional normed space, any projective subset whose distinct lines are Birkhoff--James
   orthogonal in at least one direction is finite; consequently, a normed space is
   infinite-dimensional if and only if its projective Birkhoff--James di-orthograph contains an
   infinite clique, and if and only if it contains an infinite tournament.

## Main declarations

* `NormedSpace.exists_dualitySet_subsingleton_of_finiteDimensional`: existence of a smooth unit
  vector in any nontrivial finite-dimensional normed space over `ℝ` or `ℂ`.
* `NormedSpace.exists_norm_eq_one_apply_eq_opNorm_of_surjective`: norm-attainment on reflexive
  normed spaces.
* `NormedSpace.exists_norm_attaining_annihilator_of_finiteDimensional`: norm-attaining unit-norm
  annihilators separating a point outside a finite-dimensional subspace of a Banach space.
* `NormedSpace.exists_infinite_auerbachSystem_of_not_finiteDimensional`: existence of an infinite
  Auerbach system in every infinite-dimensional normed space over `ℝ` or `ℂ`.
* `NormedSpace.exists_infinite_birkhoffOrthogonal_seq_of_not_finiteDimensional`: existence of an
  infinite mutually Birkhoff--James orthogonal unit sequence in every infinite-dimensional normed
  space.
* `NormedSpace.finite_of_birkhoffOrthogonal_or`: finiteness of projective Birkhoff--James
  tournaments in finite-dimensional normed spaces.
* `NormedSpace.not_finiteDimensional_iff_exists_infinite_birkhoffClique`,
  `NormedSpace.not_finiteDimensional_iff_exists_infinite_birkhoffTournament`: characterizations of
  infinite dimensionality by infinite projective Birkhoff--James cliques and tournaments.

## References

* Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, Svetlana Zhilina, *What does
  Birkhoff-James orthogonality know about the norm?*, arXiv:2109.09414 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped LinearAlgebra.Projectivization

namespace NormedSpace

/-! ### Smooth unit points in finite-dimensional normed spaces -/

/-- Every nontrivial finite-dimensional normed space over `𝕜 ∈ {ℝ, ℂ}` possesses a unit vector
whose normalized duality set `TauCeti.dualitySet 𝕜 x` is a singleton. -/
theorem exists_dualitySet_subsingleton_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] [FiniteDimensional 𝕜 E] :
    ∃ x : E, ‖x‖ = 1 ∧ (TauCeti.dualitySet 𝕜 x).Subsingleton := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  have : FiniteDimensional ℝ E := .trans ℝ 𝕜 E
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let w := Module.Basis.ofVectorSpace ℝ E
  have hae : ∀ᵐ z ∂w.addHaar, DifferentiableAt ℝ (norm : E → ℝ) z := by
    filter_upwards [(convexOn_univ_norm (E := E)).ae_differentiableAt_of_mem (μ := w.addHaar)]
      with z hz
    exact hz (Set.mem_univ z)
  have hdense : Dense {z : E | DifferentiableAt ℝ (norm : E → ℝ) z} :=
    MeasureTheory.Measure.dense_of_ae hae
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  obtain ⟨z, hz_ne, hz_diff⟩ :=
    hdense.inter_open_nonempty ({0} : Set E)ᶜ isOpen_compl_singleton ⟨u, hu⟩
  have hz_ne' : z ≠ 0 := hz_ne
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne'
  have hsub_z_real : (TauCeti.dualitySet ℝ z).Subsingleton := by
    refine (dualitySet_subsingleton_iff_exists_hasDerivAt hz_pos).mpr ?_
    refine ⟨fderiv ℝ (norm : E → ℝ) z, fun y ↦ ?_⟩
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add z
    have hz' : HasFDerivAt (norm : E → ℝ) (fderiv ℝ (norm : E → ℝ) z) (z + (0 : ℝ) • y) := by
      simpa using hz_diff.hasFDerivAt
    exact hz'.comp_hasDerivAt 0 hline
  let x : E := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
  have hx_eq : x = (‖z‖⁻¹ : ℝ) • z := by simp [x]
  have hx_norm : ‖x‖ = 1 := by
    rw [hx_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
      inv_mul_cancel₀ hz_pos.ne']
  have hsub_x_real : (TauCeti.dualitySet ℝ x).Subsingleton := by
    rw [hx_eq, TauCeti.dualitySet_smul]
    intro f₁ hf₁ f₂ hf₂
    rcases Set.mem_smul_set.mp hf₁ with ⟨g₁, hg₁, rfl⟩
    rcases Set.mem_smul_set.mp hf₂ with ⟨g₂, hg₂, rfl⟩
    rw [hsub_z_real hg₁ hg₂]
  exact ⟨x, hx_norm, (dualitySet_subsingleton_iff 𝕜).mpr hsub_x_real⟩

/-! ### Norm attainment on reflexive spaces and finite-dimensional quotients -/

/-- Every nonzero continuous linear functional on a reflexive normed space over `𝕜 ∈ {ℝ, ℂ}`
attains its operator norm positively at a unit vector (`f x = ‖f‖`). -/
theorem exists_norm_eq_one_apply_eq_opNorm_of_surjective {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h_refl : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    {f : StrongDual 𝕜 E} (hf : f ≠ 0) :
    ∃ x : E, ‖x‖ = 1 ∧ f x = ‖f‖ := by
  let K : Set (WeakSpace 𝕜 E) := toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1
  have hK : IsCompact K := TauCeti.isCompact_toWeakSpace_closedBall h_refl 0 1
  have hKne : K.Nonempty := ⟨toWeakSpace 𝕜 E 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hcont : Continuous (fun w : WeakSpace 𝕜 E ↦ ‖f ((toWeakSpace 𝕜 E).symm w)‖) :=
    (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing 𝕜 E).flip) f).norm
  obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  obtain ⟨x₀, hx₀_ball, rfl⟩ := hw₀K
  have hx₀_le : ‖x₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₀_ball
  have hmax_ball : ∀ x : E, ‖x‖ ≤ 1 → ‖f x‖ ≤ ‖f x₀‖ := fun x hx ↦ by
    simpa using hw₀_max ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩
  have hnorm_eq : ‖f x₀‖ = ‖f‖ := by
    refine le_antisymm ((f.le_opNorm x₀).trans (mul_le_of_le_one_right (norm_nonneg f) hx₀_le)) ?_
    refine f.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ ≤ 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hle := hmax_ball _ hunit
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_le_iff₀ hx_pos, mul_comm] at hle
      exact hle
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hx₀_norm : ‖x₀‖ = 1 := by
    refine le_antisymm hx₀_le ?_
    have hle := f.le_opNorm x₀
    rw [hnorm_eq] at hle
    exact (le_mul_iff_one_le_right hf_pos).mp hle
  have hfx₀_ne : f x₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm_eq]
    exact hf_pos.ne'
  let u : 𝕜 := (‖f‖ : 𝕜) / f x₀
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg hf_pos.le, hnorm_eq, div_self hf_pos.ne']
  refine ⟨u • x₀, ?_, ?_⟩
  · rw [norm_smul, hu_norm, hx₀_norm, mul_one]
  · simp [u, div_mul_cancel₀ _ hfx₀_ne]

/-- For any finite-dimensional subspace `M` of a Banach space `E` and any `u ∉ M`, there exist
a unit-norm functional `g : StrongDual 𝕜 E` and a unit vector `x₀ : E` such that `g x₀ = 1`,
`g` vanishes on `M`, and `g u ≠ 0`. -/
theorem exists_norm_attaining_annihilator_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {M : Submodule 𝕜 E} [FiniteDimensional 𝕜 M] {u : E} (hu : u ∉ M) :
    ∃ (g : StrongDual 𝕜 E) (x₀ : E),
      ‖g‖ = 1 ∧ ‖x₀‖ = 1 ∧ g x₀ = 1 ∧ (∀ m ∈ M, g m = 0) ∧ g u ≠ 0 := by
  have : IsClosed (M : Set E) := M.isClosed_of_finiteDimensional
  let q : E →L[𝕜] E ⧸ M := M.mkQL
  let ubar : E ⧸ M := q u
  have hubar_ne : ubar ≠ 0 := fun h0 ↦ hu ((Submodule.Quotient.mk_eq_zero M).mp h0)
  obtain ⟨fbar, _, hfbar_u⟩ := exists_dual_vector 𝕜 ubar (norm_ne_zero_iff.mpr hubar_ne)
  have hubar_pos : 0 < ‖ubar‖ := norm_pos_iff.mpr hubar_ne
  have hfbar_u_ne : fbar ubar ≠ 0 := by
    rw [hfbar_u, RCLike.ofReal_ne_zero]
    exact hubar_pos.ne'
  have hfbar_u_pos : 0 < ‖fbar ubar‖ := norm_pos_iff.mpr hfbar_u_ne
  obtain ⟨g₀, ⟨z, hz_le, hz_norm⟩, hg₀_dist⟩ :=
    Metric.mem_closure_iff.mp
      ((TauCeti.dense_setOf_exists_norm_apply_eq_norm (𝕜 := 𝕜) (E := E ⧸ M)).closure_eq ▸
        Set.mem_univ fbar) (‖fbar ubar‖ / ‖ubar‖) (div_pos hfbar_u_pos hubar_pos)
  have hg₀u_ne : g₀ ubar ≠ 0 := by
    intro h0
    have h1 : ‖fbar ubar‖ = ‖(fbar - g₀) ubar‖ := by simp [h0]
    have h2 : ‖(fbar - g₀) ubar‖ ≤ ‖fbar - g₀‖ * ‖ubar‖ := (fbar - g₀).le_opNorm ubar
    have h3 : ‖fbar - g₀‖ * ‖ubar‖ < (‖fbar ubar‖ / ‖ubar‖) * ‖ubar‖ :=
      mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hg₀_dist) hubar_pos
    rw [div_mul_cancel₀ _ hubar_pos.ne'] at h3
    linarith
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hg₀u_ne (by simp [h0])
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀_ne
  let gbar : StrongDual 𝕜 (E ⧸ M) := ((‖g₀‖⁻¹ : ℝ) : 𝕜) • g₀
  have hgbar_norm : ‖gbar‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hg₀_pos.le),
      inv_mul_cancel₀ hg₀_pos.ne']
  have hgbar_u_ne : gbar ubar ≠ 0 := by
    simp only [gbar, smul_apply, smul_eq_mul, mul_ne_zero_iff]
    exact ⟨RCLike.ofReal_ne_zero.mpr (inv_ne_zero hg₀_pos.ne'), hg₀u_ne⟩
  have hgbar_z_norm : ‖gbar z‖ = 1 := by
    simp only [gbar, smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hg₀_pos.le), hz_norm, inv_mul_cancel₀ hg₀_pos.ne']
  have hgbar_z_ne : gbar z ≠ 0 := norm_ne_zero_iff.mp (by rw [hgbar_z_norm]; exact one_ne_zero)
  let z₀ : E ⧸ M := ((1 : 𝕜) / gbar z) • z
  have hz₀_eval : gbar z₀ = 1 := by
    dsimp [z₀]
    rw [map_smul, smul_eq_mul, one_div, inv_mul_cancel₀ hgbar_z_ne]
  have hz₀_norm : ‖z₀‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [norm_smul, norm_div, norm_one, hgbar_z_norm, div_one, one_mul]
      exact hz_le
    · have hle := gbar.le_opNorm z₀
      rw [hz₀_eval, norm_one, hgbar_norm, one_mul] at hle
      exact hle
  obtain ⟨y, hy⟩ := M.mkQ_surjective z₀
  have hy_q : q y = z₀ := hy
  have hinf : Metric.infDist y (M : Set E) = 1 := by
    rw [← M.norm_mkQL_apply y, show M.mkQL y = z₀ from hy_q, hz₀_norm]
  have hM_proper : ProperSpace M := FiniteDimensional.proper_rclike 𝕜 M
  let K : Set E := Subtype.val '' Metric.closedBall (0 : M) (‖y‖ + 2)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : M) (‖y‖ + 2)).image continuous_subtypeVal
  have hK_ne : K.Nonempty := ⟨0, ⟨0, Metric.mem_closedBall_self (by positivity), rfl⟩⟩
  obtain ⟨m₀, hm₀K, hm₀_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
  obtain ⟨m₀M, -, rfl⟩ := hm₀K
  have hdist_le : dist y (m₀M : E) ≤ 1 := by
    rw [← hinf]
    refine (Metric.le_infDist ⟨0, M.zero_mem⟩).mpr fun m hm ↦ ?_
    by_cases hmK : m ∈ K
    · exact hm₀_min hmK
    · have hm_gt : ‖y‖ + 2 < ‖m‖ := by
        by_contra hle
        push Not at hle
        exact hmK ⟨⟨m, hm⟩, mem_closedBall_zero_iff.mpr hle, rfl⟩
      have hlt_inf : ∃ m₁ ∈ (M : Set E), dist y m₁ < 3 / 2 := by
        have hlt : Metric.infDist y (M : Set E) < 3 / 2 := by rw [hinf]; norm_num
        exact (Metric.infDist_lt_iff ⟨0, M.zero_mem⟩).mp hlt
      obtain ⟨m₁, hm₁M, hm₁_dist⟩ := hlt_inf
      have hm₁K : m₁ ∈ K := by
        refine ⟨⟨m₁, hm₁M⟩, mem_closedBall_zero_iff.mpr ?_, rfl⟩
        change ‖m₁‖ ≤ ‖y‖ + 2
        have h1 : ‖m₁‖ = ‖(m₁ - y) + y‖ := by rw [sub_add_cancel]
        have h2 : ‖m₁ - y‖ < 3 / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hm₁_dist
        linarith [norm_add_le (m₁ - y) y]
      have htri : 2 < dist y m := by
        have h1 : ‖m‖ - ‖y‖ ≤ ‖y - m‖ := by
          simpa [norm_sub_rev] using norm_sub_norm_le m y
        rw [dist_eq_norm]
        linarith
      exact ((hm₀_min hm₁K).trans hm₁_dist.le).trans (by linarith)
  let g : StrongDual 𝕜 E := gbar.comp q
  let x₀ : E := y - (m₀M : E)
  have hx₀_q : q x₀ = z₀ := by
    change M.mkQL (y - (m₀M : E)) = z₀
    rw [map_sub, show M.mkQL (m₀M : E) = 0 from by
      rw [Submodule.mkQL_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero M).mpr m₀M.property],
      sub_zero]
    exact hy_q
  have hg_norm : ‖g‖ = 1 := by
    change ‖gbar.comp M.mkQL‖ = 1
    rw [M.norm_comp_mkQL, hgbar_norm]
  have hx₀_norm : ‖x₀‖ = 1 := by
    refine le_antisymm (by simpa [x₀, dist_eq_norm] using hdist_le) ?_
    have h1 : 1 = ‖z₀‖ := hz₀_norm.symm
    rw [h1, ← hx₀_q]
    exact Submodule.Quotient.norm_mk_le M x₀
  refine ⟨g, x₀, hg_norm, hx₀_norm, ?_, ?_, ?_⟩
  · change gbar (q x₀) = 1
    rw [hx₀_q, hz₀_eval]
  · intro m hm
    change gbar (M.mkQL m) = 0
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hm,
      map_zero]
  · exact hgbar_u_ne

/-! ### Strictly convex dual perturbation and infinite Auerbach systems -/

section InfiniteAuerbach

private structure PerturbedDual (X : Type*) where
  val : X

private instance {X : Type*} [Zero X] : Zero (PerturbedDual X) := ⟨⟨0⟩⟩

private instance {X : Type*} [Add X] : Add (PerturbedDual X) := ⟨fun p q ↦ ⟨p.val + q.val⟩⟩

private instance {X : Type*} [Neg X] : Neg (PerturbedDual X) := ⟨fun p ↦ ⟨-p.val⟩⟩

private instance {X : Type*} [Sub X] : Sub (PerturbedDual X) := ⟨fun p q ↦ ⟨p.val - q.val⟩⟩

private instance {X : Type*} [SMul ℕ X] : SMul ℕ (PerturbedDual X) := ⟨fun n p ↦ ⟨n • p.val⟩⟩

private instance {X : Type*} [SMul ℝ X] : SMul ℝ (PerturbedDual X) := ⟨fun c p ↦ ⟨c • p.val⟩⟩

private instance {X : Type*} [AddCommGroup X] : AddCommGroup (PerturbedDual X) where
  add_assoc a b c := congrArg PerturbedDual.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg PerturbedDual.mk (zero_add a.val)
  add_zero a := congrArg PerturbedDual.mk (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := congrArg PerturbedDual.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg PerturbedDual.mk (succ_nsmul a.val n)
  zsmul := zsmulRec
  neg_add_cancel a := congrArg PerturbedDual.mk (neg_add_cancel a.val)
  add_comm a b := congrArg PerturbedDual.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg PerturbedDual.mk (sub_eq_add_neg a.val b.val)

private instance {X : Type*} [AddCommGroup X] [Module ℝ X] : Module ℝ (PerturbedDual X) where
  one_smul a := congrArg PerturbedDual.mk (one_smul ℝ a.val)
  mul_smul r s a := congrArg PerturbedDual.mk (mul_smul r s a.val)
  smul_zero r := congrArg PerturbedDual.mk (smul_zero r)
  smul_add r a b := congrArg PerturbedDual.mk (smul_add r a.val b.val)
  add_smul r s a := congrArg PerturbedDual.mk (add_smul r s a.val)
  zero_smul a := congrArg PerturbedDual.mk (zero_smul ℝ a.val)

private lemma surjective_inclusionInDoubleDual_of_finiteDimensional
    {𝕜 P : Type*} [RCLike 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [FiniteDimensional 𝕜 P] :
    Function.Surjective (inclusionInDoubleDual 𝕜 P) := by
  have hinj : Function.Injective (inclusionInDoubleDual 𝕜 P).toLinearMap :=
    (inclusionInDoubleDualLi 𝕜 (E := P)).injective
  have hfin : Module.finrank 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 P)) = Module.finrank 𝕜 P := by
    rw [ContinuousLinearMap.dual_finrank_eq, ContinuousLinearMap.dual_finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (inclusionInDoubleDual 𝕜 P).toLinearMap) hfin.symm).mp hinj

private lemma exists_sphere_birkhoff_approx_of_smooth_map {𝕜 E Zε : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M Y : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 Y]
    [NormedSpace ℝ M] [IsScalarTower ℝ 𝕜 M]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [NormedSpace ℝ ↥(M ⊔ Y)] [IsScalarTower ℝ 𝕜 ↥(M ⊔ Y)]
    (hdim : Module.finrank 𝕜 M < Module.finrank 𝕜 Y)
    [NormedAddCommGroup Zε] [NormedSpace ℝ Zε] [IsSmoothNorm Zε]
    (κ : ↥(M ⊔ Y) →L[ℝ] Zε) {C : ℝ} (hC : 0 ≤ C)
    (hκ_le : ∀ z, ‖κ z‖ ≤ ‖z‖) (hκ_ge : ∀ z, ‖z‖ ≤ C * ‖κ z‖) :
    ∃ y ∈ Metric.sphere (0 : Y) 1, ∀ w ∈ M, (1 : ℝ) ≤ C * ‖(y : E) + w‖ := by
  classical
  let Z : Submodule 𝕜 E := M ⊔ Y
  have : FiniteDimensional ℝ M := .trans ℝ 𝕜 M
  have : FiniteDimensional ℝ Y := .trans ℝ 𝕜 Y
  have hfin_k : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  have hr_ineq : Module.finrank ℝ M < Module.finrank ℝ Y := by
    rw [← Module.finrank_mul_finrank ℝ 𝕜 M, ← Module.finrank_mul_finrank ℝ 𝕜 Y]
    exact mul_lt_mul_of_pos_left hdim hfin_k
  let r : ℕ := Module.finrank ℝ Y - 1
  have hr_eq : Module.finrank ℝ Y = r + 1 := by omega
  have hr_le : Module.finrank ℝ M ≤ r := by omega
  let LY : EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] Y :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hr_eq])
  let dM : ℕ := Module.finrank ℝ M
  let bM : Module.Basis (Fin dM) ℝ M := Module.finBasis ℝ M
  let inclM : M →L[ℝ] Z :=
    (Submodule.inclusion (le_sup_left : M ≤ Z)).toContinuousLinearMap.restrictScalars ℝ
  let inclY : Y →L[ℝ] Z :=
    (Submodule.inclusion (le_sup_right : Y ≤ Z)).toContinuousLinearMap.restrictScalars ℝ
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → (Fin dM → ℝ) := fun u j ↦
    dualityMap ℝ (κ (inclY (LY u))) (κ (inclM (bM j)))
  have hψ_cont : Continuous ψ := by
    refine continuous_pi fun j ↦ ?_
    have hcont : Continuous (fun x : Zε ↦ dualityMap ℝ x (κ (inclM (bM j)))) := by
      simpa only [dualityMapP_two] using
        continuous_dualityMapP_eval (E := Zε) one_lt_two (κ (inclM (bM j)))
    exact hcont.comp (κ.continuous.comp (inclY.continuous.comp
      (LY.continuous.comp continuous_subtypeVal)))
  have hψ_odd : ∀ u, ψ (-u) = -ψ u := fun u ↦ by
    ext j
    have hneg : (-u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1).val = -u.val := rfl
    simp [ψ, hneg, dualityMap_neg]
  obtain ⟨u₀, hu₀⟩ := exists_zero_of_continuous_odd_sphere hr_le hψ_cont hψ_odd
  let y' : Y := LY u₀
  have hu₀_ne : u₀.val ≠ 0 := fun h0 ↦ by
    have h1 : ‖u₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.property
    simp [h0] at h1
  have hy'_ne : y' ≠ 0 := fun h0 ↦ hu₀_ne (LY.injective (h0.trans (map_zero LY).symm))
  have hy'_pos : 0 < ‖y'‖ := norm_pos_iff.mpr hy'_ne
  let y : Y := ‖y'‖⁻¹ • y'
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy'_pos.le), inv_mul_cancel₀ hy'_pos.ne']
  have hker_M : ∀ w : M, dualityMap ℝ (κ (inclY y)) (κ (inclM w)) = 0 := by
    have hb : ∀ j : Fin dM, dualityMap ℝ (κ (inclY y')) (κ (inclM (bM j))) = 0 := fun j ↦
      congrFun hu₀ j
    have hall : ∀ w : M, dualityMap ℝ (κ (inclY y')) (κ (inclM w)) = 0 := fun w ↦ by
      rw [← bM.sum_repr w, map_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, map_smul, map_smul, smul_eq_mul, hb j, mul_zero]
    intro w
    have hsm : dualityMap ℝ (κ (inclY y)) =
        ‖y'‖⁻¹ • dualityMap ℝ (κ (inclY y')) := by
      dsimp [y]
      rw [map_smul, map_smul, dualityMap_smul, star_trivial]
    rw [hsm, smul_apply, smul_eq_mul, hall w, mul_zero]
  refine ⟨y, mem_sphere_zero_iff_norm.mpr hy_norm, fun w hw ↦ ?_⟩
  let wM : M := ⟨w, hw⟩
  have hκ_orth : ‖κ (inclY y)‖ ≤ ‖κ (inclY y + inclM wM)‖ := by
    have hne : κ (inclY y) ≠ 0 := fun h0 ↦ by
      have hle := hκ_ge (inclY y)
      rw [h0, norm_zero, mul_zero] at hle
      have hy_z : ‖inclY y‖ = 1 := hy_norm
      linarith
    have hpos : 0 < ‖κ (inclY y)‖ := norm_pos_iff.mpr hne
    have hcalc : ‖κ (inclY y)‖ * ‖κ (inclY y)‖ ≤ ‖κ (inclY y)‖ * ‖κ (inclY y + inclM wM)‖ := by
      calc
        ‖κ (inclY y)‖ * ‖κ (inclY y)‖ = dualityMap ℝ (κ (inclY y)) (κ (inclY y)) := by
          simp [← sq]
        _ = dualityMap ℝ (κ (inclY y)) (κ (inclY y + inclM wM)) := by
          rw [map_add, map_add, hker_M wM, add_zero]
        _ ≤ ‖dualityMap ℝ (κ (inclY y)) (κ (inclY y + inclM wM))‖ := le_abs_self _
        _ ≤ ‖dualityMap ℝ (κ (inclY y))‖ * ‖κ (inclY y + inclM wM)‖ :=
          (dualityMap ℝ (κ (inclY y))).le_opNorm _
        _ = ‖κ (inclY y)‖ * ‖κ (inclY y + inclM wM)‖ := by rw [norm_dualityMap]
    exact le_of_mul_le_mul_left hcalc hpos
  have h1 : (1 : ℝ) ≤ C * ‖κ (inclY y)‖ := by
    have hy_z : ‖inclY y‖ = 1 := hy_norm
    simpa [hy_z] using hκ_ge (inclY y)
  have h2 : ‖κ (inclY y + inclM wM)‖ ≤ ‖(y : E) + w‖ := by
    simpa [inclY, inclM, wM] using hκ_le (inclY y + inclM wM)
  calc
    (1 : ℝ) ≤ C * ‖κ (inclY y)‖ := h1
    _ ≤ C * ‖κ (inclY y + inclM wM)‖ := mul_le_mul_of_nonneg_left hκ_orth hC
    _ ≤ C * ‖(y : E) + w‖ := mul_le_mul_of_nonneg_left h2 hC

private lemma exists_birkhoffOrthogonal_approx_submodule {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M Y : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 Y]
    [NormedSpace ℝ M] [IsScalarTower ℝ 𝕜 M]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [NormedSpace ℝ ↥(M ⊔ Y)] [IsScalarTower ℝ 𝕜 ↥(M ⊔ Y)]
    (hdim : Module.finrank 𝕜 M < Module.finrank 𝕜 Y)
    {d : ℕ}
    (e : StrongDual ℝ ↥(M ⊔ Y) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ Metric.sphere (0 : Y) 1,
      ∀ w ∈ M, (1 : ℝ) ≤ (1 + ε * ‖e.toContinuousLinearMap‖) * ‖(y : E) + w‖ := by
  let Z : Submodule 𝕜 E := M ⊔ Y
  have : FiniteDimensional 𝕜 Z := Submodule.finiteDimensional_sup M Y
  have : FiniteDimensional ℝ Z := .trans ℝ 𝕜 Z
  let P := PerturbedDual (StrongDual ℝ Z)
  let : Norm P := ⟨fun p ↦ ‖p.val‖ + ε * ‖e p.val‖⟩
  let hcore : NormedSpace.Core ℝ P :=
    { norm_nonneg := fun p ↦ by
        change 0 ≤ ‖p.val‖ + ε * ‖e p.val‖
        positivity
      norm_smul := fun c p ↦ by
        change ‖c • p.val‖ + ε * ‖e (c • p.val)‖ = ‖c‖ * (‖p.val‖ + ε * ‖e p.val‖)
        rw [map_smul, norm_smul, norm_smul]
        ring
      norm_triangle := fun p q ↦ by
        change ‖p.val + q.val‖ + ε * ‖e (p.val + q.val)‖ ≤
          (‖p.val‖ + ε * ‖e p.val‖) + (‖q.val‖ + ε * ‖e q.val‖)
        rw [map_add]
        have h1 := norm_add_le p.val q.val
        have h2 := norm_add_le (e p.val) (e q.val)
        nlinarith [hε]
      norm_eq_zero_iff := fun p ↦ by
        change ‖p.val‖ + ε * ‖e p.val‖ = 0 ↔ p = 0
        constructor
        · intro hp
          have h1 : 0 ≤ ‖p.val‖ := norm_nonneg _
          have h2 : 0 ≤ ε * ‖e p.val‖ := mul_nonneg hε.le (norm_nonneg _)
          have hp0 : ‖p.val‖ = 0 := by linarith
          cases p with | mk v => exact congrArg PerturbedDual.mk (norm_eq_zero.mp hp0)
        · rintro rfl
          change ‖(0 : StrongDual ℝ Z)‖ + ε * ‖e 0‖ = 0
          simp }
  let : NormedAddCommGroup P := NormedAddCommGroup.ofCore hcore
  let : NormedSpace ℝ P := NormedSpace.ofCore hcore
  have hP_norm : ∀ p : P, ‖p‖ = ‖p.val‖ + ε * ‖e p.val‖ := fun _ ↦ rfl
  let ofDualCLM : StrongDual ℝ Z →L[ℝ] P :=
    LinearMap.mkContinuous
      { toFun := PerturbedDual.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (1 + ε * ‖e.toContinuousLinearMap‖)
      fun φ ↦ by
        change ‖φ‖ + ε * ‖e φ‖ ≤ (1 + ε * ‖e.toContinuousLinearMap‖) * ‖φ‖
        have he_le : ‖e φ‖ ≤ ‖e.toContinuousLinearMap‖ * ‖φ‖ :=
          e.toContinuousLinearMap.le_opNorm φ
        nlinarith [hε]
  let toDualCLM : P →L[ℝ] StrongDual ℝ Z :=
    LinearMap.mkContinuous
      { toFun := PerturbedDual.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1
      fun p ↦ by
        rw [one_mul, hP_norm]
        exact le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))
  have : FiniteDimensional ℝ P :=
    ofDualCLM.toLinearMap.finiteDimensional_of_surjective
      (LinearMap.range_eq_top.mpr fun p ↦ ⟨p.val, by cases p; rfl⟩)
  have : StrictConvexSpace ℝ P := by
    refine StrictConvexSpace.of_norm_add_ne_two fun {p q} hp hq hpq hsum ↦ ?_
    have hp' := hp
    have hq' := hq
    rw [hP_norm] at hp hq hsum
    have hadd : (p + q).val = p.val + q.val := rfl
    rw [hadd, map_add] at hsum
    have h1 : ‖p.val + q.val‖ ≤ ‖p.val‖ + ‖q.val‖ := norm_add_le _ _
    have h2 : ‖e p.val + e q.val‖ ≤ ‖e p.val‖ + ‖e q.val‖ := norm_add_le _ _
    have hmul_le : ε * ‖e p.val + e q.val‖ ≤ ε * ‖e p.val‖ + ε * ‖e q.val‖ := by nlinarith [h2, hε]
    have he_eq : ‖e p.val + e q.val‖ = ‖e p.val‖ + ‖e q.val‖ :=
      mul_left_cancel₀ hε.ne' (by linarith)
    have hray : SameRay ℝ (e p.val) (e q.val) := sameRay_iff_norm_add.mpr he_eq
    rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hreq⟩
    · have hp0 : p = 0 := by
        cases p with | mk v =>
          exact congrArg PerturbedDual.mk (e.injective (h0.trans (map_zero e).symm))
      simp [hp0] at hp'
    · have hq0 : q = 0 := by
        cases q with | mk v =>
          exact congrArg PerturbedDual.mk (e.injective (h0.trans (map_zero e).symm))
      simp [hq0] at hq'
    · have hsm : r₁ • p.val = r₂ • q.val := e.injective (by rw [map_smul, map_smul, hreq])
      have hpsm : r₁ • p = r₂ • q := by
        cases p with | mk pv => cases q with | mk qv => exact congrArg PerturbedDual.mk hsm
      have hr_eq : r₁ = r₂ := by
        have hnorm := congrArg norm hpsm
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le,
          hp', hq', mul_one, mul_one] at hnorm
        exact hnorm
      rw [hr_eq] at hpsm
      exact hpq (smul_right_injective P hr₂.ne' hpsm)
  let Zε := StrongDual ℝ P
  have hrefl : Function.Surjective (inclusionInDoubleDual ℝ P) :=
    surjective_inclusionInDoubleDual_of_finiteDimensional
  let eb : P ≃ₗᵢ[ℝ] StrongDual ℝ Zε :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := P)) hrefl
  have : StrictConvexSpace ℝ (StrongDual ℝ Zε) := eb.strictConvexSpace_iff.mp ‹_›
  have : IsSmoothNorm Zε := isSmoothNorm_of_strictConvexSpace_strongDual ℝ
  let κ : Z →L[ℝ] Zε :=
    (ContinuousLinearMap.precomp ℝ toDualCLM).comp (inclusionInDoubleDual ℝ Z)
  have hκ_apply : ∀ (z : Z) (p : P), κ z p = p.val z := fun _ _ ↦ rfl
  have hκ_le : ∀ z : Z, ‖κ z‖ ≤ ‖z‖ := fun z ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun p ↦ by
      rw [hκ_apply, Real.norm_eq_abs]
      have h1 : |p.val z| ≤ ‖p.val‖ * ‖z‖ := by
        simpa [Real.norm_eq_abs] using p.val.le_opNorm z
      have h2 : ‖p.val‖ ≤ ‖p‖ := by
        rw [hP_norm]
        exact le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))
      nlinarith [norm_nonneg z]
  have hκ_ge : ∀ z : Z, ‖z‖ ≤ (1 + ε * ‖e.toContinuousLinearMap‖) * ‖κ z‖ := fun z ↦ by
    obtain ⟨φ, hφ_norm, hφz⟩ := exists_dual_vector'' ℝ z
    let p : P := PerturbedDual.mk φ
    have hp_norm : ‖p‖ ≤ 1 + ε * ‖e.toContinuousLinearMap‖ := by
      rw [hP_norm]
      have he_le : ‖e φ‖ ≤ ‖e.toContinuousLinearMap‖ :=
        (e.toContinuousLinearMap.le_opNorm φ).trans
          (mul_le_of_le_one_right (norm_nonneg _) hφ_norm)
      exact add_le_add hφ_norm (mul_le_mul_of_nonneg_left he_le hε.le)
    have hval : ‖z‖ = κ z p := by simpa [p, hκ_apply] using hφz.symm
    have hop := (κ z).le_opNorm p
    rw [← hval, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] at hop
    nlinarith [hop, hp_norm, norm_nonneg (κ z)]
  exact exists_sphere_birkhoff_approx_of_smooth_map M Y hdim κ (by positivity) hκ_le hκ_ge

private lemma exists_birkhoffOrthogonal_submodule {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    (Y : Submodule 𝕜 E) [FiniteDimensional 𝕜 Y]
    (hdim : Module.finrank 𝕜 M < Module.finrank 𝕜 Y) :
    ∃ y ∈ Y, ‖y‖ = 1 ∧ ∀ w ∈ M, 1 ≤ ‖y + w‖ := by
  let : NormedSpace ℝ M := .restrictScalars ℝ 𝕜 M
  let : IsScalarTower ℝ 𝕜 M := .of_algebraMap_smul fun _ _ ↦ rfl
  let : NormedSpace ℝ Y := .restrictScalars ℝ 𝕜 Y
  let : IsScalarTower ℝ 𝕜 Y := .of_algebraMap_smul fun _ _ ↦ rfl
  let : NormedSpace ℝ ↥(M ⊔ Y) := .restrictScalars ℝ 𝕜 ↥(M ⊔ Y)
  let : IsScalarTower ℝ 𝕜 ↥(M ⊔ Y) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : FiniteDimensional 𝕜 ↥(M ⊔ Y) := Submodule.finiteDimensional_sup M Y
  have : FiniteDimensional ℝ Y := .trans ℝ 𝕜 Y
  have : FiniteDimensional ℝ ↥(M ⊔ Y) := .trans ℝ 𝕜 ↥(M ⊔ Y)
  let d := Module.finrank ℝ (StrongDual ℝ ↥(M ⊔ Y))
  let e : StrongDual ℝ ↥(M ⊔ Y) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let C : ℝ := ‖e.toContinuousLinearMap‖
  have happrox : ∀ k : ℕ, ∃ y ∈ Metric.sphere (0 : Y) 1,
      ∀ w ∈ M, (1 : ℝ) ≤ (1 + ((k : ℝ) + 1)⁻¹ * C) * ‖(y : E) + w‖ := fun k ↦
    exists_birkhoffOrthogonal_approx_submodule M Y hdim e ((k : ℝ) + 1)⁻¹ (by positivity)
  choose y hy_mem hy_orth using happrox
  have : ProperSpace Y := FiniteDimensional.proper_rclike 𝕜 Y
  obtain ⟨y₀, hy₀_mem, φ, hφ_mono, hφ_tendsto⟩ := (isCompact_sphere (0 : Y) 1).tendsto_subseq hy_mem
  refine ⟨(y₀ : E), y₀.property, mem_sphere_zero_iff_norm.mp hy₀_mem, fun w hw ↦ ?_⟩
  have hlim_coeff : Tendsto (fun k : ℕ ↦ 1 + ((φ k : ℝ) + 1)⁻¹ * C) atTop (𝓝 1) := by
    have hnat : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnat
    simpa using tendsto_const_nhds.add (hinv.mul_const C)
  have hlim_y : Tendsto (fun k : ℕ ↦ (y (φ k) : E)) atTop (𝓝 (y₀ : E)) :=
    (continuous_subtypeVal.tendsto y₀).comp hφ_tendsto
  have hlim_norm : Tendsto (fun k : ℕ ↦ ‖(y (φ k) : E) + w‖) atTop (𝓝 ‖(y₀ : E) + w‖) :=
    (hlim_y.add tendsto_const_nhds).norm
  have hlim_prod := hlim_coeff.mul hlim_norm
  rw [one_mul] at hlim_prod
  exact ge_of_tendsto hlim_prod (Eventually.of_forall fun k ↦ hy_orth (φ k) w hw)

private lemma exists_auerbach_extend {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E)
    {m : ℕ} {x : Fin m → E} {f : Fin m → StrongDual 𝕜 E}
    (hsys : IsAuerbachSystem 𝕜 x f) :
    ∃ (y : E) (g : StrongDual 𝕜 E),
      ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ (∀ i, g (x i) = 0) ∧ (∀ i, f i y = 0) := by
  let M : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range x)
  let H : Submodule 𝕜 E := ⨅ i : Fin m, LinearMap.ker (f i).toLinearMap
  have hcompl : IsCompl M H := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · rw [eq_bot_iff]
      intro v hv
      obtain ⟨hvM, hvH⟩ := Submodule.mem_inf.mp hv
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hvM
      have hc : ∀ j : Fin m, c j = 0 := fun j ↦ by
        have hfj : f j (∑ i, c i • x i) = 0 := (Submodule.mem_iInf _).mp hvH j
        simpa [hsys.apply_fintype_sum_smul] using hfj
      simp [hc]
    · rw [eq_top_iff]
      intro v _
      let w : E := ∑ i : Fin m, f i v • x i
      have hwM : w ∈ M := Submodule.sum_mem M fun i _ ↦
        Submodule.smul_mem M _ (Submodule.subset_span ⟨i, rfl⟩)
      have hhH : v - w ∈ H := by
        refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
        change f j (v - ∑ i : Fin m, f i v • x i) = 0
        rw [map_sub, hsys.apply_fintype_sum_smul, sub_self]
      exact Submodule.mem_sup.mpr ⟨w, hwM, v - w, hhH, add_sub_cancel w v⟩
  have hM_fin : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  have hH_inf : ¬ FiniteDimensional 𝕜 H := by
    intro hH_fin
    have hprod : FiniteDimensional 𝕜 (M × H) := inferInstance
    exact hinf (Submodule.prodEquivOfIsCompl M H hcompl).finiteDimensional
  have hrank : ((m + 1 : ℕ) : Cardinal) ≤ Module.rank 𝕜 H :=
    Cardinal.natCast_lt_aleph0.le.trans <| by
      by_contra! hlt
      exact hH_inf (Module.rank_lt_aleph0_iff.mp hlt)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hrank
  have hv' : LinearIndependent 𝕜 (fun i : Fin (m + 1) ↦ (v i : E)) :=
    hv.map' H.subtype (Submodule.ker_subtype H)
  let Y : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun i ↦ (v i : E))
  have hYH : Y ≤ H := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (v i).property)
  have hY_fin : FiniteDimensional 𝕜 Y := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  have hM_dim : Module.finrank 𝕜 M = m := by
    rw [finrank_span_eq_card hsys.linearIndependent, Fintype.card_fin]
  have hY_dim : Module.finrank 𝕜 Y = m + 1 := by
    rw [finrank_span_eq_card hv', Fintype.card_fin]
  obtain ⟨y, hyY, hy_norm, hy_orth⟩ :=
    exists_birkhoffOrthogonal_submodule M Y (by omega)
  have hyH : y ∈ H := hYH hyY
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; exact one_ne_zero)
  have hyM : y ∉ M := fun hyM ↦ hy_ne (by
    have hbot : y ∈ M ⊓ H := Submodule.mem_inf.mpr ⟨hyM, hyH⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot)
  let N : Submodule 𝕜 E := (𝕜 ∙ y) ⊔ M
  let ℓ : 𝕜 × M →ₗ[𝕜] E :=
    { toFun := fun p ↦ p.1 • y + (p.2 : E)
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, smul_smul] }
  have hℓ_inj : Function.Injective ℓ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, w⟩ hcw
    have hc_eq : c • y = -(w : E) := eq_neg_of_add_eq_zero_left hcw
    have hc0 : c = 0 := by
      by_contra hne
      have hy_mem : y ∈ M := by
        have hwneg : -(w : E) ∈ M := M.neg_mem w.property
        rw [← hc_eq] at hwneg
        simpa [inv_smul_smul₀ hne] using M.smul_mem c⁻¹ hwneg
      exact hyM hy_mem
    have hw0 : w = 0 := Subtype.ext (by simpa [ℓ, hc0] using hcw)
    ext <;> simp [hc0, hw0]
  have hℓ_range : LinearMap.range ℓ = N := by
    ext z
    simp only [LinearMap.mem_range, Prod.exists, Submodule.mem_sup, Submodule.mem_span_singleton,
      N]
    constructor
    · rintro ⟨c, w, rfl⟩
      exact ⟨c • y, ⟨c, rfl⟩, w.val, w.property, rfl⟩
    · rintro ⟨_, ⟨c, rfl⟩, w, hw, rfl⟩
      exact ⟨c, ⟨w, hw⟩, rfl⟩
  let eN : (𝕜 × M) ≃ₗ[𝕜] N :=
    (LinearEquiv.ofInjective ℓ hℓ_inj).trans (LinearEquiv.ofEq _ _ hℓ_range)
  let g₀ : N →ₗ[𝕜] 𝕜 := (LinearMap.fst 𝕜 𝕜 M).comp eN.symm.toLinearMap
  have hg₀_apply : ∀ (c : 𝕜) (w : M), g₀ (eN (c, w)) = c := fun c w ↦ by
    simp [g₀]
  have hg₀_le : ∀ z : N, ‖g₀ z‖ ≤ 1 * ‖z‖ := by
    intro z
    rw [one_mul]
    obtain ⟨⟨c, w⟩, rfl⟩ := eN.surjective z
    rw [hg₀_apply]
    have hcoe : (eN (c, w) : E) = c • y + (w : E) := rfl
    change ‖c‖ ≤ ‖(eN (c, w) : E)‖
    rw [hcoe]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hcomb : c • y + (w : E) = c • (y + c⁻¹ • (w : E)) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [hcomb, norm_smul]
      exact le_mul_of_one_le_right (norm_nonneg c) (hy_orth (c⁻¹ • (w : E))
          (M.smul_mem c⁻¹ w.property))
  let g₀c : StrongDual 𝕜 N := g₀.mkContinuous 1 hg₀_le
  have hyN : y ∈ N := Submodule.mem_sup_left (Submodule.mem_span_singleton_self y)
  have heN_y : eN (1, 0) = ⟨y, hyN⟩ := by
    apply Subtype.ext
    change (1 : 𝕜) • y + ((0 : M) : E) = y
    simp
  have hg₀c_y : g₀c ⟨y, hyN⟩ = 1 := by
    change g₀ ⟨y, hyN⟩ = 1
    rw [← heN_y, hg₀_apply]
  have hg₀c_norm : ‖g₀c‖ = 1 := by
    refine le_antisymm (g₀.mkContinuous_norm_le zero_le_one hg₀_le) ?_
    have hop := g₀c.le_opNorm ⟨y, hyN⟩
    have hyN_norm : ‖(⟨y, hyN⟩ : N)‖ = 1 := hy_norm
    simpa [hg₀c_y, hyN_norm] using hop
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq N g₀c
  refine ⟨y, g, hy_norm, hg_norm.trans hg₀c_norm, ?_, fun i ↦ ?_,
    fun i ↦ (Submodule.mem_iInf _).mp hyH i⟩
  · simpa using (hg_ext ⟨y, hyN⟩).trans hg₀c_y
  · have hxiN : x i ∈ N := Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    have hxiM : x i ∈ M := Submodule.subset_span ⟨i, rfl⟩
    have heN_x : eN (0, ⟨x i, hxiM⟩) = ⟨x i, hxiN⟩ := by
      apply Subtype.ext
      change (0 : 𝕜) • y + x i = x i
      simp
    calc
      g (x i) = g₀c ⟨x i, hxiN⟩ := hg_ext ⟨x i, hxiN⟩
      _ = g₀ (eN (0, ⟨x i, hxiM⟩)) := by rw [← heN_x]; rfl
      _ = 0 := hg₀_apply 0 ⟨x i, hxiM⟩

private noncomputable def auerbachStep {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E)
    (m : ℕ)
    (p : {xf : (Fin m → E) × (Fin m → StrongDual 𝕜 E) // IsAuerbachSystem 𝕜 xf.1 xf.2}) :
    {xf : (Fin (m + 1) → E) × (Fin (m + 1) → StrongDual 𝕜 E) // IsAuerbachSystem 𝕜 xf.1 xf.2} :=
  let ex := exists_auerbach_extend hinf p.property
  let y : E := Classical.choose ex
  let g : StrongDual 𝕜 E := Classical.choose (Classical.choose_spec ex)
  have hspec : ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ (∀ i, g (p.val.1 i) = 0) ∧ (∀ i, p.val.2 i y = 0) :=
    Classical.choose_spec (Classical.choose_spec ex)
  ⟨(Fin.snoc p.val.1 y, Fin.snoc p.val.2 g), by
    rw [isAuerbachSystem_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hspec.1
      · simpa using p.property.norm_vec j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hspec.2.1
      · simpa using p.property.norm_dual j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hspec.2.2.1
      · simpa using p.property.apply_self j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
        intro hij
      · exact absurd rfl hij
      · simpa using hspec.2.2.2.1 j'
      · simpa using hspec.2.2.2.2 i'
      · have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
        simpa using p.property.apply_ne hij'⟩

private lemma auerbachStep_castSucc {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) (m : ℕ)
    (p : {xf : (Fin m → E) × (Fin m → StrongDual 𝕜 E) // IsAuerbachSystem 𝕜 xf.1 xf.2})
    (i : Fin m) :
    (auerbachStep hinf m p).val.1 (Fin.castSucc i) = p.val.1 i ∧
      (auerbachStep hinf m p).val.2 (Fin.castSucc i) = p.val.2 i := by
  dsimp [auerbachStep]
  exact ⟨Fin.snoc_castSucc _ _ _, Fin.snoc_castSucc _ _ _⟩

/-- Every infinite-dimensional normed space over `𝕜 ∈ {ℝ, ℂ}` admits an infinite Auerbach
biorthogonal system `(x, f)` indexed by `ℕ`. -/
theorem exists_infinite_auerbachSystem_of_not_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E),
      (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖f n‖ = 1) ∧ (∀ i j, f i (x j) = if i = j then 1 else 0) := by
  let seq : ∀ n : ℕ,
      {xf : (Fin n → E) × (Fin n → StrongDual 𝕜 E) // IsAuerbachSystem 𝕜 xf.1 xf.2} :=
    Nat.rec ⟨(Fin.elim0, Fin.elim0), isAuerbachSystem_iff.mpr
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩⟩ (auerbachStep hinf)
  let x : ℕ → E := fun n ↦ (seq (n + 1)).val.1 (Fin.last n)
  let f : ℕ → StrongDual 𝕜 E := fun n ↦ (seq (n + 1)).val.2 (Fin.last n)
  have hcoh : ∀ k n (hn : n < k),
      (seq k).val.1 ⟨n, hn⟩ = x n ∧ (seq k).val.2 ⟨n, hn⟩ = f n := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | rfl
      · have hcast : (⟨n, hn⟩ : Fin (k + 1)) = Fin.castSucc ⟨n, hlt⟩ := rfl
        have hstep := auerbachStep_castSucc hinf k (seq k) ⟨n, hlt⟩
        rw [hcast]
        exact ⟨hstep.1.trans (ih n hlt).1, hstep.2.trans (ih n hlt).2⟩
      · exact ⟨rfl, rfl⟩
  refine ⟨x, f, fun n ↦ (seq (n + 1)).property.norm_vec (Fin.last n),
    fun n ↦ (seq (n + 1)).property.norm_dual (Fin.last n), fun i j ↦ ?_⟩
  let N : ℕ := max i j + 1
  have hi : i < N := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < N := Nat.lt_succ_of_le (le_max_right i j)
  rw [← (hcoh N i hi).2, ← (hcoh N j hj).1]
  have happ := (seq N).property.apply_eq ⟨i, hi⟩ ⟨j, hj⟩
  have hidx : ((⟨i, hi⟩ : Fin N) = ⟨j, hj⟩) ↔ i = j := by
    simp [Fin.ext_iff]
  simpa [hidx] using happ

/-- Every infinite-dimensional normed space over `𝕜 ∈ {ℝ, ℂ}` contains an infinite sequence of
unit vectors that are pairwise Birkhoff--James orthogonal in both directions. -/
theorem exists_infinite_birkhoffOrthogonal_seq_of_not_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ x : ℕ → E, (∀ n, ‖x n‖ = 1) ∧ ∀ i j, i ≠ j → IsBirkhoffOrthogonal 𝕜 (x i) (x j) := by
  obtain ⟨x, f, hx_norm, hf_norm, hpair⟩ :=
    exists_infinite_auerbachSystem_of_not_finiteDimensional (𝕜 := 𝕜) (E := E) hinf
  refine ⟨x, hx_norm, fun i j hij ↦ isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f i, ?_, ?_⟩⟩
  · refine TauCeti.mem_dualitySet_iff.mpr ⟨?_, ?_⟩
    · have hii : f i (x i) = 1 := by simpa using hpair i i
      rw [hii, hx_norm i]
      norm_num
    · rw [hf_norm i, hx_norm i]
  · simpa [hij] using hpair i j

end InfiniteAuerbach

/-! ### Finite-dimensional tournament finiteness and projective characterizations -/

/-- In a finite-dimensional normed space over `𝕜 ∈ {ℝ, ℂ}`, any subset `S : Set (ℙ 𝕜 E)` whose
distinct lines are Birkhoff--James orthogonal in at least one direction is finite. -/
theorem finite_of_birkhoffOrthogonal_or {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {S : Set (ℙ 𝕜 E)}
    (hS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      IsBirkhoffOrthogonal 𝕜 p.rep q.rep ∨ IsBirkhoffOrthogonal 𝕜 q.rep p.rep) :
    S.Finite := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  obtain ⟨t, ht_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun c : E ↦ Metric.ball c (1 / 2)) (fun _ ↦ isOpen_ball)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩
  let u : S → E := fun p ↦ ((‖p.val.rep‖⁻¹ : ℝ) : 𝕜) • p.val.rep
  have hu_mem : ∀ p : S, u p ∈ Metric.sphere (0 : E) 1 := fun p ↦ by
    have hne : p.val.rep ≠ 0 := p.val.rep_ne_zero
    have hpos : 0 < ‖p.val.rep‖ := norm_pos_iff.mpr hne
    rw [mem_sphere_zero_iff_norm]
    dsimp [u]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hc_ex : ∀ p : S, ∃ c : t, u p ∈ Metric.ball (c : E) (1 / 2) := fun p ↦ by
    have hmem := ht_cov (hu_mem p)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨c, hct, hball⟩ := hmem
    exact ⟨⟨c, hct⟩, hball⟩
  choose c hc_ball using hc_ex
  have hc_inj : Function.Injective c := by
    intro p q hpq
    by_contra hne
    have hdist : dist (u p) (u q) < 1 := by
      have h1 : dist (u p) (c p : E) < 1 / 2 := Metric.mem_ball.mp (hc_ball p)
      have h2 : dist (c p : E) (u q) < 1 / 2 := by
        rw [hpq, dist_comm]
        exact Metric.mem_ball.mp (hc_ball q)
      exact (dist_triangle (u p) (c p : E) (u q)).trans_lt (by linarith)
    have hne' : p.val ≠ q.val := fun heq ↦ hne (Subtype.ext heq)
    have hp_sc : ((‖p.val.rep‖⁻¹ : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr p.val.rep_ne_zero))
    have hq_sc : ((‖q.val.rep‖⁻¹ : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr q.val.rep_ne_zero))
    have horth : IsBirkhoffOrthogonal 𝕜 (u p) (u q) ∨ IsBirkhoffOrthogonal 𝕜 (u q) (u p) := by
      rcases hS p.val p.property q.val q.property hne' with h1 | h2
      · left
        exact ((isBirkhoffOrthogonal_smul_left_iff hp_sc).mpr
          ((isBirkhoffOrthogonal_smul_right_iff hq_sc).mpr h1))
      · right
        exact ((isBirkhoffOrthogonal_smul_left_iff hq_sc).mpr
          ((isBirkhoffOrthogonal_smul_right_iff hp_sc).mpr h2))
    have hup_norm : ‖u p‖ = 1 := mem_sphere_zero_iff_norm.mp (hu_mem p)
    have huq_norm : ‖u q‖ = 1 := mem_sphere_zero_iff_norm.mp (hu_mem q)
    rcases horth with h1 | h2
    · have hle := isBirkhoffOrthogonal_def.mp h1 (-1)
      rw [hup_norm, neg_one_smul, ← sub_eq_add_neg, ← dist_eq_norm] at hle
      linarith
    · have hle := isBirkhoffOrthogonal_def.mp h2 (-1)
      rw [huq_norm, neg_one_smul, ← sub_eq_add_neg, norm_sub_rev, ← dist_eq_norm] at hle
      linarith
  have : Finite S := Finite.of_injective c hc_inj
  exact Set.toFinite S

/-- A normed space over `𝕜 ∈ {ℝ, ℂ}` is infinite-dimensional if and only if its projective
Birkhoff--James di-orthograph contains an infinite clique. -/
theorem not_finiteDimensional_iff_exists_infinite_birkhoffClique {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ¬ FiniteDimensional 𝕜 E ↔
      ∃ S : Set (ℙ 𝕜 E), S.Infinite ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q → IsBirkhoffOrthogonal 𝕜 p.rep q.rep := by
  constructor
  · intro hinf
    obtain ⟨x, hx_norm, hx_orth⟩ :=
      exists_infinite_birkhoffOrthogonal_seq_of_not_finiteDimensional (𝕜 := 𝕜) (E := E) hinf
    have hx_ne : ∀ n, x n ≠ 0 := fun n ↦ norm_ne_zero_iff.mp (by rw [hx_norm n]; exact one_ne_zero)
    let proj : ℕ → ℙ 𝕜 E := fun n ↦ Projectivization.mk 𝕜 (x n) (hx_ne n)
    have hproj_inj : Function.Injective proj := by
      intro i j hij
      by_contra hne
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' 𝕜 (x i) (x j) (hx_ne i) (hx_ne j)).mp hij
      have ha0 : a ≠ 0 := fun h0 ↦ hx_ne i (by simp [← ha, h0])
      have horth := (isBirkhoffOrthogonal_smul_left_iff ha0).mp (ha ▸ hx_orth i j hne)
      exact hx_ne j (isBirkhoffOrthogonal_self_iff_eq_zero.mp horth)
    refine ⟨Set.range proj, Set.infinite_range_of_injective hproj_inj, fun p hp q hq hpq ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hq
    have hij : i ≠ j := fun h ↦ hpq (congrArg proj h)
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 (x i) (hx_ne i)
    obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 (x j) (hx_ne j)
    rw [← ha, ← hb]
    exact (isBirkhoffOrthogonal_smul_left_iff a.ne_zero).mpr
      ((isBirkhoffOrthogonal_smul_right_iff b.ne_zero).mpr (hx_orth i j hij))
  · rintro ⟨S, hS_inf, hS_orth⟩ hfin
    exact hS_inf
      (finite_of_birkhoffOrthogonal_or fun p hp q hq hpq ↦ Or.inl (hS_orth p hp q hq hpq))

/-- A normed space over `𝕜 ∈ {ℝ, ℂ}` is infinite-dimensional if and only if its projective
Birkhoff--James di-orthograph contains an infinite tournament. -/
theorem not_finiteDimensional_iff_exists_infinite_birkhoffTournament {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ¬ FiniteDimensional 𝕜 E ↔
      ∃ S : Set (ℙ 𝕜 E), S.Infinite ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          IsBirkhoffOrthogonal 𝕜 p.rep q.rep ∨ IsBirkhoffOrthogonal 𝕜 q.rep p.rep := by
  constructor
  · intro hinf
    obtain ⟨S, hS_inf, hS_orth⟩ :=
      not_finiteDimensional_iff_exists_infinite_birkhoffClique.mp hinf
    exact ⟨S, hS_inf, fun p hp q hq hpq ↦ Or.inl (hS_orth p hp q hq hpq)⟩
  · rintro ⟨S, hS_inf, hS_orth⟩ hfin
    exact hS_inf (finite_of_birkhoffOrthogonal_or hS_orth)

end NormedSpace
