module

public import PaperLib.Analysis.OperatorSpace.PointwiseWeakStar
public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
public import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.RankOneNet
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Analysis.Normed.Operator.Algebra.Transitive
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Strongly Compact and Localizing Operator Algebras

This module develops strongly compact operator algebras (Lomonosov, 1980), localizing operator
algebras, adjoint subalgebras (`precomp`), weak-\* operator closedness, and the
Lomonosov–Radjavi–Troitsky invariant subspace theorem (2006) via the Fan–Glicksberg fixed-point
theorem in the weak-\* topology, under standard Lean axioms.

## Main declarations

* `Subalgebra.IsStronglyCompact`, `Subalgebra.isStronglyCompact_iff_isCompact_closure_eval`:
  strong-operator precompactness of the closed unit ball of a subalgebra, and its
  characterization via relative compactness of unit-ball orbits.
* `Subalgebra.isStronglyCompact_centralizer_of_isCompactOperator_denseRange` and
  `Subalgebra.ne_zero_of_isStronglyCompact_centralizer`: the commutant of a compact operator with
  dense range on a Banach space is strongly compact, while the commutant of `0` on an
  infinite-dimensional normed space fails to be strongly compact.
* `Subalgebra.IsLocalizing` and `Subalgebra.IsLocalizing.of_exists_isCompactOperator`: localizing
  operator algebras, and the criterion that every subalgebra containing a nonzero compact operator
  is localizing.
* `Subalgebra.adjointPrecomp` and `Subalgebra.IsWStarOTClosed`: the adjoint subalgebra under
  `ContinuousLinearMap.precomp`, weak-\* operator closedness
  (`ContinuousLinearMapPointwiseWeakStar`), and weak-\* operator closedness of commutants of
  adjoints (`isWStarOTClosed_centralizer_precomp`).
* `Subalgebra.exists_pos_inter_smul_closedBall_image_nonempty_of_isTransitive_of_isLocalizing`:
  the scaling lemma for operators commuting with a transitive localizing algebra.
* `Subalgebra.exists_precomp_comp_apply_eq_self_of_isStronglyCompact`,
  `Subalgebra.exists_proper_nonzero_closed_invariant_precomp_of_isStronglyCompact`, and
  `Subalgebra.exists_proper_nonzero_closed_invariant_of_isStronglyCompact`: the
  Lomonosov–Radjavi–Troitsky fixed-point and invariant-subspace theorems (both on `StrongDual`
  and on `E` itself) for strongly compact algebras whose adjoint subalgebra is transitive,
  localizing, and weak-\* operator closed.
* `Subalgebra.witness_stronglyCompact_localizing_lp2`, `Subalgebra.witness_sharpness_lp2`, and
  `Subalgebra.witness_localizing_prod`: concrete positive and sharpness witnesses on
  `lp (fun _ : ℕ ↦ ℂ) 2` and `ℂ × ℂ`.

## References

* Rafa Espínola, Miguel Lacruz, *Applications of fixed point theorems in the theory of invariant
  subspaces*, arXiv:1210.5557 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Cardinal lp

namespace Subalgebra

section StronglyCompact

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A unital subalgebra `𝒜` of `E →L[𝕜] E` is *strongly compact* if the image of its closed unit
ball `𝒜 ∩ closedBall 0 1` in the strong operator topology (`E →Lₚₜ[𝕜] E`) has compact closure. -/
def IsStronglyCompact (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) : Prop :=
  IsCompact (closure (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E ''
    ((𝒜 : Set (E →L[𝕜] E)) ∩ Metric.closedBall 0 1)))

/-- Definitional unfolding of `Subalgebra.IsStronglyCompact`. -/
lemma isStronglyCompact_def (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) :
    𝒜.IsStronglyCompact ↔
      IsCompact (closure (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E ''
        ((𝒜 : Set (E →L[𝕜] E)) ∩ Metric.closedBall 0 1))) :=
  Iff.rfl

/-- Characterization of `Subalgebra.IsStronglyCompact`. -/
@[simp, grind =]
lemma isStronglyCompact_iff (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) :
    𝒜.IsStronglyCompact ↔
      IsCompact (closure (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E ''
        ((𝒜 : Set (E →L[𝕜] E)) ∩ Metric.closedBall 0 1))) :=
  Iff.rfl

/-- A unital operator subalgebra `𝒜` is strongly compact if and only if for every vector `x : E`,
the unit-ball orbit `{R x | R ∈ 𝒜, ‖R‖ ≤ 1}` has compact closure in `E`. -/
theorem isStronglyCompact_iff_isCompact_closure_eval (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) :
    𝒜.IsStronglyCompact ↔
      ∀ x : E, IsCompact (closure {y : E | ∃ R ∈ 𝒜, ‖R‖ ≤ 1 ∧ R x = y}) := by
  let ι : (E →L[𝕜] E) →L[𝕜] (E →Lₚₜ[𝕜] E) :=
    ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
  let B₁ : Set (E →L[𝕜] E) := (𝒜 : Set (E →L[𝕜] E)) ∩ Metric.closedBall 0 1
  have himg_eval (x : E) :
      (fun T : E →Lₚₜ[𝕜] E ↦ T x) '' (ι '' B₁) = {y : E | ∃ R ∈ 𝒜, ‖R‖ ≤ 1 ∧ R x = y} := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_closedBall,
      dist_zero_right, Set.mem_ofPred_eq, B₁]
    constructor
    · rintro ⟨T, ⟨R, ⟨hR, hRn⟩, rfl⟩, rfl⟩; exact ⟨R, hR, hRn, rfl⟩
    · rintro ⟨R, hR, hRn, rfl⟩; exact ⟨ι R, ⟨R, ⟨hR, hRn⟩, rfl⟩, rfl⟩
  constructor
  · intro h𝒜 x
    have hcpt : IsCompact ((fun T : E →Lₚₜ[𝕜] E ↦ T x) '' closure (ι '' B₁)) :=
      h𝒜.image (continuous_eval_const x)
    refine hcpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcpt.isClosed)
    rw [← himg_eval x]
    exact Set.image_mono subset_closure
  · intro hEval
    let coeFn : (E →Lₚₜ[𝕜] E) → (E → E) := fun T x ↦ T x
    have hemb : Topology.IsEmbedding coeFn :=
      PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id 𝕜) E E
    let P : Set (E → E) := Set.pi Set.univ fun x ↦ closure {y : E | ∃ R ∈ 𝒜, ‖R‖ ≤ 1 ∧ R x = y}
    have hP : IsCompact P := isCompact_univ_pi fun x ↦ hEval x
    let L : Set (E → E) :=
      (⋂ (x₁ : E) (x₂ : E), {f : E → E | f (x₁ + x₂) = f x₁ + f x₂}) ∩
      (⋂ (c : 𝕜) (x : E), {f : E → E | f (c • x) = c • f x}) ∩
      (⋂ (x : E), {f : E → E | ‖f x‖ ≤ ‖x‖})
    have hL : IsClosed L :=
      ((isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦
        isClosed_eq (continuous_apply (x₁ + x₂))
          ((continuous_apply x₁).add (continuous_apply x₂))).inter
        (isClosed_iInter fun c ↦ isClosed_iInter fun x ↦
          isClosed_eq (continuous_apply (c • x))
            ((continuous_const_smul c).comp (continuous_apply x)))).inter
        (isClosed_iInter fun x ↦ isClosed_le (continuous_apply x).norm continuous_const)
    have hsub_PL : coeFn '' (ι '' B₁) ⊆ P ∩ L := by
      rintro _ ⟨T, ⟨R, ⟨hR, hRn⟩, rfl⟩, rfl⟩
      have hRn' : ‖R‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hRn
      refine ⟨fun x _ ↦ subset_closure ⟨R, hR, hRn', rfl⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩ <;>
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      · exact fun x₁ x₂ ↦ R.map_add x₁ x₂
      · exact fun c x ↦ R.map_smul c x
      · exact fun x ↦ (R.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hRn')
    have hclos_sub : closure (coeFn '' (ι '' B₁)) ⊆ P ∩ L :=
      closure_minimal hsub_PL (hP.isClosed.inter hL)
    have hrange : P ∩ L ⊆ Set.range coeFn := by
      rintro f ⟨_, ⟨⟨hadd, hsmul⟩, hbd⟩⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hadd hsmul hbd
      let g : E →ₗ[𝕜] E := { toFun := f, map_add' := hadd, map_smul' := hsmul }
      exact ⟨ι (g.mkContinuous 1 fun x ↦ by change ‖f x‖ ≤ 1 * ‖x‖; rw [one_mul]; exact hbd x), rfl⟩
    have himg_clos : coeFn '' closure (ι '' B₁) = closure (coeFn '' (ι '' B₁)) := by
      rw [hemb.closure_eq_preimage_closure_image, Set.image_preimage_eq_iff]
      exact hclos_sub.trans hrange
    rw [isStronglyCompact_iff, hemb.isCompact_iff, himg_clos]
    exact hP.of_isClosed_subset isClosed_closure (hclos_sub.trans Set.inter_subset_left)

/-- A smaller subalgebra of a strongly compact operator algebra is strongly compact. -/
theorem IsStronglyCompact.mono {𝒜 ℬ : Subalgebra 𝕜 (E →L[𝕜] E)}
    (hℬ : ℬ.IsStronglyCompact) (h𝒜ℬ : 𝒜 ≤ ℬ) : 𝒜.IsStronglyCompact :=
  hℬ.of_isClosed_subset isClosed_closure
    (closure_mono (Set.image_mono (Set.inter_subset_inter_left _ h𝒜ℬ)))

/-- Every element of the SOT closure of `𝒜 ∩ closedBall 0 1` has operator norm at most `1`. -/
private lemma norm_le_one_of_mem_closure_sot_unitBall {𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)}
    {P : E →Lₚₜ[𝕜] E}
    (hP : P ∈ closure (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E ''
      ((𝒜 : Set (E →L[𝕜] E)) ∩ Metric.closedBall 0 1))) :
    ‖(UniformConvergenceCLM.ofFun (RingHom.id 𝕜) E _).symm P‖ ≤ 1 := by
  let R : E →L[𝕜] E := (UniformConvergenceCLM.ofFun (RingHom.id 𝕜) E _).symm P
  refine R.opNorm_le_bound zero_le_one fun x ↦ ?_
  have hclosed : IsClosed {Q : E →Lₚₜ[𝕜] E | ‖Q x‖ ≤ ‖x‖} :=
    isClosed_le (continuous_eval_const x).norm continuous_const
  have hsub : ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E ''
      ((𝒜 : Set (E →L[𝕜] E)) ∩ Metric.closedBall 0 1) ⊆
      {Q : E →Lₚₜ[𝕜] E | ‖Q x‖ ≤ ‖x‖} := by
    rintro _ ⟨S, ⟨_, hSn⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hSn
    exact (S.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hSn)
  have hmem : P ∈ {Q : E →Lₚₜ[𝕜] E | ‖Q x‖ ≤ ‖x‖} := closure_minimal hsub hclosed hP
  change ‖P x‖ ≤ 1 * ‖x‖; rw [one_mul]; exact hmem

/-- The scalar subalgebra `⊥` (`𝕜 • 1`) is always strongly compact. -/
theorem isStronglyCompact_bot : (⊥ : Subalgebra 𝕜 (E →L[𝕜] E)).IsStronglyCompact := by
  let f : 𝕜 → E →Lₚₜ[𝕜] E :=
    fun c ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
      (c • ContinuousLinearMap.id 𝕜 E)
  have hf_cont : Continuous f :=
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E).continuous.comp
      (continuous_id.smul continuous_const)
  have hcpt : IsCompact (f '' Metric.closedBall (0 : 𝕜) 1) :=
    (isCompact_closedBall (0 : 𝕜) 1).image hf_cont
  refine hcpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcpt.isClosed)
  rintro _ ⟨R, ⟨hR_bot, hR_norm⟩, rfl⟩
  rw [SetLike.mem_coe, Algebra.mem_bot, Set.mem_range] at hR_bot
  rcases hR_bot with ⟨c, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hR_norm
  by_cases hE : Nontrivial E
  · have halg : algebraMap 𝕜 (E →L[𝕜] E) c = c • ContinuousLinearMap.id 𝕜 E := by
      ext y; simp [ContinuousLinearMap.algebraMap_apply]
    have hc : c ∈ Metric.closedBall (0 : 𝕜) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa [halg, norm_smul, ContinuousLinearMap.norm_id] using hR_norm
    exact ⟨c, hc, rfl⟩
  · rw [not_nontrivial_iff_subsingleton] at hE
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, by ext x; exact Subsingleton.elim _ _⟩

/-- On any finite-dimensional real or complex normed space, every unital operator subalgebra is
strongly compact. -/
theorem isStronglyCompact_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) : 𝒜.IsStronglyCompact := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  rw [isStronglyCompact_iff_isCompact_closure_eval]
  intro x
  have hsub : {y : E | ∃ R ∈ 𝒜, ‖R‖ ≤ 1 ∧ R x = y} ⊆ Metric.closedBall (0 : E) ‖x‖ := by
    rintro _ ⟨R, _, hRn, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (R.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hRn)
  exact (isCompact_closedBall (0 : E) ‖x‖).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)

/-- If `T : E →L[𝕜] E` is a compact operator with dense range on a Banach space `E`, then its
commutant `Subalgebra.centralizer 𝕜 {T}` is strongly compact. -/
theorem isStronglyCompact_centralizer_of_isCompactOperator_denseRange [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) (hTd : DenseRange T) :
    (Subalgebra.centralizer 𝕜 ({T} : Set (E →L[𝕜] E))).IsStronglyCompact := by
  rw [isStronglyCompact_iff_isCompact_closure_eval]
  intro x
  let orbit : E → Set E := fun w ↦
    {y : E | ∃ R ∈ Subalgebra.centralizer 𝕜 ({T} : Set (E →L[𝕜] E)), ‖R‖ ≤ 1 ∧ R w = y}
  have horbit_range (u : E) : TotallyBounded (orbit (T u)) := by
    have hsub : orbit (T u) ⊆ T '' Metric.closedBall 0 ‖u‖ := by
      rintro _ ⟨R, hR, hRn, rfl⟩
      have hRT : R * T = T * R := (hR T rfl).symm
      refine ⟨R u, ?_, (DFunLike.congr_fun hRT u).symm⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (R.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hRn)
    exact (hT.isCompact_closure_image_closedBall ‖u‖).totallyBounded.subset
      (hsub.trans subset_closure)
  have htb : TotallyBounded (orbit x) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨u, hu⟩ := hTd.exists_dist_lt x (by positivity : 0 < ε / 3)
    obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp (horbit_range u) (ε / 3)
      (by positivity)
    refine ⟨s, hs_fin, ?_⟩
    rintro _ ⟨R, hR, hRn, rfl⟩
    obtain ⟨z, hzs, hz⟩ := mem_iUnion₂.mp (hs_cov ⟨R, hR, hRn, rfl⟩)
    refine mem_iUnion₂.mpr ⟨z, hzs, ?_⟩
    rw [Metric.mem_ball] at hz ⊢
    have hdist1 : dist (R x) (R (T u)) ≤ ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      calc ‖R (x - T u)‖ ≤ ‖R‖ * ‖x - T u‖ := R.le_opNorm _
        _ ≤ 1 * (ε / 3) := by gcongr; simpa [dist_eq_norm] using hu.le
        _ = ε / 3 := one_mul _
    linarith [dist_triangle (R x) (R (T u)) z]
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩

/-- On an infinite-dimensional normed space, the full operator algebra `⊤` is never strongly
compact. -/
theorem not_isStronglyCompact_top_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ (⊤ : Subalgebra 𝕜 (E →L[𝕜] E)).IsStronglyCompact := by
  intro htop
  rw [isStronglyCompact_iff_isCompact_closure_eval] at htop
  have : Nontrivial E := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot; exact hinf inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x₀ : E := (RCLike.ofReal ‖v‖⁻¹ : 𝕜) • v
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨φ, hφ_norm, hφ_eval⟩ := exists_dual_vector' 𝕜 x₀
  have hsub : Metric.closedBall (0 : E) 1 ⊆
      closure {y : E | ∃ R ∈ (⊤ : Subalgebra 𝕜 (E →L[𝕜] E)), ‖R‖ ≤ 1 ∧ R x₀ = y} := by
    intro y hy
    refine subset_closure ⟨φ.smulRight y, trivial, ?_, by simp [hφ_eval, hx₀_norm]⟩
    rw [ContinuousLinearMap.norm_smulRight_apply, hφ_norm, one_mul]
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  exact hinf (FiniteDimensional.of_isCompact_closedBall₀ 𝕜 zero_lt_one
    ((htop x₀).of_isClosed_subset isClosed_closedBall hsub))

/-- On an infinite-dimensional normed space, any operator whose commutant is strongly compact must
be nonzero. -/
theorem ne_zero_of_isStronglyCompact_centralizer (hinf : ¬ FiniteDimensional 𝕜 E)
    {T : E →L[𝕜] E} (hT : (Subalgebra.centralizer 𝕜 ({T} : Set (E →L[𝕜] E))).IsStronglyCompact) :
    T ≠ 0 := by
  intro h0; subst h0
  have htop : Subalgebra.centralizer 𝕜 ({(0 : E →L[𝕜] E)} : Set (E →L[𝕜] E)) = ⊤ := by
    ext R; simp [Subalgebra.mem_centralizer_iff]
  rw [htop] at hT
  exact not_isStronglyCompact_top_of_not_finiteDimensional hinf hT

end StronglyCompact

section Localizing

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A unital subalgebra `𝒜` of `E →L[𝕜] E` is *localizing* if there exist a center `x₀ : E` and
radius `0 < r < ‖x₀‖` (so the closed ball `B = closedBall x₀ r` has nonempty interior and does not
contain `0`) such that every sequence `(xₙ)` in `B` has a subsequence `(x_{φ(j)})` and a sequence
`(Rⱼ)` in `𝒜` with `‖Rⱼ‖ ≤ 1` for which `Rⱼ (x_{φ(j)})` converges in norm to a nonzero vector. -/
def IsLocalizing (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) : Prop :=
  ∃ (x₀ : E) (r : ℝ), 0 < r ∧ r < ‖x₀‖ ∧
    ∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall x₀ r) →
      ∃ (φ : ℕ → ℕ) (R : ℕ → E →L[𝕜] E),
        StrictMono φ ∧ (∀ j, R j ∈ 𝒜 ∧ ‖R j‖ ≤ 1) ∧
        ∃ z : E, z ≠ 0 ∧ Filter.Tendsto (fun j ↦ R j (x (φ j))) Filter.atTop (𝓝 z)

/-- Definitional unfolding of `Subalgebra.IsLocalizing`. -/
lemma isLocalizing_def (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) :
    𝒜.IsLocalizing ↔
      ∃ (x₀ : E) (r : ℝ), 0 < r ∧ r < ‖x₀‖ ∧
        ∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall x₀ r) →
          ∃ (φ : ℕ → ℕ) (R : ℕ → E →L[𝕜] E),
            StrictMono φ ∧ (∀ j, R j ∈ 𝒜 ∧ ‖R j‖ ≤ 1) ∧
            ∃ z : E, z ≠ 0 ∧ Filter.Tendsto (fun j ↦ R j (x (φ j))) Filter.atTop (𝓝 z) :=
  Iff.rfl

/-- Characterization of `Subalgebra.IsLocalizing`. -/
@[simp, grind =]
lemma isLocalizing_iff (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) :
    𝒜.IsLocalizing ↔
      ∃ (x₀ : E) (r : ℝ), 0 < r ∧ r < ‖x₀‖ ∧
        ∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall x₀ r) →
          ∃ (φ : ℕ → ℕ) (R : ℕ → E →L[𝕜] E),
            StrictMono φ ∧ (∀ j, R j ∈ 𝒜 ∧ ‖R j‖ ≤ 1) ∧
            ∃ z : E, z ≠ 0 ∧ Filter.Tendsto (fun j ↦ R j (x (φ j))) Filter.atTop (𝓝 z) :=
  Iff.rfl

/-- Any unital operator subalgebra containing a localizing subalgebra is itself localizing. -/
theorem IsLocalizing.mono {𝒜 ℬ : Subalgebra 𝕜 (E →L[𝕜] E)} (h𝒜 : 𝒜.IsLocalizing)
    (h𝒜ℬ : 𝒜 ≤ ℬ) : ℬ.IsLocalizing := by
  rcases h𝒜 with ⟨x₀, r, hr, hx₀, hloc⟩
  refine ⟨x₀, r, hr, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨φ, R, hφ, hR, z, hz0, hlim⟩ := hloc x hx
  exact ⟨φ, R, hφ, fun j ↦ ⟨h𝒜ℬ (hR j).1, (hR j).2⟩, z, hz0, hlim⟩

/-- Every unital operator subalgebra containing a nonzero compact operator is localizing. -/
theorem IsLocalizing.of_exists_isCompactOperator {𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)}
    (hK : ∃ K ∈ 𝒜, IsCompactOperator K ∧ K ≠ 0) : 𝒜.IsLocalizing := by
  rcases hK with ⟨K, hK_mem, hK_comp, hK0⟩
  have hK_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  let c : 𝕜 := (RCLike.ofReal ‖K‖)⁻¹
  let K₁ : E →L[𝕜] E := c • K
  have hK₁_comp : IsCompactOperator K₁ := hK_comp.smul c
  have hK₁_norm : ‖K₁‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hK_pos, inv_mul_cancel₀ hK_pos.ne']
  have hK₁_ne : K₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hK₁_norm; norm_num at hK₁_norm
  have hex : ∃ u : E, K₁ u ≠ 0 := by
    by_contra h; push Not at h
    exact hK₁_ne (ContinuousLinearMap.ext fun u ↦ by simpa using h u)
  obtain ⟨u, hu⟩ := hex
  have hKu_pos : 0 < ‖K₁ u‖ := norm_pos_iff.mpr hu
  let x₀ : E := (RCLike.ofReal (2 / ‖K₁ u‖) : 𝕜) • u
  have hK₁x₀ : ‖K₁ x₀‖ = 2 := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hKu_pos.ne']
  have hx₀_ge : 2 ≤ ‖x₀‖ := by simpa [hK₁_norm, hK₁x₀] using K₁.le_opNorm x₀
  let C : Set E := closure (K₁ '' Metric.closedBall x₀ 1)
  have hC_compact : IsCompact C :=
    hK₁_comp.isCompact_closure_image_of_bounded (f := K₁.toLinearMap) isBounded_closedBall
  have hC_ge_one : ∀ z ∈ C, 1 ≤ ‖z‖ := by
    have hsub : K₁ '' Metric.closedBall x₀ 1 ⊆ {z : E | 1 ≤ ‖z‖} := by
      rintro _ ⟨y, hy, rfl⟩
      have hy_dist : ‖y - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hdiff : ‖K₁ y - K₁ x₀‖ ≤ 1 := by
        rw [← map_sub]; exact (K₁.le_opNorm _).trans (by rw [hK₁_norm, one_mul]; exact hy_dist)
      have htri : ‖K₁ x₀‖ - ‖K₁ y‖ ≤ ‖K₁ y - K₁ x₀‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      change (1 : ℝ) ≤ ‖K₁ y‖; linarith
    exact closure_minimal hsub (isClosed_le continuous_const continuous_norm)
  refine ⟨x₀, 1, zero_lt_one, by linarith, fun x hx ↦ ?_⟩
  obtain ⟨z, hzC, φ, hφ_mono, hlim⟩ :=
    hC_compact.tendsto_subseq (x := fun n ↦ K₁ (x n)) fun n ↦ subset_closure ⟨x n, hx n, rfl⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by have h1 := hC_ge_one z hzC; rw [h0, norm_zero] at h1; linarith
  exact ⟨φ, fun _ ↦ K₁, hφ_mono, fun _ ↦ ⟨𝒜.smul_mem hK_mem c, hK₁_norm.le⟩, z, hz0, hlim⟩

/-- On an infinite-dimensional normed space, the scalar subalgebra `⊥` (`𝕜 • 1`) is never
localizing. -/
theorem not_isLocalizing_bot_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ (⊥ : Subalgebra 𝕜 (E →L[𝕜] E)).IsLocalizing := by
  intro hloc
  have : Nontrivial E := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot; exact hinf inferInstance
  rcases hloc with ⟨x₀, r, hr, _, hseq⟩
  have hseq_cpt : IsSeqCompact (Metric.closedBall x₀ r) := by
    intro x hx
    obtain ⟨φ, R, hφ_mono, hR, z, hz0, hlim⟩ := hseq x hx
    have hc_exists : ∀ j, ∃ c : 𝕜, c • ContinuousLinearMap.id 𝕜 E = R j ∧ ‖c‖ ≤ 1 := by
      intro j
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hR j).1
      have halg : algebraMap 𝕜 (E →L[𝕜] E) c = c • ContinuousLinearMap.id 𝕜 E := by
        ext y; simp [ContinuousLinearMap.algebraMap_apply]
      have hle := (hR j).2
      rw [← hc, halg, norm_smul, ContinuousLinearMap.norm_id, mul_one] at hle
      exact ⟨c, hc, hle⟩
    choose c hc_eq hc_norm using hc_exists
    obtain ⟨c₀, _, ψ, hψ_mono, hc_lim⟩ := (isCompact_closedBall (0 : 𝕜) 1).tendsto_subseq fun j ↦
      (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hc_norm j))
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      have hnorm_lim : Tendsto (fun k ↦ ‖R (ψ k) (x (φ (ψ k)))‖) atTop (𝓝 ‖z‖) :=
        (hlim.comp hψ_mono.tendsto_atTop).norm
      have hbound : ∀ k, ‖R (ψ k) (x (φ (ψ k)))‖ ≤ ‖c (ψ k)‖ * (‖x₀‖ + r) := fun k ↦ by
        rw [← hc_eq (ψ k), smul_apply, ContinuousLinearMap.id_apply, norm_smul]
        have hx_norm : ‖x (φ (ψ k))‖ ≤ ‖x₀‖ + r := by
          have hd : dist (x (φ (ψ k))) x₀ ≤ r := Metric.mem_closedBall.mp (hx (φ (ψ k)))
          rw [dist_eq_norm] at hd
          linarith [norm_le_norm_sub_add (x (φ (ψ k))) x₀, norm_sub_rev (x (φ (ψ k))) x₀]
        gcongr
      have hle : ‖z‖ ≤ ‖c₀‖ * (‖x₀‖ + r) := le_of_tendsto_of_tendsto hnorm_lim
        ((hc_lim.norm).mul_const _) (Eventually.of_forall hbound)
      rw [h0, norm_zero, zero_mul] at hle
      exact hz0 (norm_le_zero_iff.mp hle)
    have hsub_lim : Tendsto (fun k ↦ x (φ (ψ k))) atTop (𝓝 (c₀⁻¹ • z)) := by
      refine ((hc_lim.inv₀ hc₀_ne).smul (hlim.comp hψ_mono.tendsto_atTop)).congr' ?_
      filter_upwards [hc_lim.eventually_ne hc₀_ne] with k hk
      change (c (ψ k))⁻¹ • R (ψ k) (x (φ (ψ k))) = x (φ (ψ k))
      change c (ψ k) ≠ 0 at hk
      rw [← hc_eq (ψ k), smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, inv_mul_cancel₀ hk, one_smul]
    exact ⟨c₀⁻¹ • z, isClosed_closedBall.mem_of_tendsto hsub_lim
      (Eventually.of_forall fun k ↦ hx (φ (ψ k))), φ ∘ ψ, hφ_mono.comp hψ_mono, hsub_lim⟩
  exact hinf (FiniteDimensional.of_isCompact_closedBall 𝕜 hr
    (isCompact_iff_isSeqCompact.mpr hseq_cpt))

/-- On a normed space of dimension strictly greater than `1` (in particular, any
infinite-dimensional normed space), the scalar subalgebra `⊥` (`𝕜 • 1`) is not transitive. -/
theorem not_isTransitive_bot_of_one_lt_rank (hdim : 1 < Module.rank 𝕜 E) :
    ¬ (⊥ : Subalgebra 𝕜 (E →L[𝕜] E)).IsTransitive := by
  intro hbot
  have : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    simp only [rank_subsingleton', not_lt_zero] at hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let M : Submodule 𝕜 E := Submodule.span 𝕜 {v}
  have hM_closed : IsClosed (M : Set E) := M.isClosed_of_finiteDimensional
  have hM_inv : ∀ a : (⊥ : Subalgebra 𝕜 (E →L[𝕜] E)),
      M ∈ Module.End.invtSubmodule (a : E →L[𝕜] E).toLinearMap := by
    intro a
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp a.property
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    change (a : E →L[𝕜] E) x ∈ M
    have halg : algebraMap 𝕜 (E →L[𝕜] E) c = c • ContinuousLinearMap.id 𝕜 E := by
      ext y
      simp [ContinuousLinearMap.algebraMap_apply]
    rw [← hc, halg, smul_apply, ContinuousLinearMap.id_apply]
    exact M.smul_mem c hx
  rcases (isTransitive_iff_forall_closed_invariant _).mp hbot M hM_closed hM_inv with
    hM_bot | hM_top
  · have hvM : v ∈ M := Submodule.subset_span (Set.mem_singleton v)
    rw [hM_bot, Submodule.mem_bot] at hvM
    exact hv hvM
  · have hrank : Module.rank 𝕜 E ≤ 1 := by
      have htop_eq : Module.rank 𝕜 (⊤ : Submodule 𝕜 E) = Module.rank 𝕜 E := by simp
      rw [← htop_eq, ← hM_top]
      exact (rank_span_le {v}).trans (by simp)
    exact not_lt_of_ge hrank hdim

private lemma one_lt_rank_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E) :
    1 < Module.rank 𝕜 E := by
  have haleph : ℵ₀ ≤ Module.rank 𝕜 E := by
    by_contra hlt
    exact hinf (Module.rank_lt_aleph0_iff.mp (not_le.mp hlt))
  exact lt_of_lt_of_le Cardinal.one_lt_aleph0 haleph

/-- On an infinite-dimensional normed space, the scalar subalgebra `⊥` (`𝕜 • 1`) is not
transitive. -/
theorem not_isTransitive_bot_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ (⊥ : Subalgebra 𝕜 (E →L[𝕜] E)).IsTransitive :=
  not_isTransitive_bot_of_one_lt_rank (one_lt_rank_of_not_finiteDimensional hinf)

end Localizing

section AdjointSubalgebra

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The *adjoint subalgebra* of a unital subalgebra `𝒜` of `E →L[𝕜] E`, consisting of all
continuous dual operators `ContinuousLinearMap.precomp 𝕜 R` for `R ∈ 𝒜`. Because `precomp` reverses
composition (`precomp (R₂ ∘ R₁) = precomp R₁ ∘ precomp R₂`), this image is closed under
multiplication as well as addition and scalar multiplication. -/
def adjointPrecomp (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) :
    Subalgebra 𝕜 (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) where
  carrier := {S | ∃ R ∈ 𝒜, ContinuousLinearMap.precomp 𝕜 R = S}
  mul_mem' := by
    rintro _ _ ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, rfl⟩
    refine ⟨R₂ * R₁, 𝒜.mul_mem hR₂ hR₁, ?_⟩
    exact ContinuousLinearMap.precomp_comp R₁ R₂
  one_mem' := ⟨1, 𝒜.one_mem, ContinuousLinearMap.precomp_id⟩
  add_mem' := by
    rintro _ _ ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, rfl⟩
    refine ⟨R₁ + R₂, 𝒜.add_mem hR₁ hR₂, ?_⟩
    ext f x
    simp
  zero_mem' := ⟨0, 𝒜.zero_mem, by ext f x; simp⟩
  algebraMap_mem' c := by
    refine ⟨algebraMap 𝕜 (E →L[𝕜] E) c, 𝒜.algebraMap_mem c, ?_⟩
    ext f x
    simp [ContinuousLinearMap.algebraMap_apply]

/-- Definitional unfolding of `Subalgebra.adjointPrecomp`. -/
lemma adjointPrecomp_def (𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)) :
    (𝒜.adjointPrecomp : Set (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) =
      {S | ∃ R ∈ 𝒜, ContinuousLinearMap.precomp 𝕜 R = S} :=
  rfl

/-- Membership characterization for `Subalgebra.adjointPrecomp`. -/
@[simp, grind =]
lemma mem_adjointPrecomp_iff {𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)}
    {S : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E} :
    S ∈ 𝒜.adjointPrecomp ↔ ∃ R ∈ 𝒜, ContinuousLinearMap.precomp 𝕜 R = S :=
  Iff.rfl

/-- If `R ∈ 𝒜`, then `ContinuousLinearMap.precomp 𝕜 R ∈ 𝒜.adjointPrecomp`. -/
lemma precomp_mem_adjointPrecomp {𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)} {R : E →L[𝕜] E} (hR : R ∈ 𝒜) :
    ContinuousLinearMap.precomp 𝕜 R ∈ 𝒜.adjointPrecomp :=
  ⟨R, hR, rfl⟩

/-- `Subalgebra.adjointPrecomp` is monotone with respect to subalgebra inclusion. -/
theorem adjointPrecomp_mono {𝒜 ℬ : Subalgebra 𝕜 (E →L[𝕜] E)} (h𝒜ℬ : 𝒜 ≤ ℬ) :
    𝒜.adjointPrecomp ≤ ℬ.adjointPrecomp := by
  rintro S ⟨R, hR, rfl⟩
  exact ⟨R, h𝒜ℬ hR, rfl⟩

/-- The adjoint subalgebra of a commutant is contained in the commutant of the adjoints. -/
theorem adjointPrecomp_centralizer_le (s : Set (E →L[𝕜] E)) :
    (Subalgebra.centralizer 𝕜 s).adjointPrecomp ≤
      Subalgebra.centralizer 𝕜 (ContinuousLinearMap.precomp 𝕜 '' s) := by
  rintro _ ⟨R, hR, rfl⟩
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨T, hTs, rfl⟩
  have hRT : R * T = T * R := (hR T hTs).symm
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.precomp_comp, ← ContinuousLinearMap.precomp_comp,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hRT]

end AdjointSubalgebra

section AdjointRCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma precomp_injective :
    Function.Injective (ContinuousLinearMap.precomp 𝕜 :
      (E →L[𝕜] E) → (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) := by
  intro T₁ T₂ h
  exact ContinuousLinearMap.precompLinearIsometry.injective
    (by simpa only [ContinuousLinearMap.precompLinearIsometry_apply] using h)

/-- Over `ℝ` or `ℂ`, `ContinuousLinearMap.precomp 𝕜` is injective, so `precomp 𝕜 R` belongs to
`𝒜.adjointPrecomp` if and only if `R ∈ 𝒜`. -/
lemma precomp_mem_adjointPrecomp_iff {𝒜 : Subalgebra 𝕜 (E →L[𝕜] E)} {R : E →L[𝕜] E} :
    ContinuousLinearMap.precomp 𝕜 R ∈ 𝒜.adjointPrecomp ↔ R ∈ 𝒜 := by
  refine ⟨?_, precomp_mem_adjointPrecomp⟩
  rintro ⟨R', hR', hEq⟩
  rwa [← precomp_injective hEq]

/-- The adjoint subalgebra `(⊤ : Subalgebra 𝕜 (E →L[𝕜] E)).adjointPrecomp` is always transitive,
using rank-one operators `g.smulRight x₀`. -/
theorem adjointPrecomp_top_isTransitive :
    (⊤ : Subalgebra 𝕜 (E →L[𝕜] E)).adjointPrecomp.IsTransitive := by
  rw [isTransitive_iff]
  intro f hf
  apply Function.Surjective.denseRange
  intro g
  have hex : ∃ x₀ : E, f x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (ContinuousLinearMap.ext fun x ↦ h x)
  obtain ⟨x₀, hx₀⟩ := hex
  let x₁ : E := (f x₀)⁻¹ • x₀
  have hx₁ : f x₁ = 1 := by simp [x₁, inv_mul_cancel₀ hx₀]
  let R : E →L[𝕜] E := g.smulRight x₁
  refine ⟨⟨ContinuousLinearMap.precomp 𝕜 R, precomp_mem_adjointPrecomp trivial⟩, ?_⟩
  ext y
  simp [R, hx₁]

/-- A unital subalgebra `ℬ` of `StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E` is *weak-\* operator
closed* (`W*OT`-closed) if its image in `ContinuousLinearMapPointwiseWeakStar 𝕜 E` is closed. -/
def IsWStarOTClosed (ℬ : Subalgebra 𝕜 (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) : Prop :=
  IsClosed (ContinuousLinearMapPointwiseWeakStar.ofCLM ''
    (ℬ : Set (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)))

/-- Definitional unfolding of `Subalgebra.IsWStarOTClosed`. -/
lemma isWStarOTClosed_def (ℬ : Subalgebra 𝕜 (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) :
    ℬ.IsWStarOTClosed ↔
      IsClosed (ContinuousLinearMapPointwiseWeakStar.ofCLM ''
        (ℬ : Set (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E))) :=
  Iff.rfl

/-- Characterization of `Subalgebra.IsWStarOTClosed`. -/
@[simp, grind =]
lemma isWStarOTClosed_iff (ℬ : Subalgebra 𝕜 (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) :
    ℬ.IsWStarOTClosed ↔
      IsClosed (ContinuousLinearMapPointwiseWeakStar.ofCLM ''
        (ℬ : Set (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E))) :=
  Iff.rfl

/-- The full dual-operator algebra `⊤` is weak-\* operator closed. -/
theorem isWStarOTClosed_top :
    (⊤ : Subalgebra 𝕜 (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)).IsWStarOTClosed := by
  have himg : ContinuousLinearMapPointwiseWeakStar.ofCLM ''
      ((⊤ : Subalgebra 𝕜 (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) :
        Set (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) = Set.univ := by
    ext P
    simp only [Set.mem_image, SetLike.mem_coe, Algebra.mem_top, true_and, Set.mem_univ, iff_true]
    exact ⟨P.toCLM, rfl⟩
  rw [isWStarOTClosed_iff, himg]
  exact isClosed_univ

/-- For any set `s` of operators on `E`, the centralizer of `ContinuousLinearMap.precomp 𝕜 '' s`
in `StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E` is weak-\* operator closed. -/
theorem isWStarOTClosed_centralizer_precomp_image (s : Set (E →L[𝕜] E)) :
    (Subalgebra.centralizer 𝕜 (ContinuousLinearMap.precomp 𝕜 '' s)).IsWStarOTClosed := by
  let S : Set (ContinuousLinearMapPointwiseWeakStar 𝕜 E) :=
    ⋂ (T ∈ s) (f : StrongDual 𝕜 E) (x : E),
      {P : ContinuousLinearMapPointwiseWeakStar 𝕜 E |
        P.toCLM (ContinuousLinearMap.precomp 𝕜 T f) x = P.toCLM f (T x)}
  have himg : ContinuousLinearMapPointwiseWeakStar.ofCLM ''
      ((Subalgebra.centralizer 𝕜 (ContinuousLinearMap.precomp 𝕜 '' s) :
        Subalgebra 𝕜 (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) :
        Set (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) = S := by
    ext P
    simp only [Set.mem_image, SetLike.mem_coe, Subalgebra.mem_centralizer_iff, S, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, hA, rfl⟩ T hTs f x
      have hAT := hA (ContinuousLinearMap.precomp 𝕜 T) ⟨T, hTs, rfl⟩
      exact (DFunLike.congr_fun (DFunLike.congr_fun hAT f) x).symm
    · intro hP
      refine ⟨P.toCLM, ?_, rfl⟩
      rintro _ ⟨T, hTs, rfl⟩
      ext f x
      exact (hP T hTs f x).symm
  rw [isWStarOTClosed_iff, himg]
  refine isClosed_biInter fun T _ ↦ isClosed_iInter fun f ↦ isClosed_iInter fun x ↦ ?_
  exact isClosed_eq
    (ContinuousLinearMapPointwiseWeakStar.continuous_apply_eval
      (ContinuousLinearMap.precomp 𝕜 T f) x)
    (ContinuousLinearMapPointwiseWeakStar.continuous_apply_eval f (T x))

/-- For any operator `T : E →L[𝕜] E`, the centralizer of `{ContinuousLinearMap.precomp 𝕜 T}` is
always weak-\* operator closed. -/
theorem isWStarOTClosed_centralizer_precomp (T : E →L[𝕜] E) :
    (Subalgebra.centralizer 𝕜 ({ContinuousLinearMap.precomp 𝕜 T} :
      Set (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E))).IsWStarOTClosed := by
  simpa using isWStarOTClosed_centralizer_precomp_image ({T} : Set (E →L[𝕜] E))

end AdjointRCLike

section LomonosovRadjaviTroitsky

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Lomonosov–Radjavi–Troitsky scaling lemma**: if `ℛ` is a transitive unital subalgebra of
`E →L[ℂ] E` satisfying the localizing sequence property on a closed ball `closedBall x₀ r₀`
with `0 < r₀ < ‖x₀‖`, and `T` is a nonzero operator commuting with `ℛ`, then there exists a
positive scalar `r > 0` such that for every `x ∈ closedBall x₀ r₀` there is `R ∈ ℛ` with
`‖R‖ ≤ 1` and `r • R (T x) ∈ closedBall x₀ r₀`. -/
theorem exists_pos_inter_smul_closedBall_image_nonempty_of_isTransitive_of_isLocalizing
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)} (hℛ_tr : ℛ.IsTransitive)
    {x₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hloc : ∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall x₀ r₀) →
      ∃ (φ : ℕ → ℕ) (R : ℕ → E →L[ℂ] E),
        StrictMono φ ∧ (∀ j, R j ∈ ℛ ∧ ‖R j‖ ≤ 1) ∧
        ∃ z : E, z ≠ 0 ∧ Filter.Tendsto (fun j ↦ R j (x (φ j))) Filter.atTop (𝓝 z))
    {T : E →L[ℂ] E} (hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E)))
    (hT0 : T ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.closedBall x₀ r₀,
      ∃ R ∈ ℛ, ‖R‖ ≤ 1 ∧ r • R (T x) ∈ Metric.closedBall x₀ r₀ := by
  have hT_inj : Function.Injective T := by
    let kerT : Submodule ℂ E := LinearMap.ker T.toLinearMap
    have hkerT_closed : IsClosed (kerT : Set E) := isClosed_singleton.preimage T.continuous
    have hkerT_inv : ∀ a : ℛ, kerT ∈ Module.End.invtSubmodule (a : E →L[ℂ] E).toLinearMap := by
      intro a
      rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
      intro x hx
      have hTx : T x = 0 := by simpa [kerT] using hx
      have hcomm := DFunLike.congr_fun (hT_comm (a : E →L[ℂ] E) a.property) x
      change (T * (a : E →L[ℂ] E)) x = 0
      rw [← hcomm]
      change (a : E →L[ℂ] E) (T x) = 0
      rw [hTx, map_zero]
    rcases (isTransitive_iff_forall_closed_invariant ℛ).mp hℛ_tr kerT hkerT_closed hkerT_inv with
      hbot | htop
    · exact LinearMap.ker_eq_bot.mp hbot
    · exact absurd (ContinuousLinearMap.ext fun x ↦
        by simpa [kerT] using (htop ▸ Submodule.mem_top : x ∈ kerT)) hT0
  by_contra hno; push Not at hno
  choose x hx_ball hx_bad using fun n : ℕ ↦ hno ((n : ℝ) + 1) (by positivity)
  have hnorm_ge : ∀ (n : ℕ) (S : E →L[ℂ] E),
      S ∈ ℛ → S (T (x n)) ∈ Metric.closedBall x₀ r₀ → (n : ℝ) + 1 < ‖S‖ := by
    intro n S hS_mem hST_mem
    by_contra hle; push Not at hle
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let R : E →L[ℂ] E := ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • S
    have hR_norm : ‖R‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      calc ((n : ℝ) + 1)⁻¹ * ‖S‖ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) := by gcongr
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hR_mem_ball : ((n : ℝ) + 1) • R (T (x n)) ∈ Metric.closedBall x₀ r₀ := by
      have heq : ((n : ℝ) + 1) • R (T (x n)) = S (T (x n)) := by
        simp only [R, smul_apply, Complex.coe_smul, smul_smul]
        rw [mul_inv_cancel₀ hpos.ne', one_smul]
      rwa [heq]
    exact hx_bad n R (ℛ.smul_mem hS_mem _) hR_norm hR_mem_ball
  obtain ⟨φ, R, hφ_mono, hR, z, hz0, hlim⟩ := hloc x hx_ball
  have hlim_T : Tendsto (fun j ↦ R j (T (x (φ j)))) atTop (𝓝 (T z)) :=
    (T.continuous.continuousAt.tendsto.comp hlim).congr fun j ↦
      (DFunLike.congr_fun (hT_comm (R j) (hR j).1) (x (φ j))).symm
  have hTz0 : T z ≠ 0 := fun h ↦ hz0 (hT_inj (by simpa using h))
  obtain ⟨⟨S, hS_mem⟩, hSTz⟩ :=
    ((isTransitive_iff ℛ).mp hℛ_tr (T z) hTz0).exists_mem_open isOpen_ball ⟨x₀, mem_ball_self hr₀⟩
  have hS_lim : Tendsto (fun j ↦ S (R j (T (x (φ j))))) atTop (𝓝 (S (T z))) :=
    S.continuous.continuousAt.tendsto.comp hlim_T
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hS_lim.eventually (isOpen_ball.mem_nhds hSTz))
  obtain ⟨j, hj₁, hj₂⟩ := exists_ge_of_linear j₀ ⌈‖S‖⌉₊
  have hlt : (φ j : ℝ) + 1 < ‖S * R j‖ :=
    hnorm_ge (φ j) (S * R j) (ℛ.mul_mem hS_mem (hR j).1) (ball_subset_closedBall (hj₀ j hj₁))
  have hle : ‖S * R j‖ ≤ ‖S‖ := (ContinuousLinearMap.opNorm_comp_le S (R j)).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hR j).2 (norm_nonneg S))
  have hj_le_phi : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ_mono.id_le j
  have hS_le : ‖S‖ ≤ (j : ℝ) := (Nat.le_ceil ‖S‖).trans (by exact_mod_cast hj₂)
  linarith

/-- Convenience wrapper for the scaling lemma taking `ℛ.IsLocalizing` directly. -/
theorem exists_closedBall_smul_apply_mem_of_isTransitive_of_isLocalizing
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)} (hℛ_tr : ℛ.IsTransitive) (hℛ_loc : ℛ.IsLocalizing)
    {T : E →L[ℂ] E} (hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E)))
    (hT0 : T ≠ 0) :
    ∃ (x₀ : E) (r₀ r : ℝ), 0 < r₀ ∧ r₀ < ‖x₀‖ ∧ 0 < r ∧
      ∀ x ∈ Metric.closedBall x₀ r₀,
        ∃ R ∈ ℛ, ‖R‖ ≤ 1 ∧ r • R (T x) ∈ Metric.closedBall x₀ r₀ := by
  rcases hℛ_loc with ⟨x₀, r₀, hr₀, hx₀, hloc⟩
  obtain ⟨r, hr, hball⟩ :=
    exists_pos_inter_smul_closedBall_image_nonempty_of_isTransitive_of_isLocalizing
      hℛ_tr hr₀ hloc hT_comm hT0
  exact ⟨x₀, r₀, r, hr₀, hx₀, hr, hball⟩

/-- **Lomonosov–Radjavi–Troitsky fixed-point theorem**: if `ℛ` is a strongly compact unital
subalgebra of `E →L[ℂ] E` such that `ℛ.adjointPrecomp` is transitive, localizing, and weak-\*
operator closed, then for every nonzero operator `T` commuting with `ℛ`, there exist `R ∈ ℛ` and
a nonzero functional `xStar : StrongDual ℂ E` satisfying
`(precomp ℂ R) ((precomp ℂ T) xStar) = xStar`. -/
theorem exists_precomp_comp_apply_eq_self_of_isStronglyCompact
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)}
    (hℛ_sc : ℛ.IsStronglyCompact)
    (hℛ_tr : ℛ.adjointPrecomp.IsTransitive)
    (hℛ_loc : ℛ.adjointPrecomp.IsLocalizing)
    (hℛ_wstar : ℛ.adjointPrecomp.IsWStarOTClosed)
    {T : E →L[ℂ] E} (hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E)))
    (hT0 : T ≠ 0) :
    ∃ R ∈ ℛ, ∃ xStar : StrongDual ℂ E, xStar ≠ 0 ∧
      ContinuousLinearMap.precomp ℂ R (ContinuousLinearMap.precomp ℂ T xStar) = xStar := by
  let TStar : StrongDual ℂ E →L[ℂ] StrongDual ℂ E := ContinuousLinearMap.precomp ℂ T
  have hTStar_ne : TStar ≠ 0 := by
    intro h0
    apply hT0
    apply precomp_injective
    calc ContinuousLinearMap.precomp ℂ T = TStar := rfl
      _ = 0 := h0
      _ = ContinuousLinearMap.precomp ℂ 0 := by ext f x; simp
  have hTStar_comm : TStar ∈ Subalgebra.centralizer ℂ (ℛ.adjointPrecomp : Set _) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨R, hR, rfl⟩
    have hRT : R * T = T * R := hT_comm R hR
    change (ContinuousLinearMap.precomp ℂ R).comp TStar =
      TStar.comp (ContinuousLinearMap.precomp ℂ R)
    rw [← ContinuousLinearMap.precomp_comp, ← ContinuousLinearMap.precomp_comp]
    exact congrArg (ContinuousLinearMap.precomp ℂ) hRT.symm
  rcases hℛ_loc with ⟨x₀, r₀, hr₀, hx₀, hloc⟩
  obtain ⟨r, hr, hscale⟩ :=
    exists_pos_inter_smul_closedBall_image_nonempty_of_isTransitive_of_isLocalizing
      hℛ_tr hr₀ hloc hTStar_comm hTStar_ne
  let K : Set (WeakDual ℂ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall x₀ r₀
  have hK_ne : K.Nonempty := ⟨StrongDual.toWeakDual x₀, by
    change WeakDual.toStrongDual (StrongDual.toWeakDual x₀) ∈ Metric.closedBall x₀ r₀
    simpa only [StrongDual.toStrongDual_toWeakDual] using Metric.mem_closedBall_self hr₀.le⟩
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall x₀ r₀
  have hK_conv : Convex ℝ K := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change WeakDual.toStrongDual (a • y₁ + b • y₂) ∈ Metric.closedBall x₀ r₀
    have htoS : WeakDual.toStrongDual (a • y₁ + b • y₂) =
        a • WeakDual.toStrongDual y₁ + b • WeakDual.toStrongDual y₂ := by
      apply ContinuousLinearMap.ext
      intro z
      change (a • y₁) z + (b • y₂) z = a • (y₁ z) + b • (y₂ z)
      rfl
    rw [htoS]
    exact (convex_closedBall x₀ r₀) hy₁ hy₂ ha hb hab
  let Φ : WeakDual ℂ E → Set (WeakDual ℂ E) := fun w ↦
    {y : WeakDual ℂ E | y ∈ K ∧ ∃ R ∈ ℛ, ‖R‖ ≤ 1 ∧
      WeakDual.toStrongDual y =
        r • ContinuousLinearMap.precomp ℂ R (TStar (WeakDual.toStrongDual w))}
  have hΦ_sub : ∀ w ∈ K, Φ w ⊆ K := fun _ _ _ hy ↦ hy.1
  have hΦ_ne : ∀ w ∈ K, (Φ w).Nonempty := by
    intro w hw
    obtain ⟨S, hS_mem, hS_norm, hS_ball⟩ := hscale (WeakDual.toStrongDual w) hw
    rcases (mem_adjointPrecomp_iff.mp hS_mem) with ⟨R, hR_mem, rfl⟩
    have hR_norm : ‖R‖ ≤ 1 := by simpa only [ContinuousLinearMap.norm_precomp] using hS_norm
    refine ⟨StrongDual.toWeakDual
      (r • ContinuousLinearMap.precomp ℂ R (TStar (WeakDual.toStrongDual w))),
      hS_ball, R, hR_mem, hR_norm, ?_⟩
    exact StrongDual.toStrongDual_toWeakDual _
  have hΦ_conv : ∀ w ∈ K, Convex ℝ (Φ w) := by
    intro w _ y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨hK_conv hy₁.1 hy₂.1 ha hb hab, ?_⟩
    rcases hy₁.2 with ⟨R₁, hR₁_mem, hR₁_norm, hR₁_eq⟩
    rcases hy₂.2 with ⟨R₂, hR₂_mem, hR₂_norm, hR₂_eq⟩
    let R : E →L[ℂ] E := (a : ℂ) • R₁ + (b : ℂ) • R₂
    refine ⟨R, ℛ.add_mem (ℛ.smul_mem hR₁_mem _) (ℛ.smul_mem hR₂_mem _), ?_, ?_⟩
    · calc ‖R‖ ≤ ‖(a : ℂ) • R₁‖ + ‖(b : ℂ) • R₂‖ := norm_add_le _ _
        _ = a * ‖R₁‖ + b * ‖R₂‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith
    · have hpre : (ContinuousLinearMap.precomp ℂ R : StrongDual ℂ E →L[ℂ] StrongDual ℂ E) =
          (a : ℂ) • (ContinuousLinearMap.precomp ℂ R₁ : StrongDual ℂ E →L[ℂ] StrongDual ℂ E) +
          (b : ℂ) • (ContinuousLinearMap.precomp ℂ R₂ : StrongDual ℂ E →L[ℂ] StrongDual ℂ E) := by
        ext f x
        simp [R]
      have htoS : WeakDual.toStrongDual (a • y₁ + b • y₂) =
          a • WeakDual.toStrongDual y₁ + b • WeakDual.toStrongDual y₂ := by
        apply ContinuousLinearMap.ext
        intro z
        change (a • y₁) z + (b • y₂) z = a • (y₁ z) + b • (y₂ z)
        rfl
      have hsmul (t : ℝ) (v : StrongDual ℂ E) : t • v = (t : ℂ) • v := by
        apply ContinuousLinearMap.ext
        intro z
        change t • v z = (t : ℂ) * v z
        exact Complex.real_smul
      have hr_comm (t : ℝ) (v : StrongDual ℂ E) :
          (t : ℂ) • (r • v) = r • ((t : ℂ) • v) := by
        apply ContinuousLinearMap.ext
        intro z
        change (t : ℂ) * (r • v z) = r • ((t : ℂ) * v z)
        rw [Complex.real_smul, Complex.real_smul]
        ring
      rw [htoS, hR₁_eq, hR₂_eq, hpre]
      simp only [add_apply, smul_apply, smul_add]
      rw [hsmul a, hsmul b, hr_comm a, hr_comm b]
  have hΦ_closed : HasClosedGraphOn K Φ := by
    let L : Set (E →Lₚₜ[ℂ] E) :=
      closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E ''
        ((ℛ : Set (E →L[ℂ] E)) ∩ Metric.closedBall 0 1))
    have : CompactSpace L := isCompact_iff_compactSpace.mp hℛ_sc
    let toCLM : (E →Lₚₜ[ℂ] E) → (E →L[ℂ] E) :=
      (UniformConvergenceCLM.ofFun (RingHom.id ℂ) E _).symm
    have hL_precomp : ∀ P ∈ L, ContinuousLinearMap.precomp ℂ (toCLM P) ∈ ℛ.adjointPrecomp := by
      intro P hP
      let adj : (E →Lₚₜ[ℂ] E) → ContinuousLinearMapPointwiseWeakStar ℂ E :=
        fun Q ↦ ContinuousLinearMapPointwiseWeakStar.ofCLM (ContinuousLinearMap.precomp ℂ (toCLM Q))
      have hadj_cont : Continuous adj := by
        refine ContinuousLinearMapPointwiseWeakStar.continuous_of_continuous_apply_eval fun f x ↦ ?_
        have heval : (fun Q : E →Lₚₜ[ℂ] E ↦ (adj Q).toCLM f x) = fun Q ↦ f (Q x) := by
          ext Q
          rfl
        rw [heval]
        exact f.continuous.comp (continuous_eval_const x)
      have hsub : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E ''
          ((ℛ : Set (E →L[ℂ] E)) ∩ Metric.closedBall 0 1) ⊆
          adj ⁻¹' (ContinuousLinearMapPointwiseWeakStar.ofCLM ''
            (ℛ.adjointPrecomp : Set (StrongDual ℂ E →L[ℂ] StrongDual ℂ E))) := by
        rintro _ ⟨R, ⟨hR, _⟩, rfl⟩
        exact ⟨ContinuousLinearMap.precomp ℂ R, precomp_mem_adjointPrecomp hR, rfl⟩
      have hmem := closure_minimal hsub (hℛ_wstar.preimage hadj_cont) hP
      rcases hmem with ⟨S, hS_mem, hS_eq⟩
      have hEq : S = ContinuousLinearMap.precomp ℂ (toCLM P) :=
        congrArg ContinuousLinearMapPointwiseWeakStar.toCLM hS_eq
      rwa [← hEq]
    let S : Set ((K × K) × L) :=
      ⋂ x : E, {q : (K × K) × L |
        (q.1.2 : WeakDual ℂ E) x =
          (r : ℂ) * (q.1.1 : WeakDual ℂ E) (T ((q.2 : E →Lₚₜ[ℂ] E) x))}
    have hS_closed : IsClosed S := by
      refine isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
      · exact WeakDual.continuous_eval
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)) x
      · refine continuous_const.mul ?_
        rw [continuous_iff_continuousAt]
        intro ⟨⟨⟨w₀, hw₀K⟩, y₀⟩, P₀⟩
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        let M : ℝ := ‖x₀‖ + r₀
        have hM_nonneg : 0 ≤ M := (norm_nonneg x₀).trans (le_add_of_nonneg_right hr₀.le)
        let δ : ℝ := ε / (2 * (M * ‖T‖ + 1))
        have hδ : 0 < δ := by positivity
        have hP₀_nhds : {q : (K × K) × L | ‖(q.2 : E →Lₚₜ[ℂ] E) x - (P₀ : E →Lₚₜ[ℂ] E) x‖ < δ} ∈
            𝓝 ((⟨w₀, hw₀K⟩, y₀), P₀) := by
          have hevalP : Continuous fun q : (K × K) × L ↦ (q.2 : E →Lₚₜ[ℂ] E) x :=
            (continuous_eval_const x).comp (continuous_subtypeVal.comp continuous_snd)
          exact (isOpen_lt ((hevalP.sub continuous_const).norm) continuous_const).mem_nhds
            (by simpa [sub_self, norm_zero] using hδ)
        have hw₀_nhds : {q : (K × K) × L |
            ‖(q.1.1 : WeakDual ℂ E) (T ((P₀ : E →Lₚₜ[ℂ] E) x)) -
              w₀ (T ((P₀ : E →Lₚₜ[ℂ] E) x))‖ < ε / 2} ∈ 𝓝 ((⟨w₀, hw₀K⟩, y₀), P₀) := by
          have hevalW : Continuous fun q : (K × K) × L ↦
              (q.1.1 : WeakDual ℂ E) (T ((P₀ : E →Lₚₜ[ℂ] E) x)) :=
            WeakDual.continuous_eval
              (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))
              (T ((P₀ : E →Lₚₜ[ℂ] E) x))
          exact (isOpen_lt ((hevalW.sub continuous_const).norm) continuous_const).mem_nhds
            (by simpa [sub_self, norm_zero] using half_pos hε)
        filter_upwards [Filter.inter_mem hP₀_nhds hw₀_nhds] with ⟨⟨⟨w, hwK⟩, _⟩, P⟩ ⟨hP_lt, hw_lt⟩
        rw [dist_eq_norm]
        have hw_norm : ‖WeakDual.toStrongDual w‖ ≤ M := by
          have hball : dist (WeakDual.toStrongDual w) x₀ ≤ r₀ := Metric.mem_closedBall.mp hwK
          rw [dist_eq_norm] at hball
          have := norm_le_norm_sub_add (WeakDual.toStrongDual w) x₀
          linarith
        have h1 : ‖w (T ((P : E →Lₚₜ[ℂ] E) x)) - w (T ((P₀ : E →Lₚₜ[ℂ] E) x))‖ ≤
            (M * ‖T‖ + 1) * δ := by
          have hsub : w (T ((P : E →Lₚₜ[ℂ] E) x)) - w (T ((P₀ : E →Lₚₜ[ℂ] E) x)) =
              (WeakDual.toStrongDual w) (T ((P : E →Lₚₜ[ℂ] E) x - (P₀ : E →Lₚₜ[ℂ] E) x)) := by
            simp [WeakDual.toStrongDual_apply, map_sub]
          rw [hsub]
          calc ‖(WeakDual.toStrongDual w) (T ((P : E →Lₚₜ[ℂ] E) x - (P₀ : E →Lₚₜ[ℂ] E) x))‖
              ≤ ‖WeakDual.toStrongDual w‖ *
                  ‖T ((P : E →Lₚₜ[ℂ] E) x - (P₀ : E →Lₚₜ[ℂ] E) x)‖ :=
                (WeakDual.toStrongDual w).le_opNorm _
            _ ≤ M * (‖T‖ * ‖(P : E →Lₚₜ[ℂ] E) x - (P₀ : E →Lₚₜ[ℂ] E) x‖) := by
                gcongr
                exact T.le_opNorm _
            _ = (M * ‖T‖) * ‖(P : E →Lₚₜ[ℂ] E) x - (P₀ : E →Lₚₜ[ℂ] E) x‖ := by ring
            _ ≤ (M * ‖T‖ + 1) * δ := by
                have hMT : M * ‖T‖ ≤ M * ‖T‖ + 1 := by linarith
                exact mul_le_mul hMT hP_lt.le (norm_nonneg _) (by positivity)
        have h1' : (M * ‖T‖ + 1) * δ = ε / 2 := by
          simp only [δ]
          field_simp
        rw [h1'] at h1
        calc ‖w (T ((P : E →Lₚₜ[ℂ] E) x)) - w₀ (T ((P₀ : E →Lₚₜ[ℂ] E) x))‖
            ≤ ‖w (T ((P : E →Lₚₜ[ℂ] E) x)) - w (T ((P₀ : E →Lₚₜ[ℂ] E) x))‖ +
                ‖w (T ((P₀ : E →Lₚₜ[ℂ] E) x)) - w₀ (T ((P₀ : E →Lₚₜ[ℂ] E) x))‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 hw_lt
          _ = ε := add_halves ε
    have heq : Prod.fst '' S = correspondenceSubspaceGraph K Φ := by
      ext ⟨w, y⟩
      rw [mem_correspondenceSubspaceGraph_iff]
      constructor
      · rintro ⟨⟨⟨w', y'⟩, P⟩, hq, hfst⟩
        have hw' : w' = w := congrArg Prod.fst hfst
        have hy' : y' = y := congrArg Prod.snd hfst
        rw [hw', hy'] at hq
        simp only [S, Set.mem_iInter, Set.mem_ofPred_eq] at hq
        refine ⟨y.property, ?_⟩
        obtain ⟨R, hR_mem, hR_eq⟩ := mem_adjointPrecomp_iff.mp (hL_precomp P.val P.property)
        have hR_norm : ‖R‖ ≤ 1 := by
          rw [← ContinuousLinearMap.norm_precomp (𝕜 := ℂ) R, hR_eq,
            ContinuousLinearMap.norm_precomp]
          exact norm_le_one_of_mem_closure_sot_unitBall P.property
        refine ⟨R, hR_mem, hR_norm, ?_⟩
        ext x
        have hqx := hq x
        change WeakDual.toStrongDual (y : WeakDual ℂ E) x =
          (r : ℂ) * WeakDual.toStrongDual (w : WeakDual ℂ E) (T (toCLM P.val x)) at hqx
        have hpre_x : ContinuousLinearMap.precomp ℂ R (TStar (WeakDual.toStrongDual w.val)) x =
            WeakDual.toStrongDual w.val (T (toCLM P.val x)) := by
          rw [hR_eq]
          rfl
        change WeakDual.toStrongDual (y : WeakDual ℂ E) x =
          (r • ContinuousLinearMap.precomp ℂ R (TStar (WeakDual.toStrongDual w.val))) x
        rw [smul_apply, hpre_x, Complex.real_smul]
        exact hqx
      · intro hyΦ
        rcases hyΦ.2 with ⟨R, hR_mem, hR_norm, hR_eq⟩
        let P : E →Lₚₜ[ℂ] E := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E R
        have hPL : P ∈ L := subset_closure ⟨R, ⟨hR_mem, by simpa using hR_norm⟩, rfl⟩
        refine ⟨((w, y), ⟨P, hPL⟩), ?_, rfl⟩
        simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
        intro x
        have hx := DFunLike.congr_fun hR_eq x
        change WeakDual.toStrongDual (y : WeakDual ℂ E) x =
          (r • ContinuousLinearMap.precomp ℂ R (TStar (WeakDual.toStrongDual (w : WeakDual ℂ E)))) x
          at hx
        change WeakDual.toStrongDual (y : WeakDual ℂ E) x = (r : ℂ) * (w : WeakDual ℂ E) (T (P x))
        rw [hx, smul_apply, Complex.real_smul]
        rfl
    rw [hasClosedGraphOn_iff, ← heq]
    exact isClosedMap_fst_of_compactSpace S hS_closed
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    inferInstanceAs <| LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E))
  let ιLM : WeakDual ℂ E →ₗ[ℝ] WeakDual ℝ E :=
    (WeakDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm.toLinearEquiv.toLinearMap
  obtain ⟨wStar, hwStar⟩ := exists_isKakutaniFixedPtOn_of_continuousOn_injOn
    hK_ne hK_cpt
    (WeakDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm.continuous.continuousOn
    (WeakDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm.injective.injOn
    (hK_conv.linear_image ιLM)
    hΦ_closed hΦ_ne hΦ_sub (fun w hw ↦ (hΦ_conv w hw).linear_image ιLM)
  rcases hwStar.mem_apply.2 with ⟨R₁, hR₁_mem, _, hR₁_eq⟩
  let xStar : StrongDual ℂ E := WeakDual.toStrongDual wStar
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have hball : (0 : StrongDual ℂ E) ∈ Metric.closedBall x₀ r₀ := h0 ▸ hwStar.mem
    rw [Metric.mem_closedBall, dist_zero_left] at hball
    linarith
  refine ⟨(r : ℂ) • R₁, ℛ.smul_mem hR₁_mem _, xStar, hxStar_ne, ?_⟩
  ext x
  have h1 := DFunLike.congr_fun hR₁_eq x
  simpa [xStar, TStar, Complex.coe_smul] using h1.symm

private lemma exists_nonscalar_lrt_witness [CompleteSpace E]
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)}
    (hℛ_sc : ℛ.IsStronglyCompact)
    (hℛ_tr : ℛ.adjointPrecomp.IsTransitive)
    (hℛ_loc : ℛ.adjointPrecomp.IsLocalizing)
    (hℛ_wstar : ℛ.adjointPrecomp.IsWStarOTClosed)
    {T : E →L[ℂ] E} (hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E)))
    (hscal : ∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ E) :
    ∃ (T₀ R : E →L[ℂ] E) (xStar : StrongDual ℂ E),
      R ∈ ℛ ∧ ¬ IsUnit T₀ ∧ T₀ * T = T * T₀ ∧ R * T₀ = T₀ * R ∧ xStar ≠ 0 ∧
        ContinuousLinearMap.precomp ℂ R (ContinuousLinearMap.precomp ℂ T₀ xStar) = xStar := by
  have : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hscal 0 (Subsingleton.elim _ _)
  have : Nontrivial (E →L[ℂ] E) := inferInstance
  obtain ⟨μ, hμ⟩ := spectrum.nonempty T
  let T₀ : E →L[ℂ] E := T - μ • ContinuousLinearMap.id ℂ E
  have hT₀_ne : T₀ ≠ 0 := fun h0 ↦ hscal μ (sub_eq_zero.mp h0)
  have hT₀_notUnit : ¬ IsUnit T₀ := by
    intro hu
    rw [spectrum.mem_iff] at hμ
    apply hμ
    rw [← IsUnit.neg_iff]
    have hneg : -(algebraMap ℂ (E →L[ℂ] E) μ - T) = T₀ := by
      ext x
      simp [T₀, ContinuousLinearMap.algebraMap_apply]
    rwa [hneg]
  have hT₀_comm : T₀ ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E)) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro R hR
    calc R * T₀ = R * T - R * (μ • ContinuousLinearMap.id ℂ E) := by simp [T₀, mul_sub]
      _ = T * R - (μ • ContinuousLinearMap.id ℂ E) * R := by
        rw [hT_comm R hR]
        congr 1
        ext x
        simp
      _ = T₀ * R := by simp [T₀, sub_mul]
  have hT₀T : T₀ * T = T * T₀ := by
    simp [T₀, mul_sub, sub_mul, ContinuousLinearMap.mul_def]
  obtain ⟨R, hR_mem, xStar, hxStar_ne, hfix⟩ :=
    exists_precomp_comp_apply_eq_self_of_isStronglyCompact
      hℛ_sc hℛ_tr hℛ_loc hℛ_wstar hT₀_comm hT₀_ne
  exact ⟨T₀, R, xStar, hR_mem, hT₀_notUnit, hT₀T, hT₀_comm R hR_mem, hxStar_ne, hfix⟩

/-- **Lomonosov–Radjavi–Troitsky dual invariant subspace theorem (rank > 1)**: under the
hypotheses of `exists_precomp_comp_apply_eq_self_of_isStronglyCompact` together with
`[CompleteSpace E]` and `1 < Module.rank ℂ E`, `ContinuousLinearMap.precomp ℂ T` admits a proper
nonzero closed invariant subspace in `StrongDual ℂ E`. -/
theorem exists_proper_nonzero_closed_invariant_precomp_of_isStronglyCompact_of_one_lt_rank
    [CompleteSpace E] (hdim : 1 < Module.rank ℂ E)
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)}
    (hℛ_sc : ℛ.IsStronglyCompact)
    (hℛ_tr : ℛ.adjointPrecomp.IsTransitive)
    (hℛ_loc : ℛ.adjointPrecomp.IsLocalizing)
    (hℛ_wstar : ℛ.adjointPrecomp.IsWStarOTClosed)
    {T : E →L[ℂ] E} (hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E))) :
    ∃ M : Submodule ℂ (StrongDual ℂ E), IsClosed (M : Set (StrongDual ℂ E)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule (ContinuousLinearMap.precomp ℂ T).toLinearMap := by
  have : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    simp only [rank_subsingleton', not_lt_zero] at hdim
  have hdual_nt : Nontrivial (StrongDual ℂ E) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨f, hf_norm, _⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
    exact ⟨⟨f, 0, fun h ↦ by simp [h] at hf_norm⟩⟩
  by_cases hscal : ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ E
  · rcases hscal with ⟨c, rfl⟩
    obtain ⟨xStar, hxStar⟩ := exists_ne (0 : StrongDual ℂ E)
    let M : Submodule ℂ (StrongDual ℂ E) := Submodule.span ℂ {xStar}
    refine ⟨M, M.isClosed_of_finiteDimensional, ?_, ?_, ?_⟩
    · intro hbot
      have hxM : xStar ∈ M := Submodule.subset_span (Set.mem_singleton xStar)
      rw [hbot, Submodule.mem_bot] at hxM
      exact hxStar hxM
    · intro htop
      have hker_ne : LinearMap.ker xStar.toLinearMap ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective xStar := LinearMap.ker_eq_bot.mp hbot
        have hle := LinearMap.lift_rank_le_of_injective xStar.toLinearMap hinj
        simp only [Module.rank_self, Cardinal.lift_one, Cardinal.lift_le_one_iff] at hle
        exact not_lt_of_ge hle hdim
      obtain ⟨v, hv_ker, hv0⟩ := (Submodule.ne_bot_iff _).mp hker_ne
      obtain ⟨g, _, hgv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv0)
      have hgM : g ∈ M := by simp [htop]
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hgM
      have hgv0 : g v = 0 := by
        have hxv : xStar v = 0 := by simpa using hv_ker
        simp [← ha, hxv]
      rw [hgv0] at hgv
      exact hv0 (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hgv.symm))
    · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
      intro f hf
      have heq : ContinuousLinearMap.precomp ℂ (c • ContinuousLinearMap.id ℂ E) f = c • f := by
        ext x
        simp
      change ContinuousLinearMap.precomp ℂ (c • ContinuousLinearMap.id ℂ E) f ∈ M
      rw [heq]
      exact M.smul_mem c hf
  · push Not at hscal
    obtain ⟨T₀, R, xStar, hR_mem, hT₀_notUnit, hT₀T, hRT₀_comm, hxStar_ne, hfix⟩ :=
      exists_nonscalar_lrt_witness hℛ_sc hℛ_tr hℛ_loc hℛ_wstar hT_comm hscal
    let A : StrongDual ℂ E →L[ℂ] StrongDual ℂ E :=
      (ContinuousLinearMap.precomp ℂ R).comp (ContinuousLinearMap.precomp ℂ T₀) -
      ContinuousLinearMap.id ℂ (StrongDual ℂ E)
    let M : Submodule ℂ (StrongDual ℂ E) := LinearMap.ker A.toLinearMap
    refine ⟨M, isClosed_singleton.preimage A.continuous, ?_, ?_, ?_⟩
    · intro hbot
      have hxM : xStar ∈ M := by
        change ContinuousLinearMap.precomp ℂ R (ContinuousLinearMap.precomp ℂ T₀ xStar) - xStar = 0
        rw [hfix, sub_self]
      rw [hbot, Submodule.mem_bot] at hxM
      exact hxStar_ne hxM
    · intro htop
      have hA0 : A = 0 :=
        ContinuousLinearMap.ext fun f ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : f ∈ M)
      have hpre_eq : (ContinuousLinearMap.precomp ℂ (T₀ * R) :
            StrongDual ℂ E →L[ℂ] StrongDual ℂ E) =
          ContinuousLinearMap.precomp ℂ (1 : E →L[ℂ] E) := by
        change (ContinuousLinearMap.precomp ℂ (T₀.comp R) :
            StrongDual ℂ E →L[ℂ] StrongDual ℂ E) =
          ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.id ℂ E)
        rw [ContinuousLinearMap.precomp_id, ContinuousLinearMap.precomp_comp]
        exact sub_eq_zero.mp hA0
      have hT₀R : T₀ * R = 1 := precomp_injective hpre_eq
      exact hT₀_notUnit ⟨⟨T₀, R, hT₀R, hRT₀_comm.trans hT₀R⟩, rfl⟩
    · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
      intro f hf
      have hf0 : A f = 0 := by simpa [M] using hf
      have hcommT : Commute (ContinuousLinearMap.precomp ℂ T) A := by
        let pT : StrongDual ℂ E →L[ℂ] StrongDual ℂ E := ContinuousLinearMap.precomp ℂ T
        let pR : StrongDual ℂ E →L[ℂ] StrongDual ℂ E := ContinuousLinearMap.precomp ℂ R
        let pT₀ : StrongDual ℂ E →L[ℂ] StrongDual ℂ E := ContinuousLinearMap.precomp ℂ T₀
        have hpreR : pT * pR = pR * pT := by
          change ContinuousLinearMap.precomp ℂ (R.comp T) = ContinuousLinearMap.precomp ℂ (T.comp R)
          rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hT_comm R hR_mem]
        have hpreT₀ : pT * pT₀ = pT₀ * pT := by
          change ContinuousLinearMap.precomp ℂ (T₀.comp T) =
            ContinuousLinearMap.precomp ℂ (T.comp T₀)
          rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hT₀T]
        change pT * (pR * pT₀ - 1) = (pR * pT₀ - 1) * pT
        rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hpreR, mul_assoc, hpreT₀,
          ← mul_assoc]
      change A (ContinuousLinearMap.precomp ℂ T f) = 0
      have hcomm_f : (ContinuousLinearMap.precomp ℂ T) (A f) =
          A ((ContinuousLinearMap.precomp ℂ T) f) :=
        DFunLike.congr_fun hcommT.eq f
      rw [← hcomm_f, hf0, map_zero]

/-- **Lomonosov–Radjavi–Troitsky dual invariant subspace theorem (infinite-dimensional case)**:
under the hypotheses of `exists_precomp_comp_apply_eq_self_of_isStronglyCompact` together with
`[CompleteSpace E]` and `¬ FiniteDimensional ℂ E`, `ContinuousLinearMap.precomp ℂ T` admits a
proper nonzero closed invariant subspace in `StrongDual ℂ E`. -/
theorem exists_proper_nonzero_closed_invariant_precomp_of_isStronglyCompact
    [CompleteSpace E] (hinf : ¬ FiniteDimensional ℂ E)
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)}
    (hℛ_sc : ℛ.IsStronglyCompact)
    (hℛ_tr : ℛ.adjointPrecomp.IsTransitive)
    (hℛ_loc : ℛ.adjointPrecomp.IsLocalizing)
    (hℛ_wstar : ℛ.adjointPrecomp.IsWStarOTClosed)
    {T : E →L[ℂ] E} (hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E))) :
    ∃ M : Submodule ℂ (StrongDual ℂ E), IsClosed (M : Set (StrongDual ℂ E)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule (ContinuousLinearMap.precomp ℂ T).toLinearMap :=
  exists_proper_nonzero_closed_invariant_precomp_of_isStronglyCompact_of_one_lt_rank
    (one_lt_rank_of_not_finiteDimensional hinf) hℛ_sc hℛ_tr hℛ_loc hℛ_wstar hT_comm

/-- **Lomonosov–Radjavi–Troitsky invariant subspace theorem (rank > 1)**: if `E` is a complex
Banach space with `1 < Module.rank ℂ E` and `ℛ` is a strongly compact unital subalgebra of
`E →L[ℂ] E` such that `ℛ.adjointPrecomp` is transitive, localizing, and weak-\* operator closed,
then every operator `T` commuting with `ℛ` admits a proper nonzero closed invariant subspace in
`E`. -/
theorem exists_proper_nonzero_closed_invariant_of_isStronglyCompact_of_one_lt_rank
    [CompleteSpace E] (hdim : 1 < Module.rank ℂ E)
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)}
    (hℛ_sc : ℛ.IsStronglyCompact)
    (hℛ_tr : ℛ.adjointPrecomp.IsTransitive)
    (hℛ_loc : ℛ.adjointPrecomp.IsLocalizing)
    (hℛ_wstar : ℛ.adjointPrecomp.IsWStarOTClosed)
    {T : E →L[ℂ] E} (hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E))) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule T.toLinearMap := by
  have : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    simp only [rank_subsingleton', not_lt_zero] at hdim
  by_cases hscal : ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ E
  · rcases hscal with ⟨c, rfl⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let M : Submodule ℂ E := Submodule.span ℂ {v}
    refine ⟨M, M.isClosed_of_finiteDimensional, ?_, ?_, ?_⟩
    · intro hbot
      have hvM : v ∈ M := Submodule.subset_span (Set.mem_singleton v)
      rw [hbot, Submodule.mem_bot] at hvM
      exact hv hvM
    · intro htop
      have hrank : Module.rank ℂ E ≤ 1 := by
        have htop_eq : Module.rank ℂ (⊤ : Submodule ℂ E) = Module.rank ℂ E := by simp
        rw [← htop_eq, ← htop]
        exact (rank_span_le {v}).trans (by simp)
      exact not_lt_of_ge hrank hdim
    · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
      intro x hx
      change c • x ∈ M
      exact M.smul_mem c hx
  · push Not at hscal
    obtain ⟨T₀, R, xStar, hR_mem, hT₀_notUnit, hT₀T, hRT₀_comm, hxStar_ne, hfix⟩ :=
      exists_nonscalar_lrt_witness hℛ_sc hℛ_tr hℛ_loc hℛ_wstar hT_comm hscal
    let B : E →L[ℂ] E := T₀ * R - 1
    let M : Submodule ℂ E := (LinearMap.range B.toLinearMap).topologicalClosure
    refine ⟨M, Submodule.isClosed_topologicalClosure _, ?_, ?_, ?_⟩
    · intro hbot
      have hB0 : B = 0 := ContinuousLinearMap.ext fun z ↦ by
        have hzM : B z ∈ M := Submodule.le_topologicalClosure _ ⟨z, rfl⟩
        rwa [hbot, Submodule.mem_bot] at hzM
      have hT₀R : T₀ * R = 1 := sub_eq_zero.mp hB0
      exact hT₀_notUnit ⟨⟨T₀, R, hT₀R, hRT₀_comm.trans hT₀R⟩, rfl⟩
    · intro htop
      have hex : ∃ v : E, xStar v ≠ 0 := by
        by_contra h; push Not at h; exact hxStar_ne (ContinuousLinearMap.ext h)
      obtain ⟨v, hv⟩ := hex
      have hker_closed : IsClosed (LinearMap.ker xStar.toLinearMap : Set E) :=
        isClosed_singleton.preimage xStar.continuous
      have hsub_ker : LinearMap.range B.toLinearMap ≤ LinearMap.ker xStar.toLinearMap := by
        rintro _ ⟨z, rfl⟩
        change xStar (B z) = 0
        have hcomp : xStar (B z) =
            (ContinuousLinearMap.precomp ℂ R (ContinuousLinearMap.precomp ℂ T₀ xStar) - xStar)
              z := by
          change xStar ((T₀ * R) z - z) = xStar (T₀ (R z)) - xStar z
          rw [map_sub]; rfl
        rw [hcomp, hfix, sub_self, zero_apply]
      have hM_le : M ≤ LinearMap.ker xStar.toLinearMap :=
        Submodule.topologicalClosure_minimal _ hsub_ker hker_closed
      exact hv (hM_le (htop ▸ Submodule.mem_top : v ∈ M))
    · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
      have hTB : T * B = B * T := by
        have hRT : R * T = T * R := hT_comm R hR_mem
        calc T * B = T * (T₀ * R) - T * 1 := by simp [B, mul_sub]
          _ = (T * T₀) * R - T := by rw [mul_assoc, mul_one]
          _ = (T₀ * T) * R - T := by rw [hT₀T]
          _ = T₀ * (R * T) - T := by rw [mul_assoc, hRT]
          _ = (T₀ * R - 1) * T := by simp [sub_mul, ← mul_assoc]
      have hcomap_closed : IsClosed (M.comap T.toLinearMap : Set E) :=
        (Submodule.isClosed_topologicalClosure _).preimage T.continuous
      have hsub_comap : LinearMap.range B.toLinearMap ≤ M.comap T.toLinearMap := by
        rintro _ ⟨z, rfl⟩
        change (T * B) z ∈ M
        rw [hTB]
        exact Submodule.le_topologicalClosure _ ⟨T z, rfl⟩
      exact Submodule.topologicalClosure_minimal _ hsub_comap hcomap_closed

/-- **Lomonosov–Radjavi–Troitsky invariant subspace theorem (infinite-dimensional case)**: if `E`
is an infinite-dimensional complex Banach space and `ℛ` is a strongly compact unital subalgebra of
`E →L[ℂ] E` such that `ℛ.adjointPrecomp` is transitive, localizing, and weak-\* operator closed,
then every operator `T` commuting with `ℛ` admits a proper nonzero closed invariant subspace in
`E`. -/
theorem exists_proper_nonzero_closed_invariant_of_isStronglyCompact
    [CompleteSpace E] (hinf : ¬ FiniteDimensional ℂ E)
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)}
    (hℛ_sc : ℛ.IsStronglyCompact)
    (hℛ_tr : ℛ.adjointPrecomp.IsTransitive)
    (hℛ_loc : ℛ.adjointPrecomp.IsLocalizing)
    (hℛ_wstar : ℛ.adjointPrecomp.IsWStarOTClosed)
    {T : E →L[ℂ] E} (hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set (E →L[ℂ] E))) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule T.toLinearMap :=
  exists_proper_nonzero_closed_invariant_of_isStronglyCompact_of_one_lt_rank
    (one_lt_rank_of_not_finiteDimensional hinf) hℛ_sc hℛ_tr hℛ_loc hℛ_wstar hT_comm

end LomonosovRadjaviTroitsky

section Witnesses

private lemma not_finiteDimensional_lp2 :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective
    (Finsupp.linearCombination ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)))
    lp.linearIndependent_single_one
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

/-- Positive witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the compact diagonal operator `T eₙ = 2⁻ⁿ eₙ`
is nonzero, compact, and has dense range, so its commutant `centralizer ℂ {T}` is strongly compact
and localizing, `(centralizer ℂ {T}).adjointPrecomp` is localizing, and
`centralizer ℂ {precomp ℂ T}` is weak-\* operator closed. Moreover, every subalgebra containing `T`
is localizing. -/
theorem witness_stronglyCompact_localizing_lp2 :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsCompactOperator T ∧ T ≠ 0 ∧ DenseRange T ∧
      (Subalgebra.centralizer ℂ ({T} : Set _)).IsStronglyCompact ∧
      (Subalgebra.centralizer ℂ ({T} : Set _)).IsLocalizing ∧
      (Subalgebra.centralizer ℂ ({T} : Set _)).adjointPrecomp.IsLocalizing ∧
      (Subalgebra.centralizer ℂ ({ContinuousLinearMap.precomp ℂ T} : Set _)).IsWStarOTClosed ∧
      ∀ 𝒜 : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        T ∈ 𝒜 → 𝒜.IsLocalizing := by
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(2⁻¹ : ℝ) ^ n, by positivity⟩
  have hc_anti : Antitone c := by
    intro m n hmn
    change (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ m
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ hc_anti
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.diagonalCLM (p := 2) d
  have hd_tendsto : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hnorm : (fun i : ℕ ↦ ‖d i‖) = fun i : ℕ ↦ (2⁻¹ : ℝ) ^ i := by
      ext i
      rw [lp.norm_ofAntitone_apply]
      rfl
    rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hT_comp : IsCompactOperator T := lp.isCompactOperator_diagonalCLM d hd_tendsto
  have hT_ne : T ≠ 0 := by
    intro h0
    have h00 : T (lp.single 2 0 1) 0 = 0 := by rw [h0]; simp
    simp only [T, lp.diagonalCLM_single, lp.single_apply_self, mul_one] at h00
    rw [lp.ofAntitone_apply] at h00
    change (((2⁻¹ : ℝ) ^ 0 : ℝ) : ℂ) = 0 at h00
    norm_num at h00
  have hT_dense : DenseRange T := by
    intro x
    have hsingle (i : ℕ) (a : ℂ) : lp.single 2 i a ∈ Set.range T := by
      refine ⟨lp.single 2 i ((2 : ℂ) ^ i * a), ?_⟩
      simp only [T, lp.diagonalCLM_single]
      congr 1
      have hd_eq : d i = ((2 : ℂ)⁻¹) ^ i := by
        change lp.ofAntitone ℂ hc_anti i = ((2 : ℂ)⁻¹) ^ i
        rw [lp.ofAntitone_apply]
        change (((2⁻¹ : ℝ) ^ i : ℝ) : ℂ) = ((2 : ℂ)⁻¹) ^ i
        push_cast; rfl
      rw [hd_eq, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero i two_ne_zero), one_mul]
    have hsum_mem : ∀ s : Finset ℕ, (∑ i ∈ s, lp.single 2 i (x i)) ∈ Set.range T := fun s ↦
      Submodule.sum_mem (LinearMap.range T.toLinearMap) fun i _ ↦ hsingle i (x i)
    exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x) (Eventually.of_forall hsum_mem)
  have hT_comm : T ∈ Subalgebra.centralizer ℂ ({T} : Set _) := by
    rw [Subalgebra.mem_centralizer_iff]; rintro _ rfl; rfl
  let TStar : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ContinuousLinearMap.precomp ℂ T
  have hTStar_ne : TStar ≠ 0 := fun h0 ↦ hT_ne <| precomp_injective <| by
    calc ContinuousLinearMap.precomp ℂ T = TStar := rfl
      _ = 0 := h0
      _ = ContinuousLinearMap.precomp ℂ 0 := by ext f x; simp
  exact ⟨T, hT_comp, hT_ne, hT_dense,
    isStronglyCompact_centralizer_of_isCompactOperator_denseRange hT_comp hT_dense,
    IsLocalizing.of_exists_isCompactOperator ⟨T, hT_comm, hT_comp, hT_ne⟩,
    IsLocalizing.of_exists_isCompactOperator
      ⟨TStar, precomp_mem_adjointPrecomp hT_comm, hT_comp.precomp, hTStar_ne⟩,
    isWStarOTClosed_centralizer_precomp T,
    fun 𝒜 hT_mem ↦ IsLocalizing.of_exists_isCompactOperator ⟨T, hT_mem, hT_comp, hT_ne⟩⟩

/-- Sharpness witness on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`:
`⊤` fails strong compactness, while `⊥` (`ℂ • 1`) is strongly compact yet neither localizing nor
transitive. -/
theorem witness_sharpness_lp2 :
    ¬ (⊤ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).IsStronglyCompact ∧
      (⊥ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).IsStronglyCompact ∧
      ¬ (⊥ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).IsLocalizing ∧
      ¬ (⊥ : Subalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).IsTransitive :=
  ⟨not_isStronglyCompact_top_of_not_finiteDimensional not_finiteDimensional_lp2,
   isStronglyCompact_bot,
   not_isLocalizing_bot_of_not_finiteDimensional not_finiteDimensional_lp2,
   not_isTransitive_bot_of_not_finiteDimensional not_finiteDimensional_lp2⟩

/-- Non-vacuity witness for the Lomonosov–Radjavi–Troitsky scaling and fixed-point theorems on
`ℂ × ℂ`: taking `ℛ = ⊤` and `T = id` satisfies every hypothesis of strong compactness, adjoint
transitivity, adjoint localizing, adjoint weak-\* operator closedness, and `1 < Module.rank`. -/
theorem witness_localizing_prod :
    ∃ (ℛ : Subalgebra ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) (T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      1 < Module.rank ℂ (ℂ × ℂ) ∧
      ℛ.IsStronglyCompact ∧ ℛ.adjointPrecomp.IsTransitive ∧ ℛ.adjointPrecomp.IsLocalizing ∧
      ℛ.adjointPrecomp.IsWStarOTClosed ∧
      T ∈ Subalgebra.centralizer ℂ (ℛ : Set ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) ∧ T ≠ 0 := by
  let ℛ : Subalgebra ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := ⊤
  let T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.id ℂ (ℂ × ℂ)
  have hdim : 1 < Module.rank ℂ (ℂ × ℂ) := by
    have hrank : Module.rank ℂ (ℂ × ℂ) = 2 := by
      simp only [rank_prod']
      norm_num
    rw [hrank]
    norm_num
  have htop_eq : ℛ.adjointPrecomp = ⊤ := by
    ext S
    simp only [ℛ, mem_adjointPrecomp_iff, Algebra.mem_top, true_and, iff_true]
    let e₁ : StrongDual ℂ (ℂ × ℂ) := ContinuousLinearMap.fst ℂ ℂ ℂ
    let e₂ : StrongDual ℂ (ℂ × ℂ) := ContinuousLinearMap.snd ℂ ℂ ℂ
    let R : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
      (S e₁ (1, 0) • e₁ + S e₁ (0, 1) • e₂).prod (S e₂ (1, 0) • e₁ + S e₂ (0, 1) • e₂)
    refine ⟨R, ?_⟩
    have hprod (g : StrongDual ℂ (ℂ × ℂ)) (a b : ℂ) : g (a, b) = a * g (1, 0) + b * g (0, 1) := by
      have hp : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
      conv_lhs => rw [hp, map_add, map_smul, map_smul]; simp [smul_eq_mul]
    have hf (f : StrongDual ℂ (ℂ × ℂ)) : f = f (1, 0) • e₁ + f (0, 1) • e₂ := by
      apply ContinuousLinearMap.ext
      rintro ⟨a, b⟩
      simpa [e₁, e₂, smul_eq_mul, mul_comm] using hprod f a b
    have he₁ : ContinuousLinearMap.precomp ℂ R e₁ = S e₁ := by
      apply ContinuousLinearMap.ext
      rintro ⟨a, b⟩
      rw [hprod (S e₁) a b]
      simp [R, e₁, e₂, smul_eq_mul, mul_comm]
    have he₂ : ContinuousLinearMap.precomp ℂ R e₂ = S e₂ := by
      apply ContinuousLinearMap.ext
      rintro ⟨a, b⟩
      rw [hprod (S e₂) a b]
      simp [R, e₁, e₂, smul_eq_mul, mul_comm]
    apply ContinuousLinearMap.ext
    intro f
    rw [hf f]
    simp only [map_add, map_smul, he₁, he₂]
  have hℛ_wstar : ℛ.adjointPrecomp.IsWStarOTClosed := by
    rw [htop_eq]
    exact isWStarOTClosed_top
  have : ProperSpace (StrongDual ℂ (ℂ × ℂ)) := FiniteDimensional.proper ℂ _
  let TStar : StrongDual ℂ (ℂ × ℂ) →L[ℂ] StrongDual ℂ (ℂ × ℂ) := ContinuousLinearMap.precomp ℂ T
  have hT_comp : IsCompactOperator TStar := isCompactOperator_of_locallyCompactSpace_dom TStar
  have hT_ne : TStar ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun h0 (ContinuousLinearMap.fst ℂ ℂ ℂ)) (1, 0)
    simp [TStar, T] at h1
  have hT_comm : T ∈ Subalgebra.centralizer ℂ (ℛ : Set ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro R _
    change R * 1 = 1 * R
    simp
  have hT0 : T ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 (1, 0)
    simp [T] at h1
  exact ⟨ℛ, T, hdim, isStronglyCompact_of_finiteDimensional ℛ, adjointPrecomp_top_isTransitive,
    IsLocalizing.of_exists_isCompactOperator
      ⟨TStar, precomp_mem_adjointPrecomp trivial, hT_comp, hT_ne⟩,
    hℛ_wstar, hT_comm, hT0⟩

end Witnesses

end Subalgebra
