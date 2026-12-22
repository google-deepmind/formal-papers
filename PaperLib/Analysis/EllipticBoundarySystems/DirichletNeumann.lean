module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Abstract Green Boundary Triples, Coercive Harmonic Lifting, and the Dirichlet-to-Neumann Map

Variational boundary theory for an arbitrary continuous bilinear energy form
`a : E →L[ℝ] E →L[ℝ] ℝ` on a real Hilbert space `E` coupled to a surjective continuous linear trace
operator `γ : E →L[ℝ] T` onto a real Banach or Hilbert trace space `T`.

Assuming coercivity only on the closed zero-trace subspace `γ.ker ⊆ E`
(`ha₀ : IsCoercive (zeroTraceForm a γ)`), we construct:
1. the zero-trace Lax--Milgram projection `IsCoercive.zeroTraceProj ha₀ : E →L[ℝ] γ.ker` and the
   complementary continuous idempotent `IsCoercive.harmonicProj ha₀ : E →L[ℝ] E` onto the closed
   `a`-harmonic subspace `ContinuousLinearMap.harmonicSubspace a γ`, establishing the topological
   direct-sum splitting `Submodule.IsTopCompl (harmonicSubspace a γ) γ.ker`;
2. the continuous linear `a`-harmonic lift `IsCoercive.harmonicLift ha₀ hγ : T →L[ℝ] E` obtained
   by descending `harmonicProj ha₀` through the Banach open-mapping quotient `γ`, together with
   explicit quantitative norm estimates and unique solvability of the inhomogeneous Dirichlet
   variational problem;
3. the Dirichlet-to-Neumann (Poincaré--Steklov) operator
   `IsCoercive.dirichletToNeumann ha₀ hγ : T →L[ℝ] StrongDual ℝ T`, its extension-independent Green
   variational flux identity, transpose duality `dirichletToNeumann ha₀.flip_zeroTraceForm hγ`,
   symmetry, positive semidefiniteness, and the Thomson--Dirichlet energy minimization principle;
4. global coercivity transfer from `E` to `T` and unique variational solvability of coupled Robin
   and inhomogeneous Neumann boundary-value problems via triangular decoupling across
   `E = harmonicSubspace a γ ⊕ γ.ker`, without assuming symmetry of `a`;
5. concrete nontrivial planar witnesses on `WithLp 2 (ℝ × ℝ)`, including both a globally coercive
   inner-product form and a genuine semi-coercive discrete gradient form `planeDiffForm` whose
   global coercivity fails along constant vectors while its zero-trace restriction is coercive and
   whose Robin perturbation is uniquely solvable.

## Main declarations

* `ContinuousLinearMap.zeroTraceForm`, `ContinuousLinearMap.harmonicSubspace`,
  `ContinuousLinearMap.isClosed_harmonicSubspace`: restricted zero-trace energy form and closed
  `a`-harmonic subspace.
* `IsCoercive.zeroTraceProj`, `IsCoercive.harmonicProj`,
  `IsCoercive.isIdempotentElem_harmonicProj`, `IsCoercive.isTopCompl_harmonicSubspace_ker`:
  zero-trace projection, `a`-harmonic idempotent projection, and topological direct-sum
  splitting `E = harmonicSubspace a γ ⊕ γ.ker`.
* `IsCoercive.harmonicLift`, `IsCoercive.comp_harmonicLift`, `IsCoercive.eq_harmonicLift_iff`,
  `IsCoercive.norm_harmonicLift_sub_le`, `IsCoercive.norm_harmonicLift_le`,
  `IsCoercive.existsUnique_dirichlet`: continuous linear harmonic right inverse of `γ`,
  quantitative extension bounds, and inhomogeneous Dirichlet variational solvability.
* `IsCoercive.dirichletToNeumann`, `IsCoercive.dirichletToNeumann_apply_trace`,
  `IsCoercive.dirichletToNeumann_flip_apply`, `IsCoercive.dirichletToNeumann_symm`,
  `IsCoercive.dirichletToNeumann_self_le_of_trace_eq`,
  `IsCoercive.apply_harmonicLift_self_eq_iff`: Poincaré--Steklov operator, Green flux identity,
  adjoint transpose law, and Thomson--Dirichlet minimization principle.
* `IsCoercive.mul_norm_sq_le_opNorm_sq_mul_dirichletToNeumann`,
  `IsCoercive.isCoercive_dirichletToNeumann`, `IsCoercive.existsUnique_robin`,
  `IsCoercive.existsUnique_neumann`: boundary coercivity and Robin/Neumann boundary-value theorems.
* `ContinuousLinearMap.planeFstTrace`, `ContinuousLinearMap.planeDiffForm`,
  `ContinuousLinearMap.scalarRobinForm`,
  `IsCoercive.exists_coercive_dirichletToNeumann_planeL2`,
  `IsCoercive.exists_semicoercive_robin_planeL2`: concrete nontrivial witnesses on
  `WithLp 2 (ℝ × ℝ)`.

## References

* Giulia Sambataro, Irina Tezaur, *On the role of relaxation and acceleration in the
  non-overlapping Schwarz alternating method for coupling*, arXiv:2603.17143 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace
open LinearMap (ker range)

/-! ### Zero-trace bilinear restriction and `a`-harmonic subspace -/

namespace ContinuousLinearMap
section Seminormed
variable {E T : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup T] [NormedSpace ℝ T]

/-- Restriction `a₀(u₀, v₀) = a(u₀, v₀)` of a continuous bilinear energy form
`a : E →L[ℝ] E →L[ℝ] ℝ` to the zero-trace subspace `γ.ker` of a continuous linear trace map
`γ : E →L[ℝ] T`. -/
def zeroTraceForm (a : E →L[ℝ] E →L[ℝ] ℝ) (γ : E →L[ℝ] T) :
    γ.ker →L[ℝ] γ.ker →L[ℝ] ℝ :=
  ((compL ℝ γ.ker E ℝ).flip γ.ker.subtypeL).comp (a.comp γ.ker.subtypeL)

/-- Definitional expansion of `ContinuousLinearMap.zeroTraceForm`. -/
theorem zeroTraceForm_def (a : E →L[ℝ] E →L[ℝ] ℝ) (γ : E →L[ℝ] T) :
    zeroTraceForm a γ =
      ((compL ℝ γ.ker E ℝ).flip γ.ker.subtypeL).comp (a.comp γ.ker.subtypeL) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.zeroTraceForm`. -/
@[simp, grind =]
theorem zeroTraceForm_apply (a : E →L[ℝ] E →L[ℝ] ℝ) (γ : E →L[ℝ] T)
    (u₀ v₀ : γ.ker) :
    zeroTraceForm a γ u₀ v₀ = a u₀ v₀ := rfl

/-- The `a`-harmonic subspace `{u : E | ∀ v₀ ∈ γ.ker, a u v₀ = 0}` of vectors annihilating
every zero-trace test vector in the second slot of `a`. -/
def harmonicSubspace (a : E →L[ℝ] E →L[ℝ] ℝ) (γ : E →L[ℝ] T) : Submodule ℝ E :=
  ⨅ v₀ : γ.ker, (a.flip v₀).ker

/-- Definitional expansion of `ContinuousLinearMap.harmonicSubspace` as an intersection of
continuous linear kernels. -/
theorem harmonicSubspace_def (a : E →L[ℝ] E →L[ℝ] ℝ) (γ : E →L[ℝ] T) :
    harmonicSubspace a γ = ⨅ v₀ : γ.ker, (a.flip v₀).ker := rfl

/-- Membership characterization of `ContinuousLinearMap.harmonicSubspace`. -/
@[simp, grind =]
theorem mem_harmonicSubspace_iff {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T} {u : E} :
    u ∈ harmonicSubspace a γ ↔ ∀ v₀ ∈ γ.ker, a u v₀ = 0 := by
  simp [harmonicSubspace_def]

/-- Characterization of `harmonicSubspace a γ` using bundled elements of `γ.ker`. -/
theorem mem_harmonicSubspace_iff_forall_ker {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T} {u : E} :
    u ∈ harmonicSubspace a γ ↔ ∀ v₀ : γ.ker, a u v₀ = 0 := by
  rw [mem_harmonicSubspace_iff]
  exact ⟨fun h v₀ ↦ h v₀ v₀.property, fun h v₀ hv₀ ↦ h ⟨v₀, hv₀⟩⟩

/-- The `a`-harmonic subspace `harmonicSubspace a γ` is closed in `E`. -/
theorem isClosed_harmonicSubspace (a : E →L[ℝ] E →L[ℝ] ℝ) (γ : E →L[ℝ] T) :
    IsClosed (harmonicSubspace a γ : Set E) := by
  have hset : (harmonicSubspace a γ : Set E) = ⋂ v₀ : γ.ker, ((a.flip v₀).ker : Set E) := by
    ext u; simp
  exact hset ▸ isClosed_iInter fun v₀ ↦ (a.flip v₀).isClosed_ker

/-- When `a` is symmetric on `E`, the `a`-harmonic subspace agrees with that of `a.flip`. -/
theorem harmonicSubspace_flip_of_symm {a : E →L[ℝ] E →L[ℝ] ℝ}
    (hsym : ∀ u v : E, a u v = a v u) (γ : E →L[ℝ] T) :
    harmonicSubspace a.flip γ = harmonicSubspace a γ := by
  ext u
  simp only [mem_harmonicSubspace_iff, flip_apply]
  exact forall₂_congr fun v₀ _ ↦ by rw [hsym v₀ u]
end Seminormed
end ContinuousLinearMap

/-! ### Coercive zero-trace projections, harmonic lifting, and Dirichlet-to-Neumann operator -/

namespace IsCoercive

open ContinuousLinearMap
section SeminormedCoercive
variable {E T : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup T] [NormedSpace ℝ T]
  {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}

/-- Global coercivity of `a` on `E` implies coercivity of its zero-trace restriction
`zeroTraceForm a γ` on `γ.ker`. -/
theorem zeroTraceForm_of_coercive (ha : IsCoercive a) (γ : E →L[ℝ] T) :
    IsCoercive (zeroTraceForm a γ) := by
  rcases ha with ⟨c, hc, hle⟩
  exact ⟨c, hc, fun u₀ ↦ hle u₀⟩

/-- Coercivity of `zeroTraceForm a γ` transfers with the same constant to the transposed energy
form `zeroTraceForm a.flip γ`. -/
theorem flip_zeroTraceForm (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    IsCoercive (zeroTraceForm a.flip γ) := by
  rcases ha₀ with ⟨c₀, hc₀, hle⟩
  exact ⟨c₀, hc₀, fun w ↦ by simpa using hle w⟩
end SeminormedCoercive

section HilbertDomain
variable {E T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}

/-- Continuous linear Lax--Milgram projection `E →L[ℝ] γ.ker` sending `w : E` to the unique
`w₀ ∈ γ.ker` satisfying `a w₀ v₀ = a w v₀` for all `v₀ ∈ γ.ker`. -/
def zeroTraceProj (ha₀ : IsCoercive (zeroTraceForm a γ)) : E →L[ℝ] γ.ker :=
  ha₀.solutionOfFunctional.comp (((compL ℝ γ.ker E ℝ).flip γ.ker.subtypeL).comp a)

/-- Definitional expansion of `IsCoercive.zeroTraceProj`. -/
theorem zeroTraceProj_def (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    zeroTraceProj ha₀ =
      ha₀.solutionOfFunctional.comp (((compL ℝ γ.ker E ℝ).flip γ.ker.subtypeL).comp a) := rfl

/-- Variational characterization of `zeroTraceProj ha₀ w`: it matches `w` against every test vector
in `γ.ker`. -/
@[simp, grind =]
theorem apply_zeroTraceProj (ha₀ : IsCoercive (zeroTraceForm a γ)) (w : E) (v₀ : γ.ker) :
    a (zeroTraceProj ha₀ w : E) v₀ = a w v₀ := by
  have h := ha₀.apply_solutionOfFunctional_eq ((a w).comp γ.ker.subtypeL) v₀
  rw [zeroTraceProj_def, ContinuousLinearMap.comp_apply]
  exact h

/-- Uniqueness characterization of `zeroTraceProj ha₀ w` inside `γ.ker`. -/
theorem eq_zeroTraceProj_iff (ha₀ : IsCoercive (zeroTraceForm a γ)) {w : E} {u₀ : γ.ker} :
    u₀ = zeroTraceProj ha₀ w ↔ ∀ v₀ : γ.ker, a (u₀ : E) v₀ = a w v₀ := by
  refine ⟨fun h v₀ ↦ h ▸ apply_zeroTraceProj ha₀ w v₀, fun h ↦ ?_⟩
  rw [zeroTraceProj_def, ContinuousLinearMap.comp_apply]
  exact ha₀.eq_solutionOfFunctional fun v₀ ↦ by simpa using h v₀

/-- `zeroTraceProj ha₀` fixes every zero-trace vector `u₀ ∈ γ.ker`. -/
@[simp, grind =]
theorem zeroTraceProj_apply_mem (ha₀ : IsCoercive (zeroTraceForm a γ)) (u₀ : γ.ker) :
    zeroTraceProj ha₀ (u₀ : E) = u₀ :=
  ((eq_zeroTraceProj_iff ha₀).mpr fun _ ↦ rfl).symm

/-- A vector belongs to `harmonicSubspace a γ` if and only if its zero-trace projection vanishes. -/
theorem zeroTraceProj_eq_zero_iff (ha₀ : IsCoercive (zeroTraceForm a γ)) {u : E} :
    zeroTraceProj ha₀ u = 0 ↔ u ∈ harmonicSubspace a γ := by
  rw [mem_harmonicSubspace_iff_forall_ker, ← eq_comm, eq_zeroTraceProj_iff]
  simp [eq_comm]

/-- Quantitative norm bound `‖zeroTraceProj ha₀ w‖ ≤ (‖a‖ / c₀) * ‖w‖` in terms of any zero-trace
coercivity constant `c₀ > 0`. -/
theorem norm_zeroTraceProj_apply_le (ha₀ : IsCoercive (zeroTraceForm a γ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoer : ∀ z ∈ γ.ker, c₀ * ‖z‖ ^ 2 ≤ a z z) (w : E) :
    ‖(zeroTraceProj ha₀ w : E)‖ ≤ (‖a‖ / c₀) * ‖w‖ := by
  let u₀ := zeroTraceProj ha₀ w
  rcases eq_or_ne (u₀ : E) 0 with hu₀ | hu₀
  · rw [hu₀, norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg a) hc₀.le) (norm_nonneg w)
  · have hpos : 0 < ‖(u₀ : E)‖ := norm_pos_iff.mpr hu₀
    have h₄ : c₀ * ‖(u₀ : E)‖ ≤ ‖a‖ * ‖w‖ := by
      refine (mul_le_mul_iff_left₀ hpos).mp ?_
      calc
        c₀ * ‖(u₀ : E)‖ * ‖(u₀ : E)‖ = c₀ * ‖(u₀ : E)‖ ^ 2 := by ring
        _ ≤ a (u₀ : E) (u₀ : E) := hcoer (u₀ : E) u₀.property
        _ = a w (u₀ : E) := apply_zeroTraceProj ha₀ w u₀
        _ ≤ ‖a‖ * ‖w‖ * ‖(u₀ : E)‖ := (le_abs_self _).trans (a.le_opNorm₂ w (u₀ : E))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    linarith

/-- Operator-norm bound `‖zeroTraceProj ha₀‖ ≤ ‖a‖ / c₀`. -/
theorem opNorm_zeroTraceProj_le (ha₀ : IsCoercive (zeroTraceForm a γ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoer : ∀ z ∈ γ.ker, c₀ * ‖z‖ ^ 2 ≤ a z z) :
    ‖zeroTraceProj ha₀‖ ≤ ‖a‖ / c₀ :=
  opNorm_le_bound _ (div_nonneg (norm_nonneg a) hc₀.le)
    (norm_zeroTraceProj_apply_le ha₀ hc₀ hcoer)

/-- Complementary continuous linear idempotent projection `Π_{ℋ_a}(w) = w - zeroTraceProj ha₀ w`
onto `harmonicSubspace a γ` along `γ.ker`. -/
def harmonicProj (ha₀ : IsCoercive (zeroTraceForm a γ)) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - γ.ker.subtypeL.comp (zeroTraceProj ha₀)

/-- Definitional expansion of `IsCoercive.harmonicProj`. -/
theorem harmonicProj_def (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    harmonicProj ha₀ =
      ContinuousLinearMap.id ℝ E - γ.ker.subtypeL.comp (zeroTraceProj ha₀) := rfl

/-- Pointwise formula `harmonicProj ha₀ w = w - zeroTraceProj ha₀ w`. -/
theorem harmonicProj_apply (ha₀ : IsCoercive (zeroTraceForm a γ)) (w : E) :
    harmonicProj ha₀ w = w - (zeroTraceProj ha₀ w : E) := rfl

/-- Every projected vector `harmonicProj ha₀ w` is `a`-harmonic. -/
theorem harmonicProj_mem_harmonicSubspace (ha₀ : IsCoercive (zeroTraceForm a γ)) (w : E) :
    harmonicProj ha₀ w ∈ harmonicSubspace a γ := by
  rw [mem_harmonicSubspace_iff]
  intro v₀ hv₀
  have h := apply_zeroTraceProj ha₀ w ⟨v₀, hv₀⟩
  simp [harmonicProj_apply, map_sub, h]

/-- `harmonicProj ha₀ w` annihilates every zero-trace test vector `v₀ ∈ γ.ker` under `a`. -/
@[simp]
theorem apply_harmonicProj_zeroTrace (ha₀ : IsCoercive (zeroTraceForm a γ))
    (w : E) (v₀ : γ.ker) :
    a (harmonicProj ha₀ w) v₀ = 0 :=
  mem_harmonicSubspace_iff.mp (harmonicProj_mem_harmonicSubspace ha₀ w) v₀ v₀.property

/-- Evaluating `a (harmonicProj ha₀ u)` on `harmonicProj ha₀ v` drops the second harmonic
projection because `v - harmonicProj ha₀ v ∈ γ.ker`. -/
@[simp]
theorem apply_harmonicProj_harmonicProj (ha₀ : IsCoercive (zeroTraceForm a γ)) (u v : E) :
    a (harmonicProj ha₀ u) (harmonicProj ha₀ v) = a (harmonicProj ha₀ u) v := by
  have h := apply_harmonicProj_zeroTrace ha₀ u (zeroTraceProj ha₀ v)
  rw [harmonicProj_apply ha₀ v, map_sub, h, sub_zero]

/-- `harmonicProj ha₀` fixes every `a`-harmonic vector. -/
theorem harmonicProj_eq_self_of_mem (ha₀ : IsCoercive (zeroTraceForm a γ))
    {u : E} (hu : u ∈ harmonicSubspace a γ) :
    harmonicProj ha₀ u = u := by
  have h0 : zeroTraceProj ha₀ u = 0 := (zeroTraceProj_eq_zero_iff ha₀).mpr hu
  simp [harmonicProj_apply, h0]

/-- `harmonicProj ha₀` is a continuous linear idempotent on `E`. -/
theorem isIdempotentElem_harmonicProj (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    IsIdempotentElem (harmonicProj ha₀) := by
  ext w
  exact harmonicProj_eq_self_of_mem ha₀ (harmonicProj_mem_harmonicSubspace ha₀ w)

/-- The range of `harmonicProj ha₀` is `harmonicSubspace a γ`. -/
theorem range_harmonicProj (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    (harmonicProj ha₀).range = harmonicSubspace a γ := by
  refine le_antisymm ?_ fun u hu ↦ ⟨u, harmonicProj_eq_self_of_mem ha₀ hu⟩
  rintro _ ⟨w, rfl⟩
  exact harmonicProj_mem_harmonicSubspace ha₀ w

/-- The kernel of `harmonicProj ha₀` is `γ.ker`. -/
theorem ker_harmonicProj (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    (harmonicProj ha₀).ker = γ.ker := by
  ext w
  simp only [LinearMap.mem_ker, coe_coe, harmonicProj_apply, sub_eq_zero]
  exact ⟨fun hw ↦ hw ▸ (zeroTraceProj ha₀ w).property,
    fun hw ↦ (congrArg Subtype.val (zeroTraceProj_apply_mem ha₀ ⟨w, hw⟩)).symm⟩

/-- `harmonicProj ha₀` preserves the boundary trace `γ`. -/
theorem trace_comp_harmonicProj (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    γ.comp (harmonicProj ha₀) = γ := by
  ext w
  have hz : γ (zeroTraceProj ha₀ w : E) = 0 := (zeroTraceProj ha₀ w).property
  simp [harmonicProj_apply, map_sub, hz]

/-- Pointwise trace preservation `γ (harmonicProj ha₀ w) = γ w`. -/
@[simp, grind =]
theorem trace_harmonicProj (ha₀ : IsCoercive (zeroTraceForm a γ)) (w : E) :
    γ (harmonicProj ha₀ w) = γ w :=
  DFunLike.congr_fun (trace_comp_harmonicProj ha₀) w

/-- Topological direct-sum decomposition `E = harmonicSubspace a γ ⊕ γ.ker`. -/
theorem isTopCompl_harmonicSubspace_ker (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    Submodule.IsTopCompl (harmonicSubspace a γ) γ.ker := by
  rw [← range_harmonicProj ha₀, ← ker_harmonicProj ha₀]
  exact (isIdempotentElem_harmonicProj ha₀).isTopCompl

/-- Algebraic disjointness `harmonicSubspace a γ ⊓ γ.ker = ⊥`. -/
theorem disjoint_harmonicSubspace_ker (ha₀ : IsCoercive (zeroTraceForm a γ)) :
    Disjoint (harmonicSubspace a γ) γ.ker :=
  (isTopCompl_harmonicSubspace_ker ha₀).isCompl.disjoint

/-- Every `w : E` decomposes uniquely as `u + w₀` with `u ∈ harmonicSubspace a γ` and
`w₀ ∈ γ.ker`. -/
theorem existsUnique_mem_harmonicSubspace_add_mem_ker
    (ha₀ : IsCoercive (zeroTraceForm a γ)) (w : E) :
    ∃! p : E × E, p.1 ∈ harmonicSubspace a γ ∧ p.2 ∈ γ.ker ∧ p.1 + p.2 = w := by
  refine ⟨(harmonicProj ha₀ w, (zeroTraceProj ha₀ w : E)),
    ⟨harmonicProj_mem_harmonicSubspace ha₀ w, (zeroTraceProj ha₀ w).property,
      by simp [harmonicProj_apply]⟩, ?_⟩
  rintro ⟨u, w₀⟩ ⟨hu, hw₀, hsum⟩
  dsimp only at hu hw₀ hsum
  have hdiff_h : u - harmonicProj ha₀ w ∈ harmonicSubspace a γ :=
    (harmonicSubspace a γ).sub_mem hu (harmonicProj_mem_harmonicSubspace ha₀ w)
  have hdiff_k : u - harmonicProj ha₀ w ∈ γ.ker := by
    have heq : u - harmonicProj ha₀ w = (zeroTraceProj ha₀ w : E) - w₀ := by
      rw [harmonicProj_apply, ← hsum]; abel
    exact heq ▸ γ.ker.sub_mem (zeroTraceProj ha₀ w).property hw₀
  have hu_eq : u = harmonicProj ha₀ w :=
    sub_eq_zero.mp (Submodule.disjoint_def.mp (disjoint_harmonicSubspace_ker ha₀) _ hdiff_h hdiff_k)
  have hw₀_eq : w₀ = (zeroTraceProj ha₀ w : E) := by
    have hsum' : harmonicProj ha₀ w + (zeroTraceProj ha₀ w : E) = w := by simp [harmonicProj_apply]
    rw [hu_eq] at hsum
    exact add_left_cancel (hsum.trans hsum'.symm)
  exact Prod.ext hu_eq hw₀_eq

/-- Norm bound `‖harmonicProj ha₀ w - w‖ ≤ (‖a‖ / c₀) * ‖w‖` for the zero-trace correction. -/
theorem norm_harmonicProj_sub_le (ha₀ : IsCoercive (zeroTraceForm a γ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoer : ∀ z ∈ γ.ker, c₀ * ‖z‖ ^ 2 ≤ a z z) (w : E) :
    ‖harmonicProj ha₀ w - w‖ ≤ (‖a‖ / c₀) * ‖w‖ := by
  have h : harmonicProj ha₀ w - w = -(zeroTraceProj ha₀ w : E) := by simp [harmonicProj_apply]
  calc
    ‖harmonicProj ha₀ w - w‖ = ‖(zeroTraceProj ha₀ w : E)‖ := by rw [h, norm_neg]
    _ ≤ (‖a‖ / c₀) * ‖w‖ := norm_zeroTraceProj_apply_le ha₀ hc₀ hcoer w

/-- Norm bound `‖harmonicProj ha₀ w‖ ≤ (1 + ‖a‖ / c₀) * ‖w‖`. -/
theorem norm_harmonicProj_le (ha₀ : IsCoercive (zeroTraceForm a γ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoer : ∀ z ∈ γ.ker, c₀ * ‖z‖ ^ 2 ≤ a z z) (w : E) :
    ‖harmonicProj ha₀ w‖ ≤ (1 + ‖a‖ / c₀) * ‖w‖ := by
  calc
    ‖harmonicProj ha₀ w‖ = ‖w + (harmonicProj ha₀ w - w)‖ := by abel_nf
    _ ≤ ‖w‖ + ‖harmonicProj ha₀ w - w‖ := norm_add_le _ _
    _ ≤ ‖w‖ + (‖a‖ / c₀) * ‖w‖ := by gcongr; exact norm_harmonicProj_sub_le ha₀ hc₀ hcoer w
    _ = (1 + ‖a‖ / c₀) * ‖w‖ := by ring

/-- Operator-norm bound `‖harmonicProj ha₀‖ ≤ 1 + ‖a‖ / c₀`. -/
theorem opNorm_harmonicProj_le (ha₀ : IsCoercive (zeroTraceForm a γ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoer : ∀ z ∈ γ.ker, c₀ * ‖z‖ ^ 2 ≤ a z z) :
    ‖harmonicProj ha₀‖ ≤ 1 + ‖a‖ / c₀ :=
  opNorm_le_bound _ (by positivity) (norm_harmonicProj_le ha₀ hc₀ hcoer)
end HilbertDomain

section BanachTrace
variable {E T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}

/-- The continuous linear `a`-harmonic lift `H_{a, γ} : T →L[ℝ] E`, obtained by descending
`harmonicProj ha₀` through the surjective continuous linear quotient map `γ`. -/
def harmonicLift (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ) :
    T →L[ℝ] E where
  toLinearMap := γ.toLinearMap.liftOfSurjective hγ
    ⟨(harmonicProj ha₀).toLinearMap, (ker_harmonicProj ha₀).ge⟩
  cont := (γ.isQuotientMap hγ).continuous_iff.mpr <|
    (harmonicProj ha₀).continuous.congr fun _ ↦
      (LinearMap.equivOfSurjective_apply hγ (ker_harmonicProj ha₀).ge).symm

/-- Definitional expansion of `IsCoercive.harmonicLift`. -/
theorem harmonicLift_def (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) :
    harmonicLift ha₀ hγ =
      { toLinearMap := γ.toLinearMap.liftOfSurjective hγ
          ⟨(harmonicProj ha₀).toLinearMap, (ker_harmonicProj ha₀).ge⟩
        cont := (γ.isQuotientMap hγ).continuous_iff.mpr <|
          (harmonicProj ha₀).continuous.congr fun _ ↦
            (LinearMap.equivOfSurjective_apply hγ (ker_harmonicProj ha₀).ge).symm } := rfl

/-- Definitional expansion of the underlying linear map of `IsCoercive.harmonicLift`. -/
theorem toLinearMap_harmonicLift (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) :
    (harmonicLift ha₀ hγ).toLinearMap = γ.toLinearMap.liftOfSurjective hγ
      ⟨(harmonicProj ha₀).toLinearMap, (ker_harmonicProj ha₀).ge⟩ := rfl

/-- Evaluating `harmonicLift ha₀ hγ` on the trace `γ w` recovers `harmonicProj ha₀ w`. -/
@[simp, grind =]
theorem harmonicLift_apply_trace (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (w : E) :
    harmonicLift ha₀ hγ (γ w) = harmonicProj ha₀ w :=
  LinearMap.equivOfSurjective_apply hγ (ker_harmonicProj ha₀).ge

/-- `harmonicLift ha₀ hγ` composed on the right with `γ` recovers `harmonicProj ha₀`. -/
theorem harmonicLift_comp_trace (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) :
    (harmonicLift ha₀ hγ).comp γ = harmonicProj ha₀ := by
  ext w
  exact harmonicLift_apply_trace ha₀ hγ w

/-- Applying the boundary trace `γ` to `harmonicLift ha₀ hγ φ` recovers `φ`. -/
@[simp, grind =]
theorem trace_harmonicLift (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ : T) :
    γ (harmonicLift ha₀ hγ φ) = φ := by
  obtain ⟨w, rfl⟩ := hγ φ
  simp

/-- `harmonicLift ha₀ hγ` is a continuous linear right inverse of `γ` (`γ ∘ H_{a, γ} = id_T`). -/
theorem comp_harmonicLift (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) :
    γ.comp (harmonicLift ha₀ hγ) = .id ℝ T := by
  ext φ
  exact trace_harmonicLift ha₀ hγ φ

/-- Every boundary datum `φ : T` lifts into `harmonicSubspace a γ`. -/
theorem harmonicLift_mem_harmonicSubspace (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ : T) :
    harmonicLift ha₀ hγ φ ∈ harmonicSubspace a γ := by
  obtain ⟨w, rfl⟩ := hγ φ
  rw [harmonicLift_apply_trace]
  exact harmonicProj_mem_harmonicSubspace ha₀ w

/-- `harmonicLift ha₀ hγ φ` annihilates every zero-trace test vector `v₀ ∈ γ.ker` under `a`. -/
@[simp]
theorem apply_harmonicLift_zeroTrace (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ : T) (v₀ : γ.ker) :
    a (harmonicLift ha₀ hγ φ) v₀ = 0 :=
  mem_harmonicSubspace_iff.mp (harmonicLift_mem_harmonicSubspace ha₀ hγ φ) v₀ v₀.property

/-- Evaluating `a (harmonicLift ha₀ hγ φ)` on `harmonicProj ha₀ v` drops the harmonic projection
because `v - harmonicProj ha₀ v ∈ γ.ker`. -/
@[simp]
theorem apply_harmonicLift_harmonicProj (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ : T) (v : E) :
    a (harmonicLift ha₀ hγ φ) (harmonicProj ha₀ v) = a (harmonicLift ha₀ hγ φ) v := by
  obtain ⟨u, rfl⟩ := hγ φ
  rw [harmonicLift_apply_trace, apply_harmonicProj_harmonicProj]

/-- The range of `harmonicLift ha₀ hγ` is `harmonicSubspace a γ`. -/
theorem range_harmonicLift (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) :
    (harmonicLift ha₀ hγ).range = harmonicSubspace a γ := by
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨φ, rfl⟩
    exact harmonicLift_mem_harmonicSubspace ha₀ hγ φ
  · refine ⟨γ u, ?_⟩
    change harmonicLift ha₀ hγ (γ u) = u
    rw [harmonicLift_apply_trace]
    exact harmonicProj_eq_self_of_mem ha₀ hu

/-- Uniqueness characterization of `harmonicLift ha₀ hγ φ` by its boundary trace and
`a`-harmonicity. -/
theorem eq_harmonicLift_iff (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) {φ : T} {u : E} :
    u = harmonicLift ha₀ hγ φ ↔ γ u = φ ∧ u ∈ harmonicSubspace a γ := by
  refine ⟨fun h ↦ ⟨h ▸ trace_harmonicLift ha₀ hγ φ, h ▸ harmonicLift_mem_harmonicSubspace ha₀ hγ φ⟩,
    fun ⟨hgu, hu⟩ ↦ ?_⟩
  have hdiff_h : u - harmonicLift ha₀ hγ φ ∈ harmonicSubspace a γ :=
    (harmonicSubspace a γ).sub_mem hu (harmonicLift_mem_harmonicSubspace ha₀ hγ φ)
  have hdiff_k : u - harmonicLift ha₀ hγ φ ∈ γ.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hgu, trace_harmonicLift, sub_self]
  exact sub_eq_zero.mp
    (Submodule.disjoint_def.mp (disjoint_harmonicSubspace_ker ha₀) _ hdiff_h hdiff_k)

/-- Existence and uniqueness of the `a`-harmonic lift for any boundary datum `φ : T`. -/
theorem existsUnique_harmonicLift (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ : T) :
    ∃! u : E, γ u = φ ∧ ∀ v₀ ∈ γ.ker, a u v₀ = 0 := by
  refine ⟨harmonicLift ha₀ hγ φ,
    ⟨trace_harmonicLift ha₀ hγ φ,
      mem_harmonicSubspace_iff.mp (harmonicLift_mem_harmonicSubspace ha₀ hγ φ)⟩,
    fun u ⟨hgu, hu⟩ ↦ (eq_harmonicLift_iff ha₀ hγ).mpr ⟨hgu, mem_harmonicSubspace_iff.mpr hu⟩⟩

/-- Quantitative approximation bound `‖H_{a, γ} φ - w‖ ≤ (‖a‖ / c₀) * ‖w‖` for any interior
extension `w : E` satisfying `γ w = φ`. -/
theorem norm_harmonicLift_sub_le (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoer : ∀ z ∈ γ.ker, c₀ * ‖z‖ ^ 2 ≤ a z z) {φ : T} {w : E} (hw : γ w = φ) :
    ‖harmonicLift ha₀ hγ φ - w‖ ≤ (‖a‖ / c₀) * ‖w‖ := by
  rw [← hw, harmonicLift_apply_trace]
  exact norm_harmonicProj_sub_le ha₀ hc₀ hcoer w

/-- Quantitative norm bound `‖H_{a, γ} φ‖ ≤ (1 + ‖a‖ / c₀) * ‖w‖` for any interior extension
`w : E` satisfying `γ w = φ`. -/
theorem norm_harmonicLift_le (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoer : ∀ z ∈ γ.ker, c₀ * ‖z‖ ^ 2 ≤ a z z) {φ : T} {w : E} (hw : γ w = φ) :
    ‖harmonicLift ha₀ hγ φ‖ ≤ (1 + ‖a‖ / c₀) * ‖w‖ := by
  rw [← hw, harmonicLift_apply_trace]
  exact norm_harmonicProj_le ha₀ hc₀ hcoer w

/-- Unique variational solvability of the inhomogeneous Dirichlet boundary-value problem: for every
boundary trace `φ : T` and interior zero-trace forcing `ℓ : StrongDual ℝ γ.ker`, there exists a
unique `u : E` satisfying `γ u = φ` and `a u v₀ = ℓ v₀` for all `v₀ : γ.ker`. -/
theorem existsUnique_dirichlet (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ : T) (ℓ : StrongDual ℝ γ.ker) :
    ∃! u : E, γ u = φ ∧ ∀ v₀ : γ.ker, a u v₀ = ℓ v₀ := by
  let u₀ : γ.ker := ha₀.solutionOfFunctional ℓ
  have hgu₀ : γ (u₀ : E) = 0 := u₀.property
  refine ⟨harmonicLift ha₀ hγ φ + u₀, ⟨?_, ?_⟩, fun u ⟨hgu, hu⟩ ↦ ?_⟩
  · rw [map_add, trace_harmonicLift, hgu₀, add_zero]
  · intro v₀
    have h₁ := apply_harmonicLift_zeroTrace ha₀ hγ φ v₀
    have h₂ : a (u₀ : E) v₀ = ℓ v₀ := ha₀.apply_solutionOfFunctional_eq ℓ v₀
    rw [map_add, _root_.add_apply, h₁, zero_add, h₂]
  · have hker : u - harmonicLift ha₀ hγ φ ∈ γ.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, hgu, trace_harmonicLift, sub_self]
    let w₀ : γ.ker := ⟨u - harmonicLift ha₀ hγ φ, hker⟩
    have hw₀ : w₀ = u₀ := by
      refine ha₀.eq_solutionOfFunctional fun v₀ ↦ ?_
      change a (u - harmonicLift ha₀ hγ φ) v₀ = ℓ v₀
      rw [map_sub, _root_.sub_apply, hu v₀, apply_harmonicLift_zeroTrace, sub_zero]
    exact eq_add_of_sub_eq' (congrArg Subtype.val hw₀)

/-- The Dirichlet-to-Neumann (Poincaré--Steklov) continuous linear operator
`Λ_{a, γ} : T →L[ℝ] StrongDual ℝ T`, defined by
`(dirichletToNeumann ha₀ hγ φ) ψ = a (harmonicLift ha₀ hγ φ) (harmonicLift ha₀ hγ ψ)`. -/
def dirichletToNeumann (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ) :
    T →L[ℝ] StrongDual ℝ T :=
  ((compL ℝ T E ℝ).flip (harmonicLift ha₀ hγ)).comp (a.comp (harmonicLift ha₀ hγ))

/-- Definitional expansion of `IsCoercive.dirichletToNeumann`. -/
theorem dirichletToNeumann_def (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) :
    dirichletToNeumann ha₀ hγ =
      ((compL ℝ T E ℝ).flip (harmonicLift ha₀ hγ)).comp (a.comp (harmonicLift ha₀ hγ)) := rfl

/-- Pointwise evaluation of `IsCoercive.dirichletToNeumann`. -/
@[simp, grind =]
theorem dirichletToNeumann_apply (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ ψ : T) :
    dirichletToNeumann ha₀ hγ φ ψ = a (harmonicLift ha₀ hγ φ) (harmonicLift ha₀ hγ ψ) := rfl

/-- Operator-norm bound `‖Λ_{a, γ}‖ ≤ ‖a‖ * ‖H_{a, γ}‖ ^ 2`. -/
theorem opNorm_dirichletToNeumann_le (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) :
    ‖dirichletToNeumann ha₀ hγ‖ ≤ ‖a‖ * ‖harmonicLift ha₀ hγ‖ ^ 2 := by
  let H := harmonicLift ha₀ hγ
  refine opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  refine opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  calc
    ‖dirichletToNeumann ha₀ hγ φ ψ‖ = ‖a (H φ) (H ψ)‖ := rfl
    _ ≤ ‖a‖ * ‖H φ‖ * ‖H ψ‖ := a.le_opNorm₂ (H φ) (H ψ)
    _ ≤ ‖a‖ * (‖H‖ * ‖φ‖) * (‖H‖ * ‖ψ‖) := by
      gcongr
      · exact H.le_opNorm φ
      · exact H.le_opNorm ψ
    _ = ‖a‖ * ‖H‖ ^ 2 * ‖φ‖ * ‖ψ‖ := by ring

/-- Extension-independent Green variational flux identity: for every `φ : T` and `v : E`,
`(Λ_{a, γ} φ)(γ v) = a(H_{a, γ} φ, v)`. -/
theorem dirichletToNeumann_apply_trace (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ : T) (v : E) :
    dirichletToNeumann ha₀ hγ φ (γ v) = a (harmonicLift ha₀ hγ φ) v := by
  simp

/-- Evaluating `(Λ_{a, γ} φ) ψ` against any interior extension `v : E` with `γ v = ψ` gives
`a(H_{a, γ} φ, v)`, independent of the choice of extension `v`. -/
theorem dirichletToNeumann_eq_of_trace_eq (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ : T) {ψ : T} {v : E} (hv : γ v = ψ) :
    dirichletToNeumann ha₀ hγ φ ψ = a (harmonicLift ha₀ hγ φ) v := by
  rw [← hv, dirichletToNeumann_apply_trace]

/-- Adjoint transpose duality of the Dirichlet-to-Neumann operator:
`(Λ_{aᵀ, γ} ψ) φ = (Λ_{a, γ} φ) ψ` for all `φ, ψ : T`. -/
theorem dirichletToNeumann_flip_apply (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (φ ψ : T) :
    dirichletToNeumann ha₀.flip_zeroTraceForm hγ ψ φ = dirichletToNeumann ha₀ hγ φ ψ := by
  have h₁ := dirichletToNeumann_apply_trace ha₀.flip_zeroTraceForm hγ ψ (harmonicLift ha₀ hγ φ)
  have h₂ := dirichletToNeumann_apply_trace ha₀ hγ φ (harmonicLift ha₀.flip_zeroTraceForm hγ ψ)
  rw [trace_harmonicLift] at h₁ h₂
  rw [h₁, flip_apply, h₂]

/-- When `a` is symmetric on `E`, the `a.flip`-harmonic lift coincides with `harmonicLift`. -/
theorem harmonicLift_flip_of_symm (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (hsym : ∀ u v : E, a u v = a v u) :
    harmonicLift ha₀.flip_zeroTraceForm hγ = harmonicLift ha₀ hγ := by
  ext φ
  symm
  rw [eq_harmonicLift_iff, harmonicSubspace_flip_of_symm hsym]
  exact ⟨trace_harmonicLift ha₀ hγ φ, harmonicLift_mem_harmonicSubspace ha₀ hγ φ⟩

/-- Symmetry of `dirichletToNeumann ha₀ hγ` when `a` is symmetric on `E`. -/
theorem dirichletToNeumann_symm (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (hsym : ∀ u v : E, a u v = a v u) (φ ψ : T) :
    dirichletToNeumann ha₀ hγ φ ψ = dirichletToNeumann ha₀ hγ ψ φ := by
  rw [← dirichletToNeumann_flip_apply ha₀ hγ φ ψ]
  simp [dirichletToNeumann_apply, harmonicLift_flip_of_symm ha₀ hγ hsym, hsym]

/-- Positive semidefiniteness `0 ≤ (Λ_{a, γ} φ) φ` whenever `a` has nonnegative diagonal on `E`. -/
theorem dirichletToNeumann_self_nonneg (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (hpos : ∀ w : E, 0 ≤ a w w) (φ : T) :
    0 ≤ dirichletToNeumann ha₀ hγ φ φ :=
  hpos (harmonicLift ha₀ hγ φ)

private lemma energy_eq_harmonicLift_add_zeroTrace (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (hsym : ∀ u v : E, a u v = a v u)
    {φ : T} {v : E} (hv : γ v = φ) :
    ∃ z₀ : γ.ker, (z₀ : E) = v - harmonicLift ha₀ hγ φ ∧
      a v v = dirichletToNeumann ha₀ hγ φ φ + a (z₀ : E) (z₀ : E) := by
  let u := harmonicLift ha₀ hγ φ
  have hker : v - u ∈ γ.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hv, trace_harmonicLift, sub_self]
  let z₀ : γ.ker := ⟨v - u, hker⟩
  have huz : a u (z₀ : E) = 0 := apply_harmonicLift_zeroTrace ha₀ hγ φ z₀
  have hzu : a (z₀ : E) u = 0 := (hsym (z₀ : E) u).trans huz
  have hv_eq : v = u + (z₀ : E) := by simp [z₀]
  refine ⟨z₀, rfl, ?_⟩
  rw [hv_eq]
  simp only [map_add, _root_.add_apply, huz, hzu, dirichletToNeumann_apply]
  ring

/-- **Thomson--Dirichlet energy minimization inequality**: when `a` is symmetric on `E`, the
`a`-harmonic lift minimizes `v ↦ a v v` among all interior extensions `v : E` with `γ v = φ`. -/
theorem dirichletToNeumann_self_le_of_trace_eq (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (hsym : ∀ u v : E, a u v = a v u)
    {φ : T} {v : E} (hv : γ v = φ) :
    dirichletToNeumann ha₀ hγ φ φ ≤ a v v := by
  obtain ⟨z₀, -, hexp⟩ := energy_eq_harmonicLift_add_zeroTrace ha₀ hγ hsym hv
  have hzz : 0 ≤ a (z₀ : E) (z₀ : E) := ha₀.apply_self_nonneg z₀
  linarith

/-- **Thomson--Dirichlet equality characterization**: when `a` is symmetric on `E`, an extension
`v : E` with `γ v = φ` achieves minimal Dirichlet energy `a(H_{a, γ} φ, H_{a, γ} φ) = a(v, v)` if
and only if `v = H_{a, γ} φ`. -/
theorem apply_harmonicLift_self_eq_iff (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (hsym : ∀ u v : E, a u v = a v u)
    {φ : T} {v : E} (hv : γ v = φ) :
    a (harmonicLift ha₀ hγ φ) (harmonicLift ha₀ hγ φ) = a v v ↔ v = harmonicLift ha₀ hγ φ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨z₀, hz_def, hexp⟩ := energy_eq_harmonicLift_add_zeroTrace ha₀ hγ hsym hv
  rw [dirichletToNeumann_apply] at hexp
  have hz0_val : a (z₀ : E) (z₀ : E) = 0 := by linarith
  rcases ha₀ with ⟨c₀, hc₀, hcoer⟩
  have hle : c₀ * ‖z₀‖ * ‖z₀‖ ≤ 0 := hz0_val ▸ hcoer z₀
  have hnorm0 : ‖z₀‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)
    linarith [mul_pos (mul_pos hc₀ hpos) hpos]
  have hz_zero : (z₀ : E) = 0 := congrArg Subtype.val (norm_eq_zero.mp hnorm0)
  exact sub_eq_zero.mp (hz_def.symm.trans hz_zero)

/-- Boundary-flux form of the Thomson--Dirichlet equality characterization:
`(Λ_{a, γ} φ) φ = a(v, v) ↔ v = H_{a, γ} φ` for `γ v = φ`. -/
theorem dirichletToNeumann_self_eq_iff (ha₀ : IsCoercive (zeroTraceForm a γ))
    (hγ : Function.Surjective γ) (hsym : ∀ u v : E, a u v = a v u)
    {φ : T} {v : E} (hv : γ v = φ) :
    dirichletToNeumann ha₀ hγ φ φ = a v v ↔ v = harmonicLift ha₀ hγ φ :=
  apply_harmonicLift_self_eq_iff ha₀ hγ hsym hv

/-- Quantitative global coercivity transfer: if `c * ‖u‖ ^ 2 ≤ a u u` on all of `E` (`c > 0`), then
`c * ‖φ‖ ^ 2 ≤ ‖γ‖ ^ 2 * (Λ_{a, γ} φ) φ` for every `φ : T`. -/
theorem mul_norm_sq_le_opNorm_sq_mul_dirichletToNeumann
    (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ u : E, c * ‖u‖ ^ 2 ≤ a u u) (φ : T) :
    c * ‖φ‖ ^ 2 ≤ ‖γ‖ ^ 2 * dirichletToNeumann ha₀ hγ φ φ := by
  let u := harmonicLift ha₀ hγ φ
  have hφ : ‖φ‖ ≤ ‖γ‖ * ‖u‖ := by
    have htr : γ u = φ := trace_harmonicLift ha₀ hγ φ
    rw [← htr]
    exact γ.le_opNorm u
  have hφ_sq : ‖φ‖ ^ 2 ≤ ‖γ‖ ^ 2 * ‖u‖ ^ 2 := by
    nlinarith [hφ, norm_nonneg φ, norm_nonneg γ, norm_nonneg u]
  calc
    c * ‖φ‖ ^ 2 ≤ c * (‖γ‖ ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hφ_sq hc.le
    _ = ‖γ‖ ^ 2 * (c * ‖u‖ ^ 2) := by ring
    _ ≤ ‖γ‖ ^ 2 * a u u := mul_le_mul_of_nonneg_left (hcoer u) (sq_nonneg ‖γ‖)
    _ = ‖γ‖ ^ 2 * dirichletToNeumann ha₀ hγ φ φ := by rw [dirichletToNeumann_apply]

/-- Global coercivity of `a` on `E` implies unconditional coercivity of the Dirichlet-to-Neumann
form `dirichletToNeumann ha₀ hγ` on `T` (including the degenerate `T = 0` boundary case where
`‖γ‖ = 0`). -/
theorem isCoercive_dirichletToNeumann
    (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ)
    (ha : IsCoercive a) :
    IsCoercive (dirichletToNeumann ha₀ hγ) := by
  rcases ha with ⟨c, hc, hcoer⟩
  have hden : 0 < 1 + ‖γ‖ ^ 2 := by positivity
  refine ⟨c / (1 + ‖γ‖ ^ 2), div_pos hc hden, fun φ ↦ ?_⟩
  have hmain := mul_norm_sq_le_opNorm_sq_mul_dirichletToNeumann ha₀ hγ hc
    (fun u ↦ by simpa [sq, mul_assoc] using hcoer u) φ
  have hnn : 0 ≤ dirichletToNeumann ha₀ hγ φ φ := by
    rw [dirichletToNeumann_apply]
    exact le_trans (by positivity) (hcoer (harmonicLift ha₀ hγ φ))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
  calc
    c * ‖φ‖ * ‖φ‖ = c * ‖φ‖ ^ 2 := by ring
    _ ≤ ‖γ‖ ^ 2 * dirichletToNeumann ha₀ hγ φ φ := hmain
    _ ≤ dirichletToNeumann ha₀ hγ φ φ * (1 + ‖γ‖ ^ 2) := by nlinarith
end BanachTrace

/-! ### Robin and Neumann boundary-value solvability on Hilbert trace spaces -/

section HilbertTrace
variable {E T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
  {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}

/-- **Coupled Robin boundary-value theorem**: on a real Hilbert trace space `T`, if `a` is coercive
on `γ.ker`, `γ` is surjective, and `b : T →L[ℝ] T →L[ℝ] ℝ` is a boundary bilinear form such that
`dirichletToNeumann ha₀ hγ + b` is coercive on `T`, then for every interior forcing
`ℓ : StrongDual ℝ E` and boundary flux datum `g : StrongDual ℝ T` there exists a unique `u : E`
satisfying `a u v + b (γ u) (γ v) = ℓ v + g (γ v)` for all `v : E`. -/
theorem existsUnique_robin
    (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ)
    {b : T →L[ℝ] T →L[ℝ] ℝ} (hb : IsCoercive (dirichletToNeumann ha₀ hγ + b))
    (ℓ : StrongDual ℝ E) (g : StrongDual ℝ T) :
    ∃! u : E, ∀ v : E, a u v + b (γ u) (γ v) = ℓ v + g (γ v) := by
  let u₀ : γ.ker := ha₀.solutionOfFunctional (ℓ.comp γ.ker.subtypeL)
  have hgu₀ : γ (u₀ : E) = 0 := u₀.property
  let rhsT : StrongDual ℝ T :=
    ℓ.comp (harmonicLift ha₀ hγ) + g - (a (u₀ : E)).comp (harmonicLift ha₀ hγ)
  let φ : T := hb.solutionOfFunctional rhsT
  refine ⟨harmonicLift ha₀ hγ φ + u₀, fun v ↦ ?_, fun u hu ↦ ?_⟩
  · let v₀_val : E := v - harmonicLift ha₀ hγ (γ v)
    have hv₀_mem : v₀_val ∈ γ.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, trace_harmonicLift, sub_self]
    let v₀ : γ.ker := ⟨v₀_val, hv₀_mem⟩
    have hv_decomp : v = harmonicLift ha₀ hγ (γ v) + v₀ := by simp [v₀, v₀_val]
    have htr_u : γ (harmonicLift ha₀ hγ φ + u₀) = φ := by
      rw [map_add, trace_harmonicLift, hgu₀, add_zero]
    have hu₀_eq : a (u₀ : E) v₀ = ℓ v₀ :=
      ha₀.apply_solutionOfFunctional_eq (ℓ.comp γ.ker.subtypeL) v₀
    have hφ_eq : (dirichletToNeumann ha₀ hγ + b) φ (γ v) = rhsT (γ v) :=
      hb.apply_solutionOfFunctional_eq rhsT (γ v)
    simp only [_root_.add_apply, dirichletToNeumann_apply, rhsT,
      _root_.sub_apply, ContinuousLinearMap.comp_apply] at hφ_eq
    have hharm₀ : a (harmonicLift ha₀ hγ φ) v₀ = 0 :=
      apply_harmonicLift_zeroTrace ha₀ hγ φ v₀
    calc
      a (harmonicLift ha₀ hγ φ + u₀) v + b (γ (harmonicLift ha₀ hγ φ + u₀)) (γ v)
        = a (harmonicLift ha₀ hγ φ) (harmonicLift ha₀ hγ (γ v)) +
            a (harmonicLift ha₀ hγ φ) v₀ +
            a (u₀ : E) (harmonicLift ha₀ hγ (γ v)) + a (u₀ : E) v₀ + b φ (γ v) := by
          rw [htr_u]; nth_rw 1 [hv_decomp]
          simp only [map_add, _root_.add_apply]; ring
      _ = (a (harmonicLift ha₀ hγ φ) (harmonicLift ha₀ hγ (γ v)) + b φ (γ v)) +
            a (u₀ : E) (harmonicLift ha₀ hγ (γ v)) + a (u₀ : E) v₀ := by rw [hharm₀]; ring
      _ = ℓ (harmonicLift ha₀ hγ (γ v)) + g (γ v) + ℓ v₀ := by rw [hφ_eq, hu₀_eq]; ring
      _ = ℓ v + g (γ v) := by
          have hℓ : ℓ v = ℓ (harmonicLift ha₀ hγ (γ v)) + ℓ v₀ := by
            nth_rw 1 [hv_decomp]; exact map_add ℓ _ _
          linarith
  · have hker : u - harmonicLift ha₀ hγ (γ u) ∈ γ.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, trace_harmonicLift, sub_self]
    let w₀ : γ.ker := ⟨u - harmonicLift ha₀ hγ (γ u), hker⟩
    have hw₀ : w₀ = u₀ := by
      refine ha₀.eq_solutionOfFunctional fun v₀ ↦ ?_
      have test_v₀ := hu v₀
      have hgv₀ : γ v₀ = 0 := v₀.property
      rw [hgv₀, map_zero, map_zero, add_zero, add_zero] at test_v₀
      change a (u - harmonicLift ha₀ hγ (γ u)) v₀ = ℓ v₀
      rw [map_sub, _root_.sub_apply, test_v₀, apply_harmonicLift_zeroTrace, sub_zero]
    have hψ : γ u = φ := by
      refine hb.eq_solutionOfFunctional fun ψ ↦ ?_
      have test_ψ := hu (harmonicLift ha₀ hγ ψ)
      rw [trace_harmonicLift] at test_ψ
      have hu_decomp : u = harmonicLift ha₀ hγ (γ u) + u₀ :=
        eq_add_of_sub_eq' (congrArg Subtype.val hw₀)
      nth_rw 1 [hu_decomp] at test_ψ
      simp only [_root_.add_apply, dirichletToNeumann_apply, rhsT,
        _root_.sub_apply, ContinuousLinearMap.comp_apply]
      simp only [map_add, _root_.add_apply] at test_ψ
      linarith
    have hw₀_val : u - harmonicLift ha₀ hγ φ = (u₀ : E) := hψ ▸ congrArg Subtype.val hw₀
    exact eq_add_of_sub_eq' hw₀_val

/-- **Inhomogeneous Neumann boundary-value corollary**: when `T` is a real Hilbert space, `γ` is
surjective, and `a` is globally coercive on `E`, every interior forcing `ℓ : StrongDual ℝ E` and
Neumann flux datum `g : StrongDual ℝ T` admit a unique `u : E` satisfying
`a u v = ℓ v + g (γ v)` for all `v : E`. -/
theorem existsUnique_neumann
    (hγ : Function.Surjective γ) (ha : IsCoercive a)
    (ℓ : StrongDual ℝ E) (g : StrongDual ℝ T) :
    ∃! u : E, ∀ v : E, a u v = ℓ v + g (γ v) := by
  let ha₀ := ha.zeroTraceForm_of_coercive γ
  have h0 : dirichletToNeumann ha₀ hγ + (0 : T →L[ℝ] T →L[ℝ] ℝ) = dirichletToNeumann ha₀ hγ := by
    ext φ ψ; simp
  have hb : IsCoercive (dirichletToNeumann ha₀ hγ + (0 : T →L[ℝ] T →L[ℝ] ℝ)) :=
    h0.symm ▸ isCoercive_dirichletToNeumann ha₀ hγ ha
  simpa using existsUnique_robin ha₀ hγ hb ℓ g
end HilbertTrace
end IsCoercive

/-! ### Concrete nontrivial planar witnesses on `WithLp 2 (ℝ × ℝ)` -/

namespace ContinuousLinearMap

/-- First-coordinate trace map `(x₁, x₂) ↦ x₁` on the real `2`-dimensional Hilbert plane
`WithLp 2 (ℝ × ℝ)`. -/
def planeFstTrace : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  WithLp.fstL 2 ℝ ℝ ℝ

/-- Definitional expansion of `ContinuousLinearMap.planeFstTrace`. -/
theorem planeFstTrace_def : planeFstTrace = WithLp.fstL 2 ℝ ℝ ℝ := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.planeFstTrace`. -/
@[simp, grind =]
theorem planeFstTrace_apply (u : WithLp 2 (ℝ × ℝ)) :
    planeFstTrace u = u.fst := rfl

/-- Surjectivity of `planeFstTrace`. -/
theorem planeFstTrace_surjective : Function.Surjective planeFstTrace := fun r ↦
  ⟨WithLp.toLp 2 (r, 0), rfl⟩

/-- Discrete two-node gradient bilinear form `a((x₁, x₂), (y₁, y₂)) = (x₂ - x₁) * (y₂ - y₁)` on
`WithLp 2 (ℝ × ℝ)`, modeling `-Δ` with constant zero-energy harmonic modes `(c, c)`. -/
def planeDiffForm : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ ℝ ℝ - WithLp.fstL 2 ℝ ℝ ℝ).smulRight
    (WithLp.sndL 2 ℝ ℝ ℝ - WithLp.fstL 2 ℝ ℝ ℝ)

/-- Definitional expansion of `ContinuousLinearMap.planeDiffForm`. -/
theorem planeDiffForm_def :
    planeDiffForm =
      (WithLp.sndL 2 ℝ ℝ ℝ - WithLp.fstL 2 ℝ ℝ ℝ).smulRight
        (WithLp.sndL 2 ℝ ℝ ℝ - WithLp.fstL 2 ℝ ℝ ℝ) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.planeDiffForm`. -/
@[simp, grind =]
theorem planeDiffForm_apply (u v : WithLp 2 (ℝ × ℝ)) :
    planeDiffForm u v = (u.snd - u.fst) * (v.snd - v.fst) := by
  rw [planeDiffForm_def, smulRight_apply]
  simp only [_root_.smul_apply, _root_.sub_apply, WithLp.sndL_apply, WithLp.fstL_apply,
    smul_eq_mul]

/-- Scalar Robin boundary bilinear form `b(φ, ψ) = κ * (φ * ψ)` on `ℝ`. -/
def scalarRobinForm (κ : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  κ • (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

/-- Definitional expansion of `ContinuousLinearMap.scalarRobinForm`. -/
theorem scalarRobinForm_def (κ : ℝ) :
    scalarRobinForm κ =
      κ • (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.scalarRobinForm`. -/
@[simp, grind =]
theorem scalarRobinForm_apply (κ φ ψ : ℝ) :
    scalarRobinForm κ φ ψ = κ * (φ * ψ) := by
  rw [scalarRobinForm_def]
  simp only [_root_.smul_apply, smulRight_apply, id_apply, smul_eq_mul]

end ContinuousLinearMap

namespace IsCoercive

open ContinuousLinearMap

/-- `planeDiffForm` vanishes on the nonzero constant vector `(1, 1)` and is therefore not globally
coercive on `WithLp 2 (ℝ × ℝ)`. -/
theorem not_isCoercive_planeDiffForm : ¬ IsCoercive planeDiffForm := by
  rintro ⟨c, hc, hle⟩
  let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
  have hw := hle w
  have hnorm : ‖w‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [w]; norm_num
  have h0 : planeDiffForm w w = 0 := by simp [w]
  have hsq : ‖w‖ * ‖w‖ = 2 := by nlinarith [hnorm]
  have hc2 : c * 2 ≤ 0 := by
    calc
      c * 2 = c * (‖w‖ * ‖w‖) := by rw [hsq]
      _ = c * ‖w‖ * ‖w‖ := by ring
      _ ≤ planeDiffForm w w := hw
      _ = 0 := h0
  linarith

/-- Restricted to `ker planeFstTrace = {0} × ℝ`, `planeDiffForm` is coercive with constant `1`. -/
theorem isCoercive_zeroTraceForm_planeDiffForm :
    IsCoercive (zeroTraceForm planeDiffForm planeFstTrace) := by
  refine ⟨1, one_pos, fun u₀ ↦ ?_⟩
  have hu0 : (u₀ : WithLp 2 (ℝ × ℝ)).fst = 0 := u₀.property
  have hnorm : ‖u₀‖ ^ 2 = ((u₀ : WithLp 2 (ℝ × ℝ)).snd) ^ 2 := by
    change ‖(u₀ : WithLp 2 (ℝ × ℝ))‖ ^ 2 = ((u₀ : WithLp 2 (ℝ × ℝ)).snd) ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [hu0]
  calc
    1 * ‖u₀‖ * ‖u₀‖ = ‖u₀‖ ^ 2 := by ring
    _ = ((u₀ : WithLp 2 (ℝ × ℝ)).snd) ^ 2 := hnorm
    _ ≤ zeroTraceForm planeDiffForm planeFstTrace u₀ u₀ := by simp [hu0, sq]

/-- The `planeDiffForm`-harmonic lift of `φ : ℝ` across `planeFstTrace` is the constant-mode vector
`(φ, φ)`. -/
@[simp]
theorem harmonicLift_planeDiffForm_apply (φ : ℝ) :
    harmonicLift isCoercive_zeroTraceForm_planeDiffForm planeFstTrace_surjective φ =
      WithLp.toLp 2 (φ, φ) := by
  symm
  rw [eq_harmonicLift_iff]
  refine ⟨rfl, ?_⟩
  rw [mem_harmonicSubspace_iff]
  intro v₀ _
  simp

/-- Because constant lifts have zero discrete gradient energy, the Dirichlet-to-Neumann map of
`planeDiffForm` vanishes identically. -/
@[simp]
theorem dirichletToNeumann_planeDiffForm_eq_zero :
    dirichletToNeumann isCoercive_zeroTraceForm_planeDiffForm planeFstTrace_surjective = 0 := by
  apply ContinuousLinearMap.ext fun φ ↦ ContinuousLinearMap.ext fun ψ ↦ ?_
  simp

/-- For every positive Robin impedance `κ > 0`, `scalarRobinForm κ` is coercive on `ℝ`. -/
theorem isCoercive_scalarRobinForm {κ : ℝ} (hκ : 0 < κ) :
    IsCoercive (scalarRobinForm κ) := by
  refine ⟨κ, hκ, fun φ ↦ ?_⟩
  have hsq : |φ| * |φ| = φ * φ := by
    calc
      |φ| * |φ| = |φ| ^ 2 := (sq |φ|).symm
      _ = φ ^ 2 := sq_abs φ
      _ = φ * φ := sq φ
  simp only [scalarRobinForm_apply, Real.norm_eq_abs]
  nlinarith [hsq]

/-- Active nontrivial witness on `WithLp 2 (ℝ × ℝ)` for the globally coercive Dirichlet-to-Neumann
and Neumann theory: the `L²` inner-product form `innerSL ℝ` is globally coercive and induces a
strictly coercive Poincaré--Steklov operator along `planeFstTrace`. -/
theorem exists_coercive_dirichletToNeumann_planeL2 :
    ∃ (a : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
      (ha : IsCoercive a),
      IsCoercive (dirichletToNeumann (ha.zeroTraceForm_of_coercive planeFstTrace)
        planeFstTrace_surjective) ∧
      ∀ (ℓ : StrongDual ℝ (WithLp 2 (ℝ × ℝ))) (g : StrongDual ℝ ℝ),
        ∃! u : WithLp 2 (ℝ × ℝ), ∀ v, a u v = ℓ v + g (planeFstTrace v) := by
  have ha : IsCoercive (innerSL ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) := by
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]
  exact ⟨innerSL ℝ, ha,
    isCoercive_dirichletToNeumann (ha.zeroTraceForm_of_coercive planeFstTrace)
      planeFstTrace_surjective ha,
    existsUnique_neumann planeFstTrace_surjective ha⟩

/-- Active nontrivial semi-coercive witness on `WithLp 2 (ℝ × ℝ)`: `planeDiffForm` is NOT globally
coercive and has `dirichletToNeumann = 0`, yet its zero-trace restriction is coercive and adding
any positive Robin boundary form `scalarRobinForm κ` (`κ > 0`) makes `dirichletToNeumann + b`
coercive and uniquely solves the Robin boundary-value problem. -/
theorem exists_semicoercive_robin_planeL2 {κ : ℝ} (hκ : 0 < κ) :
    ¬ IsCoercive planeDiffForm ∧
    IsCoercive (zeroTraceForm planeDiffForm planeFstTrace) ∧
    dirichletToNeumann isCoercive_zeroTraceForm_planeDiffForm planeFstTrace_surjective = 0 ∧
    IsCoercive (dirichletToNeumann isCoercive_zeroTraceForm_planeDiffForm
      planeFstTrace_surjective + scalarRobinForm κ) ∧
    ∀ (ℓ : StrongDual ℝ (WithLp 2 (ℝ × ℝ))) (g : StrongDual ℝ ℝ),
      ∃! u : WithLp 2 (ℝ × ℝ), ∀ v,
        planeDiffForm u v + scalarRobinForm κ (planeFstTrace u) (planeFstTrace v) =
          ℓ v + g (planeFstTrace v) := by
  have hsum : dirichletToNeumann isCoercive_zeroTraceForm_planeDiffForm
      planeFstTrace_surjective + scalarRobinForm κ = scalarRobinForm κ := by
    apply ContinuousLinearMap.ext fun φ ↦ ContinuousLinearMap.ext fun ψ ↦ ?_
    simp
  have hb : IsCoercive (dirichletToNeumann isCoercive_zeroTraceForm_planeDiffForm
      planeFstTrace_surjective + scalarRobinForm κ) :=
    hsum.symm ▸ isCoercive_scalarRobinForm hκ
  exact ⟨not_isCoercive_planeDiffForm, isCoercive_zeroTraceForm_planeDiffForm,
    dirichletToNeumann_planeDiffForm_eq_zero, hb,
    existsUnique_robin isCoercive_zeroTraceForm_planeDiffForm planeFstTrace_surjective hb⟩

end IsCoercive
