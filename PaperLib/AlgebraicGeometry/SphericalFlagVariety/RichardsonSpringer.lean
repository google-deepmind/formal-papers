module


public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Diagram Involutions, Twisted Coxeter Involutions, and Richardson–Springer Actions

This module develops diagram automorphisms and diagram involutions of Coxeter matrices, their
canonical lifts to Coxeter group automorphisms, $\theta$-twisted involutions $\mathcal{I}(\theta)$
in arbitrary Coxeter systems, the Richardson–Springer $0$-Hecke step and word actions, the exact
three-branch length trichotomy and Bruhat chain laws, finite word generation of
$\mathcal{I}(\theta)$, and the sharp two-sided Coxeter length bounds for the Richardson–Springer
rank.

## Main declarations

- `CoxeterMatrix.IsDiagramAutomorphism`, `CoxeterMatrix.IsDiagramInvolution`: diagram automorphisms
  and involutive diagram automorphisms $\theta : B \simeq B$ preserving the Coxeter matrix entries.
- `CoxeterSystem.length_diagramAut`, `CoxeterSystem.bruhatLE_diagramAut_iff`: extensions of
  `CoxeterSystem.diagramAut` showing that the lifted automorphism $\tilde{\theta} : W \simeq_* W$
  preserves Coxeter length, descents, reflections, Bruhat steps, and the Bruhat partial order.
- `CoxeterSystem.IsTwistedInvolution`, `CoxeterSystem.twistedInvolutions`: the predicate
  $\tilde{\theta}(w) = w^{-1}$ and the set $\mathcal{I}(\theta)$ of $\theta$-twisted involutions.
- `CoxeterSystem.richardsonSpringerStep`, `CoxeterSystem.richardsonSpringerWord`: the
  Richardson–Springer $0$-Hecke step $i \bullet_\theta w$ and word evaluation
  $\rho_\theta(\omega)$.
- `CoxeterSystem.richardsonSpringerRank`, `CoxeterSystem.richardsonSpringerRank_le_length`,
  `CoxeterSystem.length_le_two_mul_richardsonSpringerRank`: the Richardson–Springer rank
  $\ell_\theta^{\mathrm{RS}}(w) = \min\{|\omega| : \rho_\theta(\omega) = w\}$ on
  $\mathcal{I}(\theta)$ and its sharp two-sided bounds
  $\ell_\theta^{\mathrm{RS}}(w) \le \ell(w) \le 2\,\ell_\theta^{\mathrm{RS}}(w)$.
-/

@[expose] public section

namespace CoxeterMatrix

section DiagramAutomorphism

variable {B : Type*}

/-- A bijection $\theta : B \simeq B$ is a *diagram automorphism* of a Coxeter matrix $M$ if
$M(\theta(i), \theta(j)) = M(i, j)$ for all $i, j \in B$. -/
abbrev IsDiagramAutomorphism (M : CoxeterMatrix B) (θ : B ≃ B) : Prop :=
  ∀ i j : B, M (θ i) (θ j) = M i j

/-- Definitional unfolding of `CoxeterMatrix.IsDiagramAutomorphism`. -/
theorem isDiagramAutomorphism_def (M : CoxeterMatrix B) (θ : B ≃ B) :
    M.IsDiagramAutomorphism θ = ∀ i j : B, M (θ i) (θ j) = M i j :=
  rfl

/-- A bijection $\theta : B \simeq B$ is a diagram automorphism of $M$ if and only if
$M(\theta(i), \theta(j)) = M(i, j)$ for all $i, j \in B$. -/
theorem isDiagramAutomorphism_iff {M : CoxeterMatrix B} {θ : B ≃ B} :
    M.IsDiagramAutomorphism θ ↔ ∀ i j : B, M (θ i) (θ j) = M i j :=
  Iff.rfl

/-- The identity bijection on $B$ is a diagram automorphism of every Coxeter matrix $M$. -/
theorem isDiagramAutomorphism_refl (M : CoxeterMatrix B) :
    M.IsDiagramAutomorphism (Equiv.refl B) :=
  fun _ _ ↦ rfl

/-- The inverse of a diagram automorphism is a diagram automorphism. -/
theorem IsDiagramAutomorphism.symm {M : CoxeterMatrix B} {θ : B ≃ B}
    (hθ : M.IsDiagramAutomorphism θ) : M.IsDiagramAutomorphism θ.symm :=
  fun i j ↦ by simpa using (hθ (θ.symm i) (θ.symm j)).symm

/-- The composition of two diagram automorphisms is a diagram automorphism. -/
theorem IsDiagramAutomorphism.trans {M : CoxeterMatrix B} {θ₁ θ₂ : B ≃ B}
    (h₁ : M.IsDiagramAutomorphism θ₁) (h₂ : M.IsDiagramAutomorphism θ₂) :
    M.IsDiagramAutomorphism (θ₁.trans θ₂) :=
  fun i j ↦ by simp [h₂ (θ₁ i) (θ₁ j), h₁ i j]

/-- A bijection $\theta : B \simeq B$ is a *diagram involution* of a Coxeter matrix $M$ if it is a
diagram automorphism and satisfies $\theta(\theta(i)) = i$ for all $i \in B$. -/
abbrev IsDiagramInvolution (M : CoxeterMatrix B) (θ : B ≃ B) : Prop :=
  M.IsDiagramAutomorphism θ ∧ Function.Involutive θ

/-- Definitional unfolding of `CoxeterMatrix.IsDiagramInvolution`. -/
theorem isDiagramInvolution_def (M : CoxeterMatrix B) (θ : B ≃ B) :
    M.IsDiagramInvolution θ = (M.IsDiagramAutomorphism θ ∧ Function.Involutive θ) :=
  rfl

/-- A bijection $\theta : B \simeq B$ is a diagram involution of $M$ if and only if it is both a
diagram automorphism of $M$ and an involution on $B$. -/
theorem isDiagramInvolution_iff {M : CoxeterMatrix B} {θ : B ≃ B} :
    M.IsDiagramInvolution θ ↔ M.IsDiagramAutomorphism θ ∧ Function.Involutive θ :=
  Iff.rfl

/-- The identity bijection on $B$ is a diagram involution of every Coxeter matrix $M$. -/
theorem isDiagramInvolution_refl (M : CoxeterMatrix B) :
    M.IsDiagramInvolution (Equiv.refl B) :=
  ⟨M.isDiagramAutomorphism_refl, fun _ ↦ rfl⟩

/-- A diagram involution coincides with its inverse equivalence. -/
theorem IsDiagramInvolution.symm_eq {M : CoxeterMatrix B} {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) : θ.symm = θ := by
  ext i
  exact hθ.2.eq_iff.mp (θ.apply_symm_apply i)

end DiagramAutomorphism

section ConcreteMatrixWitnesses

/-- Order-reversing permutation $\mathrm{revPerm}$ on $\mathrm{Fin}\,2$ is a nontrivial diagram
involution of the type-$A_2$ Coxeter matrix. -/
theorem isDiagramInvolution_A_two_revPerm :
    (CoxeterMatrix.A 2).IsDiagramInvolution Fin.revPerm := by
  refine ⟨fun i j ↦ ?_, Fin.rev_involutive⟩
  fin_cases i <;> fin_cases j <;> decide

/-- Order-reversing permutation $\mathrm{revPerm}$ on $\mathrm{Fin}\,2$ is a diagram automorphism
of the type-$A_2$ Coxeter matrix. -/
theorem isDiagramAutomorphism_A_two_revPerm :
    (CoxeterMatrix.A 2).IsDiagramAutomorphism Fin.revPerm :=
  isDiagramInvolution_A_two_revPerm.1

/-- Order-reversing permutation $\mathrm{revPerm}$ on $\mathrm{Fin}\,3$ is not a diagram
automorphism of the asymmetric type-$B_3$ Coxeter matrix. -/
theorem not_isDiagramAutomorphism_B_three_revPerm :
    ¬ (CoxeterMatrix.B 3).IsDiagramAutomorphism Fin.revPerm := by
  intro h
  have h01 := h 0 1
  revert h01
  decide

/-- Order-reversing permutation $\mathrm{revPerm}$ on $\mathrm{Fin}\,3$ is not a diagram involution
of the type-$B_3$ Coxeter matrix. -/
theorem not_isDiagramInvolution_B_three_revPerm :
    ¬ (CoxeterMatrix.B 3).IsDiagramInvolution Fin.revPerm :=
  fun h ↦ not_isDiagramAutomorphism_B_three_revPerm h.1

end ConcreteMatrixWitnesses

end CoxeterMatrix

namespace CoxeterSystem

section DiagramAutomorphismLift

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Permuting simple generators by a diagram automorphism satisfies the Coxeter relations of $M$. -/
theorem isLiftable_simple_comp {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) :
    M.IsLiftable (fun i ↦ cs.simple (θ i)) := fun i j ↦ by
  rw [← hθ i j]
  exact cs.simple_mul_simple_pow (θ i) (θ j)

/-- Applying the inverse of the lifted automorphism $\tilde{\theta}$ to $w \in W$ coincides with
applying the lift of $\theta^{-1}$. -/
@[simp]
theorem diagramAut_symm_apply {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) (w : W) :
    (cs.diagramAut θ hθ).symm w = cs.diagramAut θ.symm hθ.symm w :=
  congrArg (· w) (cs.diagramAut_symm θ hθ hθ.symm)

/-- Left cancellation between the lifted diagram automorphisms $\widetilde{\theta^{-1}}$ and
$\tilde{\theta}$: $\widetilde{\theta^{-1}}(\tilde{\theta}(w)) = w$ for all $w \in W$. -/
@[simp]
theorem diagramAut_symm_diagramAut {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) (w : W) :
    cs.diagramAut θ.symm hθ.symm (cs.diagramAut θ hθ w) = w := by
  rw [← cs.diagramAut_symm_apply hθ, MulEquiv.symm_apply_apply]

/-- Right cancellation between the lifted diagram automorphisms $\tilde{\theta}$ and
$\widetilde{\theta^{-1}}$: $\tilde{\theta}(\widetilde{\theta^{-1}}(w)) = w$ for all $w \in W$. -/
@[simp]
theorem diagramAut_diagramAut_symm {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) (w : W) :
    cs.diagramAut θ hθ (cs.diagramAut θ.symm hθ.symm w) = w := by
  rw [← cs.diagramAut_symm_apply hθ, MulEquiv.apply_symm_apply]

/-- Uniqueness of the group automorphism lifting a diagram automorphism $\theta$: any group
automorphism $\varphi : W \simeq_* W$ sending $s_i$ to $s_{\theta(i)}$ for all $i \in B$ equals
$\tilde{\theta}$. -/
theorem eq_diagramAut_of_apply_simple {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ)
    {φ : W ≃* W} (hφ : ∀ i : B, φ (cs.simple i) = cs.simple (θ i)) :
    φ = cs.diagramAut θ hθ :=
  MulEquiv.toMonoidHom_injective (cs.eq_diagramAut_of_forall_apply_simple_eq θ hθ φ.toMonoidHom hφ)

/-- The induced group automorphism $\tilde{\theta}$ preserves Coxeter length. -/
@[simp]
theorem length_diagramAut {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) (w : W) :
    cs.length (cs.diagramAut θ hθ w) = cs.length w :=
  le_antisymm
    (cs.length_apply_le_of_map_simple cs (cs.diagramAut θ hθ).toMonoidHom θ
      (cs.diagramAut_simple θ hθ) w)
    (by
      have h := cs.length_apply_le_of_map_simple cs (cs.diagramAut θ.symm hθ.symm).toMonoidHom
        θ.symm (cs.diagramAut_simple θ.symm hθ.symm) (cs.diagramAut θ hθ w)
      simpa using h)

/-- The induced group automorphism $\tilde{\theta}$ carries left descents at $i$ to left descents
at $\theta(i)$. -/
@[simp]
theorem isLeftDescent_diagramAut_iff {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ)
    {w : W} {i : B} :
    cs.IsLeftDescent (cs.diagramAut θ hθ w) (θ i) ↔ cs.IsLeftDescent w i := by
  rw [cs.isLeftDescent_iff, cs.isLeftDescent_iff, ← cs.diagramAut_simple θ hθ i,
    ← map_mul, cs.length_diagramAut, cs.length_diagramAut]

/-- The induced group automorphism $\tilde{\theta}$ carries right descents at $i$ to right descents
at $\theta(i)$. -/
@[simp]
theorem isRightDescent_diagramAut_iff {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ)
    {w : W} {i : B} :
    cs.IsRightDescent (cs.diagramAut θ hθ w) (θ i) ↔ cs.IsRightDescent w i := by
  rw [cs.isRightDescent_iff, cs.isRightDescent_iff, ← cs.diagramAut_simple θ hθ i,
    ← map_mul, cs.length_diagramAut, cs.length_diagramAut]

private theorem isReflection_diagramAut {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ)
    {t : W} (ht : cs.IsReflection t) : cs.IsReflection (cs.diagramAut θ hθ t) := by
  obtain ⟨u, i, rfl⟩ := ht
  exact ⟨cs.diagramAut θ hθ u, θ i, by simp⟩

/-- The induced group automorphism $\tilde{\theta}$ preserves the set of Coxeter reflections. -/
@[simp]
theorem isReflection_diagramAut_iff {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) {t : W} :
    cs.IsReflection (cs.diagramAut θ hθ t) ↔ cs.IsReflection t :=
  ⟨fun h ↦ by simpa using cs.isReflection_diagramAut hθ.symm h, cs.isReflection_diagramAut hθ⟩

private theorem bruhatStep_diagramAut {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ)
    {u v : W} (h : cs.BruhatStep u v) :
    cs.BruhatStep (cs.diagramAut θ hθ u) (cs.diagramAut θ hθ v) := by
  obtain ⟨t, ht, rfl, hlt⟩ := cs.bruhatStep_iff.mp h
  refine cs.bruhatStep_iff.mpr ⟨cs.diagramAut θ hθ t, cs.isReflection_diagramAut hθ ht,
    map_mul _ _ _, ?_⟩
  rwa [cs.length_diagramAut, cs.length_diagramAut]

/-- The induced group automorphism $\tilde{\theta}$ preserves directed edges of the Bruhat graph. -/
@[simp]
theorem bruhatStep_diagramAut_iff {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) {u v : W} :
    cs.BruhatStep (cs.diagramAut θ hθ u) (cs.diagramAut θ hθ v) ↔ cs.BruhatStep u v :=
  ⟨fun h ↦ by simpa using cs.bruhatStep_diagramAut hθ.symm h, cs.bruhatStep_diagramAut hθ⟩

private theorem bruhatLE_diagramAut {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ)
    {u v : W} (h : cs.BruhatLE u v) :
    cs.BruhatLE (cs.diagramAut θ hθ u) (cs.diagramAut θ hθ v) := by
  rw [bruhatLE_iff_reflTransGen] at h ⊢
  exact Relation.ReflTransGen.lift (cs.diagramAut θ hθ)
    (fun _ _ hxy ↦ cs.bruhatStep_diagramAut hθ hxy) u v h

/-- The induced group automorphism $\tilde{\theta}$ is an order automorphism for the Bruhat
order. -/
@[simp]
theorem bruhatLE_diagramAut_iff {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) {u v : W} :
    cs.BruhatLE (cs.diagramAut θ hθ u) (cs.diagramAut θ hθ v) ↔ cs.BruhatLE u v :=
  ⟨fun h ↦ by simpa using cs.bruhatLE_diagramAut hθ.symm h, cs.bruhatLE_diagramAut hθ⟩

/-- When $\theta$ is a diagram involution, its lift $\tilde{\theta}$ is an involutive group
automorphism of $W$. -/
theorem diagramAut_diagramAut_apply {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ) (w : W) :
    cs.diagramAut θ hθ.1 (cs.diagramAut θ hθ.1 w) = w := by
  have htr : θ.trans θ = Equiv.refl B := by ext i; exact hθ.2 i
  have heq : (cs.diagramAut θ hθ.1).trans (cs.diagramAut θ hθ.1) = MulEquiv.refl W := by
    rw [cs.diagramAut_trans θ hθ.1 θ hθ.1 (hθ.1.trans hθ.1)]
    simp [htr]
  exact congr($heq w)

end DiagramAutomorphismLift

section TwistedInvolutions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An element $w \in W$ is a *$\theta$-twisted involution* for a diagram automorphism $\theta$ if
$\tilde{\theta}(w) = w^{-1}$. -/
def IsTwistedInvolution {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) (w : W) : Prop :=
  cs.diagramAut θ hθ w = w⁻¹

/-- Definitional unfolding of `CoxeterSystem.IsTwistedInvolution`. -/
theorem isTwistedInvolution_def {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) (w : W) :
    cs.IsTwistedInvolution hθ w = (cs.diagramAut θ hθ w = w⁻¹) :=
  rfl

/-- An element $w \in W$ is a $\theta$-twisted involution if and only if
$\tilde{\theta}(w) = w^{-1}$. -/
@[grind =]
theorem isTwistedInvolution_iff {θ : B ≃ B} {hθ : M.IsDiagramAutomorphism θ} {w : W} :
    cs.IsTwistedInvolution hθ w ↔ cs.diagramAut θ hθ w = w⁻¹ :=
  Iff.rfl

/-- The set $\mathcal{I}(\theta)$ of $\theta$-twisted involutions in $W$. -/
def twistedInvolutions {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) : Set W :=
  {w : W | cs.IsTwistedInvolution hθ w}

/-- Definitional unfolding of `CoxeterSystem.twistedInvolutions`. -/
theorem twistedInvolutions_def {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) :
    cs.twistedInvolutions hθ = {w : W | cs.IsTwistedInvolution hθ w} :=
  rfl

/-- Membership in $\mathcal{I}(\theta)$ is equivalent to the $\theta$-twisted involution
predicate `CoxeterSystem.IsTwistedInvolution`. -/
@[simp, grind =]
theorem mem_twistedInvolutions_iff {θ : B ≃ B} {hθ : M.IsDiagramAutomorphism θ} {w : W} :
    w ∈ cs.twistedInvolutions hθ ↔ cs.IsTwistedInvolution hθ w :=
  Iff.rfl

/-- An element $w \in W$ is a $\theta$-twisted involution if and only if
$w \tilde{\theta}(w) = 1$. -/
theorem isTwistedInvolution_iff_mul_eq_one {θ : B ≃ B} {hθ : M.IsDiagramAutomorphism θ} {w : W} :
    cs.IsTwistedInvolution hθ w ↔ w * cs.diagramAut θ hθ w = 1 := by
  rw [isTwistedInvolution_iff, mul_eq_one_iff_inv_eq, eq_comm]

/-- The identity element $1 \in W$ is a $\theta$-twisted involution. -/
theorem isTwistedInvolution_one {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ) :
    cs.IsTwistedInvolution hθ 1 := by
  rw [isTwistedInvolution_iff, map_one, inv_one]

/-- For $\theta = \mathrm{id}_B$, the $\mathrm{id}_B$-twisted involutions are precisely the
elements $w \in W$ satisfying $w^2 = 1$. -/
theorem isTwistedInvolution_refl_iff {w : W} :
    cs.IsTwistedInvolution (CoxeterMatrix.isDiagramAutomorphism_refl M) w ↔ w ^ 2 = 1 := by
  rw [isTwistedInvolution_iff_mul_eq_one, diagramAut_refl, MulEquiv.refl_apply, sq]

/-- For $\theta = \mathrm{id}_B$, $\mathcal{I}(\mathrm{id}_B) = \{w \in W : w^2 = 1\}$. -/
theorem twistedInvolutions_refl :
    cs.twistedInvolutions (CoxeterMatrix.isDiagramAutomorphism_refl M) = {w : W | w ^ 2 = 1} := by
  ext w
  exact cs.isTwistedInvolution_refl_iff

section TwistedInvolutionClosure

variable {cs}

/-- If $w \in \mathcal{I}(\theta)$, then $w^{-1} \in \mathcal{I}(\theta)$. -/
theorem IsTwistedInvolution.inv {θ : B ≃ B} {hθ : M.IsDiagramAutomorphism θ} {w : W}
    (hw : cs.IsTwistedInvolution hθ w) : cs.IsTwistedInvolution hθ w⁻¹ := by
  rw [isTwistedInvolution_iff] at hw ⊢
  rw [map_inv, hw, inv_inv]

/-- For a diagram involution $\theta$ and $w \in \mathcal{I}(\theta)$, the twisted conjugate
$s_i w s_{\theta(i)}$ belongs to $\mathcal{I}(\theta)$ for every $i \in B$. -/
theorem IsTwistedInvolution.simple_mul_mul_simple {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) (i : B) :
    cs.IsTwistedInvolution hθ.1 (cs.simple i * w * cs.simple (θ i)) := by
  rw [isTwistedInvolution_iff] at hw ⊢
  rw [map_mul, map_mul, diagramAut_simple, diagramAut_simple, hθ.2 i, hw]
  simp [mul_assoc]

/-- Descent symmetry for $\theta$-twisted involutions: for a diagram involution $\theta$ and
$w \in \mathcal{I}(\theta)$, $i$ is a left descent of $w$ if and only if $\theta(i)$ is a right
descent of $w$. -/
theorem IsTwistedInvolution.isLeftDescent_iff_isRightDescent {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) (i : B) :
    cs.IsLeftDescent w i ↔ cs.IsRightDescent w (θ i) := by
  rw [← cs.isRightDescent_diagramAut_iff hθ.1, hθ.2 i, hw, cs.isRightDescent_inv_iff]

/-- If $\theta$ is a diagram involution, $w \in \mathcal{I}(\theta)$, and
$s_i w = w s_{\theta(i)}$, then $s_i w \in \mathcal{I}(\theta)$. -/
theorem IsTwistedInvolution.simple_mul_of_comm {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) {i : B}
    (hcomm : cs.simple i * w = w * cs.simple (θ i)) :
    cs.IsTwistedInvolution hθ.1 (cs.simple i * w) := by
  rw [isTwistedInvolution_iff] at hw
  rw [isTwistedInvolution_iff_mul_eq_one]
  calc
    (cs.simple i * w) * cs.diagramAut θ hθ.1 (cs.simple i * w)
      = (w * cs.simple (θ i)) * (cs.simple (θ i) * w⁻¹) := by
        rw [map_mul, diagramAut_simple, hcomm, hw]
    _ = 1 := by simp [mul_assoc]

end TwistedInvolutionClosure

end TwistedInvolutions

section RichardsonSpringerStepAndWord

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The *Richardson–Springer step* $i \bullet_\theta w$ associated to a bijection
$\theta : B \simeq B$, an index $i \in B$, and an element $w \in W$: it equals $w$ if
$\ell(s_i w) < \ell(w)$, $s_i w$ if $\ell(w) \le \ell(s_i w)$ and $s_i w = w s_{\theta(i)}$, and
$s_i w s_{\theta(i)}$ otherwise. -/
noncomputable def richardsonSpringerStep (θ : B ≃ B) (i : B) (w : W) : W := by
  classical
  exact if cs.IsLeftDescent w i then w
    else if cs.simple i * w = w * cs.simple (θ i) then cs.simple i * w
    else cs.simple i * w * cs.simple (θ i)

/-- Definitional unfolding of `CoxeterSystem.richardsonSpringerStep` as a nested conditional. -/
theorem richardsonSpringerStep_def (θ : B ≃ B) (i : B) (w : W) :
    cs.richardsonSpringerStep θ i w =
      @ite _ (cs.IsLeftDescent w i) (Classical.propDecidable _) w
        (@ite _ (cs.simple i * w = w * cs.simple (θ i)) (Classical.propDecidable _)
          (cs.simple i * w) (cs.simple i * w * cs.simple (θ i))) :=
  rfl

/-- Branch (a) of the Richardson–Springer step: when $i$ is a left descent of $w$,
$i \bullet_\theta w = w$. -/
@[simp]
theorem richardsonSpringerStep_of_isLeftDescent (θ : B ≃ B) {i : B} {w : W}
    (hi : cs.IsLeftDescent w i) :
    cs.richardsonSpringerStep θ i w = w := by
  rw [richardsonSpringerStep_def, ite_eq_left hi]

/-- In branch (a) ($\ell(s_i w) < \ell(w)$), $\ell(i \bullet_\theta w) = \ell(w)$. -/
theorem length_richardsonSpringerStep_of_isLeftDescent (θ : B ≃ B) {i : B} {w : W}
    (hi : cs.IsLeftDescent w i) :
    cs.length (cs.richardsonSpringerStep θ i w) = cs.length w := by
  rw [cs.richardsonSpringerStep_of_isLeftDescent θ hi]

/-- Branch (b) of the Richardson–Springer step: when $i$ is not a left descent of $w$ and
$s_i w = w s_{\theta(i)}$, $i \bullet_\theta w = s_i w$. -/
@[simp]
theorem richardsonSpringerStep_of_comm (θ : B ≃ B) {i : B} {w : W}
    (hi : ¬ cs.IsLeftDescent w i) (hcomm : cs.simple i * w = w * cs.simple (θ i)) :
    cs.richardsonSpringerStep θ i w = cs.simple i * w := by
  rw [richardsonSpringerStep_def, ite_eq_right hi, ite_eq_left hcomm]

/-- In branch (b) ($\ell(w) < \ell(s_i w)$ and $s_i w = w s_{\theta(i)}$),
$\ell(i \bullet_\theta w) = \ell(w) + 1$. -/
theorem length_richardsonSpringerStep_of_comm (θ : B ≃ B) {i : B} {w : W}
    (hi : ¬ cs.IsLeftDescent w i) (hcomm : cs.simple i * w = w * cs.simple (θ i)) :
    cs.length (cs.richardsonSpringerStep θ i w) = cs.length w + 1 := by
  rw [cs.richardsonSpringerStep_of_comm θ hi hcomm]
  exact cs.not_isLeftDescent_iff.mp hi

/-- Branch (c) of the Richardson–Springer step: when $i$ is not a left descent of $w$ and
$s_i w \ne w s_{\theta(i)}$, $i \bullet_\theta w = s_i w s_{\theta(i)}$. -/
@[simp]
theorem richardsonSpringerStep_of_ne_comm (θ : B ≃ B) {i : B} {w : W}
    (hi : ¬ cs.IsLeftDescent w i) (hne : cs.simple i * w ≠ w * cs.simple (θ i)) :
    cs.richardsonSpringerStep θ i w = cs.simple i * w * cs.simple (θ i) := by
  rw [richardsonSpringerStep_def, ite_eq_right hi, ite_eq_right hne]

/-- The *Richardson–Springer word evaluation* $\rho_\theta(\omega) \in W$ obtained by iteratively
applying Richardson–Springer steps from the right starting at $1 \in W$. -/
noncomputable def richardsonSpringerWord (cs : CoxeterSystem M W) (θ : B ≃ B) : List B → W
  | [] => 1
  | i :: ω => cs.richardsonSpringerStep θ i (cs.richardsonSpringerWord θ ω)

/-- Expressing `CoxeterSystem.richardsonSpringerWord` as a right fold of
`CoxeterSystem.richardsonSpringerStep` starting from $1 \in W$. -/
theorem richardsonSpringerWord_def (θ : B ≃ B) (ω : List B) :
    cs.richardsonSpringerWord θ ω = ω.foldr (cs.richardsonSpringerStep θ) 1 := by
  induction ω with
  | nil => rfl
  | cons i ω ih => exact congrArg (cs.richardsonSpringerStep θ i) ih

/-- The empty word evaluates to $1 \in W$ under the Richardson–Springer word action. -/
@[simp, grind =]
theorem richardsonSpringerWord_nil (θ : B ≃ B) :
    cs.richardsonSpringerWord θ [] = 1 :=
  rfl

/-- Prepending a letter $i \in B$ to a word $\omega$ applies the Richardson–Springer step
$i \bullet_\theta -$ to $\rho_\theta(\omega)$. -/
@[simp, grind =]
theorem richardsonSpringerWord_cons (θ : B ≃ B) (i : B) (ω : List B) :
    cs.richardsonSpringerWord θ (i :: ω) =
      cs.richardsonSpringerStep θ i (cs.richardsonSpringerWord θ ω) :=
  rfl

/-- Concatenating two words evaluates $\omega_2$ first and then right-folds the steps of
$\omega_1$ onto $\rho_\theta(\omega_2)$. -/
@[simp, grind =]
theorem richardsonSpringerWord_append (θ : B ≃ B) (ω₁ ω₂ : List B) :
    cs.richardsonSpringerWord θ (ω₁ ++ ω₂) =
      ω₁.foldr (cs.richardsonSpringerStep θ) (cs.richardsonSpringerWord θ ω₂) := by
  induction ω₁ with
  | nil => rfl
  | cons i ω₁ ih => simp [ih]

/-- Prepending a simple reflection $s_i$ that is not a left descent of $w$ yields a Bruhat step
$w \to s_i w$. -/
theorem bruhatStep_simple_mul_of_not_isLeftDescent {i : B} {w : W} (hi : ¬ cs.IsLeftDescent w i) :
    cs.BruhatStep w (cs.simple i * w) := by
  refine cs.bruhatStep_simple_mul i ?_
  rw [cs.not_isLeftDescent_iff.mp hi]
  omega

section ActionAndGeneration

variable {cs}

/-- For a diagram involution $\theta$, $\mathcal{I}(\theta)$ is closed under every
Richardson–Springer step $i \bullet_\theta -$. -/
theorem IsTwistedInvolution.richardsonSpringerStep {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) (i : B) :
    cs.IsTwistedInvolution hθ.1 (cs.richardsonSpringerStep θ i w) := by
  by_cases hi : cs.IsLeftDescent w i
  · rwa [cs.richardsonSpringerStep_of_isLeftDescent θ hi]
  · by_cases hcomm : cs.simple i * w = w * cs.simple (θ i)
    · rw [cs.richardsonSpringerStep_of_comm θ hi hcomm]
      exact hw.simple_mul_of_comm hθ hcomm
    · rw [cs.richardsonSpringerStep_of_ne_comm θ hi hcomm]
      exact hw.simple_mul_mul_simple hθ i

/-- Every Richardson–Springer word $\rho_\theta(\omega)$ evaluates to a $\theta$-twisted involution
when $\theta$ is a diagram involution. -/
theorem isTwistedInvolution_richardsonSpringerWord {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    (ω : List B) :
    cs.IsTwistedInvolution hθ.1 (cs.richardsonSpringerWord θ ω) := by
  induction ω with
  | nil => exact cs.isTwistedInvolution_one hθ.1
  | cons i ω ih => exact ih.richardsonSpringerStep hθ i

/-- In branch (c) ($\neg\mathrm{IsLeftDescent}(w, i)$ and $s_i w \ne w s_{\theta(i)}$) for
$w \in \mathcal{I}(\theta)$, twisted conjugation increases Coxeter length by $2$:
$\ell(s_i w s_{\theta(i)}) = \ell(w) + 2$. -/
theorem IsTwistedInvolution.length_simple_mul_mul_simple_of_ne_comm {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) {i : B}
    (hi : ¬ cs.IsLeftDescent w i) (hne : cs.simple i * w ≠ w * cs.simple (θ i)) :
    cs.length (cs.simple i * w * cs.simple (θ i)) = cs.length w + 2 := by
  have hl : cs.length (cs.simple i * w) = cs.length w + 1 := cs.not_isLeftDescent_iff.mp hi
  have hr : cs.length (w * cs.simple (θ i)) = cs.length w + 1 :=
    cs.not_isRightDescent_iff.mp (mt (hw.isLeftDescent_iff_isRightDescent hθ i).mpr hi)
  rcases cs.length_mul_simple (cs.simple i * w) (θ i) with hup | hdown
  · rw [hup, hl]
  · exfalso
    have heq : cs.length (cs.simple i * w * cs.simple (θ i)) = cs.length w := by omega
    exact hne (cs.simple_mul_eq_mul_simple_of_length_eq heq (hl.trans hr.symm))

/-- In branch (c) for $w \in \mathcal{I}(\theta)$, right multiplication by $s_{\theta(i)}$ is a
second strict Bruhat step $s_i w \to s_i w s_{\theta(i)}$. -/
theorem IsTwistedInvolution.bruhatStep_right_of_ne_comm {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) {i : B}
    (hi : ¬ cs.IsLeftDescent w i) (hne : cs.simple i * w ≠ w * cs.simple (θ i)) :
    cs.BruhatStep (cs.simple i * w) (cs.simple i * w * cs.simple (θ i)) := by
  refine cs.bruhatStep_mul_simple (θ i) ?_
  rw [cs.not_isLeftDescent_iff.mp hi, hw.length_simple_mul_mul_simple_of_ne_comm hθ hi hne]
  omega

/-- Two-step strict Bruhat chain $w < s_i w < s_i w s_{\theta(i)}$ in `cs.bruhatPartialOrder` for
branch (c) on $\mathcal{I}(\theta)$. -/
theorem IsTwistedInvolution.bruhatPartialOrder_lt_chain_of_ne_comm {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) {i : B}
    (hi : ¬ cs.IsLeftDescent w i) (hne : cs.simple i * w ≠ w * cs.simple (θ i)) :
    cs.bruhatPartialOrder.lt w (cs.simple i * w) ∧
      cs.bruhatPartialOrder.lt (cs.simple i * w) (cs.simple i * w * cs.simple (θ i)) := by
  have hs1 := cs.bruhatStep_simple_mul_of_not_isLeftDescent hi
  have hs2 := hw.bruhatStep_right_of_ne_comm hθ hi hne
  refine ⟨cs.bruhatPartialOrder_lt.mpr ⟨hs1.bruhatLE, fun h ↦ hs1.length_lt.ne (congrArg _ h)⟩,
    cs.bruhatPartialOrder_lt.mpr ⟨hs2.bruhatLE, fun h ↦ hs2.length_lt.ne (congrArg _ h)⟩⟩

/-- In branch (c) for $w \in \mathcal{I}(\theta)$, $\ell(i \bullet_\theta w) = \ell(w) + 2$. -/
theorem IsTwistedInvolution.length_richardsonSpringerStep_of_ne_comm {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) {i : B}
    (hi : ¬ cs.IsLeftDescent w i) (hne : cs.simple i * w ≠ w * cs.simple (θ i)) :
    cs.length (cs.richardsonSpringerStep θ i w) = cs.length w + 2 := by
  rw [cs.richardsonSpringerStep_of_ne_comm θ hi hne]
  exact hw.length_simple_mul_mul_simple_of_ne_comm hθ hi hne

/-- Exact three-branch Coxeter length trichotomy for $i \bullet_\theta w$ on
$\mathcal{I}(\theta)$. -/
theorem IsTwistedInvolution.richardsonSpringerStep_trichotomy {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) (i : B) :
    (cs.IsLeftDescent w i ∧ cs.richardsonSpringerStep θ i w = w ∧
        cs.length (cs.richardsonSpringerStep θ i w) = cs.length w) ∨
      (¬ cs.IsLeftDescent w i ∧ cs.simple i * w = w * cs.simple (θ i) ∧
        cs.richardsonSpringerStep θ i w = cs.simple i * w ∧
        cs.length (cs.richardsonSpringerStep θ i w) = cs.length w + 1) ∨
      (¬ cs.IsLeftDescent w i ∧ cs.simple i * w ≠ w * cs.simple (θ i) ∧
        cs.richardsonSpringerStep θ i w = cs.simple i * w * cs.simple (θ i) ∧
        cs.BruhatStep w (cs.simple i * w) ∧
        cs.BruhatStep (cs.simple i * w) (cs.simple i * w * cs.simple (θ i)) ∧
        cs.length (cs.richardsonSpringerStep θ i w) = cs.length w + 2) := by
  by_cases hi : cs.IsLeftDescent w i
  · exact Or.inl ⟨hi, cs.richardsonSpringerStep_of_isLeftDescent θ hi,
      cs.length_richardsonSpringerStep_of_isLeftDescent θ hi⟩
  · by_cases hcomm : cs.simple i * w = w * cs.simple (θ i)
    · exact Or.inr (Or.inl ⟨hi, hcomm, cs.richardsonSpringerStep_of_comm θ hi hcomm,
        cs.length_richardsonSpringerStep_of_comm θ hi hcomm⟩)
    · exact Or.inr (Or.inr ⟨hi, hcomm, cs.richardsonSpringerStep_of_ne_comm θ hi hcomm,
        cs.bruhatStep_simple_mul_of_not_isLeftDescent hi,
        hw.bruhatStep_right_of_ne_comm hθ hi hcomm,
        hw.length_richardsonSpringerStep_of_ne_comm hθ hi hcomm⟩)

/-- For every $w \in \mathcal{I}(\theta)$ and $i \in B$, $i$ is a left descent of
$i \bullet_\theta w$. -/
theorem IsTwistedInvolution.isLeftDescent_richardsonSpringerStep {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) (i : B) :
    cs.IsLeftDescent (cs.richardsonSpringerStep θ i w) i := by
  by_cases hi : cs.IsLeftDescent w i
  · rwa [cs.richardsonSpringerStep_of_isLeftDescent θ hi]
  · by_cases hcomm : cs.simple i * w = w * cs.simple (θ i)
    · rw [cs.richardsonSpringerStep_of_comm θ hi hcomm, cs.isLeftDescent_iff_not_isLeftDescent_mul,
        cs.simple_mul_simple_cancel_left]
      exact hi
    · rw [cs.richardsonSpringerStep_of_ne_comm θ hi hcomm, cs.isLeftDescent_iff,
        ← mul_assoc, cs.simple_mul_simple_cancel_left,
        hw.length_simple_mul_mul_simple_of_ne_comm hθ hi hcomm,
        cs.not_isRightDescent_iff.mp (mt (hw.isLeftDescent_iff_isRightDescent hθ i).mpr hi)]

/-- Idempotence of the Richardson–Springer operator on $\mathcal{I}(\theta)$:
$i \bullet_\theta (i \bullet_\theta w) = i \bullet_\theta w$. -/
theorem IsTwistedInvolution.richardsonSpringerStep_idem {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) (i : B) :
    cs.richardsonSpringerStep θ i (cs.richardsonSpringerStep θ i w) =
      cs.richardsonSpringerStep θ i w :=
  cs.richardsonSpringerStep_of_isLeftDescent θ (hw.isLeftDescent_richardsonSpringerStep hθ i)

/-- Every Richardson–Springer step on $\mathcal{I}(\theta)$ moves upward in the Bruhat order:
$w \le i \bullet_\theta w$. -/
theorem IsTwistedInvolution.bruhatLE_richardsonSpringerStep {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) (i : B) :
    cs.BruhatLE w (cs.richardsonSpringerStep θ i w) := by
  by_cases hi : cs.IsLeftDescent w i
  · rw [cs.richardsonSpringerStep_of_isLeftDescent θ hi]
  · have hstep1 := cs.bruhatStep_simple_mul_of_not_isLeftDescent hi
    by_cases hcomm : cs.simple i * w = w * cs.simple (θ i)
    · rw [cs.richardsonSpringerStep_of_comm θ hi hcomm]
      exact hstep1.bruhatLE
    · rw [cs.richardsonSpringerStep_of_ne_comm θ hi hcomm]
      exact hstep1.bruhatLE.tail (hw.bruhatStep_right_of_ne_comm hθ hi hcomm)

/-- Each Richardson–Springer step on $\mathcal{I}(\theta)$ increases Coxeter length by at most
$2$. -/
theorem IsTwistedInvolution.length_richardsonSpringerStep_le {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) (i : B) :
    cs.length (cs.richardsonSpringerStep θ i w) ≤ cs.length w + 2 := by
  by_cases hi : cs.IsLeftDescent w i
  · rw [cs.richardsonSpringerStep_of_isLeftDescent θ hi]; omega
  · by_cases hcomm : cs.simple i * w = w * cs.simple (θ i)
    · rw [cs.length_richardsonSpringerStep_of_comm θ hi hcomm]; omega
    · rw [hw.length_richardsonSpringerStep_of_ne_comm hθ hi hcomm]

/-- For any word $\omega$ in $B$ and diagram involution $\theta$,
$\ell(\rho_\theta(\omega)) \le 2|\omega|$. -/
theorem length_richardsonSpringerWord_le {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ) (ω : List B) :
    cs.length (cs.richardsonSpringerWord θ ω) ≤ 2 * ω.length := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hstep :=
      (cs.isTwistedInvolution_richardsonSpringerWord hθ ω).length_richardsonSpringerStep_le hθ i
    rw [richardsonSpringerWord_cons, List.length_cons]
    omega

/-- Every $\theta$-twisted involution $w \in \mathcal{I}(\theta)$ is generated from $1$ by a word
$\omega$ of length at most $\ell(w)$. -/
theorem IsTwistedInvolution.exists_richardsonSpringerWord_length_le {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) :
    ∃ ω : List B, cs.richardsonSpringerWord θ ω = w ∧ ω.length ≤ cs.length w := by
  suffices H : ∀ n : ℕ, ∀ w : W, cs.IsTwistedInvolution hθ.1 w → cs.length w ≤ n →
      ∃ ω : List B, cs.richardsonSpringerWord θ ω = w ∧ ω.length ≤ cs.length w from
    H (cs.length w) w hw le_rfl
  intro n
  induction n with
  | zero =>
    intro w _ hlen
    rw [Nat.le_zero, cs.length_eq_zero_iff] at hlen
    subst hlen
    exact ⟨[], rfl, Nat.zero_le _⟩
  | succ n ih =>
    intro w hw hlen
    rcases eq_or_ne w 1 with rfl | hne1
    · exact ⟨[], rfl, Nat.zero_le _⟩
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne1
    have hsiw : cs.length (cs.simple i * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp hi
    by_cases hcomm : cs.simple i * w = w * cs.simple (θ i)
    · let w' := cs.simple i * w
      have hw' : cs.IsTwistedInvolution hθ.1 w' := hw.simple_mul_of_comm hθ hcomm
      have hlen_w' : cs.length w' + 1 = cs.length w := hsiw
      have hlen' : cs.length w' ≤ n := by omega
      obtain ⟨ω', hω', hω'len⟩ := ih w' hw' hlen'
      have hnot_desc : ¬ cs.IsLeftDescent w' i := by
        rw [cs.not_isLeftDescent_iff]
        have hmul : cs.simple i * w' = w := cs.simple_mul_simple_cancel_left i
        rw [hmul, ← hlen_w']
      have hcomm' : cs.simple i * w' = w' * cs.simple (θ i) := by
        change cs.simple i * (cs.simple i * w) = cs.simple i * w * cs.simple (θ i)
        rw [cs.simple_mul_simple_cancel_left, hcomm, mul_assoc, cs.simple_mul_simple_self, mul_one]
      refine ⟨i :: ω', ?_, ?_⟩
      · rw [richardsonSpringerWord_cons, hω', cs.richardsonSpringerStep_of_comm θ hnot_desc hcomm']
        exact cs.simple_mul_simple_cancel_left i
      · rw [List.length_cons]
        omega
    · let w' := cs.simple i * w * cs.simple (θ i)
      have hw' : cs.IsTwistedInvolution hθ.1 w' := hw.simple_mul_mul_simple hθ i
      have hws : cs.length (w * cs.simple (θ i)) + 1 = cs.length w :=
        cs.isRightDescent_iff.mp ((hw.isLeftDescent_iff_isRightDescent hθ i).mp hi)
      have hsiw' : cs.simple i * w' = w * cs.simple (θ i) := by
        change cs.simple i * (cs.simple i * w * cs.simple (θ i)) = w * cs.simple (θ i)
        rw [← mul_assoc, cs.simple_mul_simple_cancel_left]
      have hlen_w' : cs.length w' + 2 = cs.length w := by
        rcases cs.length_simple_mul w' i with h1 | h2
        · rw [hsiw'] at h1; rw [← hws, h1]
        · exfalso
          have hsi_ws : cs.simple i * (w * cs.simple (θ i)) = w' := (mul_assoc _ _ _).symm
          have hu1 : cs.length (cs.simple i * (w * cs.simple (θ i))) =
              cs.length (w * cs.simple (θ i)) + 1 := by rw [hsi_ws, ← h2, hsiw']
          have hu2 : cs.length ((w * cs.simple (θ i)) * cs.simple (θ i)) =
              cs.length (w * cs.simple (θ i)) + 1 := by
            rw [cs.simple_mul_simple_cancel_right, ← hws]
          have hu3 : cs.length (cs.simple i * (w * cs.simple (θ i)) * cs.simple (θ i)) =
              cs.length (w * cs.simple (θ i)) := by
            have hc : cs.simple i * (w * cs.simple (θ i)) * cs.simple (θ i) = cs.simple i * w := by
              rw [← mul_assoc, cs.simple_mul_simple_cancel_right]
            rw [hc]; omega
          have heq := cs.simple_mul_eq_mul_simple_of_length_eq hu3 (hu1.trans hu2.symm)
          rw [cs.simple_mul_simple_cancel_right] at heq
          exact hcomm (by simpa [← mul_assoc] using (congrArg (cs.simple i * ·) heq).symm)
      obtain ⟨ω', hω', hω'len⟩ := ih w' hw' (by omega)
      have hnot_desc : ¬ cs.IsLeftDescent w' i := by rw [cs.not_isLeftDescent_iff, hsiw']; omega
      have hne' : cs.simple i * w' ≠ w' * cs.simple (θ i) := by
        rw [hsiw']
        change w * cs.simple (θ i) ≠ cs.simple i * w * cs.simple (θ i) * cs.simple (θ i)
        rw [cs.simple_mul_simple_cancel_right]; exact Ne.symm hcomm
      refine ⟨i :: ω', ?_, by rw [List.length_cons]; omega⟩
      rw [richardsonSpringerWord_cons, hω', cs.richardsonSpringerStep_of_ne_comm θ hnot_desc hne']
      change cs.simple i * (cs.simple i * w * cs.simple (θ i)) * cs.simple (θ i) = w
      rw [← mul_assoc, cs.simple_mul_simple_cancel_left, cs.simple_mul_simple_cancel_right]

/-- Every $\theta$-twisted involution $w \in \mathcal{I}(\theta)$ is generated from $1$ by a finite
Richardson–Springer word $\omega$ in $B$. -/
theorem IsTwistedInvolution.exists_richardsonSpringerWord_eq {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) :
    ∃ ω : List B, cs.richardsonSpringerWord θ ω = w :=
  let ⟨ω, hω, _⟩ := hw.exists_richardsonSpringerWord_length_le hθ; ⟨ω, hω⟩

/-- Existence of a word length realizing $w \in \mathcal{I}(\theta)$ via $\rho_\theta$. -/
theorem IsTwistedInvolution.exists_length_richardsonSpringerWord {θ : B ≃ B}
    (hθ : M.IsDiagramInvolution θ) {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) :
    ∃ n : ℕ, ∃ ω : List B, ω.length = n ∧ cs.richardsonSpringerWord θ ω = w :=
  let ⟨ω, hω⟩ := hw.exists_richardsonSpringerWord_eq hθ; ⟨ω.length, ω, rfl, hω⟩

end ActionAndGeneration

/-- The *Richardson–Springer rank*
$\ell_\theta^{\mathrm{RS}}(w) = \min\{|\omega| : \rho_\theta(\omega) = w\}$ of a $\theta$-twisted
involution $w \in \mathcal{I}(\theta)$ for a diagram involution $\theta$. -/
noncomputable def richardsonSpringerRank {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) : ℕ :=
  @Nat.find (fun n ↦ ∃ ω : List B, ω.length = n ∧ cs.richardsonSpringerWord θ ω = w)
    (Classical.decPred _) (hw.exists_length_richardsonSpringerWord hθ)

/-- Definitional unfolding of `CoxeterSystem.richardsonSpringerRank` via `Nat.find`. -/
theorem richardsonSpringerRank_def {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) :
    cs.richardsonSpringerRank hθ hw =
      @Nat.find (fun n ↦ ∃ ω : List B, ω.length = n ∧ cs.richardsonSpringerWord θ ω = w)
        (Classical.decPred _) (hw.exists_length_richardsonSpringerWord hθ) :=
  rfl

/-- Every $w \in \mathcal{I}(\theta)$ admits a word $\omega$ of length
$\ell_\theta^{\mathrm{RS}}(w)$ with $\rho_\theta(\omega) = w$. -/
theorem exists_richardsonSpringerWord_length_eq_rank {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) :
    ∃ ω : List B,
      ω.length = cs.richardsonSpringerRank hθ hw ∧ cs.richardsonSpringerWord θ ω = w := by
  rw [richardsonSpringerRank_def]
  exact @Nat.find_spec (fun n ↦ ∃ ω : List B, ω.length = n ∧ cs.richardsonSpringerWord θ ω = w)
    (Classical.decPred _) (hw.exists_length_richardsonSpringerWord hθ)

/-- Minimality of the Richardson–Springer rank: if $\rho_\theta(\omega) = w$, then
$\ell_\theta^{\mathrm{RS}}(w) \le |\omega|$. -/
theorem richardsonSpringerRank_le_length_of_eq {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) {ω : List B}
    (hω : cs.richardsonSpringerWord θ ω = w) :
    cs.richardsonSpringerRank hθ hw ≤ ω.length := by
  rw [richardsonSpringerRank_def]
  exact @Nat.find_min' (fun n ↦ ∃ ω : List B, ω.length = n ∧ cs.richardsonSpringerWord θ ω = w)
    (Classical.decPred _) (hw.exists_length_richardsonSpringerWord hθ) ω.length ⟨ω, rfl, hω⟩

/-- Identification of `richardsonSpringerRank` with the infimum of lengths of words generating
$w$. -/
theorem richardsonSpringerRank_eq_sInf {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) :
    cs.richardsonSpringerRank hθ hw =
      sInf {n : ℕ | ∃ ω : List B, ω.length = n ∧ cs.richardsonSpringerWord θ ω = w} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, cs.exists_richardsonSpringerWord_length_eq_rank hθ hw⟩ ?_
    rintro n ⟨ω, rfl, hω⟩
    exact cs.richardsonSpringerRank_le_length_of_eq hθ hw hω
  · exact Nat.sInf_le (cs.exists_richardsonSpringerWord_length_eq_rank hθ hw)

/-- The Richardson–Springer rank of $1 \in \mathcal{I}(\theta)$ is $0$. -/
@[simp]
theorem richardsonSpringerRank_one {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ) :
    cs.richardsonSpringerRank hθ (cs.isTwistedInvolution_one hθ.1) = 0 :=
  Nat.eq_zero_of_le_zero
    (cs.richardsonSpringerRank_le_length_of_eq hθ (cs.isTwistedInvolution_one hθ.1) (ω := []) rfl)

/-- Lower bound in the Richardson–Springer rank inequality:
$\ell_\theta^{\mathrm{RS}}(w) \le \ell(w)$ for every $w \in \mathcal{I}(\theta)$. -/
theorem richardsonSpringerRank_le_length {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) :
    cs.richardsonSpringerRank hθ hw ≤ cs.length w := by
  obtain ⟨ω, hω, hlen⟩ := hw.exists_richardsonSpringerWord_length_le hθ
  exact (cs.richardsonSpringerRank_le_length_of_eq hθ hw hω).trans hlen

/-- Upper bound in the Richardson–Springer rank inequality:
$\ell(w) \le 2\,\ell_\theta^{\mathrm{RS}}(w)$ for every $w \in \mathcal{I}(\theta)$. -/
theorem length_le_two_mul_richardsonSpringerRank {θ : B ≃ B} (hθ : M.IsDiagramInvolution θ)
    {w : W} (hw : cs.IsTwistedInvolution hθ.1 w) :
    cs.length w ≤ 2 * cs.richardsonSpringerRank hθ hw := by
  obtain ⟨ω, hlen, rfl⟩ := cs.exists_richardsonSpringerWord_length_eq_rank hθ hw
  rw [← hlen]
  exact cs.length_richardsonSpringerWord_le hθ ω

end RichardsonSpringerStepAndWord

section ConcretePermWitnesses

open TauCeti

/-- On $\mathfrak{S}_3$ (`TauCeti.permCoxeterSystem 3`, type $A_2$), the diagram involution
$\mathrm{revPerm}$ lifts to conjugation by the longest permutation $\mathrm{revPerm}$. -/
theorem permCoxeterSystem_three_diagramAut_eq_conj :
    (permCoxeterSystem 3).diagramAut Fin.revPerm
        CoxeterMatrix.isDiagramInvolution_A_two_revPerm.1 =
      MulAut.conj (Fin.revPerm : Equiv.Perm (Fin 3)) := by
  refine MulEquiv.toMonoidHom_injective ((permCoxeterSystem 3).ext_simple fun i ↦ ?_)
  change (permCoxeterSystem 3).diagramAut Fin.revPerm
      CoxeterMatrix.isDiagramInvolution_A_two_revPerm.1
      ((permCoxeterSystem 3).simple i) =
    MulAut.conj (Fin.revPerm : Equiv.Perm (Fin 3)) ((permCoxeterSystem 3).simple i)
  rw [CoxeterSystem.diagramAut_simple, permCoxeterSystem_simple (n := 3),
    permCoxeterSystem_simple (n := 3), MulAut.conj_apply]
  fin_cases i <;>
    simp only [BraidGroup.transposition_eq_swap_castSucc_succ] <;> decide

/-- The longest permutation $w_0 = \mathrm{revPerm} \in \mathfrak{S}_3$ is a nontrivial
$\mathrm{revPerm}$-twisted involution for `TauCeti.permCoxeterSystem 3`. -/
theorem isTwistedInvolution_permCoxeterSystem_three_revPerm :
    (permCoxeterSystem 3).IsTwistedInvolution
      CoxeterMatrix.isDiagramInvolution_A_two_revPerm.1 Fin.revPerm := by
  rw [IsTwistedInvolution, permCoxeterSystem_three_diagramAut_eq_conj, MulAut.conj_apply]
  decide

/-- The simple transposition $s_0 = (0\;1) \in \mathfrak{S}_3$ is not a
$\mathrm{revPerm}$-twisted involution for `TauCeti.permCoxeterSystem 3`. -/
theorem not_isTwistedInvolution_permCoxeterSystem_three_simple_zero :
    ¬ (permCoxeterSystem 3).IsTwistedInvolution
        CoxeterMatrix.isDiagramInvolution_A_two_revPerm.1
        ((permCoxeterSystem 3).simple 0) := by
  rw [IsTwistedInvolution, diagramAut_simple, inv_simple,
    permCoxeterSystem_simple (n := 3), permCoxeterSystem_simple (n := 3)]
  simp only [BraidGroup.transposition_eq_swap_castSucc_succ]
  decide

/-- The longest permutation $w_0 = \mathrm{revPerm} \in \mathfrak{S}_3$ has Coxeter length $3$. -/
theorem length_permCoxeterSystem_three_revPerm :
    (permCoxeterSystem 3).length Fin.revPerm = 3 := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  decide

/-- On $\mathfrak{S}_3$ with diagram involution $\mathrm{revPerm}$, the word $[1, 0]$ generates the
longest element $w_0 = \mathrm{revPerm}$. -/
theorem richardsonSpringerWord_permCoxeterSystem_three_one_zero :
    (permCoxeterSystem 3).richardsonSpringerWord Fin.revPerm [1, 0] = Fin.revPerm := by
  have hs0 : (permCoxeterSystem 3).simple 0 = Equiv.swap 0 1 := by
    rw [permCoxeterSystem_simple (n := 3), BraidGroup.transposition_eq_swap_castSucc_succ]
    rfl
  have hs1 : (permCoxeterSystem 3).simple 1 = Equiv.swap 1 2 := by
    rw [permCoxeterSystem_simple (n := 3), BraidGroup.transposition_eq_swap_castSucc_succ]
    rfl
  have hrev0 : (Fin.revPerm : Equiv.Perm (Fin 2)) 0 = 1 := by decide
  have hrev1 : (Fin.revPerm : Equiv.Perm (Fin 2)) 1 = 0 := by decide
  have hstep0 : (permCoxeterSystem 3).richardsonSpringerStep Fin.revPerm 0 1 =
      Equiv.swap 0 1 * Equiv.swap 1 2 := by
    have hnd : ¬ (permCoxeterSystem 3).IsLeftDescent 1 0 :=
      (permCoxeterSystem 3).not_isLeftDescent_one 0
    have hne : (permCoxeterSystem 3).simple 0 * 1 ≠
        1 * (permCoxeterSystem 3).simple (Fin.revPerm 0) := by
      rw [mul_one, one_mul, hrev0, hs0, hs1]
      decide
    rw [(permCoxeterSystem 3).richardsonSpringerStep_of_ne_comm Fin.revPerm hnd hne,
      mul_one, hrev0, hs0, hs1]
  have hstep1 : (permCoxeterSystem 3).richardsonSpringerStep Fin.revPerm 1
      (Equiv.swap 0 1 * Equiv.swap 1 2) = Fin.revPerm := by
    have hlen_u : (permCoxeterSystem 3).length (Equiv.swap 0 1 * Equiv.swap 1 2) = 2 := by
      rw [permCoxeterSystem_length_eq_card_inversion]
      decide
    have hmul_rev : (permCoxeterSystem 3).simple 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) =
        Fin.revPerm := by
      rw [hs1]
      decide
    have hnd : ¬ (permCoxeterSystem 3).IsLeftDescent (Equiv.swap 0 1 * Equiv.swap 1 2) 1 := by
      rw [(permCoxeterSystem 3).not_isLeftDescent_iff, hmul_rev,
        length_permCoxeterSystem_three_revPerm, hlen_u]
    have hcomm : (permCoxeterSystem 3).simple 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) =
        (Equiv.swap 0 1 * Equiv.swap 1 2) * (permCoxeterSystem 3).simple (Fin.revPerm 1) := by
      rw [hrev1, hs0, hs1]
      decide
    rw [(permCoxeterSystem 3).richardsonSpringerStep_of_comm Fin.revPerm hnd hcomm, hmul_rev]
  rw [richardsonSpringerWord_cons, richardsonSpringerWord_cons, richardsonSpringerWord_nil,
    hstep0, hstep1]

/-- On $\mathfrak{S}_3$ with diagram involution $\mathrm{revPerm}$, the longest element
$w_0 = \mathrm{revPerm}$ of Coxeter length $3$ has Richardson–Springer rank $2$, strictly witnessing
both inequalities $2 \le 3 \le 4$. -/
theorem richardsonSpringerRank_permCoxeterSystem_three_revPerm :
    (permCoxeterSystem 3).richardsonSpringerRank
      CoxeterMatrix.isDiagramInvolution_A_two_revPerm
      isTwistedInvolution_permCoxeterSystem_three_revPerm = 2 := by
  have hle := (permCoxeterSystem 3).richardsonSpringerRank_le_length_of_eq
    CoxeterMatrix.isDiagramInvolution_A_two_revPerm
    isTwistedInvolution_permCoxeterSystem_three_revPerm
    richardsonSpringerWord_permCoxeterSystem_three_one_zero
  have h2le := (permCoxeterSystem 3).length_le_two_mul_richardsonSpringerRank
    CoxeterMatrix.isDiagramInvolution_A_two_revPerm
    isTwistedInvolution_permCoxeterSystem_three_revPerm
  rw [length_permCoxeterSystem_three_revPerm] at h2le
  simp only [List.length_cons, List.length_nil] at hle
  omega

end ConcretePermWitnesses

end CoxeterSystem
