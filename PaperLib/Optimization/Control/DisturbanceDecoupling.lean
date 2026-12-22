module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases

/-!
# Controlled and Conditioned Invariance and Output-Feedback Disturbance Decoupling

This module develops geometric control theory for finite-dimensional linear systems over a field
$k$, culminating in the Wonham–Basile–Marro state-feedback and output-injection friend theorems,
combined output-feedback invariance, the Hamano–Furuta static output-feedback disturbance
decoupling theorem, matrix and continuous-time matrix-exponential bridges over $\mathbb{R}$, and
concrete separation witnesses on `Fin 2 → ℝ` and `Fin 3 → ℝ`:

1. **Controlled and conditioned invariance of submodules (`LinearMap`)**:
   - Controlled invariance `LinearMap.IsControlledInvariant` ($A(W) \subseteq W + \mathrm{im}(B)$),
     lattice closure (`.bot`, `.top`, `.sup`, `.iSup`), and the Wonham–Basile–Marro state-feedback
     friend equivalence `LinearMap.isControlledInvariant_iff_exists_friend`.
   - Conditioned invariance `LinearMap.IsConditionedInvariant` ($A(W \cap \ker C) \subseteq W$),
     lattice closure (`.bot`, `.top`, `.inf`), and the Basile–Marro output-injection friend
     equivalence `LinearMap.isConditionedInvariant_iff_exists_friend`.
   - Combined static output-feedback invariance `LinearMap.exists_outputFeedback_invariant_iff` and
     the Hamano–Furuta static output-feedback disturbance decoupling theorem
     `LinearMap.exists_outputFeedback_decoupling_iff` (together with state-feedback disturbance
     decoupling `LinearMap.exists_stateFeedback_decoupling_iff`).
2. **Matrix and continuous-time ODE bridges (`Matrix`)**:
   - Matrix predicates `Matrix.IsControlledInvariant` and `Matrix.IsConditionedInvariant` via
     `Matrix.mulVecLin`, friend equivalences (`Matrix.isControlledInvariant_iff_exists_friend`,
     `Matrix.isConditionedInvariant_iff_exists_friend`), output-feedback invariance
     `Matrix.exists_outputFeedback_invariant_iff`, and matrix disturbance decoupling
     `Matrix.exists_outputFeedback_decoupling_iff`.
   - Continuous-time matrix-exponential annihilation
     `Matrix.exp_mul_eq_zero_of_forall_pow_mul_eq_zero`: if $T M^r D = 0$ for all
     $r \in \mathbb{N}$, then $T \exp(t M) D = 0$ for all $t \in \mathbb{R}$.
   - Concrete positive and negative witnesses on `Fin 2 → ℝ` and `Fin 3 → ℝ`, including a
     three-dimensional system admitting state-feedback decoupling while lacking any intermediate
     $(A, B)$- and $(C, A)$-invariant subspace for static output feedback.

## Main declarations

- `LinearMap.IsControlledInvariant`, `LinearMap.isControlledInvariant_def`,
  `LinearMap.isControlledInvariant_iff`, `LinearMap.IsControlledInvariant.bot`,
  `LinearMap.IsControlledInvariant.top`, `LinearMap.IsControlledInvariant.sup`,
  `LinearMap.IsControlledInvariant.iSup`, `LinearMap.isControlledInvariant_iff_exists_friend`.
- `LinearMap.IsConditionedInvariant`, `LinearMap.isConditionedInvariant_def`,
  `LinearMap.isConditionedInvariant_iff`, `LinearMap.IsConditionedInvariant.bot`,
  `LinearMap.IsConditionedInvariant.top`, `LinearMap.IsConditionedInvariant.inf`,
  `LinearMap.isConditionedInvariant_iff_exists_friend`.
- `LinearMap.exists_outputFeedback_invariant_iff`,
  `LinearMap.exists_outputFeedback_decoupling_iff`,
  `LinearMap.exists_stateFeedback_decoupling_iff`.
- `Matrix.IsControlledInvariant`, `Matrix.isControlledInvariant_def`,
  `Matrix.isControlledInvariant_iff`, `Matrix.IsConditionedInvariant`,
  `Matrix.isConditionedInvariant_def`, `Matrix.isConditionedInvariant_iff`,
  `Matrix.isControlledInvariant_iff_exists_friend`,
  `Matrix.isConditionedInvariant_iff_exists_friend`,
  `Matrix.exists_outputFeedback_invariant_iff`,
  `Matrix.exists_outputFeedback_decoupling_iff`,
  `Matrix.exists_stateFeedback_decoupling_iff`,
  `Matrix.exp_mul_eq_zero_of_forall_pow_mul_eq_zero`.
- Concrete witnesses on `Fin 2 → ℝ` and `Fin 3 → ℝ`:
  `Matrix.exists_outputFeedback_decoupling_witness_fin_two`,
  `Matrix.exists_outputFeedback_decoupling_witness_fin_three`.

## References

* Luca Claude Gino Lebon, Jorke de Vlas, Johannes K. Fichte, Claudio Altafini, *A
  Polynomial-Time Algorithm for the Minimal Input/Output Node Cardinality Disturbance Decoupling
  Problem over Networks via Output Feedback*, arXiv:2610.22735 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

/-! ## Part 1: Controlled and Conditioned Invariance of Submodules -/

namespace LinearMap

section InvarianceDefinitions
variable {k V U Y : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]

/-- A submodule $W \subseteq V$ is $(A, B)$-*controlled invariant* if
$A(W) \subseteq W + \mathrm{im}(B)$. -/
def IsControlledInvariant (A : V →ₗ[k] V) (B : U →ₗ[k] V) (W : Submodule k V) : Prop :=
  W.map A ≤ W ⊔ LinearMap.range B

/-- Defining lattice inequality for `LinearMap.IsControlledInvariant`. -/
theorem isControlledInvariant_def (A : V →ₗ[k] V) (B : U →ₗ[k] V) (W : Submodule k V) :
    A.IsControlledInvariant B W = (W.map A ≤ W ⊔ LinearMap.range B) := rfl

/-- Characterization of `LinearMap.IsControlledInvariant` as $W.\mathrm{map}\,A \le W \sqcup
\mathrm{range}\,B$. -/
@[simp, grind =]
lemma isControlledInvariant_iff {A : V →ₗ[k] V} {B : U →ₗ[k] V} {W : Submodule k V} :
    A.IsControlledInvariant B W ↔ W.map A ≤ W ⊔ LinearMap.range B := Iff.rfl

/-- Elementwise characterization of `LinearMap.IsControlledInvariant`: every $w \in W$ admits
$u \in U$ with $A w - B u \in W$. -/
theorem isControlledInvariant_iff_forall_exists (A : V →ₗ[k] V) (B : U →ₗ[k] V)
    (W : Submodule k V) :
    A.IsControlledInvariant B W ↔ ∀ w ∈ W, ∃ u : U, A w - B u ∈ W := by
  rw [isControlledInvariant_iff, Submodule.map_le_iff_le_comap]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨x, hx, y, ⟨u, rfl⟩, hxy⟩ := Submodule.mem_sup.mp (h hw)
    exact ⟨u, by rw [← hxy, add_sub_cancel_right]; exact hx⟩
  · obtain ⟨u, hu⟩ := h w hw
    exact Submodule.mem_sup.mpr ⟨A w - B u, hu, B u, ⟨u, rfl⟩, sub_add_cancel (A w) (B u)⟩

/-- The zero submodule `⊥` is $(A, B)$-controlled invariant for every pair $(A, B)$. -/
theorem IsControlledInvariant.bot (A : V →ₗ[k] V) (B : U →ₗ[k] V) :
    A.IsControlledInvariant B ⊥ := by simp

/-- The ambient space `⊤` is $(A, B)$-controlled invariant for every pair $(A, B)$. -/
theorem IsControlledInvariant.top (A : V →ₗ[k] V) (B : U →ₗ[k] V) :
    A.IsControlledInvariant B ⊤ := by simp

/-- Binary joins (sums) of $(A, B)$-controlled invariant submodules are $(A, B)$-controlled
invariant. -/
theorem IsControlledInvariant.sup {A : V →ₗ[k] V} {B : U →ₗ[k] V}
    {W₁ W₂ : Submodule k V} (h₁ : A.IsControlledInvariant B W₁)
    (h₂ : A.IsControlledInvariant B W₂) :
    A.IsControlledInvariant B (W₁ ⊔ W₂) := by
  rw [isControlledInvariant_iff, Submodule.map_sup]
  exact sup_le
    (le_trans h₁ (sup_le_sup_right le_sup_left _))
    (le_trans h₂ (sup_le_sup_right le_sup_right _))

/-- Arbitrary joins (sums) of $(A, B)$-controlled invariant submodules are $(A, B)$-controlled
invariant. -/
theorem IsControlledInvariant.iSup {ι : Type*} {A : V →ₗ[k] V} {B : U →ₗ[k] V}
    {W : ι → Submodule k V} (h : ∀ i, A.IsControlledInvariant B (W i)) :
    A.IsControlledInvariant B (⨆ i, W i) := by
  rw [isControlledInvariant_iff, Submodule.map_iSup]
  exact iSup_le fun i ↦ le_trans (h i) (sup_le_sup_right (le_iSup W i) _)

/-- A submodule $W \subseteq V$ is $(C, A)$-*conditioned invariant* if
$A(W \cap \ker C) \subseteq W$. -/
def IsConditionedInvariant (C : V →ₗ[k] Y) (A : V →ₗ[k] V) (W : Submodule k V) : Prop :=
  (W ⊓ LinearMap.ker C).map A ≤ W

/-- Defining lattice inequality for `LinearMap.IsConditionedInvariant`. -/
theorem isConditionedInvariant_def (C : V →ₗ[k] Y) (A : V →ₗ[k] V) (W : Submodule k V) :
    C.IsConditionedInvariant A W = ((W ⊓ LinearMap.ker C).map A ≤ W) := rfl

/-- Characterization of `LinearMap.IsConditionedInvariant` as
$(W \sqcap \ker C).\mathrm{map}\,A \le W$. -/
@[simp, grind =]
lemma isConditionedInvariant_iff {C : V →ₗ[k] Y} {A : V →ₗ[k] V} {W : Submodule k V} :
    C.IsConditionedInvariant A W ↔ (W ⊓ LinearMap.ker C).map A ≤ W := Iff.rfl

/-- Elementwise characterization of `LinearMap.IsConditionedInvariant`: $A w \in W$ whenever
$w \in W$ and $C w = 0$. -/
theorem isConditionedInvariant_iff_forall (C : V →ₗ[k] Y) (A : V →ₗ[k] V) (W : Submodule k V) :
    C.IsConditionedInvariant A W ↔ ∀ w ∈ W, C w = 0 → A w ∈ W := by
  rw [isConditionedInvariant_iff, Submodule.map_le_iff_le_comap]
  refine ⟨fun h w hw hCw ↦ h ⟨hw, hCw⟩, fun h w ⟨hw, hCw⟩ ↦ h w hw hCw⟩

/-- The zero submodule `⊥` is $(C, A)$-conditioned invariant for every pair $(C, A)$. -/
theorem IsConditionedInvariant.bot (C : V →ₗ[k] Y) (A : V →ₗ[k] V) :
    C.IsConditionedInvariant A ⊥ := by simp

/-- The ambient space `⊤` is $(C, A)$-conditioned invariant for every pair $(C, A)$. -/
theorem IsConditionedInvariant.top (C : V →ₗ[k] Y) (A : V →ₗ[k] V) :
    C.IsConditionedInvariant A ⊤ := by simp

/-- Binary meets (intersections) of $(C, A)$-conditioned invariant submodules are
$(C, A)$-conditioned invariant. -/
theorem IsConditionedInvariant.inf {C : V →ₗ[k] Y} {A : V →ₗ[k] V}
    {W₁ W₂ : Submodule k V} (h₁ : C.IsConditionedInvariant A W₁)
    (h₂ : C.IsConditionedInvariant A W₂) :
    C.IsConditionedInvariant A (W₁ ⊓ W₂) := by
  rw [isConditionedInvariant_iff]
  refine le_inf ?_ ?_
  · exact le_trans (Submodule.map_mono (inf_le_inf_right _ inf_le_left)) h₁
  · exact le_trans (Submodule.map_mono (inf_le_inf_right _ inf_le_right)) h₂

end InvarianceDefinitions

section FriendAndOutputFeedback
variable {k V U Y Wd Z : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Wd] [Module k Wd] [AddCommGroup Z] [Module k Z]

private lemma exists_linearMap_comp_sub_mem {M ι : Type*} [AddCommGroup M] [Module k M]
    (b : Module.Basis ι k M) {W : Submodule k V} (T₀ : M →ₗ[k] W)
    {A : V →ₗ[k] V} {B : U →ₗ[k] V} (hAB : A.IsControlledInvariant B W) :
    ∃ F₀ : M →ₗ[k] U, ∀ m : M, A (T₀ m).val - B (F₀ m) ∈ W := by
  classical
  have hmem : ∀ i : ι, ∃ u : U, A (T₀ (b i)).val - B u ∈ W := fun i ↦
    (isControlledInvariant_iff_forall_exists A B W).mp hAB (T₀ (b i)).val (T₀ (b i)).property
  let u : ι → U := fun i ↦ Classical.choose (hmem i)
  have hu : ∀ i : ι, A (T₀ (b i)).val - B (u i) ∈ W := fun i ↦ Classical.choose_spec (hmem i)
  let F₀ : M →ₗ[k] U := b.constr k u
  refine ⟨F₀, fun m ↦ ?_⟩
  let φ : M →ₗ[k] V := (A ∘ₗ W.subtype ∘ₗ T₀) - (B ∘ₗ F₀)
  have hrange : LinearMap.range φ ≤ W := by
    rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa [φ, F₀] using hu i
  exact hrange ⟨m, rfl⟩

private lemma exists_rightInverse_map_and_proj [FiniteDimensional k V]
    (C : V →ₗ[k] Y) (W : Submodule k V) :
    ∃ (S : W.map C →ₗ[k] W) (p : Y →ₗ[k] W.map C),
      (∀ r : W.map C, C (S r).val = r.val) ∧ (∀ r : W.map C, p r.val = r) := by
  classical
  let R : Submodule k Y := W.map C
  have hR_eq : R = LinearMap.range (C ∘ₗ W.subtype) := by
    ext y
    simp [R]
  have hfin : FiniteDimensional k R := by
    rw [hR_eq]
    infer_instance
  let bR := Module.finBasis k R
  have hpre : ∀ i, ∃ w : W, C w.val = (bR i).val := by
    intro i
    obtain ⟨w, hw, hCw⟩ := Submodule.mem_map.mp (bR i).property
    exact ⟨⟨w, hw⟩, hCw⟩
  let s : _ → W := fun i ↦ Classical.choose (hpre i)
  have hs : ∀ i, C (s i).val = (bR i).val := fun i ↦ Classical.choose_spec (hpre i)
  let S : R →ₗ[k] W := bR.constr k s
  have hCS : ∀ r : R, C (S r).val = r.val := by
    intro r
    let ψ : R →ₗ[k] Y := (C ∘ₗ W.subtype ∘ₗ S) - R.subtype
    have hψ : ψ = 0 := by
      rw [← LinearMap.range_eq_bot, ← Submodule.map_top, ← bR.span_eq, Submodule.map_span,
        ← le_bot_iff, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simp [ψ, S, hs i]
    exact sub_eq_zero.mp (DFunLike.congr_fun hψ r)
  obtain ⟨R', hRR'⟩ := Submodule.exists_isCompl R
  let p : Y →ₗ[k] R := Submodule.projectionOnto R R' hRR'
  exact ⟨S, p, hCS, fun r ↦ Submodule.projectionOnto_apply_left hRR' r⟩

private lemma map_sub_section_mem_of_isConditionedInvariant
    {C : V →ₗ[k] Y} {A : V →ₗ[k] V} {W : Submodule k V}
    (hCA : C.IsConditionedInvariant A W) (S : W.map C →ₗ[k] W)
    (hCS : ∀ r : W.map C, C (S r).val = r.val) {w : V} (hw : w ∈ W) :
    A (w - (S ⟨C w, Submodule.mem_map_of_mem hw⟩).val) ∈ W := by
  let r : W.map C := ⟨C w, Submodule.mem_map_of_mem hw⟩
  refine (isConditionedInvariant_iff_forall C A W).mp hCA (w - (S r).val)
    (W.sub_mem hw (S r).property) ?_
  rw [map_sub, hCS r, sub_self]

/-- **Wonham–Basile–Marro State-Feedback Friend Equivalence**: over a finite-dimensional state
space $V$, a submodule $W \subseteq V$ is $(A, B)$-controlled invariant if and only if there exists
a state-feedback map $F : V \to_k U$ such that $(A - B F)(W) \subseteq W$. -/
theorem isControlledInvariant_iff_exists_friend [FiniteDimensional k V]
    (A : V →ₗ[k] V) (B : U →ₗ[k] V) (W : Submodule k V) :
    A.IsControlledInvariant B W ↔ ∃ F : V →ₗ[k] U, W.map (A - B ∘ₗ F) ≤ W := by
  refine ⟨fun hAB ↦ ?_, fun ⟨F, hF⟩ ↦ ?_⟩
  · obtain ⟨F₀, hF₀⟩ := exists_linearMap_comp_sub_mem (Module.finBasis k W) LinearMap.id hAB
    obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
    let F : V →ₗ[k] U := F₀ ∘ₗ Submodule.projectionOnto W W' hWW'
    refine ⟨F, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hproj : Submodule.projectionOnto W W' hWW' w = ⟨w, hw⟩ :=
      Submodule.projectionOnto_apply_left hWW' ⟨w, hw⟩
    simpa [F, hproj] using hF₀ ⟨w, hw⟩
  · rw [isControlledInvariant_iff_forall_exists]
    intro w hw
    exact ⟨F w, hF ⟨w, hw, rfl⟩⟩

/-- **Basile–Marro Output-Injection Friend Equivalence**: over a finite-dimensional state space
$V$, a submodule $W \subseteq V$ is $(C, A)$-conditioned invariant if and only if there exists an
output-injection map $H : Y \to_k V$ such that $(A - H C)(W) \subseteq W$. -/
theorem isConditionedInvariant_iff_exists_friend [FiniteDimensional k V]
    (C : V →ₗ[k] Y) (A : V →ₗ[k] V) (W : Submodule k V) :
    C.IsConditionedInvariant A W ↔ ∃ H : Y →ₗ[k] V, W.map (A - H ∘ₗ C) ≤ W := by
  refine ⟨fun hCA ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
  · obtain ⟨S, p, hCS, hp⟩ := exists_rightInverse_map_and_proj C W
    let H : Y →ₗ[k] V := A ∘ₗ W.subtype ∘ₗ S ∘ₗ p
    refine ⟨H, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    let r : W.map C := ⟨C w, Submodule.mem_map_of_mem hw⟩
    have hmem := map_sub_section_mem_of_isConditionedInvariant hCA S hCS hw
    have heq : (A - H ∘ₗ C) w = A (w - (S r).val) := by
      simp [H, r, hp r, map_sub]
    rwa [heq]
  · rw [isConditionedInvariant_iff_forall]
    intro w hw hCw
    have hmem : (A - H ∘ₗ C) w ∈ W := hH ⟨w, hw, rfl⟩
    simpa [hCw] using hmem

/-- **Combined Output-Feedback Invariance**: over a finite-dimensional state space $V$, there
exists a static output-feedback map $G : Y \to_k U$ making $W$ invariant under $A - B G C$ if and
only if $W$ is both $(A, B)$-controlled invariant and $(C, A)$-conditioned invariant. -/
theorem exists_outputFeedback_invariant_iff [FiniteDimensional k V]
    (A : V →ₗ[k] V) (B : U →ₗ[k] V) (C : V →ₗ[k] Y) (W : Submodule k V) :
    (∃ G : Y →ₗ[k] U, W.map (A - B ∘ₗ G ∘ₗ C) ≤ W) ↔
      A.IsControlledInvariant B W ∧ C.IsConditionedInvariant A W := by
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨?_, ?_⟩, fun ⟨hAB, hCA⟩ ↦ ?_⟩
  · exact (isControlledInvariant_iff_exists_friend A B W).mpr ⟨G ∘ₗ C, hG⟩
  · exact (isConditionedInvariant_iff_exists_friend C A W).mpr
      ⟨B ∘ₗ G, by simpa [LinearMap.comp_assoc] using hG⟩
  · obtain ⟨S, p, hCS, hp⟩ := exists_rightInverse_map_and_proj C W
    obtain ⟨G₀, hG₀⟩ := exists_linearMap_comp_sub_mem (Module.finBasis k (W.map C)) S hAB
    let G : Y →ₗ[k] U := G₀ ∘ₗ p
    refine ⟨G, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    let r : W.map C := ⟨C w, Submodule.mem_map_of_mem hw⟩
    have h1 : A (S r).val - B (G₀ r) ∈ W := hG₀ r
    have h2 : A (w - (S r).val) ∈ W :=
      map_sub_section_mem_of_isConditionedInvariant hCA S hCS hw
    have hG : (B ∘ₗ G ∘ₗ C) w = B (G₀ r) := by
      simp [G, r, hp r]
    have heq : (A - B ∘ₗ G ∘ₗ C) w = (A (S r).val - B (G₀ r)) + A (w - (S r).val) := by
      rw [LinearMap.sub_apply, hG, map_sub]
      abel
    rw [heq]
    exact W.add_mem h1 h2

private lemma exists_invariant_between_iff_forall_pow_eq_zero
    (M : V →ₗ[k] V) (D : Wd →ₗ[k] V) (T : V →ₗ[k] Z) :
    (∀ r : ℕ, T ∘ₗ (M ^ r) ∘ₗ D = 0) ↔
      ∃ W : Submodule k V,
        LinearMap.range D ≤ W ∧ W ≤ LinearMap.ker T ∧ W.map M ≤ W := by
  refine ⟨fun h ↦ ?_, fun ⟨W, hDW, hWT, hMW⟩ r ↦ ?_⟩
  · let W : Submodule k V := ⨆ r : ℕ, (LinearMap.range D).map (M ^ r)
    refine ⟨W, ?_, iSup_le fun r ↦ ?_, ?_⟩
    · exact le_trans (by rintro _ ⟨w, rfl⟩; exact ⟨D w, ⟨w, rfl⟩, rfl⟩)
        (le_iSup (fun r : ℕ ↦ (LinearMap.range D).map (M ^ r)) 0)
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact DFunLike.congr_fun (h r) w
    · rw [Submodule.map_iSup]
      refine iSup_le fun r ↦ ?_
      have hstep : ((LinearMap.range D).map (M ^ r)).map M =
          (LinearMap.range D).map (M ^ (r + 1)) := by
        rw [← Submodule.map_comp, pow_succ']
        rfl
      rw [hstep]
      exact le_iSup (fun s : ℕ ↦ (LinearMap.range D).map (M ^ s)) (r + 1)
  · have hpow : ∀ s : ℕ, W.map (M ^ s) ≤ W := by
      intro s
      induction s with
      | zero =>
        change W.map LinearMap.id ≤ W
        simp
      | succ s ih =>
        rw [pow_succ', show (M * M ^ s) = M ∘ₗ M ^ s from rfl, Submodule.map_comp]
        exact le_trans (Submodule.map_mono ih) hMW
    ext w
    have hw : (M ^ r) (D w) ∈ W := hpow r ⟨D w, hDW ⟨w, rfl⟩, rfl⟩
    exact hWT hw

/-- **Hamano–Furuta Output-Feedback Disturbance Decoupling Theorem**: over a finite-dimensional
state space $V$, there exists a static output-feedback gain $G : Y \to_k U$ decoupling the
disturbance $D$ from the regulated output $T$ at all discrete powers $r \in \mathbb{N}$
($T (A - B G C)^r D = 0$) if and only if there exists a submodule $W \subseteq V$ satisfying
$\mathrm{im}(D) \subseteq W \subseteq \ker(T)$ that is both $(A, B)$-controlled invariant and
$(C, A)$-conditioned invariant. -/
theorem exists_outputFeedback_decoupling_iff [FiniteDimensional k V]
    (A : V →ₗ[k] V) (B : U →ₗ[k] V) (C : V →ₗ[k] Y)
    (D : Wd →ₗ[k] V) (T : V →ₗ[k] Z) :
    (∃ G : Y →ₗ[k] U, ∀ r : ℕ, T ∘ₗ ((A - B ∘ₗ G ∘ₗ C) ^ r) ∘ₗ D = 0) ↔
      ∃ W : Submodule k V,
        LinearMap.range D ≤ W ∧ W ≤ LinearMap.ker T ∧
          A.IsControlledInvariant B W ∧ C.IsConditionedInvariant A W := by
  simp_rw [exists_invariant_between_iff_forall_pow_eq_zero]
  rw [exists_comm]
  refine exists_congr fun W ↦ ?_
  simp_rw [exists_and_left, ← exists_outputFeedback_invariant_iff A B C W]

/-- **Wonham State-Feedback Disturbance Decoupling Theorem**: over a finite-dimensional state space
$V$, there exists a state-feedback gain $F : V \to_k U$ decoupling $D$ from $T$ at all discrete
powers $r \in \mathbb{N}$ ($T (A - B F)^r D = 0$) if and only if there exists an
$(A, B)$-controlled invariant submodule $W \subseteq V$ satisfying
$\mathrm{im}(D) \subseteq W \subseteq \ker(T)$. -/
theorem exists_stateFeedback_decoupling_iff [FiniteDimensional k V]
    (A : V →ₗ[k] V) (B : U →ₗ[k] V) (D : Wd →ₗ[k] V) (T : V →ₗ[k] Z) :
    (∃ F : V →ₗ[k] U, ∀ r : ℕ, T ∘ₗ ((A - B ∘ₗ F) ^ r) ∘ₗ D = 0) ↔
      ∃ W : Submodule k V,
        LinearMap.range D ≤ W ∧ W ≤ LinearMap.ker T ∧ A.IsControlledInvariant B W := by
  simp_rw [exists_invariant_between_iff_forall_pow_eq_zero]
  rw [exists_comm]
  refine exists_congr fun W ↦ ?_
  simp_rw [exists_and_left, ← isControlledInvariant_iff_exists_friend A B W]

end FriendAndOutputFeedback

end LinearMap

/-! ## Part 2: Matrix Bridges, Continuous-Time Exponential Annihilation, and Witnesses -/

namespace Matrix

section MatrixControlledInvariance
variable {k n m : Type*} [Field k] [Fintype n] [Fintype m]

/-- A submodule $W \subseteq k^n$ is $(A, B)$-*controlled invariant* for matrices
$A \in M_n(k)$ and $B \in M_{n \times m}(k)$ if $A.\mathrm{mulVecLin}$ and $B.\mathrm{mulVecLin}$
make $W$ controlled invariant. -/
def IsControlledInvariant (A : Matrix n n k) (B : Matrix n m k)
    (W : Submodule k (n → k)) : Prop :=
  A.mulVecLin.IsControlledInvariant B.mulVecLin W

/-- Definitional characterization of `Matrix.IsControlledInvariant`. -/
theorem isControlledInvariant_def (A : Matrix n n k) (B : Matrix n m k)
    (W : Submodule k (n → k)) :
    A.IsControlledInvariant B W = A.mulVecLin.IsControlledInvariant B.mulVecLin W := rfl

/-- Lattice inclusion characterization of `Matrix.IsControlledInvariant`. -/
@[simp, grind =]
lemma isControlledInvariant_iff {A : Matrix n n k} {B : Matrix n m k}
    {W : Submodule k (n → k)} :
    A.IsControlledInvariant B W ↔
      W.map A.mulVecLin ≤ W ⊔ LinearMap.range B.mulVecLin := Iff.rfl

/-- The zero submodule `⊥` is $(A, B)$-controlled invariant. -/
theorem IsControlledInvariant.bot (A : Matrix n n k) (B : Matrix n m k) :
    A.IsControlledInvariant B ⊥ :=
  LinearMap.IsControlledInvariant.bot A.mulVecLin B.mulVecLin

/-- The ambient space `⊤` is $(A, B)$-controlled invariant. -/
theorem IsControlledInvariant.top (A : Matrix n n k) (B : Matrix n m k) :
    A.IsControlledInvariant B ⊤ :=
  LinearMap.IsControlledInvariant.top A.mulVecLin B.mulVecLin

/-- Binary joins of $(A, B)$-controlled invariant submodules are $(A, B)$-controlled invariant. -/
theorem IsControlledInvariant.sup {A : Matrix n n k} {B : Matrix n m k}
    {W₁ W₂ : Submodule k (n → k)} (h₁ : A.IsControlledInvariant B W₁)
    (h₂ : A.IsControlledInvariant B W₂) :
    A.IsControlledInvariant B (W₁ ⊔ W₂) :=
  LinearMap.IsControlledInvariant.sup h₁ h₂

end MatrixControlledInvariance

section MatrixConditionedInvariance
variable {k n p : Type*} [Field k] [Fintype n]

/-- A submodule $W \subseteq k^n$ is $(C, A)$-*conditioned invariant* for matrices
$C \in M_{p \times n}(k)$ and $A \in M_n(k)$ if $C.\mathrm{mulVecLin}$ and $A.\mathrm{mulVecLin}$
make $W$ conditioned invariant. -/
def IsConditionedInvariant (C : Matrix p n k) (A : Matrix n n k)
    (W : Submodule k (n → k)) : Prop :=
  C.mulVecLin.IsConditionedInvariant A.mulVecLin W

/-- Definitional characterization of `Matrix.IsConditionedInvariant`. -/
theorem isConditionedInvariant_def (C : Matrix p n k) (A : Matrix n n k)
    (W : Submodule k (n → k)) :
    C.IsConditionedInvariant A W = C.mulVecLin.IsConditionedInvariant A.mulVecLin W := rfl

/-- Lattice inclusion characterization of `Matrix.IsConditionedInvariant`. -/
@[simp, grind =]
lemma isConditionedInvariant_iff {C : Matrix p n k} {A : Matrix n n k}
    {W : Submodule k (n → k)} :
    C.IsConditionedInvariant A W ↔
      (W ⊓ LinearMap.ker C.mulVecLin).map A.mulVecLin ≤ W := Iff.rfl

/-- The zero submodule `⊥` is $(C, A)$-conditioned invariant. -/
theorem IsConditionedInvariant.bot (C : Matrix p n k) (A : Matrix n n k) :
    C.IsConditionedInvariant A ⊥ :=
  LinearMap.IsConditionedInvariant.bot C.mulVecLin A.mulVecLin

/-- The ambient space `⊤` is $(C, A)$-conditioned invariant. -/
theorem IsConditionedInvariant.top (C : Matrix p n k) (A : Matrix n n k) :
    C.IsConditionedInvariant A ⊤ :=
  LinearMap.IsConditionedInvariant.top C.mulVecLin A.mulVecLin

/-- Binary meets of $(C, A)$-conditioned invariant submodules are $(C, A)$-conditioned invariant. -/
theorem IsConditionedInvariant.inf {C : Matrix p n k} {A : Matrix n n k}
    {W₁ W₂ : Submodule k (n → k)} (h₁ : C.IsConditionedInvariant A W₁)
    (h₂ : C.IsConditionedInvariant A W₂) :
    C.IsConditionedInvariant A (W₁ ⊓ W₂) :=
  LinearMap.IsConditionedInvariant.inf h₁ h₂

end MatrixConditionedInvariance

section MatrixFriendAndDecoupling
variable {k n m p d z : Type*} [Field k] [Fintype n]

private noncomputable def ofLinearMap {a b : Type*}
    (f : (b → k) →ₗ[k] (a → k)) : Matrix a b k :=
  Matrix.of fun i j ↦ by
    classical
    exact f (fun j' ↦ if j' = j then 1 else 0) i

private lemma mulVecLin_ofLinearMap {a b : Type*} [Fintype b]
    (f : (b → k) →ₗ[k] (a → k)) :
    (ofLinearMap f).mulVecLin = f := by
  classical
  ext j i
  simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, ofLinearMap, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine congrArg (fun v ↦ f v i) ?_
  ext j'
  simp [Pi.single_apply]

private lemma mulVecLin_eq_zero_iff {a b : Type*} [Fintype b] (Q : Matrix a b k) :
    Q.mulVecLin = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  classical
  ext i j
  have hi := congrFun (DFunLike.congr_fun h (fun j' : b ↦ if j' = j then (1 : k) else 0)) i
  simpa [Matrix.mulVec, dotProduct] using hi

/-- **Matrix Wonham–Basile–Marro State-Feedback Friend Equivalence**: for $A \in M_n(k)$,
$B \in M_{n \times m}(k)$, and $W \subseteq k^n$, $W$ is $(A, B)$-controlled invariant if and only
if there exists $F \in M_{m \times n}(k)$ with $W.\mathrm{map}((A - B F).\mathrm{mulVecLin}) \le
W$. -/
theorem isControlledInvariant_iff_exists_friend [Fintype m]
    (A : Matrix n n k) (B : Matrix n m k) (W : Submodule k (n → k)) :
    A.IsControlledInvariant B W ↔ ∃ F : Matrix m n k, W.map (A - B * F).mulVecLin ≤ W := by
  rw [isControlledInvariant_def, LinearMap.isControlledInvariant_iff_exists_friend]
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨ofLinearMap F, ?_⟩, fun ⟨F, hF⟩ ↦ ⟨F.mulVecLin, ?_⟩⟩
  · simpa [map_sub, Matrix.mulVecLin_mul, mulVecLin_ofLinearMap] using hF
  · simpa [map_sub, Matrix.mulVecLin_mul] using hF

/-- **Matrix Basile–Marro Output-Injection Friend Equivalence**: for $C \in M_{p \times n}(k)$,
$A \in M_n(k)$, and $W \subseteq k^n$, $W$ is $(C, A)$-conditioned invariant if and only if there
exists $H \in M_{n \times p}(k)$ with $W.\mathrm{map}((A - H C).\mathrm{mulVecLin}) \le W$. -/
theorem isConditionedInvariant_iff_exists_friend [Fintype p]
    (C : Matrix p n k) (A : Matrix n n k) (W : Submodule k (n → k)) :
    C.IsConditionedInvariant A W ↔ ∃ H : Matrix n p k, W.map (A - H * C).mulVecLin ≤ W := by
  rw [isConditionedInvariant_def, LinearMap.isConditionedInvariant_iff_exists_friend]
  refine ⟨fun ⟨H, hH⟩ ↦ ⟨ofLinearMap H, ?_⟩, fun ⟨H, hH⟩ ↦ ⟨H.mulVecLin, ?_⟩⟩
  · simpa [map_sub, Matrix.mulVecLin_mul, mulVecLin_ofLinearMap] using hH
  · simpa [map_sub, Matrix.mulVecLin_mul] using hH

/-- **Matrix Combined Output-Feedback Invariance**: for $A \in M_n(k)$, $B \in M_{n \times m}(k)$,
$C \in M_{p \times n}(k)$, and $W \subseteq k^n$, there exists $G \in M_{m \times p}(k)$ making
$W$ invariant under $A - B G C$ if and only if $W$ is both $(A, B)$-controlled invariant and
$(C, A)$-conditioned invariant. -/
theorem exists_outputFeedback_invariant_iff [Fintype m] [Fintype p]
    (A : Matrix n n k) (B : Matrix n m k) (C : Matrix p n k)
    (W : Submodule k (n → k)) :
    (∃ G : Matrix m p k, W.map (A - B * G * C).mulVecLin ≤ W) ↔
      A.IsControlledInvariant B W ∧ C.IsConditionedInvariant A W := by
  rw [isControlledInvariant_def, isConditionedInvariant_def,
    ← LinearMap.exists_outputFeedback_invariant_iff]
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨G.mulVecLin, ?_⟩, fun ⟨G, hG⟩ ↦ ⟨ofLinearMap G, ?_⟩⟩
  · simpa [map_sub, Matrix.mulVecLin_mul, LinearMap.comp_assoc] using hG
  · simpa [map_sub, Matrix.mulVecLin_mul, mulVecLin_ofLinearMap, LinearMap.comp_assoc] using hG

/-- **Matrix Hamano–Furuta Output-Feedback Disturbance Decoupling Theorem**: for matrices
$A \in M_n(k)$, $B \in M_{n \times m}(k)$, $C \in M_{p \times n}(k)$, $D \in M_{n \times d}(k)$,
and $T \in M_{z \times n}(k)$, there exists $G \in M_{m \times p}(k)$ such that
$T (A - B G C)^r D = 0$ for all $r \in \mathbb{N}$ if and only if there exists a submodule
$W \subseteq k^n$ with $\mathrm{range}(D.\mathrm{mulVecLin}) \le W \le \ker(T.\mathrm{mulVecLin})$
that is both $(A, B)$-controlled invariant and $(C, A)$-conditioned invariant. -/
theorem exists_outputFeedback_decoupling_iff [DecidableEq n] [Fintype m] [Fintype p] [Fintype d]
    (A : Matrix n n k) (B : Matrix n m k) (C : Matrix p n k)
    (D : Matrix n d k) (T : Matrix z n k) :
    (∃ G : Matrix m p k, ∀ r : ℕ, T * (A - B * G * C) ^ r * D = 0) ↔
      ∃ W : Submodule k (n → k),
        LinearMap.range D.mulVecLin ≤ W ∧ W ≤ LinearMap.ker T.mulVecLin ∧
          A.IsControlledInvariant B W ∧ C.IsConditionedInvariant A W := by
  simp only [isControlledInvariant_def, isConditionedInvariant_def]
  rw [← LinearMap.exists_outputFeedback_decoupling_iff
    A.mulVecLin B.mulVecLin C.mulVecLin D.mulVecLin T.mulVecLin]
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨G.mulVecLin, fun r ↦ ?_⟩, fun ⟨G, hG⟩ ↦ ⟨ofLinearMap G, fun r ↦ ?_⟩⟩
  · have hr := (mulVecLin_eq_zero_iff (T * (A - B * G * C) ^ r * D)).mpr (hG r)
    simpa [Matrix.mulVecLin_mul, map_sub, Matrix.mulVecLin_pow, LinearMap.comp_assoc] using hr
  · rw [← mulVecLin_eq_zero_iff]
    simpa [Matrix.mulVecLin_mul, map_sub, Matrix.mulVecLin_pow, mulVecLin_ofLinearMap,
      LinearMap.comp_assoc] using hG r

/-- **Matrix Wonham State-Feedback Disturbance Decoupling Theorem**: for matrices $A \in M_n(k)$,
$B \in M_{n \times m}(k)$, $D \in M_{n \times d}(k)$, and $T \in M_{z \times n}(k)$, there exists
$F \in M_{m \times n}(k)$ such that $T (A - B F)^r D = 0$ for all $r \in \mathbb{N}$ if and only
if there exists an $(A, B)$-controlled invariant submodule $W \subseteq k^n$ with
$\mathrm{range}(D.\mathrm{mulVecLin}) \le W \le \ker(T.\mathrm{mulVecLin})$. -/
theorem exists_stateFeedback_decoupling_iff [DecidableEq n] [Fintype m] [Fintype d]
    (A : Matrix n n k) (B : Matrix n m k) (D : Matrix n d k) (T : Matrix z n k) :
    (∃ F : Matrix m n k, ∀ r : ℕ, T * (A - B * F) ^ r * D = 0) ↔
      ∃ W : Submodule k (n → k),
        LinearMap.range D.mulVecLin ≤ W ∧ W ≤ LinearMap.ker T.mulVecLin ∧
          A.IsControlledInvariant B W := by
  simp only [isControlledInvariant_def]
  rw [← LinearMap.exists_stateFeedback_decoupling_iff
    A.mulVecLin B.mulVecLin D.mulVecLin T.mulVecLin]
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F.mulVecLin, fun r ↦ ?_⟩, fun ⟨F, hF⟩ ↦ ⟨ofLinearMap F, fun r ↦ ?_⟩⟩
  · have hr := (mulVecLin_eq_zero_iff (T * (A - B * F) ^ r * D)).mpr (hF r)
    simpa [Matrix.mulVecLin_mul, map_sub, Matrix.mulVecLin_pow, LinearMap.comp_assoc] using hr
  · rw [← mulVecLin_eq_zero_iff]
    simpa [Matrix.mulVecLin_mul, map_sub, Matrix.mulVecLin_pow, mulVecLin_ofLinearMap,
      LinearMap.comp_assoc] using hF r

end MatrixFriendAndDecoupling

section ContinuousTimeExponential

private lemma summable_expSeries_pi {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Summable fun r : ℕ ↦ (Nat.factorial r : ℝ)⁻¹ • A ^ r := by
  have hentry : ∀ a b : n, Summable fun r : ℕ ↦ ((Nat.factorial r : ℝ)⁻¹ • A ^ r) a b := by
    open scoped Matrix.Norms.Operator in
    intro a b
    have hsumOp := NormedSpace.expSeries_summable (𝕂 := ℝ) A
    let coord : Matrix n n ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun X ↦ X a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h1 := coord.toContinuousLinearMap.summable hsumOp
    simp only [NormedSpace.expSeries_apply_eq, map_smul, smul_eq_mul] at h1
    exact h1
  exact Pi.summable.mpr fun a ↦ Pi.summable.mpr fun b ↦ hentry a b

/-- **Continuous-Time Disturbance Decoupling Exponential Bridge**: if $T M^r D = 0$ for every
$r \in \mathbb{N}$ over $\mathbb{R}$, then $T \exp(t M) D = 0$ for every $t \in \mathbb{R}$. -/
theorem exp_mul_eq_zero_of_forall_pow_mul_eq_zero {n d z : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix z n ℝ} {M : Matrix n n ℝ} {D : Matrix n d ℝ}
    (h : ∀ r : ℕ, T * M ^ r * D = 0) (t : ℝ) :
    T * NormedSpace.exp (t • M) * D = 0 := by
  ext i j
  simp only [Matrix.zero_apply]
  let φ : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (T * X * D) i j
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hcont : Continuous φ :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
  let φCLM : Matrix n n ℝ →L[ℝ] ℝ := ⟨φ, hcont⟩
  change φCLM (NormedSpace.exp (t • M)) = 0
  rw [NormedSpace.exp_eq_tsum ℝ, φCLM.map_tsum (summable_expSeries_pi (t • M))]
  have hterm : ∀ r : ℕ, φCLM ((Nat.factorial r : ℝ)⁻¹ • (t • M) ^ r) = 0 := by
    intro r
    change φ ((Nat.factorial r : ℝ)⁻¹ • (t • M) ^ r) = 0
    rw [smul_pow, smul_smul, map_smul, smul_eq_mul]
    have hij : φ (M ^ r) = 0 := by
      change (T * M ^ r * D) i j = 0
      rw [h r, Matrix.zero_apply]
    rw [hij, mul_zero]
  simp [hterm]

end ContinuousTimeExponential

/-! ### Concrete witnesses on `Fin 2 → ℝ` and `Fin 3 → ℝ` -/

section ConcreteWitnesses

private lemma mul_pow_mul_eq_zero_of_invariant {n d z : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] {W : Submodule ℝ (n → ℝ)} {T : Matrix z n ℝ} {M : Matrix n n ℝ}
    {D : Matrix n d ℝ} (hDW : LinearMap.range D.mulVecLin ≤ W)
    (hWT : W ≤ LinearMap.ker T.mulVecLin) (hMW : W.map M.mulVecLin ≤ W) (r : ℕ) :
    T * M ^ r * D = 0 := by
  classical
  have hpow : ∀ s : ℕ, W.map (M.mulVecLin ^ s) ≤ W := by
    intro s
    induction s with
    | zero =>
      change W.map LinearMap.id ≤ W
      simp
    | succ s ih =>
      rw [pow_succ', show (M.mulVecLin * M.mulVecLin ^ s) = M.mulVecLin ∘ₗ M.mulVecLin ^ s
        from rfl, Submodule.map_comp]
      exact le_trans (Submodule.map_mono ih) hMW
  rw [← mulVecLin_eq_zero_iff]
  ext j i
  have hwD : D.mulVecLin (Pi.single j 1) ∈ W := hDW ⟨Pi.single j 1, rfl⟩
  have hwM : (M ^ r) *ᵥ (D.mulVecLin (Pi.single j 1)) ∈ W := by
    have hmem := hpow r ⟨D.mulVecLin (Pi.single j 1), hwD, rfl⟩
    rwa [← mulVecLin_pow] at hmem
  have hker : T *ᵥ ((M ^ r) *ᵥ (D.mulVecLin (Pi.single j 1))) = 0 := hWT hwM
  simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.mulVecLin_apply,
    LinearMap.zero_apply, Pi.zero_apply] at hker ⊢
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact congrFun hker i

/-- Positive `Fin 2` witness state matrix $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def ddpPosAFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0

theorem ddpPosAFinTwo_def :
    ddpPosAFinTwo = Matrix.of fun (i j : Fin 2) ↦ if i ≠ j then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosAFinTwo_apply (i j : Fin 2) :
    ddpPosAFinTwo i j = if i ≠ j then 1 else 0 := rfl

/-- Positive `Fin 2` witness control matrix $B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$. -/
def ddpPosBFinTwo : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0

theorem ddpPosBFinTwo_def : ddpPosBFinTwo = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosBFinTwo_apply (i : Fin 2) (j : Fin 1) :
    ddpPosBFinTwo i j = if i = 0 then 1 else 0 := rfl

/-- Positive `Fin 2` witness measurement matrix $C = \begin{pmatrix} 0 & 1 \end{pmatrix}$. -/
def ddpPosCFinTwo : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0

theorem ddpPosCFinTwo_def : ddpPosCFinTwo = Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosCFinTwo_apply (i : Fin 1) (j : Fin 2) :
    ddpPosCFinTwo i j = if j = 1 then 1 else 0 := rfl

/-- Positive `Fin 2` witness disturbance matrix $D = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$. -/
def ddpPosDFinTwo : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0

theorem ddpPosDFinTwo_def : ddpPosDFinTwo = Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosDFinTwo_apply (i : Fin 2) (j : Fin 1) :
    ddpPosDFinTwo i j = if i = 1 then 1 else 0 := rfl

/-- Positive `Fin 2` witness regulated output matrix $T = \begin{pmatrix} 1 & 0 \end{pmatrix}$. -/
def ddpPosTFinTwo : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0

theorem ddpPosTFinTwo_def : ddpPosTFinTwo = Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosTFinTwo_apply (i : Fin 1) (j : Fin 2) :
    ddpPosTFinTwo i j = if j = 0 then 1 else 0 := rfl

/-- Positive `Fin 2` witness static output-feedback gain $G = (1)$. -/
def ddpPosGFinTwo : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem ddpPosGFinTwo_def : ddpPosGFinTwo = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

@[simp, grind =] lemma ddpPosGFinTwo_apply (i j : Fin 1) : ddpPosGFinTwo i j = 1 := by
  fin_cases i; fin_cases j; rfl

/-- Intermediate $(A, B)$- and $(C, A)$-invariant subspace $\{x \in \mathbb{R}^2 : x_0 = 0\}$
for the `Fin 2` positive witness. -/
def ddpPosSubmoduleFinTwo : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker ddpPosTFinTwo.mulVecLin

theorem ddpPosSubmoduleFinTwo_def :
    ddpPosSubmoduleFinTwo = LinearMap.ker ddpPosTFinTwo.mulVecLin := rfl

@[simp, grind =] lemma mem_ddpPosSubmoduleFinTwo_iff (x : Fin 2 → ℝ) :
    x ∈ ddpPosSubmoduleFinTwo ↔ x 0 = 0 := by
  simp [ddpPosSubmoduleFinTwo, LinearMap.mem_ker, funext_iff, Matrix.mulVec, dotProduct]

/-- Open-loop decoupling fails on the `Fin 2` positive witness: $T A^1 D \neq 0$. -/
theorem ddpPosFinTwo_openLoop_ne_zero :
    ddpPosTFinTwo * ddpPosAFinTwo ^ 1 * ddpPosDFinTwo ≠ 0 := by
  intro h; have h00 := congrFun (congrFun h 0) 0; simp [Matrix.mul_apply] at h00

/-- The intermediate subspace `Matrix.ddpPosSubmoduleFinTwo` is proper and nontrivial
($\bot < W < \top$). -/
theorem ddpPosSubmoduleFinTwo_nontrivial :
    ⊥ < ddpPosSubmoduleFinTwo ∧ ddpPosSubmoduleFinTwo < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · intro h
    have hmem : (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) ∈ ddpPosSubmoduleFinTwo := by simp
    rw [h] at hmem; simpa using congrFun hmem 1
  · intro h
    have hmem : (1 : Fin 2 → ℝ) ∈ ddpPosSubmoduleFinTwo := h ▸ Submodule.mem_top
    simp at hmem

/-- Geometric invariance conditions hold on `Matrix.ddpPosSubmoduleFinTwo`. -/
theorem ddpPosFinTwo_invariance :
    LinearMap.range ddpPosDFinTwo.mulVecLin ≤ ddpPosSubmoduleFinTwo ∧
      ddpPosSubmoduleFinTwo ≤ LinearMap.ker ddpPosTFinTwo.mulVecLin ∧
      ddpPosAFinTwo.IsControlledInvariant ddpPosBFinTwo ddpPosSubmoduleFinTwo ∧
      ddpPosCFinTwo.IsConditionedInvariant ddpPosAFinTwo ddpPosSubmoduleFinTwo := by
  refine ⟨?_, le_rfl, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    simp [Matrix.mulVec, dotProduct]
  · rw [Matrix.isControlledInvariant_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x 0 = 0 := (mem_ddpPosSubmoduleFinTwo_iff x).mp hx
    refine Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _,
      ddpPosBFinTwo *ᵥ (fun _ ↦ x 1), ⟨fun _ ↦ x 1, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, hx0]
  · rw [Matrix.isConditionedInvariant_iff]
    rintro _ ⟨x, ⟨hxW, hxC⟩, rfl⟩
    have hx1 : x 1 = 0 := by
      have h0 := congrFun hxC 0
      simpa [Matrix.mulVec, dotProduct] using h0
    rw [mem_ddpPosSubmoduleFinTwo_iff]
    simp [Matrix.mulVec, dotProduct, hx1]

/-- Closed-loop discrete-time and continuous-time exponential decoupling holds on the `Fin 2`
positive witness under static output feedback $G = (1)$. -/
theorem ddpPosFinTwo_closedLoop_decoupled :
    (∀ r : ℕ,
      ddpPosTFinTwo * (ddpPosAFinTwo - ddpPosBFinTwo * ddpPosGFinTwo * ddpPosCFinTwo) ^ r *
        ddpPosDFinTwo = 0) ∧
    (∀ t : ℝ,
      ddpPosTFinTwo *
        NormedSpace.exp (t • (ddpPosAFinTwo - ddpPosBFinTwo * ddpPosGFinTwo * ddpPosCFinTwo)) *
        ddpPosDFinTwo = 0) := by
  have hM : ∀ r : ℕ, ddpPosTFinTwo *
      (ddpPosAFinTwo - ddpPosBFinTwo * ddpPosGFinTwo * ddpPosCFinTwo) ^ r * ddpPosDFinTwo = 0 := by
    refine mul_pow_mul_eq_zero_of_invariant
      ddpPosFinTwo_invariance.1 ddpPosFinTwo_invariance.2.1 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_ddpPosSubmoduleFinTwo_iff] at hx
    rw [mem_ddpPosSubmoduleFinTwo_iff]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact ⟨hM, exp_mul_eq_zero_of_forall_pow_mul_eq_zero hM⟩

/-- Negative `Fin 2` witness state matrix $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. -/
def ddpNegAFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

theorem ddpNegAFinTwo_def :
    ddpNegAFinTwo = Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpNegAFinTwo_apply (i j : Fin 2) :
    ddpNegAFinTwo i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Negative `Fin 2` witness control matrix $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$. -/
def ddpNegBFinTwo : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0

theorem ddpNegBFinTwo_def : ddpNegBFinTwo = Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpNegBFinTwo_apply (i : Fin 2) (j : Fin 1) :
    ddpNegBFinTwo i j = if i = 1 then 1 else 0 := rfl

private lemma ddpNegFinTwo_no_invariant :
    ¬ ∃ W : Submodule ℝ (Fin 2 → ℝ),
      LinearMap.range ddpPosDFinTwo.mulVecLin ≤ W ∧
        W ≤ LinearMap.ker ddpPosTFinTwo.mulVecLin ∧
        ddpNegAFinTwo.IsControlledInvariant ddpNegBFinTwo W ∧
        ddpPosCFinTwo.IsConditionedInvariant ddpNegAFinTwo W := by
  rintro ⟨W, hDW, hWT, hAB, _⟩
  have he1 : (ddpPosDFinTwo *ᵥ (1 : Fin 1 → ℝ)) ∈ W := hDW ⟨1, rfl⟩
  have hAe1 : ddpNegAFinTwo *ᵥ (ddpPosDFinTwo *ᵥ (1 : Fin 1 → ℝ)) ∈
      W ⊔ LinearMap.range ddpNegBFinTwo.mulVecLin := hAB ⟨_, he1, rfl⟩
  obtain ⟨w, hw, y, ⟨u, rfl⟩, hwy⟩ := Submodule.mem_sup.mp hAe1
  have hw0 : w 0 = 0 := by
    have hT := congrFun (hWT hw) 0
    simpa [Matrix.mulVec, dotProduct] using hT
  have h0 := congrFun hwy 0
  simp [Matrix.mulVec, dotProduct, hw0] at h0

/-- No intermediate $(A, B)$- and $(C, A)$-invariant subspace exists on the `Fin 2` negative
witness, and therefore no static output feedback achieves disturbance decoupling. -/
theorem ddpNegFinTwo_no_invariant_and_no_decoupling :
    (¬ ∃ W : Submodule ℝ (Fin 2 → ℝ),
      LinearMap.range ddpPosDFinTwo.mulVecLin ≤ W ∧
        W ≤ LinearMap.ker ddpPosTFinTwo.mulVecLin ∧
        ddpNegAFinTwo.IsControlledInvariant ddpNegBFinTwo W ∧
        ddpPosCFinTwo.IsConditionedInvariant ddpNegAFinTwo W) ∧
    (¬ ∃ G : Matrix (Fin 1) (Fin 1) ℝ,
      ∀ r : ℕ, ddpPosTFinTwo * (ddpNegAFinTwo - ddpNegBFinTwo * G * ddpPosCFinTwo) ^ r *
        ddpPosDFinTwo = 0) :=
  ⟨ddpNegFinTwo_no_invariant, (exists_outputFeedback_decoupling_iff _ _ _ _ _).not.mpr
    ddpNegFinTwo_no_invariant⟩

/-- Positive `Fin 3` witness state matrix
$A = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}$. -/
def ddpPosAFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

theorem ddpPosAFinThree_def :
    ddpPosAFinThree = Matrix.of fun (i j : Fin 3) ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosAFinThree_apply (i j : Fin 3) :
    ddpPosAFinThree i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0 := rfl

/-- Positive `Fin 3` witness control matrix $B = \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix}$. -/
def ddpPosBFinThree : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0

theorem ddpPosBFinThree_def :
    ddpPosBFinThree = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosBFinThree_apply (i : Fin 3) (j : Fin 1) :
    ddpPosBFinThree i j = if i = 0 then 1 else 0 := rfl

/-- Positive `Fin 3` witness measurement matrix $C = \begin{pmatrix} 0 & 1 & 0 \end{pmatrix}$. -/
def ddpPosCFinThree : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0

theorem ddpPosCFinThree_def :
    ddpPosCFinThree = Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosCFinThree_apply (i : Fin 1) (j : Fin 3) :
    ddpPosCFinThree i j = if j = 1 then 1 else 0 := rfl

/-- Positive `Fin 3` witness disturbance matrix $D = \begin{pmatrix} 0 \\ 0 \\ 1 \end{pmatrix}$. -/
def ddpPosDFinThree : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 2 then 1 else 0

theorem ddpPosDFinThree_def :
    ddpPosDFinThree = Matrix.of fun i _ ↦ if i = 2 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosDFinThree_apply (i : Fin 3) (j : Fin 1) :
    ddpPosDFinThree i j = if i = 2 then 1 else 0 := rfl

/-- Positive `Fin 3` witness regulated output matrix
$T = \begin{pmatrix} 1 & 0 & 0 \end{pmatrix}$. -/
def ddpPosTFinThree : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0

theorem ddpPosTFinThree_def :
    ddpPosTFinThree = Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpPosTFinThree_apply (i : Fin 1) (j : Fin 3) :
    ddpPosTFinThree i j = if j = 0 then 1 else 0 := rfl

/-- Intermediate $(A, B)$- and $(C, A)$-invariant subspace $\{x \in \mathbb{R}^3 : x_0 = 0\}$
for the `Fin 3` positive witness. -/
def ddpPosSubmoduleFinThree : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker ddpPosTFinThree.mulVecLin

theorem ddpPosSubmoduleFinThree_def :
    ddpPosSubmoduleFinThree = LinearMap.ker ddpPosTFinThree.mulVecLin := rfl

@[simp, grind =] lemma mem_ddpPosSubmoduleFinThree_iff (x : Fin 3 → ℝ) :
    x ∈ ddpPosSubmoduleFinThree ↔ x 0 = 0 := by
  simp [ddpPosSubmoduleFinThree, LinearMap.mem_ker, funext_iff, Matrix.mulVec, dotProduct]

/-- Open-loop decoupling fails at step $2$ on the `Fin 3` positive witness:
$T A^2 D \neq 0$. -/
theorem ddpPosFinThree_openLoop_ne_zero :
    ddpPosTFinThree * ddpPosAFinThree ^ 2 * ddpPosDFinThree ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [sq, Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- On `Matrix.ddpPosSubmoduleFinThree`, we have strict inclusions
$\bot < \mathrm{range}(D) < W < \top$ and nontrivial intersection $W \sqcap \ker(C) \neq \bot$. -/
theorem ddpPosSubmoduleFinThree_structure :
    ⊥ < LinearMap.range ddpPosDFinThree.mulVecLin ∧
      LinearMap.range ddpPosDFinThree.mulVecLin < ddpPosSubmoduleFinThree ∧
      ddpPosSubmoduleFinThree < ⊤ ∧
      ddpPosSubmoduleFinThree ⊓ LinearMap.ker ddpPosCFinThree.mulVecLin ≠ ⊥ := by
  have hDW : LinearMap.range ddpPosDFinThree.mulVecLin ≤ ddpPosSubmoduleFinThree := by
    rintro _ ⟨w, rfl⟩
    simp [Matrix.mulVec, dotProduct]
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_of_le_of_ne hDW ?_, lt_top_iff_ne_top.mpr ?_, ?_⟩
  · intro h
    have hmem : ddpPosDFinThree *ᵥ (1 : Fin 1 → ℝ) ∈ LinearMap.range ddpPosDFinThree.mulVecLin :=
      ⟨1, rfl⟩
    rw [h] at hmem
    have h2 := congrFun hmem 2
    simp [Matrix.mulVec, dotProduct] at h2
  · intro h
    have hmem : (fun i : Fin 3 ↦ if i = 1 then (1 : ℝ) else 0) ∈ ddpPosSubmoduleFinThree := by
      simp
    rw [← h] at hmem
    obtain ⟨w, hw⟩ := hmem
    have h1 := congrFun hw 1
    simp [Matrix.mulVec, dotProduct] at h1
  · intro h
    have hmem : (1 : Fin 3 → ℝ) ∈ ddpPosSubmoduleFinThree := h ▸ Submodule.mem_top
    simp at hmem
  · intro h
    have hmem : (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0) ∈
        ddpPosSubmoduleFinThree ⊓ LinearMap.ker ddpPosCFinThree.mulVecLin := by
      refine ⟨by simp, ?_⟩
      ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
    rw [h] at hmem
    simpa using congrFun hmem 2

/-- Geometric invariance conditions hold on `Matrix.ddpPosSubmoduleFinThree`. -/
theorem ddpPosFinThree_invariance :
    LinearMap.range ddpPosDFinThree.mulVecLin ≤ ddpPosSubmoduleFinThree ∧
      ddpPosSubmoduleFinThree ≤ LinearMap.ker ddpPosTFinThree.mulVecLin ∧
      ddpPosAFinThree.IsControlledInvariant ddpPosBFinThree ddpPosSubmoduleFinThree ∧
      ddpPosCFinThree.IsConditionedInvariant ddpPosAFinThree ddpPosSubmoduleFinThree := by
  refine ⟨ddpPosSubmoduleFinThree_structure.2.1.le, le_rfl, ?_, ?_⟩
  · rw [Matrix.isControlledInvariant_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x 0 = 0 := (mem_ddpPosSubmoduleFinThree_iff x).mp hx
    refine Submodule.mem_sup.mpr ⟨fun i ↦ if i = 1 then x 2 else 0, by simp,
      ddpPosBFinThree *ᵥ (fun _ ↦ x 1), ⟨fun _ ↦ x 1, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, hx0]
  · rw [Matrix.isConditionedInvariant_iff]
    rintro _ ⟨x, ⟨hxW, hxC⟩, rfl⟩
    have hx1 : x 1 = 0 := by
      have h0 := congrFun hxC 0
      simpa [Matrix.mulVec, dotProduct] using h0
    rw [mem_ddpPosSubmoduleFinThree_iff]
    simp [Matrix.mulVec, dotProduct, hx1]

/-- Closed-loop discrete-time and continuous-time exponential decoupling holds on the `Fin 3`
positive witness under static output feedback $G = (1)$. -/
theorem ddpPosFinThree_closedLoop_decoupled :
    (∀ r : ℕ,
      ddpPosTFinThree *
        (ddpPosAFinThree - ddpPosBFinThree * ddpPosGFinTwo * ddpPosCFinThree) ^ r *
        ddpPosDFinThree = 0) ∧
    (∀ t : ℝ,
      ddpPosTFinThree *
        NormedSpace.exp
          (t • (ddpPosAFinThree - ddpPosBFinThree * ddpPosGFinTwo * ddpPosCFinThree)) *
        ddpPosDFinThree = 0) := by
  have hM : ∀ r : ℕ, ddpPosTFinThree *
      (ddpPosAFinThree - ddpPosBFinThree * ddpPosGFinTwo * ddpPosCFinThree) ^ r *
      ddpPosDFinThree = 0 := by
    refine mul_pow_mul_eq_zero_of_invariant
      ddpPosFinThree_invariance.1 ddpPosFinThree_invariance.2.1 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_ddpPosSubmoduleFinThree_iff] at hx
    rw [mem_ddpPosSubmoduleFinThree_iff]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact ⟨hM, exp_mul_eq_zero_of_forall_pow_mul_eq_zero hM⟩

/-- Negative `Fin 3` witness state matrix
$A = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}$. -/
def ddpNegAFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

theorem ddpNegAFinThree_def :
    ddpNegAFinThree = Matrix.of fun (i j : Fin 3) ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma ddpNegAFinThree_apply (i j : Fin 3) :
    ddpNegAFinThree i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := rfl

private lemma ddpNegFinThree_no_invariant :
    ¬ ∃ W : Submodule ℝ (Fin 3 → ℝ),
      LinearMap.range ddpPosDFinThree.mulVecLin ≤ W ∧
        W ≤ LinearMap.ker ddpPosTFinThree.mulVecLin ∧
        ddpNegAFinThree.IsControlledInvariant ddpPosBFinThree W ∧
        ddpPosDFinThreeᵀ.IsConditionedInvariant ddpNegAFinThree W := by
  rintro ⟨W, hDW, hWT, hAB, hCA⟩
  have he2 : (ddpPosDFinThree *ᵥ (1 : Fin 1 → ℝ)) ∈ W := hDW ⟨1, rfl⟩
  by_cases h1 : ∃ w ∈ W, w 1 ≠ 0
  · obtain ⟨w, hwW, hw1⟩ := h1
    let e1 : Fin 3 → ℝ := (w 1)⁻¹ • (w - w 2 • (ddpPosDFinThree *ᵥ (1 : Fin 1 → ℝ)))
    have he1W : e1 ∈ W := W.smul_mem _ (W.sub_mem hwW (W.smul_mem _ he2))
    have he1C : ddpPosDFinThreeᵀ *ᵥ e1 = 0 := by
      ext i
      fin_cases i
      simp [e1, Matrix.mulVec, dotProduct]
    have hAe1 : ddpNegAFinThree *ᵥ e1 ∈ W := hCA ⟨e1, ⟨he1W, he1C⟩, rfl⟩
    have hT := congrFun (hWT hAe1) 0
    simp [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw1] at hT
  · push Not at h1
    have hAe2 : ddpNegAFinThree *ᵥ (ddpPosDFinThree *ᵥ (1 : Fin 1 → ℝ)) ∈
        W ⊔ LinearMap.range ddpPosBFinThree.mulVecLin := hAB ⟨_, he2, rfl⟩
    obtain ⟨w, hwW, y, ⟨u, rfl⟩, hwy⟩ := Submodule.mem_sup.mp hAe2
    have hcoord1 := congrFun hwy 1
    simp [Matrix.mulVec, dotProduct, h1 w hwW] at hcoord1

/-- On the `Fin 3` negative witness, state feedback $F = \begin{pmatrix} 0 & 1 & 0 \end{pmatrix}$
decouples the disturbance for all $r \in \mathbb{N}$, whereas no intermediate $(A, B)$- and
$(C, A)$-invariant subspace exists and hence no static output feedback $G$ can decouple. -/
theorem ddpNegFinThree_stateFeedback_yes_outputFeedback_no :
    (∀ r : ℕ,
      ddpPosTFinThree * (ddpNegAFinThree - ddpPosBFinThree * ddpPosCFinThree) ^ r *
        ddpPosDFinThree = 0) ∧
    (¬ ∃ W : Submodule ℝ (Fin 3 → ℝ),
      LinearMap.range ddpPosDFinThree.mulVecLin ≤ W ∧
        W ≤ LinearMap.ker ddpPosTFinThree.mulVecLin ∧
        ddpNegAFinThree.IsControlledInvariant ddpPosBFinThree W ∧
        ddpPosDFinThreeᵀ.IsConditionedInvariant ddpNegAFinThree W) ∧
    (¬ ∃ G : Matrix (Fin 1) (Fin 1) ℝ,
      ∀ r : ℕ,
        ddpPosTFinThree * (ddpNegAFinThree - ddpPosBFinThree * G * ddpPosDFinThreeᵀ) ^ r *
          ddpPosDFinThree = 0) := by
  refine ⟨?_, ddpNegFinThree_no_invariant,
    (exists_outputFeedback_decoupling_iff _ _ _ _ _).not.mpr ddpNegFinThree_no_invariant⟩
  refine mul_pow_mul_eq_zero_of_invariant
    ddpPosFinThree_invariance.1 ddpPosFinThree_invariance.2.1 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_ddpPosSubmoduleFinThree_iff] at hx
  rw [mem_ddpPosSubmoduleFinThree_iff]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Combined positive and negative `Fin 2 → ℝ` witnesses for static output-feedback disturbance
decoupling. -/
theorem exists_outputFeedback_decoupling_witness_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ)
      (T : Matrix (Fin 1) (Fin 2) ℝ),
      (T * A ^ 1 * D ≠ 0) ∧
      (∃ G : Matrix (Fin 1) (Fin 1) ℝ,
        (∀ r : ℕ, T * (A - B * G * C) ^ r * D = 0) ∧
        (∀ t : ℝ, T * NormedSpace.exp (t • (A - B * G * C)) * D = 0))) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ)
      (T : Matrix (Fin 1) (Fin 2) ℝ),
      ¬ ∃ W : Submodule ℝ (Fin 2 → ℝ),
        LinearMap.range D.mulVecLin ≤ W ∧ W ≤ LinearMap.ker T.mulVecLin ∧
          A.IsControlledInvariant B W ∧ C.IsConditionedInvariant A W) :=
  ⟨⟨ddpPosAFinTwo, ddpPosBFinTwo, ddpPosCFinTwo, ddpPosDFinTwo, ddpPosTFinTwo,
      ddpPosFinTwo_openLoop_ne_zero, ddpPosGFinTwo, ddpPosFinTwo_closedLoop_decoupled⟩,
    ⟨ddpNegAFinTwo, ddpNegBFinTwo, ddpPosCFinTwo, ddpPosDFinTwo, ddpPosTFinTwo,
      ddpNegFinTwo_no_invariant_and_no_decoupling.1⟩⟩

/-- Combined positive and negative `Fin 3 → ℝ` witnesses for static output-feedback disturbance
decoupling, contrasting solvable state-feedback decoupling against unsolvable output-feedback
decoupling when no intermediate $(A, B)$- and $(C, A)$-invariant subspace exists. -/
theorem exists_outputFeedback_decoupling_witness_fin_three :
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 3) (Fin 1) ℝ)
      (T : Matrix (Fin 1) (Fin 3) ℝ),
      (T * A ^ 2 * D ≠ 0) ∧
      (∃ G : Matrix (Fin 1) (Fin 1) ℝ,
        (∀ r : ℕ, T * (A - B * G * C) ^ r * D = 0) ∧
        (∀ t : ℝ, T * NormedSpace.exp (t • (A - B * G * C)) * D = 0))) ∧
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 3) (Fin 1) ℝ)
      (T : Matrix (Fin 1) (Fin 3) ℝ),
      (∃ F : Matrix (Fin 1) (Fin 3) ℝ, ∀ r : ℕ, T * (A - B * F) ^ r * D = 0) ∧
      (¬ ∃ W : Submodule ℝ (Fin 3 → ℝ),
        LinearMap.range D.mulVecLin ≤ W ∧ W ≤ LinearMap.ker T.mulVecLin ∧
          A.IsControlledInvariant B W ∧ C.IsConditionedInvariant A W)) :=
  ⟨⟨ddpPosAFinThree, ddpPosBFinThree, ddpPosCFinThree, ddpPosDFinThree, ddpPosTFinThree,
      ddpPosFinThree_openLoop_ne_zero, ddpPosGFinTwo, ddpPosFinThree_closedLoop_decoupled⟩,
    ⟨ddpNegAFinThree, ddpPosBFinThree, ddpPosDFinThreeᵀ, ddpPosDFinThree, ddpPosTFinThree,
      ⟨ddpPosCFinThree, ddpNegFinThree_stateFeedback_yes_outputFeedback_no.1⟩,
      ddpNegFinThree_stateFeedback_yes_outputFeedback_no.2.1⟩⟩

end ConcreteWitnesses

end Matrix
