module

public import PaperLib.Topology.Metrizable.HilbertCube
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Model Spaces of Infinite-Dimensional Manifold Topology

This module develops the topological and linear model spaces and ambient-subspace pair equivalences
underlying infinite-dimensional manifold topology:
1. Pair homeomorphisms `TopologicalSpace.IsPairHomeomorphic` ($(X, A) \cong (Y, B)$), their
   equivalence laws, ambient/subspace projections, complement and product functoriality, ambient
   homeomorphism transport, dense-closure invariance, and `[Nontrivial]` witnesses;
2. Explicit stability homeomorphisms on `TopologicalSpace.HilbertCube` ($Q \times [0, 1] \simeq_t
   Q$, $Q \times Q \simeq_t Q$, $Q^{\mathbb{N}} \simeq_t Q$), the pseudo-interior
   `TopologicalSpace.hilbertCubePseudoInterior` ($s = (0, 1)^{\mathbb{N}}$) and pseudo-boundary
   `TopologicalSpace.hilbertCubePseudoBoundary` ($B(Q) = Q \setminus s$), an explicit coordinatewise
   homeomorphism $s \simeq_t \mathbb{R}^{\mathbb{N}}$, Polishness of $s$, density of $s$ and $B(Q)$
   in $Q$, $\sigma$-compactness of $B(Q)$, and Baire-category non-$\sigma$-compactness of $s$;
3. The real Hilbert sequence space `TopologicalSpace.ell2Space` ($\ell_2$) and its dense
   $\sigma$-compact infinite-dimensional subspace `TauCeti.finiteSupportL2` ($\ell_2^f$), building
   directly on the Layer 2 `TauCeti` foundations (`TauCeti.mem_finiteSupportL2_iff`,
   `TauCeti.dense_finiteSupportL2`, `lp.separableSpace`, `lp.linearIndependent_single_one`) with
   threshold-support equivalence, convexity, $\sigma$-compactness, full-closure identity, infinite
   algebraic dimension of $\ell_2^f$ and its affine vector span, and `[Nontrivial]` witnesses
   inside and outside $\ell_2^f$.

## Main declarations

- `TopologicalSpace.IsPairHomeomorphic`, `TopologicalSpace.IsPairHomeomorphic.refl`,
  `TopologicalSpace.IsPairHomeomorphic.symm`, `TopologicalSpace.IsPairHomeomorphic.trans`,
  `TopologicalSpace.isPairHomeomorphic_closure_univ_iff`: pair homeomorphisms $(X, A) \cong (Y, B)$.
- `TopologicalSpace.hilbertCubeProdUnitIntervalHomeomorph`,
  `TopologicalSpace.hilbertCubeProdHomeomorph`, `TopologicalSpace.natPiHilbertCubeHomeomorph`:
  explicit homeomorphisms $Q \times [0, 1] \simeq_t Q$, $Q \times Q \simeq_t Q$, and
  $Q^{\mathbb{N}} \simeq_t Q$.
- `TopologicalSpace.hilbertCubePseudoInterior`, `TopologicalSpace.hilbertCubePseudoBoundary`,
  `TopologicalSpace.unitOpenIntervalHomeomorphReal`,
  `TopologicalSpace.hilbertCubePseudoInteriorHomeomorphPiNatReal`: the pseudo-interior $s$,
  pseudo-boundary $B(Q)$, and explicit homeomorphism $s \simeq_t \mathbb{R}^{\mathbb{N}}$.
- `TopologicalSpace.polishSpace_hilbertCubePseudoInterior`,
  `TopologicalSpace.dense_hilbertCubePseudoInterior`,
  `TopologicalSpace.dense_hilbertCubePseudoBoundary`,
  `TopologicalSpace.isSigmaCompact_hilbertCubePseudoBoundary`,
  `TopologicalSpace.not_isSigmaCompact_hilbertCubePseudoInterior`: Polishness, density, and
  $\sigma$-compactness dichotomy between $s$ and $B(Q)$.
- `TopologicalSpace.ell2Space`,
  `TopologicalSpace.mem_finiteSupportL2_iff_exists_forall_ge_eq_zero`,
  `TopologicalSpace.geometricHalfEll2`, `TopologicalSpace.isSigmaCompact_finiteSupportL2`,
  `TopologicalSpace.closure_finiteSupportL2`, `TopologicalSpace.instSeparableSpaceEll2Space`,
  `TopologicalSpace.separableSpace_ell2Space`, `TopologicalSpace.not_finiteDimensional_ell2Space`,
  `TopologicalSpace.not_module_finite_finiteSupportL2`,
  `TopologicalSpace.not_module_finite_vectorSpan_finiteSupportL2`: $\ell_2$ and $\ell_2^f$
  (`TauCeti.finiteSupportL2 ℝ`).
-/

@[expose] public section

open Function Metric Set Topology

namespace TopologicalSpace

section PairHomeomorphism

/-- Two pairs $(X, A)$ and $(Y, B)$ of topological spaces and subsets are *pair-homeomorphic* if
there exists a homeomorphism $h : X \simeq_t Y$ with $h(A) = B$. -/
def IsPairHomeomorphic (X : Type*) [TopologicalSpace X] (A : Set X)
    (Y : Type*) [TopologicalSpace Y] (B : Set Y) : Prop :=
  ∃ h : X ≃ₜ Y, h '' A = B

/-- Unfolding characterization of `TopologicalSpace.IsPairHomeomorphic`. -/
@[simp, grind =]
lemma isPairHomeomorphic_iff (X : Type*) [TopologicalSpace X] (A : Set X)
    (Y : Type*) [TopologicalSpace Y] (B : Set Y) :
    IsPairHomeomorphic X A Y B ↔ ∃ h : X ≃ₜ Y, h '' A = B := Iff.rfl

/-- Pair homeomorphism is reflexive via the identity homeomorphism. -/
theorem IsPairHomeomorphic.refl (X : Type*) [TopologicalSpace X] (A : Set X) :
    IsPairHomeomorphic X A X A := ⟨Homeomorph.refl X, image_id A⟩

/-- Pair homeomorphism is symmetric via the inverse homeomorphism. -/
theorem IsPairHomeomorphic.symm {X : Type*} [TopologicalSpace X] {A : Set X}
    {Y : Type*} [TopologicalSpace Y] {B : Set Y} (h : IsPairHomeomorphic X A Y B) :
    IsPairHomeomorphic Y B X A := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e.symm, ?_⟩
  ext x
  simp [e.symm_apply_eq]

/-- Pair homeomorphism is transitive via composition of homeomorphisms. -/
theorem IsPairHomeomorphic.trans {X : Type*} [TopologicalSpace X] {A : Set X}
    {Y : Type*} [TopologicalSpace Y] {B : Set Y} {Z : Type*} [TopologicalSpace Z] {C : Set Z}
    (h₁ : IsPairHomeomorphic X A Y B) (h₂ : IsPairHomeomorphic Y B Z C) :
    IsPairHomeomorphic X A Z C := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, image_comp e₂ e₁ A⟩

/-- Any pair homeomorphism $(X, A) \cong (Y, B)$ yields an ambient homeomorphism $X \simeq_t Y$. -/
theorem IsPairHomeomorphic.nonempty_ambient_homeomorph
    {X : Type*} [TopologicalSpace X] {A : Set X} {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    (h : IsPairHomeomorphic X A Y B) : Nonempty (X ≃ₜ Y) := by rcases h with ⟨e, -⟩; exact ⟨e⟩

/-- Any pair homeomorphism $(X, A) \cong (Y, B)$ restricts to a subspace homeomorphism
$A \simeq_t B$. -/
theorem IsPairHomeomorphic.nonempty_subspace_homeomorph
    {X : Type*} [TopologicalSpace X] {A : Set X} {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    (h : IsPairHomeomorphic X A Y B) : Nonempty (↥A ≃ₜ ↥B) := by
  obtain ⟨e, he⟩ := h
  exact ⟨(e.image A).trans (Homeomorph.setCongr he)⟩

/-- Any pair homeomorphism $(X, A) \cong (Y, B)$ induces $(X, A^c) \cong (Y, B^c)$. -/
theorem IsPairHomeomorphic.compl {X : Type*} [TopologicalSpace X] {A : Set X}
    {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    (h : IsPairHomeomorphic X A Y B) : IsPairHomeomorphic X Aᶜ Y Bᶜ := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, image_compl_eq e.bijective⟩

/-- Complement equivalence: $(X, A^c) \cong (Y, B^c)$ if and only if $(X, A) \cong (Y, B)$. -/
theorem isPairHomeomorphic_compl_iff {X : Type*} [TopologicalSpace X] (A : Set X)
    {Y : Type*} [TopologicalSpace Y] (B : Set Y) :
    IsPairHomeomorphic X Aᶜ Y Bᶜ ↔ IsPairHomeomorphic X A Y B :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl, IsPairHomeomorphic.compl⟩

/-- Pair homeomorphisms are closed under Cartesian products. -/
theorem IsPairHomeomorphic.prod {X₁ : Type*} [TopologicalSpace X₁] {A₁ : Set X₁}
    {Y₁ : Type*} [TopologicalSpace Y₁] {B₁ : Set Y₁}
    {X₂ : Type*} [TopologicalSpace X₂] {A₂ : Set X₂}
    {Y₂ : Type*} [TopologicalSpace Y₂] {B₂ : Set Y₂}
    (h₁ : IsPairHomeomorphic X₁ A₁ Y₁ B₁) (h₂ : IsPairHomeomorphic X₂ A₂ Y₂ B₂) :
    IsPairHomeomorphic (X₁ × X₂) (A₁ ×ˢ A₂) (Y₁ × Y₂) (B₁ ×ˢ B₂) := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.prodCongr e₂, prodMap_image_prod e₁ e₂ A₁ A₂⟩

/-- Left-ambient homeomorphism invariance of `TopologicalSpace.IsPairHomeomorphic`. -/
theorem isPairHomeomorphic_of_homeomorph_left {X' X : Type*} [TopologicalSpace X']
    [TopologicalSpace X] (e : X' ≃ₜ X) (A : Set X) {Y : Type*} [TopologicalSpace Y] (B : Set Y) :
    IsPairHomeomorphic X' (e ⁻¹' A) Y B ↔ IsPairHomeomorphic X A Y B := by
  have hp : IsPairHomeomorphic X' (e ⁻¹' A) X A := ⟨e, e.surjective.image_preimage A⟩
  exact ⟨hp.symm.trans, hp.trans⟩

/-- Right-ambient homeomorphism invariance of `TopologicalSpace.IsPairHomeomorphic`. -/
theorem isPairHomeomorphic_of_homeomorph_right {X : Type*} [TopologicalSpace X] (A : Set X)
    {Y' Y : Type*} [TopologicalSpace Y'] [TopologicalSpace Y] (e : Y' ≃ₜ Y) (B : Set Y) :
    IsPairHomeomorphic X A Y' (e ⁻¹' B) ↔ IsPairHomeomorphic X A Y B := by
  have hp : IsPairHomeomorphic Y' (e ⁻¹' B) Y B := ⟨e, e.surjective.image_preimage B⟩
  exact ⟨fun h ↦ h.trans hp, fun h ↦ h.trans hp.symm⟩

/-- When $\overline{C} = E$, the subspace pair $(\overline{C}, C)$ is pair-homeomorphic to $(Z, W)$
if and only if $(E, C)$ is pair-homeomorphic to $(Z, W)$. -/
theorem isPairHomeomorphic_closure_univ_iff {E : Type*} [TopologicalSpace E] {C : Set E}
    (hC : closure C = Set.univ) {Z : Type*} [TopologicalSpace Z] (W : Set Z) :
    IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C) Z W ↔
      IsPairHomeomorphic E C Z W :=
  isPairHomeomorphic_of_homeomorph_left
    ((Homeomorph.setCongr hC).trans (Homeomorph.Set.univ E)) C W

/-- The pair $(\mathbb{R}, [0, 1])$ is not pair-homeomorphic to $(\mathbb{R}, (0, 1))$. -/
theorem not_isPairHomeomorphic_Icc_Ioo :
    ¬ IsPairHomeomorphic ℝ (Set.Icc (0 : ℝ) 1) ℝ (Set.Ioo (0 : ℝ) 1) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_subspace_homeomorph
  have : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcomp : IsCompact (Set.Ioo (0 : ℝ) 1) := isCompact_iff_compactSpace.mpr e.compactSpace
  have heq : Set.Ioo (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
    hcomp.isClosed.closure_eq.symm.trans (closure_Ioo zero_ne_one)
  exact lt_irrefl 0 (heq.symm ▸ left_mem_Icc.mpr zero_le_one).1

/-- Non-vacuity witness: $(\mathbb{R}, [0, 1])$ is a nontrivial pair satisfying
`TopologicalSpace.IsPairHomeomorphic`. -/
theorem exists_nontrivial_isPairHomeomorphic :
    ∃ (X : Type) (tX : TopologicalSpace X) (A B : Set X),
      Nontrivial X ∧ Nontrivial ↥A ∧ Nontrivial ↥B ∧ @IsPairHomeomorphic X tX A X tX B :=
  ⟨ℝ, inferInstance, Set.Icc 0 1, Set.Icc 0 1, inferInstance, inferInstance,
    inferInstance, IsPairHomeomorphic.refl ℝ (Set.Icc 0 1)⟩

/-- Non-tautology witness: $(\mathbb{R}, [0, 1])$ and $(\mathbb{R}, (0, 1))$ are nontrivial pairs
failing `TopologicalSpace.IsPairHomeomorphic`. -/
theorem exists_nontrivial_not_isPairHomeomorphic :
    ∃ (X : Type) (tX : TopologicalSpace X) (A B : Set X),
      Nontrivial X ∧ Nontrivial ↥A ∧ Nontrivial ↥B ∧ ¬ @IsPairHomeomorphic X tX A X tX B := by
  have hB : Nontrivial ↥(Set.Ioo (0 : ℝ) 1) :=
    ⟨⟨1 / 4, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩,
      fun h ↦ by have h1 := congrArg Subtype.val h; norm_num at h1⟩
  exact ⟨ℝ, inferInstance, Set.Icc 0 1, Set.Ioo 0 1, inferInstance, inferInstance, hB,
    not_isPairHomeomorphic_Icc_Ioo⟩

end PairHomeomorphism

section HilbertCubeModelSpace

/-- Explicit coordinate-shift homeomorphism $Q \times [0, 1] \simeq_t Q$ sending $(z, t)$ to
$(t, z_0, z_1, \dots)$ with inverse $w \mapsto ((w_{n+1})_{n \in \mathbb{N}}, w_0)$. -/
def hilbertCubeProdUnitIntervalHomeomorph :
    HilbertCube × Set.Icc (0 : ℝ) 1 ≃ₜ HilbertCube where
  toFun p n := Nat.casesOn n p.2 p.1
  invFun w := (fun n ↦ w (n + 1), w 0)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) rfl
  right_inv w := funext fun n ↦ by cases n <;> rfl
  continuous_toFun := continuous_pi fun n ↦ by
    cases n
    · exact continuous_snd
    · exact (continuous_apply _).comp continuous_fst
  continuous_invFun :=
    (continuous_pi fun n ↦ continuous_apply (n + 1)).prodMk (continuous_apply 0)

/-- Zeroth coordinate of `hilbertCubeProdUnitIntervalHomeomorph p` is `p.2`. -/
@[simp, grind =]
lemma hilbertCubeProdUnitIntervalHomeomorph_apply_zero (p : HilbertCube × Set.Icc (0 : ℝ) 1) :
    hilbertCubeProdUnitIntervalHomeomorph p 0 = p.2 := rfl

/-- Shifted coordinate `(n + 1)` of `hilbertCubeProdUnitIntervalHomeomorph p` is `p.1 n`. -/
@[simp, grind =]
lemma hilbertCubeProdUnitIntervalHomeomorph_apply_succ
    (p : HilbertCube × Set.Icc (0 : ℝ) 1) (n : ℕ) :
    hilbertCubeProdUnitIntervalHomeomorph p (n + 1) = p.1 n := rfl

/-- Inverse evaluation of `hilbertCubeProdUnitIntervalHomeomorph` splits off the zeroth coordinate.
-/
@[simp, grind =]
lemma hilbertCubeProdUnitIntervalHomeomorph_symm_apply (w : HilbertCube) :
    hilbertCubeProdUnitIntervalHomeomorph.symm w = (fun n ↦ w (n + 1), w 0) := rfl

/-- Explicit even-odd coordinate-interleaving homeomorphism $Q \times Q \simeq_t Q$. -/
def hilbertCubeProdHomeomorph : HilbertCube × HilbertCube ≃ₜ HilbertCube where
  toFun p n := if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)
  invFun w := (fun k ↦ w (2 * k), fun k ↦ w (2 * k + 1))
  left_inv := fun ⟨z₁, z₂⟩ ↦ by
    ext k
    · have h0 : (2 * k) % 2 = 0 := by omega
      have h1 : (2 * k) / 2 = k := by omega
      change (if (2 * k) % 2 = 0 then z₁ ((2 * k) / 2) else z₂ ((2 * k) / 2)).val = (z₁ k).val
      rw [ite_eq_left h0, h1]
    · have h0 : (2 * k + 1) % 2 ≠ 0 := by omega
      have h1 : (2 * k + 1) / 2 = k := by omega
      change (if (2 * k + 1) % 2 = 0 then z₁ ((2 * k + 1) / 2) else z₂ ((2 * k + 1) / 2)).val =
        (z₂ k).val
      rw [ite_eq_right h0, h1]
  right_inv w := funext fun n ↦ by
    by_cases h : n % 2 = 0
    · have heq : 2 * (n / 2) = n := by omega
      change (if n % 2 = 0 then w (2 * (n / 2)) else w (2 * (n / 2) + 1)) = w n
      rw [ite_eq_left h, heq]
    · have heq : 2 * (n / 2) + 1 = n := by omega
      change (if n % 2 = 0 then w (2 * (n / 2)) else w (2 * (n / 2) + 1)) = w n
      rw [ite_eq_right h, heq]
  continuous_toFun := continuous_pi fun n ↦ by
    by_cases h : n % 2 = 0
    · have heq : (fun p : HilbertCube × HilbertCube ↦
          if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)) = fun p ↦ p.1 (n / 2) :=
        funext fun _ ↦ ite_eq_left h
      exact heq ▸ (continuous_apply (n / 2)).comp continuous_fst
    · have heq : (fun p : HilbertCube × HilbertCube ↦
          if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)) = fun p ↦ p.2 (n / 2) :=
        funext fun _ ↦ ite_eq_right h
      exact heq ▸ (continuous_apply (n / 2)).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun k ↦ continuous_apply (2 * k)).prodMk
      (continuous_pi fun k ↦ continuous_apply (2 * k + 1))

/-- Coordinate formula for `hilbertCubeProdHomeomorph p n`. -/
lemma hilbertCubeProdHomeomorph_apply (p : HilbertCube × HilbertCube) (n : ℕ) :
    hilbertCubeProdHomeomorph p n = if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2) := rfl

/-- Even coordinate evaluation of `hilbertCubeProdHomeomorph p`. -/
@[simp, grind =]
lemma hilbertCubeProdHomeomorph_apply_two_mul (p : HilbertCube × HilbertCube) (k : ℕ) :
    hilbertCubeProdHomeomorph p (2 * k) = p.1 k := by
  have heven : (2 * k) % 2 = 0 := by omega
  rw [hilbertCubeProdHomeomorph_apply, ite_eq_left heven, Nat.mul_div_right k (by omega)]

/-- Odd coordinate evaluation of `hilbertCubeProdHomeomorph p`. -/
@[simp, grind =]
lemma hilbertCubeProdHomeomorph_apply_two_mul_add_one (p : HilbertCube × HilbertCube) (k : ℕ) :
    hilbertCubeProdHomeomorph p (2 * k + 1) = p.2 k := by
  have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hilbertCubeProdHomeomorph_apply, ite_eq_right hodd, hdiv]

/-- Inverse evaluation of `hilbertCubeProdHomeomorph` separates even and odd coordinates. -/
@[simp, grind =]
lemma hilbertCubeProdHomeomorph_symm_apply (w : HilbertCube) :
    hilbertCubeProdHomeomorph.symm w = (fun k ↦ w (2 * k), fun k ↦ w (2 * k + 1)) := rfl

/-- Explicit countable-power homeomorphism $Q^{\mathbb{N}} \simeq_t Q$ via Cantor pairing. -/
def natPiHilbertCubeHomeomorph : (ℕ → HilbertCube) ≃ₜ HilbertCube where
  toFun f n := f (Nat.unpair n).1 (Nat.unpair n).2
  invFun w i j := w (Nat.pair i j)
  left_inv f := funext fun i ↦ funext fun j ↦ by
    change f (Nat.unpair (Nat.pair i j)).1 (Nat.unpair (Nat.pair i j)).2 = f i j
    rw [Nat.unpair_pair]
  right_inv w := funext fun n ↦ by
    change w (Nat.pair (Nat.unpair n).1 (Nat.unpair n).2) = w n
    rw [Nat.pair_unpair]
  continuous_toFun := continuous_pi fun n ↦
    (continuous_apply (Nat.unpair n).2).comp (continuous_apply (Nat.unpair n).1)
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_apply (Nat.pair i j)

/-- Coordinate evaluation of `natPiHilbertCubeHomeomorph f` via `Nat.unpair`. -/
@[simp, grind =]
lemma natPiHilbertCubeHomeomorph_apply (f : ℕ → HilbertCube) (n : ℕ) :
    natPiHilbertCubeHomeomorph f n = f (Nat.unpair n).1 (Nat.unpair n).2 := rfl

/-- Coordinate evaluation of `natPiHilbertCubeHomeomorph.symm w` via `Nat.pair`. -/
@[simp, grind =]
lemma natPiHilbertCubeHomeomorph_symm_apply (w : HilbertCube) (i j : ℕ) :
    natPiHilbertCubeHomeomorph.symm w i j = w (Nat.pair i j) := rfl

/-- The *pseudo-interior* $s = (0, 1)^{\mathbb{N}}$ of the Hilbert cube. -/
def hilbertCubePseudoInterior : Set HilbertCube := {z | ∀ n : ℕ, (z n : ℝ) ∈ Set.Ioo 0 1}

/-- Definitional unfolding of `TopologicalSpace.hilbertCubePseudoInterior`. -/
lemma hilbertCubePseudoInterior_def :
    hilbertCubePseudoInterior = {z | ∀ n : ℕ, (z n : ℝ) ∈ Set.Ioo 0 1} := rfl

/-- Membership characterization for `TopologicalSpace.hilbertCubePseudoInterior`. -/
@[simp, grind =]
lemma mem_hilbertCubePseudoInterior_iff {z : HilbertCube} :
    z ∈ hilbertCubePseudoInterior ↔ ∀ n : ℕ, (z n : ℝ) ∈ Set.Ioo 0 1 := Iff.rfl

/-- The *pseudo-boundary* $B(Q) = Q \setminus s$ of the Hilbert cube $Q = [0, 1]^{\mathbb{N}}$. -/
def hilbertCubePseudoBoundary : Set HilbertCube := hilbertCubePseudoInteriorᶜ

/-- Definitional unfolding of `TopologicalSpace.hilbertCubePseudoBoundary`. -/
lemma hilbertCubePseudoBoundary_def : hilbertCubePseudoBoundary = hilbertCubePseudoInteriorᶜ := rfl

/-- Membership characterization for `TopologicalSpace.hilbertCubePseudoBoundary`. -/
@[simp, grind =]
lemma mem_hilbertCubePseudoBoundary_iff {z : HilbertCube} :
    z ∈ hilbertCubePseudoBoundary ↔ z ∉ hilbertCubePseudoInterior := Iff.rfl

/-- A point $z \in Q$ lies in `TopologicalSpace.hilbertCubePseudoBoundary` iff some coordinate
equals $0$ or $1$. -/
theorem mem_hilbertCubePseudoBoundary_iff_exists {z : HilbertCube} :
    z ∈ hilbertCubePseudoBoundary ↔ ∃ n : ℕ, (z n : ℝ) = 0 ∨ (z n : ℝ) = 1 := by
  rw [mem_hilbertCubePseudoBoundary_iff, mem_hilbertCubePseudoInterior_iff]
  push Not
  refine exists_congr fun n ↦ ?_
  have hlo : 0 ≤ (z n : ℝ) := (z n).property.1
  have hhi : (z n : ℝ) ≤ 1 := (z n).property.2
  rw [Set.mem_Ioo]
  exact ⟨fun hnot ↦ (eq_or_lt_of_le hlo).elim (fun heq ↦ Or.inl heq.symm)
    (fun hlt ↦ Or.inr (le_antisymm hhi (not_lt.mp fun hlt1 ↦ hnot ⟨hlt, hlt1⟩))),
    by rintro (h0 | h1) ⟨hlt0, hlt1⟩ <;> linarith⟩

/-- Explicit homeomorphism $(0, 1) \simeq_t \mathbb{R}$ sending $x \in (0, 1)$ to
$(2x - 1)/(1 - |2x - 1|)$, with inverse $y \mapsto (y/(1 + |y|) + 1)/2$. -/
noncomputable def unitOpenIntervalHomeomorphReal : Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ where
  toFun x := (2 * (x : ℝ) - 1) / (1 - |2 * (x : ℝ) - 1|)
  invFun y := ⟨(y / (1 + |y|) + 1) / 2, by
    have hpos : 0 < 1 + |y| := by positivity
    have hlt : |y / (1 + |y|)| < 1 := by
      rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
      linarith [abs_nonneg y]
    rw [abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩⟩
  left_inv x := by
    ext
    dsimp only
    set u : ℝ := 2 * (x : ℝ) - 1
    have hu : |u| < 1 := abs_lt.mpr ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
    have hden : 0 < 1 - |u| := sub_pos.mpr hu
    rw [abs_div, abs_of_pos hden]
    have h1 : 1 + |u| / (1 - |u|) = 1 / (1 - |u|) := by field_simp [hden.ne']; ring
    rw [h1, div_div_eq_mul_div, div_one, div_mul_cancel₀ u hden.ne']
    linarith
  right_inv y := by
    dsimp only
    have hpos : 0 < 1 + |y| := by positivity
    have htwo : 2 * ((y / (1 + |y|) + 1) / 2) - 1 = y / (1 + |y|) := by ring
    rw [htwo, abs_div, abs_of_pos hpos]
    have hden : 1 - |y| / (1 + |y|) = 1 / (1 + |y|) := by field_simp [hpos.ne']; ring
    rw [hden, div_div_eq_mul_div, div_one, div_mul_cancel₀ y hpos.ne']
  continuous_toFun := by
    have hnum : Continuous (fun x : Set.Ioo (0 : ℝ) 1 ↦ 2 * (x : ℝ) - 1) :=
      (continuous_const.mul continuous_subtypeVal).sub continuous_const
    refine hnum.div (continuous_const.sub hnum.abs) fun x ↦ ?_
    have hu : |2 * (x : ℝ) - 1| < 1 :=
      abs_lt.mpr ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
    linarith
  continuous_invFun := by
    have hid : Continuous (fun y : ℝ ↦ y) := continuous_id
    have hfrac : Continuous (fun y : ℝ ↦ y / (1 + |y|)) :=
      hid.div (continuous_const.add continuous_abs) fun y ↦ by linarith [abs_nonneg y]
    exact ((hfrac.add continuous_const).div_const 2).subtype_mk _

/-- Explicit evaluation formula for `unitOpenIntervalHomeomorphReal`. -/
@[simp, grind =]
lemma unitOpenIntervalHomeomorphReal_apply (x : Set.Ioo (0 : ℝ) 1) :
    unitOpenIntervalHomeomorphReal x = (2 * (x : ℝ) - 1) / (1 - |2 * (x : ℝ) - 1|) := rfl

/-- Explicit inverse evaluation formula for `unitOpenIntervalHomeomorphReal.symm`. -/
@[simp, grind =]
lemma coe_unitOpenIntervalHomeomorphReal_symm_apply (y : ℝ) :
    (unitOpenIntervalHomeomorphReal.symm y : ℝ) = (y / (1 + |y|) + 1) / 2 := rfl

/-- Explicit coordinatewise homeomorphism $s \simeq_t \mathbb{R}^{\mathbb{N}}$ between
`TopologicalSpace.hilbertCubePseudoInterior` and $\mathbb{N} \to \mathbb{R}$. -/
noncomputable def hilbertCubePseudoInteriorHomeomorphPiNatReal :
    ↥hilbertCubePseudoInterior ≃ₜ (ℕ → ℝ) where
  toFun z n := unitOpenIntervalHomeomorphReal ⟨(z.val n : ℝ), z.property n⟩
  invFun y := ⟨fun n ↦ ⟨(unitOpenIntervalHomeomorphReal.symm (y n) : ℝ),
    Set.Ioo_subset_Icc_self (unitOpenIntervalHomeomorphReal.symm (y n)).property⟩,
    fun n ↦ (unitOpenIntervalHomeomorphReal.symm (y n)).property⟩
  left_inv z := by
    ext n
    dsimp only
    exact congrArg Subtype.val
      (unitOpenIntervalHomeomorphReal.symm_apply_apply ⟨(z.val n : ℝ), z.property n⟩)
  right_inv y := funext fun n ↦ unitOpenIntervalHomeomorphReal.apply_symm_apply (y n)
  continuous_toFun := continuous_pi fun n ↦
    unitOpenIntervalHomeomorphReal.continuous.comp
      ((continuous_subtypeVal.comp ((continuous_apply n).comp continuous_subtypeVal)).subtype_mk
        _)
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun n ↦
      (continuous_subtypeVal.comp
        (unitOpenIntervalHomeomorphReal.symm.continuous.comp (continuous_apply n))).subtype_mk _) _

/-- Coordinate evaluation of `hilbertCubePseudoInteriorHomeomorphPiNatReal`. -/
@[simp, grind =]
lemma hilbertCubePseudoInteriorHomeomorphPiNatReal_apply
    (z : ↥hilbertCubePseudoInterior) (n : ℕ) :
    hilbertCubePseudoInteriorHomeomorphPiNatReal z n =
      (2 * (z.val n : ℝ) - 1) / (1 - |2 * (z.val n : ℝ) - 1|) := rfl

/-- Coordinate evaluation of `hilbertCubePseudoInteriorHomeomorphPiNatReal.symm`. -/
@[simp, grind =]
lemma coe_hilbertCubePseudoInteriorHomeomorphPiNatReal_symm_apply (y : ℕ → ℝ) (n : ℕ) :
    (((hilbertCubePseudoInteriorHomeomorphPiNatReal.symm y : ↥hilbertCubePseudoInterior) :
      HilbertCube) n : ℝ) = (y n / (1 + |y n|) + 1) / 2 := rfl

/-- The pseudo-interior $s = (0, 1)^{\mathbb{N}}$ of the Hilbert cube is a Polish space. -/
theorem polishSpace_hilbertCubePseudoInterior : PolishSpace ↥hilbertCubePseudoInterior :=
  hilbertCubePseudoInteriorHomeomorphPiNatReal.isClosedEmbedding.polishSpace

/-- The pseudo-interior $s = (0, 1)^{\mathbb{N}}$ is dense in the Hilbert cube $Q$. -/
theorem dense_hilbertCubePseudoInterior : Dense hilbertCubePseudoInterior := by
  intro z
  let seq : ℕ → HilbertCube := fun k n ↦
    ⟨((k : ℝ) * (z n : ℝ) + 1 / 2) / ((k : ℝ) + 1), by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact ⟨div_nonneg (by nlinarith [(z n).property.1]) hk.le,
        (div_le_one hk).mpr (by nlinarith [(z n).property.2])⟩⟩
  have hmem : ∀ k : ℕ, seq k ∈ hilbertCubePseudoInterior := fun k n ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact ⟨div_pos (by nlinarith [(z n).property.1]) hk,
      (div_lt_one hk).mpr (by nlinarith [(z n).property.2])⟩
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro n
    rw [tendsto_subtype_rng]
    have heq : (fun k : ℕ ↦ (seq k n : ℝ)) =
        fun k : ℕ ↦ (z n : ℝ) + (1 / 2 - (z n : ℝ)) * ((k : ℝ) + 1)⁻¹ := by
      ext k
      dsimp only [seq]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
      ring
    rw [heq]
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      Filter.Tendsto.inv_tendsto_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add (hinv.const_mul (1 / 2 - (z n : ℝ)))
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- The pseudo-boundary $B(Q) = Q \setminus s$ is dense in the Hilbert cube $Q$. -/
theorem dense_hilbertCubePseudoBoundary : Dense hilbertCubePseudoBoundary := by
  classical
  intro z
  let seq : ℕ → HilbertCube := fun k ↦ Function.update z k (hilbertCubeZero k)
  have hmem : ∀ k : ℕ, seq k ∈ hilbertCubePseudoBoundary := fun k ↦
    mem_hilbertCubePseudoBoundary_iff_exists.mpr
      ⟨k, Or.inl (by simp only [seq, Function.update_self, coe_hilbertCubeZero_apply])⟩
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with k hk
    exact (Function.update_of_ne hk.ne (hilbertCubeZero k) z).symm
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

private def hilbertCubeBoundaryFace (n : ℕ) : Set HilbertCube := {z | (z n : ℝ) = 0 ∨ (z n : ℝ) = 1}

private lemma isClosed_hilbertCubeBoundaryFace (n : ℕ) : IsClosed (hilbertCubeBoundaryFace n) := by
  have hc : Continuous (fun z : HilbertCube ↦ (z n : ℝ)) :=
    continuous_subtypeVal.comp (continuous_apply n)
  exact (isClosed_singleton.preimage hc).union (isClosed_singleton.preimage hc)

private lemma iUnion_hilbertCubeBoundaryFace :
    (⋃ n : ℕ, hilbertCubeBoundaryFace n) = hilbertCubePseudoBoundary :=
  Set.ext fun _ ↦ (Set.mem_iUnion).trans mem_hilbertCubePseudoBoundary_iff_exists.symm

/-- The pseudo-boundary $B(Q) = Q \setminus s$ is $\sigma$-compact in the Hilbert cube $Q$. -/
theorem isSigmaCompact_hilbertCubePseudoBoundary : IsSigmaCompact hilbertCubePseudoBoundary := by
  rw [← iUnion_hilbertCubeBoundaryFace]
  exact isSigmaCompact_iUnion hilbertCubeBoundaryFace fun n ↦
    (isClosed_hilbertCubeBoundaryFace n).isCompact.isSigmaCompact

/-- The pseudo-interior $s = (0, 1)^{\mathbb{N}}$ is not $\sigma$-compact in $Q$. -/
theorem not_isSigmaCompact_hilbertCubePseudoInterior :
    ¬ IsSigmaCompact hilbertCubePseudoInterior := by
  rintro ⟨K, hK_comp, hK_union⟩
  let G : ℕ ⊕ ℕ → Set HilbertCube :=
    Sum.elim (fun n ↦ (hilbertCubeBoundaryFace n)ᶜ) (fun k ↦ (K k)ᶜ)
  have hopen : ∀ i : ℕ ⊕ ℕ, IsOpen (G i) := by
    rintro (n | k)
    · exact (isClosed_hilbertCubeBoundaryFace n).isOpen_compl
    · exact (hK_comp k).isClosed.isOpen_compl
  have hdense : ∀ i : ℕ ⊕ ℕ, Dense (G i) := by
    rintro (n | k)
    · refine dense_hilbertCubePseudoInterior.mono fun z hz ↦ ?_
      have hn : (z n : ℝ) ∈ Set.Ioo 0 1 := mem_hilbertCubePseudoInterior_iff.mp hz n
      rintro (h0 | h1) <;> linarith [hn.1, hn.2]
    · refine dense_hilbertCubePseudoBoundary.mono fun z hz hzk ↦ ?_
      have hzu : z ∈ ⋃ m : ℕ, K m := mem_iUnion.mpr ⟨k, hzk⟩
      rw [hK_union] at hzu
      exact mem_hilbertCubePseudoBoundary_iff.mp hz hzu
  have hd : Dense (⋂ i : ℕ ⊕ ℕ, G i) := dense_iInter_of_isOpen hopen hdense
  have : Nonempty HilbertCube := ⟨hilbertCubeZero⟩
  obtain ⟨z, hz⟩ := hd.nonempty
  have hz_int : z ∈ hilbertCubePseudoInterior := by
    by_contra hnot
    rw [← mem_hilbertCubePseudoBoundary_iff, ← iUnion_hilbertCubeBoundaryFace] at hnot
    obtain ⟨n, hn⟩ := mem_iUnion.mp hnot
    exact mem_iInter.mp hz (Sum.inl n) hn
  rw [← hK_union] at hz_int
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz_int
  exact mem_iInter.mp hz (Sum.inr k) hk

/-- The constant midpoint sequence $n \mapsto 1/2$ in `TopologicalSpace.HilbertCube`. -/
noncomputable def hilbertCubeHalf : HilbertCube := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `TopologicalSpace.hilbertCubeHalf`. -/
lemma hilbertCubeHalf_def : hilbertCubeHalf = fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

/-- Coordinate evaluation of `TopologicalSpace.hilbertCubeHalf`. -/
@[simp, grind =]
lemma hilbertCubeHalf_apply (n : ℕ) : hilbertCubeHalf n = ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

/-- Real-valued coordinate evaluation of `TopologicalSpace.hilbertCubeHalf`. -/
@[grind =]
lemma coe_hilbertCubeHalf_apply (n : ℕ) : (hilbertCubeHalf n : ℝ) = 1 / 2 := rfl

/-- Positive witness: `TopologicalSpace.hilbertCubeHalf` belongs to
`TopologicalSpace.hilbertCubePseudoInterior`. -/
theorem hilbertCubeHalf_mem_hilbertCubePseudoInterior :
    hilbertCubeHalf ∈ hilbertCubePseudoInterior := fun n ↦ by
  rw [coe_hilbertCubeHalf_apply]; exact ⟨by norm_num, by norm_num⟩

/-- Boundary witness: `TopologicalSpace.hilbertCubeZero` belongs to
`TopologicalSpace.hilbertCubePseudoBoundary`. -/
theorem hilbertCubeZero_mem_hilbertCubePseudoBoundary :
    hilbertCubeZero ∈ hilbertCubePseudoBoundary :=
  mem_hilbertCubePseudoBoundary_iff_exists.mpr ⟨0, Or.inl (coe_hilbertCubeZero_apply 0)⟩

/-- The pseudo-interior `TopologicalSpace.hilbertCubePseudoInterior` is a nontrivial subspace. -/
theorem nontrivial_hilbertCubePseudoInterior : Nontrivial ↥hilbertCubePseudoInterior := by
  let q : HilbertCube := fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩
  have hq : q ∈ hilbertCubePseudoInterior := fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨⟨⟨hilbertCubeHalf, hilbertCubeHalf_mem_hilbertCubePseudoInterior⟩, ⟨q, hq⟩, fun h ↦ ?_⟩⟩
  have h0 : (hilbertCubeHalf 0 : ℝ) = (q 0 : ℝ) :=
    congrArg (fun x : ↥hilbertCubePseudoInterior ↦ (x.val 0 : ℝ)) h
  rw [coe_hilbertCubeHalf_apply] at h0
  norm_num [q] at h0

/-- The pseudo-boundary `TopologicalSpace.hilbertCubePseudoBoundary` is a nontrivial subspace. -/
theorem nontrivial_hilbertCubePseudoBoundary : Nontrivial ↥hilbertCubePseudoBoundary := by
  have h1 : hilbertCubeOne ∈ hilbertCubePseudoBoundary :=
    mem_hilbertCubePseudoBoundary_iff_exists.mpr ⟨0, Or.inr (coe_hilbertCubeOne_apply 0)⟩
  exact ⟨⟨⟨hilbertCubeZero, hilbertCubeZero_mem_hilbertCubePseudoBoundary⟩, ⟨hilbertCubeOne, h1⟩,
    fun h ↦ hilbertCubeZero_ne_hilbertCubeOne (congrArg Subtype.val h)⟩⟩

end HilbertCubeModelSpace

section Ell2ModelSpace

/-- The real Hilbert sequence space $\ell_2 = \ell^2(\mathbb{N}, \mathbb{R})$ of square-summable
real sequences. -/
abbrev ell2Space : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- A sequence $x \in \ell_2$ lies in `TauCeti.finiteSupportL2 ℝ` iff all coordinates above some
threshold $N \in \mathbb{N}$ vanish. -/
theorem mem_finiteSupportL2_iff_exists_forall_ge_eq_zero {x : ell2Space} :
    x ∈ TauCeti.finiteSupportL2 ℝ ↔ ∃ N : ℕ, ∀ i : ℕ, N ≤ i → x i = 0 := by
  rw [TauCeti.mem_finiteSupportL2_iff]
  constructor
  · intro hx
    refine ⟨hx.toFinset.sup id + 1, fun i hi ↦ ?_⟩
    by_contra hne
    have hle : i ≤ hx.toFinset.sup id := Finset.le_sup (f := id) (hx.mem_toFinset.mpr hne)
    omega
  · rintro ⟨N, hN⟩
    refine (finite_Iio N).subset fun i hi ↦ ?_
    exact mem_Iio.mpr (not_le.mp fun hge ↦ hi (hN i hge))

/-- The finitely supported subspace `TauCeti.finiteSupportL2 ℝ` is nonempty as a subset of
`TopologicalSpace.ell2Space`. -/
theorem nonempty_finiteSupportL2 : (TauCeti.finiteSupportL2 ℝ : Set ell2Space).Nonempty :=
  ⟨0, (TauCeti.finiteSupportL2 ℝ).zero_mem⟩

/-- `TauCeti.finiteSupportL2 ℝ` is convex over $\mathbb{R}$ in `TopologicalSpace.ell2Space`. -/
theorem convex_finiteSupportL2 : Convex ℝ (TauCeti.finiteSupportL2 ℝ : Set ell2Space) :=
  (TauCeti.finiteSupportL2 ℝ).convex

/-- Every single-coordinate vector `lp.single 2 n c` lies in `TauCeti.finiteSupportL2 ℝ`. -/
theorem single_mem_finiteSupportL2 (n : ℕ) (c : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n c ∈ TauCeti.finiteSupportL2 ℝ := by
  rw [mem_finiteSupportL2_iff_exists_forall_ge_eq_zero]
  refine ⟨n + 1, fun i hi ↦ ?_⟩
  have hne : i ≠ n := by omega
  simp [Pi.single_eq_of_ne hne]

/-- The sequence $x_n = (1/2)^n$ in `TopologicalSpace.ell2Space`, witnessing $\ell_2 \setminus
\ell_2^f \neq \emptyset$. -/
noncomputable def geometricHalfEll2 : ell2Space :=
  ⟨fun n : ℕ ↦ (1 / 2 : ℝ) ^ n, by
    apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
    apply memℓp_gen
    simpa [norm_pow, norm_inv] using summable_geometric_two⟩

/-- Definitional unfolding of `TopologicalSpace.geometricHalfEll2` as a real sequence. -/
lemma geometricHalfEll2_def : ⇑geometricHalfEll2 = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := rfl

/-- Coordinate evaluation of `TopologicalSpace.geometricHalfEll2`. -/
@[simp, grind =]
lemma geometricHalfEll2_apply (n : ℕ) : geometricHalfEll2 n = (1 / 2 : ℝ) ^ n := rfl

/-- The geometric sequence $n \mapsto (1/2)^n$ does not belong to `TauCeti.finiteSupportL2 ℝ`. -/
theorem notMem_finiteSupportL2_geometricHalfEll2 :
    geometricHalfEll2 ∉ TauCeti.finiteSupportL2 ℝ := by
  rw [mem_finiteSupportL2_iff_exists_forall_ge_eq_zero]
  rintro ⟨N, hN⟩
  exact pow_ne_zero N (by norm_num : (1 / 2 : ℝ) ≠ 0)
    ((geometricHalfEll2_apply N).symm.trans (hN N le_rfl))

/-- Non-tautology witness: `TauCeti.finiteSupportL2 ℝ` is a proper subset of
`TopologicalSpace.ell2Space`. -/
theorem exists_notMem_finiteSupportL2 : ∃ x : ell2Space, x ∉ TauCeti.finiteSupportL2 ℝ :=
  ⟨geometricHalfEll2, notMem_finiteSupportL2_geometricHalfEll2⟩

/-- The finitely supported subspace `TauCeti.finiteSupportL2 ℝ` is nontrivial, containing $0$ and
$e_0$. -/
theorem nontrivial_finiteSupportL2 : Nontrivial ↥(TauCeti.finiteSupportL2 ℝ) := by
  refine ⟨⟨⟨0, (TauCeti.finiteSupportL2 ℝ).zero_mem⟩,
    ⟨lp.single 2 0 1, single_mem_finiteSupportL2 0 1⟩, fun h ↦ ?_⟩⟩
  have h0 : (0 : ell2Space) 0 = (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) 0 :=
    congrArg (fun x : ↥(TauCeti.finiteSupportL2 ℝ) ↦ (x : ell2Space) 0) h
  simp only [FunLike.coe_zero, Pi.zero_apply, lp.single_apply, Pi.single_eq_same] at h0
  exact zero_ne_one h0

/-- The real Hilbert sequence space `TopologicalSpace.ell2Space` is nontrivial. -/
theorem nontrivial_ell2Space : Nontrivial ell2Space := by
  obtain ⟨x, y, hxy⟩ := nontrivial_finiteSupportL2
  exact ⟨⟨x.val, y.val, fun h ↦ hxy (Subtype.ext h)⟩⟩

private noncomputable def finTupleToEll2 (N : ℕ) (v : Fin N → ℝ) : ell2Space :=
  ∑ i : Fin N, lp.single 2 (i : ℕ) (v i)

private lemma continuous_finTupleToEll2 (N : ℕ) : Continuous (finTupleToEll2 N) := by
  change Continuous (fun v : Fin N → ℝ ↦
    ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (v i))
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 (i : ℕ)).continuous.comp
    (continuous_apply i)

private lemma finTupleToEll2_apply_lt {N k : ℕ} (hk : k < N) (v : Fin N → ℝ) :
    finTupleToEll2 N v k = v ⟨k, hk⟩ := by
  dsimp only [finTupleToEll2]
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single ⟨k, hk⟩]
  · simp [Pi.single_eq_same]
  · intro j _ hjk
    have hne : k ≠ (j : ℕ) := fun heq ↦ hjk (Fin.ext heq.symm)
    simp [Pi.single_eq_of_ne hne]
  · exact fun habs ↦ (habs (Finset.mem_univ _)).elim

private lemma finTupleToEll2_apply_ge {N k : ℕ} (hk : N ≤ k) (v : Fin N → ℝ) :
    finTupleToEll2 N v k = 0 := by
  dsimp only [finTupleToEll2]
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : k ≠ (i : ℕ) := by omega
  simp [Pi.single_eq_of_ne hne]

private lemma finTupleToEll2_trunc_eq {N : ℕ} {x : ell2Space} (hN : ∀ i : ℕ, N ≤ i → x i = 0) :
    finTupleToEll2 N (fun i : Fin N ↦ x i.val) = x := by
  ext k
  by_cases hk : k < N
  · exact finTupleToEll2_apply_lt hk _
  · rw [finTupleToEll2_apply_ge (not_lt.mp hk), hN k (not_lt.mp hk)]

private lemma finTupleToEll2_mem_finiteSupportL2 (N : ℕ) (v : Fin N → ℝ) :
    finTupleToEll2 N v ∈ TauCeti.finiteSupportL2 ℝ :=
  (TauCeti.finiteSupportL2 ℝ).sum_mem fun i _ ↦ single_mem_finiteSupportL2 (i : ℕ) (v i)

/-- `TauCeti.finiteSupportL2 ℝ` is $\sigma$-compact in `TopologicalSpace.ell2Space`. -/
theorem isSigmaCompact_finiteSupportL2 :
    IsSigmaCompact (TauCeti.finiteSupportL2 ℝ : Set ell2Space) := by
  let box : ℕ × ℕ → Set ell2Space := fun p ↦
    finTupleToEll2 p.1 '' Set.pi univ fun _ : Fin p.1 ↦ Set.Icc (-(p.2 : ℝ)) (p.2 : ℝ)
  have hcomp : ∀ p : ℕ × ℕ, IsCompact (box p) := fun p ↦
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_finTupleToEll2 p.1)
  have heq : (TauCeti.finiteSupportL2 ℝ : Set ell2Space) = ⋃ p : ℕ × ℕ, box p := by
    ext x
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := mem_finiteSupportL2_iff_exists_forall_ge_eq_zero.mp hx
      let M : ℕ := ⌈‖x‖⌉₊
      refine mem_iUnion.mpr ⟨(N, M), fun i : Fin N ↦ x i.val, ?_, finTupleToEll2_trunc_eq hN⟩
      intro i _
      have h1 : ‖x i.val‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x i.val
      rw [Real.norm_eq_abs] at h1
      exact abs_le.mp (h1.trans (Nat.le_ceil ‖x‖))
    · intro hx
      obtain ⟨p, v, -, rfl⟩ := mem_iUnion.mp hx
      exact finTupleToEll2_mem_finiteSupportL2 p.1 v
  rw [heq]
  exact isSigmaCompact_iUnion box fun p ↦ (hcomp p).isSigmaCompact

/-- The closure of `TauCeti.finiteSupportL2 ℝ` in `TopologicalSpace.ell2Space` is `Set.univ`. -/
theorem closure_finiteSupportL2 :
    closure (TauCeti.finiteSupportL2 ℝ : Set ell2Space) = Set.univ :=
  (TauCeti.dense_finiteSupportL2 ℝ).closure_eq

/-- Canonical `SeparableSpace` instance on `TopologicalSpace.ell2Space` delegated to
`lp.separableSpace` from `TauCeti.Analysis.Normed.Lp.Basic`. -/
instance instSeparableSpaceEll2Space : SeparableSpace ell2Space :=
  lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num)

/-- The real Hilbert sequence space `TopologicalSpace.ell2Space` is separable. -/
theorem separableSpace_ell2Space : SeparableSpace ell2Space :=
  instSeparableSpaceEll2Space

/-- Canonical `SeparableSpace` instance on the finitely supported subspace
`↥(TauCeti.finiteSupportL2 ℝ)` of `TopologicalSpace.ell2Space`. -/
instance instSeparableSpaceFiniteSupportL2 : SeparableSpace ↥(TauCeti.finiteSupportL2 ℝ) := by
  have : SecondCountableTopology ell2Space := secondCountable_of_separable_metrizable ell2Space
  have : SecondCountableTopology ↥(TauCeti.finiteSupportL2 ℝ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact inferInstance

/-- `TopologicalSpace.ell2Space` is not finite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_ell2Space : ¬ FiniteDimensional ℝ ell2Space := by
  intro hfin
  exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite

/-- `TauCeti.finiteSupportL2 ℝ` is not finitely generated over $\mathbb{R}$. -/
theorem not_module_finite_finiteSupportL2 :
    ¬ Module.Finite ℝ ↥(TauCeti.finiteSupportL2 ℝ) := by
  intro hfin
  have hli : LinearIndependent ℝ
      (fun n : ℕ ↦ (⟨lp.single 2 n 1, single_mem_finiteSupportL2 n 1⟩ :
        ↥(TauCeti.finiteSupportL2 ℝ))) := by
    have hcomp : ((TauCeti.finiteSupportL2 ℝ).subtype ∘
        fun n : ℕ ↦ (⟨lp.single 2 n 1, single_mem_finiteSupportL2 n 1⟩ :
          ↥(TauCeti.finiteSupportL2 ℝ))) =
        fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := rfl
    exact LinearIndependent.of_comp (TauCeti.finiteSupportL2 ℝ).subtype
      (hcomp ▸ lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2))
  exact Infinite.not_finite hli.finite

/-- `vectorSpan ℝ (TauCeti.finiteSupportL2 ℝ : Set ell2Space)` is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_module_finite_vectorSpan_finiteSupportL2 :
    ¬ Module.Finite ℝ (vectorSpan ℝ (TauCeti.finiteSupportL2 ℝ : Set ell2Space)) := by
  have hspan :
      vectorSpan ℝ (TauCeti.finiteSupportL2 ℝ : Set ell2Space) = TauCeti.finiteSupportL2 ℝ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (TauCeti.finiteSupportL2 ℝ).zero_mem]
    have hvsub : (· -ᵥ (0 : ell2Space)) '' (TauCeti.finiteSupportL2 ℝ : Set ell2Space) =
        (TauCeti.finiteSupportL2 ℝ : Set ell2Space) := by
      simp only [vsub_eq_sub, sub_zero, image_id']
    rw [hvsub, Submodule.span_eq]
  rw [hspan]
  exact not_module_finite_finiteSupportL2

end Ell2ModelSpace

end TopologicalSpace
