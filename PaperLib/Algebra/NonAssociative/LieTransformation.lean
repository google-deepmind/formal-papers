/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Octonion.Basic

/-!
# Lie Transformation Algebras and Nonassociative Inner Derivations

Foundational theory of Schafer's *Lie transformation algebra*
$\mathcal{T}_R(A) \subseteq \mathrm{End}_R(A)$ of a nonassociative (not necessarily unital or
associative) $R$-algebra $A$, the iterated commutator filtration $(T_n)_{n \in \mathbb{N}}$,
Schafer's spanning theorem $\mathcal{T}_R(A) = \bigvee_{n \in \mathbb{N}} T_n$, the nonassociative
inner derivation subalgebra $\mathrm{IDer}_R(A) \subseteq \mathrm{Der}_R(A)$, and the associative
coincidence theorem identifying $\mathrm{IDer}_R(A)$ with classical inner derivations
$a \mapsto a z - z a$. All results in this module hold unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `NonAssocRing.lieBracketSubmodule`: the `R`-submodule `[U, V]` of a Lie algebra `L` spanned by
  brackets `⁅u, v⁆` with `u ∈ U` and `v ∈ V`.
- `NonAssocRing.lieTransformationGen`, `NonAssocRing.lieTransformationBase`: the generating set
  `{L_a} ∪ {R_a}` of left and right multiplication operators and its `R`-linear span `T₀`.
- `NonAssocRing.lieTransformationAlgebra`, `NonAssocRing.lieTransformationLevel`: Schafer's Lie
  transformation algebra `𝒯_R(A)` and its iterated commutator filtration `T_n`.
- `NonAssocRing.innerDerivationSubalgebra`: Schafer's inner derivation Lie subalgebra
  `Der_R(A) ∩ 𝒯_R(A)`.

## Main results

- `NonAssocRing.lieBracketSubmodule_le_jacobi`: generalized Jacobi inclusion
  `[[U, V], W] ≤ [[V, W], U] ⊔ [[W, U], V]` for `R`-submodules of a Lie algebra.
- `NonAssocRing.lieBracketSubmodule_lieTransformationLevel_le`,
  `NonAssocRing.lieTransformationAlgebra_toSubmodule_eq_iSup`: commutator closure
  `[T_m, T_n] ≤ T_{m + n + 1}` and Schafer's spanning theorem `𝒯_R(A) = ⨆ n, T_n`.
- `NonAssocRing.lieTransformationAlgebra_toSubmodule_of_assoc`,
  `NonAssocRing.ad_mem_innerDerivationSubalgebra`,
  `NonAssocRing.mem_innerDerivationSubalgebra_iff_exists_bracket`: associative coincidence
  identifying `𝒯_R(A) = L(A) + R(A)` and `IDer_R(A)` with classical inner derivations.
- `NonAssocRing.witness_lieTransformation_matrix_fin2`,
  `NonAssocRing.witness_lieTransformation_octonion`: concrete associative (`M₂(ℚ)`) and
  nonassociative (`TauCeti.Octonion ℚ`) witnesses showing strict inclusion `T₀ < 𝒯_ℚ(𝕆_ℚ)`.

## References

- R. D. Schafer, *Inner derivations of non-associative algebras*, Bull. Amer. Math. Soc. **55**
  (1949), 769–776, doi:10.1090/s0002-9904-1949-09281-9.
- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Pure and Applied Mathematics,
  Academic Press, New York, 1966.
* M. Elhamdadi, A. Makhlouf, S. Silvestrov, E. Zappala, *The derivation problem for quandle
  algebras*, arXiv:2106.08289 (2021) (source licensed under CC BY 4.0).

## Tags

nonassociative algebra, Lie transformation algebra, inner derivation, Schafer's theorem, octonion
-/

public section

namespace NonAssocRing

/-! ### 1. Lie bracket of submodules and generalized Jacobi -/

section BracketSubmodule

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `R`-submodule `[U, V]` of a Lie algebra `L` spanned by all brackets `⁅u, v⁆` with
`u ∈ U` and `v ∈ V`. -/
def lieBracketSubmodule (U V : Submodule R L) : Submodule R L :=
  Submodule.span R {w : L | ∃ u ∈ U, ∃ v ∈ V, ⁅u, v⁆ = w}

/-- Definitional unfolding of `NonAssocRing.lieBracketSubmodule`. -/
theorem lieBracketSubmodule_def (U V : Submodule R L) :
    lieBracketSubmodule R U V = Submodule.span R {w : L | ∃ u ∈ U, ∃ v ∈ V, ⁅u, v⁆ = w} := by
  rfl

variable {R}

/-- Every Lie bracket `⁅u, v⁆` with `u ∈ U` and `v ∈ V` lies in `lieBracketSubmodule R U V`. -/
theorem mem_lieBracketSubmodule_of_mem {U V : Submodule R L} {u v : L} (hu : u ∈ U)
    (hv : v ∈ V) : ⁅u, v⁆ ∈ lieBracketSubmodule R U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- Universal property of `lieBracketSubmodule R U V`. -/
theorem lieBracketSubmodule_le_iff {U V W : Submodule R L} :
    lieBracketSubmodule R U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ W := by
  rw [lieBracketSubmodule_def, Submodule.span_le]
  constructor
  · intro h u hu v hv
    exact h ⟨u, hu, v, hv, rfl⟩
  · rintro h w ⟨u, hu, v, hv, rfl⟩
    exact h u hu v hv

/-- Symmetry `lieBracketSubmodule R U V = lieBracketSubmodule R V U`. -/
theorem lieBracketSubmodule_comm (U V : Submodule R L) :
    lieBracketSubmodule R U V = lieBracketSubmodule R V U := by
  have hle (A B : Submodule R L) : lieBracketSubmodule R A B ≤ lieBracketSubmodule R B A :=
    lieBracketSubmodule_le_iff.mpr fun _ hx _ hy ↦ by
      rw [← lie_skew]
      exact Submodule.neg_mem _ (mem_lieBracketSubmodule_of_mem hy hx)
  exact le_antisymm (hle U V) (hle V U)

/-- Monotonicity of `lieBracketSubmodule` in both arguments. -/
theorem lieBracketSubmodule_mono {U₁ U₂ V₁ V₂ : Submodule R L} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    lieBracketSubmodule R U₁ V₁ ≤ lieBracketSubmodule R U₂ V₂ :=
  lieBracketSubmodule_le_iff.mpr fun _ hu _ hv ↦
    mem_lieBracketSubmodule_of_mem (hU hu) (hV hv)

/-- The Lie bracket of `⊥` with any submodule on the right is `⊥`. -/
@[simp] theorem lieBracketSubmodule_bot_left (V : Submodule R L) :
    lieBracketSubmodule R (⊥ : Submodule R L) V = ⊥ := by
  rw [eq_bot_iff, lieBracketSubmodule_le_iff]
  intro u hu v _
  rw [Submodule.mem_bot] at hu
  rw [hu, zero_lie]
  exact Submodule.zero_mem _

/-- The Lie bracket of any submodule with `⊥` on the right is `⊥`. -/
@[simp] theorem lieBracketSubmodule_bot_right (U : Submodule R L) :
    lieBracketSubmodule R U (⊥ : Submodule R L) = ⊥ := by
  rw [lieBracketSubmodule_comm, lieBracketSubmodule_bot_left]

/-- Distributivity of `lieBracketSubmodule` over binary suprema in the first argument. -/
theorem lieBracketSubmodule_sup_left (U₁ U₂ V : Submodule R L) :
    lieBracketSubmodule R (U₁ ⊔ U₂) V =
      lieBracketSubmodule R U₁ V ⊔ lieBracketSubmodule R U₂ V := by
  apply le_antisymm
  · rw [lieBracketSubmodule_le_iff]
    intro u hu v hv
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [add_lie]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (mem_lieBracketSubmodule_of_mem hu₁ hv))
      (Submodule.mem_sup_right (mem_lieBracketSubmodule_of_mem hu₂ hv))
  · exact sup_le (lieBracketSubmodule_mono le_sup_left le_rfl)
      (lieBracketSubmodule_mono le_sup_right le_rfl)

/-- Distributivity of `lieBracketSubmodule` over binary suprema in the second argument. -/
theorem lieBracketSubmodule_sup_right (U V₁ V₂ : Submodule R L) :
    lieBracketSubmodule R U (V₁ ⊔ V₂) =
      lieBracketSubmodule R U V₁ ⊔ lieBracketSubmodule R U V₂ := by
  rw [lieBracketSubmodule_comm, lieBracketSubmodule_sup_left,
    lieBracketSubmodule_comm V₁ U, lieBracketSubmodule_comm V₂ U]

private lemma lieBracketSubmodule_span_le {s t : Set L} {W : Submodule R L}
    (h : ∀ a ∈ s, ∀ b ∈ t, ⁅a, b⁆ ∈ W) :
    lieBracketSubmodule R (Submodule.span R s) (Submodule.span R t) ≤ W := by
  rw [lieBracketSubmodule_le_iff]
  intro x hx y hy
  have hleft : ∀ b ∈ t, ⁅x, b⁆ ∈ W := fun b hb ↦ by
    have hle : Submodule.span R s ≤ W.comap (LieAlgebra.ad R L b) :=
      Submodule.span_le.mpr fun a ha ↦ by
        change ⁅b, a⁆ ∈ W
        rw [← lie_skew]
        exact W.neg_mem (h a ha b hb)
    rw [← lie_skew]
    exact W.neg_mem (hle hx)
  have hle : Submodule.span R t ≤ W.comap (LieAlgebra.ad R L x) :=
    Submodule.span_le.mpr fun b hb ↦ hleft b hb
  exact hle hy

private lemma lieBracketSubmodule_iSup_le {ι κ : Type*} {U : ι → Submodule R L}
    {V : κ → Submodule R L} {W : Submodule R L}
    (h : ∀ i j, lieBracketSubmodule R (U i) (V j) ≤ W) :
    lieBracketSubmodule R (⨆ i, U i) (⨆ j, V j) ≤ W := by
  rw [lieBracketSubmodule_le_iff]
  intro x hx y hy
  have hleft : ∀ j, ∀ b ∈ V j, ⁅x, b⁆ ∈ W := fun j b hb ↦ by
    have hle : (⨆ i, U i) ≤ W.comap (LieAlgebra.ad R L b) :=
      iSup_le fun i a ha ↦ by
        change ⁅b, a⁆ ∈ W
        rw [← lie_skew]
        exact W.neg_mem (h i j (mem_lieBracketSubmodule_of_mem ha hb))
    rw [← lie_skew]
    exact W.neg_mem (hle hx)
  have hle : (⨆ j, V j) ≤ W.comap (LieAlgebra.ad R L x) :=
    iSup_le fun j b hb ↦ hleft j b hb
  exact hle hy

/-- **Generalized Jacobi inclusion** for `R`-submodules of a Lie algebra `L`:
`[[U, V], W] ≤ [[V, W], U] ⊔ [[W, U], V]`. -/
theorem lieBracketSubmodule_le_jacobi (U V W : Submodule R L) :
    lieBracketSubmodule R (lieBracketSubmodule R U V) W ≤
      lieBracketSubmodule R (lieBracketSubmodule R V W) U ⊔
        lieBracketSubmodule R (lieBracketSubmodule R W U) V := by
  set T : Submodule R L :=
    lieBracketSubmodule R (lieBracketSubmodule R V W) U ⊔
      lieBracketSubmodule R (lieBracketSubmodule R W U) V
  rw [lieBracketSubmodule_le_iff]
  intro x hx w hw
  have hle : lieBracketSubmodule R U V ≤ T.comap (LieAlgebra.ad R L w) := by
    rw [lieBracketSubmodule_le_iff]
    intro u hu v hv
    change ⁅w, ⁅u, v⁆⁆ ∈ T
    have hjac : ⁅w, ⁅u, v⁆⁆ = ⁅⁅v, w⁆, u⁆ + ⁅⁅w, u⁆, v⁆ := by
      have h := lie_jacobi u v w
      rw [← lie_skew u ⁅v, w⁆, ← lie_skew v ⁅w, u⁆] at h
      exact eq_of_sub_eq_zero (by rw [← h]; abel)
    rw [hjac]
    exact T.add_mem
      (Submodule.mem_sup_left
        (mem_lieBracketSubmodule_of_mem (mem_lieBracketSubmodule_of_mem hv hw) hu))
      (Submodule.mem_sup_right
        (mem_lieBracketSubmodule_of_mem (mem_lieBracketSubmodule_of_mem hw hu) hv))
  rw [← lie_skew]
  exact T.neg_mem (hle hx)

end BracketSubmodule

/-! ### 2. Lie transformation algebra and Schafer's spanning theorem -/

section LieTransformation

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The generating set `{L_a | a : A} ∪ {R_a | a : A} ⊆ Module.End R A` of left and right
multiplication operators of `A`. -/
def lieTransformationGen : Set (Module.End R A) :=
  Set.range (LinearMap.mulLeft R (A := A)) ∪ Set.range (LinearMap.mulRight R (A := A))

/-- Definitional unfolding of `NonAssocRing.lieTransformationGen`. -/
theorem lieTransformationGen_def :
    lieTransformationGen R A =
      Set.range (LinearMap.mulLeft R (A := A)) ∪ Set.range (LinearMap.mulRight R (A := A)) := by
  rfl

/-- Base `R`-submodule `T₀ = L(A) + R(A) ⊆ Module.End R A` generated by left and right
multiplications. -/
def lieTransformationBase : Submodule R (Module.End R A) :=
  Submodule.span R (lieTransformationGen R A)

/-- Definitional unfolding of `NonAssocRing.lieTransformationBase`. -/
theorem lieTransformationBase_def :
    lieTransformationBase R A = Submodule.span R (lieTransformationGen R A) := by
  rfl

variable {R A}

/-- Every left multiplication operator lies in `lieTransformationBase R A`. -/
@[simp] theorem mulLeft_mem_lieTransformationBase (a : A) :
    LinearMap.mulLeft R a ∈ lieTransformationBase R A :=
  Submodule.subset_span (Or.inl ⟨a, rfl⟩)

/-- Every right multiplication operator lies in `lieTransformationBase R A`. -/
@[simp] theorem mulRight_mem_lieTransformationBase (a : A) :
    LinearMap.mulRight R a ∈ lieTransformationBase R A :=
  Submodule.subset_span (Or.inr ⟨a, rfl⟩)

variable (R A)

/-- Schafer's *Lie transformation algebra* `𝒯_R(A) ⊆ Module.End R A`: the smallest Lie
subalgebra of `Module.End R A` containing all left and right multiplications. -/
def lieTransformationAlgebra : LieSubalgebra R (Module.End R A) :=
  LieSubalgebra.lieSpan R (Module.End R A) (lieTransformationGen R A)

/-- Definitional unfolding of `NonAssocRing.lieTransformationAlgebra`. -/
theorem lieTransformationAlgebra_def :
    lieTransformationAlgebra R A =
      LieSubalgebra.lieSpan R (Module.End R A) (lieTransformationGen R A) := by
  rfl

variable {R A}

/-- Every left multiplication operator lies in `lieTransformationAlgebra R A`. -/
@[simp] theorem mulLeft_mem_lieTransformationAlgebra (a : A) :
    LinearMap.mulLeft R a ∈ lieTransformationAlgebra R A :=
  LieSubalgebra.subset_lieSpan (Or.inl ⟨a, rfl⟩)

/-- Every right multiplication operator lies in `lieTransformationAlgebra R A`. -/
@[simp] theorem mulRight_mem_lieTransformationAlgebra (a : A) :
    LinearMap.mulRight R a ∈ lieTransformationAlgebra R A :=
  LieSubalgebra.subset_lieSpan (Or.inr ⟨a, rfl⟩)

/-- `lieTransformationBase R A` is contained in the underlying `R`-submodule of
`lieTransformationAlgebra R A`. -/
theorem lieTransformationBase_le_lieTransformationAlgebra :
    lieTransformationBase R A ≤ (lieTransformationAlgebra R A).toSubmodule :=
  LieSubalgebra.submodule_span_le_lieSpan

variable (R A)

/-- Iterated commutator filtration `(Tₙ)_{n : ℕ}` of `Module.End R A`:
`T₀ = L(A) + R(A)` and `T_{n+1} = [T₀, Tₙ]`. -/
def lieTransformationLevel : ℕ → Submodule R (Module.End R A)
  | 0 => lieTransformationBase R A
  | n + 1 => lieBracketSubmodule R (lieTransformationBase R A) (lieTransformationLevel n)

/-- `lieTransformationLevel R A 0 = lieTransformationBase R A`. -/
@[simp] theorem lieTransformationLevel_zero :
    lieTransformationLevel R A 0 = lieTransformationBase R A := by
  rfl

/-- Recursive step for `lieTransformationLevel R A (n + 1)`. -/
@[simp] theorem lieTransformationLevel_succ (n : ℕ) :
    lieTransformationLevel R A (n + 1) =
      lieBracketSubmodule R (lieTransformationBase R A) (lieTransformationLevel R A n) := by
  rfl

/-- Each iterated commutator level `Tₙ` lies in `lieTransformationAlgebra R A`. -/
theorem lieTransformationLevel_le_lieTransformationAlgebra :
    ∀ n : ℕ, lieTransformationLevel R A n ≤ (lieTransformationAlgebra R A).toSubmodule
  | 0 => lieTransformationBase_le_lieTransformationAlgebra
  | n + 1 => by
    rw [lieTransformationLevel_succ, lieBracketSubmodule_le_iff]
    intro u hu v hv
    exact (lieTransformationAlgebra R A).lie_mem
      (lieTransformationBase_le_lieTransformationAlgebra hu)
      (lieTransformationLevel_le_lieTransformationAlgebra n hv)

/-- Commutator stability of Schafer's iterated commutator levels:
`[Tₘ, Tₙ] ≤ T_{m + n + 1}` for all `m, n : ℕ`. -/
theorem lieBracketSubmodule_lieTransformationLevel_le :
    ∀ m n : ℕ,
      lieBracketSubmodule R (lieTransformationLevel R A m) (lieTransformationLevel R A n) ≤
        lieTransformationLevel R A (m + n + 1)
  | 0, n => by
    rw [Nat.zero_add, lieTransformationLevel_zero, lieTransformationLevel_succ]
  | m + 1, n => by
    rw [lieTransformationLevel_succ]
    refine (lieBracketSubmodule_le_jacobi (lieTransformationBase R A)
      (lieTransformationLevel R A m) (lieTransformationLevel R A n)).trans (sup_le ?_ ?_)
    · have hmn :
          lieBracketSubmodule R (lieTransformationLevel R A m) (lieTransformationLevel R A n) ≤
            lieTransformationLevel R A (m + n + 1) :=
        lieBracketSubmodule_lieTransformationLevel_le m n
      rw [lieBracketSubmodule_comm _ (lieTransformationBase R A)]
      refine (lieBracketSubmodule_mono le_rfl hmn).trans ?_
      rw [← lieTransformationLevel_succ, show m + 1 + n + 1 = m + n + 1 + 1 by omega]
    · rw [lieBracketSubmodule_comm (lieTransformationLevel R A n) (lieTransformationBase R A),
        ← lieTransformationLevel_succ, lieBracketSubmodule_comm _ (lieTransformationLevel R A m)]
      have hm := lieBracketSubmodule_lieTransformationLevel_le m (n + 1)
      simpa only [show m + (n + 1) + 1 = m + 1 + n + 1 by omega] using hm

/-- **Schafer's spanning theorem**: the underlying `R`-submodule of `lieTransformationAlgebra R A`
coincides with the supremum `⨆ n : ℕ, lieTransformationLevel R A n` of all iterated commutator
levels. -/
theorem lieTransformationAlgebra_toSubmodule_eq_iSup :
    (lieTransformationAlgebra R A).toSubmodule = ⨆ n : ℕ, lieTransformationLevel R A n := by
  apply le_antisymm
  · let S : Submodule R (Module.End R A) := ⨆ n : ℕ, lieTransformationLevel R A n
    have hS_lie : lieBracketSubmodule R S S ≤ S :=
      lieBracketSubmodule_iSup_le fun m n ↦
        (lieBracketSubmodule_lieTransformationLevel_le R A m n).trans
          (le_iSup (lieTransformationLevel R A) (m + n + 1))
    let K : LieSubalgebra R (Module.End R A) :=
      { S with
        lie_mem' := fun {x y} hx hy ↦ lieBracketSubmodule_le_iff.mp hS_lie x hx y hy }
    have hK : lieTransformationAlgebra R A ≤ K := by
      rw [lieTransformationAlgebra_def, LieSubalgebra.lieSpan_le]
      intro T hT
      exact le_iSup (lieTransformationLevel R A) 0 (Submodule.subset_span hT)
    exact hK
  · exact iSup_le (lieTransformationLevel_le_lieTransformationAlgebra R A)

end LieTransformation

/-! ### 3. Nonassociative inner derivations -/

section InnerDerivations

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- **Schafer's inner derivation subalgebra** `IDer_R(A) ⊆ Der_R(A)`: derivations of a
nonassociative `R`-algebra `A` whose underlying endomorphism lies in the Lie transformation
algebra `lieTransformationAlgebra R A`. -/
def innerDerivationSubalgebra : LieSubalgebra R (TauCeti.derivationLieAlgebra R A) :=
  (lieTransformationAlgebra R A).comap (TauCeti.derivationLieAlgebra R A).incl

/-- Definitional unfolding of `NonAssocRing.innerDerivationSubalgebra`. -/
theorem innerDerivationSubalgebra_def :
    innerDerivationSubalgebra R A =
      (lieTransformationAlgebra R A).comap (TauCeti.derivationLieAlgebra R A).incl := by
  rfl

variable {R A}

/-- Membership characterization for `NonAssocRing.innerDerivationSubalgebra`: a derivation `D` is
inner in Schafer's sense iff `(D : Module.End R A) ∈ lieTransformationAlgebra R A`. -/
@[simp] theorem mem_innerDerivationSubalgebra_iff {D : TauCeti.derivationLieAlgebra R A} :
    D ∈ innerDerivationSubalgebra R A ↔
      (D : Module.End R A) ∈ lieTransformationAlgebra R A := Iff.rfl

end InnerDerivations

/-! ### 4. Associative coincidence -/

section AssociativeCoincidence

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lie_mulLeft_mulLeft {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] (a b : A) :
    ⁅LinearMap.mulLeft R a, LinearMap.mulLeft R b⁆ =
      LinearMap.mulLeft R (a * b - b * a) := by
  ext x
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, sub_mul, mul_assoc]

private lemma lie_mulRight_mulRight {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] (a b : A) :
    ⁅LinearMap.mulRight R a, LinearMap.mulRight R b⁆ =
      LinearMap.mulRight R (b * a - a * b) := by
  ext x
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.mulRight_apply, mul_sub, mul_assoc]

private lemma lie_mulLeft_mulRight {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (a b : A) :
    ⁅LinearMap.mulLeft R a, LinearMap.mulRight R b⁆ = 0 := by
  ext x
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.zero_apply, mul_assoc, sub_self]

/-- **Associative coincidence (Lie transformation algebra)**: when `A` is associative (not
necessarily unital), `lieTransformationAlgebra R A` has underlying `R`-submodule equal to
`lieTransformationBase R A = L(A) + R(A)`. -/
theorem lieTransformationAlgebra_toSubmodule_of_assoc (R A : Type*) [CommRing R] [NonUnitalRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (lieTransformationAlgebra R A).toSubmodule = lieTransformationBase R A := by
  apply le_antisymm
  · have hbase_lie :
        lieBracketSubmodule R (lieTransformationBase R A) (lieTransformationBase R A) ≤
          lieTransformationBase R A := by
      rw [lieTransformationBase_def]
      refine lieBracketSubmodule_span_le ?_
      rintro a (⟨x, rfl⟩ | ⟨x, rfl⟩) b (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · rw [lie_mulLeft_mulLeft]
        exact mulLeft_mem_lieTransformationBase _
      · rw [lie_mulLeft_mulRight]
        exact Submodule.zero_mem _
      · rw [← lie_skew, lie_mulLeft_mulRight, neg_zero]
        exact Submodule.zero_mem _
      · rw [lie_mulRight_mulRight]
        exact mulRight_mem_lieTransformationBase _
    let K : LieSubalgebra R (Module.End R A) :=
      { lieTransformationBase R A with
        lie_mem' := fun {f g} hf hg ↦ lieBracketSubmodule_le_iff.mp hbase_lie f hf g hg }
    have hK : lieTransformationAlgebra R A ≤ K := by
      rw [lieTransformationAlgebra_def, LieSubalgebra.lieSpan_le]
      intro T hT
      exact Submodule.subset_span hT
    exact hK
  · exact lieTransformationBase_le_lieTransformationAlgebra

private lemma eq_mulLeft_add_mulRight_of_mem_lieTransformationBase {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {T : Module.End R A} (hT : T ∈ lieTransformationBase R A) :
    ∃ u v : A, T = LinearMap.mulLeft R u + LinearMap.mulRight R v := by
  rw [lieTransformationBase_def] at hT
  induction hT using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨a, 0, by ext x; simp⟩
    · exact ⟨0, b, by ext x; simp⟩
  | zero => exact ⟨0, 0, by ext x; simp⟩
  | add T₁ T₂ _ _ h₁ h₂ =>
    obtain ⟨u₁, v₁, rfl⟩ := h₁
    obtain ⟨u₂, v₂, rfl⟩ := h₂
    exact ⟨u₁ + u₂, v₁ + v₂, by ext x; simp [add_mul, mul_add]; abel⟩
  | smul r T₁ _ h₁ =>
    obtain ⟨u₁, v₁, rfl⟩ := h₁
    refine ⟨r • u₁, r • v₁, ?_⟩
    ext x
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_mul_assoc, mul_smul_comm, smul_add]

/-- For a unital associative `R`-algebra `A`, every classical inner derivation
`TauCeti.innerDerivation R z` belongs to `innerDerivationSubalgebra R A`. -/
theorem ad_mem_innerDerivationSubalgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (z : A) : TauCeti.innerDerivation R z ∈ innerDerivationSubalgebra R A := by
  rw [mem_innerDerivationSubalgebra_iff, TauCeti.coe_innerDerivation]
  have had : LieAlgebra.ad R A z = LinearMap.mulLeft R z - LinearMap.mulRight R z := by
    ext x
    simp [LieAlgebra.ad_apply, Ring.lie_def]
  rw [had]
  exact (lieTransformationAlgebra R A).sub_mem
    (mulLeft_mem_lieTransformationAlgebra z)
    (mulRight_mem_lieTransformationAlgebra z)

/-- **Associative coincidence (inner derivations)**: for any unital associative `R`-algebra `A`,
a derivation `D : TauCeti.derivationLieAlgebra R A` lies in `innerDerivationSubalgebra R A` if and
only if there exists `z : A` such that `(D : Module.End R A) a = a * z - z * a` for all
`a : A`. -/
theorem mem_innerDerivationSubalgebra_iff_exists_bracket {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {D : TauCeti.derivationLieAlgebra R A} :
    D ∈ innerDerivationSubalgebra R A ↔
      ∃ z : A, ∀ a : A, (D : Module.End R A) a = a * z - z * a := by
  constructor
  · intro hD
    rw [mem_innerDerivationSubalgebra_iff, ← LieSubalgebra.mem_toSubmodule,
      lieTransformationAlgebra_toSubmodule_of_assoc] at hD
    obtain ⟨u, v, huv⟩ := eq_mulLeft_add_mulRight_of_mem_lieTransformationBase hD
    have hD1 : (D : Module.End R A) 1 = 0 := TauCeti.derivationLieAlgebra.apply_one_eq_zero D
    have hsum : u + v = 0 := by
      have h := LinearMap.congr_fun huv 1
      simpa [hD1] using h.symm
    have hu : u = -v := eq_neg_of_add_eq_zero_left hsum
    refine ⟨v, fun a ↦ ?_⟩
    have h := LinearMap.congr_fun huv a
    rw [h, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hu, neg_mul,
      add_comm, sub_eq_add_neg]
  · rintro ⟨z, hz⟩
    have hEq : D = -TauCeti.innerDerivation R z := by
      ext a
      rw [hz a, NegMemClass.coe_neg, LinearMap.neg_apply, TauCeti.coe_innerDerivation,
        LieAlgebra.ad_apply, Ring.lie_def, neg_sub]
    rw [hEq]
    exact (innerDerivationSubalgebra R A).neg_mem (ad_mem_innerDerivationSubalgebra z)

end AssociativeCoincidence

/-! ### 5. Concrete associative and nonassociative witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Associative witness**: on `Matrix (Fin 2) (Fin 2) ℚ`, the matrix unit commutator
`TauCeti.innerDerivation ℚ !![0, 1; 0, 0]` is a nonzero element of
`innerDerivationSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)`. -/
theorem witness_lieTransformation_matrix_fin2 :
    let E₀₁ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    TauCeti.innerDerivation ℚ E₀₁ ∈
        innerDerivationSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      TauCeti.innerDerivation ℚ E₀₁ ≠ 0 := by
  intro E₀₁
  refine ⟨ad_mem_innerDerivationSubalgebra E₀₁, fun hzero ↦ ?_⟩
  let E₁₀ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
  have hev := congrArg (fun D : TauCeti.derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) ↦
    ((D : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) E₁₀) 0 0) hzero
  simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
    ZeroMemClass.coe_zero, LinearMap.zero_apply, Matrix.zero_apply, Matrix.sub_apply] at hev
  have h00 : (E₀₁ * E₁₀) 0 0 - (E₁₀ * E₀₁) 0 0 = (1 : ℚ) := by
    simp [E₀₁, E₁₀]
  rw [h00] at hev
  exact one_ne_zero hev

/-- **Nonassociative witness**: on the rational split octonions `TauCeti.Octonion ℚ`, the
Lie transformation algebra strictly exceeds `lieTransformationBase ℚ (TauCeti.Octonion ℚ)`,
because `[L_x, R_y] ∈ T₁ \ T₀` for `x = ⟨0, 0, ![1, 0, 0], 0⟩` and `y = ⟨0, 0, ![0, 1, 0], 0⟩`. -/
theorem witness_lieTransformation_octonion :
    let x : TauCeti.Octonion ℚ := ⟨0, 0, ![1, 0, 0], 0⟩
    let y : TauCeti.Octonion ℚ := ⟨0, 0, ![0, 1, 0], 0⟩
    let C : Module.End ℚ (TauCeti.Octonion ℚ) :=
      ⁅LinearMap.mulLeft ℚ x, LinearMap.mulRight ℚ y⁆
    C ∈ lieTransformationLevel ℚ (TauCeti.Octonion ℚ) 1 ∧
      C ∉ lieTransformationBase ℚ (TauCeti.Octonion ℚ) ∧
      lieTransformationBase ℚ (TauCeti.Octonion ℚ) <
        (lieTransformationAlgebra ℚ (TauCeti.Octonion ℚ)).toSubmodule := by
  intro x y C
  -- Step 1: `C = [L_x, R_y]` lies in `T₁ = [T₀, T₀]`.
  have hC1 : C ∈ lieTransformationLevel ℚ (TauCeti.Octonion ℚ) 1 := by
    rw [lieTransformationLevel_succ, lieTransformationLevel_zero]
    exact mem_lieBracketSubmodule_of_mem (mulLeft_mem_lieTransformationBase x)
      (mulRight_mem_lieTransformationBase y)
  -- Step 2: Show `C ∉ T₀` by evaluating a putative representation `L_u + R_v` at `1`, `e₀`, `w₀`.
  have hnot : C ∉ lieTransformationBase ℚ (TauCeti.Octonion ℚ) := by
    intro hmem
    obtain ⟨u, v, huv⟩ := eq_mulLeft_add_mulRight_of_mem_lieTransformationBase hmem
    have h1 : u + v = 0 := by
      have hc := LinearMap.congr_fun huv (1 : TauCeti.Octonion ℚ)
      simpa [C, Ring.lie_def] using hc.symm
    have hv : v = -u := eq_neg_of_add_eq_zero_right h1
    subst hv
    let e₀ : TauCeti.Octonion ℚ := ⟨1, 0, 0, 0⟩
    have he0w2 : (C e₀).w 2 = (1 : ℚ) := by
      change (x * (e₀ * y) - (x * e₀) * y).w 2 = 1
      simp [x, y, e₀, crossProduct]
    have hue0w2 : u.w 2 = (1 : ℚ) := by
      have h := congrArg (fun q : TauCeti.Octonion ℚ ↦ q.w 2) (LinearMap.congr_fun huv e₀)
      have h' : u.w 2 = (C e₀).w 2 := by
        simpa [e₀] using h.symm
      rw [h', he0w2]
    let w₀ : TauCeti.Octonion ℚ := ⟨0, 0, 0, ![1, 0, 0]⟩
    have hCw0 : (C w₀).v 1 = (-1 : ℚ) := by
      change (x * (w₀ * y) - (x * w₀) * y).v 1 = -1
      simp [x, y, w₀, dotProduct, Fin.sum_univ_three]
    have huw0 : (u * w₀ + w₀ * (-u)).v 1 = -2 * u.w 2 := by
      simp [w₀, crossProduct]
      ring
    have hcontr := congrArg (fun q : TauCeti.Octonion ℚ ↦ q.v 1) (LinearMap.congr_fun huv w₀)
    have heq : (u * w₀ + w₀ * (-u)).v 1 = (C w₀).v 1 := by
      simpa using hcontr.symm
    rw [huw0, hue0w2, hCw0] at heq
    norm_num at heq
  -- Step 3: Conclude strict inclusion `T₀ < 𝒯_ℚ(𝕆_ℚ)`.
  refine ⟨hC1, hnot, lt_of_le_of_ne lieTransformationBase_le_lieTransformationAlgebra ?_⟩
  intro heq
  have hmem : C ∈ (lieTransformationAlgebra ℚ (TauCeti.Octonion ℚ)).toSubmodule :=
    lieTransformationLevel_le_lieTransformationAlgebra ℚ (TauCeti.Octonion ℚ) 1 hC1
  rw [← heq] at hmem
  exact hnot hmem

end Witnesses

end NonAssocRing
