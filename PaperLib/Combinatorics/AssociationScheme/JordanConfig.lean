module

public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import PaperLib.Combinatorics.AssociationScheme.ThinCoherentConfig
public import Mathlib.Algebra.Symmetrized

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coherent Jordan Algebras, Jordan Configurations, and Jordan Schemes

Foundational theory of coherent Jordan algebras (`CoherentJordanAlgebra X F`), relational Jordan
configurations and Jordan schemes (`IsRelJordanConfig`, `IsRelJordanScheme`,
`IsThinRelJordanScheme`), Jordan intersection numbers $p_{\{s, r\}}^t$, coherent J-closure
(`jordanClosure`, `relJordanClosure`), comparison $J(\mathcal{S}) \le \mathrm{WL}(\mathcal{S})$
with coherent closure over $\mathbb{C}$, indexed matrix Jordan configurations/schemes
(`IsJordanConfig`, `IsJordanScheme`), and concrete non-degenerate symmetric, non-regular thin,
and non-Jordan separating witnesses.

## Main declarations

* `AssociationScheme.jordanMul`, `AssociationScheme.two_smul_jordanMul`,
  `AssociationScheme.mul_mul_self_eq_jordanMul`, `AssociationScheme.symAlg_mul_eq_sym_jordanMul`:
  matrix Jordan product $A \star B = \frac{1}{2}(AB + BA)$ over any field with $2 \ne 0$, and
  correspondence with Mathlib's `SymAlg`.
* `AssociationScheme.CoherentJordanAlgebra`, `AssociationScheme.jordanClosure`,
  `AssociationScheme.CoherentAlgebra.toCoherentJordanAlgebra`,
  `AssociationScheme.jordanClosure_le_coherentClosure`,
  `AssociationScheme.CoherentJordanAlgebra.map`, `AssociationScheme.CoherentJordanAlgebra.conjPerm`:
  coherent Jordan algebras, bounded order and complete meet structure, J-closure, containment in
  the Weisfeiler--Leman coherent closure, and bijection/permutation transport.
* `AssociationScheme.jordanInterCount`, `AssociationScheme.jordanIntersectionNumber`,
  `AssociationScheme.IsRelJordanConfig`, `AssociationScheme.IsRelJordanScheme`,
  `AssociationScheme.IsThinRelJordanScheme`, `AssociationScheme.coherentJordanAlgebra`,
  `AssociationScheme.isRelJordanConfig_iff_jordanMul_mem_of_charZero`,
  `AssociationScheme.isRelJordanConfig_iff_jordanMul_mem_of_isThin`,
  `AssociationScheme.coherentJordanEquiv`, `AssociationScheme.relJordanClosure`,
  `AssociationScheme.RelRainbowIso.isRelJordanConfig_iff`,
  `AssociationScheme.RelRainbowIso.isRelJordanScheme_iff`,
  `AssociationScheme.IsJordanConfig`, `AssociationScheme.IsJordanScheme`,
  `AssociationScheme.IsThinJordanScheme`: relational and matrix Jordan configurations/schemes and
  equivalences across characteristic $0$ and thin characteristic $\ne 2$.
* `AssociationScheme.isRelJordanScheme_trivialRelRainbow`,
  `AssociationScheme.isRelJordanConfig_discreteRelRainbow`,
  `AssociationScheme.isThinRelJordanScheme_directedThreeCycleRainbow`,
  `AssociationScheme.finTwoNonregularRainbow`,
  `AssociationScheme.isThinRelJordanScheme_finTwoNonregularRainbow`,
  `AssociationScheme.not_isRegularRelRainbow_finTwoNonregularRainbow`,
  `AssociationScheme.exists_relRainbow_not_isRelJordanConfig`: concrete finite witnesses.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
namespace AssociationScheme

/-! ### Section 1: The Matrix Jordan Product -/

section JordanMulDefs
universe u v w
variable {X : Type u} {Y : Type w} {F : Type v}

/-- The matrix Jordan product $A \star B = \frac{1}{2}(AB + BA)$ over a field `F` (intended
for $\mathrm{char}(F) \ne 2$). -/
@[expose] def jordanMul [Fintype X] [Field F]
    (A B : Matrix X X F) : Matrix X X F :=
  (2 : F)⁻¹ • (A * B + B * A)

section JordanMulAPI
variable [Fintype X] [Field F]

lemma jordanMul_def (A B : Matrix X X F) : jordanMul A B = (2 : F)⁻¹ • (A * B + B * A) := rfl

lemma two_smul_jordanMul [NeZero (2 : F)] (A B : Matrix X X F) :
    (2 : F) • jordanMul A B = A * B + B * A := by
  rw [jordanMul_def, smul_smul, mul_inv_cancel₀ (NeZero.ne (2 : F)), one_smul]

lemma jordanMul_comm (A B : Matrix X X F) : jordanMul A B = jordanMul B A := by
  rw [jordanMul_def, jordanMul_def, add_comm]

@[simp] lemma jordanMul_zero (A : Matrix X X F) : jordanMul A 0 = 0 := by
  simp [jordanMul_def]

@[simp] lemma zero_jordanMul (A : Matrix X X F) : jordanMul 0 A = 0 := by
  simp [jordanMul_def]

@[simp] lemma jordanMul_one [DecidableEq X] [NeZero (2 : F)] (A : Matrix X X F) :
    jordanMul A 1 = A := by
  rw [jordanMul_def, mul_one, one_mul, ← two_smul F A, smul_smul,
    inv_mul_cancel₀ (NeZero.ne (2 : F)), one_smul]

@[simp] lemma one_jordanMul [DecidableEq X] [NeZero (2 : F)] (A : Matrix X X F) :
    jordanMul 1 A = A := by
  rw [jordanMul_comm, jordanMul_one]

lemma add_jordanMul (A B C : Matrix X X F) :
    jordanMul (A + B) C = jordanMul A C + jordanMul B C := by
  simp only [jordanMul_def, add_mul, mul_add, ← smul_add]; congr 1; abel

lemma jordanMul_add (A B C : Matrix X X F) :
    jordanMul A (B + C) = jordanMul A B + jordanMul A C := by
  rw [jordanMul_comm, add_jordanMul, jordanMul_comm B A, jordanMul_comm C A]

lemma smul_jordanMul (c : F) (A B : Matrix X X F) :
    jordanMul (c • A) B = c • jordanMul A B := by
  simp only [jordanMul_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm c (2 : F)⁻¹]

lemma jordanMul_smul (c : F) (A B : Matrix X X F) :
    jordanMul A (c • B) = c • jordanMul A B := by
  rw [jordanMul_comm, smul_jordanMul, jordanMul_comm]

lemma sub_jordanMul (A B C : Matrix X X F) :
    jordanMul (A - B) C = jordanMul A C - jordanMul B C := by
  simp only [jordanMul_def, sub_mul, mul_sub, ← smul_sub]
  congr 1; abel

lemma jordanMul_sub (A B C : Matrix X X F) :
    jordanMul A (B - C) = jordanMul A B - jordanMul A C := by
  rw [jordanMul_comm, sub_jordanMul, jordanMul_comm B A, jordanMul_comm C A]

@[simp] lemma jordanMul_self [NeZero (2 : F)] (A : Matrix X X F) : jordanMul A A = A * A := by
  rw [jordanMul_def, ← two_smul F (A * A), smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : F)), one_smul]

lemma jordanMul_transpose (A B : Matrix X X F) : (jordanMul A B)ᵀ = jordanMul Aᵀ Bᵀ := by
  simp only [jordanMul_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul]
  rw [add_comm]

lemma jordanMul_reindex [Fintype Y] (f : X ≃ Y) (A B : Matrix X X F) :
    Matrix.reindex f f (jordanMul A B) =
      jordanMul (Matrix.reindex f f A) (Matrix.reindex f f B) := by
  let e := Matrix.reindexRingEquiv F f
  let l := Matrix.reindexLinearEquiv F F f f
  have h1 : Matrix.reindex f f (A * B) = Matrix.reindex f f A * Matrix.reindex f f B :=
    e.map_mul A B
  have h2 : Matrix.reindex f f (B * A) = Matrix.reindex f f B * Matrix.reindex f f A :=
    e.map_mul B A
  have hadd : Matrix.reindex f f (A * B + B * A) =
      Matrix.reindex f f (A * B) + Matrix.reindex f f (B * A) := l.map_add (A * B) (B * A)
  have hsmul : Matrix.reindex f f ((2 : F)⁻¹ • (A * B + B * A)) =
      (2 : F)⁻¹ • Matrix.reindex f f (A * B + B * A) := l.map_smul (2 : F)⁻¹ (A * B + B * A)
  rw [jordanMul_def, jordanMul_def, hsmul, hadd, h1, h2]

/-- The triple product `A * B * A` expressed in terms of `jordanMul`:
$ABA = 2 A \star (B \star A) - (A \star A) \star B$. -/
theorem mul_mul_self_eq_jordanMul [NeZero (2 : F)] (A B : Matrix X X F) :
    A * B * A = (2 : F) • jordanMul A (jordanMul B A) - jordanMul (jordanMul A A) B := by
  have h1 : (2 : F) • jordanMul A (jordanMul B A) =
      (2 : F)⁻¹ • (A * (B * A + A * B) + (B * A + A * B) * A) := by
    rw [two_smul_jordanMul, jordanMul_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  have h2 : jordanMul (jordanMul A A) B = (2 : F)⁻¹ • ((A * A) * B + B * (A * A)) := by
    rw [jordanMul_self, jordanMul_def]
  rw [h1, h2, ← smul_sub]
  have hdiff : (A * (B * A + A * B) + (B * A + A * B) * A) - ((A * A) * B + B * (A * A)) =
      (2 : F) • (A * B * A) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, two_smul]
    abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : F)), one_smul]

/-- Correspondence between `jordanMul` and multiplication in Mathlib's symmetrized algebra
`(Matrix X X F)ˢʸᵐ`. -/
theorem symAlg_mul_eq_sym_jordanMul [DecidableEq X] [NeZero (2 : F)] (A B : Matrix X X F) :
    let _ : Invertible (2 : Matrix X X F) :=
      { invOf := (2 : F)⁻¹ • (1 : Matrix X X F)
        invOf_mul_self := by
          rw [show (2 : Matrix X X F) = (2 : F) • 1 from by rw [two_smul, one_add_one_eq_two],
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
            inv_mul_cancel₀ (NeZero.ne (2 : F)), one_smul]
        mul_invOf_self := by
          rw [show (2 : Matrix X X F) = (2 : F) • 1 from by rw [two_smul, one_add_one_eq_two],
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one,
            mul_inv_cancel₀ (NeZero.ne (2 : F)), one_smul] }
    SymAlg.unsym (SymAlg.sym A * SymAlg.sym B) = jordanMul A B := by
  intro _
  rw [SymAlg.sym_mul_sym, SymAlg.unsym_sym, jordanMul_def]
  change ((2 : F)⁻¹ • (1 : Matrix X X F)) * (A * B + B * A) = (2 : F)⁻¹ • (A * B + B * A)
  rw [Matrix.smul_mul, one_mul]

end JordanMulAPI
end JordanMulDefs

/-! ### Section 2: Coherent Jordan Algebras and Coherent J-Closure -/

section CoherentJordanAlgebraDefs
universe u v

/-- A *coherent Jordan algebra* on $X$ over a field $F$ ($\mathrm{char}(F) \ne 2$) is a rainbow
algebra closed under the Jordan matrix product $M \star N = \frac{1}{2}(MN + NM)$. -/
@[ext]
structure CoherentJordanAlgebra (X F : Type*) [Fintype X] [DecidableEq X] [Field F]
    [NeZero (2 : F)] extends RainbowAlgebra X F where
  /-- Closure under the Jordan matrix product. -/
  jordanMul_mem' : ∀ M ∈ toSubmodule, ∀ N ∈ toSubmodule, jordanMul M N ∈ toSubmodule

namespace CoherentJordanAlgebra
variable {X : Type u} {F : Type v} [Fintype X] [DecidableEq X] [Field F] [NeZero (2 : F)]
variable {A A₁ A₂ : CoherentJordanAlgebra X F} {M N : Matrix X X F}

instance : SetLike (CoherentJordanAlgebra X F) (Matrix X X F) where
  coe A := (A.toSubmodule : Set (Matrix X X F))
  coe_injective _ _ h := CoherentJordanAlgebra.ext (SetLike.coe_injective h)

@[simp, grind =] lemma mem_toRainbowAlgebra : M ∈ A.toRainbowAlgebra ↔ M ∈ A := Iff.rfl

lemma mem_toSubmodule : M ∈ A.toSubmodule ↔ M ∈ A := Iff.rfl

lemma one_mem (A : CoherentJordanAlgebra X F) : (1 : Matrix X X F) ∈ A := A.one_mem'

lemma zero_mem (A : CoherentJordanAlgebra X F) : (0 : Matrix X X F) ∈ A := A.toSubmodule.zero_mem

lemma add_mem (hM : M ∈ A) (hN : N ∈ A) : M + N ∈ A := A.toSubmodule.add_mem hM hN

lemma sub_mem (hM : M ∈ A) (hN : N ∈ A) : M - N ∈ A := A.toSubmodule.sub_mem hM hN

lemma smul_mem (c : F) (hM : M ∈ A) : c • M ∈ A := A.toSubmodule.smul_mem c hM

lemma allOnes_mem (A : CoherentJordanAlgebra X F) : allOnes X F ∈ A := A.allOnes_mem'

lemma transpose_mem (hM : M ∈ A) : Mᵀ ∈ A := A.transpose_mem' M hM

lemma hadamard_mem (hM : M ∈ A) (hN : N ∈ A) : Matrix.hadamard M N ∈ A :=
  A.hadamard_mem' M hM N hN

lemma jordanMul_mem (hM : M ∈ A) (hN : N ∈ A) : jordanMul M N ∈ A := A.jordanMul_mem' M hM N hN

lemma mul_self_mem (hM : M ∈ A) : M * M ∈ A := by
  simpa only [jordanMul_self] using jordanMul_mem hM hM

lemma mul_mul_self_mem (hM : M ∈ A) (hN : N ∈ A) : M * N * M ∈ A := by
  rw [mul_mul_self_eq_jordanMul]
  exact sub_mem (smul_mem 2 (jordanMul_mem hM (jordanMul_mem hN hM)))
    (jordanMul_mem (jordanMul_mem hM hM) hN)

instance : PartialOrder (CoherentJordanAlgebra X F) :=
  PartialOrder.lift toRainbowAlgebra fun _ _ h ↦
    CoherentJordanAlgebra.ext (congrArg RainbowAlgebra.toSubmodule h)

lemma le_iff : A₁ ≤ A₂ ↔ ∀ M ∈ A₁, M ∈ A₂ := Iff.rfl

instance instTop : Top (CoherentJordanAlgebra X F) where
  top := { toRainbowAlgebra := ⊤, jordanMul_mem' := fun _ _ _ _ ↦ trivial }

@[simp] lemma mem_top (M : Matrix X X F) : M ∈ (⊤ : CoherentJordanAlgebra X F) := trivial

noncomputable instance instBot : Bot (CoherentJordanAlgebra X F) where
  bot :=
    { toRainbowAlgebra := ⊥
      jordanMul_mem' := fun M hM N hN ↦ by
        change M ∈ (⊥ : RainbowAlgebra X F).toSubmodule at hM
        change N ∈ (⊥ : RainbowAlgebra X F).toSubmodule at hN
        rw [bot_eq_span_one_allOnes] at hM hN ⊢
        refine Submodule.span_induction (p := fun M _ ↦ jordanMul M N ∈ _) ?_
          (by rw [zero_jordanMul]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [add_jordanMul]; exact Submodule.add_mem _ h₁ h₂)
          (fun c _ _ h₀ ↦ by rw [smul_jordanMul]; exact Submodule.smul_mem _ c h₀) hM
        rintro _ (rfl | rfl)
        · rw [one_jordanMul]; exact hN
        · refine Submodule.span_induction (p := fun N _ ↦ jordanMul (allOnes X F) N ∈ _) ?_
            (by rw [jordanMul_zero]; exact Submodule.zero_mem _)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [jordanMul_add]; exact Submodule.add_mem _ h₁ h₂)
            (fun c _ _ h₀ ↦ by rw [jordanMul_smul]; exact Submodule.smul_mem _ c h₀) hN
          rintro _ (rfl | rfl)
          · rw [jordanMul_one]; exact Submodule.subset_span (by simp)
          · rw [jordanMul_self, show allOnes X F * allOnes X F =
                (Fintype.card X : F) • allOnes X F from by
              ext x y; simp [Matrix.mul_apply, Finset.sum_const]]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)) }

/-- Bounded-order structure on `CoherentJordanAlgebra X F`. -/
noncomputable instance instBoundedOrder : BoundedOrder (CoherentJordanAlgebra X F) where
  bot_le A M hM := by
    change M ∈ (⊥ : RainbowAlgebra X F).toSubmodule at hM
    exact (bot_le : (⊥ : RainbowAlgebra X F) ≤ A.toRainbowAlgebra) hM
  le_top _ _ _ := trivial

/-- Complete meet-semilattice (`InfSet`) structure on `CoherentJordanAlgebra X F`. -/
instance instInfSet : InfSet (CoherentJordanAlgebra X F) where
  sInf S :=
    { toRainbowAlgebra := sInf (toRainbowAlgebra '' S)
      jordanMul_mem' := fun _ hM _ hN ↦ by
        change _ ∈ sInf (toRainbowAlgebra '' S) at hM hN ⊢
        rw [RainbowAlgebra.mem_sInf] at hM hN ⊢
        rintro _ ⟨A, hA, rfl⟩
        exact A.jordanMul_mem (hM A.toRainbowAlgebra ⟨A, hA, rfl⟩)
          (hN A.toRainbowAlgebra ⟨A, hA, rfl⟩) }

@[simp] lemma mem_sInf {S : Set (CoherentJordanAlgebra X F)} :
    M ∈ sInf S ↔ ∀ A ∈ S, M ∈ A := by
  change M ∈ sInf (toRainbowAlgebra '' S) ↔ _
  simp [RainbowAlgebra.mem_sInf]

end CoherentJordanAlgebra

section ClosureAndComplex
variable {X : Type u} [Fintype X] [DecidableEq X]

/-- Coherent J-closure $J(\mathcal{S})$ of a matrix set
$\mathcal{S} \subseteq \mathrm{Mat}_{X \times X}(F)$: the smallest coherent Jordan algebra
containing $\mathcal{S}$. -/
def jordanClosure (F : Type v) [Field F] [NeZero (2 : F)]
    (S : Set (Matrix X X F)) : CoherentJordanAlgebra X F :=
  sInf {A : CoherentJordanAlgebra X F | S ⊆ (A : Set (Matrix X X F))}

lemma jordanClosure_def (F : Type v) [Field F] [NeZero (2 : F)]
    (S : Set (Matrix X X F)) :
    jordanClosure F S = sInf {A : CoherentJordanAlgebra X F | S ⊆ (A : Set (Matrix X X F))} := by
  rfl

/-- Every set of matrices is contained in its coherent J-closure `jordanClosure F S`. -/
lemma subset_jordanClosure (F : Type v) [Field F] [NeZero (2 : F)]
    (S : Set (Matrix X X F)) : S ⊆ (jordanClosure F S : Set (Matrix X X F)) :=
  fun _ hM ↦ CoherentJordanAlgebra.mem_sInf.mpr fun _ hA ↦ hA hM

/-- Universal property of `jordanClosure`: $J(\mathcal{S}) \le A \iff \mathcal{S} \subseteq A$.
-/
theorem jordanClosure_le_iff {F : Type v} [Field F] [NeZero (2 : F)]
    {S : Set (Matrix X X F)} {A : CoherentJordanAlgebra X F} :
    jordanClosure F S ≤ A ↔ S ⊆ (A : Set (Matrix X X F)) :=
  ⟨fun h ↦ (subset_jordanClosure F S).trans h,
    fun h _ hM ↦ CoherentJordanAlgebra.mem_sInf.mp hM A h⟩

lemma jordanClosure_mono {F : Type v} [Field F] [NeZero (2 : F)]
    {S T : Set (Matrix X X F)} (h : S ⊆ T) :
    jordanClosure F S ≤ jordanClosure F T :=
  jordanClosure_le_iff.mpr (h.trans (subset_jordanClosure F T))

@[simp] lemma CoherentJordanAlgebra.jordanClosure_eq {F : Type v} [Field F] [NeZero (2 : F)]
    (A : CoherentJordanAlgebra X F) :
    jordanClosure F (A : Set (Matrix X X F)) = A :=
  le_antisymm (jordanClosure_le_iff.mpr Set.Subset.rfl) (subset_jordanClosure F _)

/-- Every complex coherent algebra is a coherent Jordan algebra. -/
def CoherentAlgebra.toCoherentJordanAlgebra (W : CoherentAlgebra X) :
    CoherentJordanAlgebra X ℂ where
  toSubmodule := W.toSubmodule
  one_mem' := W.one_mem
  allOnes_mem' := W.allOnes_mem
  transpose_mem' := fun _ hM ↦ W.transpose_mem hM
  hadamard_mem' := fun _ hM _ hN ↦ W.hadamard_mem hM hN
  jordanMul_mem' := fun _ hM _ hN ↦
    W.smul_mem _ (W.add_mem (W.mul_mem hM hN) (W.mul_mem hN hM))

@[simp] lemma CoherentAlgebra.mem_toCoherentJordanAlgebra_iff (W : CoherentAlgebra X)
    {M : Matrix X X ℂ} : M ∈ W.toCoherentJordanAlgebra ↔ M ∈ W := Iff.rfl

/-- Over $\mathbb{C}$, the coherent J-closure of any set $\mathcal{S}$ is contained in its
Weisfeiler--Leman coherent closure: $J(\mathcal{S}) \le \mathrm{WL}(\mathcal{S})$. -/
theorem jordanClosure_le_coherentClosure (S : Set (Matrix X X ℂ)) :
    jordanClosure ℂ S ≤ (coherentClosure S).toCoherentJordanAlgebra :=
  jordanClosure_le_iff.mpr (subset_coherentClosure S)

/-- Submodule form of $J(\mathcal{S}) \le \mathrm{WL}(\mathcal{S})$. -/
theorem jordanClosure_toSubmodule_le_coherentClosure (S : Set (Matrix X X ℂ)) :
    (jordanClosure ℂ S).toSubmodule ≤ (coherentClosure S).toSubmodule :=
  jordanClosure_le_coherentClosure S

end ClosureAndComplex

section Transport
variable {X : Type u} {Y : Type*} {F : Type v}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Field F] [NeZero (2 : F)]

/-- Transport of a coherent Jordan algebra along a vertex bijection $f : X \simeq Y$. -/
def CoherentJordanAlgebra.map (f : X ≃ Y) (A : CoherentJordanAlgebra X F) :
    CoherentJordanAlgebra Y F where
  toRainbowAlgebra := A.toRainbowAlgebra.map f
  jordanMul_mem' := fun M hM N hN ↦ by
    change M ∈ A.toRainbowAlgebra.map f at hM
    change N ∈ A.toRainbowAlgebra.map f at hN
    change jordanMul M N ∈ A.toRainbowAlgebra.map f
    rw [RainbowAlgebra.mem_map_iff] at hM hN ⊢
    rw [jordanMul_reindex]
    exact A.jordanMul_mem hM hN

@[simp, grind =] lemma CoherentJordanAlgebra.mem_map_iff (f : X ≃ Y)
    {A : CoherentJordanAlgebra X F} {M : Matrix Y Y F} :
    M ∈ A.map f ↔ Matrix.reindex f.symm f.symm M ∈ A :=
  RainbowAlgebra.mem_map_iff f

@[simp] lemma CoherentJordanAlgebra.toRainbowAlgebra_map (f : X ≃ Y)
    (A : CoherentJordanAlgebra X F) :
    (A.map f).toRainbowAlgebra = A.toRainbowAlgebra.map f := by rfl

@[simp] lemma CoherentJordanAlgebra.map_symm_map (f : X ≃ Y) (A : CoherentJordanAlgebra X F) :
    (A.map f).map f.symm = A := by ext M; simp

/-- Conjugation of a coherent Jordan algebra by a permutation $\sigma \in \mathrm{Sym}(X)$. -/
@[expose] def CoherentJordanAlgebra.conjPerm (σ : Equiv.Perm X) (A : CoherentJordanAlgebra X F) :
    CoherentJordanAlgebra X F := A.map σ⁻¹

lemma CoherentJordanAlgebra.conjPerm_def (σ : Equiv.Perm X) (A : CoherentJordanAlgebra X F) :
    A.conjPerm σ = A.map σ⁻¹ := rfl

@[simp, grind =] lemma CoherentJordanAlgebra.mem_conjPerm_iff (σ : Equiv.Perm X)
    {A : CoherentJordanAlgebra X F} {M : Matrix X X F} :
    M ∈ A.conjPerm σ ↔ (σ⁻¹).permMatrix F * M * σ.permMatrix F ∈ A :=
  RainbowAlgebra.mem_conjPerm_iff σ

/-- Transporting a coherent Jordan algebra along `f : X ≃ Y` preserves symmetry. -/
lemma CoherentJordanAlgebra.map_isSymmetric (f : X ≃ Y) {A : CoherentJordanAlgebra X F} :
    (A.map f).toRainbowAlgebra.IsSymmetric ↔ A.toRainbowAlgebra.IsSymmetric :=
  RainbowAlgebra.map_isSymmetric f

/-- Transporting a coherent Jordan algebra along `f : X ≃ Y` preserves homogeneity. -/
lemma CoherentJordanAlgebra.map_isHomogeneous (f : X ≃ Y) {A : CoherentJordanAlgebra X F} :
    (A.map f).toRainbowAlgebra.IsHomogeneous ↔ A.toRainbowAlgebra.IsHomogeneous :=
  RainbowAlgebra.map_isHomogeneous f

/-- Transporting a coherent Jordan algebra along `f : X ≃ Y` preserves regularity. -/
lemma CoherentJordanAlgebra.map_isRegular (f : X ≃ Y) {A : CoherentJordanAlgebra X F} :
    (A.map f).toRainbowAlgebra.IsRegular ↔ A.toRainbowAlgebra.IsRegular :=
  RainbowAlgebra.map_isRegular f

end Transport
end CoherentJordanAlgebraDefs

/-! ### Section 3: Relational and Matrix Jordan Configurations and Schemes -/

section RelJordanConfigs
universe u v w
variable {X : Type u} {Y : Type w}

/-- Jordan intersection multiplicity at a pair $(x, y) \in X \times X$:
$|x s \cap y r^{\mathsf{T}}| + |x r \cap y s^{\mathsf{T}}|$. -/
@[expose] noncomputable def jordanInterCount (s r : Set (X × X)) (x y : X) : ℕ :=
  (relNbhd s x ∩ relNbhd (relTranspose r) y).ncard +
    (relNbhd r x ∩ relNbhd (relTranspose s) y).ncard

lemma jordanInterCount_def (s r : Set (X × X)) (x y : X) :
    jordanInterCount s r x y =
      (relNbhd s x ∩ relNbhd (relTranspose r) y).ncard +
        (relNbhd r x ∩ relNbhd (relTranspose s) y).ncard := rfl

lemma jordanInterCount_comm (s r : Set (X × X)) (x y : X) :
    jordanInterCount s r x y = jordanInterCount r s x y := add_comm _ _

lemma jordanInterCount_eq_card_filter [Fintype X] (s r : Set (X × X)) (x y : X)
    [DecidablePred fun z : X ↦ (x, z) ∈ s ∧ (z, y) ∈ r]
    [DecidablePred fun z : X ↦ (x, z) ∈ r ∧ (z, y) ∈ s] :
    jordanInterCount s r x y =
      (Finset.univ.filter fun z : X ↦ (x, z) ∈ s ∧ (z, y) ∈ r).card +
        (Finset.univ.filter fun z : X ↦ (x, z) ∈ r ∧ (z, y) ∈ s).card := by
  rw [jordanInterCount_def]
  congr 1 <;>
  · rw [← Set.ncard_coe_finset]; congr 1; ext z
    simp [mem_relNbhd_iff, mem_relTranspose_iff]

lemma jordanInterCount_le_two_of_isThinRel [Finite X] {s r : Set (X × X)}
    (hs : IsThinRel s) (hr : IsThinRel r) (x y : X) : jordanInterCount s r x y ≤ 2 := by
  have h1 : (relNbhd s x ∩ relNbhd (relTranspose r) y).ncard ≤ 1 := by
    refine (Set.ncard_le_ncard Set.inter_subset_left (relNbhd s x).toFinite).trans ?_
    exact Set.ncard_le_one_iff_subsingleton.mpr (hs x).1
  have h2 : (relNbhd r x ∩ relNbhd (relTranspose s) y).ncard ≤ 1 := by
    refine (Set.ncard_le_ncard Set.inter_subset_left (relNbhd r x).toFinite).trans ?_
    exact Set.ncard_le_one_iff_subsingleton.mpr (hr x).1
  rw [jordanInterCount_def]; omega

/-- Canonical Jordan intersection number $p_{\{s, r\}}^t \in \mathbb{N}$ (defaulting to `0` when
$t = \emptyset$). -/
noncomputable def jordanIntersectionNumber (s r t : Set (X × X)) : ℕ :=
  @dite _ t.Nonempty (Classical.propDecidable _)
    (fun ht ↦ jordanInterCount s r ht.some.1 ht.some.2) (fun _ ↦ 0)

lemma jordanIntersectionNumber_def (s r t : Set (X × X)) :
    jordanIntersectionNumber s r t = @dite _ t.Nonempty (Classical.propDecidable _)
      (fun ht ↦ jordanInterCount s r ht.some.1 ht.some.2) (fun _ ↦ 0) := by rfl

lemma jordanIntersectionNumber_comm (s r t : Set (X × X)) :
    jordanIntersectionNumber s r t = jordanIntersectionNumber r s t := by
  rw [jordanIntersectionNumber_def, jordanIntersectionNumber_def]
  split_ifs <;> [exact jordanInterCount_comm _ _ _ _; rfl]

/-- A rainbow $S$ on a type $X$ is a *relational coherent Jordan configuration* if for every
$s, r, t \in S$, `jordanInterCount s r x y` is constant on $(x, y) \in t$. -/
@[expose] def IsRelJordanConfig (S : Set (Set (X × X))) : Prop :=
  IsRelRainbow S ∧ ∀ s ∈ S, ∀ r ∈ S, ∀ t ∈ S, ∃ p : ℕ, ∀ x y : X, (x, y) ∈ t →
    jordanInterCount s r x y = p

lemma isRelJordanConfig_def (S : Set (Set (X × X))) :
    IsRelJordanConfig S = (IsRelRainbow S ∧ ∀ s ∈ S, ∀ r ∈ S, ∀ t ∈ S,
      ∃ p : ℕ, ∀ x y : X, (x, y) ∈ t → jordanInterCount s r x y = p) := rfl

@[simp, grind =] lemma isRelJordanConfig_iff {S : Set (Set (X × X))} :
    IsRelJordanConfig S ↔ IsRelRainbow S ∧ ∀ s ∈ S, ∀ r ∈ S, ∀ t ∈ S,
      ∃ p : ℕ, ∀ x y : X, (x, y) ∈ t → jordanInterCount s r x y = p := Iff.rfl

lemma IsRelJordanConfig.isRelRainbow {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) : IsRelRainbow S := hS.1

lemma IsRelJordanConfig.jordanInterCount_eq {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) {s r t : Set (X × X)} (hs : s ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    {x y : X} (hxy : (x, y) ∈ t) :
    jordanInterCount s r x y = jordanIntersectionNumber s r t := by
  obtain ⟨p, hp⟩ := hS.2 s hs r hr t ht
  rw [jordanIntersectionNumber_def]
  split_ifs with hne
  · exact (hp x y hxy).trans (hp _ _ hne.some_mem).symm
  · exact absurd ⟨(x, y), hxy⟩ hne

/-- A *relational Jordan scheme* on $X$ is a homogeneous relational Jordan configuration. -/
@[expose] def IsRelJordanScheme (S : Set (Set (X × X))) : Prop :=
  IsRelJordanConfig S ∧ IsHomogeneousRelRainbow S

lemma isRelJordanScheme_def (S : Set (Set (X × X))) :
    IsRelJordanScheme S = (IsRelJordanConfig S ∧ IsHomogeneousRelRainbow S) := rfl

@[simp, grind =] lemma isRelJordanScheme_iff {S : Set (Set (X × X))} :
    IsRelJordanScheme S ↔ IsRelJordanConfig S ∧ IsHomogeneousRelRainbow S := Iff.rfl

lemma IsRelJordanScheme.isRelJordanConfig {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) : IsRelJordanConfig S := hS.1

lemma IsRelJordanScheme.isHomogeneous {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) : IsHomogeneousRelRainbow S := hS.2

/-- A *thin relational Jordan scheme* is a relational Jordan scheme all of whose basic relations
are thin. -/
@[expose] def IsThinRelJordanScheme (S : Set (Set (X × X))) : Prop :=
  IsRelJordanScheme S ∧ IsThinRelRainbow S

lemma isThinRelJordanScheme_def (S : Set (Set (X × X))) :
    IsThinRelJordanScheme S = (IsRelJordanScheme S ∧ IsThinRelRainbow S) := rfl

@[simp, grind =] lemma isThinRelJordanScheme_iff {S : Set (Set (X × X))} :
    IsThinRelJordanScheme S ↔ IsRelJordanScheme S ∧ IsThinRelRainbow S := Iff.rfl

private lemma jordanMul_relAdjMatrix_apply [Fintype X] (F : Type v) [Field F] [NeZero (2 : F)]
    (s r : Set (X × X)) (x y : X) :
    ((2 : F) • jordanMul (relAdjMatrix F s) (relAdjMatrix F r)) x y =
      (jordanInterCount s r x y : F) := by
  classical
  have happ := congr_fun (congr_fun (two_smul_jordanMul (relAdjMatrix F s) (relAdjMatrix F r)) x) y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply] at happ ⊢
  rw [happ, jordanInterCount_eq_card_filter s r x y, Nat.cast_add]
  have mul_eq : ∀ a b : Set (X × X),
      (relAdjMatrix F a * relAdjMatrix F b) x y =
        ((Finset.univ.filter fun z : X ↦ (x, z) ∈ a ∧ (z, y) ∈ b).card : F) := fun a b ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ z : X, relAdjMatrix F a x z * relAdjMatrix F b z y =
        if (x, z) ∈ a ∧ (z, y) ∈ b then (1 : F) else 0 := fun z ↦ by
      by_cases ha : (x, z) ∈ a <;> by_cases hb : (z, y) ∈ b <;> simp [ha, hb]
    simp_rw [hterm, Finset.sum_boole]
  rw [mul_eq s r, mul_eq r s]

section EquivalenceWithAlgebra
variable [Fintype X]

/-- Product identity for Jordan multiplication of basic adjacency matrices in a relational Jordan
configuration over any field `F` with `(2 : F) ≠ 0`:
$2(\underline{s} \star \underline{r}) = \sum_{t \in S} p_{\{s, r\}}^t \underline{t}$. -/
theorem two_smul_jordanMul_relAdjMatrix (F : Type v) [Field F] [NeZero (2 : F)]
    {S : Set (Set (X × X))} (hS : IsRelJordanConfig S) {s r : Set (X × X)} (hs : s ∈ S)
    (hr : r ∈ S) :
    let _ : Fintype S := hS.isRelRainbow.finite.fintype
    (2 : F) • jordanMul (relAdjMatrix F s) (relAdjMatrix F r) =
      ∑ t : S, (jordanIntersectionNumber s r t.val : F) • relAdjMatrix F t.val := by
  classical
  let _ : Fintype S := hS.isRelRainbow.finite.fintype
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change ((2 : F) • jordanMul (relAdjMatrix F s) (relAdjMatrix F r)) x y =
    ∑ t : S, (jordanIntersectionNumber s r t.val : F) * relAdjMatrix F t.val x y
  rw [jordanMul_relAdjMatrix_apply]
  let t₀ : S := ⟨relAt S x y, hS.isRelRainbow.relAt_mem x y⟩
  rw [Finset.sum_eq_single t₀]
  · rw [relAdjMatrix_apply_of_mem (hS.isRelRainbow.mem_relAt x y), mul_one,
      hS.jordanInterCount_eq hs hr t₀.property (hS.isRelRainbow.mem_relAt x y)]
  · intro t _ hne
    rw [relAdjMatrix_apply_of_notMem fun hm ↦
      hne (Subtype.ext (hS.isRelRainbow.relAt_unique t.property hm)), mul_zero]
  · simp

section DecidableBase
variable [DecidableEq X]

/-- Any relational Jordan configuration defines a `CoherentJordanAlgebra X F` over every field `F`
with `(2 : F) ≠ 0`. -/
noncomputable def coherentJordanAlgebra (F : Type v) [Field F] [NeZero (2 : F)]
    {S : Set (Set (X × X))} (hS : IsRelJordanConfig S) : CoherentJordanAlgebra X F where
  toRainbowAlgebra := rainbowAlgebra F hS.isRelRainbow
  jordanMul_mem' := fun M hM N hN ↦ by
    classical
    let _ : Fintype S := hS.isRelRainbow.finite.fintype
    rw [rainbowAlgebra_def] at hM hN ⊢
    refine Submodule.span_induction (p := fun M _ ↦ jordanMul M N ∈ _) ?_
      (by rw [zero_jordanMul]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_jordanMul]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ h₀ ↦ by rw [smul_jordanMul]; exact Submodule.smul_mem _ c h₀) hM
    rintro _ ⟨s, hs, rfl⟩
    refine Submodule.span_induction (p := fun N _ ↦ jordanMul (relAdjMatrix F s) N ∈ _) ?_
      (by rw [jordanMul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [jordanMul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ h₀ ↦ by rw [jordanMul_smul]; exact Submodule.smul_mem _ c h₀) hN
    rintro _ ⟨r, hr, rfl⟩
    have hprod := two_smul_jordanMul_relAdjMatrix F hS hs hr
    have h2 : jordanMul (relAdjMatrix F s) (relAdjMatrix F r) =
        (2 : F)⁻¹ • ((2 : F) • jordanMul (relAdjMatrix F s) (relAdjMatrix F r)) := by
      rw [smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : F)), one_smul]
    rw [h2, hprod]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t.val, t.property, rfl⟩))

@[simp] lemma toRainbowAlgebra_coherentJordanAlgebra (F : Type v) [Field F] [NeZero (2 : F)]
    {S : Set (Set (X × X))} (hS : IsRelJordanConfig S) :
    (coherentJordanAlgebra F hS).toRainbowAlgebra = rainbowAlgebra F hS.isRelRainbow := by rfl

lemma relSet_coherentJordanAlgebra (F : Type v) [Field F] [NeZero (2 : F)]
    {S : Set (Set (X × X))} (hS : IsRelJordanConfig S) :
    (coherentJordanAlgebra F hS).relSet = S := by
  simp [relSet_rainbowAlgebra]

private lemma isRelJordanConfig_of_jordanMul_mem_of_char_bound (F : Type v) [Field F]
    [NeZero (2 : F)] {S : Set (Set (X × X))} (hS : IsRelRainbow S)
    (hbound : ∀ s ∈ S, ∀ r ∈ S, ∀ t ∈ S, ∀ x y : X, (x, y) ∈ t →
      ∀ x' y' : X, (x', y') ∈ t →
      ((jordanInterCount s r x y : ℕ) : F) = (jordanInterCount s r x' y' : F) →
      jordanInterCount s r x y = jordanInterCount s r x' y')
    (hmul : ∀ s ∈ S, ∀ r ∈ S,
      jordanMul (relAdjMatrix F s) (relAdjMatrix F r) ∈ rainbowAlgebra F hS) :
    IsRelJordanConfig S := by
  refine ⟨hS, fun s hs r hr t ht ↦ ?_⟩
  obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hS.nonempty ht
  refine ⟨jordanInterCount s r x₀ y₀, fun x y hxy ↦ ?_⟩
  have hmem := hmul s hs r hr
  have heq_mat := pairSetoid_span_relAdj F hS (p := (x, y)) (q := (x₀, y₀))
    ((hS.relAt_unique ht hxy).symm.trans (hS.relAt_unique ht hp₀)) _
    ((mem_rainbowAlgebra_iff F hS).mp hmem)
  have h2eq : ((jordanInterCount s r x y : ℕ) : F) = (jordanInterCount s r x₀ y₀ : F) := by
    rw [← jordanMul_relAdjMatrix_apply F, ← jordanMul_relAdjMatrix_apply F]
    exact congrArg ((2 : F) * ·) heq_mat
  exact hbound s hs r hr t ht x y hxy x₀ y₀ hp₀ h2eq

/-- Over a characteristic-$0$ field `F`, a rainbow `S` is a relational Jordan configuration if and
only if `rainbowAlgebra F hS` is closed under `jordanMul`. -/
theorem isRelJordanConfig_iff_jordanMul_mem_of_charZero (F : Type v) [Field F] [CharZero F]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    IsRelJordanConfig S ↔
      ∀ s ∈ S, ∀ r ∈ S, jordanMul (relAdjMatrix F s) (relAdjMatrix F r) ∈ rainbowAlgebra F hS :=
  ⟨fun h _ hs _ hr ↦ (coherentJordanAlgebra F h).jordanMul_mem
      (relAdjMatrix_mem_rainbowAlgebra F hS hs) (relAdjMatrix_mem_rainbowAlgebra F hS hr),
    isRelJordanConfig_of_jordanMul_mem_of_char_bound F hS
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hcast ↦ Nat.cast_injective hcast)⟩

/-- For a **thin** rainbow `S`, over **any** field `F` with `(2 : F) ≠ 0`, `S` is a relational
Jordan configuration if and only if `rainbowAlgebra F hS` is closed under `jordanMul`. -/
theorem isRelJordanConfig_iff_jordanMul_mem_of_isThin (F : Type v) [Field F] [NeZero (2 : F)]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) (hthin : IsThinRelRainbow S) :
    IsRelJordanConfig S ↔
      ∀ s ∈ S, ∀ r ∈ S, jordanMul (relAdjMatrix F s) (relAdjMatrix F r) ∈ rainbowAlgebra F hS := by
  refine ⟨fun h _ hs _ hr ↦ (coherentJordanAlgebra F h).jordanMul_mem
      (relAdjMatrix_mem_rainbowAlgebra F hS hs) (relAdjMatrix_mem_rainbowAlgebra F hS hr),
    isRelJordanConfig_of_jordanMul_mem_of_char_bound F hS
      fun s hs r hr _ _ x y _ x' y' _ hcast ↦ ?_⟩
  have hle1 := jordanInterCount_le_two_of_isThinRel (hthin s hs) (hthin r hr) x y
  have hle2 := jordanInterCount_le_two_of_isThinRel (hthin s hs) (hthin r hr) x' y'
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h02 : (0 : F) ≠ 2 := (NeZero.ne (2 : F)).symm
  have h12 : (1 : F) ≠ 2 := fun h ↦ h01 (by
    have := congrArg (fun z : F ↦ z - 1) h; simp only [sub_self] at this
    rw [show (2 : F) - 1 = 1 from by ring] at this; exact this)
  interval_cases a : jordanInterCount s r x y <;>
    interval_cases b : jordanInterCount s r x' y' <;>
    simp_all

/-- Over a characteristic-$0$ field `F`, any `CoherentJordanAlgebra X F` has a relational Jordan
configuration as its standard basis `A.relSet`. -/
theorem CoherentJordanAlgebra.isRelJordanConfig_relSet {F : Type v} [Field F] [CharZero F]
    (A : CoherentJordanAlgebra X F) : IsRelJordanConfig A.relSet :=
  (isRelJordanConfig_iff_jordanMul_mem_of_charZero F A.isRelRainbow_relSet).mpr fun s hs r hr ↦ by
    rw [rainbowAlgebra_relSet]
    exact A.jordanMul_mem (A.relAdjMatrix_mem_of_mem_relSet hs)
      (A.relAdjMatrix_mem_of_mem_relSet hr)

end DecidableBase
end EquivalenceWithAlgebra

/-- Over a characteristic-$0$ field `F`, `CoherentJordanAlgebra X F` corresponds bijectively to
relational Jordan configurations on $X$. -/
noncomputable def coherentJordanEquiv (X : Type u) (F : Type v) [Fintype X] [DecidableEq X]
    [Field F] [CharZero F] :
    CoherentJordanAlgebra X F ≃ {S : Set (Set (X × X)) // IsRelJordanConfig S} where
  toFun A := ⟨A.relSet, A.isRelJordanConfig_relSet⟩
  invFun S := coherentJordanAlgebra F S.property
  left_inv A := CoherentJordanAlgebra.ext
    (congrArg RainbowAlgebra.toSubmodule (rainbowAlgebra_relSet A.toRainbowAlgebra))
  right_inv S := Subtype.ext (relSet_coherentJordanAlgebra F S.property)

@[simp] lemma coherentJordanEquiv_apply [Fintype X] [DecidableEq X] {F : Type v} [Field F]
    [CharZero F] (A : CoherentJordanAlgebra X F) :
    (coherentJordanEquiv X F A : Set (Set (X × X))) = A.relSet := by rfl

@[simp] lemma coherentJordanEquiv_symm_apply [Fintype X] [DecidableEq X] {F : Type v} [Field F]
    [CharZero F] (S : {S : Set (Set (X × X)) // IsRelJordanConfig S}) :
    (coherentJordanEquiv X F).symm S = coherentJordanAlgebra F S.property := by rfl

/-- The relational coherent J-closure $J(S)$ of a family of binary relations $S$ on a finite
type $X$, defined as the standard basis of the complex coherent J-closure of
$\{\underline{s}\}_{s \in S}$. -/
noncomputable def relJordanClosure [Finite X] (S : Set (Set (X × X))) : Set (Set (X × X)) :=
  let _ := Classical.decEq X; let _ := Fintype.ofFinite X
  (jordanClosure ℂ (relAdjMatrix ℂ '' S)).relSet

/-- Equivalence between `relJordanClosure S` and `.relSet` for any `[Fintype X] [DecidableEq X]`.
-/
lemma relJordanClosure_eq_relSet [Fintype X] [DecidableEq X] (S : Set (Set (X × X))) :
    relJordanClosure S = (jordanClosure ℂ (relAdjMatrix ℂ '' S)).relSet := by
  unfold relJordanClosure; convert rfl

/-- The relational J-closure `relJordanClosure S` is a relational Jordan configuration. -/
theorem isRelJordanConfig_relJordanClosure [Finite X] (S : Set (Set (X × X))) :
    IsRelJordanConfig (relJordanClosure S) := by
  let _ := Classical.decEq X; let _ := Fintype.ofFinite X
  exact (jordanClosure ℂ (relAdjMatrix ℂ '' S)).isRelJordanConfig_relSet

private lemma isRelJordanConfig_mp [Finite X] [Finite Y] {S : Set (Set (X × X))}
    {S' : Set (Set (Y × Y))} (ψ : RelRainbowIso S S') (hR : IsRelJordanConfig S) :
    IsRelJordanConfig S' := by
  cases nonempty_fintype X; cases nonempty_fintype Y; classical
  have hcomm : ∀ (s r : Set (X × X)) (x y : X),
      jordanInterCount (Prod.map ψ.toEquiv ψ.toEquiv '' s)
        (Prod.map ψ.toEquiv ψ.toEquiv '' r) (ψ.toEquiv x) (ψ.toEquiv y) =
      jordanInterCount s r x y := fun s r x y ↦ by
    rw [jordanInterCount_eq_card_filter, jordanInterCount_eq_card_filter]
    have card_eq : ∀ a b : Set (X × X),
        (Finset.univ.filter fun w : Y ↦
          (ψ.toEquiv x, w) ∈ Prod.map ψ.toEquiv ψ.toEquiv '' a ∧
          (w, ψ.toEquiv y) ∈ Prod.map ψ.toEquiv ψ.toEquiv '' b).card =
        (Finset.univ.filter fun z : X ↦ (x, z) ∈ a ∧ (z, y) ∈ b).card := fun a b ↦
      Finset.card_bij (fun w _ ↦ ψ.toEquiv.symm w) (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_image, Prod.exists,
          Prod.map_apply, Prod.mk.injEq, true_and] at hw ⊢
        obtain ⟨⟨u₁, u₂, hua, hu₁, hu₂⟩, ⟨v₁, v₂, hvb, hv₁, hv₂⟩⟩ := hw
        rw [ψ.toEquiv.injective hu₁, ψ.toEquiv.eq_symm_apply.mpr hu₂] at hua
        rw [ψ.toEquiv.eq_symm_apply.mpr hv₁, ψ.toEquiv.injective hv₂] at hvb
        exact ⟨hua, hvb⟩)
        (fun _ _ _ _ h ↦ ψ.toEquiv.symm.injective h)
        (fun z hz ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨ψ.toEquiv z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨(x, z), hz.1, rfl⟩, ⟨(z, y), hz.2, rfl⟩⟩, ψ.toEquiv.symm_apply_apply z⟩)
    rw [card_eq s r, card_eq r s]
  refine ⟨ψ.isRelRainbow_iff.mp hR.1, fun s' hs' r' hr' t' ht' ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := ψ.image_eq' ▸ hs'
  obtain ⟨r, hr, rfl⟩ := ψ.image_eq' ▸ hr'
  obtain ⟨t, ht, rfl⟩ := ψ.image_eq' ▸ ht'
  obtain ⟨p, hp⟩ := hR.2 s hs r hr t ht
  refine ⟨p, fun y₁ y₂ hy ↦ ?_⟩
  obtain ⟨⟨x₁, x₂⟩, hx, hm⟩ := hy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
  rw [hcomm s r x₁ x₂, hp x₁ x₂ hx]

/-- Combinatorial rainbow isomorphisms preserve `IsRelJordanConfig`. -/
theorem RelRainbowIso.isRelJordanConfig_iff [Finite X] [Finite Y] {S : Set (Set (X × X))}
    {S' : Set (Set (Y × Y))} (φ : RelRainbowIso S S') :
    IsRelJordanConfig S ↔ IsRelJordanConfig S' :=
  ⟨isRelJordanConfig_mp φ, isRelJordanConfig_mp φ.symm⟩

/-- Combinatorial rainbow isomorphisms preserve `IsRelJordanScheme`. -/
theorem RelRainbowIso.isRelJordanScheme_iff [Finite X] [Finite Y] {S : Set (Set (X × X))}
    {S' : Set (Set (Y × Y))} (φ : RelRainbowIso S S') :
    IsRelJordanScheme S ↔ IsRelJordanScheme S' :=
  and_congr φ.isRelJordanConfig_iff φ.isHomogeneous_iff

/-- Combinatorial rainbow isomorphisms preserve `IsThinRelJordanScheme`. -/
theorem RelRainbowIso.isThinRelJordanScheme_iff [Finite X] [Finite Y] {S : Set (Set (X × X))}
    {S' : Set (Set (Y × Y))} (φ : RelRainbowIso S S') :
    IsThinRelJordanScheme S ↔ IsThinRelJordanScheme S' :=
  and_congr φ.isRelJordanScheme_iff φ.isThin_iff

end RelJordanConfigs

section MatrixJordanConfigs
universe u
variable {X : Type u} {I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- Indexed complex matrix formulation of a *coherent Jordan configuration*. -/
@[expose] def IsJordanConfig (A : I → Matrix X X ℂ) : Prop :=
  (∀ i, IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧
  (∃ s : Finset I, ∑ i ∈ s, A i = 1) ∧ ∑ i, A i = allOnes X ℂ ∧
  (∀ i, ∃ i', (A i)ᵀ = A i') ∧ (∀ i j, ∃ p : I → ℂ, jordanMul (A i) (A j) = ∑ k, p k • A k)

/-- Indexed complex matrix formulation of a *Jordan scheme* with diagonal index `i₀`. -/
@[expose] def IsJordanScheme (i₀ : I) (A : I → Matrix X X ℂ) : Prop :=
  IsJordanConfig A ∧ A i₀ = 1

/-- Indexed complex matrix formulation of a *thin Jordan scheme* with diagonal index `i₀`. -/
@[expose] def IsThinJordanScheme (i₀ : I) (A : I → Matrix X X ℂ) : Prop :=
  IsJordanScheme i₀ A ∧ ∀ i, IsThinMatrix (A i)

/-- Every coherent configuration is a coherent Jordan configuration. -/
theorem IsCoherentConfig.isJordanConfig {A : I → Matrix X X ℂ} (hC : IsCoherentConfig A) :
    IsJordanConfig A := by
  refine ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hC.exists_mul_eq_sum i j
  obtain ⟨q, hq⟩ := hC.exists_mul_eq_sum j i
  refine ⟨fun k ↦ (2 : ℂ)⁻¹ * (p k + q k), ?_⟩
  rw [jordanMul_def, hp, hq, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_smul, smul_smul]

/-- Every association scheme is a Jordan scheme. -/
theorem IsAssociationScheme.isJordanScheme {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsAssociationScheme i₀ A) : IsJordanScheme i₀ A :=
  ⟨IsCoherentConfig.isJordanConfig hA.isCoherentConfig, hA.apply_i₀⟩

/-- Every thin association scheme is a thin Jordan scheme. -/
theorem IsThinAssociationScheme.isThinJordanScheme {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsThinAssociationScheme i₀ A) : IsThinJordanScheme i₀ A :=
  ⟨IsAssociationScheme.isJordanScheme hA.1, hA.2⟩

/-- Coherent Jordan algebra spanned by an indexed matrix Jordan configuration. -/
noncomputable def IsJordanConfig.coherentJordanAlgebra {A : I → Matrix X X ℂ}
    (hJ : IsJordanConfig A) : CoherentJordanAlgebra X ℂ where
  toSubmodule := Submodule.span ℂ (Set.range A)
  one_mem' := by
    obtain ⟨s, hs⟩ := hJ.2.2.1; change _ ∈ Submodule.span ℂ (Set.range A)
    rw [← hs]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
  allOnes_mem' := by
    change _ ∈ Submodule.span ℂ (Set.range A)
    rw [← hJ.2.2.2.1]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
  transpose_mem' := fun M hM ↦ by
    change M ∈ Submodule.span ℂ (Set.range A) at hM
    change Mᵀ ∈ Submodule.span ℂ (Set.range A)
    rw [Submodule.mem_span_range_iff_exists_fun] at hM; obtain ⟨c, rfl⟩ := hM
    rw [Matrix.transpose_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨i', hi'⟩ := hJ.2.2.2.2.1 i
    rw [Matrix.transpose_smul, hi']; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩)
  hadamard_mem' := fun M hM N hN ↦ by
    classical
    change M ∈ Submodule.span ℂ (Set.range A) at hM
    change N ∈ Submodule.span ℂ (Set.range A) at hN
    change Matrix.hadamard M N ∈ Submodule.span ℂ (Set.range A)
    rw [Submodule.mem_span_range_iff_exists_fun] at hM hN ⊢
    obtain ⟨c, rfl⟩ := hM; obtain ⟨d, rfl⟩ := hN
    refine ⟨fun i ↦ c i * d i, Matrix.ext fun x y ↦ ?_⟩
    obtain ⟨k, hk, _⟩ := existsUnique_apply_eq_one_of_sum_allOnes hJ.1 hJ.2.2.2.1 x y
    have hz : ∀ m ≠ k, A m x y = 0 := fun m hm ↦
      apply_eq_zero_of_ne_of_sum_allOnes hJ.1 hJ.2.2.2.1 hk hm
    simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp),
      Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp),
      Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp), hk]; ring
  jordanMul_mem' := fun M hM N hN ↦ by
    change M ∈ Submodule.span ℂ (Set.range A) at hM
    change N ∈ Submodule.span ℂ (Set.range A) at hN
    change jordanMul M N ∈ Submodule.span ℂ (Set.range A)
    refine Submodule.span_induction (p := fun M _ ↦ jordanMul M N ∈ _) ?_
      (by rw [zero_jordanMul]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_jordanMul]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ h₀ ↦ by rw [smul_jordanMul]; exact Submodule.smul_mem _ c h₀) hM
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction (p := fun N _ ↦ jordanMul (A i) N ∈ _) ?_
      (by rw [jordanMul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [jordanMul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ h₀ ↦ by rw [jordanMul_smul]; exact Submodule.smul_mem _ c h₀) hN
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, hp⟩ := hJ.2.2.2.2.2 i j
    rw [hp]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end MatrixJordanConfigs

/-! ### Section 4: Concrete Non-Degenerate Witnesses -/

section JordanWitnesses

/-- The trivial rainbow `trivialRelRainbow X` on any nonempty finite type $X$ is a relational Jordan
scheme. -/
theorem isRelJordanScheme_trivialRelRainbow (X : Type*) [Finite X] [Nonempty X] :
    IsRelJordanScheme (trivialRelRainbow X) := by
  cases nonempty_fintype X; classical
  refine ⟨(isRelJordanConfig_iff_jordanMul_mem_of_charZero ℂ
      (isRelRainbow_trivialRelRainbow X)).mpr ?_,
    isHomogeneousRelRainbow_trivialRelRainbow X⟩
  intro s hs r hr
  rw [rainbowAlgebra_trivialRelRainbow]
  have hmem : ∀ u ∈ trivialRelRainbow X,
      relAdjMatrix ℂ u ∈ (⊥ : CoherentJordanAlgebra X ℂ) := fun u hu ↦ by
    change relAdjMatrix ℂ u ∈ (⊥ : RainbowAlgebra X ℂ)
    rw [← rainbowAlgebra_trivialRelRainbow]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ (isRelRainbow_trivialRelRainbow X) hu
  exact (⊥ : CoherentJordanAlgebra X ℂ).jordanMul_mem (hmem s hs) (hmem r hr)

/-- The discrete rainbow `discreteRelRainbow X` on any finite type $X$ is a relational Jordan
configuration. -/
theorem isRelJordanConfig_discreteRelRainbow (X : Type*) [Finite X] :
    IsRelJordanConfig (discreteRelRainbow X) := by
  cases nonempty_fintype X; classical
  refine (isRelJordanConfig_iff_jordanMul_mem_of_charZero ℂ
    (isRelRainbow_discreteRelRainbow X)).mpr fun s hs r hr ↦ ?_
  rw [rainbowAlgebra_discreteRelRainbow]; exact RainbowAlgebra.mem_top _

/-- The directed $3$-cycle rainbow `directedThreeCycleRainbow` on `ZMod 3` is a thin
relational Jordan scheme. -/
theorem isThinRelJordanScheme_directedThreeCycleRainbow :
    IsThinRelJordanScheme directedThreeCycleRainbow := by
  refine ⟨⟨⟨isRelRainbow_directedThreeCycleRainbow, ?_⟩,
      isHomogeneousRelRainbow_directedThreeCycleRainbow⟩,
    isThinRelRainbow_directedThreeCycleRainbow⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  have hp : ∃ p : ℕ, ∀ x y : ZMod 3,
      directedThreeCycleClass x y = k →
      (Finset.univ.filter fun z : ZMod 3 ↦
        directedThreeCycleClass x z = i ∧ directedThreeCycleClass z y = j).card +
      (Finset.univ.filter fun z : ZMod 3 ↦
        directedThreeCycleClass x z = j ∧ directedThreeCycleClass z y = i).card = p := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact ⟨0, by decide⟩ | exact ⟨2, by decide⟩
  obtain ⟨p, hp⟩ := hp
  refine ⟨p, fun x y hxy ↦ ?_⟩
  change directedThreeCycleClass x y = k at hxy
  rw [← hp x y hxy]
  classical
  rw [jordanInterCount_eq_card_filter]
  refine congr_arg₂ (· + ·) ?_ ?_ <;>
  · refine Finset.card_bij (fun z _ ↦ z)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun _ _ _ _ h ↦ h)
      (fun z hz ↦ ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)

private def finTwoNonregularClass (x y : Fin 2) : Fin 3 :=
  if x = y then 0 else if x = 0 then 1 else 2

/-- The rank-$3$ non-regular thin rainbow on `Fin 2` with basic relations $1$, $\{(0,1)\}$, and
$\{(1,0)\}$. -/
def finTwoNonregularRainbow : Set (Set (Fin 2 × Fin 2)) :=
  Set.range fun i : Fin 3 ↦ {p : Fin 2 × Fin 2 | finTwoNonregularClass p.1 p.2 = i}

lemma isRelRainbow_finTwoNonregularRainbow : IsRelRainbow finTwoNonregularRainbow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨(0, 0), by decide⟩
    · exact ⟨(0, 1), by decide⟩
    · exact ⟨(1, 0), by decide⟩
  · intro x y
    refine ⟨{p | finTwoNonregularClass p.1 p.2 = finTwoNonregularClass x y},
      ⟨Set.mem_range_self _, rfl⟩, ?_⟩
    rintro _ ⟨⟨_, rfl⟩, hmem⟩; rw [hmem]
  · refine ⟨{{p | finTwoNonregularClass p.1 p.2 = 0}}, Set.singleton_subset_iff.mpr ⟨0, rfl⟩, ?_⟩
    rw [Set.sUnion_singleton]; ext ⟨x, y⟩; rw [mem_fullDiagRel_iff]
    change finTwoNonregularClass x y = 0 ↔ x = y; revert x y; decide
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨0, Set.ext fun ⟨x, y⟩ ↦ by
        change finTwoNonregularClass x y = 0 ↔ finTwoNonregularClass y x = 0; revert x y; decide⟩
    · exact ⟨2, Set.ext fun ⟨x, y⟩ ↦ by
        change finTwoNonregularClass x y = 2 ↔ finTwoNonregularClass y x = 1; revert x y; decide⟩
    · exact ⟨1, Set.ext fun ⟨x, y⟩ ↦ by
        change finTwoNonregularClass x y = 1 ↔ finTwoNonregularClass y x = 2; revert x y; decide⟩

/-- `finTwoNonregularRainbow` on `Fin 2` is a thin relational Jordan scheme. -/
theorem isThinRelJordanScheme_finTwoNonregularRainbow :
    IsThinRelJordanScheme finTwoNonregularRainbow := by
  refine ⟨⟨⟨isRelRainbow_finTwoNonregularRainbow, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    have hp : ∃ p : ℕ, ∀ x y : Fin 2,
        finTwoNonregularClass x y = k →
        (Finset.univ.filter fun z : Fin 2 ↦
          finTwoNonregularClass x z = i ∧ finTwoNonregularClass z y = j).card +
        (Finset.univ.filter fun z : Fin 2 ↦
          finTwoNonregularClass x z = j ∧ finTwoNonregularClass z y = i).card = p := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    obtain ⟨p, hp⟩ := hp
    exact ⟨p, fun x y hxy ↦ by
      classical
      rw [jordanInterCount_eq_card_filter]
      simp only [Set.mem_ofPred_eq] at hxy ⊢
      convert hp x y hxy⟩
  · refine ⟨0, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
    rw [mem_fullDiagRel_iff]; change finTwoNonregularClass x y = 0 ↔ x = y; revert x y; decide
  · rintro _ ⟨i, rfl⟩ x; refine ⟨fun y₁ hy₁ y₂ hy₂ ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    · change finTwoNonregularClass x y₁ = i at hy₁
      change finTwoNonregularClass x y₂ = i at hy₂
      revert x y₁ y₂ i hy₁ hy₂; decide
    · change finTwoNonregularClass y₁ x = i at hy₁
      change finTwoNonregularClass y₂ x = i at hy₂
      revert x y₁ y₂ i hy₁ hy₂; decide

/-- `finTwoNonregularRainbow` is not regular, showing that thin Jordan schemes need not be
regular. -/
theorem not_isRegularRelRainbow_finTwoNonregularRainbow :
    ¬ IsRegularRelRainbow finTwoNonregularRainbow := fun h ↦ by
  obtain ⟨n, hn⟩ := h {p | finTwoNonregularClass p.1 p.2 = 1} ⟨1, rfl⟩
  have h0 := hn 0; have h1 := hn 1
  have hs0 : relNbhd {p | finTwoNonregularClass p.1 p.2 = 1} 0 = {1} := by
    ext y; fin_cases y <;> simp [finTwoNonregularClass]
  have hs1 : relNbhd {p | finTwoNonregularClass p.1 p.2 = 1} 1 = ∅ := by
    ext y; fin_cases y <;> simp [finTwoNonregularClass]
  rw [hs0, Set.ncard_singleton] at h0; rw [hs1, Set.ncard_empty] at h1
  exact one_ne_zero (h0.trans h1.symm)

private def finThreeNonJordanClass (x y : Fin 3) : Fin 3 :=
  if x = y then 0 else if x = 0 ∨ y = 0 then 1 else 2

/-- Separating witness of a finite homogeneous rainbow (`Fin 3`, rank `3`) that is not a
relational Jordan configuration. -/
theorem exists_relRainbow_not_isRelJordanConfig :
    ∃ (X : Type) (_ : Finite X) (S : Set (Set (X × X))),
      IsRelRainbow S ∧ IsHomogeneousRelRainbow S ∧ ¬ IsRelJordanConfig S := by
  let S : Set (Set (Fin 3 × Fin 3)) :=
    Set.range fun i : Fin 3 ↦ {p : Fin 3 × Fin 3 | finThreeNonJordanClass p.1 p.2 = i}
  refine ⟨Fin 3, inferInstance, S, ⟨?_, ?_, ?_, ?_⟩, ?_, fun hJ ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨(0, 0), by decide⟩
    · exact ⟨(0, 1), by decide⟩
    · exact ⟨(1, 2), by decide⟩
  · intro x y
    refine ⟨{p | finThreeNonJordanClass p.1 p.2 = finThreeNonJordanClass x y},
      ⟨Set.mem_range_self _, rfl⟩, ?_⟩
    rintro _ ⟨⟨_, rfl⟩, hmem⟩; rw [hmem]
  · refine ⟨{{p | finThreeNonJordanClass p.1 p.2 = 0}},
      Set.singleton_subset_iff.mpr ⟨0, rfl⟩, ?_⟩
    rw [Set.sUnion_singleton]; ext ⟨x, y⟩; rw [mem_fullDiagRel_iff]
    change finThreeNonJordanClass x y = 0 ↔ x = y; revert x y; decide
  · rintro _ ⟨i, rfl⟩; refine ⟨i, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
    have hsym : ∀ a b : Fin 3, finThreeNonJordanClass a b = finThreeNonJordanClass b a := by decide
    simp only [mem_relTranspose_iff]; exact Iff.of_eq (congr_arg (· = i) (hsym x y))
  · refine ⟨0, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
    rw [mem_fullDiagRel_iff]; change finThreeNonJordanClass x y = 0 ↔ x = y; revert x y; decide
  · obtain ⟨p, hp⟩ := hJ.2 {p | finThreeNonJordanClass p.1 p.2 = 2} ⟨2, rfl⟩
      {p | finThreeNonJordanClass p.1 p.2 = 2} ⟨2, rfl⟩
      {p | finThreeNonJordanClass p.1 p.2 = 0} ⟨0, rfl⟩
    have h0 := hp 0 0 (by decide)
    have h1 := hp 1 1 (by decide)
    rw [jordanInterCount_eq_card_filter] at h0 h1
    have hc0 : (Finset.univ.filter fun z : Fin 3 ↦
        (0, z) ∈ {p : Fin 3 × Fin 3 | finThreeNonJordanClass p.1 p.2 = 2} ∧
        (z, 0) ∈ {p : Fin 3 × Fin 3 | finThreeNonJordanClass p.1 p.2 = 2}).card = 0 := by decide
    have hc1 : (Finset.univ.filter fun z : Fin 3 ↦
        (1, z) ∈ {p : Fin 3 × Fin 3 | finThreeNonJordanClass p.1 p.2 = 2} ∧
        (z, 1) ∈ {p : Fin 3 × Fin 3 | finThreeNonJordanClass p.1 p.2 = 2}).card = 1 := by decide
    rw [hc0] at h0; rw [hc1] at h1
    exact absurd (h0.trans h1.symm) (by decide)

end JordanWitnesses
end AssociationScheme
