module

public import PaperLib.RepresentationTheory.PSHAlgebra.GLMackey
public import PaperLib.RepresentationTheory.PSHAlgebra.StructureTheorem

import PaperLib.Combinatorics.Young.Abacus
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.FDRep.Invariants

/-!
# Zelevinsky Classification and Half-Identity Invariants for $\mathrm{GL}_n(\mathbb{F}_q)$

Zelevinsky's classification of irreducible representations of the finite general linear groups
$\mathrm{GL}_n(\mathbb{F}_q)$ over a finite field $\mathbb{F}_q$ and an algebraically closed field
$K$ of characteristic $0$, together with the parabolic-invariants row-length criterion and top-row
deletion correspondence, all under standard Lean axioms:
- The trivial $1$-dimensional simple representation class `glTrivClass` in each degree $n$, its
  identification with `glUnit` in degree $0$, and its parabolic induction multiplicity formula via
  Harish-Chandra adjointness.
- The degree-$1$ trivial cuspidal primitive `glTrivPrim`, its canonical square splitting
  `glTrivPrimSplit` selected so that $\beta = \mathbf{1}_2$, and identification of the complete
  generators `compBasis (glTrivPrimSplit Fq K) k` with `glTrivClass Fq K k`.
- The canonical global primitive splitting family `glPrimSplit` and Zelevinsky's classification
  bijection `glParamEquiv` (with inverse `glParamOfSimple`) between finitely supported
  Young-diagram parameters of degree $n$ and `TauCeti.SimpleClasses` of
  $\mathrm{GL}_n(\mathbb{F}_q)$.
- Zelevinsky's half-identity parabolic invariants criterion
  `invariants_glLeftParabolic_eq_bot_iff_rowLen_lt`, its morphism-space and dimension corollaries,
  and the top-row deletion correspondence on `glTrivPrim` parameters.

## Main declarations

- `RepresentationTheory.PSHAlgebra.glTrivClass`,
  `RepresentationTheory.PSHAlgebra.glTrivClass_zero`,
  `RepresentationTheory.PSHAlgebra.glParabolicResTensorUnitIso`,
  `RepresentationTheory.PSHAlgebra.glMult_glTrivClass`,
  `RepresentationTheory.PSHAlgebra.glMult_glTrivClass_eq_one_iff`,
  `RepresentationTheory.PSHAlgebra.glMult_glTrivClass_ne_zero_iff`: trivial simple classes and
  their parabolic induction multiplicities.
- `RepresentationTheory.PSHAlgebra.isPrimitive_glTrivClass_one`,
  `RepresentationTheory.PSHAlgebra.not_isPrimitive_glTrivClass_of_two_le`,
  `RepresentationTheory.PSHAlgebra.glTrivPrim`,
  `RepresentationTheory.PSHAlgebra.isPurePrim_glTrivClass`,
  `RepresentationTheory.PSHAlgebra.glTrivPrimSplit`,
  `RepresentationTheory.PSHAlgebra.glTrivPrimSplit_β`,
  `RepresentationTheory.PSHAlgebra.compBasis_glTrivPrimSplit`,
  `RepresentationTheory.PSHAlgebra.compGen_glTrivPrimSplit`: the degree-$1$ trivial cuspidal
  primitive, its canonical splitting, and complete generator identification.
- `RepresentationTheory.PSHAlgebra.glPrimSplit`,
  `RepresentationTheory.PSHAlgebra.glPrimSplit_glTrivPrim`,
  `RepresentationTheory.PSHAlgebra.glPrimSplit_of_ne`,
  `RepresentationTheory.PSHAlgebra.glParamEquiv`,
  `RepresentationTheory.PSHAlgebra.glParamOfSimple`,
  `RepresentationTheory.PSHAlgebra.ofBasis_glParamEquiv`,
  `RepresentationTheory.PSHAlgebra.ofBasis_glParamOfSimple`: global primitive splittings and
  Zelevinsky's classification bijection.
- `RepresentationTheory.PSHAlgebra.invariants_glLeftParabolic_eq_bot_iff_rowLen_lt`,
  `RepresentationTheory.PSHAlgebra.hom_one_glLeftParabolic_subsingleton_iff_rowLen_lt`,
  `RepresentationTheory.PSHAlgebra.finrank_invariants_glLeftParabolic_eq_zero_iff_rowLen_lt`,
  `RepresentationTheory.PSHAlgebra.rowLen_zero_glTrivPrim_le_deg`,
  `RepresentationTheory.PSHAlgebra.deg_update_deleteTopRow_glTrivPrim`,
  `RepresentationTheory.PSHAlgebra.rowLen_zero_update_deleteTopRow_glTrivPrim_lt`,
  `RepresentationTheory.PSHAlgebra.existsUnique_param_deleteTopRow_glTrivPrim`: Zelevinsky's
  half-identity parabolic invariants criterion and top-row deletion correspondence.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace RepresentationTheory.PSHAlgebra

open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix

universe u v

/-! ### Trivial representation classes and parabolic multiplicities -/

section TrivialClass

private lemma finrank_hom_iso_right {K : Type v} {G : Type*} [Field K] [Monoid G]
    {X Y Y' : FDRep K G} (e : Y ≅ Y') :
    Module.finrank K (X ⟶ Y) = Module.finrank K (X ⟶ Y') :=
  LinearEquiv.finrank_eq
    { toFun := fun f ↦ f ≫ e.hom
      map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun _ _ ↦ by simp
      invFun := fun g ↦ g ≫ e.inv
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }

private lemma finrank_hom_iso_left {K : Type v} {G : Type*} [Field K] [Monoid G]
    {X X' Y : FDRep K G} (e : X ≅ X') :
    Module.finrank K (X ⟶ Y) = Module.finrank K (X' ⟶ Y) :=
  LinearEquiv.finrank_eq
    { toFun := fun f ↦ e.inv ≫ f
      map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun _ _ ↦ by simp
      invFun := fun g ↦ e.hom ≫ g
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }

/-- The canonical isomorphism class `glTrivClass Fq K n` of the trivial $1$-dimensional
$K$-representation of $\mathrm{GL}_n(\mathbb{F}_q)$. -/
noncomputable def glTrivClass (Fq : Type u) [Field Fq] (K : Type v) [Field K] (n : ℕ) :
    TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)) :=
  @TauCeti.SimpleClasses.classOf _ _ _
    (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)))
    (simple_tensorUnit_fdRep K _)

/-- Definitional characterization of `glTrivClass Fq K n` as the simple class of the monoidal
unit representation. -/
lemma glTrivClass_def (Fq : Type u) [Field Fq] (K : Type v) [Field K] (n : ℕ) :
    glTrivClass Fq K n =
      @TauCeti.SimpleClasses.classOf _ _ _
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)))
        (simple_tensorUnit_fdRep K _) := by
  dsimp only [glTrivClass]

/-- In degree $0$, `glTrivClass Fq K 0` coincides with the unit class `glUnit Fq K`. -/
@[simp, grind =]
theorem glTrivClass_zero (Fq : Type u) [Field Fq] (K : Type v) [Field K] :
    glTrivClass Fq K 0 = glUnit Fq K := by
  rw [glTrivClass_def]; rfl

private lemma glTrivClass_cast {Fq : Type u} [Field Fq] {K : Type v} [Field K]
    {m n : ℕ} (h : m = n) :
    h ▸ glTrivClass Fq K m = glTrivClass Fq K n := by
  subst h; rfl

/-- The chosen representative of `glTrivClass Fq K n` is canonically isomorphic to the trivial
$1$-dimensional representation `𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))`. -/
noncomputable def glTrivClassReprIso (Fq : Type u) [Field Fq] (K : Type v) [Field K] (n : ℕ) :
    (glTrivClass Fq K n).repr ≅ 𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)) :=
  let _ := simple_tensorUnit_fdRep K (Matrix.GeneralLinearGroup (Fin n) Fq)
  TauCeti.SimpleClasses.classOfReprIso _

/-- Harish-Chandra parabolic restriction ${}^*R_{a,b}^{a+b}(\mathbf{1}_{a+b})$ of the trivial
representation is canonically isomorphic to $\mathbf{1}_a \boxtimes \mathbf{1}_b$. -/
noncomputable def glParabolicResTensorUnitIso (Fq : Type u) [CommRing Fq]
    (K : Type v) [Field K] (a b : ℕ) :
    glParabolicRes Fq (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq))) ≅
      outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) := by
  let W := 𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq))
  let P := glParabolic Fq a b
  let U := (glUnipotentRadical Fq a b).subgroupOf P
  let W_P := Subgroup.resFDRep P W
  have hinv : Representation.invariants (W_P.ρ.comp U.subtype) = ⊤ := by
    rw [eq_top_iff]; intro v _ u
    let v' : W.V := v
    change W.ρ (u.val : Matrix.GeneralLinearGroup (Fin (a + b)) Fq) v' = v'
    rw [FDRep.tensorUnit_ρ, LinearMap.id_apply]
  let eCarrier : glParabolicRes Fq W ≃ₗ[K]
      outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :=
    ((LinearEquiv.ofEq _ _ hinv).trans Submodule.topEquiv).trans
      ((TensorProduct.lid K K).symm : K ≃ₗ[K] TensorProduct K K K)
  refine LinearEquiv.toFDRepIso eCarrier fun p x ↦ ?_
  have hl : (glParabolicRes Fq W).ρ p x = x := Subtype.ext <| by
    let x₁ : W.V := x.val
    change W.ρ (glLeviInl Fq a b p).val x₁ = x₁
    rw [FDRep.tensorUnit_ρ, LinearMap.id_apply]
  have hr : ∀ y : outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))),
      (outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))).ρ p y = y := fun y ↦ by
    let y' : TensorProduct K
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))).V
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))).V := y
    rw [FDRep.of_ρ']
    change Representation.externalTensor
      (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))).ρ
      (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))).ρ p y' = y'
    rw [Representation.externalTensor_apply, FDRep.tensorUnit_ρ, FDRep.tensorUnit_ρ,
      TensorProduct.map_id, LinearMap.id_apply]
  rw [hl, hr]

private lemma nonempty_iso_outerTensor_tensorUnit_iff (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {a b : ℕ}
    (ω₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ω₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :
    Nonempty (outerTensor ω₁.repr ω₂.repr ≅
      outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))) ↔
      ω₁ = glTrivClass Fq K a ∧ ω₂ = glTrivClass Fq K b := by
  let _ := simple_tensorUnit_fdRep K (Matrix.GeneralLinearGroup (Fin a) Fq)
  let _ := simple_tensorUnit_fdRep K (Matrix.GeneralLinearGroup (Fin b) Fq)
  let _ := simple_outerTensor ω₁.repr ω₂.repr
  let _ := simple_outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))
  have h1 := outerTensorSimpleEquiv_repr_iso (K := K) (ω₁, ω₂)
  have h2 := outerTensorSimpleEquiv_repr_iso (K := K) (glTrivClass Fq K a, glTrivClass Fq K b)
  let e1a := glTrivClassReprIso Fq K a
  let e1b := glTrivClassReprIso Fq K b
  let e1 : outerTensor (glTrivClass Fq K a).repr (glTrivClass Fq K b).repr ≅
      outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
        (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :=
    ((FDRep.isoToEquiv e1a).externalTensor (FDRep.isoToEquiv e1b)).toFDRepIso
  rcases h1 with ⟨i1⟩
  rcases h2 with ⟨i2⟩
  have heq : Nonempty (outerTensor ω₁.repr ω₂.repr ≅
        outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
          (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))) ↔
      outerTensorSimpleEquiv K (Matrix.GeneralLinearGroup (Fin a) Fq)
          (Matrix.GeneralLinearGroup (Fin b) Fq) (ω₁, ω₂) =
        outerTensorSimpleEquiv K (Matrix.GeneralLinearGroup (Fin a) Fq)
          (Matrix.GeneralLinearGroup (Fin b) Fq) (glTrivClass Fq K a, glTrivClass Fq K b) := by
    rw [TauCeti.SimpleClasses.eq_iff_nonempty_iso]
    exact ⟨fun ⟨f⟩ ↦ ⟨i1 ≪≫ f ≪≫ e1.symm ≪≫ i2.symm⟩,
      fun ⟨g⟩ ↦ ⟨i1.symm ≪≫ g ≪≫ i2 ≪≫ e1⟩⟩
  rw [heq, (outerTensorSimpleEquiv K _ _).injective.eq_iff, Prod.mk.injEq]

/-- Frobenius reciprocity for trivial simple classes:
$m_{\mathrm{GL}}(\omega_1, \omega_2; \mathbf{1}_{a+b}) = 1$ if $\omega_1 = \mathbf{1}_a$ and
$\omega_2 = \mathbf{1}_b$, and $0$ otherwise. -/
theorem glMult_glTrivClass (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {a b : ℕ}
    [DecidableEq (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))]
    [DecidableEq (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))]
    (ω₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ω₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :
    glMult Fq K ω₁ ω₂ (glTrivClass Fq K (a + b)) =
      if ω₁ = glTrivClass Fq K a ∧ ω₂ = glTrivClass Fq K b then 1 else 0 := by
  classical
  let _ := simple_tensorUnit_fdRep K (Matrix.GeneralLinearGroup (Fin a) Fq)
  let _ := simple_tensorUnit_fdRep K (Matrix.GeneralLinearGroup (Fin b) Fq)
  let _ := simple_outerTensor ω₁.repr ω₂.repr
  let _ := simple_outerTensor (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))
  rw [glMult_def, finrank_hom_iso_right (glTrivClassReprIso Fq K (a + b)),
    finrank_hom_glParabolicInd, finrank_hom_iso_right (glParabolicResTensorUnitIso Fq K a b),
    FDRep.finrank_hom_simple_simple, nonempty_iso_outerTensor_tensorUnit_iff]
  split_ifs <;> rfl

/-- The parabolic induction multiplicity $m_{\mathrm{GL}}(\omega_1, \omega_2; \mathbf{1}_{a+b})$
equals $1$ if and only if $\omega_1 = \mathbf{1}_a$ and $\omega_2 = \mathbf{1}_b$. -/
theorem glMult_glTrivClass_eq_one_iff (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {a b : ℕ}
    (ω₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ω₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :
    glMult Fq K ω₁ ω₂ (glTrivClass Fq K (a + b)) = 1 ↔
      ω₁ = glTrivClass Fq K a ∧ ω₂ = glTrivClass Fq K b := by
  classical
  rw [glMult_glTrivClass]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false id h

/-- The parabolic induction multiplicity $m_{\mathrm{GL}}(\omega_1, \omega_2; \mathbf{1}_{a+b})$
is nonzero if and only if $\omega_1 = \mathbf{1}_a$ and $\omega_2 = \mathbf{1}_b$. -/
theorem glMult_glTrivClass_ne_zero_iff (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {a b : ℕ}
    (ω₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ω₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :
    glMult Fq K ω₁ ω₂ (glTrivClass Fq K (a + b)) ≠ 0 ↔
      ω₁ = glTrivClass Fq K a ∧ ω₂ = glTrivClass Fq K b := by
  classical
  rw [glMult_glTrivClass]
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (not_not.mpr rfl) h

end TrivialClass

/-! ### Degree-1 trivial cuspidal primitive and complete generator identification -/

section TrivialPrimitive

private lemma glPSHAlgebra_structConst_eq_glMult {Fq : Type u} [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K] {a b c : ℕ} (h : c = a + b)
    (α : (glPSHAlgebra Fq K).Ω a) (β : (glPSHAlgebra Fq K).Ω b)
    (γ : (glPSHAlgebra Fq K).Ω c) :
    (glPSHAlgebra Fq K).structConst ⟨a, α⟩ ⟨b, β⟩ ⟨c, γ⟩ =
      glMult Fq K α β (h ▸ (γ : TauCeti.SimpleClasses
        (FDRep K (Matrix.GeneralLinearGroup (Fin c) Fq)))) := by
  rw [(glPSHAlgebra Fq K).structConst_eq_mult h.symm α β γ, glPSHAlgebra_mult]
  subst h; rfl

/-- Every degree-$1$ simple class of $\mathrm{GL}_1(\mathbb{F}_q)$, and in particular
`glTrivClass Fq K 1`, is primitive in `glPSHAlgebra Fq K`. -/
theorem isPrimitive_glTrivClass_one (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (glPSHAlgebra Fq K).IsPrimitive ⟨1, glTrivClass Fq K 1⟩ := by
  refine ⟨le_rfl, fun a b ha hb α β ↦ ?_⟩
  exact (glPSHAlgebra Fq K).structConst_eq_zero_of_ne (by dsimp; omega)

/-- For $d \ge 2$, the trivial representation class `glTrivClass Fq K d` is not primitive in
`glPSHAlgebra Fq K`, since it occurs in $R_{1, d-1}^d(\mathbf{1}_1 \boxtimes \mathbf{1}_{d-1})$. -/
theorem not_isPrimitive_glTrivClass_of_two_le (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {d : ℕ} (hd : 2 ≤ d) :
    ¬ (glPSHAlgebra Fq K).IsPrimitive ⟨d, glTrivClass Fq K d⟩ := by
  intro hp
  let P := glPSHAlgebra Fq K
  let c1 : P.Ω 1 := glTrivClass Fq K 1
  let cd1 : P.Ω (d - 1) := glTrivClass Fq K (d - 1)
  let cd : P.Ω d := glTrivClass Fq K d
  have h0 : P.structConst ⟨1, c1⟩ ⟨d - 1, cd1⟩ ⟨d, cd⟩ = 0 :=
    hp.2 1 (d - 1) Nat.one_pos (by omega) c1 cd1
  have hsc := glPSHAlgebra_structConst_eq_glMult (by omega : d = 1 + (d - 1)) c1 cd1 cd
  change P.structConst ⟨1, c1⟩ ⟨d - 1, cd1⟩ ⟨d, cd⟩ =
    glMult Fq K (glTrivClass Fq K 1) (glTrivClass Fq K (d - 1))
      ((by omega : d = 1 + (d - 1)) ▸ glTrivClass Fq K d) at hsc
  rw [hsc, glTrivClass_cast (by omega : d = 1 + (d - 1)),
    (glMult_glTrivClass_eq_one_iff Fq K _ _).mpr ⟨rfl, rfl⟩] at h0
  omega

/-- The canonical degree-$1$ primitive `glTrivPrim Fq K` corresponding to the trivial character
`glTrivClass Fq K 1` of $\mathrm{GL}_1(\mathbb{F}_q)$. -/
@[expose] noncomputable def glTrivPrim (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (glPSHAlgebra Fq K).Primitive :=
  ⟨⟨1, glTrivClass Fq K 1⟩, isPrimitive_glTrivClass_one Fq K⟩

/-- Underlying graded basis element of `glTrivPrim Fq K`. -/
@[simp, grind =]
lemma coe_glTrivPrim (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (glTrivPrim Fq K).val = ⟨1, glTrivClass Fq K 1⟩ := rfl

/-- Every trivial class `glTrivClass Fq K k` ($k \in \mathbb{N}$) is purely supported on the
degree-$1$ trivial primitive `glTrivPrim Fq K`. -/
theorem isPurePrim_glTrivClass (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ) :
    (glPSHAlgebra Fq K).IsPurePrim (glTrivPrim Fq K) ⟨k, glTrivClass Fq K k⟩ := by
  let P := glPSHAlgebra Fq K
  rw [P.isPurePrim_iff]
  intro ρ hne
  by_contra hadj
  obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.mpr hadj
  have hsum : ρ.val.1 + τ.1 = k := add_deg_eq_of_mem_support_adj hτ
  rw [Finsupp.mem_support_iff, P.adj_ofBasis_apply] at hτ
  rcases ρ with ⟨⟨d, ω⟩, hω⟩
  rcases τ with ⟨b, η⟩
  dsimp only at hsum
  let ω' : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin d) Fq)) := ω
  let η' : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)) := η
  let ck : P.Ω k := glTrivClass Fq K k
  have hsc := glPSHAlgebra_structConst_eq_glMult hsum.symm ω η ck
  change P.structConst ⟨d, ω⟩ ⟨b, η⟩ ⟨k, ck⟩ =
    glMult Fq K ω' η' (hsum.symm ▸ glTrivClass Fq K k) at hsc
  have hm_ne : glMult Fq K ω' η' (glTrivClass Fq K (d + b)) ≠ 0 := by
    rw [← glTrivClass_cast hsum.symm, ← hsc]
    exact Nat.cast_ne_zero.mp hτ
  have hω_triv : ω = (glTrivClass Fq K d : P.Ω d) :=
    ((glMult_glTrivClass_ne_zero_iff Fq K ω' η').mp hm_ne).1
  subst hω_triv
  have hd1 : d = 1 := by
    have h1 : 1 ≤ d := hω.1
    have h2 : ¬ 2 ≤ d := fun hd2 ↦ not_isPrimitive_glTrivClass_of_two_le Fq K hd2 hω
    omega
  subst hd1
  exact hne (Subtype.ext rfl)

/-- Canonical ordered primitive splitting `glTrivPrimSplit Fq K` of `glTrivPrim Fq K` oriented so
that its complete degree-$2$ constituent `.β` equals `glTrivClass Fq K 2`. -/
noncomputable def glTrivPrimSplit (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (glPSHAlgebra Fq K).PrimSplit (glTrivPrim Fq K) :=
  let s₀ := (glPSHAlgebra Fq K).defaultPrimSplit (glTrivPrim Fq K)
  let _ := Classical.dec (s₀.β = glTrivClass Fq K 2)
  if s₀.β = glTrivClass Fq K 2 then s₀ else s₀.swap

/-- Definitional formula for `glTrivPrimSplit Fq K` as the orientation-adjusted default primitive
splitting of `glTrivPrim Fq K`. -/
lemma glTrivPrimSplit_def (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    glTrivPrimSplit Fq K =
      let s₀ := (glPSHAlgebra Fq K).defaultPrimSplit (glTrivPrim Fq K)
      let _ := Classical.dec (s₀.β = glTrivClass Fq K 2)
      if s₀.β = glTrivClass Fq K 2 then s₀ else s₀.swap := by
  dsimp only [glTrivPrimSplit]

private lemma glTrivClass_two_eq_alpha_or_beta (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (s₀ : (glPSHAlgebra Fq K).PrimSplit (glTrivPrim Fq K)) :
    glTrivClass Fq K 2 = s₀.α ∨ glTrivClass Fq K 2 = s₀.β := by
  let P := glPSHAlgebra Fq K
  let c1 : P.Ω 1 := glTrivClass Fq K 1
  let c2 : P.Ω 2 := glTrivClass Fq K 2
  have hsc := glPSHAlgebra_structConst_eq_glMult (rfl : 2 = 1 + 1) c1 c1 c2
  change P.structConst ⟨1, c1⟩ ⟨1, c1⟩ ⟨2, c2⟩ =
    glMult Fq K (glTrivClass Fq K 1) (glTrivClass Fq K 1) (glTrivClass Fq K 2) at hsc
  have h1 : P.inner (P.ofBasis (glTrivPrim Fq K).val ^ 2)
      (P.ofBasis ⟨2, glTrivClass Fq K 2⟩) = 1 := by
    rw [sq, P.inner_ofBasis_right, P.ofBasis_mul_apply]
    change (P.structConst ⟨1, c1⟩ ⟨1, c1⟩ ⟨2, c2⟩ : ℤ) = 1
    rw [hsc, (glMult_glTrivClass_eq_one_iff Fq K _ _).mpr ⟨rfl, rfl⟩, Nat.cast_one]
  rw [s₀.sq_eq, map_add, AddMonoidHom.add_apply, P.inner_ofBasis_ofBasis,
    P.inner_ofBasis_ofBasis] at h1
  by_cases hα : (⟨2 * (glTrivPrim Fq K).val.1, s₀.α⟩ : Σ n, P.Ω n) = ⟨2, glTrivClass Fq K 2⟩
  · exact Or.inl (eq_of_heq (Sigma.mk.inj hα).2).symm
  · by_cases hβ : (⟨2 * (glTrivPrim Fq K).val.1, s₀.β⟩ : Σ n, P.Ω n) = ⟨2, glTrivClass Fq K 2⟩
    · exact Or.inr (eq_of_heq (Sigma.mk.inj hβ).2).symm
    · rw [ite_eq_right hα, ite_eq_right hβ] at h1; omega

/-- The complete degree-$2$ constituent `(glTrivPrimSplit Fq K).β` equals `glTrivClass Fq K 2`. -/
@[simp, grind =]
theorem glTrivPrimSplit_β (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (glTrivPrimSplit Fq K).β = glTrivClass Fq K 2 := by
  dsimp only [glTrivPrimSplit]
  split_ifs with hβ
  · exact hβ
  · rw [PrimSplit.swap_β]
    exact ((glTrivClass_two_eq_alpha_or_beta Fq K _).resolve_right (Ne.symm hβ)).symm

private lemma adj_glTrivPrimSplit_α_ofBasis_glTrivClass (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ) :
    (glPSHAlgebra Fq K).adj
        ((glPSHAlgebra Fq K).ofBasis ⟨2 * (glTrivPrim Fq K).val.1, (glTrivPrimSplit Fq K).α⟩)
        ((glPSHAlgebra Fq K).ofBasis ⟨k, glTrivClass Fq K k⟩) = 0 := by
  let P := glPSHAlgebra Fq K
  let s := glTrivPrimSplit Fq K
  by_contra hne
  obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hsum : 2 + τ.1 = k := add_deg_eq_of_mem_support_adj hτ
  rw [Finsupp.mem_support_iff, P.adj_ofBasis_apply] at hτ
  rcases τ with ⟨b, η⟩
  dsimp only at hsum
  let sα : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin 2) Fq)) := s.α
  let sα' : P.Ω 2 := s.α
  let η' : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)) := η
  let ck : P.Ω k := glTrivClass Fq K k
  have hsc := glPSHAlgebra_structConst_eq_glMult hsum.symm sα' η ck
  change P.structConst ⟨2, sα'⟩ ⟨b, η⟩ ⟨k, ck⟩ =
    glMult Fq K sα η' (hsum.symm ▸ glTrivClass Fq K k) at hsc
  have hm_ne : glMult Fq K sα η' (glTrivClass Fq K (2 + b)) ≠ 0 := by
    rw [← glTrivClass_cast hsum.symm, ← hsc]
    exact Nat.cast_ne_zero.mp hτ
  have hα_eq : s.α = glTrivClass Fq K 2 :=
    ((glMult_glTrivClass_ne_zero_iff Fq K sα η').mp hm_ne).1
  exact s.ne (hα_eq.trans (glTrivPrimSplit_β Fq K).symm)

/-- Under `glTrivPrimSplit Fq K`, the $k$-th complete generator basis element is the trivial
representation class `glTrivClass Fq K k` (transported along `k * 1 = k`). -/
theorem compBasis_glTrivPrimSplit (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ) :
    compBasis (glTrivPrimSplit Fq K) k = (Nat.mul_one k).symm ▸ glTrivClass Fq K k := by
  have hcast : (⟨k * 1, (Nat.mul_one k).symm ▸ glTrivClass Fq K k⟩ :
        Σ n, (glPSHAlgebra Fq K).Ω n) = ⟨k, glTrivClass Fq K k⟩ := by
    have h : ∀ {m : ℕ} (hm : k = m),
        (⟨m, hm ▸ glTrivClass Fq K k⟩ : Σ n, (glPSHAlgebra Fq K).Ω n) =
          ⟨k, glTrivClass Fq K k⟩ := by
      rintro _ rfl; rfl
    exact h (Nat.mul_one k).symm
  have hp : (glPSHAlgebra Fq K).IsPurePrim (glTrivPrim Fq K)
      ⟨k * 1, (Nat.mul_one k).symm ▸ glTrivClass Fq K k⟩ := by
    rw [hcast]
    exact isPurePrim_glTrivClass Fq K k
  have hα : (glPSHAlgebra Fq K).adj
      ((glPSHAlgebra Fq K).ofBasis ⟨2 * (glTrivPrim Fq K).val.1, (glTrivPrimSplit Fq K).α⟩)
      ((glPSHAlgebra Fq K).ofBasis ⟨k * 1, (Nat.mul_one k).symm ▸ glTrivClass Fq K k⟩) = 0 := by
    rw [hcast]
    exact adj_glTrivPrimSplit_α_ofBasis_glTrivClass Fq K k
  exact (eq_compBasis_of_isPurePrim (glTrivPrimSplit Fq K) hp hα).symm

/-- Under `glTrivPrimSplit Fq K`, the $k$-th complete generator `compGen (glTrivPrimSplit Fq K) k`
equals the basis element of `glTrivClass Fq K k` in `(glPSHAlgebra Fq K).Carrier`. -/
theorem compGen_glTrivPrimSplit (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ) :
    compGen (glTrivPrimSplit Fq K) k =
      (glPSHAlgebra Fq K).ofBasis ⟨k, glTrivClass Fq K k⟩ :=
  (eq_compGen_of_isPurePrim (glTrivPrimSplit Fq K) (isPurePrim_glTrivClass Fq K k)
    (Nat.mul_one k).symm (adj_glTrivPrimSplit_α_ofBasis_glTrivClass Fq K k)).symm

end TrivialPrimitive

/-! ### Global primitive splitting and Zelevinsky classification bijection -/

section ClassificationBijection

/-- Canonical global family `glPrimSplit Fq K` of ordered primitive splittings for
`glPSHAlgebra Fq K`, using `glTrivPrimSplit Fq K` at the trivial cuspidal primitive
`glTrivPrim Fq K` and `defaultPrimSplit` elsewhere. -/
noncomputable def glPrimSplit (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (ρ : (glPSHAlgebra Fq K).Primitive) : (glPSHAlgebra Fq K).PrimSplit ρ :=
  let _ := Classical.dec (ρ = glTrivPrim Fq K)
  if h : ρ = glTrivPrim Fq K then h ▸ glTrivPrimSplit Fq K
  else (glPSHAlgebra Fq K).defaultPrimSplit ρ

/-- Definitional formula for `glPrimSplit Fq K`. -/
lemma glPrimSplit_def (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (ρ : (glPSHAlgebra Fq K).Primitive) :
    glPrimSplit Fq K ρ =
      let _ := Classical.dec (ρ = glTrivPrim Fq K)
      if h : ρ = glTrivPrim Fq K then h ▸ glTrivPrimSplit Fq K
      else (glPSHAlgebra Fq K).defaultPrimSplit ρ := by
  dsimp only [glPrimSplit]

/-- At `glTrivPrim Fq K`, `glPrimSplit Fq K` evaluates to `glTrivPrimSplit Fq K`. -/
@[simp, grind =]
theorem glPrimSplit_glTrivPrim (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    glPrimSplit Fq K (glTrivPrim Fq K) = glTrivPrimSplit Fq K := by
  dsimp only [glPrimSplit]
  exact dite_eq_left rfl

/-- Off `glTrivPrim Fq K`, `glPrimSplit Fq K` agrees with `defaultPrimSplit`. -/
theorem glPrimSplit_of_ne (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    {ρ : (glPSHAlgebra Fq K).Primitive} (hρ : ρ ≠ glTrivPrim Fq K) :
    glPrimSplit Fq K ρ = (glPSHAlgebra Fq K).defaultPrimSplit ρ := by
  dsimp only [glPrimSplit]
  exact dite_eq_right hρ

/-- **Zelevinsky's classification bijection**: canonical bijection between finitely supported
Young-diagram parameters of weighted degree $n$ and isomorphism classes of irreducible
representations of $\mathrm{GL}_n(\mathbb{F}_q)$. -/
noncomputable def glParamEquiv (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) :
    {lam : (glPSHAlgebra Fq K).Param // lam.deg = n} ≃
      TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)) :=
  PSHAlgebra.paramEquiv (glPrimSplit Fq K) n

/-- Definitional formula for `glParamEquiv` as `PSHAlgebra.paramEquiv` on `glPrimSplit`. -/
lemma glParamEquiv_def (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) :
    glParamEquiv Fq K n = PSHAlgebra.paramEquiv (glPrimSplit Fq K) n := by
  dsimp only [glParamEquiv]

/-- Inverse of `glParamEquiv`, assigning to each irreducible representation class of
$\mathrm{GL}_n(\mathbb{F}_q)$ its Zelevinsky Young-diagram parameter of degree $n$. -/
noncomputable def glParamOfSimple (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))) :
    {lam : (glPSHAlgebra Fq K).Param // lam.deg = n} :=
  (glParamEquiv Fq K n).symm ω

/-- Definitional formula for `glParamOfSimple` as `(glParamEquiv Fq K n).symm`. -/
lemma glParamOfSimple_def (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))) :
    glParamOfSimple Fq K ω = (glParamEquiv Fq K n).symm ω := by
  dsimp only [glParamOfSimple]

@[simp, grind =]
lemma glParamEquiv_glParamOfSimple (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))) :
    glParamEquiv Fq K n (glParamOfSimple Fq K ω) = ω :=
  (glParamEquiv Fq K n).apply_symm_apply ω

@[simp, grind =]
lemma glParamOfSimple_glParamEquiv (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ)
    (lam : {μ : (glPSHAlgebra Fq K).Param // μ.deg = n}) :
    glParamOfSimple Fq K (glParamEquiv Fq K n lam) = lam :=
  (glParamEquiv Fq K n).symm_apply_apply lam

/-- Basis embedding of `glParamEquiv Fq K n lam` as the evaluated Schur product
`lam.1.evalCarrier (glPrimSplit Fq K)`. -/
theorem ofBasis_glParamEquiv (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ)
    (lam : {μ : (glPSHAlgebra Fq K).Param // μ.deg = n}) :
    (glPSHAlgebra Fq K).ofBasis ⟨n, glParamEquiv Fq K n lam⟩ =
      lam.val.evalCarrier (glPrimSplit Fq K) :=
  PSHAlgebra.ofBasis_paramEquiv (glPrimSplit Fq K) n lam

/-- Product-of-Schur-elements expansion of `glParamEquiv Fq K n lam`. -/
theorem ofBasis_glParamEquiv_eq_prod (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ)
    (lam : {μ : (glPSHAlgebra Fq K).Param // μ.deg = n}) :
    (glPSHAlgebra Fq K).ofBasis ⟨n, glParamEquiv Fq K n lam⟩ =
      ∏ ρ ∈ lam.val.support, schurElem (glPrimSplit Fq K ρ) (lam.val ρ) :=
  (ofBasis_glParamEquiv Fq K n lam).trans (lam.val.evalCarrier_def (glPrimSplit Fq K))

/-- Basis factorization of an arbitrary irreducible representation class `ω` via its Zelevinsky
parameter `glParamOfSimple Fq K ω`. -/
theorem ofBasis_glParamOfSimple (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))) :
    (glPSHAlgebra Fq K).ofBasis ⟨n, ω⟩ =
      (glParamOfSimple Fq K ω).val.evalCarrier (glPrimSplit Fq K) := by
  conv_lhs => rw [← glParamEquiv_glParamOfSimple Fq K ω]
  exact ofBasis_glParamEquiv Fq K n (glParamOfSimple Fq K ω)

end ClassificationBijection

/-! ### Half-identity parabolic invariants criterion and top-row deletion -/

section InvariantsAndTopRowDeletion

private lemma finrank_hom_res_glCast {Fq : Type u} [Field Fq] {K : Type v} [Field K]
    {a b : ℕ} (hab : a = b)
    (X : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))
    (Y : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)) :
    Module.finrank K (X ⟶ (Action.res (FGModuleCat K) (glCast hab).toMonoidHom).obj Y) =
      Module.finrank K (X ⟶ hab.symm ▸ Y) := by
  subst hab
  have hid : (Action.res (FGModuleCat K) (glCast (R := Fq) rfl).toMonoidHom).obj Y = Y := by
    cases Y; rfl
  rw [hid]

private lemma cast_simpleClasses_repr {Fq : Type u} [Field Fq] {K : Type v} [Field K]
    {a b : ℕ} (h : b = a)
    (ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :
    h ▸ ω.repr = (h ▸ ω).repr := by
  subst h; rfl

private lemma glMult_tensorUnit_left_eq (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] {k m : ℕ} (hk : k ≤ m)
    (V : FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)) [Simple V]
    (W : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m - k)) Fq))) :
    Module.finrank K
        (glParabolicInd Fq (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq))) W.repr ⟶
          (Action.res (FGModuleCat K) (glCast (Nat.add_sub_of_le hk)).toMonoidHom).obj V) =
      glMult Fq K (glTrivClass Fq K k) W
        ((Nat.add_sub_of_le hk).symm ▸ TauCeti.SimpleClasses.classOf V) := by
  let hkm : k + (m - k) = m := Nat.add_sub_of_le hk
  have hchar : (glParabolicInd Fq (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq)))
        W.repr).character =
      (glParabolicInd Fq (glTrivClass Fq K k).repr W.repr).character := by
    let _ : Fintype (Matrix.GeneralLinearGroup (Fin (k + (m - k))) Fq) := Fintype.ofFinite _
    let _ : DecidablePred (· ∈ glParabolic Fq k (m - k)) := Classical.decPred _
    funext g
    rw [character_glParabolicInd, character_glParabolicInd]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [congrFun (FDRep.char_iso (glTrivClassReprIso Fq K k)) _]
    · rfl
  rcases FDRep.nonempty_iso_of_character_eq _ _ hchar with ⟨eInd⟩
  rw [finrank_hom_iso_left eInd, glMult_def]
  have eV : V ≅ (TauCeti.SimpleClasses.classOf V).repr :=
    (TauCeti.SimpleClasses.classOfReprIso V).symm
  rw [finrank_hom_iso_right ((Action.res (FGModuleCat K) (glCast hkm).toMonoidHom).mapIso eV),
    finrank_hom_res_glCast hkm, cast_simpleClasses_repr hkm.symm]

/-- **Zelevinsky's half-identity parabolic invariants criterion**: for $0 \le k \le m$ and any
simple $K$-representation $V$ of $\mathrm{GL}_m(\mathbb{F}_q)$, the invariants of $V$ under the
left half-identity parabolic subgroup $P_{k, m-k}^{\mathrm{left}}$ vanish if and only if the
top row length of the Young diagram assigned to the trivial primitive `glTrivPrim Fq K` in the
Zelevinsky parameter of $V$ is strictly less than $k$. -/
theorem invariants_glLeftParabolic_eq_bot_iff_rowLen_lt (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {k m : ℕ} (hk : k ≤ m)
    (V : FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)) [Simple V] :
    Representation.invariants
        (V.ρ.comp ((glLeftParabolic Fq k (m - k)).map
          (glCast (Nat.add_sub_of_le hk)).toMonoidHom).subtype) = ⊥ ↔
      ((glParamOfSimple Fq K (TauCeti.SimpleClasses.classOf V)).val
        (glTrivPrim Fq K)).rowLen 0 < k := by
  let P := glPSHAlgebra Fq K
  let ωV := TauCeti.SimpleClasses.classOf V
  let lam := glParamOfSimple Fq K ωV
  have hkm : k + (m - k) = m := Nat.add_sub_of_le hk
  rw [invariants_glLeftParabolic_eq_bot_iff Fq K hk V]
  simp_rw [glMult_tensorUnit_left_eq Fq K hk V]
  have hadj_iff :
      (∀ W : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m - k)) Fq)),
        glMult Fq K (glTrivClass Fq K k) W (hkm.symm ▸ ωV) = 0) ↔
      P.adj (compGen (glPrimSplit Fq K (glTrivPrim Fq K)) k) (P.ofBasis ⟨m, ωV⟩) = 0 := by
    rw [glPrimSplit_glTrivPrim, compGen_glTrivPrimSplit]
    constructor
    · intro h
      refine Finsupp.ext fun β ↦ ?_
      rw [P.adj_ofBasis_apply, FunLike.coe_zero, Pi.zero_apply]
      rcases β with ⟨b, W⟩
      by_cases hb : k + b = m
      · have hbm : b = m - k := by omega
        subst hbm
        let ck : P.Ω k := glTrivClass Fq K k
        let ωV' : P.Ω m := ωV
        have hsc : (P.structConst ⟨k, ck⟩ ⟨m - k, W⟩ ⟨m, ωV'⟩ : ℤ) =
            (P.mult ck W (hkm.symm ▸ ωV') : ℤ) :=
          congrArg Nat.cast (P.structConst_eq_mult hkm ck W ωV')
        change (P.structConst ⟨k, ck⟩ ⟨m - k, W⟩ ⟨m, ωV'⟩ : ℤ) = 0
        rw [hsc]
        exact_mod_cast h W
      · rw [P.structConst_eq_zero_of_ne hb, Nat.cast_zero]
    · intro h0 W
      have hW := congrArg (fun z : P.Carrier ↦ z ⟨m - k, W⟩) h0
      let ck : P.Ω k := glTrivClass Fq K k
      let W' : P.Ω (m - k) := W
      let ωV' : P.Ω m := ωV
      have hsc : (P.structConst ⟨k, ck⟩ ⟨m - k, W'⟩ ⟨m, ωV'⟩ : ℤ) =
          (P.mult ck W' (hkm.symm ▸ ωV') : ℤ) :=
        congrArg Nat.cast (P.structConst_eq_mult hkm ck W' ωV')
      rw [P.adj_ofBasis_apply, FunLike.coe_zero, Pi.zero_apply] at hW
      change (P.structConst ⟨k, ck⟩ ⟨m - k, W'⟩ ⟨m, ωV'⟩ : ℤ) = 0 at hW
      rw [hsc] at hW
      exact_mod_cast hW
  rw [hadj_iff, ofBasis_glParamOfSimple Fq K ωV,
    adj_compGen_evalCarrier_eq_zero_iff (glPrimSplit Fq K) lam.val (glTrivPrim Fq K) k]

/-- Morphism-space form of Zelevinsky's half-identity parabolic invariants criterion: there are
no nonzero $P_{k, m-k}^{\mathrm{left}}$-equivariant morphisms from the trivial representation into
$V$ if and only if the top row of the `glTrivPrim`-diagram of $V$ has length $< k$. -/
theorem hom_one_glLeftParabolic_subsingleton_iff_rowLen_lt
    (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {k m : ℕ} (hk : k ≤ m)
    (V : FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)) [Simple V] :
    Subsingleton
        (𝟙_ (FDRep K ((glLeftParabolic Fq k (m - k)).map
            (glCast (Nat.add_sub_of_le hk)).toMonoidHom)) ⟶
          Subgroup.resFDRep ((glLeftParabolic Fq k (m - k)).map
            (glCast (Nat.add_sub_of_le hk)).toMonoidHom) V) ↔
      ((glParamOfSimple Fq K (TauCeti.SimpleClasses.classOf V)).val
        (glTrivPrim Fq K)).rowLen 0 < k := by
  let Psub := (glLeftParabolic Fq k (m - k)).map (glCast (Nat.add_sub_of_le hk)).toMonoidHom
  have heqv := (FDRep.tensorUnitHomEquivInvariants (Subgroup.resFDRep Psub V)).toEquiv
  rw [heqv.subsingleton_congr, Submodule.subsingleton_iff_eq_bot]
  exact invariants_glLeftParabolic_eq_bot_iff_rowLen_lt Fq K hk V

/-- Dimension-vanishing form of Zelevinsky's half-identity parabolic invariants criterion. -/
theorem finrank_invariants_glLeftParabolic_eq_zero_iff_rowLen_lt
    (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {k m : ℕ} (hk : k ≤ m)
    (V : FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)) [Simple V] :
    Module.finrank K
        (Representation.invariants
          (V.ρ.comp ((glLeftParabolic Fq k (m - k)).map
            (glCast (Nat.add_sub_of_le hk)).toMonoidHom).subtype)) = 0 ↔
      ((glParamOfSimple Fq K (TauCeti.SimpleClasses.classOf V)).val
        (glTrivPrim Fq K)).rowLen 0 < k := by
  rw [Submodule.finrank_eq_zero]
  exact invariants_glLeftParabolic_eq_bot_iff_rowLen_lt Fq K hk V

private lemma deg_eq_add_deg_erase {P : PSHAlgebra} (lam : P.Param) (ρ : P.Primitive) :
    lam.deg = ρ.val.1 * (lam ρ).card + (lam.erase ρ).deg := by
  rw [PSHAlgebra.Param.deg_def, PSHAlgebra.Param.deg_def, PSHAlgebra.Param.support_erase]
  have hcongr : ∑ σ ∈ lam.support.erase ρ, σ.val.1 * (lam.erase ρ σ).card =
      ∑ σ ∈ lam.support.erase ρ, σ.val.1 * (lam σ).card :=
    Finset.sum_congr rfl fun σ hσ ↦ by
      rw [PSHAlgebra.Param.erase_of_ne lam (Finset.mem_erase.mp hσ).1]
  rw [hcongr]
  by_cases hρ : ρ ∈ lam.support
  · exact (Finset.add_sum_erase lam.support (fun σ ↦ σ.val.1 * (lam σ).card) hρ).symm
  · have hbot : lam ρ = ⊥ := not_not.mp (mt PSHAlgebra.Param.mem_support_iff.mpr hρ)
    rw [hbot, show (⊥ : YoungDiagram).card = 0 from rfl, mul_zero, zero_add,
      Finset.erase_eq_of_notMem hρ]

private lemma erase_update_self {P : PSHAlgebra} (lam : P.Param) (ρ : P.Primitive)
    (d : YoungDiagram) : (lam.update ρ d).erase ρ = lam.erase ρ := by
  apply DFunLike.coe_injective
  funext σ
  by_cases hσ : σ = ρ
  · subst hσ; simp
  · rw [PSHAlgebra.Param.erase_of_ne _ hσ, PSHAlgebra.Param.update_of_ne _ _ hσ,
      PSHAlgebra.Param.erase_of_ne _ hσ]

private lemma deg_update_add {P : PSHAlgebra} (lam : P.Param) (ρ : P.Primitive)
    (d : YoungDiagram) :
    (lam.update ρ d).deg + ρ.val.1 * (lam ρ).card = lam.deg + ρ.val.1 * d.card := by
  rw [deg_eq_add_deg_erase (lam.update ρ d) ρ, erase_update_self, PSHAlgebra.Param.update_self,
    deg_eq_add_deg_erase lam ρ]
  ring

private lemma rowLen_zero_le_card (d : YoungDiagram) : d.rowLen 0 ≤ d.card := by
  have := card_deleteTopRow d; omega

/-- The top row length of `lam (glTrivPrim Fq K)` is bounded above by the weighted degree
`lam.deg`. -/
theorem rowLen_zero_glTrivPrim_le_deg (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (lam : (glPSHAlgebra Fq K).Param) :
    (lam (glTrivPrim Fq K)).rowLen 0 ≤ lam.deg := by
  have h1 := deg_eq_add_deg_erase lam (glTrivPrim Fq K)
  have h2 : (glTrivPrim Fq K).val.1 = 1 := rfl
  have h3 := rowLen_zero_le_card (lam (glTrivPrim Fq K))
  rw [h2, one_mul] at h1
  omega

/-- Deleting the top row of `lam (glTrivPrim Fq K)` decreases `lam.deg` by
`(lam (glTrivPrim Fq K)).rowLen 0`. -/
theorem deg_update_deleteTopRow_glTrivPrim (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (lam : (glPSHAlgebra Fq K).Param) :
    (lam.update (glTrivPrim Fq K) (deleteTopRow (lam (glTrivPrim Fq K)))).deg =
      lam.deg - (lam (glTrivPrim Fq K)).rowLen 0 := by
  have h := deg_update_add lam (glTrivPrim Fq K) (deleteTopRow (lam (glTrivPrim Fq K)))
  have hdeg : (glTrivPrim Fq K).val.1 = 1 := rfl
  have hcard := card_deleteTopRow (lam (glTrivPrim Fq K))
  rw [hdeg, one_mul, one_mul] at h
  omega

/-- After deleting the top row of `lam (glTrivPrim Fq K)`, the new top row length is strictly
less than `lam.deg - m + 1`, where `m := lam.deg - (lam (glTrivPrim Fq K)).rowLen 0`. -/
theorem rowLen_zero_update_deleteTopRow_glTrivPrim_lt (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (lam : (glPSHAlgebra Fq K).Param) :
    ((lam.update (glTrivPrim Fq K) (deleteTopRow (lam (glTrivPrim Fq K))))
        (glTrivPrim Fq K)).rowLen 0 <
      lam.deg - (lam.deg - (lam (glTrivPrim Fq K)).rowLen 0) + 1 := by
  rw [PSHAlgebra.Param.update_self, rowLen_deleteTopRow]
  have hanti := (lam (glTrivPrim Fq K)).rowLen_anti 0 1 (Nat.zero_le 1)
  have hle := rowLen_zero_glTrivPrim_le_deg Fq K lam
  change (lam (glTrivPrim Fq K)).rowLen 1 ≤ (lam (glTrivPrim Fq K)).rowLen 0 at hanti
  rw [Nat.zero_add]
  omega

/-- **Top-row deletion bijection on parameters**: for any $m \le n$ and any parameter `lam'` of
degree $m$ satisfying `(lam' (glTrivPrim Fq K)).rowLen 0 < n - m + 1$, there exists a unique
degree-$n$ parameter `lam` whose `glTrivPrim`-diagram has top row length $n - m$ and whose
top-row deletion at `glTrivPrim Fq K` equals `lam'`. -/
theorem existsUnique_param_deleteTopRow_glTrivPrim (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {m n : ℕ} (hmn : m ≤ n)
    (lam' : (glPSHAlgebra Fq K).Param) (hdeg : lam'.deg = m)
    (hrow : (lam' (glTrivPrim Fq K)).rowLen 0 < n - m + 1) :
    ∃! lam : (glPSHAlgebra Fq K).Param,
      lam.deg = n ∧ (lam (glTrivPrim Fq K)).rowLen 0 = n - m ∧
        lam.update (glTrivPrim Fq K) (deleteTopRow (lam (glTrivPrim Fq K))) = lam' := by
  let ρ := glTrivPrim Fq K
  have hrow' : (lam' ρ).rowLen 0 ≤ n - m := Nat.lt_succ_iff.mp hrow
  let d₀ := YoungDiagram.consRow (n - m) (lam' ρ) hrow'
  let lam := lam'.update ρ d₀
  have hd₀_del : deleteTopRow d₀ = lam' ρ := by
    apply YoungDiagram.rowLen_injective
    funext i
    rw [rowLen_deleteTopRow, YoungDiagram.rowLen_consRow_succ]
  have hd₀_card : d₀.card = (lam' ρ).card + (n - m) := by
    have h := card_deleteTopRow d₀
    rw [hd₀_del, YoungDiagram.rowLen_consRow_zero] at h
    exact h.symm
  refine ⟨lam, ⟨?_, ?_, ?_⟩, fun μ ⟨hμ_deg, hμ_row, hμ_upd⟩ ↦ ?_⟩
  · have h := deg_update_add lam' ρ d₀
    have hρ : ρ.val.1 = 1 := rfl
    rw [hρ, one_mul, one_mul, hdeg, hd₀_card] at h
    dsimp only [lam]
    omega
  · dsimp only [lam, ρ, d₀]
    rw [PSHAlgebra.Param.update_self, YoungDiagram.rowLen_consRow_zero]
  · apply DFunLike.coe_injective
    funext σ
    by_cases hσ : σ = ρ
    · rw [hσ]
      dsimp only [lam, ρ]
      rw [PSHAlgebra.Param.update_self, PSHAlgebra.Param.update_self, hd₀_del]
    · dsimp only [lam]
      rw [PSHAlgebra.Param.update_of_ne _ _ hσ, PSHAlgebra.Param.update_of_ne _ _ hσ]
  · apply DFunLike.coe_injective
    funext σ
    by_cases hσ : σ = ρ
    · rw [hσ]
      apply YoungDiagram.rowLen_injective
      funext i
      rcases i with _ | i
      · dsimp only [lam, ρ, d₀]
        rw [PSHAlgebra.Param.update_self, YoungDiagram.rowLen_consRow_zero, hμ_row]
      · have hdel := congrArg (fun ν : (glPSHAlgebra Fq K).Param ↦ ν ρ) hμ_upd
        rw [PSHAlgebra.Param.update_self] at hdel
        dsimp only [lam, ρ, d₀] at hdel ⊢
        rw [PSHAlgebra.Param.update_self, YoungDiagram.rowLen_consRow_succ,
          ← rowLen_deleteTopRow, hdel]
    · have h := congrArg (fun ν : (glPSHAlgebra Fq K).Param ↦ ν σ) hμ_upd
      rw [PSHAlgebra.Param.update_of_ne _ _ hσ] at h
      dsimp only [lam]
      rw [PSHAlgebra.Param.update_of_ne _ _ hσ]
      exact h

end InvariantsAndTopRowDeletion

end RepresentationTheory.PSHAlgebra
