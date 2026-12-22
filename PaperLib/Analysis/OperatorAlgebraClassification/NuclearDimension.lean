module

public import PaperLib.Analysis.OperatorAlgebraClassification.ElliottClassification

import TauCeti.Analysis.CStarAlgebra.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order

/-!
# Nuclear Dimension, Approximate Unitary Equivalence, Tracial Quasidiagonality, and Canonical Models

Under standard Lean axioms, structural foundations for the Toms–Winter regularity conjecture,
Winter–Zacharias nuclear
dimension, approximate unitary equivalence of unital $*$-homomorphisms, Tikuisis–White–Winter
tracial quasidiagonality, topological covering dimension of extreme tracial boundaries, and
canonical algebraic/Elliott characterizations of $\mathcal{O}_2$, $\mathcal{Z}$, and irrational
rotation algebras $A_\theta$.

## Main declarations

- **Order-zero CP maps**: 
  `CompletelyPositiveMap.IsOrderZero` with closure laws (`isOrderZero_zero`, `isOrderZero_id`,
  `isOrderZero_ofNonUnitalStarAlgHom`, `comp_ofNonUnitalStarAlgHom`, `ofNonUnitalStarAlgHom_comp`,
  `isOrderZero_smul`), and separation witness `CompletelyPositiveMap.avgComplexProdCP`
  (`isContractive_avgComplexProdCP`, `not_isOrderZero_avgComplexProdCP`).
- **Nuclear dimension**: `CStarAlgebra.HasNuclearDimensionLe`,
  `CStarAlgebra.HasFiniteNuclearDimension`, monotonicity, `StarAlgEquiv` invariance, and
  dimension-$0$ base cases (`multiMatrixCStar`, `cstarMatrix`, `ℂ`).
- **Approximate unitary equivalence**: `CStarAlgebra.ApproxUnitaryEquiv`, equivalence relation
  (`refl`, `symm`, `trans`), composition laws (`comp_right`, `comp_left`), tracial invariance
  (`tracialState_eq`), and separation witness `not_approxUnitaryEquiv_id_swapProdStarAlgHom`.
- **Tracial quasidiagonality**: `CStarAlgebra.IsQuasidiagonalTracialState`,
  `CStarAlgebra.HasQuasidiagonalFaithfulTraces`, `StarAlgEquiv` invariance, and base cases
  (`cstarMatrix`, `ℂ`).
- **Covering dimension & extreme boundary**: `HasCoveringDimensionLe` (monotonicity,
  `Homeomorph` invariance, subsingleton base case, `[0, 1]` separation witness),
  `CStarAlgebra.TracialStateSpace.carrier`, `CStarAlgebra.HasCompactFiniteDimExtremeBoundary`,
  unique-trace base cases, and `StarAlgEquiv` invariance.
- **Canonical models & rotation rigidity**:
  `CStarAlgebra.isEmpty_tracialStateSpace_of_k0Unit_eq_zero`,
  `CStarAlgebra.IsCuntzO2GeneratorPair`, `CStarAlgebra.k0Unit_eq_zero_of_isCuntzO2GeneratorPair`,
  `CStarAlgebra.isCuntzO2GeneratorPair_evenShift_oddShift`, `CStarAlgebra.IsCuntzO2Algebra`,
  `CStarAlgebra.IsJiangSuAlgebra`, `CStarAlgebra.realSpanIntTheta`,
  `CStarAlgebra.realSpanIntTheta_eq_iff`, `CStarAlgebra.IsIrrationalRotationAlgebra`, and
  `CStarAlgebra.nonempty_elliottInvariantEquiv_irrationalRotation_iff`.
-/

@[expose] public section
noncomputable section

open TopologicalSpace
open scoped CStarAlgebra ComplexOrder NNReal Topology

/-! ### Order-Zero Completely Positive Maps -/

namespace CompletelyPositiveMap
section OrderZero
variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Pointwise evaluation of nonnegative real scalar multiplication on completely positive maps. -/
@[simp, grind =] theorem nnreal_smul_apply (c : ℝ≥0) (φ : A →CP B) (a : A) :
    (c • φ) a = ((c : ℝ) : ℂ) • φ a := rfl

/-- Scaling a contractive completely positive map by `c ≤ 1` preserves contractivity. -/
theorem IsContractive.smul {c : ℝ≥0} (hc : (c : ℝ) ≤ 1) {φ : A →CP B} (hφ : φ.IsContractive) :
    (c • φ).IsContractive := fun a ↦ by
  rw [nnreal_smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
  exact (mul_le_mul hc (hφ a) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- A completely positive map `φ : A →CP B` has *order zero* (Winter–Zacharias) if
`0 ≤ a`, `0 ≤ b`, and `a * b = 0` imply `φ a * φ b = 0`. -/
def IsOrderZero (φ : A →CP B) : Prop :=
  ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = 0 → φ a * φ b = 0

/-- Definitional unfolding of `CompletelyPositiveMap.IsOrderZero`. -/
theorem isOrderZero_def (φ : A →CP B) :
    φ.IsOrderZero = ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = 0 → φ a * φ b = 0 := rfl

/-- Characterization of `CompletelyPositiveMap.IsOrderZero` by orthogonality preservation on
positive elements. -/
@[grind =] theorem isOrderZero_iff {φ : A →CP B} :
    φ.IsOrderZero ↔ ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = 0 → φ a * φ b = 0 := Iff.rfl

/-- The zero completely positive map has order zero. -/
theorem isOrderZero_zero : (0 : A →CP B).IsOrderZero := fun _ _ _ _ _ ↦ by simp

/-- The identity completely positive map on `A` has order zero. -/
theorem isOrderZero_id : (PaperLib.Analysis.OperatorAlgebraClassification.id A).IsOrderZero :=
  fun _ _ _ _ hab ↦ hab

/-- Every non-unital $*$-homomorphism is order zero as a completely positive map. -/
theorem isOrderZero_ofNonUnitalStarAlgHom (π : A →⋆ₙₐ[ℂ] B) :
    (ofNonUnitalStarAlgHom π).IsOrderZero := fun a b _ _ hab ↦ by
  rw [ofNonUnitalStarAlgHom_apply, ofNonUnitalStarAlgHom_apply, ← map_mul, hab, map_zero]

/-- Precomposing an order-zero CP map with a non-unital $*$-homomorphism preserves order zero. -/
theorem IsOrderZero.comp_ofNonUnitalStarAlgHom {φ : B →CP C} (hφ : φ.IsOrderZero)
    (π : A →⋆ₙₐ[ℂ] B) : (PaperLib.Analysis.OperatorAlgebraClassification.comp φ
      (ofNonUnitalStarAlgHom π)).IsOrderZero := fun a b ha hb hab ↦
  hφ (π a) (π b) (map_nonneg (ofNonUnitalStarAlgHom π) ha)
    (map_nonneg (ofNonUnitalStarAlgHom π) hb) (by rw [← map_mul, hab, map_zero])

/-- Postcomposing an order-zero CP map with a non-unital $*$-homomorphism preserves order zero. -/
theorem IsOrderZero.ofNonUnitalStarAlgHom_comp (π : B →⋆ₙₐ[ℂ] C) {φ : A →CP B}
    (hφ : φ.IsOrderZero) : (PaperLib.Analysis.OperatorAlgebraClassification.comp
      (ofNonUnitalStarAlgHom π) φ).IsOrderZero := fun a b ha hb hab ↦ by
  rw [PaperLib.Analysis.OperatorAlgebraClassification.comp_apply,
    PaperLib.Analysis.OperatorAlgebraClassification.comp_apply, ofNonUnitalStarAlgHom_apply,
    ofNonUnitalStarAlgHom_apply,
    ← map_mul, hφ a b ha hb hab, map_zero]

/-- Positive scalar multiples of order-zero completely positive maps have order zero. -/
theorem isOrderZero_smul (c : ℝ≥0) {φ : A →CP B} (hφ : φ.IsOrderZero) :
    (c • φ).IsOrderZero := fun a b ha hb hab ↦ by
  rw [nnreal_smul_apply, nnreal_smul_apply, smul_mul_smul_comm, hφ a b ha hb hab, smul_zero]
end OrderZero

section SeparationWitness
/-- Averaging state `(x, y) ↦ (1 / 2) • (x + y)` on `ℂ × ℂ`: contractive CP yet not order zero. -/
def avgComplexProdCP : (ℂ × ℂ) →CP ℂ where
  toLinearMap :=
    { toFun p := (2 : ℂ)⁻¹ * (p.1 + p.2)
      map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
                          ring }
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    have hM' := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM
    intro v
    have h1 := (Prod.le_def.mp (hM' fun i ↦ (v i, 0))).1
    have h2 := (Prod.le_def.mp (hM' fun i ↦ (0, v i))).2
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star]
      at h1 h2
    have hsum : (∑ i : Fin k, ∑ j : Fin k,
        star (v i) * ((2 : ℂ)⁻¹ * ((M i j).1 + (M i j).2)) * v j) =
        (2 : ℂ)⁻¹ * ((∑ i : Fin k, ∑ j : Fin k, star (v i) * (M i j).1 * v j) +
          (∑ i : Fin k, ∑ j : Fin k, star (v i) * (M i j).2 * v j)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hhalf : (0 : ℂ) ≤ (2 : ℂ)⁻¹ :=
      (show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl) ▸
        Complex.zero_le_real.mpr (by positivity)
    exact hsum ▸ mul_nonneg hhalf (add_nonneg h1 h2)

/-- Definitional unfolding of `CompletelyPositiveMap.avgComplexProdCP`. -/
theorem avgComplexProdCP_def :
    ⇑avgComplexProdCP = fun p : ℂ × ℂ ↦ (2 : ℂ)⁻¹ * (p.1 + p.2) := rfl

/-- Pointwise evaluation of `CompletelyPositiveMap.avgComplexProdCP`. -/
@[simp, grind =] theorem avgComplexProdCP_apply (p : ℂ × ℂ) :
    avgComplexProdCP p = (2 : ℂ)⁻¹ * (p.1 + p.2) := rfl

/-- `avgComplexProdCP` is a contractive completely positive map. -/
theorem isContractive_avgComplexProdCP : avgComplexProdCP.IsContractive := by
  rw [isContractive_iff_norm_map_one_le,
    show avgComplexProdCP (1 : ℂ × ℂ) = 1 by change (2 : ℂ)⁻¹ * (1 + 1) = 1; ring, norm_one]

/-- Separation witness: `avgComplexProdCP` is c.c.p. yet fails `IsOrderZero` on `ℂ × ℂ`. -/
theorem not_isOrderZero_avgComplexProdCP : ¬ avgComplexProdCP.IsOrderZero := fun h ↦ by
  have h0 := h (1, 0) (0, 1) (Prod.le_def.mpr ⟨zero_le_one, le_rfl⟩)
    (Prod.le_def.mpr ⟨le_rfl, zero_le_one⟩) (Prod.ext (mul_zero 1) (zero_mul 1))
  simp only [avgComplexProdCP_apply, add_zero, zero_add, mul_one] at h0; norm_num at h0
end SeparationWitness
end CompletelyPositiveMap

/-! ### Winter–Zacharias Nuclear Dimension -/

namespace CStarAlgebra
section NuclearDimension
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A non-unital ordered $C^*$-algebra `A` has *Winter–Zacharias nuclear dimension at most `d`*
(`dim_nuc(A) ≤ d`) if every finite subset `G ⊆ A` can be approximated within `ε > 0` by a
`(d + 1)`-colored sum of c.c.p. order-zero factorizations through multi-matrix $C^*$-algebras. -/
def HasNuclearDimensionLe (d : ℕ) : Prop :=
  ∀ (G : Finset A) (ε : ℝ), 0 < ε →
    ∃ (m : Fin (d + 1) → ℕ) (c : ∀ i : Fin (d + 1), Fin (m i) → ℕ)
      (ψ : ∀ i : Fin (d + 1), A →CP CStarMatrix.MultiMatrixCStar (c i))
      (φ : ∀ i : Fin (d + 1), CStarMatrix.MultiMatrixCStar (c i) →CP A),
      (∀ i j, 1 ≤ c i j) ∧ (∀ i, (ψ i).IsContractive) ∧
      (∀ i, (φ i).IsContractive ∧ (φ i).IsOrderZero) ∧
      ∀ a ∈ G, ‖(∑ i : Fin (d + 1), φ i (ψ i a)) - a‖ < ε

/-- Definitional unfolding of `CStarAlgebra.HasNuclearDimensionLe`. -/
theorem hasNuclearDimensionLe_def (d : ℕ) : HasNuclearDimensionLe A d =
    ∀ (G : Finset A) (ε : ℝ), 0 < ε →
      ∃ (m : Fin (d + 1) → ℕ) (c : ∀ i : Fin (d + 1), Fin (m i) → ℕ)
        (ψ : ∀ i : Fin (d + 1), A →CP CStarMatrix.MultiMatrixCStar (c i))
        (φ : ∀ i : Fin (d + 1), CStarMatrix.MultiMatrixCStar (c i) →CP A),
        (∀ i j, 1 ≤ c i j) ∧ (∀ i, (ψ i).IsContractive) ∧
        (∀ i, (φ i).IsContractive ∧ (φ i).IsOrderZero) ∧
        ∀ a ∈ G, ‖(∑ i : Fin (d + 1), φ i (ψ i a)) - a‖ < ε := rfl

/-- Characterization of `CStarAlgebra.HasNuclearDimensionLe` by `(d + 1)`-colored order-zero
multi-matrix approximations. -/
@[grind =] theorem hasNuclearDimensionLe_iff {d : ℕ} : HasNuclearDimensionLe A d ↔
    ∀ (G : Finset A) (ε : ℝ), 0 < ε →
      ∃ (m : Fin (d + 1) → ℕ) (c : ∀ i : Fin (d + 1), Fin (m i) → ℕ)
        (ψ : ∀ i : Fin (d + 1), A →CP CStarMatrix.MultiMatrixCStar (c i))
        (φ : ∀ i : Fin (d + 1), CStarMatrix.MultiMatrixCStar (c i) →CP A),
        (∀ i j, 1 ≤ c i j) ∧ (∀ i, (ψ i).IsContractive) ∧
        (∀ i, (φ i).IsContractive ∧ (φ i).IsOrderZero) ∧
        ∀ a ∈ G, ‖(∑ i : Fin (d + 1), φ i (ψ i a)) - a‖ < ε := Iff.rfl

/-- A non-unital ordered $C^*$-algebra `A` has *finite nuclear dimension* if
`HasNuclearDimensionLe A d` holds for some `d : ℕ`. -/
def HasFiniteNuclearDimension : Prop := ∃ d : ℕ, HasNuclearDimensionLe A d

/-- Definitional unfolding of `CStarAlgebra.HasFiniteNuclearDimension`. -/
theorem hasFiniteNuclearDimension_def :
    HasFiniteNuclearDimension A = ∃ d : ℕ, HasNuclearDimensionLe A d := rfl

/-- Characterization of `CStarAlgebra.HasFiniteNuclearDimension` by existence of a finite bound. -/
@[grind =] theorem hasFiniteNuclearDimension_iff :
    HasFiniteNuclearDimension A ↔ ∃ d : ℕ, HasNuclearDimensionLe A d := Iff.rfl

variable {A}

/-- Any bound `HasNuclearDimensionLe A d` implies `HasFiniteNuclearDimension A`. -/
theorem HasNuclearDimensionLe.hasFiniteNuclearDimension {d : ℕ}
    (h : HasNuclearDimensionLe A d) : HasFiniteNuclearDimension A := ⟨d, h⟩

private theorem hasNuclearDimensionLe_succ {d : ℕ} (h : HasNuclearDimensionLe A d) :
    HasNuclearDimensionLe A (d + 1) := by
  intro G ε hε; obtain ⟨m, c, ψ, φ, hc, hψ, hφ, happrox⟩ := h G ε hε
  let m' : Fin (d + 2) → ℕ := Fin.cases 0 m
  let c' : ∀ i : Fin (d + 2), Fin (m' i) → ℕ :=
    Fin.cases (motive := fun i ↦ Fin (m' i) → ℕ) Fin.elim0 c
  let ψ' : ∀ i : Fin (d + 2), A →CP CStarMatrix.MultiMatrixCStar (c' i) :=
    Fin.cases (motive := fun i ↦ A →CP CStarMatrix.MultiMatrixCStar (c' i)) 0 ψ
  let φ' : ∀ i : Fin (d + 2), CStarMatrix.MultiMatrixCStar (c' i) →CP A :=
    Fin.cases (motive := fun i ↦ CStarMatrix.MultiMatrixCStar (c' i) →CP A) 0 φ
  refine ⟨m', c', ψ', φ', Fin.cases (fun j ↦ Fin.elim0 j) hc,
    Fin.cases CompletelyPositiveMap.isContractive_zero hψ,
    Fin.cases ⟨CompletelyPositiveMap.isContractive_zero, CompletelyPositiveMap.isOrderZero_zero⟩ hφ,
    fun a ha ↦ ?_⟩
  have hsum : (∑ i : Fin (d + 2), φ' i (ψ' i a)) = ∑ i : Fin (d + 1), φ i (ψ i a) := by
    rw [Fin.sum_univ_succ]; change (0 : A) + ∑ i : Fin (d + 1), φ i (ψ i a) = _; rw [zero_add]
  exact hsum ▸ happrox a ha

/-- Monotonicity of Winter–Zacharias nuclear dimension: `d₁ ≤ d₂` and `dim_nuc(A) ≤ d₁` imply
`dim_nuc(A) ≤ d₂`. -/
theorem HasNuclearDimensionLe.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasNuclearDimensionLe A d₁) : HasNuclearDimensionLe A d₂ :=
  Nat.le_induction h (fun _ _ ih ↦ hasNuclearDimensionLe_succ ih) d₂ hd

private theorem hasNuclearDimensionLe_of_equiv {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) {d : ℕ}
    (hA : HasNuclearDimensionLe A d) : HasNuclearDimensionLe B d := by
  classical
  intro G ε hε; obtain ⟨m, c, ψ, φ, hc, hψ, hφ, happrox⟩ := hA (G.image e.symm) ε hε
  let eCP : A →CP B := CompletelyPositiveMap.ofNonUnitalStarAlgHom e.toNonUnitalStarAlgHom
  let esCP : B →CP A := CompletelyPositiveMap.ofNonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom
  refine ⟨m, c, fun i ↦ PaperLib.Analysis.OperatorAlgebraClassification.comp (ψ i) esCP, fun i ↦
    PaperLib.Analysis.OperatorAlgebraClassification.comp eCP (φ i), hc,
    fun i ↦ (hψ i).comp (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _),
    fun i ↦ ⟨(CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp (hφ i).1,
      (hφ i).2.ofNonUnitalStarAlgHom_comp e.toNonUnitalStarAlgHom⟩, fun b hb ↦ ?_⟩
  have heq : (∑ i : Fin (d + 1), (PaperLib.Analysis.OperatorAlgebraClassification.comp eCP (φ i))
    ((PaperLib.Analysis.OperatorAlgebraClassification.comp (ψ i) esCP) b)) - b =
      e ((∑ i : Fin (d + 1), φ i (ψ i (e.symm b))) - e.symm b) := by
    rw [map_sub, map_sum, e.apply_symm_apply]; rfl
  rw [heq, StarAlgEquiv.norm_map]; exact happrox (e.symm b) (Finset.mem_image_of_mem e.symm hb)

/-- Nuclear dimension bounds are invariant under $*$-isomorphisms of non-unital $C^*$-algebras. -/
theorem _root_.StarAlgEquiv.hasNuclearDimensionLe_iff {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) (d : ℕ) :
    HasNuclearDimensionLe A d ↔ HasNuclearDimensionLe B d :=
  ⟨hasNuclearDimensionLe_of_equiv e, hasNuclearDimensionLe_of_equiv e.symm⟩

/-- Finite nuclear dimension is invariant under $*$-isomorphisms of non-unital $C^*$-algebras. -/
theorem _root_.StarAlgEquiv.hasFiniteNuclearDimension_iff {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) :
    HasFiniteNuclearDimension A ↔ HasFiniteNuclearDimension B :=
  exists_congr fun d ↦ e.hasNuclearDimensionLe_iff d

/-- Every multi-matrix $C^*$-algebra $\prod_{j=1}^m \mathrm{M}_{c_j}(\mathbb{C})$ ($c_j \ge 1$)
has nuclear dimension $0$. -/
theorem hasNuclearDimensionLe_zero_multiMatrixCStar {m : ℕ} {c : Fin m → ℕ}
    (hc : ∀ j, 1 ≤ c j) : HasNuclearDimensionLe (CStarMatrix.MultiMatrixCStar c) 0 :=
  fun _ _ hε ↦ ⟨fun _ ↦ m, fun _ ↦ c, fun _ ↦ PaperLib.Analysis.OperatorAlgebraClassification.id _,
    fun _ ↦ PaperLib.Analysis.OperatorAlgebraClassification.id _, fun _ j ↦ hc j,
    fun _ ↦ CompletelyPositiveMap.isContractive_id,
    fun _ ↦ ⟨CompletelyPositiveMap.isContractive_id, CompletelyPositiveMap.isOrderZero_id⟩,
    fun _ _ ↦ by simpa using hε⟩

/-- Every matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) has nuclear dimension $0$. -/
theorem hasNuclearDimensionLe_zero_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    HasNuclearDimensionLe (CStarMatrix (Fin k) (Fin k) ℂ) 0 := by
  let e : CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ]
      CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ k) :=
    { toFun := fun M _ ↦ M, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0],
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      map_star' := fun _ ↦ rfl }
  exact (e.hasNuclearDimensionLe_iff 0).mpr (hasNuclearDimensionLe_zero_multiMatrixCStar fun _ ↦ hk)

/-- $\mathbb{C}$ has nuclear dimension $0$. -/
theorem hasNuclearDimensionLe_zero_complex : HasNuclearDimensionLe ℂ 0 :=
  ((CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).hasNuclearDimensionLe_iff 0).mpr
    (hasNuclearDimensionLe_zero_cstarMatrix le_rfl)

/-- Every multi-matrix $C^*$-algebra ($c_j \ge 1$) has finite nuclear dimension. -/
theorem hasFiniteNuclearDimension_multiMatrixCStar {m : ℕ} {c : Fin m → ℕ}
    (hc : ∀ j, 1 ≤ c j) : HasFiniteNuclearDimension (CStarMatrix.MultiMatrixCStar c) :=
  (hasNuclearDimensionLe_zero_multiMatrixCStar hc).hasFiniteNuclearDimension

/-- Every matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) has finite nuclear
dimension. -/
theorem hasFiniteNuclearDimension_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    HasFiniteNuclearDimension (CStarMatrix (Fin k) (Fin k) ℂ) :=
  (hasNuclearDimensionLe_zero_cstarMatrix hk).hasFiniteNuclearDimension

/-- $\mathbb{C}$ has finite nuclear dimension. -/
theorem hasFiniteNuclearDimension_complex : HasFiniteNuclearDimension ℂ :=
  hasNuclearDimensionLe_zero_complex.hasFiniteNuclearDimension
end NuclearDimension

/-! ### Approximate Unitary Equivalence -/

section ApproxUnitaryEquivSection
variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- Two unital $*$-homomorphisms `φ, ψ : A →⋆ₐ[ℂ] B` are *approximately unitarily equivalent*
(`φ ≈_u ψ`) if on every finite `F ⊆ A` and `ε > 0` there exists `u : unitary B` with
`‖u * φ a * star u - ψ a‖ < ε` for all `a ∈ F`. -/
def ApproxUnitaryEquiv (φ ψ : A →⋆ₐ[ℂ] B) : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε →
    ∃ u : unitary B, ∀ a ∈ F, ‖(u : B) * φ a * star (u : B) - ψ a‖ < ε

/-- Definitional unfolding of `CStarAlgebra.ApproxUnitaryEquiv`. -/
theorem approxUnitaryEquiv_def (φ ψ : A →⋆ₐ[ℂ] B) : ApproxUnitaryEquiv φ ψ =
    ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ u : unitary B, ∀ a ∈ F, ‖(u : B) * φ a * star (u : B) - ψ a‖ < ε := rfl

/-- Characterization of `CStarAlgebra.ApproxUnitaryEquiv` by finite-subset unitary conjugation. -/
@[grind =] theorem approxUnitaryEquiv_iff {φ ψ : A →⋆ₐ[ℂ] B} : ApproxUnitaryEquiv φ ψ ↔
    ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ u : unitary B, ∀ a ∈ F, ‖(u : B) * φ a * star (u : B) - ψ a‖ < ε := Iff.rfl

private lemma norm_unitary_mul (u : unitary B) (x : B) : ‖(u : B) * x‖ = ‖x‖ := by
  have hsq : ‖(u : B) * x‖ * ‖(u : B) * x‖ = ‖x‖ * ‖x‖ := by
    rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, star_mul]
    congr 1
    simp only [mul_assoc, ← mul_assoc (star (u : B)), Unitary.star_mul_self_of_mem u.property,
      one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [sq, sq]; exact hsq)

private lemma norm_mul_unitary (u : unitary B) (x : B) : ‖x * (u : B)‖ = ‖x‖ := by
  rw [← norm_star, star_mul]
  simpa [norm_star] using norm_unitary_mul (star u) (star x)

/-- Reflexivity of approximate unitary equivalence. -/
theorem ApproxUnitaryEquiv.refl (φ : A →⋆ₐ[ℂ] B) : ApproxUnitaryEquiv φ φ :=
  fun _ _ hε ↦ ⟨1, fun _ _ ↦ by simpa using hε⟩

/-- Symmetry of approximate unitary equivalence. -/
theorem ApproxUnitaryEquiv.symm {φ ψ : A →⋆ₐ[ℂ] B} (h : ApproxUnitaryEquiv φ ψ) :
    ApproxUnitaryEquiv ψ φ := by
  intro F ε hε; obtain ⟨u, hu⟩ := h F ε hε; refine ⟨star u, fun a ha ↦ ?_⟩
  have hconj : ((star u : unitary B) : B) * ψ a * star ((star u : unitary B) : B) - φ a =
      ((star u : unitary B) : B) * (ψ a - (u : B) * φ a * star (u : B)) * (u : B) := by
    change star (u : B) * ψ a * star (star (u : B)) - φ a =
      star (u : B) * (ψ a - (u : B) * φ a * star (u : B)) * (u : B)
    rw [star_star, mul_sub, sub_mul]; congr 1
    simp only [mul_assoc, ← mul_assoc (star (u : B)) (u : B),
      Unitary.star_mul_self_of_mem u.property, one_mul, mul_one]
  rw [hconj, norm_mul_unitary u, norm_unitary_mul (star u), norm_sub_rev]; exact hu a ha

/-- Transitivity of approximate unitary equivalence. -/
theorem ApproxUnitaryEquiv.trans {φ ψ χ : A →⋆ₐ[ℂ] B}
    (h₁ : ApproxUnitaryEquiv φ ψ) (h₂ : ApproxUnitaryEquiv ψ χ) : ApproxUnitaryEquiv φ χ := by
  intro F ε hε; obtain ⟨u₁, hu₁⟩ := h₁ F (ε / 2) (half_pos hε)
  obtain ⟨u₂, hu₂⟩ := h₂ F (ε / 2) (half_pos hε); refine ⟨u₂ * u₁, fun a ha ↦ ?_⟩
  have hsplit : ((u₂ * u₁ : unitary B) : B) * φ a * star ((u₂ * u₁ : unitary B) : B) - χ a =
      (u₂ : B) * ((u₁ : B) * φ a * star (u₁ : B) - ψ a) * ((star u₂ : unitary B) : B) +
        ((u₂ : B) * ψ a * star (u₂ : B) - χ a) := by
    change ((u₂ : B) * (u₁ : B)) * φ a * star ((u₂ : B) * (u₁ : B)) - χ a =
      (u₂ : B) * ((u₁ : B) * φ a * star (u₁ : B) - ψ a) * star (u₂ : B) +
        ((u₂ : B) * ψ a * star (u₂ : B) - χ a)
    rw [star_mul]; simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [hsplit]
  have h1 : ‖(u₂ : B) * ((u₁ : B) * φ a * star (u₁ : B) - ψ a) * ((star u₂ : unitary B) : B)‖ <
      ε / 2 := by rw [norm_mul_unitary (star u₂), norm_unitary_mul u₂]; exact hu₁ a ha
  exact (norm_add_le _ _).trans_lt ((add_lt_add h1 (hu₂ a ha)).trans_eq (add_halves ε))

/-- Right composition preserves approximate unitary equivalence. -/
theorem ApproxUnitaryEquiv.comp_right {φ ψ : A →⋆ₐ[ℂ] B} (h : ApproxUnitaryEquiv φ ψ)
    (θ : C →⋆ₐ[ℂ] A) : ApproxUnitaryEquiv (φ.comp θ)
      (ψ.comp θ) := by
  classical
  intro F ε hε; obtain ⟨u, hu⟩ := h (F.image θ) ε hε
  exact ⟨u, fun c hc ↦ hu (θ c) (Finset.mem_image_of_mem θ hc)⟩

/-- Left composition preserves approximate unitary equivalence. -/
theorem ApproxUnitaryEquiv.comp_left (θ : B →⋆ₐ[ℂ] C) {φ ψ : A →⋆ₐ[ℂ] B}
    (h : ApproxUnitaryEquiv φ ψ) : ApproxUnitaryEquiv (θ.comp φ) (θ.comp ψ) := by
  intro F ε hε; obtain ⟨u, hu⟩ := h F ε hε
  let v : unitary C := ⟨θ u, Unitary.mem_iff.mpr
    ⟨by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem u.property, map_one],
     by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem u.property, map_one]⟩⟩
  refine ⟨v, fun a ha ↦ ?_⟩
  have hmap : (v : C) * (θ.comp φ) a * star (v : C) - (θ.comp ψ) a =
      θ ((u : B) * φ a * star (u : B) - ψ a) := by
    change θ u * θ (φ a) * star (θ u) - θ (ψ a) = _; rw [map_sub, map_mul, map_mul, map_star]
  rw [hmap]
  exact (NonUnitalStarAlgHom.norm_apply_le θ.toNonUnitalStarAlgHom _).trans_lt (hu a ha)

/-- Tracial invariance: approximately unitarily equivalent $*$-homomorphisms agree under every
tracial state on the codomain. -/
theorem ApproxUnitaryEquiv.tracialState_eq [PartialOrder B] [StarOrderedRing B]
    {φ ψ : A →⋆ₐ[ℂ] B} (h : ApproxUnitaryEquiv φ ψ) (τ : TracialStateSpace B) (a : A) :
    (τ : WeakDual ℂ B) (φ a) = (τ : WeakDual ℂ B) (ψ a) := by
  let f : B →L[ℂ] ℂ := (τ : WeakDual ℂ B)
  refine sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg _)))
  rw [zero_add]; let C : ℝ := ‖f‖ + 1
  have hC : 0 < C := by dsimp [C]; linarith [norm_nonneg f]
  obtain ⟨u, hu⟩ := h {a} (δ / C) (div_pos hδ hC)
  have htr : f ((u : B) * φ a * star (u : B)) = f (φ a) := by
    change (τ : WeakDual ℂ B) ((u : B) * φ a * star (u : B)) = (τ : WeakDual ℂ B) (φ a)
    rw [← TracialStateSpace.toPositiveLinearMap_apply,
      ← TracialStateSpace.toPositiveLinearMap_apply,
      τ.toPositiveLinearMap_isTracialState.map_mul_comm, ← mul_assoc,
      Unitary.star_mul_self_of_mem u.property, one_mul]
  change ‖f (φ a) - f (ψ a)‖ ≤ δ; rw [← htr, ← map_sub]
  calc ‖f ((u : B) * φ a * star (u : B) - ψ a)‖
      ≤ ‖f‖ * ‖(u : B) * φ a * star (u : B) - ψ a‖ := f.le_opNorm _
    _ ≤ C * ‖(u : B) * φ a * star (u : B) - ψ a‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
    _ ≤ C * (δ / C) := mul_le_mul_of_nonneg_left (hu a (Finset.mem_singleton_self a)).le hC.le
    _ = δ := mul_div_cancel₀ δ hC.ne'

/-- Separation witness on `ℂ × ℂ`: the identity and coordinate-swap $*$-automorphisms are not
approximately unitarily equivalent. -/
theorem not_approxUnitaryEquiv_id_swapProdStarAlgHom :
    ¬ ApproxUnitaryEquiv (StarAlgHom.id ℂ (ℂ × ℂ)) swapProdStarAlgHom := fun h ↦ by
  obtain ⟨u, hu⟩ := h {(1, 0)} (1 / 2) (by norm_num)
  have h1 : ‖(u : ℂ × ℂ) * (1, 0) * star (u : ℂ × ℂ) - (0, 1)‖ < 1 / 2 :=
    hu (1, 0) (Finset.mem_singleton_self _)
  have hcomm : (u : ℂ × ℂ) * (1, 0) * star (u : ℂ × ℂ) = (1, 0) := by
    rw [mul_assoc, mul_comm (1, 0), ← mul_assoc, Unitary.mul_star_self_of_mem u.property, one_mul]
  rw [hcomm] at h1
  have hnorm : ‖((1 : ℂ), (0 : ℂ)) - (0, 1)‖ = 1 := by
    change ‖((1 : ℂ) - 0, (0 : ℂ) - 1)‖ = 1; simp [Prod.norm_def]
  linarith
end ApproxUnitaryEquivSection

/-! ### Tracial Quasidiagonality -/

section QuasidiagonalTraces
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A tracial state `τ : TracialStateSpace A` is *quasidiagonal* (Tikuisis–White–Winter) if for
every finite `F ⊆ A` and `ε > 0` there exist `k ≥ 1` and a unital c.c.p. map `φ : A →CP M_k(ℂ)`
that is `ε`-multiplicative on `F` and pulls back `normalizedTrace k` within `ε` of `τ` on `F`. -/
def IsQuasidiagonalTracialState (τ : TracialStateSpace A) : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ),
      1 ≤ k ∧ φ.IsContractive ∧ φ 1 = 1 ∧
      (∀ a ∈ F, ∀ b ∈ F, ‖φ (a * b) - φ a * φ b‖ < ε) ∧
      (∀ a ∈ F, ‖CStarMatrix.normalizedTrace k (φ a) - τ.toPositiveLinearMap a‖ < ε)

/-- Definitional unfolding of `CStarAlgebra.IsQuasidiagonalTracialState`. -/
theorem isQuasidiagonalTracialState_def (τ : TracialStateSpace A) :
    IsQuasidiagonalTracialState τ = ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ), 1 ≤ k ∧ φ.IsContractive ∧ φ 1 = 1 ∧
        (∀ a ∈ F, ∀ b ∈ F, ‖φ (a * b) - φ a * φ b‖ < ε) ∧
        (∀ a ∈ F, ‖CStarMatrix.normalizedTrace k (φ a) - τ.toPositiveLinearMap a‖ < ε) := rfl

/-- Characterization of `CStarAlgebra.IsQuasidiagonalTracialState` by asymptotically multiplicative
unital c.c.p. matrix approximations pulling back the normalized trace. -/
@[grind =] theorem isQuasidiagonalTracialState_iff {τ : TracialStateSpace A} :
    IsQuasidiagonalTracialState τ ↔ ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ), 1 ≤ k ∧ φ.IsContractive ∧ φ 1 = 1 ∧
        (∀ a ∈ F, ∀ b ∈ F, ‖φ (a * b) - φ a * φ b‖ < ε) ∧
        (∀ a ∈ F, ‖CStarMatrix.normalizedTrace k (φ a) - τ.toPositiveLinearMap a‖ < ε) := Iff.rfl

variable (A) in
/-- A unital ordered $C^*$-algebra `A` has *quasidiagonal faithful traces* if every faithful
tracial state on `A` is quasidiagonal. -/
def HasQuasidiagonalFaithfulTraces : Prop :=
  ∀ τ : TracialStateSpace A, τ.toPositiveLinearMap.IsFaithful → IsQuasidiagonalTracialState τ

variable (A) in
/-- Definitional unfolding of `CStarAlgebra.HasQuasidiagonalFaithfulTraces`. -/
theorem hasQuasidiagonalFaithfulTraces_def : HasQuasidiagonalFaithfulTraces A =
    ∀ τ : TracialStateSpace A, τ.toPositiveLinearMap.IsFaithful →
      IsQuasidiagonalTracialState τ := rfl

/-- Characterization of `CStarAlgebra.HasQuasidiagonalFaithfulTraces` by quasidiagonality of every
faithful tracial state. -/
@[grind =] theorem hasQuasidiagonalFaithfulTraces_iff : HasQuasidiagonalFaithfulTraces A ↔
    ∀ τ : TracialStateSpace A, τ.toPositiveLinearMap.IsFaithful →
      IsQuasidiagonalTracialState τ := Iff.rfl

private theorem isQuasidiagonalTracialState_comap (e : A ≃⋆ₐ[ℂ] B) {τ : TracialStateSpace B}
    (hτ : IsQuasidiagonalTracialState τ) :
    IsQuasidiagonalTracialState (TracialStateSpace.equivOfStarAlgEquiv e τ) := by
  classical
  intro F ε hε; obtain ⟨k, φ, hk, hφ_c, hφ1, hmul, htr⟩ := hτ (F.image e) ε hε
  let eCP : A →CP B := CompletelyPositiveMap.ofNonUnitalStarAlgHom e.toNonUnitalStarAlgHom
  refine ⟨k, PaperLib.Analysis.OperatorAlgebraClassification.comp φ eCP, hk,
    hφ_c.comp (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _), by simp [eCP, hφ1],
    fun a ha b hb ↦ by
      simpa [eCP, map_mul] using
        hmul (e a) (Finset.mem_image_of_mem e ha) (e b) (Finset.mem_image_of_mem e hb),
    fun a ha ↦ ?_⟩
  rw [TracialStateSpace.toPositiveLinearMap_apply,
    TracialStateSpace.coe_equivOfStarAlgEquiv_apply, ← TracialStateSpace.toPositiveLinearMap_apply]
  exact htr (e a) (Finset.mem_image_of_mem e ha)

/-- Quasidiagonality of a tracial state is invariant under pullback along a $*$-isomorphism. -/
theorem _root_.StarAlgEquiv.isQuasidiagonalTracialState_iff (e : A ≃⋆ₐ[ℂ] B)
    (τ : TracialStateSpace B) :
    IsQuasidiagonalTracialState (TracialStateSpace.equivOfStarAlgEquiv e τ) ↔
      IsQuasidiagonalTracialState τ :=
  ⟨fun h ↦ by simpa using isQuasidiagonalTracialState_comap e.symm h,
    isQuasidiagonalTracialState_comap e⟩

private theorem isFaithful_equivOfStarAlgEquiv_iff (e : A ≃⋆ₐ[ℂ] B) (τ : TracialStateSpace B) :
    (TracialStateSpace.equivOfStarAlgEquiv e τ).toPositiveLinearMap.IsFaithful ↔
      τ.toPositiveLinearMap.IsFaithful := by
  have heval (a : A) :
      (TracialStateSpace.equivOfStarAlgEquiv e τ).toPositiveLinearMap (star a * a) =
        τ.toPositiveLinearMap (star (e a) * e a) := by
    rw [TracialStateSpace.toPositiveLinearMap_apply,
      TracialStateSpace.coe_equivOfStarAlgEquiv_apply,
      TracialStateSpace.toPositiveLinearMap_apply, map_mul, map_star]
  refine ⟨fun hA b hb ↦ ?_, fun hB a ha ↦
    e.injective ((hB (e a) (heval a ▸ ha)).trans (map_zero e).symm)⟩
  simpa [hA (e.symm b) (by simpa [heval, e.apply_symm_apply] using hb)] using
    (e.apply_symm_apply b).symm

/-- Having quasidiagonal faithful traces is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.hasQuasidiagonalFaithfulTraces_iff (e : A ≃⋆ₐ[ℂ] B) :
    HasQuasidiagonalFaithfulTraces A ↔ HasQuasidiagonalFaithfulTraces B := by
  refine ⟨fun hA τ hfaith ↦ (e.isQuasidiagonalTracialState_iff τ).mp
      (hA _ ((isFaithful_equivOfStarAlgEquiv_iff e τ).mpr hfaith)), fun hB σ hfaith ↦ ?_⟩
  let τ := TracialStateSpace.equivOfStarAlgEquiv e.symm σ
  have hσ : TracialStateSpace.equivOfStarAlgEquiv e τ = σ := by simp [τ]
  rw [← hσ] at hfaith ⊢
  exact (e.isQuasidiagonalTracialState_iff τ).mpr
    (hB τ ((isFaithful_equivOfStarAlgEquiv_iff e τ).mp hfaith))

/-- Every tracial state on $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) is quasidiagonal. -/
theorem isQuasidiagonalTracialState_cstarMatrix {k : ℕ} (hk : 1 ≤ k)
    (τ : TracialStateSpace (CStarMatrix (Fin k) (Fin k) ℂ)) :
    IsQuasidiagonalTracialState τ := by
  let _ : Unique (TracialStateSpace (CStarMatrix (Fin k) (Fin k) ℂ)) :=
    TracialStateSpace.uniqueCStarMatrix hk
  have hτ_eq : τ.toPositiveLinearMap = CStarMatrix.normalizedTrace k := by
    rw [Subsingleton.elim τ default]; exact TracialStateSpace.toPositiveLinearMap_ofTracialState _ _
  exact fun _ _ hε ↦ ⟨k, PaperLib.Analysis.OperatorAlgebraClassification.id _, hk,
    CompletelyPositiveMap.isContractive_id,
    rfl, fun _ _ _ _ ↦ by simpa using hε, fun _ _ ↦ by simpa [hτ_eq] using hε⟩

/-- Every tracial state on $\mathbb{C}$ is quasidiagonal. -/
theorem isQuasidiagonalTracialState_complex (τ : TracialStateSpace ℂ) :
    IsQuasidiagonalTracialState τ := by
  let e : ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ := CStarMatrix.toOneByOne (Fin 1) ℂ ℂ
  have h := (e.isQuasidiagonalTracialState_iff
    (TracialStateSpace.equivOfStarAlgEquiv e.symm τ)).mpr
      (isQuasidiagonalTracialState_cstarMatrix le_rfl _)
  simpa using h

/-- Every complex matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) has quasidiagonal
faithful traces. -/
theorem hasQuasidiagonalFaithfulTraces_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    HasQuasidiagonalFaithfulTraces (CStarMatrix (Fin k) (Fin k) ℂ) :=
  fun τ _ ↦ isQuasidiagonalTracialState_cstarMatrix hk τ

/-- $\mathbb{C}$ has quasidiagonal faithful traces. -/
theorem hasQuasidiagonalFaithfulTraces_complex : HasQuasidiagonalFaithfulTraces ℂ :=
  fun τ _ ↦ isQuasidiagonalTracialState_complex τ
end QuasidiagonalTraces
end CStarAlgebra

/-! ### Covering Dimension and Extreme Tracial Boundaries -/

section CoveringDimension

/-- A topological space `X` has *Lebesgue covering dimension at most `d`* if every finite open
cover `U : Fin m → Set X` admits a finite open refinement `V : Fin n → Set X` of order
`≤ d + 1`. -/
def HasCoveringDimensionLe (X : Type*) [TopologicalSpace X] (d : ℕ) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
    ∃ (n : ℕ) (V : Fin n → Set X),
      (∀ j, IsOpen (V j)) ∧ (⋃ j, V j) = Set.univ ∧ (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ x : X, {j : Fin n | x ∈ V j}.ncard ≤ d + 1

/-- Definitional unfolding of `HasCoveringDimensionLe`. -/
theorem hasCoveringDimensionLe_def (X : Type*) [TopologicalSpace X] (d : ℕ) :
    HasCoveringDimensionLe X d = ∀ (m : ℕ) (U : Fin m → Set X), (∀ i, IsOpen (U i)) →
      (⋃ i, U i) = Set.univ → ∃ (n : ℕ) (V : Fin n → Set X), (∀ j, IsOpen (V j)) ∧
        (⋃ j, V j) = Set.univ ∧ (∀ j, ∃ i, V j ⊆ U i) ∧
        ∀ x : X, {j : Fin n | x ∈ V j}.ncard ≤ d + 1 := rfl

/-- Characterization of `HasCoveringDimensionLe` by finite open refinements of order `≤ d + 1`. -/
@[grind =] theorem hasCoveringDimensionLe_iff {X : Type*} [TopologicalSpace X] {d : ℕ} :
    HasCoveringDimensionLe X d ↔ ∀ (m : ℕ) (U : Fin m → Set X), (∀ i, IsOpen (U i)) →
      (⋃ i, U i) = Set.univ → ∃ (n : ℕ) (V : Fin n → Set X), (∀ j, IsOpen (V j)) ∧
        (⋃ j, V j) = Set.univ ∧ (∀ j, ∃ i, V j ⊆ U i) ∧
        ∀ x : X, {j : Fin n | x ∈ V j}.ncard ≤ d + 1 := Iff.rfl

/-- Monotonicity of `HasCoveringDimensionLe` in the dimension bound `d`. -/
theorem HasCoveringDimensionLe.mono {X : Type*} [TopologicalSpace X] {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasCoveringDimensionLe X d₁) : HasCoveringDimensionLe X d₂ :=
  fun m U hU hcov ↦
    let ⟨n, V, hVo, hVc, href, hord⟩ := h m U hU hcov
    ⟨n, V, hVo, hVc, href, fun x ↦ (hord x).trans (Nat.add_le_add_right hd 1)⟩

private theorem hasCoveringDimensionLe_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {d : ℕ} (hX : HasCoveringDimensionLe X d) :
    HasCoveringDimensionLe Y d := by
  intro m U hU hcov
  obtain ⟨n, V, hVo, hVc, href, hord⟩ := hX m (fun i ↦ e ⁻¹' U i)
    (fun i ↦ (hU i).preimage e.continuous) (by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ])
  refine ⟨n, fun j ↦ e.symm ⁻¹' V j, fun j ↦ (hVo j).preimage e.symm.continuous,
    by rw [← Set.preimage_iUnion, hVc, Set.preimage_univ], fun j ↦ ?_, fun y ↦ hord (e.symm y)⟩
  obtain ⟨i, hi⟩ := href j; exact ⟨i, fun y hy ↦ by simpa using hi hy⟩

/-- Covering dimension bounds are invariant under homeomorphisms. -/
theorem Homeomorph.hasCoveringDimensionLe_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (d : ℕ) :
    HasCoveringDimensionLe X d ↔ HasCoveringDimensionLe Y d :=
  ⟨hasCoveringDimensionLe_of_homeomorph e, hasCoveringDimensionLe_of_homeomorph e.symm⟩

/-- Every subsingleton topological space (empty or one-point) has covering dimension `0`. -/
theorem hasCoveringDimensionLe_zero_of_subsingleton (X : Type*) [TopologicalSpace X]
    [Subsingleton X] : HasCoveringDimensionLe X 0 := fun m U _ hcov ↦ by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne; obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x₀)
    exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, Set.iUnion_const _,
      fun _ ↦ ⟨i₀, fun x _ ↦ Subsingleton.elim x x₀ ▸ hi₀⟩, fun _ ↦
        (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp)⟩
  · have hempty : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, Set.ext fun x ↦ hempty.elim x,
      fun j ↦ Fin.elim0 j, fun x ↦ hempty.elim x⟩

/-- Separation witness: the unit interval $[0, 1]$ does not have covering dimension $0$. -/
theorem not_hasCoveringDimensionLe_zero_unitInterval :
    ¬ HasCoveringDimensionLe unitInterval 0 := fun h ↦ by
  let U : Fin 2 → Set unitInterval := ![({(0 : unitInterval)} : Set unitInterval)ᶜ,
    ({(1 : unitInterval)} : Set unitInterval)ᶜ]
  have hU_cov : (⋃ i : Fin 2, U i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · refine ⟨1, ?_⟩; subst hx; simp [U]
    · exact ⟨0, by simpa [U] using hx⟩
  obtain ⟨n, V, hVo, hVc, href, hord⟩ := h 2 U
    (fun i ↦ by fin_cases i <;> exact isClosed_singleton.isOpen_compl) hU_cov
  have hdisj : ∀ j k : Fin n, j ≠ k → Disjoint (V j) (V k) := fun j k hjk ↦
    Set.disjoint_left.mpr fun x hxj hxk ↦ by
      have h2 : 2 ≤ {r : Fin n | x ∈ V r}.ncard := (Set.ncard_pair hjk) ▸
        Set.ncard_le_ncard (fun r hr ↦ by rcases hr with rfl | rfl <;> assumption) (Set.toFinite _)
      exact absurd (h2.trans (hord x)) (by decide)
  have hclopen (j : Fin n) : IsClopen (V j) := by
    refine ⟨?_, hVo j⟩
    rw [← isOpen_compl_iff, show (V j)ᶜ = ⋃ (k : Fin n) (_ : k ≠ j), V k by
      ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      refine ⟨fun hxj ↦ ?_, fun ⟨k, hkj, hxk⟩ hxj ↦ (hdisj k j hkj).le_bot ⟨hxk, hxj⟩⟩
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hVc ▸ Set.mem_univ x)
      exact ⟨k, fun hkj ↦ hxj (hkj ▸ hxk), hxk⟩]
    exact isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hVo k
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hVc ▸ Set.mem_univ (0 : unitInterval))
  obtain ⟨i, hi⟩ := href j₀; rw [(hclopen j₀).eq_univ ⟨0, hj₀⟩] at hi
  fin_cases i
  · exact hi (Set.mem_univ (0 : unitInterval)) rfl
  · exact hi (Set.mem_univ (1 : unitInterval)) rfl
end CoveringDimension

namespace CStarAlgebra
namespace TracialStateSpace
section Carrier
variable (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The tracial state simplex $T(A)$ viewed as a subset of `WeakDual ℂ A`. -/
def carrier : Set (WeakDual ℂ A) :=
  Set.range (fun τ : TracialStateSpace A ↦ (τ : WeakDual ℂ A))

/-- Definitional unfolding of `CStarAlgebra.TracialStateSpace.carrier`. -/
theorem carrier_def :
    carrier A = Set.range (fun τ : TracialStateSpace A ↦ (τ : WeakDual ℂ A)) := rfl
end Carrier
/-- Membership characterization of `CStarAlgebra.TracialStateSpace.carrier`. -/
@[grind =] theorem mem_carrier_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : WeakDual ℂ A} :
    φ ∈ carrier A ↔ ∃ τ : TracialStateSpace A, (τ : WeakDual ℂ A) = φ := Iff.rfl

/-- Characterization of `TracialStateSpace.carrier A` as a singleton when `T(A)` is `Unique`. -/
theorem carrier_eq_singleton_of_unique (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Unique (TracialStateSpace A)] :
    carrier A = {((default : TracialStateSpace A) : WeakDual ℂ A)} := by
  ext φ; simp only [mem_carrier_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨τ, hτ⟩ ↦ by rw [← hτ, Subsingleton.elim τ default], fun h ↦ ⟨default, h.symm⟩⟩
end TracialStateSpace

section ExtremeBoundary
variable (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A unital ordered $C^*$-algebra `A` has *compact finite-dimensional extreme tracial boundary*
(`∂_e T(A)` compact with finite covering dimension) if `E = extremePoints ℝ (T(A))` is compact in
`WeakDual ℂ A` and satisfies `HasCoveringDimensionLe E d` for some `d : ℕ`. -/
def HasCompactFiniteDimExtremeBoundary : Prop :=
  let E := Set.extremePoints ℝ (TracialStateSpace.carrier A)
  IsCompact E ∧ ∃ d : ℕ, HasCoveringDimensionLe E d

/-- Definitional unfolding of `CStarAlgebra.HasCompactFiniteDimExtremeBoundary`. -/
theorem hasCompactFiniteDimExtremeBoundary_def : HasCompactFiniteDimExtremeBoundary A =
    (let E := Set.extremePoints ℝ (TracialStateSpace.carrier A)
     IsCompact E ∧ ∃ d : ℕ, HasCoveringDimensionLe E d) := rfl

/-- Characterization of `CStarAlgebra.HasCompactFiniteDimExtremeBoundary` by compactness and finite
covering dimension of the extreme tracial states. -/
@[grind =] theorem hasCompactFiniteDimExtremeBoundary_iff :
    HasCompactFiniteDimExtremeBoundary A ↔
      IsCompact (Set.extremePoints ℝ (TracialStateSpace.carrier A)) ∧
        ∃ d : ℕ, HasCoveringDimensionLe (Set.extremePoints ℝ (TracialStateSpace.carrier A)) d :=
  Iff.rfl

/-- Every unital ordered $C^*$-algebra with a unique tracial state has compact $0$-dimensional
extreme tracial boundary. -/
theorem hasCompactFiniteDimExtremeBoundary_of_unique [Unique (TracialStateSpace A)] :
    HasCompactFiniteDimExtremeBoundary A := by
  have hext : Set.extremePoints ℝ ({((default : TracialStateSpace A) : WeakDual ℂ A)}) =
      {((default : TracialStateSpace A) : WeakDual ℂ A)} :=
    Set.Subset.antisymm extremePoints_subset
      (Set.singleton_subset_iff.mpr ⟨Set.mem_singleton _, fun _ hx _ _ _ ↦ hx⟩)
  rw [hasCompactFiniteDimExtremeBoundary_iff, TracialStateSpace.carrier_eq_singleton_of_unique A,
    hext]
  exact ⟨isCompact_singleton, 0, hasCoveringDimensionLe_zero_of_subsingleton _⟩

/-- $\mathbb{C}$ has compact finite-dimensional extreme tracial boundary. -/
theorem hasCompactFiniteDimExtremeBoundary_complex : HasCompactFiniteDimExtremeBoundary ℂ :=
  hasCompactFiniteDimExtremeBoundary_of_unique ℂ

/-- Every matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) has compact
finite-dimensional extreme tracial boundary. -/
theorem hasCompactFiniteDimExtremeBoundary_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    HasCompactFiniteDimExtremeBoundary (CStarMatrix (Fin k) (Fin k) ℂ) := by
  let _ : Unique (TracialStateSpace (CStarMatrix (Fin k) (Fin k) ℂ)) :=
    TracialStateSpace.uniqueCStarMatrix hk
  exact hasCompactFiniteDimExtremeBoundary_of_unique _

end ExtremeBoundary

section ExtremeBoundaryEquiv

private def starAlgEquivCLM {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    A →L[ℂ] B := e.toAlgEquiv.toLinearMap.mkContinuous 1 fun a ↦ by simp [StarAlgEquiv.norm_map]

private def weakDualPullbackEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : WeakDual ℂ B ≃ₗ[ℝ] WeakDual ℂ A where
  toFun φ := φ.comp (starAlgEquivCLM e); invFun ψ :=
    ψ.comp (starAlgEquivCLM e.symm)
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl; map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  left_inv φ := DFunLike.ext _ _ fun b ↦ congrArg φ (e.apply_symm_apply b)
  right_inv ψ := DFunLike.ext _ _ fun a ↦ congrArg ψ (e.symm_apply_apply a)

private def weakDualPullbackHomeomorph {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : WeakDual ℂ B ≃ₜ WeakDual ℂ A where
  toEquiv := (weakDualPullbackEquiv e).toEquiv
  continuous_toFun := WeakDual.continuous_of_continuous_eval fun a ↦
    WeakDual.continuous_eval continuous_id (e a)
  continuous_invFun := WeakDual.continuous_of_continuous_eval fun b ↦
    WeakDual.continuous_eval continuous_id (e.symm b)

private theorem hasCompactFiniteDimExtremeBoundary_of_equiv {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (hB : HasCompactFiniteDimExtremeBoundary B) :
    HasCompactFiniteDimExtremeBoundary A := by
  let L := weakDualPullbackEquiv e; let H := weakDualPullbackHomeomorph e
  have hcar : L '' TracialStateSpace.carrier B = TracialStateSpace.carrier A := by
    ext φ; simp only [Set.mem_image, TracialStateSpace.mem_carrier_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      exact ⟨TracialStateSpace.equivOfStarAlgEquiv e τ,
        DFunLike.ext _ _ fun a ↦ TracialStateSpace.coe_equivOfStarAlgEquiv_apply e τ a⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨(TracialStateSpace.equivOfStarAlgEquiv e.symm σ : WeakDual ℂ B), ⟨_, rfl⟩,
        DFunLike.ext _ _ fun a ↦ ?_⟩
      change (TracialStateSpace.equivOfStarAlgEquiv e.symm σ : WeakDual ℂ B) (e a) =
        (σ : WeakDual ℂ A) a
      rw [TracialStateSpace.coe_equivOfStarAlgEquiv_apply, e.symm_apply_apply]
  have hextH : H '' Set.extremePoints ℝ (TracialStateSpace.carrier B) =
      Set.extremePoints ℝ (TracialStateSpace.carrier A) :=
    (Set.image_congr fun _ _ ↦ rfl).trans
      ((image_extremePoints L _).trans (congrArg (Set.extremePoints ℝ) hcar))
  obtain ⟨hcomp, d, hdim⟩ := hB
  refine ⟨hextH ▸ hcomp.image H.continuous, d, ?_⟩
  have hto : ∀ x : Set.extremePoints ℝ (TracialStateSpace.carrier B),
      H x.val ∈ Set.extremePoints ℝ (TracialStateSpace.carrier A) :=
    fun x ↦ hextH ▸ Set.mem_image_of_mem H x.property
  have hinv : ∀ y : Set.extremePoints ℝ (TracialStateSpace.carrier A),
      H.symm y.val ∈ Set.extremePoints ℝ (TracialStateSpace.carrier B) := fun y ↦ by
    have hy : y.val ∈ H '' Set.extremePoints ℝ (TracialStateSpace.carrier B) := by
      rw [hextH]; exact y.property
    obtain ⟨x, hx, hxy⟩ := hy; simpa [← hxy] using hx
  let eE : Set.extremePoints ℝ (TracialStateSpace.carrier B) ≃ₜ
      Set.extremePoints ℝ (TracialStateSpace.carrier A) :=
    { toFun := fun x ↦ ⟨H x.val, hto x⟩, invFun := fun y ↦ ⟨H.symm y.val, hinv y⟩,
      left_inv := fun x ↦ Subtype.ext (H.symm_apply_apply x.val),
      right_inv := fun y ↦ Subtype.ext (H.apply_symm_apply y.val),
      continuous_toFun := (H.continuous.comp continuous_subtypeVal).subtype_mk hto,
      continuous_invFun := (H.symm.continuous.comp continuous_subtypeVal).subtype_mk hinv }
  exact (eE.hasCoveringDimensionLe_iff d).mp hdim

/-- Having a compact finite-dimensional extreme tracial boundary is invariant under
$*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.hasCompactFiniteDimExtremeBoundary_iff {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) :
    HasCompactFiniteDimExtremeBoundary A ↔ HasCompactFiniteDimExtremeBoundary B :=
  ⟨hasCompactFiniteDimExtremeBoundary_of_equiv e.symm,
    hasCompactFiniteDimExtremeBoundary_of_equiv e⟩
end ExtremeBoundaryEquiv

/-! ### Canonical Model Predicates & standard Lean axioms Invariant Rigidity -/

section CanonicalModels
/-- If `[1_A]_0 = 0` in `K_0(A)`, then `A` admits no tracial states (`T(A) = ∅`). -/
theorem isEmpty_tracialStateSpace_of_k0Unit_eq_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (h0 : StarProjection.k0Unit A = 0) : IsEmpty (TracialStateSpace A) :=
  ⟨fun τ ↦ one_ne_zero (by rw [← τ.k0TraceHom_k0Unit, h0, map_zero])⟩

/-- If `K_0(A)` is a subsingleton (trivial), then `T(A) = ∅`. -/
theorem isEmpty_tracialStateSpace_of_subsingleton_orderedK0 {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Subsingleton (StarProjection.OrderedK0 A)] :
    IsEmpty (TracialStateSpace A) :=
  isEmpty_tracialStateSpace_of_k0Unit_eq_zero (Subsingleton.elim _ _)

section CuntzO2
/-- A pair `(s₁, s₂)` in a unital $*$-ring `A` is a *Cuntz $\mathcal{O}_2$ generator pair* if
$s_1^* s_1 = 1$, $s_2^* s_2 = 1$, and $s_1 s_1^* + s_2 s_2^* = 1$. -/
def IsCuntzO2GeneratorPair {A : Type*} [Ring A] [StarRing A] (s₁ s₂ : A) : Prop :=
  star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1

/-- Definitional unfolding of `CStarAlgebra.IsCuntzO2GeneratorPair`. -/
theorem isCuntzO2GeneratorPair_def {A : Type*} [Ring A] [StarRing A] (s₁ s₂ : A) :
    IsCuntzO2GeneratorPair s₁ s₂ =
      (star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1) := rfl

/-- Characterization of `CStarAlgebra.IsCuntzO2GeneratorPair` by the Cuntz isometry relations. -/
@[grind =] theorem isCuntzO2GeneratorPair_iff {A : Type*} [Ring A] [StarRing A] {s₁ s₂ : A} :
    IsCuntzO2GeneratorPair s₁ s₂ ↔
      star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 := Iff.rfl

/-- Orthogonality $s_1^* s_2 = 0$ and $s_2^* s_1 = 0$ follow from the Cuntz $\mathcal{O}_2$
relations. -/
theorem IsCuntzO2GeneratorPair.star_mul_eq_zero {A : Type*} [Ring A] [StarRing A] {s₁ s₂ : A}
    (h : IsCuntzO2GeneratorPair s₁ s₂) : star s₁ * s₂ = 0 ∧ star s₂ * s₁ = 0 := by
  have hp1 : (s₁ * star s₁) * (s₁ * star s₁) = s₁ * star s₁ := by
    simp only [mul_assoc, ← mul_assoc (star s₁) s₁, h.1, one_mul]
  have horth : (s₁ * star s₁) * (s₂ * star s₂) = 0 := add_left_cancel <|
    (show s₁ * star s₁ + (s₁ * star s₁) * (s₂ * star s₂) = s₁ * star s₁ by
      calc s₁ * star s₁ + (s₁ * star s₁) * (s₂ * star s₂)
          = (s₁ * star s₁) * (s₁ * star s₁ + s₂ * star s₂) := by rw [mul_add, hp1]
        _ = s₁ * star s₁ := by rw [h.2.2, mul_one]).trans (add_zero _).symm
  have h12 : star s₁ * s₂ = 0 := by
    calc star s₁ * s₂ = (star s₁ * s₁) * (star s₁ * s₂) * (star s₂ * s₂) := by
          rw [h.1, h.2.1, one_mul, mul_one]
      _ = star s₁ * ((s₁ * star s₁) * (s₂ * star s₂)) * s₂ := by simp only [mul_assoc]
      _ = 0 := by rw [horth, mul_zero, zero_mul]
  exact ⟨h12, by simpa [star_mul, star_star] using congrArg star h12⟩

/-- Every Cuntz $\mathcal{O}_2$ generator pair `(s₁, s₂)` forms a length-$2$ Cuntz family. -/
theorem IsCuntzO2GeneratorPair.isCuntzFamily {A : Type*} [Ring A] [StarRing A] {s₁ s₂ : A}
    (h : IsCuntzO2GeneratorPair s₁ s₂) : StarAlgHom.IsCuntzFamily ![s₁, s₂] := by
  obtain ⟨h12, h21⟩ := h.star_mul_eq_zero
  refine ⟨by decide, fun i j ↦ ?_, by simpa [Fin.sum_univ_two] using h.2.2⟩
  fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, h12, h21]

/-- Any unital $*$-ring admitting a Cuntz $\mathcal{O}_2$ generator pair has `[1_A]_0 = 0` in
$K_0(A)$. -/
theorem k0Unit_eq_zero_of_isCuntzO2GeneratorPair {A : Type*} [Ring A] [StarRing A] {s₁ s₂ : A}
    (h : IsCuntzO2GeneratorPair s₁ s₂) : StarProjection.k0Unit A = 0 :=
  StarProjection.k0Unit_eq_zero_of_isCuntzFamily h.isCuntzFamily

/-- Any unital ordered $C^*$-algebra admitting a Cuntz $\mathcal{O}_2$ generator pair has empty
tracial state space. -/
theorem isEmpty_tracialStateSpace_of_isCuntzO2GeneratorPair {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {s₁ s₂ : A} (h : IsCuntzO2GeneratorPair s₁ s₂) :
    IsEmpty (TracialStateSpace A) :=
  isEmpty_tracialStateSpace_of_k0Unit_eq_zero (k0Unit_eq_zero_of_isCuntzO2GeneratorPair h)

/-- Concrete `[Nontrivial]` Cuntz $\mathcal{O}_2$ generator pair witness on
$\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$: `(lp.evenShift, lp.oddShift)`. -/
theorem isCuntzO2GeneratorPair_evenShift_oddShift :
    IsCuntzO2GeneratorPair lp.evenShift lp.oddShift :=
  have hC := lp.isCuntzFamily_evenShift_oddShift
  ⟨hC.star_mul_self 0, hC.star_mul_self 1, by simpa [Fin.sum_univ_two] using hC.sum_mul_star⟩

/-- Canonical Elliott / Kirchberg–Phillips characterization of the Cuntz algebra $\mathcal{O}_2$:
a unital Kirchberg algebra in the UCT bootstrap class $\mathcal{N}$ with trivial $K_0$ and $K_1$. -/
def IsCuntzO2Algebra (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  IsKirchbergAlgebra A ∧ InBootstrapClass A ∧
    Subsingleton (StarProjection.OrderedK0 A) ∧ Subsingleton (K1Group A)

/-- Definitional unfolding of `CStarAlgebra.IsCuntzO2Algebra`. -/
theorem isCuntzO2Algebra_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsCuntzO2Algebra A = (IsKirchbergAlgebra A ∧ InBootstrapClass A ∧
      Subsingleton (StarProjection.OrderedK0 A) ∧ Subsingleton (K1Group A)) := rfl

/-- Characterization of `CStarAlgebra.IsCuntzO2Algebra` as a UCT Kirchberg algebra with trivial
$K$-theory. -/
@[grind =] theorem isCuntzO2Algebra_iff (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsCuntzO2Algebra A ↔ IsKirchbergAlgebra A ∧ InBootstrapClass A ∧
      Subsingleton (StarProjection.OrderedK0 A) ∧ Subsingleton (K1Group A) := Iff.rfl

/-- Being a Cuntz $\mathcal{O}_2$ algebra is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isCuntzO2Algebra_iff.{u} {A B : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) : IsCuntzO2Algebra A ↔ IsCuntzO2Algebra B :=
  and_congr e.isKirchbergAlgebra_iff
    (and_congr ⟨InBootstrapClass.of_equiv e, InBootstrapClass.of_equiv e.symm⟩
      (and_congr (StarProjection.OrderedK0.congrStarAlgEquiv e).toEquiv.subsingleton_congr
        (K1Group.congr e).toEquiv.subsingleton_congr))

/-- $\mathbb{C}$ is not a Cuntz $\mathcal{O}_2$ algebra. -/
theorem not_isCuntzO2Algebra_complex : ¬ IsCuntzO2Algebra ℂ :=
  fun h ↦ not_isKirchbergAlgebra_complex h.1

/-- No matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ is a Cuntz $\mathcal{O}_2$ algebra. -/
theorem not_isCuntzO2Algebra_cstarMatrix (k : ℕ) :
    ¬ IsCuntzO2Algebra (CStarMatrix (Fin k) (Fin k) ℂ) :=
  fun h ↦ not_isKirchbergAlgebra_cstarMatrix k h.1
end CuntzO2

section JiangSu
/-- Canonical Elliott characterization of the Jiang–Su algebra $\mathcal{Z}$: a unital,
separable, simple, nuclear, $\mathcal{Z}$-stable UCT $C^*$-algebra whose Elliott invariant is
isomorphic to $\mathrm{Ell}(\mathbb{C})$. -/
def IsJiangSuAlgebra (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  SeparableSpace A ∧ IsSimpleCStarAlgebra A ∧ IsNuclearCStarAlgebra A ∧
    IsJiangSuStable A ∧ InBootstrapClass A ∧ Nonempty (ElliottInvariantEquiv A ℂ)

/-- Definitional unfolding of `CStarAlgebra.IsJiangSuAlgebra`. -/
theorem isJiangSuAlgebra_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsJiangSuAlgebra A = (SeparableSpace A ∧ IsSimpleCStarAlgebra A ∧ IsNuclearCStarAlgebra A ∧
      IsJiangSuStable A ∧ InBootstrapClass A ∧ Nonempty (ElliottInvariantEquiv A ℂ)) := rfl

/-- Characterization of `CStarAlgebra.IsJiangSuAlgebra` by regularity and Elliott invariant
equivalence to $\mathbb{C}$. -/
@[grind =] theorem isJiangSuAlgebra_iff (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsJiangSuAlgebra A ↔ SeparableSpace A ∧ IsSimpleCStarAlgebra A ∧
      IsNuclearCStarAlgebra A ∧ IsJiangSuStable A ∧ InBootstrapClass A ∧
      Nonempty (ElliottInvariantEquiv A ℂ) := Iff.rfl

private theorem separableSpace_iff_of_starAlgEquiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) : SeparableSpace A ↔ SeparableSpace B :=
  ⟨fun _ ↦ e.toContinuousLinearEquiv.surjective.denseRange.separableSpace
      e.toContinuousLinearEquiv.continuous,
   fun _ ↦ e.symm.toContinuousLinearEquiv.surjective.denseRange.separableSpace
      e.symm.toContinuousLinearEquiv.continuous⟩

/-- Being a Jiang–Su algebra is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isJiangSuAlgebra_iff.{u} {A B : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) : IsJiangSuAlgebra A ↔ IsJiangSuAlgebra B :=
  and_congr (separableSpace_iff_of_starAlgEquiv e) <|
    and_congr e.isSimpleCStarAlgebra_iff <| and_congr e.isNuclearCStarAlgebra_iff <|
    and_congr e.isJiangSuStable_iff <|
    and_congr ⟨InBootstrapClass.of_equiv e, InBootstrapClass.of_equiv e.symm⟩
      ⟨fun ⟨h⟩ ↦ ⟨(ElliottInvariantEquiv.ofStarAlgEquiv e.symm).trans h⟩,
       fun ⟨h⟩ ↦ ⟨(ElliottInvariantEquiv.ofStarAlgEquiv e).trans h⟩⟩

/-- $\mathbb{C}$ is not a Jiang–Su algebra (it fails $\mathcal{Z}$-stability). -/
theorem not_isJiangSuAlgebra_complex : ¬ IsJiangSuAlgebra ℂ :=
  fun h ↦ not_isJiangSuStable_complex h.2.2.2.1

/-- No matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) is a Jiang–Su algebra. -/
theorem not_isJiangSuAlgebra_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsJiangSuAlgebra (CStarMatrix (Fin k) (Fin k) ℂ) :=
  fun h ↦ not_isJiangSuStable_cstarMatrix k hk h.2.2.2.1
end JiangSu

section IrrationalRotation
/-- The additive subgroup $\mathbb{Z} + \mathbb{Z} \theta \subseteq \mathbb{R}$ generated by
`1` and `θ`. -/
def realSpanIntTheta (θ : ℝ) : AddSubgroup ℝ := AddSubgroup.closure {1, θ}

/-- Definitional unfolding of `CStarAlgebra.realSpanIntTheta`. -/
theorem realSpanIntTheta_def (θ : ℝ) :
    realSpanIntTheta θ = AddSubgroup.closure ({1, θ} : Set ℝ) := rfl

/-- Membership characterization: $x \in \mathbb{Z} + \mathbb{Z}\theta$ iff $x = a + b\theta$ for
some $a, b \in \mathbb{Z}$. -/
theorem mem_realSpanIntTheta_iff (θ x : ℝ) :
    x ∈ realSpanIntTheta θ ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * θ := by
  let S : AddSubgroup ℝ :=
    { carrier := {y : ℝ | ∃ a b : ℤ, y = (a : ℝ) + (b : ℝ) * θ}, zero_mem' := ⟨0, 0, by simp⟩,
      add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
                     exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩,
      neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩ }
  refine ⟨fun hx ↦ ((AddSubgroup.closure_le S).mpr fun y hy ↦ by
      rcases hy with rfl | rfl; exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]) hx, ?_⟩
  rintro ⟨a, b, rfl⟩
  have h1 : (1 : ℝ) ∈ realSpanIntTheta θ := AddSubgroup.subset_closure (Set.mem_insert 1 {θ})
  have hθ' : θ ∈ realSpanIntTheta θ :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem 1 (Set.mem_singleton θ))
  exact (realSpanIntTheta θ).add_mem
    (by simpa [zsmul_eq_mul] using (realSpanIntTheta θ).zsmul_mem h1 a)
    (by simpa [zsmul_eq_mul] using (realSpanIntTheta θ).zsmul_mem hθ' b)

/-- **standard Lean axioms Archimedean subgroup rigidity**: for irrational $\theta \in
\mathbb{R}$,
$\mathbb{Z} + \mathbb{Z}\theta = \mathbb{Z} + \mathbb{Z}\theta'$ if and only if
$\theta' \equiv \pm \theta \pmod{\mathbb{Z}}$. -/
theorem realSpanIntTheta_eq_iff {θ θ' : ℝ} (hθ : Irrational θ) :
    realSpanIntTheta θ = realSpanIntTheta θ' ↔
      (∃ k : ℤ, θ' - θ = k) ∨ (∃ k : ℤ, θ' + θ = k) := by
  refine ⟨fun heq ↦ ?_, fun hrel ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := (mem_realSpanIntTheta_iff θ θ').mp
      (heq ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem 1 (Set.mem_singleton θ')))
    obtain ⟨c, d, hcd⟩ := (mem_realSpanIntTheta_iff θ' θ).mp
      (heq.symm ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem 1 (Set.mem_singleton θ)))
    have hlin : ((1 - d * b : ℤ) : ℝ) * θ = ((c + d * a : ℤ) : ℝ) := by
      push_cast; linear_combination hcd + (d : ℝ) * hab
    have hdb : d * b = 1 := by
      by_contra hne
      have hden : ((1 - d * b : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
      refine hθ ⟨((c + d * a : ℤ) : ℚ) / ((1 - d * b : ℤ) : ℚ), ?_⟩
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
      exact (div_eq_iff hden).mpr (by rw [mul_comm θ, hlin])
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdb with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨a, by push_cast at hab; linarith⟩
    · exact Or.inr ⟨a, by push_cast at hab; linarith⟩
  · have hsub {α β : ℝ} (h1 : β ∈ realSpanIntTheta α) : realSpanIntTheta β ≤ realSpanIntTheta α :=
      (AddSubgroup.closure_le _).mpr fun y hy ↦ by
        rcases hy with rfl | rfl
        exacts [AddSubgroup.subset_closure (Set.mem_insert 1 {α}), h1]
    rcases hrel with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact le_antisymm
        (hsub ((mem_realSpanIntTheta_iff θ' θ).mpr ⟨-k, 1, by push_cast; linarith⟩))
        (hsub ((mem_realSpanIntTheta_iff θ θ').mpr ⟨k, 1, by push_cast; linarith⟩))
    · exact le_antisymm
        (hsub ((mem_realSpanIntTheta_iff θ' θ).mpr ⟨k, -1, by push_cast; linarith⟩))
        (hsub ((mem_realSpanIntTheta_iff θ θ').mpr ⟨k, -1, by push_cast; linarith⟩))

/-- Canonical Elliott characterization of the irrational rotation $C^*$-algebra $A_\theta$
($\theta \in \mathbb{R} \setminus \mathbb{Q}$): a unital, separable, simple, nuclear,
$\mathcal{Z}$-stable UCT $C^*$-algebra with unique tracial state, $K_1(A) \simeq_+ \mathbb{Z}^2$,
and $K_0$-trace map $\tau_* : K_0(A) \hookrightarrow \mathbb{R}$ mapping $K_0(A)$ injectively onto
$\mathbb{Z} + \mathbb{Z}\theta$ with $K_0(A)_+ = \tau_*^{-1}(\mathbb{R}_{\ge 0})$. -/
def IsIrrationalRotationAlgebra (θ : ℝ) (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  Irrational θ ∧ SeparableSpace A ∧ IsSimpleCStarAlgebra A ∧ IsNuclearCStarAlgebra A ∧
    IsJiangSuStable A ∧ InBootstrapClass A ∧ Nonempty (Unique (TracialStateSpace A)) ∧
    Nonempty (K1Group A ≃+ ℤ × ℤ) ∧ ∀ τ : TracialStateSpace A,
      Function.Injective τ.k0TraceHom ∧ τ.k0TraceHom.range = realSpanIntTheta θ ∧
        ∀ g : StarProjection.OrderedK0 A, g ∈ StarProjection.positiveCone A ↔ 0 ≤ τ.k0TraceHom g

/-- Definitional unfolding of `CStarAlgebra.IsIrrationalRotationAlgebra`. -/
theorem isIrrationalRotationAlgebra_def (θ : ℝ) (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsIrrationalRotationAlgebra θ A =
      (Irrational θ ∧ SeparableSpace A ∧ IsSimpleCStarAlgebra A ∧ IsNuclearCStarAlgebra A ∧
        IsJiangSuStable A ∧ InBootstrapClass A ∧ Nonempty (Unique (TracialStateSpace A)) ∧
        Nonempty (K1Group A ≃+ ℤ × ℤ) ∧ ∀ τ : TracialStateSpace A,
          Function.Injective τ.k0TraceHom ∧ τ.k0TraceHom.range = realSpanIntTheta θ ∧
            ∀ g : StarProjection.OrderedK0 A,
              g ∈ StarProjection.positiveCone A ↔ 0 ≤ τ.k0TraceHom g) := rfl

/-- Characterization of `CStarAlgebra.IsIrrationalRotationAlgebra` by regularity and its Elliott
invariant with trace range $\mathbb{Z} + \mathbb{Z}\theta$. -/
@[grind =] theorem isIrrationalRotationAlgebra_iff (θ : ℝ) (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : IsIrrationalRotationAlgebra θ A ↔
      Irrational θ ∧ SeparableSpace A ∧ IsSimpleCStarAlgebra A ∧ IsNuclearCStarAlgebra A ∧
        IsJiangSuStable A ∧ InBootstrapClass A ∧ Nonempty (Unique (TracialStateSpace A)) ∧
        Nonempty (K1Group A ≃+ ℤ × ℤ) ∧ ∀ τ : TracialStateSpace A,
          Function.Injective τ.k0TraceHom ∧ τ.k0TraceHom.range = realSpanIntTheta θ ∧
            ∀ g : StarProjection.OrderedK0 A,
              g ∈ StarProjection.positiveCone A ↔ 0 ≤ τ.k0TraceHom g := Iff.rfl

private theorem isIrrationalRotationAlgebra_of_equiv.{u} {θ : ℝ} {A B : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : IsIrrationalRotationAlgebra θ A) :
    IsIrrationalRotationAlgebra θ B := by
  obtain ⟨hθ, hsep, hsimp, hnuc, hZ, huct, ⟨uA⟩, ⟨k1A⟩, htrA⟩ := hA
  refine ⟨hθ, (separableSpace_iff_of_starAlgEquiv e).mp hsep, e.isSimpleCStarAlgebra_iff.mp hsimp,
    e.isNuclearCStarAlgebra_iff.mp hnuc, e.isJiangSuStable_iff.mp hZ,
    InBootstrapClass.of_equiv e huct, ⟨(TracialStateSpace.equivOfStarAlgEquiv e).toEquiv.unique⟩,
    ⟨(K1Group.congr e.symm).trans k1A⟩, fun τ ↦ ?_⟩
  let σ := TracialStateSpace.equivOfStarAlgEquiv e τ
  let α := StarProjection.OrderedK0.congrStarAlgEquiv e
  obtain ⟨hinj, hrng, hpos⟩ := htrA σ
  have hcomp (g : StarProjection.OrderedK0 B) : τ.k0TraceHom g = σ.k0TraceHom (α.symm g) := by
    have h := TracialStateSpace.k0TraceHom_equivOfStarAlgEquiv e τ (α.symm g)
    change σ.k0TraceHom (α.symm g) = τ.k0TraceHom (α (α.symm g)) at h
    rw [AddEquiv.apply_symm_apply] at h; exact h.symm
  refine ⟨fun g₁ g₂ h12 ↦ α.symm.injective (hinj (by rw [← hcomp, ← hcomp, h12])), ?_, fun g ↦ ?_⟩
  · ext x; rw [← hrng]; simp only [AddMonoidHom.mem_range]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨α.symm g, (hcomp g).symm.trans hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨α g, (TracialStateSpace.k0TraceHom_equivOfStarAlgEquiv e τ g).symm.trans hg⟩⟩
  · rw [hcomp g, ← hpos (α.symm g)]
    have hp := StarProjection.OrderedK0.congrStarAlgEquiv_mem_positiveCone_iff e (g := α.symm g)
    change α (α.symm g) ∈ StarProjection.positiveCone B ↔ _ at hp
    rw [AddEquiv.apply_symm_apply] at hp; exact hp

/-- Being an irrational rotation algebra $A_\theta$ is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isIrrationalRotationAlgebra_iff.{u} {θ : ℝ} {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) :
    IsIrrationalRotationAlgebra θ A ↔ IsIrrationalRotationAlgebra θ B :=
  ⟨isIrrationalRotationAlgebra_of_equiv e, isIrrationalRotationAlgebra_of_equiv e.symm⟩

/-- $\mathbb{C}$ is not an irrational rotation algebra for any $\theta \in \mathbb{R}$. -/
theorem not_isIrrationalRotationAlgebra_complex (θ : ℝ) : ¬ IsIrrationalRotationAlgebra θ ℂ :=
  fun h ↦ not_isJiangSuStable_complex h.2.2.2.2.1

/-- No matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) is an irrational rotation
algebra. -/
theorem not_isIrrationalRotationAlgebra_cstarMatrix (θ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsIrrationalRotationAlgebra θ (CStarMatrix (Fin k) (Fin k) ℂ) :=
  fun h ↦ not_isJiangSuStable_cstarMatrix k hk h.2.2.2.2.1

private def addSubgroupEquivOfEq {S T : AddSubgroup ℝ} (h : S = T) : S ≃+ T where
  toFun x := ⟨x.val, h ▸ x.property⟩; invFun x := ⟨x.val, h.symm ▸ x.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- **standard Lean axioms Elliott invariant rigidity for irrational rotation algebras**: two
irrational
rotation algebras $A_\theta$ and $A_{\theta'}$ have isomorphic Elliott invariants if and only if
$\theta' \equiv \pm \theta \pmod{\mathbb{Z}}$. -/
theorem nonempty_elliottInvariantEquiv_irrationalRotation_iff {θ θ' : ℝ} {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsIrrationalRotationAlgebra θ A) (hB : IsIrrationalRotationAlgebra θ' B) :
    Nonempty (ElliottInvariantEquiv A B) ↔
      (∃ k : ℤ, θ' - θ = k) ∨ (∃ k : ℤ, θ' + θ = k) := by
  obtain ⟨hθ, _, _, _, _, _, ⟨uA⟩, ⟨k1A⟩, htrA⟩ := hA
  obtain ⟨_, _, _, _, _, _, ⟨uB⟩, ⟨k1B⟩, htrB⟩ := hB
  let τA : TracialStateSpace A := uA.default; let τB : TracialStateSpace B := uB.default
  obtain ⟨hinjA, hrngA, hposA⟩ := htrA τA; obtain ⟨hinjB, hrngB, hposB⟩ := htrB τB
  rw [← realSpanIntTheta_eq_iff hθ]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hspan ↦ ?_⟩
  · have hτA_eq : e.traceEquiv τB = τA := uA.uniq _
    rw [← hrngA, ← hrngB]; ext x; simp only [AddMonoidHom.mem_range]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨e.k0Equiv g, by rw [e.trace_pairing τB g, hτA_eq, hg]⟩,
      fun ⟨h, hh⟩ ↦ ⟨e.k0Equiv.symm h, ?_⟩⟩
    have hp := e.trace_pairing τB (e.k0Equiv.symm h)
    rw [AddEquiv.apply_symm_apply, hτA_eq] at hp; exact hp.symm.trans hh
  · let eA : StarProjection.OrderedK0 A ≃+ realSpanIntTheta θ :=
      (AddEquiv.ofBijective τA.k0TraceHom.rangeRestrict
        ⟨fun _ _ h ↦ hinjA (congrArg Subtype.val h),
          AddMonoidHom.rangeRestrict_surjective _⟩).trans (addSubgroupEquivOfEq hrngA)
    let eB : StarProjection.OrderedK0 B ≃+ realSpanIntTheta θ' :=
      (AddEquiv.ofBijective τB.k0TraceHom.rangeRestrict
        ⟨fun _ _ h ↦ hinjB (congrArg Subtype.val h),
          AddMonoidHom.rangeRestrict_surjective _⟩).trans (addSubgroupEquivOfEq hrngB)
    let α₀ : StarProjection.OrderedK0 A ≃+ StarProjection.OrderedK0 B :=
      eA.trans ((addSubgroupEquivOfEq hspan).trans eB.symm)
    have hpair (g : StarProjection.OrderedK0 A) : τB.k0TraceHom (α₀ g) = τA.k0TraceHom g := by
      change (eB (α₀ g) : ℝ) = (eA g : ℝ)
      simp only [α₀, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]; rfl
    refine ⟨{
      k0Equiv := α₀, map_positiveCone := fun g ↦ by rw [hposB, hposA, hpair]
      map_k0Unit := hinjB (by rw [hpair, τA.k0TraceHom_k0Unit, τB.k0TraceHom_k0Unit])
      k1Equiv := k1A.trans k1B.symm
      traceEquiv :=
        { toFun := fun _ ↦ τA, invFun := fun _ ↦ τB, left_inv := fun τ ↦ (uB.uniq τ).symm,
          right_inv := fun τ ↦ (uA.uniq τ).symm,
          continuous_toFun := continuous_const, continuous_invFun := continuous_const }
      traceEquiv_convex := fun t _ _ _ _ _ _ ↦ DFunLike.ext _ _ fun a ↦ by
        let z : ℂ := (τA : WeakDual ℂ A) a
        change z = t • z + (1 - t) • z; simp [Complex.real_smul]; ring
      trace_pairing := fun τ g ↦ by rw [uB.uniq τ]; exact hpair g }⟩
end IrrationalRotation
end CanonicalModels
end CStarAlgebra
