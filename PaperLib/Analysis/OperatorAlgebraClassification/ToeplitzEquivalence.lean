/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.ReducedKTheory
public import PaperLib.Analysis.OperatorAlgebraClassification.SplitExactness
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixStability
public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStability
public import PaperLib.Analysis.OperatorAlgebraClassification.ToeplitzAlgebra

/-!
# K-Theory Equivalence for the Toeplitz Extension

Implements Cuntz's proof that for every unital complex $C^*$-algebra `A` and
$\ast$-automorphism `α : A ≃⋆ₐ[ℂ] A`, the canonical inclusion
`ToeplitzExt.ofA A α : A →⋆ₐ[ℂ] ToeplitzExt A α` induces isomorphisms on both `NonUnitalK0`
and `NonUnitalK1`.

## Main declarations

- `CStarAlgebra.PullbackSubalg`, `CStarAlgebra.pullbackInl`, `CStarAlgebra.pullbackSnd`,
  `CStarAlgebra.pullbackDiag`, `CStarAlgebra.pullbackShift`: pullback $C^*$-subalgebra of
  $\mathcal{T}(A, \alpha) \times \mathcal{T}(A, \alpha)$ over $A \rtimes_\alpha \mathbb{Z}$, its
  split short exact sequence, and shifted section.
- `CStarAlgebra.fockOfB`, `CStarAlgebra.ExtensionSubalg`, `CStarAlgebra.extInl`,
  `CStarAlgebra.extSnd`, `CStarAlgebra.extSect`, `CStarAlgebra.pullbackToExt`: extension
  $C^*$-subalgebra built from the Fock representation and morphism of split exact sequences.
- `CStarAlgebra.extAltSectNonUnital`, `CStarAlgebra.extAltSect`, `CStarAlgebra.rotIsomOp`,
  `CStarAlgebra.extRotIsom`, `CStarAlgebra.extHomotopy`: rotational isometry homotopy connecting
  `extSect` to the orthogonal sum of the corner embedding and shifted section.
- `CStarAlgebra.NonUnitalK0.map_toeplitzOfA_bijective`,
  `CStarAlgebra.NonUnitalK1.map_toeplitzOfA_bijective`: Cuntz's $K_0$- and $K_1$-equivalence for
  `ToeplitzExt.ofA A α`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra InnerProductSpace ENNReal

namespace CStarAlgebra

/-! ### 1. Pointwise continuity of contractive families & algebraic helpers -/

section ToeplitzEquivalenceHelpers

/-- A family of non-unital $\ast$-homomorphisms indexed by `[0, 1]` that is pointwise continuous
on a dense subset is pointwise continuous everywhere (since every $\ast$-homomorphism is
contractive). -/
lemma continuous_of_dense_contractive {E F : Type*} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra F] (H : unitInterval → (E →⋆ₙₐ[ℂ] F))
    {s : Set E} (hs : Dense s) (hcont : ∀ r ∈ s, Continuous fun t ↦ H t r)
    (x : E) : Continuous fun t ↦ H t x := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hrx⟩ := hs.exists_dist_lt x (by linarith : 0 < ε / 3)
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hcont r hr).continuousAt (ε / 3)
    (by linarith)
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  have h1 : dist (H t x) (H t r) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖H t (x - r)‖ ≤ ‖x - r‖ := NonUnitalStarAlgHom.norm_apply_le (H t) (x - r)
      _ = dist x r := (dist_eq_norm x r).symm
      _ < ε / 3 := hrx
  have h2 : dist (H t r) (H t₀ r) < ε / 3 := hδ_lt ht
  have h3 : dist (H t₀ r) (H t₀ x) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖H t₀ (r - x)‖ ≤ ‖r - x‖ := NonUnitalStarAlgHom.norm_apply_le (H t₀) (r - x)
      _ = dist r x := (dist_eq_norm r x).symm
      _ = dist x r := dist_comm r x
      _ < ε / 3 := hrx
  calc dist (H t x) (H t₀ x)
      ≤ dist (H t x) (H t r) + dist (H t r) (H t₀ x) := dist_triangle _ _ _
    _ ≤ dist (H t x) (H t r) + (dist (H t r) (H t₀ r) + dist (H t₀ r) (H t₀ x)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith

/-- Naturality of the canonical split exact retraction `splitExactRetract`. -/
lemma splitExactRetract_natural
    {G₁ G₂ G₃ H₁ H₂ H₃ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup H₃]
    {j₁ : G₁ →+ G₂} {q₁ : G₂ →+ G₃} {s₁ : G₃ →+ G₂}
    (hj₁ : Function.Injective j₁) (hqs₁ : ∀ z, q₁ (s₁ z) = z)
    (hex₁ : ∀ y, q₁ y = 0 ↔ y ∈ Set.range j₁)
    {j₂ : H₁ →+ H₂} {q₂ : H₂ →+ H₃} {s₂ : H₃ →+ H₂}
    (hj₂ : Function.Injective j₂) (hqs₂ : ∀ z, q₂ (s₂ z) = z)
    (hex₂ : ∀ y, q₂ y = 0 ↔ y ∈ Set.range j₂)
    (fI : G₁ →+ H₁) (fE : G₂ →+ H₂) (fQ : G₃ →+ H₃)
    (hJ : ∀ x, fE (j₁ x) = j₂ (fI x))
    (hQ : ∀ y, fQ (q₁ y) = q₂ (fE y))
    (hS : ∀ z, fE (s₁ z) = s₂ (fQ z)) (y : G₂) :
    splitExactRetract j₂ q₂ s₂ hj₂ hqs₂ hex₂ (fE y) =
      fI (splitExactRetract j₁ q₁ s₁ hj₁ hqs₁ hex₁ y) := by
  apply hj₂
  rw [splitExactRetract_spec, ← hJ, splitExactRetract_spec, map_sub, hS, hQ]

/-- Pure abelian-group core of Cuntz's argument showing `kι : KA →+ KB` is bijective. -/
lemma bijective_of_cuntz_diagram
    {KA KB KKA KKB KP KE : Type*}
    [AddCommGroup KA] [AddCommGroup KB] [AddCommGroup KKA]
    [AddCommGroup KKB] [AddCommGroup KP] [AddCommGroup KE]
    (kι : KA →+ KB)
    (kcA : KA →+ KKA) (hcA : Function.Bijective kcA)
    (kcB : KB →+ KKB) (hcB : Function.Bijective kcB)
    (kKι : KKA →+ KKB) (hKι : ∀ a, kKι (kcA a) = kcB (kι a))
    (rP : KP →+ KKA) (rE : KE →+ KKB)
    (kLambda : KP →+ KE) (hnat : ∀ p, rE (kLambda p) = kKι (rP p))
    (kShift : KB →+ KP)
    (hleft : ∀ a, kcA a + rP (kShift (kι a)) = 0)
    (hright : ∀ b, kcB b + rE (kLambda (kShift b)) = 0) :
    Function.Bijective kι := by
  let eA : KA ≃+ KKA := AddEquiv.ofBijective kcA hcA
  let η : KB →+ KA := (-eA.symm.toAddMonoidHom).comp (rP.comp kShift)
  have hηι : ∀ a : KA, η (kι a) = a := fun a ↦ by
    have h1 : rP (kShift (kι a)) = -kcA a := eq_neg_of_add_eq_zero_right (hleft a)
    change -(eA.symm (rP (kShift (kι a)))) = a
    rw [h1, map_neg, neg_neg]
    exact eA.symm_apply_apply a
  have hιη : ∀ b : KB, kι (η b) = b := fun b ↦ by
    apply hcB.1
    have h1 : rE (kLambda (kShift b)) = -kcB b := eq_neg_of_add_eq_zero_right (hright b)
    have h2 : kKι (rP (kShift b)) = -kcB b := by rw [← hnat, h1]
    calc kcB (kι (η b))
        = kKι (kcA (η b)) := (hKι (η b)).symm
      _ = kKι (eA (-(eA.symm (rP (kShift b))))) := rfl
      _ = kKι (-rP (kShift b)) := by rw [map_neg, eA.apply_symm_apply]
      _ = -kKι (rP (kShift b)) := map_neg kKι _
      _ = -(-kcB b) := by rw [h2]
      _ = kcB b := neg_neg _
  exact Function.bijective_iff_has_inverse.mpr ⟨η, hηι, hιη⟩

end ToeplitzEquivalenceHelpers

/-! ### 2. Pullback $C^*$-algebra `PullbackSubalg A α` -/

section PullbackAlgebra

universe u

/-- The closed pullback $C^*$-subalgebra
$P = \{(x_1, x_2) \in \mathcal{T}(A, \alpha) \times \mathcal{T}(A, \alpha) \mid
\pi(x_1) = \pi(x_2)\}$. -/
def PullbackSubalg (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    StarSubalgebra ℂ (ToeplitzExt A α × ToeplitzExt A α) where
  carrier := {p | ToeplitzExt.quotientMap A α p.1 = ToeplitzExt.quotientMap A α p.2}
  mul_mem' {p q} hp hq := by
    change ToeplitzExt.quotientMap A α (p.1 * q.1) = ToeplitzExt.quotientMap A α (p.2 * q.2)
    rw [map_mul, map_mul, hp, hq]
  one_mem' := by
    change ToeplitzExt.quotientMap A α 1 = ToeplitzExt.quotientMap A α 1
    rfl
  add_mem' {p q} hp hq := by
    change ToeplitzExt.quotientMap A α (p.1 + q.1) = ToeplitzExt.quotientMap A α (p.2 + q.2)
    rw [map_add, map_add, hp, hq]
  zero_mem' := by
    change ToeplitzExt.quotientMap A α 0 = ToeplitzExt.quotientMap A α 0
    rfl
  algebraMap_mem' c := by
    change ToeplitzExt.quotientMap A α (algebraMap ℂ _ c) =
      ToeplitzExt.quotientMap A α (algebraMap ℂ _ c)
    rfl
  star_mem' {p} hp := by
    change ToeplitzExt.quotientMap A α (star p.1) = ToeplitzExt.quotientMap A α (star p.2)
    rw [map_star, map_star, hp]

/-- The pullback subalgebra `PullbackSubalg A α` is norm-closed. -/
instance pullbackSubalg_isClosed (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    IsClosed (PullbackSubalg A α : Set (ToeplitzExt A α × ToeplitzExt A α)) :=
  isClosed_eq
    ((map_continuous (ToeplitzExt.quotientMap A α)).comp continuous_fst)
    ((map_continuous (ToeplitzExt.quotientMap A α)).comp continuous_snd)

/-- Ideal embedding $j_1 : \mathcal{K}(A) \to P$, $k \mapsto (\phi(k), 0)$. -/
def pullbackInl (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    CompactStabilization A →⋆ₙₐ[ℂ] PullbackSubalg A α where
  toFun k := ⟨(ToeplitzExt.compactEmbedding A α k, 0), by
    change ToeplitzExt.quotientMap A α (ToeplitzExt.compactEmbedding A α k) =
      ToeplitzExt.quotientMap A α 0
    rw [map_zero]
    exact DFunLike.congr_fun (ToeplitzExt.quotientMap_comp_compactEmbedding (α := α)) k⟩
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (smul_zero _).symm)
  map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (add_zero _).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) (mul_zero _).symm)
  map_star' _ := Subtype.ext (Prod.ext (map_star _ _) (star_zero _).symm)

/-- Second-coordinate projection $p_2 : P \to \mathcal{T}(A, \alpha)$. -/
def pullbackSnd (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    PullbackSubalg A α →⋆ₐ[ℂ] ToeplitzExt A α where
  toFun p := p.val.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Diagonal section $\delta : \mathcal{T}(A, \alpha) \to P$, $x \mapsto (x, x)$. -/
def pullbackDiag (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    ToeplitzExt A α →⋆ₐ[ℂ] PullbackSubalg A α where
  toFun x := ⟨(x, x), rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Shifted non-unital map $q : \mathcal{T}(A, \alpha) \to P$, $x \mapsto (\beta(x), x)$. -/
def pullbackShift (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    ToeplitzExt A α →⋆ₙₐ[ℂ] PullbackSubalg A α where
  toFun x := ⟨(ToeplitzExt.shiftEndo A α x, x),
    DFunLike.congr_fun (ToeplitzExt.quotientMap_comp_shiftEndo (α := α)) x⟩
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) rfl)
  map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)
  map_star' _ := Subtype.ext (Prod.ext (map_star _ _) rfl)

/-- The ideal embedding `pullbackInl A α` into the pullback subalgebra is injective. -/
lemma pullbackInl_injective (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    Function.Injective (pullbackInl A α) := fun _ _ h ↦
  ToeplitzExt.compactEmbedding_injective A α
    (congrArg (fun p : PullbackSubalg A α ↦ p.val.1) h)

/-- The diagonal section `pullbackDiag` is a right inverse to `pullbackSnd`. -/
@[simp]
lemma pullbackSnd_apply_pullbackDiag (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A)
    (x : ToeplitzExt A α) :
    pullbackSnd A α (pullbackDiag A α x) = x :=
  rfl

/-- Non-unital form of `pullbackSnd_apply_pullbackDiag`. -/
lemma pullbackSnd_pullbackDiag (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A)
    (x : ToeplitzExt A α) :
    (pullbackSnd A α).toNonUnitalStarAlgHom ((pullbackDiag A α).toNonUnitalStarAlgHom x) = x :=
  rfl

/-- Exactness of the pullback sequence: `ker (pullbackSnd A α) = range (pullbackInl A α)`. -/
lemma pullback_exact (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A)
    (p : PullbackSubalg A α) :
    (pullbackSnd A α).toNonUnitalStarAlgHom p = 0 ↔ p ∈ Set.range (pullbackInl A α) := by
  constructor
  · intro hp
    have h2 : p.val.2 = 0 := hp
    have hq : ToeplitzExt.quotientMap A α p.val.1 = 0 := by
      have hp' : ToeplitzExt.quotientMap A α p.val.1 = ToeplitzExt.quotientMap A α p.val.2 :=
          p.property
      rw [h2, map_zero] at hp'
      exact hp'
    obtain ⟨k, hk⟩ := (ToeplitzExt.ker_quotientMap_eq_range_compactEmbedding A α p.val.1).mp hq
    exact ⟨k, Subtype.ext (Prod.ext hk h2.symm)⟩
  · rintro ⟨k, rfl⟩
    rfl

/-- Orthogonality of the corner embedding and shifted map on `A` inside `PullbackSubalg A α`. -/
lemma pullback_orth (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) (a₁ a₂ : A) :
    ((pullbackInl A α).comp (CompactStabilization.cornerToCompact A)) a₁ *
      ((pullbackShift A α).comp (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom) a₂ = 0 := by
  refine Subtype.ext (Prod.ext ?_ (zero_mul _))
  change ToeplitzExt.compactEmbedding A α (CompactStabilization.cornerToCompact A a₁) *
    ToeplitzExt.shiftEndo A α (ToeplitzExt.ofA A α a₂) = 0
  rw [CompactStabilization.cornerToCompact_apply, ToeplitzExt.compactEmbedding_single,
    ToeplitzExt.shiftEndo_ofA]
  simp only [pow_zero, one_mul, mul_one]
  calc (ToeplitzExt.ofA A α a₁ * ToeplitzExt.defectProj A α) *
          (ToeplitzExt.ofA A α a₂ * (ToeplitzExt.isometryV A α * star (ToeplitzExt.isometryV A α)))
      = ToeplitzExt.ofA A α a₁ * (ToeplitzExt.defectProj A α * ToeplitzExt.ofA A α a₂) *
          ToeplitzExt.isometryV A α * star (ToeplitzExt.isometryV A α) := by simp only [mul_assoc]
    _ = ToeplitzExt.ofA A α a₁ * ToeplitzExt.ofA A α a₂ *
          (ToeplitzExt.defectProj A α * ToeplitzExt.isometryV A α) *
          star (ToeplitzExt.isometryV A α) := by
        rw [ToeplitzExt.defectProj_comm_ofA]; simp only [mul_assoc]
    _ = 0 := by rw [ToeplitzExt.defectProj_mul_isometryV, mul_zero, zero_mul]

/-- On `A`, the orthogonal sum of the corner and shifted maps equals `pullbackDiag ∘ ofA`. -/
lemma pullback_orthAdd_eq_diag (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    orthAddHom
      ((pullbackInl A α).comp (CompactStabilization.cornerToCompact A))
      ((pullbackShift A α).comp (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
      (pullback_orth A α) =
    (pullbackDiag A α).toNonUnitalStarAlgHom.comp (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom := by
  refine NonUnitalStarAlgHom.ext fun a ↦ Subtype.ext (Prod.ext ?_ ?_)
  · change ToeplitzExt.compactEmbedding A α (CompactStabilization.cornerToCompact A a) +
      ToeplitzExt.shiftEndo A α (ToeplitzExt.ofA A α a) = ToeplitzExt.ofA A α a
    rw [CompactStabilization.cornerToCompact_apply, ToeplitzExt.compactEmbedding_single,
      ToeplitzExt.shiftEndo_ofA]
    simp only [pow_zero, one_mul, mul_one]
    rw [ToeplitzExt.defectProj_def, mul_sub, mul_one, sub_add_cancel]
  · change 0 + ToeplitzExt.ofA A α a = ToeplitzExt.ofA A α a
    exact zero_add _

end PullbackAlgebra

/-! ### 3. Extension $C^*$-algebra `ExtensionSubalg ρ` & Fock homotopy -/

section ExtensionAlgebra

universe u

variable {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Fock representation of $\mathcal{T}(A, \alpha)$ induced by $\rho \circ \iota$. -/
def fockOfB (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ToeplitzExt A α →⋆ₐ[ℂ] (SeqHilb H →L[ℂ] SeqHilb H) :=
  fockRep (ρ.comp (ToeplitzExt.ofA A α)) α

/-- Composing `compactRep ρ` with `CompactStabilization.map ofA` yields `compactRep (ρ ∘ ofA)`. -/
lemma compactRep_comp_map_ofA (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (compactRep ρ).comp (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom) =
      compactRep (ρ.comp (ToeplitzExt.ofA A α)) := by
  refine CompactStabilization.ext_hom fun i j a ↦ ?_
  change compactRep ρ (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom
    (CompactStabilization.single A i j a)) =
    compactRep (ρ.comp (ToeplitzExt.ofA A α)) (CompactStabilization.single A i j a)
  rw [CompactStabilization.map_single, compactRep_single, compactRep_single]
  rfl

/-- Compatibility of `fockOfB ρ` with `ToeplitzExt.compactEmbedding A α`. -/
lemma fockOfB_comp_compactEmbedding (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (fockOfB ρ).toNonUnitalStarAlgHom.comp (ToeplitzExt.compactEmbedding A α) =
      (compactRep ρ).comp
        (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom) := by
  rw [compactRep_comp_map_ofA]
  exact ToeplitzExt.fockRep_comp_compactEmbedding (ρ.comp (ToeplitzExt.ofA A α))

/-- Left multiplication by `fockOfB ρ x` preserves `Set.range (compactRep ρ)`. -/
lemma fockOfB_mul_mem_range_compactRep (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x : ToeplitzExt A α) {T : SeqHilb H →L[ℂ] SeqHilb H}
    (hT : T ∈ Set.range (compactRep ρ)) :
    fockOfB ρ x * T ∈ Set.range (compactRep ρ) := by
  have hcl : IsClosed (Set.range (compactRep ρ)) :=
    NonUnitalStarAlgHom.isClosed_setRange (compactRep ρ)
  have hgen : ∀ S : SeqHilb H →L[ℂ] SeqHilb H,
      (∀ i j b, S * matUnitOp ρ i j b ∈ Set.range (compactRep ρ)) →
      ∀ U ∈ Set.range (compactRep ρ), S * U ∈ Set.range (compactRep ρ) := by
    rintro S hS _ ⟨k, rfl⟩
    have hcont : Continuous (fun w : CompactStabilization (ToeplitzExt A α) ↦ S * compactRep ρ w) :=
      continuous_const.mul (map_continuous (compactRep ρ))
    have hmem : k ∈ (fun w ↦ S * compactRep ρ w) ⁻¹' Set.range (compactRep ρ) := by
      induction k using UniformSpace.Completion.induction_on with
      | hp => exact hcl.preimage hcont
      | ih X =>
        change S * compactRep ρ (CompactStabilization.ofFinMat _ X) ∈ Set.range (compactRep ρ)
        rw [FinMat.sum_single X, map_sum, map_sum, Finset.mul_sum]
        refine Submodule.sum_mem (compactRep ρ).range.toSubmodule fun p _ ↦ ?_
        change S * compactRep ρ (CompactStabilization.single _ p.1 p.2 (X.toFinsupp p)) ∈ _
        rw [compactRep_single]
        exact hS p.1 p.2 (X.toFinsupp p)
    exact hmem
  have hofA : ∀ a : A, ∀ U ∈ Set.range (compactRep ρ),
      fockOfB ρ (ToeplitzExt.ofA A α a) * U ∈ Set.range (compactRep ρ) := fun a ↦
    hgen (fockOfB ρ (ToeplitzExt.ofA A α a)) fun i j b ↦ by
      refine ⟨CompactStabilization.single _ i j
        (ToeplitzExt.ofA A α (autPow α (-(i : ℤ)) a) * b), ?_⟩
      rw [compactRep_single, fockOfB, fockRep_ofA]
      symm
      ext ξ m
      change diagRep (ρ.comp (ToeplitzExt.ofA A α)) α a (matUnitOp ρ i j b ξ) m =
        matUnitOp ρ i j (ToeplitzExt.ofA A α (autPow α (-(i : ℤ)) a) * b) ξ m
      rw [diagRep_apply, matUnitOp_apply, matUnitOp_apply]
      by_cases hm : m = i
      · subst hm
        simp [map_mul]
      · simp [Pi.single_eq_of_ne hm]
  have hv : ∀ U ∈ Set.range (compactRep ρ),
      fockOfB ρ (ToeplitzExt.isometryV A α) * U ∈ Set.range (compactRep ρ) :=
    hgen (fockOfB ρ (ToeplitzExt.isometryV A α)) fun i j b ↦ by
      refine ⟨CompactStabilization.single _ (i + 1) j b, ?_⟩
      rw [compactRep_single, fockOfB, fockRep_isometryV]
      symm
      ext ξ m
      change shiftOp H (matUnitOp ρ i j b ξ) m = matUnitOp ρ (i + 1) j b ξ m
      rw [matUnitOp_apply, matUnitOp_apply, shiftOp_single]
  have hvstar : ∀ U ∈ Set.range (compactRep ρ),
      fockOfB ρ (star (ToeplitzExt.isometryV A α)) * U ∈ Set.range (compactRep ρ) :=
    hgen (fockOfB ρ (star (ToeplitzExt.isometryV A α))) fun i j b ↦ by
      rw [map_star, fockOfB, fockRep_isometryV]
      cases i with
      | zero =>
        refine ⟨0, ?_⟩
        rw [map_zero]
        symm
        ext ξ m
        change (star (shiftOp H) (matUnitOp ρ 0 j b ξ)) m = 0
        rw [matUnitOp_apply, star_shiftOp, shiftAdjOp_apply,
          lp.single_apply_ne (E := fun _ : ℕ ↦ H) 2 0 _ (Nat.succ_ne_zero m)]
      | succ i =>
        refine ⟨CompactStabilization.single _ i j b, ?_⟩
        rw [compactRep_single]
        symm
        ext ξ m
        change (star (shiftOp H) (matUnitOp ρ (i + 1) j b ξ)) m = matUnitOp ρ i j b ξ m
        rw [matUnitOp_apply, matUnitOp_apply, star_shiftOp, shiftAdjOp_apply]
        by_cases hm : m = i
        · subst hm; simp
        · have hm' : m + 1 ≠ i + 1 := fun h ↦ hm (Nat.succ.inj h)
          simp [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm']
  have hcont : Continuous (fun w : ToeplitzExt A α ↦ fockOfB ρ w * T) :=
    (map_continuous (fockOfB ρ)).mul continuous_const
  have hmem : x ∈ (fun w ↦ fockOfB ρ w * T) ⁻¹' Set.range (compactRep ρ) := by
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact hcl.preimage hcont
    | ih f =>
      change fockOfB ρ (EnvelopingCStar.of (EnvelopingPre.ofPre f)) * T ∈
        Set.range (compactRep ρ)
      rw [ToeplitzPoly.eq_sum_single (EnvelopingPre.ofPre f), map_sum, map_sum, Finset.sum_mul]
      refine Submodule.sum_mem (compactRep ρ).range.toSubmodule fun p _ ↦ ?_
      rw [ToeplitzExt.of_single, map_mul, map_mul, map_pow, map_pow, mul_assoc, mul_assoc]
      apply hofA
      have hpow_mem : ∀ k : ℕ, ∀ U ∈ Set.range (compactRep ρ),
          fockOfB ρ (ToeplitzExt.isometryV A α) ^ k * U ∈ Set.range (compactRep ρ) := fun k ↦ by
        induction k with
        | zero => intro U hU; simpa using hU
        | succ k ih => intro U hU; rw [pow_succ', mul_assoc]; exact hv _ (ih U hU)
      have hspow_mem : ∀ k : ℕ, ∀ U ∈ Set.range (compactRep ρ),
          fockOfB ρ (star (ToeplitzExt.isometryV A α)) ^ k * U ∈
            Set.range (compactRep ρ) := fun k ↦ by
        induction k with
        | zero => intro U hU; simpa using hU
        | succ k ih => intro U hU; rw [pow_succ', mul_assoc]; exact hvstar _ (ih U hU)
      exact hpow_mem p.1 _ (hspow_mem p.2 T hT)
  exact hmem

/-- Right multiplication by `fockOfB ρ x` preserves `Set.range (compactRep ρ)`. -/
lemma mul_fockOfB_mem_range_compactRep (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x : ToeplitzExt A α) {T : SeqHilb H →L[ℂ] SeqHilb H}
    (hT : T ∈ Set.range (compactRep ρ)) :
    T * fockOfB ρ x ∈ Set.range (compactRep ρ) := by
  obtain ⟨k, rfl⟩ := hT
  have hs : star (compactRep ρ k) ∈ Set.range (compactRep ρ) := ⟨star k, map_star _ _⟩
  obtain ⟨m, hm⟩ := fockOfB_mul_mem_range_compactRep ρ (star x) hs
  refine ⟨star m, ?_⟩
  rw [map_star, hm, star_mul, map_star, star_star, star_star]

/-- The closed extension $C^*$-subalgebra
$\mathcal{E} = \{(T, x) \in \mathcal{B}(\ell^2(\mathbb{N}, H)) \times \mathcal{T}(A, \alpha)
\mid T - \psi_0(x) \in \mathrm{range}(\tau)\}$. -/
def ExtensionSubalg (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    StarSubalgebra ℂ ((SeqHilb H →L[ℂ] SeqHilb H) × ToeplitzExt A α) where
  carrier := {p | p.1 - fockOfB ρ p.2 ∈ Set.range (compactRep ρ)}
  mul_mem' {p q} hp hq := by
    change p.1 * q.1 - fockOfB ρ (p.2 * q.2) ∈ Set.range (compactRep ρ)
    have hsplit : p.1 * q.1 - fockOfB ρ (p.2 * q.2) =
        (p.1 - fockOfB ρ p.2) * (q.1 - fockOfB ρ q.2) +
        (p.1 - fockOfB ρ p.2) * fockOfB ρ q.2 +
        fockOfB ρ p.2 * (q.1 - fockOfB ρ q.2) := by
      rw [map_mul]; noncomm_ring
    rw [hsplit]
    obtain ⟨k₁, hk₁⟩ := hp
    obtain ⟨k₂, hk₂⟩ := hq
    have h1 : (p.1 - fockOfB ρ p.2) * (q.1 - fockOfB ρ q.2) ∈ Set.range (compactRep ρ) :=
      ⟨k₁ * k₂, by rw [map_mul, hk₁, hk₂]⟩
    have h2 : (p.1 - fockOfB ρ p.2) * fockOfB ρ q.2 ∈ Set.range (compactRep ρ) :=
      mul_fockOfB_mem_range_compactRep ρ q.2 ⟨k₁, hk₁⟩
    have h3 : fockOfB ρ p.2 * (q.1 - fockOfB ρ q.2) ∈ Set.range (compactRep ρ) :=
      fockOfB_mul_mem_range_compactRep ρ p.2 ⟨k₂, hk₂⟩
    exact Submodule.add_mem (compactRep ρ).range.toSubmodule
      (Submodule.add_mem (compactRep ρ).range.toSubmodule h1 h2) h3
  one_mem' := by
    change 1 - fockOfB ρ 1 ∈ Set.range (compactRep ρ)
    rw [map_one, sub_self]
    exact ⟨0, map_zero _⟩
  add_mem' {p q} hp hq := by
    change (p.1 + q.1) - fockOfB ρ (p.2 + q.2) ∈ Set.range (compactRep ρ)
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem (compactRep ρ).range.toSubmodule hp hq
  zero_mem' := by
    change 0 - fockOfB ρ 0 ∈ Set.range (compactRep ρ)
    rw [map_zero, sub_zero]
    exact ⟨0, map_zero _⟩
  algebraMap_mem' c := by
    change algebraMap ℂ _ c - fockOfB ρ (algebraMap ℂ _ c) ∈ Set.range (compactRep ρ)
    rw [AlgHomClass.commutes, sub_self]
    exact ⟨0, map_zero _⟩
  star_mem' {p} hp := by
    change star p.1 - fockOfB ρ (star p.2) ∈ Set.range (compactRep ρ)
    obtain ⟨k, hk⟩ := hp
    refine ⟨star k, ?_⟩
    rw [map_star, hk, star_sub, map_star]

/-- The extension subalgebra `ExtensionSubalg ρ` is norm-closed. -/
instance extensionSubalg_isClosed (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (ExtensionSubalg ρ : Set ((SeqHilb H →L[ℂ] SeqHilb H) × ToeplitzExt A α)) :=
  (NonUnitalStarAlgHom.isClosed_setRange (compactRep ρ)).preimage
    (continuous_fst.sub ((map_continuous (fockOfB ρ)).comp continuous_snd))

/-- Ideal embedding $j : \mathcal{K}(\mathcal{T}(A, \alpha)) \to \mathcal{E}$,
$k \mapsto (\tau(k), 0)$. -/
def extInl (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CompactStabilization (ToeplitzExt A α) →⋆ₙₐ[ℂ] ExtensionSubalg ρ where
  toFun k := ⟨(compactRep ρ k, 0), by
    change compactRep ρ k - fockOfB ρ 0 ∈ Set.range (compactRep ρ)
    rw [map_zero, sub_zero]
    exact ⟨k, rfl⟩⟩
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (smul_zero _).symm)
  map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (add_zero _).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) (mul_zero _).symm)
  map_star' _ := Subtype.ext (Prod.ext (map_star _ _) (star_zero _).symm)

/-- Second-coordinate projection $\pi_2 : \mathcal{E} \to \mathcal{T}(A, \alpha)$. -/
def extSnd (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ExtensionSubalg ρ →⋆ₐ[ℂ] ToeplitzExt A α where
  toFun p := p.val.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Canonical section $s : \mathcal{T}(A, \alpha) \to \mathcal{E}$, $x \mapsto (\psi_0(x), x)$. -/
def extSect (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ToeplitzExt A α →⋆ₐ[ℂ] ExtensionSubalg ρ where
  toFun x := ⟨(fockOfB ρ x, x), by
    change fockOfB ρ x - fockOfB ρ x ∈ Set.range (compactRep ρ)
    rw [sub_self]
    exact ⟨0, map_zero _⟩⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)
  map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) rfl)
  commutes' _ := Subtype.ext (Prod.ext (AlgHomClass.commutes _ _) rfl)
  map_star' _ := Subtype.ext (Prod.ext (map_star _ _) rfl)

/-- Injectivity of `extInl ρ` when the representation `ρ` is injective. -/
lemma extInl_injective (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hρ : Function.Injective ρ) : Function.Injective (extInl ρ) := fun _ _ h ↦
  compactRep_injective ρ hρ (congrArg (fun p : ExtensionSubalg ρ ↦ p.val.1) h)

/-- The canonical section `extSect ρ` splits `extSnd ρ`. -/
lemma extSnd_extSect (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : ToeplitzExt A α) :
    (extSnd ρ).toNonUnitalStarAlgHom ((extSect ρ).toNonUnitalStarAlgHom x) = x := rfl

/-- Exactness of the extension sequence: `ker (extSnd ρ) = range (extInl ρ)`. -/
lemma ext_exact (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) (p : ExtensionSubalg ρ) :
    (extSnd ρ).toNonUnitalStarAlgHom p = 0 ↔ p ∈ Set.range (extInl ρ) := by
  constructor
  · intro hp
    have h2 : p.val.2 = 0 := hp
    have hmem : p.val.1 - fockOfB ρ p.val.2 ∈ Set.range (compactRep ρ) := p.property
    rw [h2, map_zero, sub_zero] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, Subtype.ext (Prod.ext hk h2.symm)⟩
  · rintro ⟨k, rfl⟩
    rfl

/-- Morphism of split short exact sequences $\Lambda : P \to \mathcal{E}$,
$(x_1, x_2) \mapsto (\psi_0(x_1), x_2)$. -/
def pullbackToExt (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    PullbackSubalg A α →⋆ₐ[ℂ] ExtensionSubalg ρ where
  toFun p := ⟨(fockOfB ρ p.val.1, p.val.2), by
    change fockOfB ρ p.val.1 - fockOfB ρ p.val.2 ∈ Set.range (compactRep ρ)
    have hq : ToeplitzExt.quotientMap A α (p.val.1 - p.val.2) = 0 := by
      rw [map_sub, sub_eq_zero]; exact p.property
    obtain ⟨k, hk⟩ :=
      (ToeplitzExt.ker_quotientMap_eq_range_compactEmbedding A α (p.val.1 - p.val.2)).mp hq
    refine ⟨CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom k, ?_⟩
    rw [← map_sub, ← hk]
    exact (DFunLike.congr_fun (fockOfB_comp_compactEmbedding ρ) k).symm⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)
  map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) rfl)
  commutes' _ := Subtype.ext (Prod.ext (AlgHomClass.commutes _ _) rfl)
  map_star' _ := Subtype.ext (Prod.ext (map_star _ _) rfl)

/-- Compatibility of `pullbackToExt ρ` with the ideal embeddings `pullbackInl` and `extInl`. -/
lemma pullbackToExt_pullbackInl (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (k : CompactStabilization A) :
    (pullbackToExt ρ).toNonUnitalStarAlgHom (pullbackInl A α k) =
      extInl ρ (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom k) := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact DFunLike.congr_fun (fockOfB_comp_compactEmbedding ρ) k

/-- `pullbackToExt ρ` sends the diagonal section `pullbackDiag` to `extSect ρ`. -/
lemma pullbackToExt_pullbackDiag (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x : ToeplitzExt A α) :
    (pullbackToExt ρ).toNonUnitalStarAlgHom ((pullbackDiag A α).toNonUnitalStarAlgHom x) =
      (extSect ρ).toNonUnitalStarAlgHom x := rfl

/-- `pullbackToExt ρ` intertwines the projections `pullbackSnd` and `extSnd`. -/
lemma extSnd_pullbackToExt (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (p : PullbackSubalg A α) :
    (extSnd ρ).toNonUnitalStarAlgHom ((pullbackToExt ρ).toNonUnitalStarAlgHom p) =
      (pullbackSnd A α).toNonUnitalStarAlgHom p := rfl

/-- A matrix unit `matUnitOp ρ i 0 x` annihilates `shiftOp H` on the right. -/
lemma matUnitOp_zero_mul_shiftOp (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (i : ℕ) (x : ToeplitzExt A α) :
    matUnitOp ρ i 0 x * shiftOp H = 0 := by
  ext ξ m
  change (matUnitOp ρ i 0 x (shiftOp H ξ)) m = 0
  rw [matUnitOp_apply, shiftOp_apply_zero, map_zero, lp.single_zero]
  rfl

/-- Orthogonality of the corner embedding and shifted map into `ExtensionSubalg ρ`. -/
lemma ext_orth (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) (x₁ x₂ : ToeplitzExt A α) :
    ((extInl ρ).comp (CompactStabilization.cornerToCompact (ToeplitzExt A α))) x₁ *
      ((pullbackToExt ρ).toNonUnitalStarAlgHom.comp (pullbackShift A α)) x₂ = 0 := by
  refine Subtype.ext (Prod.ext ?_ (zero_mul _))
  change compactRep ρ (CompactStabilization.cornerToCompact (ToeplitzExt A α) x₁) *
    fockOfB ρ (ToeplitzExt.shiftEndo A α x₂) = 0
  rw [CompactStabilization.cornerToCompact_apply, compactRep_single]
  change matUnitOp ρ 0 0 x₁ *
    fockOfB ρ (ToeplitzExt.isometryV A α * (ToeplitzExt.extendAut A α).symm x₂ *
      star (ToeplitzExt.isometryV A α)) = 0
  rw [map_mul, map_mul, fockOfB, fockRep_isometryV, ← mul_assoc, ← mul_assoc,
    matUnitOp_zero_mul_shiftOp, zero_mul, zero_mul]

/-- The orthogonally split non-unital map
$\Psi_1 = (j \circ \mathrm{cornerToCompact}_B) + (\Lambda \circ q) : B \to \mathcal{E}$. -/
def extAltSectNonUnital (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ToeplitzExt A α →⋆ₙₐ[ℂ] ExtensionSubalg ρ :=
  orthAddHom
    ((extInl ρ).comp (CompactStabilization.cornerToCompact (ToeplitzExt A α)))
    ((pullbackToExt ρ).toNonUnitalStarAlgHom.comp (pullbackShift A α))
    (ext_orth ρ)

/-- The `(0, 0)` matrix unit at `1` equals the defect projection `1 - S S^*`. -/
lemma matUnitOp_zero_zero_one (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    matUnitOp ρ 0 0 1 = 1 - shiftOp H * star (shiftOp H) := by
  ext ξ m
  rw [one_sub_shiftOp_mul_star_apply, matUnitOp_apply, map_one]
  rfl

/-- Decomposition of the unilateral shift as `matUnitOp ρ 1 0 1 + S^2 S^*`. -/
lemma matUnitOp_one_zero_one (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    matUnitOp ρ 1 0 1 + shiftOp H * shiftOp H * star (shiftOp H) = shiftOp H := by
  calc matUnitOp ρ 1 0 1 + shiftOp H * shiftOp H * star (shiftOp H)
      = shiftOp H * matUnitOp ρ 0 0 1 + shiftOp H * (shiftOp H * star (shiftOp H)) := by
        congr 1
        ext ξ m
        change (matUnitOp ρ 1 0 1 ξ) m = (shiftOp H (matUnitOp ρ 0 0 1 ξ)) m
        rw [matUnitOp_apply, matUnitOp_apply, map_one, one_apply_eq_self, shiftOp_single]
    _ = shiftOp H * (1 - shiftOp H * star (shiftOp H)) +
          shiftOp H * (shiftOp H * star (shiftOp H)) := by rw [matUnitOp_zero_zero_one]
    _ = shiftOp H := by rw [← mul_add, sub_add_cancel, mul_one]

/-- The orthogonal sum map `extAltSectNonUnital ρ` preserves the unit `1`. -/
lemma extAltSectNonUnital_one (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    extAltSectNonUnital ρ 1 = 1 := by
  refine Subtype.ext (Prod.ext ?_ (zero_add (1 : ToeplitzExt A α)))
  change compactRep ρ (CompactStabilization.cornerToCompact (ToeplitzExt A α) 1) +
    fockOfB ρ (ToeplitzExt.shiftEndo A α 1) = 1
  rw [CompactStabilization.cornerToCompact_apply, compactRep_single, matUnitOp_zero_zero_one]
  change (1 - shiftOp H * star (shiftOp H)) +
    fockOfB ρ (ToeplitzExt.isometryV A α * (ToeplitzExt.extendAut A α).symm 1 *
      star (ToeplitzExt.isometryV A α)) = 1
  rw [map_one, mul_one, map_mul, map_star, fockOfB, fockRep_isometryV, sub_add_cancel]

/-- Unital upgrade of `extAltSectNonUnital`. -/
def extAltSect (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ToeplitzExt A α →⋆ₐ[ℂ] ExtensionSubalg ρ where
  toFun x := extAltSectNonUnital ρ x
  map_one' := extAltSectNonUnital_one ρ
  map_mul' := map_mul (extAltSectNonUnital ρ)
  map_zero' := map_zero (extAltSectNonUnital ρ)
  map_add' := map_add (extAltSectNonUnital ρ)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, extAltSectNonUnital_one ρ,
      Algebra.algebraMap_eq_smul_one]
  map_star' := map_star (extAltSectNonUnital ρ)

/-- Forgetting unitality on `extAltSect ρ` recovers `extAltSectNonUnital ρ`. -/
lemma extAltSect_toNonUnital (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (extAltSect ρ).toNonUnitalStarAlgHom = extAltSectNonUnital ρ := rfl

/-- Rotating isometry operator $V_t$ on $\ell^2(\mathbb{N}, H)$ connecting `shiftOp H` at $t = 0$
to `matUnitOp ρ 0 0 v + S^2 S^*` at $t = 1$. -/
def rotIsomOp (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) (t : unitInterval) :
    SeqHilb H →L[ℂ] SeqHilb H :=
  ((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) • matUnitOp ρ 1 0 1 +
    ((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) • matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) +
    shiftOp H * shiftOp H * star (shiftOp H)

/-- Each operator `rotIsomOp ρ t` is an isometry (`V_t^* V_t = 1`). -/
lemma rotIsomOp_star_mul (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) (t : unitInterval) :
    star (rotIsomOp ρ t) * rotIsomOp ρ t = 1 := by
  let c : ℂ := ((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ)
  let s : ℂ := ((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ)
  let T₁ := matUnitOp ρ 1 0 1
  let T₂ := matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α)
  let T₃ := shiftOp H * shiftOp H * star (shiftOp H)
  have hc : star c = c := Complex.conj_ofReal _
  have hs : star s = s := Complex.conj_ofReal _
  have h11 : star T₁ * T₁ = matUnitOp ρ 0 0 1 := by
    dsimp only [T₁]
    rw [← compactRep_single ρ 1 0 1, ← map_star, ← map_mul, CompactStabilization.star_single,
      star_one, CompactStabilization.single_mul_single]
    simp [compactRep_single]
  have h22 : star T₂ * T₂ = matUnitOp ρ 0 0 1 := by
    dsimp only [T₂]
    rw [← compactRep_single ρ 0 0 (ToeplitzExt.isometryV A α), ← map_star, ← map_mul,
      CompactStabilization.star_single, CompactStabilization.single_mul_single]
    simp [ToeplitzExt.isometryV_star_mul, compactRep_single]
  have h12 : star T₁ * T₂ = 0 := by
    dsimp only [T₁, T₂]
    rw [← compactRep_single ρ 1 0 1, ← compactRep_single ρ 0 0 (ToeplitzExt.isometryV A α),
      ← map_star, ← map_mul, CompactStabilization.star_single,
      CompactStabilization.single_mul_single]
    simp
  have h21 : star T₂ * T₁ = 0 := by
    have h := congrArg star h12
    simpa only [star_mul, star_star, star_zero] using h
  have h13 : star T₁ * T₃ = 0 := by
    have hst1 : star T₁ = matUnitOp ρ 0 1 1 := by
      dsimp only [T₁]
      rw [← compactRep_single ρ 1 0 1, ← map_star, CompactStabilization.star_single, star_one,
        compactRep_single]
    rw [hst1]
    ext ξ m
    change (matUnitOp ρ 0 1 1 (shiftOp H (shiftOp H (star (shiftOp H) ξ)))) m = 0
    rw [matUnitOp_apply, shiftOp_apply_succ, shiftOp_apply_zero, map_zero, lp.single_zero]
    rfl
  have h31 : star T₃ * T₁ = 0 := by
    have h := congrArg star h13
    simpa only [star_mul, star_star, star_zero] using h
  have h23 : star T₂ * T₃ = 0 := by
    have hst2 : star T₂ = matUnitOp ρ 0 0 (star (ToeplitzExt.isometryV A α)) := by
      dsimp only [T₂]
      rw [← compactRep_single ρ 0 0 (ToeplitzExt.isometryV A α), ← map_star,
        CompactStabilization.star_single, compactRep_single]
    rw [hst2]
    change matUnitOp ρ 0 0 (star (ToeplitzExt.isometryV A α)) *
      (shiftOp H * shiftOp H * star (shiftOp H)) = 0
    rw [← mul_assoc, ← mul_assoc, matUnitOp_zero_mul_shiftOp, zero_mul, zero_mul]
  have h32 : star T₃ * T₂ = 0 := by
    have h := congrArg star h23
    simpa only [star_mul, star_star, star_zero] using h
  have h33 : star T₃ * T₃ = shiftOp H * star (shiftOp H) := by
    simp only [T₃, star_mul, star_star]
    calc shiftOp H * (star (shiftOp H) * star (shiftOp H)) *
            (shiftOp H * shiftOp H * star (shiftOp H))
        = shiftOp H * star (shiftOp H) * ((star (shiftOp H) * shiftOp H) * shiftOp H) *
            star (shiftOp H) := by simp only [mul_assoc]
      _ = shiftOp H * (star (shiftOp H) * shiftOp H) * star (shiftOp H) := by
          conv_lhs => rw [star_shiftOp_mul_shiftOp, one_mul]
          simp only [mul_assoc]
      _ = shiftOp H * star (shiftOp H) := by
          conv_lhs => rw [star_shiftOp_mul_shiftOp, mul_one]
  have hcs : c * c + s * s = 1 := by
    have hr := Real.cos_sq_add_sin_sq (Real.pi * (t : ℝ) / 2)
    have hc' := congrArg (fun r : ℝ ↦ (r : ℂ)) hr
    rw [Complex.ofReal_add, sq, sq, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_one] at hc'
    exact hc'
  change star (c • T₁ + s • T₂ + T₃) * (c • T₁ + s • T₂ + T₃) = 1
  simp only [star_add, star_smul, hc, hs, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, h11, h22, h12, h21, h13, h31, h23, h32, h33, smul_zero, add_zero, zero_add]
  rw [← add_smul, hcs, one_smul, matUnitOp_zero_zero_one, sub_add_cancel]

/-- Each rotating isometry `rotIsomOp ρ t` is covariant with `fockOfB ρ ∘ ofA`. -/
lemma rotIsomOp_cov (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) (t : unitInterval) (a : A) :
    rotIsomOp ρ t * fockOfB ρ (ToeplitzExt.ofA A α a) =
      fockOfB ρ (ToeplitzExt.ofA A α (α a)) * rotIsomOp ρ t := by
  have h1 : matUnitOp ρ 1 0 1 * fockOfB ρ (ToeplitzExt.ofA A α a) =
      fockOfB ρ (ToeplitzExt.ofA A α (α a)) * matUnitOp ρ 1 0 1 := by
    rw [fockOfB, fockRep_ofA, fockRep_ofA]
    ext ξ m
    change (matUnitOp ρ 1 0 1 (diagRep (ρ.comp (ToeplitzExt.ofA A α)) α a ξ)) m =
      (diagRep (ρ.comp (ToeplitzExt.ofA A α)) α (α a) (matUnitOp ρ 1 0 1 ξ)) m
    rw [diagRep_apply, matUnitOp_apply, matUnitOp_apply, diagRep_apply, map_one,
      one_apply_eq_self]
    by_cases hm : m = 1
    · subst hm
      simp only [lp.single_apply_self, StarAlgHom.comp_apply, Nat.cast_zero, neg_zero,
        autPow_zero, Nat.cast_one, autPow_neg_one, α.symm_apply_apply]
      rfl
    · simp only [lp.single_apply_ne (E := fun _ : ℕ ↦ H) 2 1 _ hm, map_zero]
  have h2 : matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) * fockOfB ρ (ToeplitzExt.ofA A α a) =
      fockOfB ρ (ToeplitzExt.ofA A α (α a)) * matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) := by
    rw [fockOfB, fockRep_ofA, fockRep_ofA]
    ext ξ m
    change (matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α)
      (diagRep (ρ.comp (ToeplitzExt.ofA A α)) α a ξ)) m =
      (diagRep (ρ.comp (ToeplitzExt.ofA A α)) α (α a)
        (matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) ξ)) m
    rw [diagRep_apply, matUnitOp_apply, matUnitOp_apply, diagRep_apply]
    by_cases hm : m = 0
    · subst hm
      simp only [lp.single_apply_self, StarAlgHom.comp_apply, Nat.cast_zero, neg_zero,
        autPow_zero]
      have hmul : ρ (ToeplitzExt.isometryV A α) * ρ (ToeplitzExt.ofA A α a) =
          ρ (ToeplitzExt.ofA A α (α a)) * ρ (ToeplitzExt.isometryV A α) := by
        rw [← map_mul, ← map_mul, ToeplitzExt.isometryV_mul_ofA]
      exact congrArg (fun T : H →L[ℂ] H ↦ T (ξ 0)) hmul
    · simp only [lp.single_apply_ne (E := fun _ : ℕ ↦ H) 2 0 _ hm, map_zero]
  have h3 : (shiftOp H * shiftOp H * star (shiftOp H)) * fockOfB ρ (ToeplitzExt.ofA A α a) =
      fockOfB ρ (ToeplitzExt.ofA A α (α a)) * (shiftOp H * shiftOp H * star (shiftOp H)) := by
    have hshift : ∀ b : A, shiftOp H * fockOfB ρ (ToeplitzExt.ofA A α b) =
        fockOfB ρ (ToeplitzExt.ofA A α (α b)) * shiftOp H := fun b ↦ by
      rw [fockOfB, fockRep_ofA, fockRep_ofA]
      exact shiftOp_mul_diagRep _ α b
    have hstar : star (shiftOp H) * fockOfB ρ (ToeplitzExt.ofA A α a) =
        fockOfB ρ (ToeplitzExt.ofA A α (α.symm a)) * star (shiftOp H) := by
      have h := congrArg star (hshift (star (α.symm a)))
      simp only [star_mul, ← map_star, α.apply_symm_apply, star_star] at h
      exact h.symm
    calc (shiftOp H * shiftOp H * star (shiftOp H)) * fockOfB ρ (ToeplitzExt.ofA A α a)
        = shiftOp H * shiftOp H * (star (shiftOp H) * fockOfB ρ (ToeplitzExt.ofA A α a)) := by
          simp only [mul_assoc]
      _ = shiftOp H * (shiftOp H * fockOfB ρ (ToeplitzExt.ofA A α (α.symm a))) *
            star (shiftOp H) := by rw [hstar]; simp only [mul_assoc]
      _ = (shiftOp H * fockOfB ρ (ToeplitzExt.ofA A α a)) * shiftOp H *
            star (shiftOp H) := by rw [hshift, α.apply_symm_apply]; simp only [mul_assoc]
      _ = fockOfB ρ (ToeplitzExt.ofA A α (α a)) * (shiftOp H * shiftOp H * star (shiftOp H)) := by
          rw [hshift]; simp only [mul_assoc]
  simp only [rotIsomOp, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, h3]

/-- Rotating isometry inside `ExtensionSubalg ρ`. -/
def extRotIsom (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) (t : unitInterval) :
    ExtensionSubalg ρ :=
  ⟨(rotIsomOp ρ t, ToeplitzExt.isometryV A α), by
    change rotIsomOp ρ t - fockOfB ρ (ToeplitzExt.isometryV A α) ∈ Set.range (compactRep ρ)
    rw [fockOfB, fockRep_isometryV]
    let c : ℂ := ((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ)
    let s : ℂ := ((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ)
    refine ⟨(c - 1) • CompactStabilization.single _ 1 0 1 +
      s • CompactStabilization.single _ 0 0 (ToeplitzExt.isometryV A α), ?_⟩
    rw [map_add, map_smul, map_smul, compactRep_single, compactRep_single, sub_smul, one_smul]
    have hT : shiftOp H * shiftOp H * star (shiftOp H) - shiftOp H = -matUnitOp ρ 1 0 1 := by
      calc shiftOp H * shiftOp H * star (shiftOp H) - shiftOp H
          = (matUnitOp ρ 1 0 1 + shiftOp H * shiftOp H * star (shiftOp H)) -
              matUnitOp ρ 1 0 1 - shiftOp H := by abel
        _ = shiftOp H - matUnitOp ρ 1 0 1 - shiftOp H := by rw [matUnitOp_one_zero_one ρ]
        _ = -matUnitOp ρ 1 0 1 := by abel
    change c • matUnitOp ρ 1 0 1 - matUnitOp ρ 1 0 1 +
      s • matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) =
      (c • matUnitOp ρ 1 0 1 + s • matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) +
        shiftOp H * shiftOp H * star (shiftOp H)) - shiftOp H
    calc c • matUnitOp ρ 1 0 1 - matUnitOp ρ 1 0 1 +
            s • matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α)
        = c • matUnitOp ρ 1 0 1 + s • matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) +
            (-matUnitOp ρ 1 0 1) := by abel
      _ = c • matUnitOp ρ 1 0 1 + s • matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) +
            (shiftOp H * shiftOp H * star (shiftOp H) - shiftOp H) := by rw [← hT]
      _ = (c • matUnitOp ρ 1 0 1 + s • matUnitOp ρ 0 0 (ToeplitzExt.isometryV A α) +
            shiftOp H * shiftOp H * star (shiftOp H)) - shiftOp H := by abel⟩

/-- Homotopy $\Phi_t : \mathcal{T}(A, \alpha) \to \mathcal{E}$ connecting `extSect ρ` at $t = 0$
to `extAltSect ρ` at $t = 1$. -/
def extHomotopy (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) (t : unitInterval) :
    ToeplitzExt A α →⋆ₐ[ℂ] ExtensionSubalg ρ :=
  ToeplitzExt.lift ((extSect ρ).comp (ToeplitzExt.ofA A α)) (extRotIsom ρ t)
    (Subtype.ext (Prod.ext (rotIsomOp_star_mul ρ t) ToeplitzExt.isometryV_star_mul))
    (fun a ↦ Subtype.ext (Prod.ext (rotIsomOp_cov ρ t a) (ToeplitzExt.isometryV_mul_ofA a)))

/-- At `t = 0`, the homotopy `extHomotopy ρ` evaluates to `extSect ρ`. -/
lemma extHomotopy_zero (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    extHomotopy ρ 0 = extSect ρ := by
  refine ToeplitzExt.hom_ext (fun a ↦ ToeplitzExt.lift_ofA _ _ _ _ a) ?_
  rw [extHomotopy, ToeplitzExt.lift_isometryV]
  refine Subtype.ext (Prod.ext ?_ rfl)
  change rotIsomOp ρ 0 = fockOfB ρ (ToeplitzExt.isometryV A α)
  rw [rotIsomOp, fockOfB, fockRep_isometryV]
  simp only [Set.Icc.coe_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]
  exact matUnitOp_one_zero_one ρ

/-- At `t = 1`, the homotopy `extHomotopy ρ` evaluates to `extAltSect ρ`. -/
lemma extHomotopy_one (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    extHomotopy ρ 1 = extAltSect ρ := by
  refine ToeplitzExt.hom_ext (fun a ↦ ?_) ?_
  · rw [extHomotopy, ToeplitzExt.lift_ofA]
    refine Subtype.ext (Prod.ext ?_ (zero_add (ToeplitzExt.ofA A α a)).symm)
    change fockOfB ρ (ToeplitzExt.ofA A α a) =
      compactRep ρ (CompactStabilization.cornerToCompact _ (ToeplitzExt.ofA A α a)) +
      fockOfB ρ (ToeplitzExt.shiftEndo A α (ToeplitzExt.ofA A α a))
    rw [CompactStabilization.cornerToCompact_apply]
    have hcomp := DFunLike.congr_fun (fockOfB_comp_compactEmbedding ρ)
      (CompactStabilization.single A 0 0 a)
    simp only [NonUnitalStarAlgHom.comp_apply, StarAlgHom.coe_toNonUnitalStarAlgHom,
      CompactStabilization.map_single] at hcomp
    rw [← hcomp, ← map_add, ToeplitzExt.compactEmbedding_single, ToeplitzExt.shiftEndo_ofA]
    simp only [pow_zero, one_mul, mul_one]
    rw [ToeplitzExt.defectProj_def, mul_sub, mul_one, sub_add_cancel]
  · rw [extHomotopy, ToeplitzExt.lift_isometryV]
    refine Subtype.ext (Prod.ext ?_ (zero_add (ToeplitzExt.isometryV A α)).symm)
    change rotIsomOp ρ 1 =
      compactRep ρ (CompactStabilization.cornerToCompact _ (ToeplitzExt.isometryV A α)) +
      fockOfB ρ (ToeplitzExt.shiftEndo A α (ToeplitzExt.isometryV A α))
    rw [rotIsomOp, CompactStabilization.cornerToCompact_apply, compactRep_single,
      ToeplitzExt.shiftEndo_isometryV, map_mul, map_mul, map_star, fockOfB, fockRep_isometryV]
    simp only [Set.Icc.coe_one, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add]

private lemma extHomotopy_of_single (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (t : unitInterval) (m n : ℕ) (a : A) :
    extHomotopy ρ t (EnvelopingCStar.of (B := ToeplitzPoly.l1Bound)
      (hB := ToeplitzPoly.l1Bound_nonneg) (ToeplitzPoly.single (α := α) m n a)) =
      extSect ρ (ToeplitzExt.ofA A α a) * extRotIsom ρ t ^ m * star (extRotIsom ρ t) ^ n := by
  have h1 : EnvelopingCStar.of (B := ToeplitzPoly.l1Bound)
      (hB := ToeplitzPoly.l1Bound_nonneg) (ToeplitzPoly.single (α := α) m n a) =
      ToeplitzExt.ofA A α a * ToeplitzExt.isometryV A α ^ m *
        star (ToeplitzExt.isometryV A α) ^ n := ToeplitzExt.of_single m n a
  rw [h1, map_mul, map_mul, map_pow, map_pow, map_star]
  simp only [extHomotopy, ToeplitzExt.lift_ofA, ToeplitzExt.lift_isometryV,
    StarAlgHom.comp_apply]

/-- Pointwise continuity of the homotopy `t ↦ extHomotopy ρ t` on `ToeplitzExt A α`. -/
lemma continuous_extHomotopy (ρ : ToeplitzExt A α →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x : ToeplitzExt A α) :
    Continuous fun t : unitInterval ↦ (extHomotopy ρ t).toNonUnitalStarAlgHom x := by
  have hcont_V : Continuous fun t : unitInterval ↦ (extRotIsom ρ t).val := by
    refine Continuous.prodMk ?_ continuous_const
    have hθ : Continuous fun t : unitInterval ↦ Real.pi * (t : ℝ) / 2 :=
      (continuous_const.mul continuous_subtypeVal).div_const 2
    have hc : Continuous fun t : unitInterval ↦
        ((Real.cos (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)
    have hs : Continuous fun t : unitInterval ↦
        ((Real.sin (Real.pi * (t : ℝ) / 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)
    exact ((hc.smul continuous_const).add (hs.smul continuous_const)).add continuous_const
  refine continuous_of_dense_contractive
    (fun t ↦ (extHomotopy ρ t).toNonUnitalStarAlgHom)
    (EnvelopingCStar.denseRange_of (R := ToeplitzPoly A α)
      (B := ToeplitzPoly.l1Bound) (hB := ToeplitzPoly.l1Bound_nonneg))
    ?_ x
  rintro _ ⟨f, rfl⟩
  rw [ToeplitzPoly.eq_sum_single f, map_sum]
  let term : ℕ × ℕ → unitInterval → ExtensionSubalg ρ := fun p t ↦
    extSect ρ (ToeplitzExt.ofA A α (f.toFinsupp p)) *
      extRotIsom ρ t ^ p.1 * star (extRotIsom ρ t) ^ p.2
  have hsum : (fun t : unitInterval ↦
      (extHomotopy ρ t).toNonUnitalStarAlgHom
        (∑ p ∈ f.toFinsupp.support, EnvelopingCStar.of (ToeplitzPoly.single p.1 p.2
          (f.toFinsupp p)))) =
      fun t : unitInterval ↦ ∑ p ∈ f.toFinsupp.support, term p t := by
    funext t
    change extHomotopy ρ t (∑ p ∈ f.toFinsupp.support,
      EnvelopingCStar.of (ToeplitzPoly.single p.1 p.2 (f.toFinsupp p))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ extHomotopy_of_single ρ t p.1 p.2 (f.toFinsupp p)
  rw [hsum]
  have hsum_val_cont : Continuous fun t : unitInterval ↦
      (∑ p ∈ f.toFinsupp.support, term p t : ExtensionSubalg ρ).val := by
    refine Finset.induction_on f.toFinsupp.support ?_ ?_
    · refine (continuous_const : Continuous fun _ : unitInterval ↦
        (0 : (SeqHilb H →L[ℂ] SeqHilb H) × ToeplitzExt A α)).congr fun _ ↦ ?_
      simp only [Finset.sum_empty, ZeroMemClass.coe_zero]
    · intro p s hp ih
      have hct : Continuous fun t : unitInterval ↦ (term p t).val := by
        have hterm_val : (fun t : unitInterval ↦ (term p t).val) =
            fun t : unitInterval ↦
              (extSect ρ (ToeplitzExt.ofA A α (f.toFinsupp p))).val *
                (extRotIsom ρ t).val ^ p.1 * star (extRotIsom ρ t).val ^ p.2 := by
          funext t
          simp only [term, MulMemClass.coe_mul, SubmonoidClass.coe_pow, StarMemClass.coe_star]
        rw [hterm_val]
        exact (continuous_const.mul (hcont_V.pow p.1)).mul ((continuous_star.comp hcont_V).pow p.2)
      exact (hct.add ih).congr fun t ↦ by
        simp only [Finset.sum_insert hp, AddMemClass.coe_add, Pi.add_apply]
  exact Metric.continuous_iff.mpr fun t₀ ε hε ↦ Metric.continuous_iff.mp hsum_val_cont t₀ ε hε

end ExtensionAlgebra

/-! ### 4. Main K-Theory Equivalence Theorems -/

section ToeplitzKTheoryEquivalence

universe u

/-- The `NonUnitalK0` split-exact retraction is a left inverse to `NonUnitalK0.map j`. -/
lemma NonUnitalK0.splitExactRetract_comp_j {I E Q : Type*}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hex : ∀ e, q e = 0 ↔ e ∈ Set.range j) (x : NonUnitalK0 I) :
    NonUnitalK0.splitExactRetract hj hqs hex (NonUnitalK0.map j x) = x :=
  CStarAlgebra.splitExactRetract_comp_j
    (NonUnitalK0.splitExact_injective hj hqs hex)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
        show q.comp s = NonUnitalStarAlgHom.id ℂ Q by ext a; exact hqs a,
        NonUnitalK0.map_id, AddMonoidHom.id_apply])
    (NonUnitalK0.splitExact_ker_eq_range hj hqs hex) x

/-- The `NonUnitalK0` split-exact retraction vanishes on the image of `NonUnitalK0.map s`. -/
lemma NonUnitalK0.splitExactRetract_comp_s {I E Q : Type*}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hex : ∀ e, q e = 0 ↔ e ∈ Set.range j) (z : NonUnitalK0 Q) :
    NonUnitalK0.splitExactRetract hj hqs hex (NonUnitalK0.map s z) = 0 :=
  CStarAlgebra.splitExactRetract_comp_s
    (NonUnitalK0.splitExact_injective hj hqs hex)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
        show q.comp s = NonUnitalStarAlgHom.id ℂ Q by ext a; exact hqs a,
        NonUnitalK0.map_id, AddMonoidHom.id_apply])
    (NonUnitalK0.splitExact_ker_eq_range hj hqs hex) z

/-- Naturality of `NonUnitalK0.splitExactRetract` under morphisms of split exact sequences. -/
lemma NonUnitalK0.splitExactRetract_natural {I₁ E₁ Q₁ I₂ E₂ Q₂ : Type*}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra Q₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra E₂] [NonUnitalCStarAlgebra Q₂]
    {j₁ : I₁ →⋆ₙₐ[ℂ] E₁} {q₁ : E₁ →⋆ₙₐ[ℂ] Q₁} {s₁ : Q₁ →⋆ₙₐ[ℂ] E₁}
    (hj₁ : Function.Injective j₁) (hqs₁ : ∀ z, q₁ (s₁ z) = z)
    (hex₁ : ∀ e, q₁ e = 0 ↔ e ∈ Set.range j₁)
    {j₂ : I₂ →⋆ₙₐ[ℂ] E₂} {q₂ : E₂ →⋆ₙₐ[ℂ] Q₂} {s₂ : Q₂ →⋆ₙₐ[ℂ] E₂}
    (hj₂ : Function.Injective j₂) (hqs₂ : ∀ z, q₂ (s₂ z) = z)
    (hex₂ : ∀ e, q₂ e = 0 ↔ e ∈ Set.range j₂)
    (fI : I₁ →⋆ₙₐ[ℂ] I₂) (fE : E₁ →⋆ₙₐ[ℂ] E₂) (fQ : Q₁ →⋆ₙₐ[ℂ] Q₂)
    (hJ : ∀ x, fE (j₁ x) = j₂ (fI x))
    (hQ : ∀ y, fQ (q₁ y) = q₂ (fE y))
    (hS : ∀ z, fE (s₁ z) = s₂ (fQ z)) (y : NonUnitalK0 E₁) :
    NonUnitalK0.splitExactRetract hj₂ hqs₂ hex₂ (NonUnitalK0.map fE y) =
      NonUnitalK0.map fI (NonUnitalK0.splitExactRetract hj₁ hqs₁ hex₁ y) :=
  CStarAlgebra.splitExactRetract_natural
    (NonUnitalK0.splitExact_injective hj₁ hqs₁ hex₁)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
        show q₁.comp s₁ = NonUnitalStarAlgHom.id ℂ Q₁ by ext a; exact hqs₁ a,
        NonUnitalK0.map_id, AddMonoidHom.id_apply])
    (NonUnitalK0.splitExact_ker_eq_range hj₁ hqs₁ hex₁)
    (NonUnitalK0.splitExact_injective hj₂ hqs₂ hex₂)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
        show q₂.comp s₂ = NonUnitalStarAlgHom.id ℂ Q₂ by ext a; exact hqs₂ a,
        NonUnitalK0.map_id, AddMonoidHom.id_apply])
    (NonUnitalK0.splitExact_ker_eq_range hj₂ hqs₂ hex₂)
    (NonUnitalK0.map fI) (NonUnitalK0.map fE) (NonUnitalK0.map fQ)
    (fun x ↦ by
      rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
        ← NonUnitalK0.map_comp]
      exact DFunLike.congr_fun (NonUnitalK0.map_congr hJ) x)
    (fun y' ↦ by
      rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
        ← NonUnitalK0.map_comp]
      exact DFunLike.congr_fun (NonUnitalK0.map_congr hQ) y')
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
        ← NonUnitalK0.map_comp]
      exact DFunLike.congr_fun (NonUnitalK0.map_congr hS) z)
    y

/-- The `NonUnitalK1` split-exact retraction is a left inverse to `NonUnitalK1.map j`. -/
lemma NonUnitalK1.splitExactRetract_comp_j {I E Q : Type*}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hex : ∀ e, q e = 0 ↔ e ∈ Set.range j) (x : NonUnitalK1 I) :
    NonUnitalK1.splitExactRetract hj hqs hex (NonUnitalK1.map j x) = x :=
  CStarAlgebra.splitExactRetract_comp_j
    (NonUnitalK1.splitExact_injective hj hqs hex)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
        show q.comp s = NonUnitalStarAlgHom.id ℂ Q by ext a; exact hqs a,
        NonUnitalK1.map_id, AddMonoidHom.id_apply])
    (NonUnitalK1.splitExact_ker_eq_range hj hqs hex) x

/-- The `NonUnitalK1` split-exact retraction vanishes on the image of `NonUnitalK1.map s`. -/
lemma NonUnitalK1.splitExactRetract_comp_s {I E Q : Type*}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hex : ∀ e, q e = 0 ↔ e ∈ Set.range j) (z : NonUnitalK1 Q) :
    NonUnitalK1.splitExactRetract hj hqs hex (NonUnitalK1.map s z) = 0 :=
  CStarAlgebra.splitExactRetract_comp_s
    (NonUnitalK1.splitExact_injective hj hqs hex)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
        show q.comp s = NonUnitalStarAlgHom.id ℂ Q by ext a; exact hqs a,
        NonUnitalK1.map_id, AddMonoidHom.id_apply])
    (NonUnitalK1.splitExact_ker_eq_range hj hqs hex) z

/-- Naturality of `NonUnitalK1.splitExactRetract` under morphisms of split exact sequences. -/
lemma NonUnitalK1.splitExactRetract_natural {I₁ E₁ Q₁ I₂ E₂ Q₂ : Type*}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra Q₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra E₂] [NonUnitalCStarAlgebra Q₂]
    {j₁ : I₁ →⋆ₙₐ[ℂ] E₁} {q₁ : E₁ →⋆ₙₐ[ℂ] Q₁} {s₁ : Q₁ →⋆ₙₐ[ℂ] E₁}
    (hj₁ : Function.Injective j₁) (hqs₁ : ∀ z, q₁ (s₁ z) = z)
    (hex₁ : ∀ e, q₁ e = 0 ↔ e ∈ Set.range j₁)
    {j₂ : I₂ →⋆ₙₐ[ℂ] E₂} {q₂ : E₂ →⋆ₙₐ[ℂ] Q₂} {s₂ : Q₂ →⋆ₙₐ[ℂ] E₂}
    (hj₂ : Function.Injective j₂) (hqs₂ : ∀ z, q₂ (s₂ z) = z)
    (hex₂ : ∀ e, q₂ e = 0 ↔ e ∈ Set.range j₂)
    (fI : I₁ →⋆ₙₐ[ℂ] I₂) (fE : E₁ →⋆ₙₐ[ℂ] E₂) (fQ : Q₁ →⋆ₙₐ[ℂ] Q₂)
    (hJ : ∀ x, fE (j₁ x) = j₂ (fI x))
    (hQ : ∀ y, fQ (q₁ y) = q₂ (fE y))
    (hS : ∀ z, fE (s₁ z) = s₂ (fQ z)) (y : NonUnitalK1 E₁) :
    NonUnitalK1.splitExactRetract hj₂ hqs₂ hex₂ (NonUnitalK1.map fE y) =
      NonUnitalK1.map fI (NonUnitalK1.splitExactRetract hj₁ hqs₁ hex₁ y) :=
  CStarAlgebra.splitExactRetract_natural
    (NonUnitalK1.splitExact_injective hj₁ hqs₁ hex₁)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
        show q₁.comp s₁ = NonUnitalStarAlgHom.id ℂ Q₁ by ext a; exact hqs₁ a,
        NonUnitalK1.map_id, AddMonoidHom.id_apply])
    (NonUnitalK1.splitExact_ker_eq_range hj₁ hqs₁ hex₁)
    (NonUnitalK1.splitExact_injective hj₂ hqs₂ hex₂)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
        show q₂.comp s₂ = NonUnitalStarAlgHom.id ℂ Q₂ by ext a; exact hqs₂ a,
        NonUnitalK1.map_id, AddMonoidHom.id_apply])
    (NonUnitalK1.splitExact_ker_eq_range hj₂ hqs₂ hex₂)
    (NonUnitalK1.map fI) (NonUnitalK1.map fE) (NonUnitalK1.map fQ)
    (fun x ↦ by
      rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
        ← NonUnitalK1.map_comp]
      exact DFunLike.congr_fun (NonUnitalK1.map_congr hJ) x)
    (fun y' ↦ by
      rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
        ← NonUnitalK1.map_comp]
      exact DFunLike.congr_fun (NonUnitalK1.map_congr hQ) y')
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
        ← NonUnitalK1.map_comp]
      exact DFunLike.congr_fun (NonUnitalK1.map_congr hS) z)
    y

/-- **Cuntz's Toeplitz $K_0$-equivalence theorem**: for every unital complex $C^*$-algebra `A`
and $\ast$-automorphism `α : A ≃⋆ₐ[ℂ] A`, the canonical embedding
$\iota : A \to \mathcal{T}(A, \alpha)$ induces an isomorphism on `NonUnitalK0`. -/
theorem NonUnitalK0.map_toeplitzOfA_bijective (A : Type u) [CStarAlgebra A]
    (α : A ≃⋆ₐ[ℂ] A) :
    Function.Bijective (NonUnitalK0.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom) := by
  obtain ⟨H, _, _, _, ρ, hρ_iso⟩ :=
    CStarAlgebra.exists_unital_isometric_starAlgHom (ToeplitzExt A α)
  let rP := NonUnitalK0.splitExactRetract
    (pullbackInl_injective A α) (pullbackSnd_pullbackDiag A α) (pullback_exact A α)
  let rE := NonUnitalK0.splitExactRetract
    (extInl_injective ρ hρ_iso.injective) (extSnd_extSect ρ) (ext_exact ρ)
  have hKι : ∀ a : NonUnitalK0 A,
      NonUnitalK0.map (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
        (NonUnitalK0.map (CompactStabilization.cornerToCompact A) a) =
      NonUnitalK0.map (CompactStabilization.cornerToCompact (ToeplitzExt A α))
        (NonUnitalK0.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom a) := fun a ↦ by
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
      ← NonUnitalK0.map_comp]
    have hcomp : (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom).comp
        (CompactStabilization.cornerToCompact A) =
        (CompactStabilization.cornerToCompact (ToeplitzExt A α)).comp
          (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom := by
      ext x
      simp [CompactStabilization.cornerToCompact_apply, CompactStabilization.map_single]
    rw [hcomp]
  have hnat : ∀ p : NonUnitalK0 (PullbackSubalg A α),
      rE (NonUnitalK0.map (pullbackToExt ρ).toNonUnitalStarAlgHom p) =
        NonUnitalK0.map (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
          (rP p) := fun p ↦
    NonUnitalK0.splitExactRetract_natural
      (pullbackInl_injective A α) (pullbackSnd_pullbackDiag A α) (pullback_exact A α)
      (extInl_injective ρ hρ_iso.injective) (extSnd_extSect ρ) (ext_exact ρ)
      (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
      (pullbackToExt ρ).toNonUnitalStarAlgHom
      (NonUnitalStarAlgHom.id ℂ (ToeplitzExt A α))
      (pullbackToExt_pullbackInl ρ) (fun z ↦ (extSnd_pullbackToExt ρ z).symm)
      (pullbackToExt_pullbackDiag ρ) p
  have hleft : ∀ a : NonUnitalK0 A,
      NonUnitalK0.map (CompactStabilization.cornerToCompact A) a +
        rP (NonUnitalK0.map (pullbackShift A α)
          (NonUnitalK0.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom a)) = 0 := fun a ↦ by
    have horth := NonUnitalK0.map_orthAdd
      ((pullbackInl A α).comp (CompactStabilization.cornerToCompact A))
      ((pullbackShift A α).comp (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
      (pullback_orth A α)
    rw [pullback_orthAdd_eq_diag] at horth
    have happ := congrArg rP (DFunLike.congr_fun horth a)
    simp only [AddMonoidHom.add_apply, NonUnitalK0.map_comp, AddMonoidHom.comp_apply,
      map_add] at happ
    have hdiag0 : rP (NonUnitalK0.map (pullbackDiag A α).toNonUnitalStarAlgHom
        (NonUnitalK0.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom a)) = 0 :=
      NonUnitalK0.splitExactRetract_comp_s _ _ _ _
    have hinl : rP (NonUnitalK0.map (pullbackInl A α)
        (NonUnitalK0.map (CompactStabilization.cornerToCompact A) a)) =
        NonUnitalK0.map (CompactStabilization.cornerToCompact A) a :=
      NonUnitalK0.splitExactRetract_comp_j _ _ _ _
    rw [hdiag0, hinl] at happ
    exact happ.symm
  have hright : ∀ b : NonUnitalK0 (ToeplitzExt A α),
      NonUnitalK0.map (CompactStabilization.cornerToCompact (ToeplitzExt A α)) b +
        rE (NonUnitalK0.map (pullbackToExt ρ).toNonUnitalStarAlgHom
          (NonUnitalK0.map (pullbackShift A α) b)) = 0 := fun b ↦ by
    have hhom := NonUnitalK0.map_eq_of_homotopy (continuous_extHomotopy ρ)
    have heq : NonUnitalK0.map (extSect ρ).toNonUnitalStarAlgHom =
        NonUnitalK0.map (extAltSectNonUnital ρ) := by
      simpa only [extHomotopy_zero, extHomotopy_one, extAltSect_toNonUnital] using hhom
    have horth := NonUnitalK0.map_orthAdd
      ((extInl ρ).comp (CompactStabilization.cornerToCompact (ToeplitzExt A α)))
      ((pullbackToExt ρ).toNonUnitalStarAlgHom.comp (pullbackShift A α))
      (ext_orth ρ)
    have hcomb : NonUnitalK0.map (extSect ρ).toNonUnitalStarAlgHom =
        NonUnitalK0.map ((extInl ρ).comp (CompactStabilization.cornerToCompact (ToeplitzExt A α))) +
        NonUnitalK0.map ((pullbackToExt ρ).toNonUnitalStarAlgHom.comp (pullbackShift A α)) :=
      heq.trans horth
    have happ := congrArg rE (DFunLike.congr_fun hcomb b)
    simp only [AddMonoidHom.add_apply, NonUnitalK0.map_comp, AddMonoidHom.comp_apply,
      map_add] at happ
    have hsect0 : rE (NonUnitalK0.map (extSect ρ).toNonUnitalStarAlgHom b) = 0 :=
      NonUnitalK0.splitExactRetract_comp_s _ _ _ _
    have hinl : rE (NonUnitalK0.map (extInl ρ)
        (NonUnitalK0.map (CompactStabilization.cornerToCompact (ToeplitzExt A α)) b)) =
        NonUnitalK0.map (CompactStabilization.cornerToCompact (ToeplitzExt A α)) b :=
      NonUnitalK0.splitExactRetract_comp_j _ _ _ _
    rw [hsect0, hinl] at happ
    exact happ.symm
  exact bijective_of_cuntz_diagram
    (NonUnitalK0.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
    (NonUnitalK0.map (CompactStabilization.cornerToCompact A))
    (NonUnitalK0.map_cornerToCompact_bijective A)
    (NonUnitalK0.map (CompactStabilization.cornerToCompact (ToeplitzExt A α)))
    (NonUnitalK0.map_cornerToCompact_bijective (ToeplitzExt A α))
    (NonUnitalK0.map (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom))
    hKι rP rE (NonUnitalK0.map (pullbackToExt ρ).toNonUnitalStarAlgHom) hnat
    (NonUnitalK0.map (pullbackShift A α)) hleft hright

/-- **Cuntz's Toeplitz $K_1$-equivalence theorem**: for every unital complex $C^*$-algebra `A`
and $\ast$-automorphism `α : A ≃⋆ₐ[ℂ] A`, the canonical embedding
$\iota : A \to \mathcal{T}(A, \alpha)$ induces an isomorphism on `NonUnitalK1`. -/
theorem NonUnitalK1.map_toeplitzOfA_bijective (A : Type u) [CStarAlgebra A]
    (α : A ≃⋆ₐ[ℂ] A) :
    Function.Bijective (NonUnitalK1.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom) := by
  obtain ⟨H, _, _, _, ρ, hρ_iso⟩ :=
    CStarAlgebra.exists_unital_isometric_starAlgHom (ToeplitzExt A α)
  let rP := NonUnitalK1.splitExactRetract
    (pullbackInl_injective A α) (pullbackSnd_pullbackDiag A α) (pullback_exact A α)
  let rE := NonUnitalK1.splitExactRetract
    (extInl_injective ρ hρ_iso.injective) (extSnd_extSect ρ) (ext_exact ρ)
  have hKι : ∀ a : NonUnitalK1 A,
      NonUnitalK1.map (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
        (NonUnitalK1.map (CompactStabilization.cornerToCompact A) a) =
      NonUnitalK1.map (CompactStabilization.cornerToCompact (ToeplitzExt A α))
        (NonUnitalK1.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom a) := fun a ↦ by
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
      ← NonUnitalK1.map_comp]
    have hcomp : (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom).comp
        (CompactStabilization.cornerToCompact A) =
        (CompactStabilization.cornerToCompact (ToeplitzExt A α)).comp
          (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom := by
      ext x
      simp [CompactStabilization.cornerToCompact_apply, CompactStabilization.map_single]
    rw [hcomp]
  have hnat : ∀ p : NonUnitalK1 (PullbackSubalg A α),
      rE (NonUnitalK1.map (pullbackToExt ρ).toNonUnitalStarAlgHom p) =
        NonUnitalK1.map (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
          (rP p) := fun p ↦
    NonUnitalK1.splitExactRetract_natural
      (pullbackInl_injective A α) (pullbackSnd_pullbackDiag A α) (pullback_exact A α)
      (extInl_injective ρ hρ_iso.injective) (extSnd_extSect ρ) (ext_exact ρ)
      (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
      (pullbackToExt ρ).toNonUnitalStarAlgHom
      (NonUnitalStarAlgHom.id ℂ (ToeplitzExt A α))
      (pullbackToExt_pullbackInl ρ) (fun z ↦ (extSnd_pullbackToExt ρ z).symm)
      (pullbackToExt_pullbackDiag ρ) p
  have hleft : ∀ a : NonUnitalK1 A,
      NonUnitalK1.map (CompactStabilization.cornerToCompact A) a +
        rP (NonUnitalK1.map (pullbackShift A α)
          (NonUnitalK1.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom a)) = 0 := fun a ↦ by
    have horth := NonUnitalK1.map_orthAdd
      ((pullbackInl A α).comp (CompactStabilization.cornerToCompact A))
      ((pullbackShift A α).comp (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
      (pullback_orth A α)
    rw [pullback_orthAdd_eq_diag] at horth
    have happ := congrArg rP (DFunLike.congr_fun horth a)
    simp only [AddMonoidHom.add_apply, NonUnitalK1.map_comp, AddMonoidHom.comp_apply,
      map_add] at happ
    have hdiag0 : rP (NonUnitalK1.map (pullbackDiag A α).toNonUnitalStarAlgHom
        (NonUnitalK1.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom a)) = 0 :=
      NonUnitalK1.splitExactRetract_comp_s _ _ _ _
    have hinl : rP (NonUnitalK1.map (pullbackInl A α)
        (NonUnitalK1.map (CompactStabilization.cornerToCompact A) a)) =
        NonUnitalK1.map (CompactStabilization.cornerToCompact A) a :=
      NonUnitalK1.splitExactRetract_comp_j _ _ _ _
    rw [hdiag0, hinl] at happ
    exact happ.symm
  have hright : ∀ b : NonUnitalK1 (ToeplitzExt A α),
      NonUnitalK1.map (CompactStabilization.cornerToCompact (ToeplitzExt A α)) b +
        rE (NonUnitalK1.map (pullbackToExt ρ).toNonUnitalStarAlgHom
          (NonUnitalK1.map (pullbackShift A α) b)) = 0 := fun b ↦ by
    have hhom := NonUnitalK1.map_eq_of_homotopy (continuous_extHomotopy ρ)
    have heq : NonUnitalK1.map (extSect ρ).toNonUnitalStarAlgHom =
        NonUnitalK1.map (extAltSectNonUnital ρ) := by
      simpa only [extHomotopy_zero, extHomotopy_one, extAltSect_toNonUnital] using hhom
    have horth := NonUnitalK1.map_orthAdd
      ((extInl ρ).comp (CompactStabilization.cornerToCompact (ToeplitzExt A α)))
      ((pullbackToExt ρ).toNonUnitalStarAlgHom.comp (pullbackShift A α))
      (ext_orth ρ)
    have hcomb : NonUnitalK1.map (extSect ρ).toNonUnitalStarAlgHom =
        NonUnitalK1.map ((extInl ρ).comp (CompactStabilization.cornerToCompact (ToeplitzExt A α))) +
        NonUnitalK1.map ((pullbackToExt ρ).toNonUnitalStarAlgHom.comp (pullbackShift A α)) :=
      heq.trans horth
    have happ := congrArg rE (DFunLike.congr_fun hcomb b)
    simp only [AddMonoidHom.add_apply, NonUnitalK1.map_comp, AddMonoidHom.comp_apply,
      map_add] at happ
    have hsect0 : rE (NonUnitalK1.map (extSect ρ).toNonUnitalStarAlgHom b) = 0 :=
      NonUnitalK1.splitExactRetract_comp_s _ _ _ _
    have hinl : rE (NonUnitalK1.map (extInl ρ)
        (NonUnitalK1.map (CompactStabilization.cornerToCompact (ToeplitzExt A α)) b)) =
        NonUnitalK1.map (CompactStabilization.cornerToCompact (ToeplitzExt A α)) b :=
      NonUnitalK1.splitExactRetract_comp_j _ _ _ _
    rw [hsect0, hinl] at happ
    exact happ.symm
  exact bijective_of_cuntz_diagram
    (NonUnitalK1.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom)
    (NonUnitalK1.map (CompactStabilization.cornerToCompact A))
    (NonUnitalK1.map_cornerToCompact_bijective A)
    (NonUnitalK1.map (CompactStabilization.cornerToCompact (ToeplitzExt A α)))
    (NonUnitalK1.map_cornerToCompact_bijective (ToeplitzExt A α))
    (NonUnitalK1.map (CompactStabilization.map (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom))
    hKι rP rE (NonUnitalK1.map (pullbackToExt ρ).toNonUnitalStarAlgHom) hnat
    (NonUnitalK1.map (pullbackShift A α)) hleft hright

end ToeplitzKTheoryEquivalence

end CStarAlgebra

end
