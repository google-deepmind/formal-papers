module

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap

import PaperLib.Analysis.CStarAlgebra.PureState
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Multiplicative Domains of C⋆-Valued Completely Positive Maps and Scalar-Matrix Rigidity

This module develops Choi's multiplicative-domain theory for unital completely positive maps
between arbitrary unital complex C⋆-algebras and proves the scalar-matrix multiplicative-domain
decomposition theorem:
1. Embedding any target unital C⋆-algebra `B` into bounded Hilbert-space operators via the
   universal Gelfand–Naimark representation `CStarAlgebra.unitalGelfandNaimarkRep B`, we transfer
   Choi's left and right bimodule identities (`cstar_map_mul_of_map_star_mul_self_eq`,
   `cstar_map_mul_right_of_map_mul_star_self_eq`) to arbitrary unital completely positive maps
   `Φ : A →CP B`, bundle the left multiplicative domain `cstarLeftMultiplicativeDomain`
   (`Subalgebra ℂ A`) and two-sided $\star$-multiplicative domain `cstarMultiplicativeDomain`
   (`StarSubalgebra ℂ A`), construct the restricted $\star$-homomorphism
   `cstarMultiplicativeDomainStarAlgHom`, prove norm closedness
   (`isClosed_cstarMultiplicativeDomain`), establish the $\star$-projection membership criterion
   (`mem_cstarMultiplicativeDomain_of_isStarProjection`), prove rigidity on generated
   C⋆-subalgebras (`eq_on_cstarClosure_of_subset_cstarMultiplicativeDomain`), and bridge to
   `starMultiplicativeDomain` when `B = (H →L[ℂ] H)`.
2. For finite matrix C⋆-algebras `CStarMatrix n n A`, we construct the scalar matrix embedding
   `CStarMatrix.scalarStarAlgHom` ($z \mapsto z \otimes 1_A$) and matrix-unit placements
   `CStarMatrix.singleEntry` ($E_{ij} \otimes a$) with exact C⋆-norm isometry and continuity, and
   use TauCeti's entrywise matrix amplification `CompletelyPositiveMap.mapCStarMatrix`
   ($\mathrm{id}_{M_n} \otimes \psi$). We prove the **Scalar-Matrix Multiplicative-Domain
   Decomposition Theorem**
   (`CStarMatrix.existsUnique_ucp_of_scalarMatrix_mem_cstarMultiplicativeDomain`): for nonempty
   finite `n`, any unital completely positive map `Ψ : CStarMatrix n n A →CP CStarMatrix n n B`
   whose multiplicative domain contains $M_n(\mathbb{C}) \otimes 1_A$ and that maps
   $z \otimes 1_A \mapsto z \otimes 1_B$ factors uniquely as `Ψ = ψ.mapCStarMatrix n` for a unital
   completely positive map `ψ : A →CP B`.
3. Concrete `Fin 2` positive and negative witnesses via diagonal pinching on $M_2(\mathbb{C})$ and
   its $2 \times 2$ amplification on $M_2(M_2(\mathbb{C}))$, alongside sharpness counterexamples
   when scalar-matrix invariance or nonemptiness of `n` is omitted.

## Main declarations

- `CompletelyPositiveMap.cstar_map_mul_of_map_star_mul_self_eq`,
  `CompletelyPositiveMap.cstar_map_mul_right_of_map_mul_star_self_eq`: Choi's left and right
  bimodule identities for unital completely positive maps `Φ : A →CP B` into any unital C⋆-algebra.
- `CompletelyPositiveMap.cstarLeftMultiplicativeDomain`,
  `CompletelyPositiveMap.cstarMultiplicativeDomain`,
  `CompletelyPositiveMap.cstarMultiplicativeDomainStarAlgHom`: left and two-sided multiplicative
  domains and the restricted unital $\star$-homomorphism.
- `CompletelyPositiveMap.isClosed_cstarMultiplicativeDomain`,
  `CompletelyPositiveMap.mem_cstarMultiplicativeDomain_of_isStarProjection`,
  `CompletelyPositiveMap.cstarMultiplicativeDomain_eq_top_of_cstarClosure_eq_top`,
  `CompletelyPositiveMap.eq_on_cstarClosure_of_subset_cstarMultiplicativeDomain`,
  `CompletelyPositiveMap.cstarMultiplicativeDomain_eq_starMultiplicativeDomain`: norm closedness,
  $\star$-projection criterion, C⋆-closure rigidity, and Hilbert-space bridge.
- `CStarMatrix.scalarStarAlgHom`, `CStarMatrix.singleEntry`, `CStarMatrix.norm_singleEntry`,
  `CStarMatrix.continuous_singleEntry`, `CStarMatrix.mapCStarMatrix_one`,
  `CStarMatrix.mapCStarMatrix_scalarStarAlgHom`: scalar matrix $\star$-embedding, matrix-unit
  tensor placement, and unital/scalar-intertwining properties of
  `CompletelyPositiveMap.mapCStarMatrix`.
- `CStarMatrix.existsUnique_ucp_of_scalarMatrix_mem_cstarMultiplicativeDomain`: unique UCP
  tensor-product decomposition $\Psi = \mathrm{id}_{M_n} \otimes \psi$ from scalar-matrix
  multiplicative-domain containment.
- `CStarMatrix.diagPinchFinTwo`,
  `CStarMatrix.exists_proper_cstarMultiplicativeDomain_fin_two`,
  `CStarMatrix.exists_mapCStarMatrix_decomposition_proper_md_fin_two`,
  `CStarMatrix.not_exists_mapCStarMatrix_diagPinchFinTwo`: positive and negative `Fin 2` witnesses.

## References

* James Tian, *UCP Extension in Dimension Three*, arXiv:2609.38539 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder

/-! ### Multiplicative domains of unital completely positive maps into C⋆-algebras -/

namespace CompletelyPositiveMap

section CStarMultiplicativeDomain
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private def universalGNSComp (Φ : A →CP B) :
    A →CP (CStarAlgebra.UniversalGNSSpace B →L[ℂ] CStarAlgebra.UniversalGNSSpace B) where
  toLinearMap := (CStarAlgebra.unitalGelfandNaimarkRep B).toAlgHom.toLinearMap.comp Φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have heq :
        M.map ((CStarAlgebra.unitalGelfandNaimarkRep B).toAlgHom.toLinearMap.comp
            Φ.toLinearMap).toFun =
          CStarMatrix.mapₙₐ (CStarAlgebra.unitalGelfandNaimarkRep B).toNonUnitalStarAlgHom
            (M.map Φ) := by
      ext i j; rfl
    rw [heq]
    exact map_nonneg
      (CStarMatrix.mapₙₐ (CStarAlgebra.unitalGelfandNaimarkRep B).toNonUnitalStarAlgHom)
      (Φ.map_cstarMatrix_nonneg' k M hM)

private lemma universalGNSComp_apply (Φ : A →CP B) (a : A) :
    universalGNSComp Φ a = CStarAlgebra.unitalGelfandNaimarkRep B (Φ a) := rfl

private lemma universalGNSComp_one (Φ : A →CP B) (h1 : Φ 1 = 1) :
    universalGNSComp Φ 1 = 1 := by
  rw [universalGNSComp_apply, h1, map_one]

/-- Every completely positive map between unital C⋆-algebras preserves `star`. -/
theorem cstar_map_star (Φ : A →CP B) (a : A) : Φ (star a) = star (Φ a) :=
  (Φ.isNPositive 2).map_star two_pos a

/-- **Choi's left bimodule identity** for a unital completely positive map `Φ : A →CP B` between
unital complex C⋆-algebras: if `Φ (star a * a) = star (Φ a) * Φ a`, then `Φ (b * a) = Φ b * Φ a`
for every `b : A`. -/
theorem cstar_map_mul_of_map_star_mul_self_eq (Φ : A →CP B) (h1 : Φ 1 = 1) {a : A}
    (ha : Φ (star a * a) = star (Φ a) * Φ a) (b : A) :
    Φ (b * a) = Φ b * Φ a := by
  apply CStarAlgebra.injective_unitalGelfandNaimarkRep B
  have ha' : universalGNSComp Φ (star a * a) =
      star (universalGNSComp Φ a) * universalGNSComp Φ a := by
    rw [universalGNSComp_apply, universalGNSComp_apply, ha, map_mul, map_star]
  simpa only [universalGNSComp_apply, map_mul] using
    (universalGNSComp Φ).map_mul_of_map_star_mul_self_eq (universalGNSComp_one Φ h1) ha' b

/-- **Choi's right bimodule identity** for a unital completely positive map `Φ : A →CP B` between
unital complex C⋆-algebras: if `Φ (a * star a) = Φ a * star (Φ a)`, then `Φ (a * b) = Φ a * Φ b`
for every `b : A`. -/
theorem cstar_map_mul_right_of_map_mul_star_self_eq (Φ : A →CP B) (h1 : Φ 1 = 1) {a : A}
    (ha : Φ (a * star a) = Φ a * star (Φ a)) (b : A) :
    Φ (a * b) = Φ a * Φ b := by
  apply CStarAlgebra.injective_unitalGelfandNaimarkRep B
  have ha' : universalGNSComp Φ (a * star a) =
      universalGNSComp Φ a * star (universalGNSComp Φ a) := by
    rw [universalGNSComp_apply, universalGNSComp_apply, ha, map_mul, map_star]
  simpa only [universalGNSComp_apply, map_mul] using
    (universalGNSComp Φ).map_mul_right_of_map_mul_star_self_eq (universalGNSComp_one Φ h1) ha' b

/-- For unital `Φ : A →CP B`, `Φ (star a * a) = star (Φ a) * Φ a` holds if and only if
`Φ (b * a) = Φ b * Φ a` for all `b : A`. -/
theorem cstar_map_star_mul_self_eq_iff_forall_map_mul (Φ : A →CP B) (h1 : Φ 1 = 1) (a : A) :
    Φ (star a * a) = star (Φ a) * Φ a ↔ ∀ b : A, Φ (b * a) = Φ b * Φ a :=
  ⟨fun ha ↦ Φ.cstar_map_mul_of_map_star_mul_self_eq h1 ha,
    fun h ↦ by rw [h (star a), cstar_map_star Φ a]⟩

/-- For unital `Φ : A →CP B`, `Φ (a * star a) = Φ a * star (Φ a)` holds if and only if
`Φ (a * b) = Φ a * Φ b` for all `b : A`. -/
theorem cstar_map_mul_star_self_eq_iff_forall_map_mul_right (Φ : A →CP B) (h1 : Φ 1 = 1) (a : A) :
    Φ (a * star a) = Φ a * star (Φ a) ↔ ∀ b : A, Φ (a * b) = Φ a * Φ b :=
  ⟨fun ha ↦ Φ.cstar_map_mul_right_of_map_mul_star_self_eq h1 ha,
    fun h ↦ by rw [h (star a), cstar_map_star Φ a]⟩

/-- The **left multiplicative domain** `{a : A | Φ (star a * a) = star (Φ a) * Φ a}` of a unital
completely positive map `Φ : A →CP B` between unital C⋆-algebras, bundled as a `Subalgebra ℂ A`. -/
def cstarLeftMultiplicativeDomain (Φ : A →CP B) (h1 : Φ 1 = 1) : Subalgebra ℂ A where
  carrier := {a : A | Φ (star a * a) = star (Φ a) * Φ a}
  mul_mem' {a₁ a₂} ha₁ ha₂ :=
    (Φ.cstar_map_star_mul_self_eq_iff_forall_map_mul h1 _).mpr fun b ↦ by
      rw [← mul_assoc, Φ.cstar_map_mul_of_map_star_mul_self_eq h1 ha₂ (b * a₁),
        Φ.cstar_map_mul_of_map_star_mul_self_eq h1 ha₁ b, mul_assoc,
        Φ.cstar_map_mul_of_map_star_mul_self_eq h1 ha₂ a₁]
  one_mem' := by change Φ (star 1 * 1) = star (Φ 1) * Φ 1; simp [h1]
  add_mem' {a₁ a₂} ha₁ ha₂ :=
    (Φ.cstar_map_star_mul_self_eq_iff_forall_map_mul h1 _).mpr fun b ↦ by
      rw [mul_add, map_add, Φ.cstar_map_mul_of_map_star_mul_self_eq h1 ha₁ b,
        Φ.cstar_map_mul_of_map_star_mul_self_eq h1 ha₂ b, map_add, mul_add]
  zero_mem' := by change Φ (star 0 * 0) = star (Φ 0) * Φ 0; simp
  algebraMap_mem' c := by
    change Φ (star (algebraMap ℂ A c) * _) = _
    simp [Algebra.algebraMap_eq_smul_one, h1]

/-- Underlying carrier set of `CompletelyPositiveMap.cstarLeftMultiplicativeDomain`. -/
@[simp] theorem coe_cstarLeftMultiplicativeDomain (Φ : A →CP B) (h1 : Φ 1 = 1) :
    (Φ.cstarLeftMultiplicativeDomain h1 : Set A) =
      {a : A | Φ (star a * a) = star (Φ a) * Φ a} := rfl

/-- Membership criterion for `CompletelyPositiveMap.cstarLeftMultiplicativeDomain`. -/
@[simp, grind =] theorem mem_cstarLeftMultiplicativeDomain_iff (Φ : A →CP B) (h1 : Φ 1 = 1)
    {a : A} : a ∈ Φ.cstarLeftMultiplicativeDomain h1 ↔ Φ (star a * a) = star (Φ a) * Φ a := Iff.rfl

/-- Membership of `star a` in `Φ.cstarLeftMultiplicativeDomain h1` in terms of `a * star a`. -/
theorem star_mem_cstarLeftMultiplicativeDomain_iff (Φ : A →CP B) (h1 : Φ 1 = 1) {a : A} :
    star a ∈ Φ.cstarLeftMultiplicativeDomain h1 ↔ Φ (a * star a) = Φ a * star (Φ a) := by
  rw [mem_cstarLeftMultiplicativeDomain_iff, star_star, cstar_map_star Φ a, star_star]

/-- Elements of `Φ.cstarLeftMultiplicativeDomain h1` factor on the right out of `Φ (b * a)`. -/
theorem map_mul_of_mem_cstarLeftMultiplicativeDomain (Φ : A →CP B) (h1 : Φ 1 = 1) {a : A}
    (ha : a ∈ Φ.cstarLeftMultiplicativeDomain h1) (b : A) :
    Φ (b * a) = Φ b * Φ a :=
  Φ.cstar_map_mul_of_map_star_mul_self_eq h1 ha b

/-- The **two-sided $\star$-multiplicative domain**
`{a : A | Φ (star a * a) = star (Φ a) * Φ a ∧ Φ (a * star a) = Φ a * star (Φ a)}` of a unital
completely positive map `Φ : A →CP B` between unital C⋆-algebras, bundled as a
`StarSubalgebra ℂ A`. -/
def cstarMultiplicativeDomain (Φ : A →CP B) (h1 : Φ 1 = 1) : StarSubalgebra ℂ A where
  toSubalgebra :=
    { carrier := {a : A | Φ (star a * a) = star (Φ a) * Φ a ∧ Φ (a * star a) = Φ a * star (Φ a)}
      mul_mem' {a₁ a₂} h₁ h₂ := ⟨(Φ.cstarLeftMultiplicativeDomain h1).mul_mem h₁.1 h₂.1,
        (Φ.star_mem_cstarLeftMultiplicativeDomain_iff h1).mp <| star_mul a₁ a₂ ▸
          (Φ.cstarLeftMultiplicativeDomain h1).mul_mem
            ((Φ.star_mem_cstarLeftMultiplicativeDomain_iff h1).mpr h₂.2)
            ((Φ.star_mem_cstarLeftMultiplicativeDomain_iff h1).mpr h₁.2)⟩
      one_mem' := ⟨(Φ.cstarLeftMultiplicativeDomain h1).one_mem, by
        change Φ (1 * star 1) = Φ 1 * star (Φ 1); simp [h1]⟩
      add_mem' {a₁ a₂} h₁ h₂ := ⟨(Φ.cstarLeftMultiplicativeDomain h1).add_mem h₁.1 h₂.1,
        (Φ.star_mem_cstarLeftMultiplicativeDomain_iff h1).mp <| star_add a₁ a₂ ▸
          (Φ.cstarLeftMultiplicativeDomain h1).add_mem
            ((Φ.star_mem_cstarLeftMultiplicativeDomain_iff h1).mpr h₁.2)
            ((Φ.star_mem_cstarLeftMultiplicativeDomain_iff h1).mpr h₂.2)⟩
      zero_mem' := ⟨(Φ.cstarLeftMultiplicativeDomain h1).zero_mem, by
        change Φ (0 * star 0) = Φ 0 * star (Φ 0); simp⟩
      algebraMap_mem' c := ⟨(Φ.cstarLeftMultiplicativeDomain h1).algebraMap_mem c,
        (Φ.star_mem_cstarLeftMultiplicativeDomain_iff h1).mp <|
          by simpa [Algebra.algebraMap_eq_smul_one] using
            (Φ.cstarLeftMultiplicativeDomain h1).algebraMap_mem (star c)⟩ }
  star_mem' {a} ha := ⟨by simpa [cstar_map_star Φ a] using ha.2,
    by simpa [cstar_map_star Φ a] using ha.1⟩

/-- Underlying carrier set of `CompletelyPositiveMap.cstarMultiplicativeDomain`. -/
@[simp] theorem coe_cstarMultiplicativeDomain (Φ : A →CP B) (h1 : Φ 1 = 1) :
    (Φ.cstarMultiplicativeDomain h1 : Set A) =
      {a : A | Φ (star a * a) = star (Φ a) * Φ a ∧ Φ (a * star a) = Φ a * star (Φ a)} := rfl

/-- Membership criterion for `CompletelyPositiveMap.cstarMultiplicativeDomain`. -/
@[simp, grind =] theorem mem_cstarMultiplicativeDomain_iff (Φ : A →CP B) (h1 : Φ 1 = 1) {a : A} :
    a ∈ Φ.cstarMultiplicativeDomain h1 ↔
      Φ (star a * a) = star (Φ a) * Φ a ∧ Φ (a * star a) = Φ a * star (Φ a) := Iff.rfl

/-- Left bimodule factorization: if `a ∈ Φ.cstarMultiplicativeDomain h1`, then
`Φ (a * b) = Φ a * Φ b` for every `b : A`. -/
theorem map_mul_of_mem_cstarMultiplicativeDomain_left (Φ : A →CP B) (h1 : Φ 1 = 1) {a : A}
    (ha : a ∈ Φ.cstarMultiplicativeDomain h1) (b : A) :
    Φ (a * b) = Φ a * Φ b :=
  Φ.cstar_map_mul_right_of_map_mul_star_self_eq h1 ha.2 b

/-- Right bimodule factorization: if `a ∈ Φ.cstarMultiplicativeDomain h1`, then
`Φ (b * a) = Φ b * Φ a` for every `b : A`. -/
theorem map_mul_of_mem_cstarMultiplicativeDomain_right (Φ : A →CP B) (h1 : Φ 1 = 1) {a : A}
    (ha : a ∈ Φ.cstarMultiplicativeDomain h1) (b : A) :
    Φ (b * a) = Φ b * Φ a :=
  Φ.cstar_map_mul_of_map_star_mul_self_eq h1 ha.1 b

/-- Bimodule characterization of `Φ.cstarMultiplicativeDomain h1`: `a` belongs to the two-sided
multiplicative domain iff `Φ` factors products with `a` on both sides. -/
theorem mem_cstarMultiplicativeDomain_iff_forall_map_mul (Φ : A →CP B) (h1 : Φ 1 = 1) {a : A} :
    a ∈ Φ.cstarMultiplicativeDomain h1 ↔
      (∀ b : A, Φ (a * b) = Φ a * Φ b) ∧ (∀ b : A, Φ (b * a) = Φ b * Φ a) :=
  ⟨fun ha ↦ ⟨Φ.map_mul_of_mem_cstarMultiplicativeDomain_left h1 ha,
      Φ.map_mul_of_mem_cstarMultiplicativeDomain_right h1 ha⟩,
    fun ⟨hl, hr⟩ ↦ ⟨(Φ.cstar_map_star_mul_self_eq_iff_forall_map_mul h1 a).mpr hr,
      (Φ.cstar_map_mul_star_self_eq_iff_forall_map_mul_right h1 a).mpr hl⟩⟩

/-- Restricting a unital completely positive map `Φ : A →CP B` to its two-sided multiplicative
domain `Φ.cstarMultiplicativeDomain h1` yields a unital $\star$-algebra homomorphism into `B`. -/
def cstarMultiplicativeDomainStarAlgHom (Φ : A →CP B) (h1 : Φ 1 = 1) :
    Φ.cstarMultiplicativeDomain h1 →⋆ₐ[ℂ] B where
  toFun x := Φ x.val
  map_one' := h1
  map_mul' x y := Φ.map_mul_of_mem_cstarMultiplicativeDomain_left h1 x.property y.val
  map_zero' := map_zero Φ
  map_add' x y := map_add Φ x.val y.val
  commutes' c := by
    change Φ (algebraMap ℂ A c) = algebraMap ℂ B c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one]
  map_star' x := cstar_map_star Φ x.val

/-- Underlying function formula for `CompletelyPositiveMap.cstarMultiplicativeDomainStarAlgHom`. -/
theorem cstarMultiplicativeDomainStarAlgHom_def (Φ : A →CP B) (h1 : Φ 1 = 1) :
    (Φ.cstarMultiplicativeDomainStarAlgHom h1 : Φ.cstarMultiplicativeDomain h1 → B) =
      fun x ↦ Φ x.val := rfl

/-- Evaluation of `cstarMultiplicativeDomainStarAlgHom` at `x` equals `Φ x.1`. -/
@[simp, grind =] theorem cstarMultiplicativeDomainStarAlgHom_apply (Φ : A →CP B) (h1 : Φ 1 = 1)
    (x : Φ.cstarMultiplicativeDomain h1) :
    Φ.cstarMultiplicativeDomainStarAlgHom h1 x = Φ x.val := rfl

/-- The left multiplicative domain `Φ.cstarLeftMultiplicativeDomain h1` is norm-closed in `A`. -/
theorem isClosed_cstarLeftMultiplicativeDomain (Φ : A →CP B) (h1 : Φ 1 = 1) :
    IsClosed (Φ.cstarLeftMultiplicativeDomain h1 : Set A) :=
  isClosed_eq (Φ.continuous.comp (continuous_star.mul continuous_id))
    ((continuous_star.comp Φ.continuous).mul Φ.continuous)

/-- The two-sided $\star$-multiplicative domain `Φ.cstarMultiplicativeDomain h1` is norm-closed in
`A`, hence a unital C⋆-subalgebra of `A`. -/
theorem isClosed_cstarMultiplicativeDomain (Φ : A →CP B) (h1 : Φ 1 = 1) :
    IsClosed (Φ.cstarMultiplicativeDomain h1 : Set A) :=
  (Φ.isClosed_cstarLeftMultiplicativeDomain h1).inter <|
    isClosed_eq (Φ.continuous.comp (continuous_id.mul continuous_star))
      (Φ.continuous.mul (continuous_star.comp Φ.continuous))

/-- Every $\star$-projection `p : A` whose image `Φ p` is a $\star$-projection in `B` belongs to
`Φ.cstarMultiplicativeDomain h1`. -/
theorem mem_cstarMultiplicativeDomain_of_isStarProjection (Φ : A →CP B) (h1 : Φ 1 = 1) {p : A}
    (hp : IsStarProjection p) (hΦp : IsStarProjection (Φ p)) :
    p ∈ Φ.cstarMultiplicativeDomain h1 := by
  rw [mem_cstarMultiplicativeDomain_iff, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq,
    hΦp.isSelfAdjoint.star_eq, hΦp.isIdempotentElem.eq]
  exact ⟨rfl, rfl⟩

/-- If a subset `M ⊆ A` is contained in `Φ.cstarMultiplicativeDomain h1` and `Φ` agrees on `M` with
a unital $\star$-homomorphism `π : A →⋆ₐ[ℂ] B`, then `Φ` agrees with `π` on the norm-closed
$\star$-subalgebra `(StarAlgebra.adjoin ℂ M).topologicalClosure` generated by `M`. -/
theorem eq_on_topologicalClosure_adjoin_of_subset_cstarMultiplicativeDomain (Φ : A →CP B)
    (h1 : Φ 1 = 1) {M : Set A} (hM : M ⊆ Φ.cstarMultiplicativeDomain h1) {π : A →⋆ₐ[ℂ] B}
    (hπ : ∀ x ∈ M, Φ x = π x) {a : A} (ha : a ∈ (StarAlgebra.adjoin ℂ M).topologicalClosure) :
    Φ a = π a := by
  let E : StarSubalgebra ℂ A :=
    { carrier := {x : A | x ∈ Φ.cstarMultiplicativeDomain h1 ∧ Φ x = π x}
      mul_mem' := fun {x y} hx hy ↦ ⟨(Φ.cstarMultiplicativeDomain h1).mul_mem hx.1 hy.1, by
        rw [Φ.map_mul_of_mem_cstarMultiplicativeDomain_left h1 hx.1, hx.2, hy.2, map_mul]⟩
      one_mem' := ⟨(Φ.cstarMultiplicativeDomain h1).one_mem, h1.trans (map_one π).symm⟩
      add_mem' := fun {x y} hx hy ↦ ⟨(Φ.cstarMultiplicativeDomain h1).add_mem hx.1 hy.1, by
        rw [map_add, hx.2, hy.2, map_add]⟩
      zero_mem' := ⟨(Φ.cstarMultiplicativeDomain h1).zero_mem,
        (map_zero Φ).trans (map_zero π).symm⟩
      algebraMap_mem' := fun c ↦ ⟨(Φ.cstarMultiplicativeDomain h1).algebraMap_mem c, by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, map_smul, map_one]⟩
      star_mem' := fun {x} hx ↦ ⟨StarMemClass.star_mem hx.1, by
        rw [cstar_map_star Φ x, hx.2, map_star]⟩ }
  have hπ_cont : Continuous π :=
    π.toNonUnitalStarAlgHom.toContinuousLinearMap.continuous.congr fun x ↦
      congrFun (NonUnitalStarAlgHom.coe_toContinuousLinearMap π.toNonUnitalStarAlgHom) x
  have hE_closed : IsClosed (E : Set A) :=
    (Φ.isClosed_cstarMultiplicativeDomain h1).inter (isClosed_eq Φ.continuous hπ_cont)
  have hME : M ⊆ E := fun x hx ↦ ⟨hM hx, hπ x hx⟩
  exact (StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hME) hE_closed ha).2

/-- If a concrete operator subsystem `S : OperatorSubsystem A` generating `A` (`S.cstarClosure = ⊤`)
is contained in `Φ.cstarMultiplicativeDomain h1`, then `Φ.cstarMultiplicativeDomain h1 = ⊤`. -/
theorem cstarMultiplicativeDomain_eq_top_of_cstarClosure_eq_top (Φ : A →CP B) (h1 : Φ 1 = 1)
    {S : OperatorSubsystem A} (hS : (S : Set A) ⊆ Φ.cstarMultiplicativeDomain h1)
    (hclos : S.cstarClosure = ⊤) :
    Φ.cstarMultiplicativeDomain h1 = ⊤ :=
  top_unique (hclos ▸ S.cstarClosure_minimal hS (Φ.isClosed_cstarMultiplicativeDomain h1))

/-- **Multiplicative-domain C⋆-closure rigidity**: if an operator subsystem
`S : OperatorSubsystem A` with `S.cstarClosure = ⊤` lies inside `Φ.cstarMultiplicativeDomain h1` and
`Φ` agrees on `S` with a unital $\star$-homomorphism `π : A →⋆ₐ[ℂ] B`, then `Φ a = π a` for all
`a : A`. -/
theorem eq_on_cstarClosure_of_subset_cstarMultiplicativeDomain (Φ : A →CP B) (h1 : Φ 1 = 1)
    {S : OperatorSubsystem A} (hS : (S : Set A) ⊆ Φ.cstarMultiplicativeDomain h1)
    (hclos : S.cstarClosure = ⊤) {π : A →⋆ₐ[ℂ] B} (hπ : ∀ x : S, Φ (x : A) = π (x : A))
    (a : A) : Φ a = π a := by
  have ha : a ∈ (StarAlgebra.adjoin ℂ (S : Set A)).topologicalClosure := by
    rw [← S.cstarClosure_def, hclos]
    trivial
  exact Φ.eq_on_topologicalClosure_adjoin_of_subset_cstarMultiplicativeDomain h1 hS
    (fun x hx ↦ hπ ⟨x, hx⟩) ha

end CStarMultiplicativeDomain

section HilbertBridge
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- When the target C⋆-algebra is `H →L[ℂ] H` for a complex Hilbert space `H`,
`cstarLeftMultiplicativeDomain` coincides with `multiplicativeDomain`. -/
@[simp] theorem cstarLeftMultiplicativeDomain_eq_multiplicativeDomain
    (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) :
    Φ.cstarLeftMultiplicativeDomain h1 = Φ.multiplicativeDomain h1 :=
  Subalgebra.ext fun _ ↦ Iff.rfl

/-- When the target C⋆-algebra is `H →L[ℂ] H` for a complex Hilbert space `H`,
`cstarMultiplicativeDomain` coincides with `starMultiplicativeDomain`. -/
@[simp] theorem cstarMultiplicativeDomain_eq_starMultiplicativeDomain
    (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) :
    Φ.cstarMultiplicativeDomain h1 = Φ.starMultiplicativeDomain h1 :=
  StarSubalgebra.ext fun _ ↦ Iff.rfl

end HilbertBridge

end CompletelyPositiveMap

/-! ### Scalar matrix embeddings, single-entry placements, amplifications, and UCP decomposition -/

namespace CStarMatrix

section ScalarStarAlgHom

/-- Canonical unital $\star$-algebra embedding $M_n(\mathbb{C}) \to M_n(A)$ sending a complex matrix
$z$ to $z \otimes 1_A$ with $(i, j)$-entry `algebraMap ℂ A (z i j)`. -/
def scalarStarAlgHom (n : Type*) (A : Type*) [Fintype n] [DecidableEq n] [CStarAlgebra A] :
    CStarMatrix n n ℂ →⋆ₐ[ℂ] CStarMatrix n n A where
  toFun z := ofMatrix (Matrix.of fun i j ↦ algebraMap ℂ A (z i j))
  map_one' := by
    ext i j
    change algebraMap ℂ A (if i = j then 1 else 0) = if i = j then (1 : A) else 0
    by_cases hij : i = j <;> simp [hij]
  map_mul' _ _ := by ext i j; simp [mul_apply]
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  commutes' c := by
    ext i j
    change algebraMap ℂ A (if i = j then c else 0) = if i = j then algebraMap ℂ A c else 0
    by_cases hij : i = j <;> simp [hij]
  map_star' _ := by ext i j; simp [star_apply, Algebra.algebraMap_eq_smul_one, star_smul]

/-- Explicit matrix formula for `CStarMatrix.scalarStarAlgHom`. -/
theorem scalarStarAlgHom_def (n : Type*) (A : Type*) [Fintype n] [DecidableEq n] [CStarAlgebra A]
    (z : CStarMatrix n n ℂ) :
    scalarStarAlgHom n A z = ofMatrix (Matrix.of fun i j ↦ algebraMap ℂ A (z i j)) := rfl

/-- Entrywise evaluation of `CStarMatrix.scalarStarAlgHom`. -/
@[simp, grind =] theorem scalarStarAlgHom_apply (n : Type*) (A : Type*) [Fintype n] [DecidableEq n]
    [CStarAlgebra A] (z : CStarMatrix n n ℂ) (i j : n) :
    scalarStarAlgHom n A z i j = algebraMap ℂ A (z i j) := rfl

/-- When `A` is nontrivial, the scalar matrix $\star$-embedding `scalarStarAlgHom n A` is
injective. -/
theorem scalarStarAlgHom_injective (n : Type*) (A : Type*) [Fintype n] [DecidableEq n]
    [CStarAlgebra A] [Nontrivial A] :
    Function.Injective (scalarStarAlgHom n A) := fun _ _ h ↦
  ext fun i j ↦ (algebraMap ℂ A).injective (CStarMatrix.ext_iff.mpr h i j)

end ScalarStarAlgHom

section SingleEntry

/-- Single-entry matrix placement $E_{ij} \otimes a \in M_n(A)$ having entry `a` at `(i, j)` and
`0` elsewhere. -/
def singleEntry {n A : Type*} [DecidableEq n] [Zero A] (i j : n) (a : A) : CStarMatrix n n A :=
  ofMatrix (Matrix.single i j a)

/-- Explicit `Matrix.single` formula for `CStarMatrix.singleEntry`. -/
theorem singleEntry_def {n A : Type*} [DecidableEq n] [Zero A] (i j : n) (a : A) :
    singleEntry i j a = ofMatrix (Matrix.single i j a) := rfl

/-- Entrywise evaluation of `CStarMatrix.singleEntry`. -/
@[simp, grind =] theorem singleEntry_apply {n A : Type*} [DecidableEq n] [Zero A] (i j : n) (a : A)
    (k l : n) :
    singleEntry i j a k l = if i = k ∧ j = l then a else 0 := by
  simp [singleEntry_def, Matrix.single_apply]

/-- Placing `0 : A` at `(i, j)` gives the zero matrix. -/
@[simp, grind =] theorem singleEntry_zero {n A : Type*} [DecidableEq n] [Zero A] (i j : n) :
    singleEntry i j (0 : A) = 0 := by ext k l; simp

/-- `singleEntry i j` is additive in the placed element. -/
theorem singleEntry_add {n A : Type*} [DecidableEq n] [AddZeroClass A] (i j : n) (a b : A) :
    singleEntry i j (a + b) = singleEntry i j a + singleEntry i j b := by
  ext k l; by_cases h : i = k ∧ j = l <;> simp [h]

/-- `singleEntry i j` commutes with scalar multiplication. -/
theorem singleEntry_smul {n R A : Type*} [DecidableEq n] [Zero A] [SMulZeroClass R A] (i j : n)
    (c : R) (a : A) :
    singleEntry i j (c • a) = c • singleEntry i j a := by
  ext k l; by_cases h : i = k ∧ j = l <;> simp [h]

/-- Entrywise application of a zero-preserving function to `singleEntry i j a`. -/
theorem map_singleEntry {n A B : Type*} [DecidableEq n] [Zero A] [Zero B] (i j : n) (a : A)
    {f : A → B} (hf : f 0 = 0) :
    (singleEntry i j a).map f = singleEntry i j (f a) := by
  ext k l; by_cases h : i = k ∧ j = l <;> simp [h, hf]

/-- Adjoint identity $(E_{ij} \otimes a)^* = E_{ji} \otimes a^*$ for `CStarMatrix.singleEntry`. -/
@[simp, grind =] theorem star_singleEntry {n A : Type*} [DecidableEq n] [AddMonoid A]
    [StarAddMonoid A] (i j : n) (a : A) :
    star (singleEntry i j a) = singleEntry j i (star a) := by
  ext k l
  by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [star_apply, singleEntry_apply, hjk, hil]

/-- Multiplication rule $(E_{ij} \otimes a)(E_{kl} \otimes b) = \delta_{jk} (E_{il} \otimes ab)$ for
`CStarMatrix.singleEntry`. -/
@[simp, grind =] theorem singleEntry_mul_singleEntry {n A : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring A] (i j k l : n) (a b : A) :
    singleEntry i j a * singleEntry k l b = if j = k then singleEntry i l (a * b) else 0 := by
  ext r s
  rw [mul_apply, Finset.sum_eq_single j]
  · by_cases hjk : j = k
    · subst hjk
      by_cases hir : i = r <;> by_cases hls : l = s <;> simp [hir, hls]
    · have hkj : ¬ k = j := fun h ↦ hjk h.symm
      simp [hjk, hkj]
  · intro t _ htj
    have hjt : ¬ j = t := fun h ↦ htj h.symm
    simp [hjt]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The scalar matrix image of the standard matrix unit $E_{ij}$ equals $E_{ij} \otimes 1_A$. -/
theorem scalarStarAlgHom_stdBasis_eq_singleEntry_one {n A : Type*} [Fintype n] [DecidableEq n]
    [CStarAlgebra A] (i j : n) :
    scalarStarAlgHom n A (stdBasis i j) = singleEntry i j (1 : A) := by
  ext k l; by_cases h : i = k ∧ j = l <;> simp [h]

/-- Sandwiching any matrix $M \in M_n(A)$ between $E_{ik} \otimes 1_A$ and $E_{lj} \otimes 1_A$
isolates $M_{kl}$ in position $(i, j)$:
$(E_{ik} \otimes 1_A) M (E_{lj} \otimes 1_A) = E_{ij} \otimes M_{kl}$. -/
theorem scalarStarAlgHom_stdBasis_mul_mul_scalarStarAlgHom_stdBasis {n A : Type*} [Fintype n]
    [DecidableEq n] [CStarAlgebra A] (i k l j : n) (M : CStarMatrix n n A) :
    scalarStarAlgHom n A (stdBasis i k) * M * scalarStarAlgHom n A (stdBasis l j) =
      singleEntry i j (M k l) := by
  rw [scalarStarAlgHom_stdBasis_eq_singleEntry_one, scalarStarAlgHom_stdBasis_eq_singleEntry_one]
  ext r s
  have hL (t : n) : (singleEntry i k (1 : A) * M) r t = if i = r then M k t else 0 := by
    rw [mul_apply, Finset.sum_eq_single k]
    · by_cases hir : i = r <;> simp [hir]
    · intro u _ hu; simp [hu.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [mul_apply]; simp_rw [hL]; rw [Finset.sum_eq_single l]
  · by_cases hir : i = r <;> by_cases hjs : j = s <;> simp [hir, hjs]
  · intro t _ ht; simp [ht.symm]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Matrix-unit shifting identity
$(E_{ik} \otimes 1_A)(E_{kl} \otimes a)(E_{lj} \otimes 1_A) = E_{ij} \otimes a$. -/
@[simp, grind =] theorem scalarStarAlgHom_stdBasis_mul_singleEntry_mul_scalarStarAlgHom_stdBasis
    {n A : Type*} [Fintype n] [DecidableEq n] [CStarAlgebra A] (i k l j : n) (a : A) :
    scalarStarAlgHom n A (stdBasis i k) * singleEntry k l a * scalarStarAlgHom n A (stdBasis l j) =
      singleEntry i j a := by
  rw [scalarStarAlgHom_stdBasis_eq_singleEntry_one, scalarStarAlgHom_stdBasis_eq_singleEntry_one]
  simp

/-- Every matrix $M \in M_n(A)$ expands as $\sum_{i,j} E_{ij} \otimes M_{ij}$. -/
theorem matrix_eq_sum_singleEntry {n A : Type*} [Fintype n] [DecidableEq n] [AddCommMonoid A]
    (M : CStarMatrix n n A) :
    M = ∑ i, ∑ j, singleEntry i j (M i j) := by
  ext k l; simp only [sum_apply, singleEntry_apply]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · simp
    · intro j _ hj; simp [hj]
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

/-- Placing an element at entry `(i, j)` defines a continuous map `A → CStarMatrix n n A`. -/
theorem continuous_singleEntry {n A : Type*} [DecidableEq n] [NonUnitalCStarAlgebra A] (i j : n) :
    Continuous (singleEntry i j : A → CStarMatrix n n A) := by
  have heq : (singleEntry i j : A → CStarMatrix n n A) =
      fun a ↦ ofMatrixL (Matrix.of fun k l ↦ if i = k ∧ j = l then a else 0) := by
    ext a k l; rw [← ofMatrix_eq_ofMatrixL]; simp
  rw [heq]
  refine ofMatrixL.continuous.comp (continuous_pi fun k ↦ continuous_pi fun l ↦ ?_)
  by_cases h : i = k ∧ j = l
  · simpa [h] using continuous_id'
  · simpa [h] using continuous_const

section DiagHom
variable {n A : Type*} [Fintype n] [DecidableEq n] [NonUnitalCStarAlgebra A]

private def singleEntryDiagHom (j : n) : A →⋆ₙₐ[ℂ] CStarMatrix n n A where
  toFun a := singleEntry j j a
  map_smul' c a := singleEntry_smul j j c a
  map_zero' := singleEntry_zero j j
  map_add' a b := singleEntry_add j j a b
  map_mul' _ _ := by simp
  map_star' _ := by simp

private lemma singleEntryDiagHom_injective (j : n) :
    Function.Injective (singleEntryDiagHom j : A →⋆ₙₐ[ℂ] CStarMatrix n n A) := by
  intro a b h
  have hjj : singleEntry j j a j j = singleEntry j j b j j := CStarMatrix.ext_iff.mpr h j j
  simpa using hjj

section Order
variable [PartialOrder A] [StarOrderedRing A]

/-- Single-entry matrix placement preserves the C⋆-norm: $\|E_{ij} \otimes a\|_{M_n(A)} = \|a\|$. -/
@[simp] theorem norm_singleEntry (i j : n) (a : A) : ‖singleEntry i j a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg (singleEntry i j a)) (norm_nonneg a)).mp ?_
  have hmul : star (singleEntry i j a) * singleEntry i j a = singleEntryDiagHom j (star a * a) := by
    simp [singleEntryDiagHom]
  calc ‖singleEntry i j a‖ ^ 2
      = ‖star (singleEntry i j a) * singleEntry i j a‖ := by rw [CStarRing.norm_star_mul_self, sq]
    _ = ‖singleEntryDiagHom j (star a * a)‖ := by rw [hmul]
    _ = ‖star a * a‖ :=
        NonUnitalStarAlgHom.norm_map (singleEntryDiagHom j) (singleEntryDiagHom_injective j) _
    _ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]

/-- Norm bound $\|E_{ij} \otimes a\|_{M_n(A)} \le \|a\|$. -/
theorem norm_singleEntry_le (i j : n) (a : A) : ‖singleEntry i j a‖ ≤ ‖a‖ :=
  (norm_singleEntry i j a).le

end Order
end DiagHom

end SingleEntry

/-! ### Entrywise matrix amplification of completely positive maps -/

section MapCStarMatrix

/-- When $\psi : A \to B$ is unital (`ψ 1 = 1`), its matrix amplification `ψ.mapCStarMatrix n` is
unital (`ψ.mapCStarMatrix n 1 = 1`). -/
theorem mapCStarMatrix_one (n : Type*) [Fintype n] [DecidableEq n] {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ψ : A →CP B) (hψ1 : ψ 1 = 1) :
    ψ.mapCStarMatrix n 1 = 1 := by
  ext i j
  rw [CompletelyPositiveMap.mapCStarMatrix_apply, map_apply]
  by_cases hij : i = j <;> simp [one_apply, hij, hψ1]

/-- When $\psi : A \to B$ is unital (`ψ 1 = 1`), `ψ.mapCStarMatrix n` intertwines the scalar matrix
embeddings: $(\mathrm{id}_{M_n} \otimes \psi)(z \otimes 1_A) = z \otimes 1_B$. -/
theorem mapCStarMatrix_scalarStarAlgHom {n : Type*} [Fintype n] [DecidableEq n] {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ψ : A →CP B) (hψ1 : ψ 1 = 1) (z : CStarMatrix n n ℂ) :
    ψ.mapCStarMatrix n (scalarStarAlgHom n A z) = scalarStarAlgHom n B z := by
  ext i j
  simp [Algebra.algebraMap_eq_smul_one, hψ1]

/-- Any unital completely positive map `Ψ : M_n(A) →CP M_n(B)` satisfying
`Ψ (scalarStarAlgHom n A z) = scalarStarAlgHom n B z` for all `z ∈ M_n(ℂ)` contains every scalar
matrix `scalarStarAlgHom n A z` in its two-sided multiplicative domain. -/
theorem scalarStarAlgHom_mem_cstarMultiplicativeDomain_of_map_eq {n A B : Type*}
    [Fintype n] [DecidableEq n]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Ψ : CStarMatrix n n A →CP CStarMatrix n n B) (hΨ1 : Ψ 1 = 1)
    (hscal : ∀ z : CStarMatrix n n ℂ, Ψ (scalarStarAlgHom n A z) = scalarStarAlgHom n B z)
    (z : CStarMatrix n n ℂ) :
    scalarStarAlgHom n A z ∈ Ψ.cstarMultiplicativeDomain hΨ1 := by
  rw [CompletelyPositiveMap.mem_cstarMultiplicativeDomain_iff]
  refine ⟨?_, ?_⟩
  · rw [← map_star, ← map_mul, hscal (star z * z), hscal z, map_mul, map_star]
  · rw [← map_star, ← map_mul, hscal (z * star z), hscal z, map_mul, map_star]

/-- For any unital completely positive map `ψ : A →CP B` (`ψ 1 = 1`), every scalar matrix
`scalarStarAlgHom n A z` lies in the multiplicative domain of `ψ.mapCStarMatrix n`. -/
theorem scalarStarAlgHom_mem_cstarMultiplicativeDomain_mapCStarMatrix {n A B : Type*}
    [Fintype n] [DecidableEq n]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ψ : A →CP B) (hψ1 : ψ 1 = 1) (z : CStarMatrix n n ℂ) :
    scalarStarAlgHom n A z ∈
      (ψ.mapCStarMatrix n).cstarMultiplicativeDomain (mapCStarMatrix_one n ψ hψ1) :=
  scalarStarAlgHom_mem_cstarMultiplicativeDomain_of_map_eq (ψ.mapCStarMatrix n)
    (mapCStarMatrix_one n ψ hψ1) (mapCStarMatrix_scalarStarAlgHom ψ hψ1) z

end MapCStarMatrix

/-! ### Scalar-Matrix Multiplicative-Domain Decomposition Theorem -/

section Decomposition

/-- **Scalar-Matrix Multiplicative-Domain Decomposition**: let `n` be a nonempty finite index type
and let `Ψ : CStarMatrix n n A →CP CStarMatrix n n B` be a unital completely positive map
(`Ψ 1 = 1`) between matrix C⋆-algebras over unital complex C⋆-algebras `A` and `B`. If every
scalar matrix $z \otimes 1_A$ (`scalarStarAlgHom n A z`) lies in `Ψ.cstarMultiplicativeDomain hΨ1`
and satisfies `Ψ (scalarStarAlgHom n A z) = scalarStarAlgHom n B z`, then there exists a unique
unital completely positive map `ψ : A →CP B` such that `ψ 1 = 1` and `Ψ = ψ.mapCStarMatrix n`. -/
theorem existsUnique_ucp_of_scalarMatrix_mem_cstarMultiplicativeDomain
    {n A B : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Ψ : CStarMatrix n n A →CP CStarMatrix n n B) (hΨ1 : Ψ 1 = 1)
    (hmd : ∀ z : CStarMatrix n n ℂ, scalarStarAlgHom n A z ∈ Ψ.cstarMultiplicativeDomain hΨ1)
    (hscal : ∀ z : CStarMatrix n n ℂ, Ψ (scalarStarAlgHom n A z) = scalarStarAlgHom n B z) :
    ∃! ψ : A →CP B, ψ 1 = 1 ∧ Ψ = ψ.mapCStarMatrix n := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let ψ₀ : A →ₗ[ℂ] B :=
    { toFun := fun a ↦ Ψ (singleEntry i₀ i₀ a) i₀ i₀
      map_add' := fun a b ↦ by rw [singleEntry_add, map_add, add_apply]
      map_smul' := fun c a ↦ by rw [singleEntry_smul, map_smul, smul_apply, RingHom.id_apply] }
  have hΨ_single (i j : n) (a : A) :
      Ψ (singleEntry i j a) = singleEntry i j (ψ₀ a) := by
    conv_lhs =>
      rw [← scalarStarAlgHom_stdBasis_mul_singleEntry_mul_scalarStarAlgHom_stdBasis i i₀ i₀ j a]
    rw [Ψ.map_mul_of_mem_cstarMultiplicativeDomain_right hΨ1 (hmd (stdBasis i₀ j)),
      Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ1 (hmd (stdBasis i i₀)),
      hscal (stdBasis i i₀), hscal (stdBasis i₀ j),
      scalarStarAlgHom_stdBasis_mul_mul_scalarStarAlgHom_stdBasis]
    rfl
  have hΨ_map (M : CStarMatrix n n A) : Ψ M = M.map ψ₀ := by
    conv_lhs => rw [matrix_eq_sum_singleEntry M]
    simp_rw [map_sum, hΨ_single]
    ext k l
    simp only [sum_apply, singleEntry_apply, map_apply]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
      · simp
      · intro j _ hj; simp [hj]
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  have hψ₀_cp : ∀ (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) A), 0 ≤ X → 0 ≤ X.map ψ₀ := by
    intro k X hX
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
    have hX_emb : 0 ≤ (star R * R).map (singleEntry i₀ i₀) := by
      have hsq : (star R * R).map (singleEntry i₀ i₀) =
          star (R.map (singleEntry i₀ i₀)) * R.map (singleEntry i₀ i₀) := by
        refine CStarMatrix.ext fun p q ↦ ?_
        simp only [map_apply, mul_apply, star_apply]
        rw [show singleEntry i₀ i₀ (∑ r : Fin k, star (R r p) * R r q) =
            ∑ r : Fin k, singleEntry i₀ i₀ (star (R r p) * R r q) from
          map_sum (singleEntryDiagHom i₀) _ Finset.univ]
        exact Finset.sum_congr rfl fun r _ ↦ by simp
      rw [hsq]
      exact star_mul_self_nonneg _
    have hΨX : 0 ≤ ((star R * R).map (singleEntry i₀ i₀)).map Ψ :=
      Ψ.map_cstarMatrix_nonneg' k _ hX_emb
    rw [nonneg_iff_forall_sum_nonneg]
    intro x
    let x' : Fin k → CStarMatrix n n B := fun p ↦ singleEntry i₀ i₀ (x p)
    have hquad := nonneg_iff_forall_sum_nonneg.mp hΨX x'
    have hdiag := diag_nonneg_of_nonneg hquad i₀
    have heq :
        (∑ p : Fin k, ∑ q : Fin k,
          star (x' p) * (((star R * R).map (singleEntry i₀ i₀)).map Ψ) p q * x' q) i₀ i₀ =
        ∑ p : Fin k, ∑ q : Fin k, star (x p) * ((star R * R).map ψ₀) p q * x q := by
      simp only [sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change (star (singleEntry i₀ i₀ (x p)) * Ψ (singleEntry i₀ i₀ ((star R * R) p q)) *
        singleEntry i₀ i₀ (x q)) i₀ i₀ = star (x p) * ψ₀ ((star R * R) p q) * x q
      rw [hΨ_single]
      simp
    rwa [heq] at hdiag
  let ψ : A →CP B :=
    { toLinearMap := ψ₀
      map_cstarMatrix_nonneg' := hψ₀_cp }
  have hψ1 : ψ 1 = 1 := by
    change Ψ (singleEntry i₀ i₀ 1) i₀ i₀ = 1
    rw [← scalarStarAlgHom_stdBasis_eq_singleEntry_one, hscal (stdBasis i₀ i₀)]
    simp
  have hΨ_eq : Ψ = ψ.mapCStarMatrix n :=
    DFunLike.ext Ψ (ψ.mapCStarMatrix n) fun M ↦ by
      rw [CompletelyPositiveMap.mapCStarMatrix_apply]
      exact hΨ_map M
  refine ⟨ψ, ⟨hψ1, hΨ_eq⟩, fun ψ' ⟨_, hΨ'⟩ ↦ DFunLike.ext ψ' ψ fun a ↦ ?_⟩
  have happ := CStarMatrix.ext_iff.mpr
    (DFunLike.congr_fun (hΨ'.symm.trans hΨ_eq) (singleEntry i₀ i₀ a)) i₀ i₀
  simpa using happ

/-- Corollary of `existsUnique_ucp_of_scalarMatrix_mem_cstarMultiplicativeDomain` deriving
multiplicative-domain membership automatically from `Ψ (scalarStarAlgHom n A z) =
scalarStarAlgHom n B z`. -/
theorem existsUnique_ucp_of_map_scalarStarAlgHom_eq
    {n A B : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Ψ : CStarMatrix n n A →CP CStarMatrix n n B) (hΨ1 : Ψ 1 = 1)
    (hscal : ∀ z : CStarMatrix n n ℂ, Ψ (scalarStarAlgHom n A z) = scalarStarAlgHom n B z) :
    ∃! ψ : A →CP B, ψ 1 = 1 ∧ Ψ = ψ.mapCStarMatrix n :=
  existsUnique_ucp_of_scalarMatrix_mem_cstarMultiplicativeDomain Ψ hΨ1
    (scalarStarAlgHom_mem_cstarMultiplicativeDomain_of_map_eq Ψ hΨ1 hscal) hscal

end Decomposition

/-! ### Concrete `Fin 2` positive and negative benchmark witnesses -/

section Witnesses

/-- Diagonal pinching (dephasing) channel $\Delta_2(X) = E_{00} X E_{00} + E_{11} X E_{11}$ on
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def diagPinchFinTwo : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ :=
  krausMap (fun r : Fin 2 ↦ stdBasis r r)

/-- Explicit Kraus-map definition of `CStarMatrix.diagPinchFinTwo`. -/
theorem diagPinchFinTwo_def :
    diagPinchFinTwo = krausMap (fun r : Fin 2 ↦ stdBasis r r) := rfl

/-- Entrywise evaluation of `CStarMatrix.diagPinchFinTwo`: diagonal entries are preserved and
off-diagonal entries vanish. -/
@[simp, grind =] theorem diagPinchFinTwo_apply (X : CStarMatrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    diagPinchFinTwo X i j = if i = j then X i j else 0 := by
  rw [diagPinchFinTwo_def, krausMap_apply, sum_apply]
  have hterm (r : Fin 2) :
      ((stdBasis r r).conjTranspose * X * stdBasis r r) i j =
        if r = i ∧ r = j then X i j else 0 := by
    have hct : (stdBasis r r).conjTranspose = stdBasis r r := by
      rw [← star_eq_conjTranspose, star_stdBasis]
    rw [hct]
    have hL (k : Fin 2) : (stdBasis r r * X) i k = if r = i then X r k else 0 := by
      rw [mul_apply, Finset.sum_eq_single r]
      · by_cases hri : r = i <;> simp [hri]
      · intro k' _ hk'; simp [hk'.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [mul_apply]
    simp_rw [hL]
    rw [Finset.sum_eq_single r]
    · by_cases hri : r = i
      · subst hri
        by_cases hrj : r = j
        · subst hrj; simp
        · simp [hrj]
      · simp [hri]
    · intro k _ hk; simp [hk.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro r _ hr; simp [hr]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hri : r = i
    · subst hri; simp [hij]
    · simp [hri]

/-- `diagPinchFinTwo` is unital (`diagPinchFinTwo 1 = 1`). -/
theorem diagPinchFinTwo_one : diagPinchFinTwo 1 = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [one_apply, hij]

/-- Every diagonal matrix unit $E_{ii}$ in $M_2(\mathbb{C})$ belongs to the multiplicative domain
of `diagPinchFinTwo`. -/
theorem stdBasis_diag_mem_cstarMultiplicativeDomain_diagPinchFinTwo (i : Fin 2) :
    stdBasis i i ∈ diagPinchFinTwo.cstarMultiplicativeDomain diagPinchFinTwo_one := by
  have hp : IsStarProjection (stdBasis i i) := by
    rw [isStarProjection_iff']
    exact ⟨by simp, by simp⟩
  have himg : diagPinchFinTwo (stdBasis i i) = stdBasis i i := by
    ext k l
    by_cases hkl : k = l
    · subst hkl; simp
    · by_cases hik : i = k <;> simp [hkl, hik]
  have hΦp : IsStarProjection (diagPinchFinTwo (stdBasis i i)) := himg.symm ▸ hp
  exact diagPinchFinTwo.mem_cstarMultiplicativeDomain_of_isStarProjection diagPinchFinTwo_one hp hΦp

/-- Off-diagonal matrix unit $E_{01}$ does **not** belong to the multiplicative domain of
`diagPinchFinTwo`, witnessing a proper non-trivial multiplicative domain on $M_2(\mathbb{C})$. -/
theorem stdBasis_zero_one_not_mem_cstarMultiplicativeDomain_diagPinchFinTwo :
    stdBasis (0 : Fin 2) 1 ∉ diagPinchFinTwo.cstarMultiplicativeDomain diagPinchFinTwo_one := by
  rw [CompletelyPositiveMap.mem_cstarMultiplicativeDomain_iff]
  rintro ⟨hleft, -⟩
  have h0 : diagPinchFinTwo (stdBasis (0 : Fin 2) 1) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp
    · simp [hij]
  simp only [star_stdBasis, stdBasis_mul, ↓reduceIte, h0, star_zero, zero_mul] at hleft
  have h11 := CStarMatrix.ext_iff.mpr hleft 1 1
  simp at h11

/-- Positive `Fin 2` witness: on the nontrivial noncommutative C⋆-algebra $M_2(\mathbb{C})$,
`diagPinchFinTwo` is a unital completely positive map whose multiplicative domain contains the
nontrivial projection $E_{00}$ (`E_{00} ≠ 0`, `E_{00} ≠ 1`) yet is strictly smaller than `⊤`
(`E_{01} ∉ MD`). -/
theorem exists_proper_cstarMultiplicativeDomain_fin_two :
    ∃ (Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ) (h1 : Φ 1 = 1),
      stdBasis 0 0 ∈ Φ.cstarMultiplicativeDomain h1 ∧
        stdBasis 0 1 ∉ Φ.cstarMultiplicativeDomain h1 ∧
        Φ.cstarMultiplicativeDomain h1 ≠ ⊤ :=
  ⟨diagPinchFinTwo, diagPinchFinTwo_one,
    stdBasis_diag_mem_cstarMultiplicativeDomain_diagPinchFinTwo 0,
    stdBasis_zero_one_not_mem_cstarMultiplicativeDomain_diagPinchFinTwo,
    fun htop ↦ stdBasis_zero_one_not_mem_cstarMultiplicativeDomain_diagPinchFinTwo
      (htop.symm ▸ trivial)⟩

/-- Positive `Fin 2` witness for the scalar-matrix multiplicative-domain decomposition on the
nontrivial noncommutative algebra $M_2(M_2(\mathbb{C}))$:
`Ψ = diagPinchFinTwo.mapCStarMatrix (Fin 2)` satisfies all hypotheses of
`existsUnique_ucp_of_scalarMatrix_mem_cstarMultiplicativeDomain` with unique UCP factor
`diagPinchFinTwo`, while `Ψ` itself is not multiplicative
(`Ψ.cstarMultiplicativeDomain _ ≠ ⊤`). -/
theorem exists_mapCStarMatrix_decomposition_proper_md_fin_two :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    ∃ (Ψ : CStarMatrix (Fin 2) (Fin 2) A →CP CStarMatrix (Fin 2) (Fin 2) A) (hΨ1 : Ψ 1 = 1),
      Nontrivial A ∧
      (∀ z : CStarMatrix (Fin 2) (Fin 2) ℂ,
        scalarStarAlgHom (Fin 2) A z ∈ Ψ.cstarMultiplicativeDomain hΨ1) ∧
      (∀ z : CStarMatrix (Fin 2) (Fin 2) ℂ,
        Ψ (scalarStarAlgHom (Fin 2) A z) = scalarStarAlgHom (Fin 2) A z) ∧
      (∃! ψ : A →CP A, ψ 1 = 1 ∧ Ψ = ψ.mapCStarMatrix (Fin 2)) ∧
      Ψ.cstarMultiplicativeDomain hΨ1 ≠ ⊤ := by
  intro A
  let Ψ := diagPinchFinTwo.mapCStarMatrix (Fin 2)
  have hΨ1 : Ψ 1 = 1 := mapCStarMatrix_one (Fin 2) diagPinchFinTwo diagPinchFinTwo_one
  have hmd := scalarStarAlgHom_mem_cstarMultiplicativeDomain_mapCStarMatrix
    (n := Fin 2) diagPinchFinTwo diagPinchFinTwo_one
  have hscal := mapCStarMatrix_scalarStarAlgHom (n := Fin 2) diagPinchFinTwo diagPinchFinTwo_one
  refine ⟨Ψ, hΨ1, inferInstance, hmd, hscal,
    existsUnique_ucp_of_scalarMatrix_mem_cstarMultiplicativeDomain Ψ hΨ1 hmd hscal, fun htop ↦ ?_⟩
  let X : CStarMatrix (Fin 2) (Fin 2) A := singleEntry 0 0 (stdBasis 0 1)
  have hmem : X ∈ Ψ.cstarMultiplicativeDomain hΨ1 := htop.symm ▸ trivial
  rw [CompletelyPositiveMap.mem_cstarMultiplicativeDomain_iff] at hmem
  have hΨX : Ψ X = singleEntry 0 0 (diagPinchFinTwo (stdBasis 0 1)) := by
    rw [CompletelyPositiveMap.mapCStarMatrix_apply]
    exact map_singleEntry 0 0 (stdBasis 0 1) (map_zero diagPinchFinTwo)
  have h1 : diagPinchFinTwo (star (stdBasis 0 1) * stdBasis 0 1) =
      star (diagPinchFinTwo (stdBasis 0 1)) * diagPinchFinTwo (stdBasis 0 1) := by
    have h00 := CStarMatrix.ext_iff.mpr hmem.1 0 0
    rw [hΨX] at h00
    simp only [Ψ, X, CompletelyPositiveMap.mapCStarMatrix_apply, map_apply, star_singleEntry,
      singleEntry_mul_singleEntry, ↓reduceIte, singleEntry_apply, and_self] at h00
    exact h00
  have h2 : diagPinchFinTwo (stdBasis 0 1 * star (stdBasis 0 1)) =
      diagPinchFinTwo (stdBasis 0 1) * star (diagPinchFinTwo (stdBasis 0 1)) := by
    have h00 := CStarMatrix.ext_iff.mpr hmem.2 0 0
    rw [hΨX] at h00
    simp only [Ψ, X, CompletelyPositiveMap.mapCStarMatrix_apply, map_apply, star_singleEntry,
      singleEntry_mul_singleEntry, ↓reduceIte, singleEntry_apply, and_self] at h00
    exact h00
  exact stdBasis_zero_one_not_mem_cstarMultiplicativeDomain_diagPinchFinTwo ⟨h1, h2⟩

/-- Negative `Fin 2` witness (sharpness of scalar-matrix multiplicative-domain containment):
`diagPinchFinTwo` is unital completely positive on `CStarMatrix (Fin 2) (Fin 2) ℂ` (`A = B = ℂ`),
yet does not contain `scalarStarAlgHom (Fin 2) ℂ (stdBasis 0 1)` in its multiplicative domain and
cannot be written as `ψ.mapCStarMatrix (Fin 2)` for any `ψ : ℂ →CP ℂ`. -/
theorem not_exists_mapCStarMatrix_diagPinchFinTwo :
    ¬ ∃ ψ : ℂ →CP ℂ, diagPinchFinTwo = ψ.mapCStarMatrix (Fin 2) := by
  rintro ⟨ψ, hψ⟩
  have h00 : diagPinchFinTwo (stdBasis 0 0) 0 0 =
      ψ.mapCStarMatrix (Fin 2) (stdBasis 0 0) 0 0 :=
    CStarMatrix.ext_iff.mpr (DFunLike.congr_fun hψ (stdBasis 0 0)) 0 0
  have h01 : diagPinchFinTwo (stdBasis 0 1) 0 1 =
      ψ.mapCStarMatrix (Fin 2) (stdBasis 0 1) 0 1 :=
    CStarMatrix.ext_iff.mpr (DFunLike.congr_fun hψ (stdBasis 0 1)) 0 1
  simp only [diagPinchFinTwo_apply, ↓reduceIte, stdBasis_apply, and_self,
    CompletelyPositiveMap.mapCStarMatrix_apply, map_apply, Fin.zero_eq_one_iff,
    Nat.succ_succ_ne_one] at h00 h01
  exact one_ne_zero (h00.trans h01.symm)

/-- Negative `Fin 0` witness (sharpness of `[Nonempty n]` for uniqueness): on the empty index type
`Fin 0`, distinct unital completely positive maps `ψ₁ ≠ ψ₂` on the nontrivial C⋆-algebra `ℂ × ℂ`
have identical `Fin 0` matrix amplifications
`ψ₁.mapCStarMatrix (Fin 0) = ψ₂.mapCStarMatrix (Fin 0)`. -/
theorem not_unique_mapCStarMatrix_fin_zero :
    ∃ ψ₁ ψ₂ : (ℂ × ℂ) →CP (ℂ × ℂ),
      ψ₁ 1 = 1 ∧ ψ₂ 1 = 1 ∧ ψ₁ ≠ ψ₂ ∧
        ψ₁.mapCStarMatrix (Fin 0) = ψ₂.mapCStarMatrix (Fin 0) := by
  let π₁ : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ × ℂ) := StarAlgHom.id ℂ (ℂ × ℂ)
  let π₂ : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ × ℂ) :=
    { toFun := Prod.swap
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  let ψ₁ : (ℂ × ℂ) →CP (ℂ × ℂ) :=
    CompletelyPositiveMap.ofClass π₁.toNonUnitalStarAlgHom
  let ψ₂ : (ℂ × ℂ) →CP (ℂ × ℂ) :=
    CompletelyPositiveMap.ofClass π₂.toNonUnitalStarAlgHom
  have hne : ψ₁ ≠ ψ₂ := fun h ↦ by
    have happ := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
    exact one_ne_zero happ
  refine ⟨ψ₁, ψ₂, rfl, rfl, hne, DFunLike.ext _ _ fun _ ↦ CStarMatrix.ext fun i ↦ i.elim0⟩

end Witnesses

end CStarMatrix

end
