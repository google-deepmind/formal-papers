module

public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import PaperLib.Algebra.LeavittPathAlgebra.Examples
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
import PaperLib.Meta.Megatheorem

/-!
# The Ara–Brustenga–Cortiñas Exact Sequence for Leavitt Path Algebras

For a commutative ring `K` and a quiver `E` with finite vertex set, this module constructs the
vertex-diagonal algebra homomorphism `K^E →ₐ[K] L_K(E)`, the induced algebraic `K₁`- and
`K₂`-homomorphisms, and the transpose incidence operator `1 - A_E^t : M^{Reg(E)} →* M^E` for any
commutative group `M`.

Over any field `K` and any finite quiver `E`, the `K₁`–`K₂` segment of Theorem 7.6 of Ara,
Brustenga, and Cortiñas (2009) yields a six-term exact sequence
`K₂(K^E) → K₂(L_K(E)) → (Kˣ)^{Reg(E)} → (Kˣ)^E → K₁(L_K(E)) → ℤ^{Reg(E)} → ℤ^E`,
formalized as the single general literature pillar `ara_brustenga_cortinas_exact_seq_k1_k2`.
Unconditional realizations under standard Lean axioms are proved for every empty quiver and for
`TauCeti.RoseQuiver 0` over any local commutative ring, together with a field-hypothesis sharpness
counterexample over `ZMod 4` on `TauCeti.Quiver.OneLoop`.

## Main definitions

* `PaperLib.Algebra.KTheory.leavittVertexDiagAlgHom`: vertex-diagonal `K`-algebra homomorphism
  `(E → K) →ₐ[K] TauCeti.leavittPathAlgebra K E` sending `f` to `∑ v, f v • vertex K v`.
* `PaperLib.Algebra.KTheory.leavittVertexK1Hom`: vertex-diagonal `K₁`-homomorphism
  `(E → Kˣ) →* TauCeti.AlgebraicK1 (TauCeti.leavittPathAlgebra K E)`.
* `PaperLib.Algebra.KTheory.leavittVertexK2Hom`: vertex-diagonal `K₂`-homomorphism
  `PaperLib.Algebra.KTheory.AlgebraicK2 (E → K) →* PaperLib.Algebra.KTheory.AlgebraicK2
  (TauCeti.leavittPathAlgebra K E)`.
* `PaperLib.Algebra.KTheory.leavittIncidenceHom`: transpose incidence homomorphism `1 - A_E^t` from
  `({a : E // _root_.Quiver.IsRegularVertex a} → M)` to `(E → M)` for any commutative group `M`.

## Main results

* `PaperLib.Algebra.KTheory.leavittVertexDiagAlgHom_apply`,
  `PaperLib.Algebra.KTheory.leavittVertexDiagAlgHom_const`,
  `PaperLib.Algebra.KTheory.leavittVertexK1Hom_apply`,
  `PaperLib.Algebra.KTheory.leavittVertexK1Hom_const`,
  `PaperLib.Algebra.KTheory.leavittVertexK2Hom_apply`,
  `PaperLib.Algebra.KTheory.leavittIncidenceHom_apply`: evaluation and constant-function lemmas.
* `PaperLib.Algebra.KTheory.ara_brustenga_cortinas_exact_seq_k1_k2`: general finite-quiver
  Ara–Brustenga–Cortiñas exact sequence in degrees `K₁` and `K₂` (`megatheorem`).
* `PaperLib.Algebra.KTheory.exists_abc_exact_seq_of_isEmpty`,
  `PaperLib.Algebra.KTheory.exists_abc_exact_seq_rose_zero`,
  `PaperLib.Algebra.KTheory.not_exists_abc_k1_exact_zmod_four_oneLoop`: unconditional realizations
  and field-hypothesis sharpness counterexample under standard Lean axioms.

## References

* P. Ara, M. Brustenga, and G. Cortiñas, *`K`-theory of Leavitt path algebras*,
  Münster J. Math. **2** (2009), 5–34, arXiv:0903.0056, Theorem 7.6.
* P. Ara and M. Brustenga, *Module theory over Leavitt path algebras and `K`-theory*,
  J. Pure Appl. Algebra **214** (2010), 1131–1151, doi:10.1016/j.jpaa.2009.10.001.
* G. Abrams, P. Ara, and M. Siles Molina, *Leavitt Path Algebras*,
  Lecture Notes in Mathematics **2191**, Springer, 2017, doi:10.1007/978-1-4471-7344-1, Chapter 6.

## Tags

Leavitt path algebra, quiver, algebraic K-theory, exact sequence, K1, K2
-/

public section

universe u v w z

namespace PaperLib.Algebra.KTheory

/-- Vertex-diagonal `K`-algebra homomorphism `(E → K) →ₐ[K] L_K(E)` sending `f` to
`∑ a : E, f a • vertex K a`, defined for every quiver `E` with finite vertex set. -/
noncomputable def leavittVertexDiagAlgHom (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [Finite E] :
    (E → K) →ₐ[K] TauCeti.leavittPathAlgebra K E :=
  let _ : Fintype E := Fintype.ofFinite E
  { toFun f := ∑ a : E, f a • TauCeti.LeavittPathAlgebra.vertex K a
    map_one' := by simp [TauCeti.LeavittPathAlgebra.sum_vertex]
    map_mul' f g := by
      classical
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Finset.mul_sum, smul_mul_smul_comm]
      rw [Finset.sum_eq_single a]
      · simp [mul_smul]
      · intro b _ hba
        rw [TauCeti.LeavittPathAlgebra.vertex_mul_vertex_of_ne K hba.symm, smul_zero]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    map_zero' := by simp
    map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
    commutes' r := by
      change ∑ a : E, r • TauCeti.LeavittPathAlgebra.vertex K a =
        algebraMap K (TauCeti.leavittPathAlgebra K E) r
      rw [← Finset.smul_sum, TauCeti.LeavittPathAlgebra.sum_vertex,
        Algebra.algebraMap_eq_smul_one] }

/-- Pointwise evaluation of `leavittVertexDiagAlgHom` with respect to any `Fintype E` instance. -/
theorem leavittVertexDiagAlgHom_apply (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [Fintype E] (f : E → K) :
    leavittVertexDiagAlgHom K E f = ∑ a : E, f a • TauCeti.LeavittPathAlgebra.vertex K a := by
  change @Finset.sum E _ _ (@Finset.univ E (Fintype.ofFinite E))
      (fun a ↦ f a • TauCeti.LeavittPathAlgebra.vertex K a) = _
  exact Finset.sum_congr (congrArg (@Finset.univ E) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

/-- On a constant function `fun _ ↦ c`, `leavittVertexDiagAlgHom` equals `algebraMap K (L_K(E))`. -/
@[simp]
theorem leavittVertexDiagAlgHom_const (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [Finite E] (c : K) :
    leavittVertexDiagAlgHom K E (fun _ ↦ c) = algebraMap K (TauCeti.leavittPathAlgebra K E) c :=
  (leavittVertexDiagAlgHom K E).commutes c

/-- Vertex-diagonal `K₁`-homomorphism `(E → Kˣ) →* K₁(L_K(E))` induced by
`leavittVertexDiagAlgHom K E` and `TauCeti.AlgebraicK1.ofUnits`. -/
noncomputable def leavittVertexK1Hom (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [Finite E] :
    (E → Kˣ) →* TauCeti.AlgebraicK1 (TauCeti.leavittPathAlgebra K E) :=
  (TauCeti.AlgebraicK1.ofUnits (TauCeti.leavittPathAlgebra K E)).comp
    ((Units.map (leavittVertexDiagAlgHom K E).toRingHom.toMonoidHom).comp
      (MulEquiv.piUnits (M := fun _ : E ↦ K)).symm.toMonoidHom)

/-- Pointwise evaluation of `leavittVertexK1Hom`. -/
theorem leavittVertexK1Hom_apply (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [Finite E] (u : E → Kˣ) :
    leavittVertexK1Hom K E u =
      TauCeti.AlgebraicK1.ofUnits (TauCeti.leavittPathAlgebra K E)
        (Units.map (leavittVertexDiagAlgHom K E).toRingHom.toMonoidHom
          ((MulEquiv.piUnits (M := fun _ : E ↦ K)).symm u)) := by
  rw [leavittVertexK1Hom, MonoidHom.comp_apply, MonoidHom.comp_apply]
  rfl

/-- On a constant tuple `fun _ ↦ u`, `leavittVertexK1Hom K E` agrees with scalar stabilization via
`algebraMap K (L_K(E))`. -/
theorem leavittVertexK1Hom_const (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [Finite E] (u : Kˣ) :
    leavittVertexK1Hom K E (fun _ ↦ u) =
      TauCeti.AlgebraicK1.ofUnits (TauCeti.leavittPathAlgebra K E)
        (Units.map (algebraMap K (TauCeti.leavittPathAlgebra K E)).toMonoidHom u) := by
  rw [leavittVertexK1Hom_apply]
  congr 1
  ext
  change leavittVertexDiagAlgHom K E (fun _ ↦ (u : K)) =
    algebraMap K (TauCeti.leavittPathAlgebra K E) (u : K)
  exact leavittVertexDiagAlgHom_const K E (u : K)

/-- Vertex-diagonal `K₂`-homomorphism `K₂(E → K) →* K₂(L_K(E))` induced covariantly by
`leavittVertexDiagAlgHom K E`. -/
noncomputable def leavittVertexK2Hom (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [Finite E] :
    AlgebraicK2 (E → K) →* AlgebraicK2 (TauCeti.leavittPathAlgebra K E) :=
  PaperLib.Algebra.KTheory.AlgebraicK2.map (leavittVertexDiagAlgHom K E).toRingHom

/-- Pointwise evaluation of `leavittVertexK2Hom`. -/
theorem leavittVertexK2Hom_apply (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [Finite E] (x : PaperLib.Algebra.KTheory.AlgebraicK2 (E → K)) :
    leavittVertexK2Hom K E x =
      PaperLib.Algebra.KTheory.AlgebraicK2.map (leavittVertexDiagAlgHom K E).toRingHom x := by
  rw [leavittVertexK2Hom]

/-- Transpose incidence homomorphism `1 - A_E^t : M^{Reg(E)} →* M^E` for a quiver `E` with finite
vertex set and a commutative group `M` (written multiplicatively): at vertex `b : E`, it multiplies
the diagonal entry `f b` (when `b` is regular, else `1`) by `(∏ a ∈ Reg(E), f a ^ |a ⟶ b|)⁻¹`. -/
noncomputable def leavittIncidenceHom (E : Type v) [Quiver.{w} E] [Finite E]
    (M : Type z) [CommGroup M] :
    ({a : E // _root_.Quiver.IsRegularVertex a} → M) →* (E → M) :=
  let _ : Fintype {a : E // _root_.Quiver.IsRegularVertex a} := Fintype.ofFinite _
  { toFun f b :=
      @dite M (_root_.Quiver.IsRegularVertex b) (Classical.propDecidable _)
        (fun hb ↦ f ⟨b, hb⟩) (fun _ ↦ 1) *
        (∏ a : {a : E // _root_.Quiver.IsRegularVertex a}, f a ^ Nat.card (a.val ⟶ b))⁻¹
    map_one' := by
      ext b
      by_cases hb : _root_.Quiver.IsRegularVertex b
      · simp [dite_eq_left hb]
      · simp [dite_eq_right hb]
    map_mul' f g := by
      ext b
      by_cases hb : _root_.Quiver.IsRegularVertex b
      · simp only [Pi.mul_apply, dite_eq_left hb, mul_pow, Finset.prod_mul_distrib, mul_inv]
        ac_rfl
      · simp only [Pi.mul_apply, dite_eq_right hb, one_mul, mul_pow, Finset.prod_mul_distrib,
          mul_inv] }

/-- Pointwise evaluation of `leavittIncidenceHom` with respect to any `Fintype` instance on
regular vertices. -/
theorem leavittIncidenceHom_apply (E : Type v) [Quiver.{w} E] [Finite E]
    [Fintype {a : E // _root_.Quiver.IsRegularVertex a}] (M : Type z) [CommGroup M]
    (f : {a : E // _root_.Quiver.IsRegularVertex a} → M) (b : E) :
    leavittIncidenceHom E M f b =
      @dite M (_root_.Quiver.IsRegularVertex b) (Classical.propDecidable _)
        (fun hb ↦ f ⟨b, hb⟩) (fun _ ↦ 1) *
        (∏ a : {a : E // _root_.Quiver.IsRegularVertex a}, f a ^ Nat.card (a.val ⟶ b))⁻¹ := by
  change _ *
    (@Finset.prod {a : E // _root_.Quiver.IsRegularVertex a} _ _
      (@Finset.univ _ (Fintype.ofFinite _)) (fun a ↦ f a ^ Nat.card (a.val ⟶ b)))⁻¹ = _
  congr 2
  exact Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

/-- **Ara–Brustenga–Cortiñas Exact Sequence for Leavitt Path Algebras (`K₁` and `K₂`).**
Over any field `K` and for every finite quiver `E`, the algebraic `K`-theory of `L_K(E)` fits into
the six-term exact sequence
`K₂(K^E) → K₂(L_K(E)) → (Kˣ)^{Reg(E)} → (Kˣ)^E → K₁(L_K(E)) → ℤ^{Reg(E)} → ℤ^E`,
where the transpose incidence homomorphisms are `leavittIncidenceHom`, the vertex-diagonal maps are
`leavittVertexK2Hom` and `leavittVertexK1Hom`, and `ℤ` is written multiplicatively as
`Multiplicative ℤ`.

Literature citations:
* P. Ara, M. Brustenga, and G. Cortiñas, *`K`-theory of Leavitt path algebras*,
  Münster J. Math. **2** (2009), 5–34, arXiv:0903.0056, Theorem 7.6.
* G. Abrams, P. Ara, and M. Siles Molina, *Leavitt Path Algebras*,
  Lecture Notes in Mathematics **2191**, Springer, 2017, doi:10.1007/978-1-4471-7344-1,
  Chapter 6. -/
megatheorem ara_brustenga_cortinas_exact_seq_k1_k2 (K : Type u) [Field K]
    (E : Type v) [Quiver.{w} E] [Finite E] [∀ a b : E, Finite (a ⟶ b)] :
    ∃ (d₂ : PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittPathAlgebra K E) →*
          ({a : E // _root_.Quiver.IsRegularVertex a} → Kˣ))
      (d₁ : TauCeti.AlgebraicK1 (TauCeti.leavittPathAlgebra K E) →*
          ({a : E // _root_.Quiver.IsRegularVertex a} → Multiplicative ℤ)),
      d₂.ker = (leavittVertexK2Hom K E).range ∧
      d₂.range = (leavittIncidenceHom E Kˣ).ker ∧
      (leavittVertexK1Hom K E).ker = (leavittIncidenceHom E Kˣ).range ∧
      d₁.ker = (leavittVertexK1Hom K E).range ∧
      d₁.range = (leavittIncidenceHom E (Multiplicative ℤ)).ker

/-! ### Unconditional realizations and hypothesis-sharpness witness under standard Lean axioms -/

/-- Unconditional realization of the Ara–Brustenga–Cortiñas exact sequence on any empty quiver `E`
under standard Lean axioms (`L_K(E)` is the zero ring). -/
theorem exists_abc_exact_seq_of_isEmpty (K : Type u) [CommRing K]
    (E : Type v) [Quiver.{w} E] [IsEmpty E] :
    ∃ (d₂ : PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittPathAlgebra K E) →*
          ({a : E // _root_.Quiver.IsRegularVertex a} → Kˣ))
      (d₁ : TauCeti.AlgebraicK1 (TauCeti.leavittPathAlgebra K E) →*
          ({a : E // _root_.Quiver.IsRegularVertex a} → Multiplicative ℤ)),
      d₂.ker = (leavittVertexK2Hom K E).range ∧
      d₂.range = (leavittIncidenceHom E Kˣ).ker ∧
      (leavittVertexK1Hom K E).ker = (leavittIncidenceHom E Kˣ).range ∧
      d₁.ker = (leavittVertexK1Hom K E).range ∧
      d₁.range = (leavittIncidenceHom E (Multiplicative ℤ)).ker := by
  have hzero : Subsingleton (TauCeti.leavittPathAlgebra K E) := by
    let _ : Fintype E := Fintype.ofFinite E
    refine subsingleton_of_zero_eq_one ?_
    simpa using (TauCeti.LeavittPathAlgebra.sum_vertex (R := K) (E := E))
  have hK1 : Subsingleton (TauCeti.AlgebraicK1 (TauCeti.leavittPathAlgebra K E)) := by
    refine subsingleton_of_forall_eq 1 fun x ↦ ?_
    obtain ⟨n, u, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x
    have hu : u = 1 := Subsingleton.elim u 1
    rw [hu, map_one]
  refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [Subsingleton.elim x 1]
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · ext x; simp [Subsingleton.elim x 1]
  · exact Subsingleton.elim _ _

private lemma bijective_algebraicK1_map_of_ringEquiv {R : Type u} {S : Type v}
    [Ring R] [Ring S] (e : R ≃+* S) :
    Function.Bijective (TauCeti.AlgebraicK1.map e.toRingHom) := by
  refine ⟨fun a b h ↦ ?_, fun y ↦ ⟨TauCeti.AlgebraicK1.map e.symm.toRingHom y, ?_⟩⟩
  · have h' := congrArg (TauCeti.AlgebraicK1.map e.symm.toRingHom) h
    have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
      RingHom.ext fun x ↦ e.symm_apply_apply x
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← TauCeti.AlgebraicK1.map_comp, hc,
      TauCeti.AlgebraicK1.map_id, MonoidHom.id_apply, MonoidHom.id_apply] at h'
    exact h'
  · have hc : e.toRingHom.comp e.symm.toRingHom = RingHom.id S :=
      RingHom.ext fun x ↦ e.apply_symm_apply x
    rw [← MonoidHom.comp_apply, ← TauCeti.AlgebraicK1.map_comp, hc, TauCeti.AlgebraicK1.map_id,
      MonoidHom.id_apply]

/-- Unconditional realization of all five exactness identities of the Ara–Brustenga–Cortiñas exact
sequence on `TauCeti.RoseQuiver 0` over any local commutative ring `K` (in particular any field)
under standard Lean axioms. -/
theorem exists_abc_exact_seq_rose_zero (K : Type u) [CommRing K] [IsLocalRing K] :
    ∃ (d₂ : AlgebraicK2 (TauCeti.leavittPathAlgebra K (TauCeti.RoseQuiver 0)) →*
          ({a : TauCeti.RoseQuiver 0 // _root_.Quiver.IsRegularVertex a} → Kˣ))
      (d₁ : TauCeti.AlgebraicK1 (TauCeti.leavittPathAlgebra K (TauCeti.RoseQuiver 0)) →*
          ({a : TauCeti.RoseQuiver 0 // _root_.Quiver.IsRegularVertex a} → Multiplicative ℤ)),
      d₂.ker = (leavittVertexK2Hom K (TauCeti.RoseQuiver 0)).range ∧
      d₂.range = (leavittIncidenceHom (TauCeti.RoseQuiver 0) Kˣ).ker ∧
      (leavittVertexK1Hom K (TauCeti.RoseQuiver 0)).ker =
        (leavittIncidenceHom (TauCeti.RoseQuiver 0) Kˣ).range ∧
      d₁.ker = (leavittVertexK1Hom K (TauCeti.RoseQuiver 0)).range ∧
      d₁.range = (leavittIncidenceHom (TauCeti.RoseQuiver 0) (Multiplicative ℤ)).ker := by
  have hsink : ∀ a : TauCeti.RoseQuiver 0, TauCeti.Quiver.IsSink a := fun a ↦ by
    cases a; exact TauCeti.RoseQuiver.isSink_roseQuiver_zero
  have hempty : IsEmpty {a : TauCeti.RoseQuiver 0 // _root_.Quiver.IsRegularVertex a} :=
    ⟨fun ⟨a, ha⟩ ↦ ha.not_isSink (hsink a)⟩
  let eAlg : TauCeti.leavittPathAlgebra K (TauCeti.RoseQuiver 0) ≃ₐ[K]
      (TauCeti.RoseQuiver 0 → K) :=
    TauCeti.LeavittPathAlgebra.sinkOnlyAlgEquiv K hsink
  have hdiag : leavittVertexDiagAlgHom K (TauCeti.RoseQuiver 0) = eAlg.symm.toAlgHom := by
    ext f
    rw [leavittVertexDiagAlgHom_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.LeavittPathAlgebra.sinkOnlyAlgEquiv_symm_apply]
  have hk2_surj : Function.Surjective (leavittVertexK2Hom K (TauCeti.RoseQuiver 0)) := by
    intro y
    refine ⟨PaperLib.Algebra.KTheory.AlgebraicK2.map eAlg.toRingHom y, ?_⟩
    rw [leavittVertexK2Hom, hdiag, ← MonoidHom.comp_apply, ← AlgebraicK2.map_comp]
    have hcomp : eAlg.symm.toAlgHom.toRingHom.comp eAlg.toRingHom =
        RingHom.id (TauCeti.leavittPathAlgebra K (TauCeti.RoseQuiver 0)) :=
      RingHom.ext fun x ↦ eAlg.symm_apply_apply x
    rw [hcomp, PaperLib.Algebra.KTheory.AlgebraicK2.map_id, MonoidHom.id_apply]
  let eK : K ≃+* (TauCeti.RoseQuiver 0 → K) :=
    { toFun c _ := c
      invFun f := f TauCeti.RoseQuiver.vertex
      left_inv _ := rfl
      right_inv f := by ext a; cases a; rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  have hk1_bij : Function.Bijective (leavittVertexK1Hom K (TauCeti.RoseQuiver 0)) := by
    let phi : (TauCeti.RoseQuiver 0 → Kˣ) →* Kˣ :=
      (Units.map eK.symm.toMonoidHom).comp
        (MulEquiv.piUnits (M := fun _ : TauCeti.RoseQuiver 0 ↦ K)).symm.toMonoidHom
    have hEq : leavittVertexK1Hom K (TauCeti.RoseQuiver 0) =
        ((TauCeti.AlgebraicK1.map eAlg.symm.toRingEquiv.toRingHom).comp
          (TauCeti.AlgebraicK1.map eK.toRingHom)).comp
          ((TauCeti.AlgebraicK1.detEquivOfLocalRing K).symm.toMonoidHom.comp phi) := by
      ext u
      simp only [leavittVertexK1Hom, phi, MonoidHom.comp_apply, hdiag, MulEquiv.coe_toMonoidHom,
        TauCeti.AlgebraicK1.detEquivOfLocalRing_symm_apply, TauCeti.AlgebraicK1.map_ofUnits]
      congr 1
    rw [hEq]
    have h3 : Function.Bijective (Units.map eK.symm.toMonoidHom) :=
      ⟨fun a b h ↦ by
        have := congrArg (Units.map eK.toMonoidHom) h
        ext a; simpa using congrFun (congrArg Units.val this) a,
       fun y ↦ ⟨Units.map eK.toMonoidHom y, by ext; simp⟩⟩
    have hphi : Function.Bijective phi :=
      h3.comp (MulEquiv.piUnits (M := fun _ : TauCeti.RoseQuiver 0 ↦ K)).symm.bijective
    exact ((bijective_algebraicK1_map_of_ringEquiv eAlg.symm.toRingEquiv).comp
      (bijective_algebraicK1_map_of_ringEquiv eK)).comp
      ((TauCeti.AlgebraicK1.detEquivOfLocalRing K).symm.bijective.comp hphi)
  refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [hk2_surj x]
  · exact Subsingleton.elim _ _
  · ext u
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro hu
      refine ⟨1, ?_⟩
      rw [map_one]
      exact (hk1_bij.1 (hu.trans (map_one _).symm)).symm
    · rintro ⟨f, rfl⟩
      rw [Subsingleton.elim f 1, map_one, map_one]
  · ext x; simp [hk1_bij.2 x]
  · exact Subsingleton.elim _ _

private lemma zmodFourInvol_sq :
    (1 + LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1) *
      (1 + LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1) = 1 := by
  have h2 : (LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1) *
      (LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1) = 0 := by
    have h4 : LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.C (2 : ZMod 4) = 0 := by
      rw [← map_mul]; change LaurentPolynomial.C (0 : ZMod 4) = 0; rw [map_zero]
    calc _
        = (LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.C (2 : ZMod 4)) *
            (LaurentPolynomial.T 1 * LaurentPolynomial.T 1) := by
              simp only [mul_assoc, mul_left_comm]
      _ = 0 := by rw [h4, zero_mul]
  have h2a : LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1 +
      LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1 = 0 := by
    rw [← add_mul, ← map_add]
    change LaurentPolynomial.C (0 : ZMod 4) * LaurentPolynomial.T 1 = 0
    rw [map_zero, zero_mul]
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, h2, add_zero, add_assoc, h2a,
    add_zero]

private noncomputable def zmodFourInvolUnit : (LaurentPolynomial (ZMod 4))ˣ where
  val := 1 + LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1
  inv := 1 + LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1
  val_inv := zmodFourInvol_sq
  inv_val := zmodFourInvol_sq

/-- Hypothesis-sharpness witness under standard Lean axioms: weakening `[Field K]` to a local
commutative ring fails the exactness identity `d₁.ker = (leavittVertexK1Hom K E).range`. Over
`ZMod 4` and `TauCeti.Quiver.OneLoop`, `1 + 2 T` is an involution in
`(LaurentPolynomial (ZMod 4))ˣ`, so any homomorphism into `Multiplicative ℤ` must kill its
`K₁`-class even though it does not lie in the image of `leavittVertexK1Hom`. -/
theorem not_exists_abc_k1_exact_zmod_four_oneLoop :
    ¬ ∃ (d₁ : TauCeti.AlgebraicK1 (TauCeti.leavittPathAlgebra (ZMod 4)
            TauCeti.Quiver.OneLoop) →*
          ({a : TauCeti.Quiver.OneLoop // _root_.Quiver.IsRegularVertex a} → Multiplicative ℤ)),
      d₁.ker = (leavittVertexK1Hom (ZMod 4) TauCeti.Quiver.OneLoop).range := by
  rintro ⟨d₁, hker⟩
  let eL : TauCeti.leavittPathAlgebra (ZMod 4) TauCeti.Quiver.OneLoop ≃ₐ[ZMod 4]
      LaurentPolynomial (ZMod 4) :=
    TauCeti.LeavittPathAlgebra.oneLoopLaurentAlgEquiv (ZMod 4)
  let x : TauCeti.AlgebraicK1 (TauCeti.leavittPathAlgebra (ZMod 4) TauCeti.Quiver.OneLoop) :=
    TauCeti.AlgebraicK1.ofUnits _ (Units.map eL.symm.toMonoidHom zmodFourInvolUnit)
  have hx2 : x * x = 1 := by
    have hu2 : zmodFourInvolUnit * zmodFourInvolUnit = 1 :=
      Units.ext zmodFourInvolUnit.val_inv
    simp only [x, ← map_mul, hu2, map_one]
  have hx_ker : d₁ x = 1 := by
    ext a
    have hmul : d₁ x a * d₁ x a = 1 := by
      have := congrFun (congrArg d₁ hx2) a
      simpa [map_mul, Pi.mul_apply] using this
    have hadd : Multiplicative.toAdd (d₁ x a) + Multiplicative.toAdd (d₁ x a) = 0 := by
      simpa [toAdd_mul] using congrArg Multiplicative.toAdd hmul
    change d₁ x a = 1
    exact Multiplicative.toAdd.injective (by change Multiplicative.toAdd (d₁ x a) = 0; omega)
  have hx_mem : x ∈ (leavittVertexK1Hom (ZMod 4) TauCeti.Quiver.OneLoop).range := by
    rw [← hker, MonoidHom.mem_ker]
    exact hx_ker
  obtain ⟨u, hu⟩ := hx_mem
  have hdet := congrArg (PaperLib.Algebra.KTheory.AlgebraicK1.det (LaurentPolynomial (ZMod 4)) ∘
      TauCeti.AlgebraicK1.map eL.toRingHom) hu
  simp only [Function.comp_apply, leavittVertexK1Hom, MonoidHom.comp_apply, x,
    TauCeti.AlgebraicK1.map_ofUnits, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits] at hdet
  have hval := congrArg Units.val hdet
  have hlhs : eL (leavittVertexDiagAlgHom (ZMod 4) TauCeti.Quiver.OneLoop
      ((MulEquiv.piUnits (M := fun _ : TauCeti.Quiver.OneLoop ↦ ZMod 4)).symm u :
        TauCeti.Quiver.OneLoop → ZMod 4)) =
      LaurentPolynomial.C (u TauCeti.Quiver.OneLoop.vertex : ZMod 4) := by
    rw [leavittVertexDiagAlgHom_apply, Fintype.sum_unique, map_smul,
      TauCeti.LeavittPathAlgebra.oneLoopLaurentAlgEquiv_vertex, Algebra.smul_def, mul_one]
    rfl
  have hrhs : eL (eL.symm (zmodFourInvolUnit : LaurentPolynomial (ZMod 4))) =
      (zmodFourInvolUnit : LaurentPolynomial (ZMod 4)) :=
    eL.apply_symm_apply _
  change eL (leavittVertexDiagAlgHom (ZMod 4) TauCeti.Quiver.OneLoop
      ((MulEquiv.piUnits (M := fun _ : TauCeti.Quiver.OneLoop ↦ ZMod 4)).symm u :
        TauCeti.Quiver.OneLoop → ZMod 4)) =
      eL (eL.symm (zmodFourInvolUnit : LaurentPolynomial (ZMod 4))) at hval
  rw [hlhs, hrhs] at hval
  have hcoeff := congrArg (fun p : LaurentPolynomial (ZMod 4) ↦ p.coeff 1) hval
  have h1 : (1 : LaurentPolynomial (ZMod 4)).coeff 1 = 0 := by
    have hC1 : (1 : LaurentPolynomial (ZMod 4)) = LaurentPolynomial.C (1 : ZMod 4) :=
      (map_one LaurentPolynomial.C).symm
    rw [hC1, LaurentPolynomial.C_apply]
    decide
  have h2t : (LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1).coeff 1 = (2 : ZMod 4) := by
    rw [show LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1 =
      (2 : ZMod 4) • (LaurentPolynomial.T 1 : LaurentPolynomial (ZMod 4)) from
        (Algebra.smul_def _ _).symm]
    simp
  change (LaurentPolynomial.C (u TauCeti.Quiver.OneLoop.vertex : ZMod 4)).coeff 1 =
      ((1 : LaurentPolynomial (ZMod 4)) +
        LaurentPolynomial.C (2 : ZMod 4) * LaurentPolynomial.T 1).coeff 1 at hcoeff
  rw [LaurentPolynomial.C_apply, ite_eq_right one_ne_zero, AddMonoidAlgebra.coeff_add,
    add_apply, h1, h2t, zero_add] at hcoeff
  exact (by decide : (0 : ZMod 4) ≠ 2) hcoeff

end PaperLib.Algebra.KTheory

end
