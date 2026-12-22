module

public import PaperLib.LinearAlgebra.SesquilinearForm.HilbertForm
public import Mathlib.Order.KrullDimension

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import PaperLib.LinearAlgebra.SesquilinearForm.PolarityHermitian
import PaperLib.LinearAlgebra.SesquilinearForm.SolerOrthomodular

/-!
# Piron–Maeda–Maeda and Solèr Representation Theorems for Orthomodular Spaces

Establishes the two classical representation pillars characterizing orthomodular spaces and
classical Hilbert spaces over `ℝ`, `ℂ`, and `ℍ[ℝ]`, together with bidirectional equivalences,
projective-orthoset corollaries, witnesses, and hypothesis-sharpness counterexamples:

1. **Maeda–Maeda / Piron representation (`OrthomodularSpace.maeda_maeda_representation`)**:
   every complete, product-irreducible, AC orthomodular lattice `L` of height at least `4` is
   ortholattice-isomorphic to `ClosedSubspace h hom.isAnisotropic` for some orthomodular space
   `(K, H, h)` over an associative division `*`-ring `K`
   (F. Maeda & S. Maeda, *Theory of Symmetric Lattices*, Springer-Verlag, 1970, Theorems 34.2 &
   34.5; C. Piron, *Helv. Phys. Acta* 37, 1964, 439–468).
2. **Solèr's theorem (`OrthomodularSpace.soler_orthomodular_hilbert`)**:
   every orthomodular space `(K, H, h)` over a division `*`-ring `K` admitting an infinite sequence
   of nonzero pairwise orthogonal vectors of equal length satisfies `K ≃⋆+* k.Carrier` for
   `k ∈ {ℝ, ℂ, ℍ[ℝ]}` (`StarAlgebra.RealDivKind`) and is semilinearly isomorphic to
   `lp (fun _ : ι ↦ k.Carrier) 2` for an infinite index type `ι`, intertwining `h` with
   `±φ ∘ hilbertForm k ι` (M. P. Solèr, *Commun. Algebra* 23, 1995, 219–243, Theorem 1).
3. **Corollaries, witnesses, and hypothesis-sharpness counterexamples**:
   - Bidirectional Maeda–Maeda characterization
     (`closedSubspace_complete_irreducible_ac_oml_iff`) and projective-orthoset coordinatization
     (`exists_projective_orthoEquiv_of_isPointClosed`).
   - Set-based formulation (`soler_orthomodular_hilbert_of_infinite_set`) and projective-orthoset
     consequence (`exists_hilbert_projective_of_equal_length`) of Solèr's theorem.
   - Witnesses (`hilbertForm_fin4_maeda_maeda_witness`, `hilbertForm_nat_soler_witness`) and
     sharpness counterexamples dropping product irreducibility
     (`set_fin4_not_closedSubspace_sharpness`), dropping the `±` sign disjunction
     (`neg_hilbertForm_nat_soler_sign_sharpness`), and dropping infiniteness of the equal-length
     orthogonal family (`pi_rat_fin4_soler_infinite_sharpness`).

## Main declarations

- `OrthomodularSpace.maeda_maeda_representation`
- `OrthomodularSpace.soler_orthomodular_hilbert`
- `OrthomodularSpace.exists_equalLength_seq_iff_infinite_set`
- `OrthomodularSpace.projective_orthoEquiv_hilbertForm_of_addEquiv`
- `OrthomodularSpace.closedSubspace_complete_irreducible_ac_oml_iff`
- `OrthomodularSpace.exists_projective_orthoEquiv_of_isPointClosed`
- `OrthomodularSpace.soler_orthomodular_hilbert_of_infinite_set`
- `OrthomodularSpace.exists_hilbert_projective_of_equal_length`
- `OrthomodularSpace.hilbertForm_fin4_maeda_maeda_witness`
- `OrthomodularSpace.set_fin4_not_closedSubspace_sharpness`
- `OrthomodularSpace.hilbertForm_nat_soler_witness`
- `OrthomodularSpace.neg_hilbertForm_nat_soler_sign_sharpness`
- `OrthomodularSpace.pi_rat_fin4_soler_infinite_sharpness`

## References

- C. Piron, *Axiomatique quantique*, Helv. Phys. Acta **37** (1964), 439–468,
  DOI `10.5169/seals-113494`.
- F. Maeda and S. Maeda, *Theory of Symmetric Lattices*, Springer-Verlag, 1970, Theorems 34.2 &
  34.5, DOI `10.1007/978-3-642-46248-1`.
- M. P. Solèr, *Characterization of Hilbert spaces by orthomodular spaces*, Commun. Algebra **23**
  (1995), 219–243, DOI `10.1080/00927879508825218`.
* Bert Lindenhovius, Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki
  maps*, arXiv:2207.09148 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace OrthomodularSpace

open MulOpposite Order Order.Orthoset StarAlgebra TauCeti
open scoped Order.Orthoset OrthomodularSpace lp

/-! ### Main Representation Theorems -/

section MainTheorems

/-- **Maeda–Maeda / Piron representation theorem** (F. Maeda & S. Maeda, *Theory of Symmetric
Lattices*, Springer-Verlag, 1970, Theorems 34.2 & 34.5): every complete, product-irreducible, AC
orthomodular lattice `L` of height at least `4` is ortholattice-isomorphic to
`ClosedSubspace h hom.isAnisotropic` for some orthomodular space `(K, H, h)` over an associative
division `*`-ring `K`. -/
theorem maeda_maeda_representation.{u} {L : Type u} [CompleteOrthomodularLattice L]
    [IsACLattice L] (hirr : IsProductIrreducible L) (hht : 4 ≤ Order.height (⊤ : L)) :
    ∃ (K H : Type u) (_ : DivisionRing K) (_ : StarRing K)
      (_ : AddCommGroup H) (_ : Module Kᵐᵒᵖ H) (h : StarHermitianForm K H)
      (hom : IsOrthomodular h),
      Nonempty (L ≃ₒ⊥ ClosedSubspace h hom.isAnisotropic) :=
  PaperLib.OrthomodularSpace.exists_orthomodular_closedSubspace_iso hirr hht

/-- **Solèr's theorem** (M. P. Solèr, *Commun. Algebra* 23 (1995), 219–243, Theorem 1): every
orthomodular space `(K, H, h)` over a division `*`-ring `K` admitting an infinite sequence
`u : ℕ → H` of nonzero pairwise orthogonal vectors of equal length (`h (u i) (u i) = h (u 0) (u 0)`)
has `K` isomorphic as a division `*`-ring to `ℝ`, `ℂ`, or `ℍ[ℝ]` (`RealDivKind`) and `H`
semilinearly isomorphic to `lp (fun _ : ι ↦ k.Carrier) 2` for an infinite index type `ι`,
intertwining `h` with `±φ ∘ hilbertForm k ι`. Both signs occur (`-hilbertForm .real ℕ` requires
the negative sign). -/
theorem soler_orthomodular_hilbert.{u, v} {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (u : ℕ → H) (hu_ne : ∀ i, u i ≠ 0)
    (hu_orth : Pairwise fun i j ↦ h (u i) (u j) = 0)
    (hu_eq : ∀ i, h (u i) (u i) = h (u 0) (u 0)) :
    ∃ (k : RealDivKind) (ι : Type v) (φ : k.Carrier ≃⋆+* K)
      (e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H),
      Infinite ι ∧
      (∀ (a : k.Carrier) (x : lp (fun _ : ι ↦ k.Carrier) 2),
        e (op a • x) = op (φ a) • e x) ∧
      ((∀ x y, h (e x) (e y) = φ (hilbertForm k ι x y)) ∨
        (∀ x y, h (e x) (e y) = -φ (hilbertForm k ι x y))) :=
  PaperLib.OrthomodularSpace.exists_hilbertForm_iso_of_equalLength hom u hu_ne hu_orth hu_eq

end MainTheorems

/-! ### Bridges (under standard Lean axioms) -/

section Bridges

/-- In any anisotropic `*`-Hermitian space `(K, H, h)`, existence of an infinite sequence of
nonzero pairwise orthogonal vectors of equal length is equivalent to existence of an infinite subset
`S ⊆ H` of pairwise orthogonal vectors of equal length. -/
theorem exists_equalLength_seq_iff_infinite_set {K H : Type*} [Ring K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (han : IsAnisotropic h) :
    (∃ u : ℕ → H, (∀ i, u i ≠ 0) ∧ (Pairwise fun i j ↦ h (u i) (u j) = 0) ∧
      ∀ i, h (u i) (u i) = h (u 0) (u 0)) ↔
    (∃ S : Set H, S.Infinite ∧ S.Pairwise (fun x y ↦ h x y = 0) ∧
      ∀ x ∈ S, ∀ y ∈ S, h x x = h y y) := by
  refine ⟨fun ⟨u, hu_ne, hu_orth, hu_eq⟩ ↦ ?_, fun ⟨S, hS_inf, hS_orth, hS_eq⟩ ↦ ?_⟩
  · have hinj : Function.Injective u := fun i j hij ↦ by
      by_contra hne
      have h0 : h (u i) (u i) = 0 := by
        have ho : h (u i) (u j) = 0 := hu_orth hne
        rwa [← hij] at ho
      exact han.self_ne_zero (hu_ne i) h0
    refine ⟨Set.range u, Set.infinite_range_of_injective hinj, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hu_orth fun hij ↦ hne (congrArg u hij)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact (hu_eq i).trans (hu_eq j).symm
  · obtain ⟨x₀, hx₀S, hx₀0⟩ : ∃ x₀ ∈ S, x₀ ≠ 0 := by
      obtain ⟨x₀, hx₀⟩ := (hS_inf.sdiff (Set.finite_singleton (0 : H))).nonempty
      exact ⟨x₀, hx₀.1, hx₀.2⟩
    have hne : ∀ y ∈ S, y ≠ 0 := fun y hyS hy0 ↦
      han.self_ne_zero hx₀0 (by rw [hS_eq x₀ hx₀S y hyS, hy0, h.zero_right])
    have _ : Infinite S := hS_inf.to_subtype
    let f : ℕ ↪ S := Infinite.natEmbedding S
    refine ⟨fun i ↦ (f i : H), fun i ↦ hne (f i).val (f i).property,
      fun {i j} hij ↦ hS_orth (f i).property (f j).property (fun hEq ↦ hij (f.injective
          (Subtype.ext hEq))),
      fun i ↦ hS_eq (f i).val (f i).property (f 0).val (f 0).property⟩

/-- An additive isomorphism `e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H` intertwining right scalar
multiplication via `φ : k.Carrier ≃⋆+* K` and matching `h` with `±φ ∘ hilbertForm k ι` induces a
projective orthoset isomorphism
`Projective h han ≃⊥ₒ Projective (hilbertForm k ι) (hilbertForm_isAnisotropic k ι)`. -/
theorem projective_orthoEquiv_hilbertForm_of_addEquiv
    {K H : Type*} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (han : IsAnisotropic h)
    {k : RealDivKind} {ι : Type*} (φ : k.Carrier ≃⋆+* K)
    (e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H)
    (he_smul : ∀ (a : k.Carrier) (x : lp (fun _ : ι ↦ k.Carrier) 2),
      e (op a • x) = op (φ a) • e x)
    (he_form : (∀ x y, h (e x) (e y) = φ (hilbertForm k ι x y)) ∨
      (∀ x y, h (e x) (e y) = -φ (hilbertForm k ι x y))) :
    Nonempty
      (Projective h han ≃⊥ₒ Projective (hilbertForm k ι) (hilbertForm_isAnisotropic k ι)) := by
  let σ : k.Carrierᵐᵒᵖ ≃+* Kᵐᵒᵖ := RingEquiv.op φ.toRingEquiv
  let _inst1 : RingHomInvPair (σ : k.Carrierᵐᵒᵖ →+* Kᵐᵒᵖ) (σ.symm : Kᵐᵒᵖ →+* k.Carrierᵐᵒᵖ) :=
    RingHomInvPair.of_ringEquiv σ
  let _inst2 : RingHomInvPair (σ.symm : Kᵐᵒᵖ →+* k.Carrierᵐᵒᵖ) (σ : k.Carrierᵐᵒᵖ →+* Kᵐᵒᵖ) :=
    RingHomInvPair.symm _ _
  let T : lp (fun _ : ι ↦ k.Carrier) 2 ≃ₛₗ[(σ : k.Carrierᵐᵒᵖ →+* Kᵐᵒᵖ)] H :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := e.map_add, map_smul' := fun ⟨a⟩ x ↦ he_smul a x }
  have hperp : ∀ x y : lp (fun _ : ι ↦ k.Carrier) 2,
      h (T x) (T y) = 0 ↔ hilbertForm k ι x y = 0 := fun x y ↦ by
    rcases he_form with hpos | hneg
    · change h (e x) (e y) = 0 ↔ _; rw [hpos]
      exact ⟨fun h0 ↦ φ.injective (h0.trans (map_zero φ).symm), fun h0 ↦ by rw [h0, map_zero]⟩
    · change h (e x) (e y) = 0 ↔ _; rw [hneg, neg_eq_zero]
      exact ⟨fun h0 ↦ φ.injective (h0.trans (map_zero φ).symm), fun h0 ↦ by rw [h0, map_zero]⟩
  exact ⟨(Projective.congrOfSemilinearEquiv T hperp).symm⟩

end Bridges

/-! ### Representation Corollaries -/

section Corollaries

@[instance_reducible]
private def mkCompleteOML {L : Type*} [CompleteOrtholattice L]
    (homl : ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) : CompleteOrthomodularLattice L where
  __ := (inferInstance : CompleteOrtholattice L)
  orthomodular := @homl

/-- Bidirectional Maeda–Maeda characterization for complete ortholattices `L` of height `≥ 4`:
`L` is a product-irreducible AC orthomodular lattice if and only if `L` is ortholattice-isomorphic
to `ClosedSubspace h hom.isAnisotropic` for some orthomodular space `(K, H, h)` over a division
`*`-ring `K`. -/
theorem closedSubspace_complete_irreducible_ac_oml_iff.{u} (L : Type u) [CompleteOrtholattice L]
    (hht : 4 ≤ Order.height (⊤ : L)) :
    (IsACLattice L ∧ IsProductIrreducible L ∧ ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      ∃ (K H : Type u) (_ : DivisionRing K) (_ : StarRing K)
        (_ : AddCommGroup H) (_ : Module Kᵐᵒᵖ H) (h : StarHermitianForm K H)
        (hom : IsOrthomodular h),
        Nonempty (L ≃ₒ⊥ ClosedSubspace h hom.isAnisotropic) := by
  refine ⟨fun ⟨hAC, hirr, homl⟩ ↦
    @maeda_maeda_representation L (mkCompleteOML homl) hAC hirr hht,
    fun ⟨K, H, _, _, _, _, h, hom, ⟨e⟩⟩ ↦ ?_⟩
  let _omlC : CompleteOrthomodularLattice (ClosedSubspace h hom.isAnisotropic) :=
    IsOrthomodular.toCompleteOrthomodularLattice hom
  have _acC : IsACLattice (ClosedSubspace h hom.isAnisotropic) :=
    ClosedSubspace.isACLattice h hom.isAnisotropic
  exact ⟨OrthoLatticeIso.isACLattice_of_orthoLatticeIso e,
    OrthoLatticeIso.isProductIrreducible_of_orthoLatticeIso e
      (Projective.isProductIrreducible_closedSubspace h hom.isAnisotropic),
    fun _ _ hxy ↦ OrthoLatticeIso.complOrthomodular_of_orthoLatticeIso e hxy⟩

/-- Projective-orthoset coordinatization corollary: every point-closed, irreducible orthoset `X`
whose orthoclosed lattice `OrthoClosed X` is an AC orthomodular lattice of height `≥ 4` is
isomorphic as an orthoset to `Projective h hom.isAnisotropic` for some orthomodular space
`(K, H, h)` over a division `*`-ring `K`. -/
theorem exists_projective_orthoEquiv_of_isPointClosed.{u} {X : Type u} [Orthoset X]
    (hpc : IsPointClosed X) (hirr : IsIrreducible X)
    (homl : ∀ ⦃A B : OrthoClosed X⦄, A ≤ B → B = A ⊔ (B ⊓ Aᶜ))
    [IsACLattice (OrthoClosed X)] (hht : 4 ≤ Order.height (⊤ : OrthoClosed X)) :
    ∃ (K H : Type u) (_ : DivisionRing K) (_ : StarRing K)
      (_ : AddCommGroup H) (_ : Module Kᵐᵒᵖ H) (h : StarHermitianForm K H)
      (hom : IsOrthomodular h),
      Nonempty (X ≃⊥ₒ Projective h hom.isAnisotropic) := by
  have hirrL : IsProductIrreducible (OrthoClosed X) :=
    isProductIrreducible_orthoClosed_of_isPointClosed hpc hirr
  obtain ⟨K, H, _, _, _, _, h, hom, ⟨eL⟩⟩ :=
    @maeda_maeda_representation (OrthoClosed X) (mkCompleteOML homl) inferInstance hirrL hht
  have hprojIso : Nonempty
      (OrthoClosed X ≃ₒ⊥ OrthoClosed (Projective h hom.isAnisotropic)) :=
    ⟨eL.trans (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic)⟩
  exact ⟨K, H, inferInstance, inferInstance, inferInstance, inferInstance, h, hom,
    (orthoEquiv_iff_orthoClosed_orthoLatticeIso hpc
      (Projective.isPointClosed_projective h hom.isAnisotropic)).mpr hprojIso⟩

/-- Set-based formulation of Solèr's theorem: every orthomodular space `(K, H, h)` containing an
infinite subset `S ⊆ H` of pairwise orthogonal vectors of equal length is semilinearly isomorphic
to `lp (fun _ : ι ↦ k.Carrier) 2` for some `k : RealDivKind` and infinite `ι`. -/
theorem soler_orthomodular_hilbert_of_infinite_set.{u, v} {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    {S : Set H} (hS_inf : S.Infinite) (hS_orth : S.Pairwise fun x y ↦ h x y = 0)
    (hS_eq : ∀ x ∈ S, ∀ y ∈ S, h x x = h y y) :
    ∃ (k : RealDivKind) (ι : Type v) (φ : k.Carrier ≃⋆+* K)
      (e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H),
      Infinite ι ∧
      (∀ (a : k.Carrier) (x : lp (fun _ : ι ↦ k.Carrier) 2),
        e (op a • x) = op (φ a) • e x) ∧
      ((∀ x y, h (e x) (e y) = φ (hilbertForm k ι x y)) ∨
        (∀ x y, h (e x) (e y) = -φ (hilbertForm k ι x y))) := by
  obtain ⟨u, hu_ne, hu_orth, hu_eq⟩ :=
    (exists_equalLength_seq_iff_infinite_set hom.isAnisotropic).mpr ⟨S, hS_inf, hS_orth, hS_eq⟩
  exact soler_orthomodular_hilbert hom u hu_ne hu_orth hu_eq

/-- Every orthomodular space admitting an infinite sequence of nonzero pairwise orthogonal vectors
of equal length has projective orthoset isomorphic to `Projective (hilbertForm k ι) ...` for some
`k : RealDivKind` (`ℝ`, `ℂ`, `ℍ[ℝ]`) and infinite index type `ι`. -/
theorem exists_hilbert_projective_of_equal_length.{u, v} {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (u : ℕ → H) (hu_ne : ∀ i, u i ≠ 0)
    (hu_orth : Pairwise fun i j ↦ h (u i) (u j) = 0)
    (hu_eq : ∀ i, h (u i) (u i) = h (u 0) (u 0)) :
    ∃ (k : RealDivKind) (ι : Type v) (_ : Infinite ι),
      Nonempty (Projective h hom.isAnisotropic ≃⊥ₒ
        Projective (hilbertForm k ι) (hilbertForm_isAnisotropic k ι)) := by
  obtain ⟨k, ι, φ, e, hinf, he_smul, he_form⟩ :=
    soler_orthomodular_hilbert hom u hu_ne hu_orth hu_eq
  exact ⟨k, ι, hinf,
    projective_orthoEquiv_hilbertForm_of_addEquiv hom.isAnisotropic φ e he_smul he_form⟩

end Corollaries

/-! ### Unmarked Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section WitnessesAndSharpness

/-- Unconditional base case (under standard Lean axioms) for `maeda_maeda_representation`: for each
`k : RealDivKind` (`ℝ`, `ℂ`, `ℍ[ℝ]`), `ClosedSubspace (hilbertForm k (Fin 4)) ...` is a complete,
product-irreducible, AC orthomodular lattice of height at least `4`. -/
theorem hilbertForm_fin4_maeda_maeda_witness (k : RealDivKind) :
    let h := hilbertForm k (Fin 4)
    let han := hilbertForm_isAnisotropic k (Fin 4)
    IsOrthomodular h ∧ IsACLattice (ClosedSubspace h han) ∧
      IsProductIrreducible (ClosedSubspace h han) ∧
      4 ≤ Order.height (⊤ : ClosedSubspace h han) ∧
      (∀ ⦃M N : ClosedSubspace h han⦄, M ≤ N → N = M ⊔ (N ⊓ Mᶜ)) := by
  intro h han
  let hom := hilbertForm_isOrthomodular k (Fin 4)
  let c : Fin 5 → ClosedSubspace h han := fun m ↦
    ClosedSubspace.closure h han
      (Set.range fun j : {i : Fin 4 // i.val < m.val} ↦ lp.single 2 j.val (1 : k.Carrier))
  have hc_mono : ∀ {a b : Fin 5}, a ≤ b → c a ≤ c b := fun hab ↦
    ClosedSubspace.closure_le_iff.mpr <| by
      rintro _ ⟨j, rfl⟩
      exact ClosedSubspace.subset_closure _ ⟨⟨j.val, lt_of_lt_of_le j.property hab⟩, rfl⟩
  have hc_lt : ∀ i : Fin 4, c i.castSucc < c i.succ := fun i ↦ by
    refine (hc_mono (Fin.castSucc_le_succ i)).lt_of_ne fun hEq ↦ ?_
    let v : lp (fun _ : Fin 4 ↦ k.Carrier) 2 := lp.single 2 i (1 : k.Carrier)
    have hv_mem : v ∈ c i.succ :=
      ClosedSubspace.subset_closure _ ⟨⟨i, Nat.lt_succ_self i.val⟩, rfl⟩
    rw [← hEq] at hv_mem
    have hv_perp : v ∈ perpSubmodule h
        (Set.range fun j : {r : Fin 4 // r.val < i.val} ↦ lp.single 2 j.val (1 : k.Carrier)) := by
      rintro _ ⟨j, rfl⟩
      exact (hilbertForm_single_one_pairwise k).1 (Fin.ne_of_val_ne j.property.ne')
    exact (hilbertForm_isAnisotropic k (Fin 4)).self_ne_zero (single_one_ne_zero k i)
      (hv_mem v hv_perp)
  let p : LTSeries (ClosedSubspace h han) :=
    { length := 4, toFun := c, step := hc_lt }
  have hht : (4 : ℕ∞) ≤ Order.height (⊤ : ClosedSubspace h han) := by
    simpa [p] using le_trans (Order.length_le_height_last (p := p))
      (Order.height_mono (le_top : p.last ≤ ⊤))
  exact ⟨hom, ClosedSubspace.isACLattice h han,
    Projective.isProductIrreducible_closedSubspace h han, hht,
    fun _ _ hMN ↦ (IsOrthomodular.toCompleteOrthomodularLattice hom).orthomodular hMN⟩

private local instance instCompleteOrthomodularLatticeSetFin4 :
    CompleteOrthomodularLattice (Set (Fin 4)) where
  compl_compl := compl_compl
  compl_anti {_ _} h := Set.compl_subset_compl.mpr h
  inf_compl_eq_bot := Set.inter_compl_self
  sup_compl_eq_top := Set.union_compl_self
  orthomodular {A B} hAB := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    refine ⟨fun hxB ↦ ?_, ?_⟩
    · by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hxB, hxA⟩
    · rintro (hxA | ⟨hxB, _⟩)
      · exact hAB hxA
      · exact hxB

/-- Hypothesis-sharpness counterexample for `maeda_maeda_representation` (dropping
`IsProductIrreducible`): `Set (Fin 4)` is a complete, AC, orthomodular lattice of height `≥ 4`, yet
is reducible (`¬ IsProductIrreducible (Set (Fin 4))`) and admits no ortholattice isomorphism onto
`ClosedSubspace h han` for any anisotropic `*`-Hermitian space `(K, H, h)` over a division `*`-ring.
-/
theorem set_fin4_not_closedSubspace_sharpness :
    IsACLattice (Set (Fin 4)) ∧
      4 ≤ Order.height (⊤ : Set (Fin 4)) ∧
      (∀ ⦃A B : Set (Fin 4)⦄, A ≤ B → B = A ⊔ (B ⊓ Aᶜ)) ∧
      ¬ IsProductIrreducible (Set (Fin 4)) ∧
      ∀ {K H : Type*} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
        (h : StarHermitianForm K H) (han : IsAnisotropic h),
        ¬ Nonempty (Set (Fin 4) ≃ₒ⊥ ClosedSubspace h han) := by
  have hac : IsACLattice (Set (Fin 4)) := by
    refine @IsACLattice.mk (Set (Fin 4)) _ _ inferInstance ⟨fun s a ha has ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Set.isAtom_iff.mp ha
    have hi : i ∉ s := fun his ↦ has (Set.singleton_subset_iff.mpr his)
    change s ⋖ s ∪ {i}; rw [Set.union_singleton]
    exact Set.covBy_insert hi
  let p : LTSeries (Set (Fin 4)) :=
    { length := 4
      toFun := fun m ↦ {j : Fin 4 | j.val < m.val}
      step := fun i ↦ Set.ssubset_iff_subset_ne.mpr
        ⟨fun j hj ↦ Nat.lt_succ_of_lt hj, fun hEq ↦ by
          have hmem : (i : Fin 4) ∈ {j : Fin 4 | j.val < i.succ.val} := Nat.lt_succ_self i.val
          rw [← hEq] at hmem; exact Nat.lt_irrefl i.val hmem⟩ }
  have hht : (4 : ℕ∞) ≤ Order.height (⊤ : Set (Fin 4)) := by
    simpa [p] using le_trans (Order.length_le_height_last (p := p))
      (Order.height_mono (le_top : p.last ≤ ⊤))
  have hnot_irr : ¬ IsProductIrreducible (Set (Fin 4)) := fun hirr ↦ by
    let L₁ := Set {i : Fin 4 // i = 0}
    let L₂ := Set {i : Fin 4 // i ≠ 0}
    have _ : Nontrivial L₁ := ⟨⟨⊥, ⊤, fun hEq ↦ by
      have h0 : (⟨0, rfl⟩ : {i : Fin 4 // i = 0}) ∈ (⊤ : L₁) := trivial
      rw [← hEq] at h0; exact h0⟩⟩
    have _ : Nontrivial L₂ := ⟨⟨⊥, ⊤, fun hEq ↦ by
      have h1 : (⟨1, by decide⟩ : {i : Fin 4 // i ≠ 0}) ∈ (⊤ : L₂) := trivial
      rw [← hEq] at h1; exact h1⟩⟩
    let splitIso : Set (Fin 4) ≃o L₁ × L₂ :=
      { toFun := fun S ↦ ({i | i.val ∈ S}, {i | i.val ∈ S})
        invFun := fun q ↦ Subtype.val '' q.1 ∪ Subtype.val '' q.2
        left_inv := fun S ↦ by
          ext i; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
          refine ⟨by rintro (⟨_, _, hS, rfl⟩ | ⟨_, _, hS, rfl⟩) <;> exact hS, fun hiS ↦ ?_⟩
          by_cases h0 : i = 0
          · exact Or.inl ⟨i, h0, hiS, rfl⟩
          · exact Or.inr ⟨i, h0, hiS, rfl⟩
        right_inv := fun q ↦ by
          ext i <;> simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Subtype.exists]
          · refine ⟨?_, fun hi1 ↦ Or.inl ⟨i.val, i.property, hi1, rfl⟩⟩
            rintro (⟨_, _, h1, hEq⟩ | ⟨_, haNe, _, hEq⟩)
            · exact (show (⟨_, _⟩ : {i : Fin 4 // i = 0}) = i from Subtype.ext hEq) ▸ h1
            · exact absurd (hEq.trans i.property) haNe
          · refine ⟨?_, fun hi2 ↦ Or.inr ⟨i.val, i.property, hi2, rfl⟩⟩
            rintro (⟨_, ha0, _, hEq⟩ | ⟨_, _, h2, hEq⟩)
            · exact absurd (hEq.symm.trans ha0) i.property
            · exact (show (⟨_, _⟩ : {i : Fin 4 // i ≠ 0}) = i from Subtype.ext hEq) ▸ h2
        map_rel_iff' := fun {S T} ↦ by
          change ({i : {i : Fin 4 // i = 0} | i.val ∈ S} ⊆ {i | i.val ∈ T} ∧
            {i : {i : Fin 4 // i ≠ 0} | i.val ∈ S} ⊆ {i | i.val ∈ T}) ↔ S ⊆ T
          refine ⟨fun ⟨h1, h2⟩ i hiS ↦ ?_, fun hST ↦ ⟨fun _ hiS ↦ hST hiS, fun _ hiS ↦ hST hiS⟩⟩
          by_cases h0 : i = 0
          · exact @h1 ⟨i, h0⟩ hiS
          · exact @h2 ⟨i, h0⟩ hiS }
    exact hirr ⟨L₁, L₂, inferInstance, inferInstance, inferInstance, inferInstance, ⟨splitIso⟩⟩
  refine ⟨hac, hht, fun _ _ hAB ↦ CompleteOrthomodularLattice.orthomodular hAB, hnot_irr,
    fun {K H} _ _ _ _ h han ⟨e⟩ ↦ ?_⟩
  let hpc := Projective.isPointClosed_projective h han
  let eO : Set (Fin 4) ≃ₒ⊥ OrthoClosed (Projective h han) :=
    e.trans (Projective.closedSubspaceOrderIsoOrthoClosed h han)
  let A : OrthoClosed (Projective h han) := eO {0}
  let B : OrthoClosed (Projective h han) := eO ({0} : Set (Fin 4))ᶜ
  have hBAc : B = Aᶜ := eO.map_compl ({0} : Set (Fin 4))
  have hA_ne : (A : Set (Projective h han)).Nonempty := Set.ne_empty_iff_nonempty.mp fun hem ↦ by
    have hbot : eO {0} = ⊥ := SetLike.coe_injective hem
    rw [← eO.map_bot] at hbot
    exact (Set.singleton_nonempty (0 : Fin 4)).ne_empty (EquivLike.injective eO hbot)
  have hB_ne : (B : Set (Projective h han)).Nonempty := Set.ne_empty_iff_nonempty.mp fun hem ↦ by
    have hbot : eO ({0} : Set (Fin 4))ᶜ = ⊥ := SetLike.coe_injective hem
    rw [← eO.map_bot] at hbot
    have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4))ᶜ := by decide
    rw [EquivLike.injective eO hbot] at h1; exact h1
  refine Projective.isIrreducible_projective h han ⟨A, B, hA_ne, hB_ne, ?_, ?_, ?_⟩
  · ext p; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
    have hatom : IsAtom (eO.symm (singletonClosed hpc p)) :=
      eO.symm.map_isAtom_iff.mpr (isAtom_singletonClosed hpc p)
    obtain ⟨i, hi⟩ := Set.isAtom_iff.mp hatom
    by_cases hi0 : i = 0
    · left
      have hle : eO.symm (singletonClosed hpc p) ≤ ({0} : Set (Fin 4)) := by rw [hi, hi0]
      exact (singletonClosed_le_iff hpc).mp (by simpa [A] using eO.map_le_map_iff.mpr hle)
    · right
      have hle : eO.symm (singletonClosed hpc p) ≤ ({0} : Set (Fin 4))ᶜ := by
        rw [hi, Set.singleton_subset_iff]; exact hi0
      exact (singletonClosed_le_iff hpc).mp (by simpa [B] using eO.map_le_map_iff.mpr hle)
  · rw [Set.disjoint_left]
    intro p hpA hpB; rw [hBAc] at hpB; exact not_perp_self p (hpB p hpA)
  · intro p hpA q hqB; rw [hBAc] at hqB; exact Orthoset.perp_symm (hqB p hpA)

/-- Unconditional base case (under standard Lean axioms) for `soler_orthomodular_hilbert`: for every
`k : RealDivKind` (`ℝ`, `ℂ`, `ℍ[ℝ]`), `hilbertForm k ℕ` is an orthomodular space with an infinite
sequence of nonzero pairwise orthogonal unit vectors (`lp.single 2 i 1`). -/
theorem hilbertForm_nat_soler_witness (k : RealDivKind) :
    IsOrthomodular (hilbertForm k ℕ) ∧
      ∃ u : ℕ → lp (fun _ : ℕ ↦ k.Carrier) 2,
        (∀ i, u i ≠ 0) ∧
        (Pairwise fun i j ↦ hilbertForm k ℕ (u i) (u j) = 0) ∧
        (∀ i, hilbertForm k ℕ (u i) (u i) = hilbertForm k ℕ (u 0) (u 0)) :=
  ⟨hilbertForm_isOrthomodular k ℕ,
    ⟨fun i ↦ lp.single 2 i (1 : k.Carrier), single_one_ne_zero k,
      (hilbertForm_single_one_pairwise k).1,
      fun i ↦ by rw [(hilbertForm_single_one_pairwise k).2 i,
        (hilbertForm_single_one_pairwise k).2 0]⟩⟩

/-- Hypothesis-sharpness counterexample for `soler_orthomodular_hilbert` (sign disjunction):
the negative-definite real Hilbert space `-hilbertForm .real ℕ` satisfies every hypothesis of
Solèr's theorem, yet admits no additive isomorphism `e` intertwining `-hilbertForm .real ℕ` with
`+φ ∘ hilbertForm k ι`. -/
theorem neg_hilbertForm_nat_soler_sign_sharpness.{v} :
    IsOrthomodular (-hilbertForm .real ℕ) ∧
      (∃ u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        (∀ i, u i ≠ 0) ∧
        (Pairwise fun i j ↦ (-hilbertForm .real ℕ) (u i) (u j) = 0) ∧
        (∀ i, (-hilbertForm .real ℕ) (u i) (u i) = (-hilbertForm .real ℕ) (u 0) (u 0))) ∧
      ¬ ∃ (k : RealDivKind) (ι : Type v) (φ : k.Carrier ≃⋆+* ℝ)
          (e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ lp (fun _ : ℕ ↦ ℝ) 2),
          ∀ x y, (-hilbertForm .real ℕ) (e x) (e y) = φ (hilbertForm k ι x y) := by
  refine ⟨(isOrthomodular_neg_iff (hilbertForm .real ℕ)).mpr (hilbertForm_isOrthomodular .real ℕ),
    ⟨fun i ↦ lp.single 2 i (1 : ℝ), single_one_ne_zero .real,
      fun {i j} hij ↦ by
        dsimp only; rw [StarHermitianForm.neg_apply, neg_eq_zero]
        exact (hilbertForm_single_one_pairwise .real).1 hij,
      fun i ↦ by rw [StarHermitianForm.neg_apply, StarHermitianForm.neg_apply,
        (hilbertForm_single_one_pairwise .real).2 i, (hilbertForm_single_one_pairwise .real).2 0]⟩,
    ?_⟩
  rintro ⟨k, ι, φ, e, hpos⟩
  let x : lp (fun _ : ι ↦ k.Carrier) 2 := e.symm (lp.single 2 0 (1 : ℝ))
  have hleft : (-hilbertForm .real ℕ) (e x) (e x) = -1 := by
    rw [e.apply_symm_apply, StarHermitianForm.neg_apply,
      (hilbertForm_single_one_pairwise .real).2 0]
  have hsq : hilbertForm k ι x x =
      ((‖x‖ : ℝ) • (1 : k.Carrier)) * ((‖x‖ : ℝ) • (1 : k.Carrier)) := by
    rw [hilbertForm_self, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, sq]
  have hright : (0 : ℝ) ≤ φ (hilbertForm k ι x x) := by
    rw [hsq, map_mul]; exact mul_self_nonneg _
  have heq := hpos x x; linarith

private lemma sup_perpSubmodule_eq_top_of_finrank {K H : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (han : IsAnisotropic h)
    (M : Submodule Kᵐᵒᵖ H) [FiniteDimensional Kᵐᵒᵖ M] :
    M ⊔ perpSubmodule h (M : Set H) = ⊤ := by
  suffices hmain : ∀ m : ℕ, ∀ N : Submodule Kᵐᵒᵖ H,
      [FiniteDimensional Kᵐᵒᵖ N] → Module.finrank Kᵐᵒᵖ N ≤ m →
        N ⊔ perpSubmodule h (N : Set H) = ⊤ from hmain (Module.finrank Kᵐᵒᵖ M) M le_rfl
  intro m; induction m with
  | zero =>
    intro N _ hr
    rw [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hr), perpSubmodule_bot, sup_top_eq]
  | succ m ih =>
    intro N _ hr; by_cases hNbot : N = ⊥
    · rw [hNbot, perpSubmodule_bot, sup_top_eq]
    · have hNne : N ≠ ⊥ := hNbot; rw [ne_eq, Submodule.eq_bot_iff] at hNne; push Not at hNne
      obtain ⟨v, hvN, hv0⟩ := hNne; have hvv : h v v ≠ 0 := han.self_ne_zero hv0
      let N₀ : Submodule Kᵐᵒᵖ H := N ⊓ perpSubmodule h ({v} : Set H)
      have hN₀lt : N₀ < N := lt_of_le_of_ne inf_le_left fun hEq ↦ hvv ((hEq ▸ hvN).2 v rfl)
      have _ : FiniteDimensional Kᵐᵒᵖ N₀ :=
        Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe (inf_le_left : N₀ ≤ N))
      have hlt_rank : Module.finrank Kᵐᵒᵖ N₀ < Module.finrank Kᵐᵒᵖ N :=
        Submodule.finrank_lt_finrank_of_lt hN₀lt
      have hN₀sup : N₀ ⊔ perpSubmodule h (N₀ : Set H) = ⊤ := ih N₀ (by omega)
      have hN_eq : N = (Kᵐᵒᵖ ∙ v) ⊔ N₀ := by
        refine le_antisymm ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvN)
          inf_le_left)
        intro x hx; let lam : K := (h v v)⁻¹ * h v x
        have hm₀ : x - op lam • v ∈ perpSubmodule h ({v} : Set H) := fun u hu ↦ by
          rw [Set.mem_singleton_iff.mp hu, apply_eq_zero_comm]
          rw [h.sub_right, h.op_smul_right, ← mul_assoc, mul_inv_cancel₀ hvv, one_mul, sub_self]
        rw [← add_sub_cancel (op lam • v) x]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
          (Submodule.subset_span rfl))) (Submodule.mem_sup_right
            ⟨N.sub_mem hx (N.smul_mem (op lam) hvN), hm₀⟩)
      rw [eq_top_iff]; intro x _; let α : K := (h v v)⁻¹ * h v x
      obtain ⟨n₀, hn₀, w, hwN₀, hxw⟩ :=
        Submodule.mem_sup.mp (show x - op α • v ∈ N₀ ⊔ perpSubmodule h (N₀ : Set H) from
          hN₀sup ▸ trivial)
      let β : K := (h v v)⁻¹ * h v w; let w₀ : H := w - op β • v
      have hw₀_v : w₀ ∈ perpSubmodule h ({v} : Set H) := fun u hu ↦ by
        rw [Set.mem_singleton_iff.mp hu, apply_eq_zero_comm]
        rw [h.sub_right, h.op_smul_right, ← mul_assoc, mul_inv_cancel₀ hvv, one_mul, sub_self]
      have hw₀_N : w₀ ∈ perpSubmodule h (N : Set H) := by
        rw [hN_eq, perpSubmodule_sup, Submodule.mem_inf]
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          rw [← op_unop c, h.op_smul_right, hw₀_v v rfl, zero_mul]
        · rw [h.sub_left, hwN₀ z hz, h.op_smul_left, (apply_eq_zero_comm h).mp (hz.2 v rfl),
            mul_zero, sub_zero]
      have hx_eq : x = (op α • v + n₀ + op β • v) + w₀ := by
        have hx_add : x = op α • v + (n₀ + w) := by rw [hxw, add_sub_cancel]
        rw [hx_add]; dsimp only [w₀]; abel
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (N.add_mem (N.add_mem (N.smul_mem _ hvN)
        hn₀.1) (N.smul_mem _ hvN))) (Submodule.mem_sup_right hw₀_N)

/-- Hypothesis-sharpness counterexample for `soler_orthomodular_hilbert` (infiniteness of the
equal-length orthogonal family): `(ℚ, Fin 4 → ℚ, StarHermitianForm.pi ℚ (Fin 4))` is an
orthomodular space admitting four nonzero pairwise orthogonal unit vectors (`Pi.single i 1`), yet
`ℚ` is not isomorphic as a `*`-ring to `ℝ`, `ℂ`, or `ℍ[ℝ]`. -/
theorem pi_rat_fin4_soler_infinite_sharpness :
    let h := StarHermitianForm.pi ℚ (Fin 4)
    IsOrthomodular h ∧
      (∃ u : Fin 4 → (Fin 4 → ℚ),
        (∀ i, u i ≠ 0) ∧ (Pairwise fun i j ↦ h (u i) (u j) = 0) ∧
        ∀ i, h (u i) (u i) = h (u 0) (u 0)) ∧
      ¬ ∃ k : RealDivKind, Nonempty (k.Carrier ≃⋆+* ℚ) := by
  intro h
  have han : IsAnisotropic h := fun x hx ↦ by
    have hxsum : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 = 0 := by
      simpa [h, StarHermitianForm.pi_apply, Fin.sum_univ_four, add_assoc] using hx
    have h0 : x 0 = 0 := by
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2),
        mul_self_nonneg (x 3)]
    have h1 : x 1 = 0 := by
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2),
        mul_self_nonneg (x 3)]
    have h2 : x 2 = 0 := by
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2),
        mul_self_nonneg (x 3)]
    have h3 : x 3 = 0 := by
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2),
        mul_self_nonneg (x 3)]
    funext i; rcases i with ⟨n, hi⟩; rcases n with _ | _ | _ | _ | n
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · omega
  have htop : Submodule.span ℚᵐᵒᵖ (Set.range fun i : Fin 4 ↦ Pi.single i (1 : ℚ)) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ by
      rw [show v = ∑ i : Fin 4, op (v i) • Pi.single i (1 : ℚ) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have _ : FiniteDimensional ℚᵐᵒᵖ (Fin 4 → ℚ) :=
    have _ := FiniteDimensional.span_of_finite ℚᵐᵒᵖ
      (Set.finite_range fun i : Fin 4 ↦ Pi.single i (1 : ℚ))
    Module.Finite.equiv (LinearEquiv.ofTop _ htop)
  have hom : IsOrthomodular h := ⟨han, fun M _ ↦ sup_perpSubmodule_eq_top_of_finrank han M⟩
  have hunit : ∀ i : Fin 4, h (Pi.single i (1 : ℚ)) (Pi.single i (1 : ℚ)) = 1 := fun i ↦ by
    rw [StarHermitianForm.pi_apply, Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [Pi.single_eq_of_ne hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨hom, ⟨fun i ↦ Pi.single i (1 : ℚ),
    fun i h0 ↦ one_ne_zero (α := ℚ) (by simpa using congrFun h0 i),
    fun {i j} hij ↦ by
      dsimp only [h]; rw [StarHermitianForm.pi_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri; simp [Pi.single_eq_of_ne hij]
      · simp [Pi.single_eq_of_ne hri],
    fun i ↦ by rw [hunit i, hunit 0]⟩, ?_⟩
  rintro ⟨k, ⟨φ⟩⟩
  let s : k.Carrier := (Real.sqrt 2 : ℝ) • (1 : k.Carrier)
  have hss : s * s = (1 : k.Carrier) + 1 := by
    dsimp only [s]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, Real.mul_self_sqrt (by norm_num),
      two_smul]
  have hrat : (φ s : ℚ) * φ s = 2 := by
    calc (φ s : ℚ) * φ s = φ (s * s) := (map_mul φ s s).symm
      _ = φ (1 + 1) := by rw [hss]
      _ = 1 + 1 := by rw [map_add, map_one]
      _ = 2 := by norm_num
  let q : ℚ := φ s
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum : (q.num * q.num : ℤ) = 2 * ((b : ℤ) * b) := by
    have hqeq : ((q.num : ℚ) / b) * ((q.num : ℚ) / b) = 2 := by
      simpa only [q, b, Rat.num_div_den] using hrat
    have hmul : ((q.num : ℚ) * q.num) = 2 * ((b : ℚ) * b) := by
      field_simp [hb0] at hqeq; linarith
    exact_mod_cast hmul
  have hnat : a * a = 2 * (b * b) := by
    have habs : ((a : ℤ) * a) = q.num * q.num := by
      simpa only [a, sq] using Int.natAbs_mul_self' q.num
    exact_mod_cast habs.trans hnum
  have ha2 : 2 ∣ a := by
    obtain ⟨c, hc | hc⟩ := Nat.even_or_odd' a
    · exact ⟨c, hc⟩
    · exfalso
      have hmod1 : (a * a) % 2 = 1 := by
        rw [hc, show (2 * c + 1) * (2 * c + 1) = 1 + 2 * (2 * c * c + 2 * c) by ring]
        omega
      have hmod0 : (a * a) % 2 = 0 := by rw [hnat]; omega
      omega
  obtain ⟨c, hca⟩ := ha2
  have hb2 : 2 ∣ b := by
    obtain ⟨d, hd | hd⟩ := Nat.even_or_odd' b
    · exact ⟨d, hd⟩
    · exfalso
      have hbnat : b * b = 2 * (c * c) :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          (by rw [← hnat, hca]; ring)
      have hmod1 : (b * b) % 2 = 1 := by
        rw [hd, show (2 * d + 1) * (2 * d + 1) = 1 + 2 * (2 * d * d + 2 * d) by ring]
        omega
      have hmod0 : (b * b) % 2 = 0 := by rw [hbnat]; omega
      omega
  have hdvd : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨c, hca⟩ hb2
  have hcop : a.gcd b = 1 := q.reduced
  rw [hcop] at hdvd; omega

end WitnessesAndSharpness

end OrthomodularSpace
