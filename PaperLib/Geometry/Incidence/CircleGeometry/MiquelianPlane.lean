module

public import PaperLib.Geometry.Incidence.CircleGeometry.Counting
public import PaperLib.Geometry.Incidence.CircleGeometry.MinkowskiPlane.ProjectiveLine
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.RingTheory.Norm.Quadratic

import Mathlib.FieldTheory.Fixed
import Mathlib.Tactic.LinearCombination

/-!
# Miquelian Inversive Planes, Circle Inversions, and $\mathrm{P\Gamma L}$ Automorphisms

This module formalizes classical Miquelian inversive (Möbius) planes $\mathcal{M}(E, \sigma)$
attached to a quadratic involution $\sigma : E \simeq+* E$ (in particular $M(q)$ over
$\mathbb{F}_{q^2}/\mathbb{F}_q$ with $\sigma(x) = x^q$):

1. **Fixed subfield and quadratic involution infrastructure (`CircleGeometry.miquelianSubfield`,
   `CircleGeometry.IsQuadraticInvolution`, `CircleGeometry.qFrobenius`)**: over any field $E$
   with an involutive automorphism $\sigma \neq \mathrm{id}$, the fixed subfield
   $F = \mathrm{Fix}(\sigma)$ satisfies $[E : F] = 2$; when $E$ is finite of fixed-subfield
   order $q = |F|$, $\sigma(x) = x^q$ and $|E| = q^2$.
2. **Projective line action on `OnePoint E` (`CircleGeometry.pglToPermHom`,
   `CircleGeometry.onePointRingEquiv`, `CircleGeometry.mapPGLMulAut`)**: sharp $3$-transitivity of
   $\mathrm{PGL}(2, E)$ on `OnePoint E`, characterization of the point stabilizer of $\infty$ by
   affine transformations `CircleGeometry.affPGL`, and semilinear conjugation by field
   automorphisms $\tau : E \simeq+* E$.
3. **Miquelian Möbius plane (`CircleGeometry.miquelianBaseCircle`, `CircleGeometry.MiquelianCircle`,
   `CircleGeometry.miquelianPlane`)**: genuine $\mathrm{PGL}(2, E)$-orbits of
   $\mathbb{P}^1(F) = \{\infty\} \cup F$ inside `OnePoint E`, stabilizer identification with
   $\mathrm{PGL}(2, F)$ (`CircleGeometry.pgl_smul_image_miquelianBaseCircle_eq_iff`), verification
   of `CircleGeometry.IsMobiusPlane` over any quadratic involution (finite or infinite), and finite
   order $q$ with $|P| = q^2 + 1$ and $|C| = q(q^2 + 1)$.
4. **Circle inversion and $\mathrm{P\Gamma L}$ automorphisms (`CircleGeometry.circleInversion`,
   `CircleGeometry.pglAut`, `CircleGeometry.pGammaLAutOfComm`, `CircleGeometry.pGammaLAut`,
   `CircleGeometry.circleInversionAut`)**: well-defined involutive circle inversions fixing each
   circle pointwise and incidence-preserving automorphisms in `(miquelianPlane σ).autSubgroup`.
5. **Concrete witnesses**: $M(2)$ on $\mathrm{GF}(2, 2)$ ($5$ points, $10$ circles) and a negative
   witness showing the identity automorphism is not a quadratic involution.

## Main declarations

* `CircleGeometry.miquelianSubfield`, `CircleGeometry.IsQuadraticInvolution`,
  `CircleGeometry.qFrobenius`, `CircleGeometry.pglToPermHom`, `CircleGeometry.onePointRingEquiv`,
  `CircleGeometry.mapPGLMulAut`
* `CircleGeometry.miquelianBaseCircle`, `CircleGeometry.IsMiquelianCircle`,
  `CircleGeometry.MiquelianCircle`, `CircleGeometry.miquelianPlane`,
  `CircleGeometry.isMobiusPlane_miquelianPlane`, `CircleGeometry.hasOrder_miquelianPlane`,
  `CircleGeometry.miquelianPlane_card_point`, `CircleGeometry.miquelianPlane_card_circle`
* `CircleGeometry.circleInversion`, `CircleGeometry.circleInversion_involutive`,
  `CircleGeometry.circleInversion_fix_iff`, `CircleGeometry.pglAut`,
  `CircleGeometry.pGammaLAutOfComm`, `CircleGeometry.pGammaLAut`,
  `CircleGeometry.circleInversionAut`
* `CircleGeometry.miquelianGF4_card_point`, `CircleGeometry.miquelianGF4_card_circle`,
  `CircleGeometry.not_isQuadraticInvolution_refl`

## References

* Jeremy M. Dover, *Nests and nest accessories*, arXiv:2610.05514 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace CircleGeometry

open scoped LinearAlgebra.Projectivization MatrixGroups OnePoint

/-! ### 1. Fixed Subfield and Quadratic Involutions -/

section SubfieldAndInvolution

variable {E : Type*} [Field E]

/-- The fixed subfield $F = \{x \in E \mid \sigma(x) = x\}$ of a ring automorphism
$\sigma : E \simeq+* E$. -/
def miquelianSubfield (σ : E ≃+* E) : Subfield E where
  toSubring := σ.toRingHom.eqLocus (RingHom.id E)
  inv_mem' {x} hx := by
    simp only [Subring.mem_carrier, RingHom.mem_eqLocus, RingHom.id_apply] at hx ⊢
    rw [map_inv₀, hx]

lemma miquelianSubfield_def (σ : E ≃+* E) :
    (miquelianSubfield σ : Set E) = { x : E | σ x = x } := rfl

/-- Membership in `CircleGeometry.miquelianSubfield` holds iff $\sigma(x) = x$. -/
@[simp, grind =] lemma mem_miquelianSubfield_iff {σ : E ≃+* E} {x : E} :
    x ∈ miquelianSubfield σ ↔ σ x = x := Iff.rfl

/-- A ring automorphism $\sigma : E \simeq+* E$ is a quadratic involution if
$\sigma \neq \mathrm{id}$ and $\sigma \circ \sigma = \mathrm{id}$. -/
def IsQuadraticInvolution (σ : E ≃+* E) : Prop :=
  σ ≠ RingEquiv.refl E ∧ Function.Involutive σ

lemma isQuadraticInvolution_def (σ : E ≃+* E) :
    IsQuadraticInvolution σ = (σ ≠ RingEquiv.refl E ∧ Function.Involutive σ) := rfl

/-- Characterization of `CircleGeometry.IsQuadraticInvolution` by nontriviality and
involutivity. -/
@[simp, grind =] lemma isQuadraticInvolution_iff {σ : E ≃+* E} :
    IsQuadraticInvolution σ ↔ σ ≠ RingEquiv.refl E ∧ Function.Involutive σ := Iff.rfl

/-- Every quadratic involution $\sigma$ moves at least one element outside
`CircleGeometry.miquelianSubfield`. -/
theorem IsQuadraticInvolution.exists_notMem_miquelianSubfield {σ : E ≃+* E}
    (hσ : IsQuadraticInvolution σ) : ∃ x : E, x ∉ miquelianSubfield σ := by
  by_contra! h
  apply hσ.1; ext x; exact h x

/-- For any quadratic involution $\sigma$ of a field $E$, $E$ has degree $2$ over
`CircleGeometry.miquelianSubfield`. -/
theorem IsQuadraticInvolution.finrank_eq_two {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ) :
    Module.finrank (miquelianSubfield σ) E = 2 := by
  obtain ⟨α, hα⟩ := hσ.exists_notMem_miquelianSubfield
  have hα_ne : α - σ α ≠ 0 := fun h ↦ hα (sub_eq_zero.mp h).symm
  let φ : (Fin 2 → miquelianSubfield σ) →ₗ[miquelianSubfield σ] E :=
    { toFun := fun c ↦ (c 0).val + (c 1).val * α
      map_add' := fun c d ↦ by simp only [Pi.add_apply]; push_cast; ring
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change r.val * (c 0).val + r.val * (c 1).val * α = r.val * ((c 0).val + (c 1).val * α)
        ring }
  have hbij : Function.Bijective φ := by
    refine ⟨fun c d hcd ↦ ?_, fun x ↦ ?_⟩
    · have hcd' : (c 0).val + (c 1).val * α = (d 0).val + (d 1).val * α := hcd
      have hc0 : σ (c 0).val = (c 0).val := (c 0).property
      have hc1 : σ (c 1).val = (c 1).val := (c 1).property
      have hd0 : σ (d 0).val = (d 0).val := (d 0).property
      have hd1 : σ (d 1).val = (d 1).val := (d 1).property
      have hcdσ : (c 0).val + (c 1).val * σ α = (d 0).val + (d 1).val * σ α := by
        have := congrArg σ hcd'
        rw [map_add, map_add, map_mul, map_mul, hc0, hc1, hd0, hd1] at this
        exact this
      have hb_diff : ((c 1).val - (d 1).val) * (α - σ α) = 0 := by
        linear_combination hcd' - hcdσ
      have hb : (c 1).val = (d 1).val :=
        sub_eq_zero.mp ((mul_eq_zero.mp hb_diff).resolve_right hα_ne)
      have ha : (c 0).val = (d 0).val := by linear_combination hcd' - α * hb
      funext i; fin_cases i
      · exact Subtype.ext ha
      · exact Subtype.ext hb
    · let bE : E := (x - σ x) / (α - σ α)
      have hb_mem : bE ∈ miquelianSubfield σ := by
        rw [mem_miquelianSubfield_iff]
        dsimp only [bE]
        rw [map_div₀, map_sub, map_sub, hσ.2 x, hσ.2 α, ← neg_sub x (σ x), ← neg_sub α (σ α),
          neg_div_neg_eq]
      let aE : E := x - bE * α
      have ha_mem : aE ∈ miquelianSubfield σ := by
        rw [mem_miquelianSubfield_iff]
        have hb_mul : bE * (α - σ α) = x - σ x := div_mul_cancel₀ _ hα_ne
        have hσb : σ bE = bE := hb_mem
        dsimp only [aE]
        rw [map_sub, map_mul, hσb]
        clear_value bE
        linear_combination hb_mul
      refine ⟨![⟨aE, ha_mem⟩, ⟨bE, hb_mem⟩], ?_⟩
      change aE + bE * α = x
      dsimp only [aE]
      ring
  have heq := (LinearEquiv.ofBijective φ hbij).finrank_eq
  simpa [Module.finrank_fin_fun] using heq.symm

/-- For any quadratic involution $\sigma$ of a field $E$, $E$ is finite-dimensional over
`CircleGeometry.miquelianSubfield`. -/
theorem IsQuadraticInvolution.finiteDimensional {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ) :
    FiniteDimensional (miquelianSubfield σ) E :=
  Module.finite_of_finrank_eq_succ hσ.finrank_eq_two

/-- Canonical algebra automorphism of $E$ over `CircleGeometry.miquelianSubfield` induced by
$\sigma$. -/
def miquelianAlgEquiv (σ : E ≃+* E) : E ≃ₐ[miquelianSubfield σ] E :=
  AlgEquiv.ofCommutes σ fun x ↦ x.property

@[simp, grind =] lemma miquelianAlgEquiv_apply (σ : E ≃+* E) (x : E) :
    miquelianAlgEquiv σ x = σ x := rfl

/-- Over any quadratic extension $E / F$ with a nontrivial $F$-automorphism $\sigma$, its
underlying ring automorphism is a `CircleGeometry.IsQuadraticInvolution`. -/
theorem IsQuadraticInvolution.of_algEquiv {F : Type*} [Field F] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    IsQuadraticInvolution σ.toRingEquiv := by
  have _ : Algebra.IsQuadraticExtension F E := ⟨hdeg⟩
  refine ⟨fun h ↦ hσ (AlgEquiv.ext fun x ↦ congrArg (· x) h), fun x ↦ ?_⟩
  have hmul : σ * σ = 1 := Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ
  exact congrArg (· x) hmul

/-- Canonical ring equivalence between $F$ and `CircleGeometry.miquelianSubfield` for a
nontrivial $F$-automorphism of a quadratic extension $E / F$. -/
noncomputable def miquelianSubfieldRingEquiv {F : Type*} [Field F] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    F ≃+* miquelianSubfield σ.toRingEquiv := by
  have _ : Algebra.IsQuadraticExtension F E := ⟨hdeg⟩
  let r : F →+* miquelianSubfield σ.toRingEquiv :=
    { toFun := fun a ↦ ⟨algebraMap F E a, by simp⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  exact RingEquiv.ofBijective r ⟨fun _ _ h ↦ (algebraMap F E).injective (congrArg Subtype.val h),
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨a, ha⟩ := (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self
        F E hσ).mpr hx
      exact ⟨a, Subtype.ext ha⟩⟩

@[simp, grind =] lemma coe_miquelianSubfieldRingEquiv_apply {F : Type*} [Field F] [Algebra F E]
    (hdeg : Module.finrank F E = 2) {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (a : F) :
    (miquelianSubfieldRingEquiv hdeg hσ a : E) = algebraMap F E a := rfl

section FiniteFieldInvolution

variable [Finite E]

/-- Over a finite field $E$ of prime characteristic $p$, every ring automorphism commutes with
every other ring automorphism (since $\mathrm{Aut}(E) \cong \mathrm{Gal}(E / \mathbb{F}_p)$ is
cyclic). -/
theorem ringEquiv_comm (σ τ : E ≃+* E) (x : E) : τ (σ x) = σ (τ x) := by
  let p := ringChar E
  have hp : p.Prime := CharP.char_is_prime E p
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  let σa : E ≃ₐ[ZMod p] E := AlgEquiv.ofCommutes σ fun z ↦ by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast, map_natCast]
  let τa : E ≃ₐ[ZMod p] E := AlgEquiv.ofCommutes τ fun z ↦ by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast, map_natCast]
  obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := E ≃ₐ[ZMod p] E)
  obtain ⟨m, hm⟩ := hg σa
  obtain ⟨n, hn⟩ := hg τa
  have hcomm : τa * σa = σa * τa := by rw [← hm, ← hn, zpow_mul_comm]
  exact DFunLike.congr_fun hcomm x

/-- Over a finite field $E$, any quadratic involution $\sigma$ acts as the $q$-power Frobenius
$x \mapsto x^q$ for $q = |\mathrm{Fix}(\sigma)|$. -/
theorem IsQuadraticInvolution.sigma_eq_pow_natCard {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ)
    (x : E) : σ x = x ^ Nat.card (miquelianSubfield σ) := by
  have _ : Finite (miquelianSubfield σ) := Subtype.finite
  have _ : Fintype (miquelianSubfield σ) := Fintype.ofFinite _
  have _ : Algebra.IsQuadraticExtension (miquelianSubfield σ) E := ⟨hσ.finrank_eq_two⟩
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (miquelianSubfield σ) E
  have hord : orderOf frob = 2 := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hσ.finrank_eq_two]
  have hfrob_ne : frob ≠ 1 := fun h ↦ by
    have : orderOf frob = 1 := h ▸ orderOf_one
    omega
  have hσ_ne : miquelianAlgEquiv σ ≠ 1 := fun h ↦ hσ.1 (RingEquiv.ext fun y ↦ congrArg (· y) h)
  have hEq : miquelianAlgEquiv σ = frob :=
    (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq (miquelianSubfield σ) E hfrob_ne
      (miquelianAlgEquiv σ)).resolve_left hσ_ne
  have hx : σ x = x ^ Fintype.card (miquelianSubfield σ) := congrArg (· x) hEq
  rw [Nat.card_eq_fintype_card (α := miquelianSubfield σ)]
  exact hx

/-- Over a finite field $E$ with quadratic involution $\sigma$, $|E| = |\mathrm{Fix}(\sigma)|^2$. -/
theorem IsQuadraticInvolution.natCard_eq_sq {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ) :
    Nat.card E = Nat.card (miquelianSubfield σ) ^ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := miquelianSubfield σ) (V := E), hσ.finrank_eq_two]

/-- Over a finite field $E$ with quadratic involution $\sigma$, $|\mathrm{Fix}(\sigma)| \ge 2$. -/
theorem IsQuadraticInvolution.two_le_natCard_miquelianSubfield {σ : E ≃+* E}
    (_hσ : IsQuadraticInvolution σ) : 2 ≤ Nat.card (miquelianSubfield σ) := by
  have _ : Finite (miquelianSubfield σ) := Subtype.finite
  exact Finite.one_lt_card

end FiniteFieldInvolution

end SubfieldAndInvolution

/-- Canonical $q$-power Frobenius automorphism $x \mapsto x^{|F|}$ of a finite field extension
$E / F$. -/
noncomputable def qFrobenius (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E] :
    E ≃ₐ[F] E :=
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  FiniteField.frobeniusAlgEquivOfAlgebraic F E

lemma qFrobenius_apply {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] (x : E) :
    qFrobenius F E x = x ^ Nat.card F := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  simp [qFrobenius, Nat.card_eq_fintype_card]

/-- Over a finite quadratic extension $E / F$, `CircleGeometry.qFrobenius` is a quadratic
involution. -/
theorem isQuadraticInvolution_qFrobenius {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] (hdeg : Module.finrank F E = 2) :
    IsQuadraticInvolution (qFrobenius F E).toRingEquiv := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hord : orderOf (qFrobenius F E) = 2 := by
    simpa [qFrobenius, hdeg] using FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E
  exact IsQuadraticInvolution.of_algEquiv hdeg fun h ↦ by
    have : orderOf (qFrobenius F E) = 1 := h ▸ orderOf_one
    omega

/-! ### 2. Projective Linear and Semilinear Action on `OnePoint E` -/

section OnePointAction

variable {E : Type*} [Field E]

variable (E) in
/-- Action of $\mathrm{PGL}(2, E)$ on `OnePoint E` transported across
`OnePoint.equivProjectivization`. -/
noncomputable def pglToPermHom : PGL(2, E) →* Equiv.Perm (OnePoint E) := by
  classical
  let e := OnePoint.equivProjectivization E
  exact
    { toFun := fun g ↦ (e.trans (MulAction.toPerm g)).trans e.symm
      map_one' := by ext z; simp
      map_mul' := fun g₁ g₂ ↦ by ext z; simp [mul_smul] }

lemma pglToPermHom_injective : Function.Injective (pglToPermHom E) := by
  intro g₁ g₂ h
  apply pgl_toPermHom_injective
  ext p
  classical
  let e := OnePoint.equivProjectivization E
  have hp := congrArg (fun σ : Equiv.Perm (OnePoint E) ↦ e (σ (e.symm p))) h
  simpa [pglToPermHom, e] using hp

lemma equivProjectivization_pglPerm [DecidableEq E] (g : PGL(2, E)) (z : OnePoint E) :
    OnePoint.equivProjectivization E (pglToPermHom E g z) =
      g • OnePoint.equivProjectivization E z := by
  classical
  have hdec : ‹DecidableEq E› = Classical.decEq E := Subsingleton.elim _ _
  subst hdec
  simp [pglToPermHom]

lemma pglPerm_eq_symm_smul_equivProjectivization [DecidableEq E] (g : PGL(2, E)) (z : OnePoint E) :
    pglToPermHom E g z =
      (OnePoint.equivProjectivization E).symm (g • OnePoint.equivProjectivization E z) := by
  rw [← equivProjectivization_pglPerm, Equiv.symm_apply_apply]

lemma pglToPermHom_mk_eq_smul [DecidableEq E] (A : GL (Fin 2) E) (z : OnePoint E) :
    pglToPermHom E (Matrix.ProjGenLinGroup.mk A) z = A • z := by
  classical
  have hdec : ‹DecidableEq E› = Classical.decEq E := Subsingleton.elim _ _
  subst hdec
  rw [pglPerm_eq_symm_smul_equivProjectivization, Equiv.symm_apply_eq]
  exact (OnePoint.equivProjectivization_smul z).symm

lemma pglToPermHom_mk_infty [DecidableEq E] (A : GL (Fin 2) E) :
    pglToPermHom E (Matrix.ProjGenLinGroup.mk A) ∞ = if A 1 0 = 0 then ∞ else ↑(A 0 0 / A 1 0) := by
  rw [pglToPermHom_mk_eq_smul, OnePoint.smul_infty_eq_ite]

lemma pglToPermHom_mk_coe [DecidableEq E] (A : GL (Fin 2) E) (x : E) :
    pglToPermHom E (Matrix.ProjGenLinGroup.mk A) x =
      if A 1 0 * x + A 1 1 = 0 then ∞ else ↑((A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)) := by
  rw [pglToPermHom_mk_eq_smul, OnePoint.smul_some_eq_ite]

/-- Sharp $3$-transitivity of $\mathrm{PGL}(2, E)$ on `OnePoint E`. -/
theorem existsUnique_pgl_onePoint_three {a₁ a₂ a₃ b₁ b₂ b₃ : OnePoint E}
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃) :
    ∃! g : PGL(2, E), pglToPermHom E g a₁ = b₁ ∧ pglToPermHom E g a₂ = b₂ ∧
      pglToPermHom E g a₃ = b₃ := by
  classical
  let e := OnePoint.equivProjectivization E
  simpa [pglToPermHom, e, Equiv.symm_apply_eq] using
    existsUnique_pgl_smul_three (e.injective.ne ha₁₂) (e.injective.ne ha₁₃) (e.injective.ne ha₂₃)
      (e.injective.ne hb₁₂) (e.injective.ne hb₁₃) (e.injective.ne hb₂₃)

/-- Transitivity of $\mathrm{PGL}(2, E)$ on `OnePoint E`. -/
theorem exists_pgl_onePoint_eq (a b : OnePoint E) :
    ∃ g : PGL(2, E), pglToPermHom E g a = b := by
  classical
  let e := OnePoint.equivProjectivization E
  obtain ⟨g, hg⟩ := exists_pgl_smul_eq (e a) (e b)
  exact ⟨g, by rw [pglPerm_eq_symm_smul_equivProjectivization, hg, Equiv.symm_apply_apply]⟩

/-- Affine element $z \mapsto a z + b$ inside $\mathrm{PGL}(2, E)$ for $a \in E^\times$ and
$b \in E$. -/
noncomputable def affPGL (a : Eˣ) (b : E) : PGL(2, E) :=
  Matrix.ProjGenLinGroup.mk <| Matrix.GeneralLinearGroup.mk''
    (Matrix.of fun | 0, 0 => a.val | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1)
    (by simp [Matrix.det_fin_two])

@[simp, grind =] lemma affPGL_smul_infty (a : Eˣ) (b : E) :
    pglToPermHom E (affPGL a b) ∞ = ∞ := by
  classical
  rw [affPGL, pglToPermHom_mk_infty]; simp

@[simp, grind =] lemma affPGL_smul_coe (a : Eˣ) (b x : E) :
    pglToPermHom E (affPGL a b) x = ↑(a.val * x + b) := by
  classical
  rw [affPGL, pglToPermHom_mk_coe]; simp

lemma affPGL_mul (a₁ a₂ : Eˣ) (b₁ b₂ : E) :
    affPGL a₁ b₁ * affPGL a₂ b₂ = affPGL (a₁ * a₂) (a₁.val * b₂ + b₁) := by
  apply pglToPermHom_injective
  ext z; cases z with
  | infty => simp [map_mul]
  | coe x => simp [map_mul]; ring

/-- An element of $\mathrm{PGL}(2, E)$ fixes $\infty$ iff it equals `CircleGeometry.affPGL a b` for
some $a \in E^\times, b \in E$. -/
theorem pgl_fix_infty_iff_exists_affPGL {g : PGL(2, E)} :
    pglToPermHom E g ∞ = ∞ ↔ ∃ (a : Eˣ) (b : E), g = affPGL a b := by
  classical
  refine ⟨fun hg ↦ ?_, ?_⟩
  · induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    rw [pglToPermHom_mk_infty] at hg
    have h10 : A 1 0 = 0 := by_contra fun h ↦ by simp [h] at hg
    have hdet : A 0 0 * A 1 1 ≠ 0 := by
      have := A.det_ne_zero
      rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this
      exact this
    have ha0 : A 0 0 ≠ 0 := left_ne_zero_of_mul hdet
    have hd0 : A 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    let a : Eˣ := Units.mk0 (A 0 0 / A 1 1) (div_ne_zero ha0 hd0)
    let d : Eˣ := Units.mk0 (A 1 1) hd0
    refine ⟨a, A 0 1 / A 1 1, ?_⟩
    rw [affPGL, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨d⁻¹, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
      Fin.sum_univ_two]
    have hrhs : ((Matrix.GeneralLinearGroup.mk''
        (Matrix.of fun | 0, 0 => a.val | 0, 1 => A 0 1 / A 1 1 | 1, 0 => 0 | 1, 1 => 1)
        (by simp [Matrix.det_fin_two]) : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) i j =
        (Matrix.of fun | 0, 0 => a.val | 0, 1 => A 0 1 / A 1 1 | 1, 0 => 0 | 1, 1 => 1) i j := rfl
    rw [hrhs]
    fin_cases i <;> fin_cases j <;>
      simp [a, d, div_eq_mul_inv, mul_inv_cancel₀ hd0, h10]
  · rintro ⟨a, b, rfl⟩; exact affPGL_smul_infty a b

/-- Extension of a ring automorphism $\tau : E \simeq+* E$ to a permutation of `OnePoint E` fixing
$\infty$. -/
def onePointRingEquiv (τ : E ≃+* E) : Equiv.Perm (OnePoint E) where
  toFun := OnePoint.map τ
  invFun := OnePoint.map τ.symm
  left_inv z := by cases z <;> simp
  right_inv z := by cases z <;> simp

lemma onePointRingEquiv_def (τ : E ≃+* E) (z : OnePoint E) :
    onePointRingEquiv τ z = OnePoint.map τ z := rfl

@[simp, grind =] lemma onePointRingEquiv_infty (τ : E ≃+* E) :
    onePointRingEquiv τ ∞ = ∞ := rfl

@[simp, grind =] lemma onePointRingEquiv_coe (τ : E ≃+* E) (x : E) :
    onePointRingEquiv τ x = ↑(τ x) := rfl

/-- Bundled homomorphism `(E ≃+* E) →* Equiv.Perm (OnePoint E)` sending $\tau$ to
`CircleGeometry.onePointRingEquiv`. -/
def onePointRingEquivHom : (E ≃+* E) →* Equiv.Perm (OnePoint E) where
  toFun := onePointRingEquiv
  map_one' := by ext z; cases z <;> rfl
  map_mul' τ₁ τ₂ := by ext z; cases z <;> rfl

/-- `CircleGeometry.onePointRingEquiv` conjugates the $\mathrm{PGL}(2, E)$ action on `OnePoint E`
by entrywise application of $\tau$. -/
theorem onePointRingEquiv_pglPerm (τ : E ≃+* E) (g : PGL(2, E)) (z : OnePoint E) :
    onePointRingEquiv τ (pglToPermHom E g z) =
      pglToPermHom E (Matrix.ProjGenLinGroup.map τ.toRingHom g) (onePointRingEquiv τ z) := by
  classical
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [pglToPermHom_mk_eq_smul, Matrix.ProjGenLinGroup.map_mk, pglToPermHom_mk_eq_smul]
  exact OnePoint.map_smul τ.toRingHom A z

variable (E) in
/-- Action of ring automorphisms $\tau : E \simeq+* E$ on $\mathrm{PGL}(2, E)$ by entrywise
application. -/
def mapPGLMulAut : (E ≃+* E) →* MulAut PGL(2, E) where
  toFun τ :=
    { toFun := Matrix.ProjGenLinGroup.map τ.toRingHom
      invFun := Matrix.ProjGenLinGroup.map τ.symm.toRingHom
      left_inv g := by
        have hcomp : τ.symm.toRingHom.comp τ.toRingHom = RingHom.id E := by ext; simp
        rw [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp, hcomp]
        exact DFunLike.congr_fun Matrix.ProjGenLinGroup.map_id g
      right_inv g := by
        have hcomp : τ.toRingHom.comp τ.symm.toRingHom = RingHom.id E := by ext; simp
        rw [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp, hcomp]
        exact DFunLike.congr_fun Matrix.ProjGenLinGroup.map_id g
      map_mul' := fun g₁ g₂ ↦ map_mul (Matrix.ProjGenLinGroup.map τ.toRingHom) g₁ g₂ }
  map_one' := by
    ext g
    exact DFunLike.congr_fun Matrix.ProjGenLinGroup.map_id g
  map_mul' τ₁ τ₂ := by
    ext g
    exact DFunLike.congr_fun
      (Matrix.ProjGenLinGroup.map_comp τ₂.toRingHom τ₁.toRingHom) g

@[simp, grind =] lemma mapPGLMulAut_apply (τ : E ≃+* E) (g : PGL(2, E)) :
    mapPGLMulAut E τ g = Matrix.ProjGenLinGroup.map τ.toRingHom g := rfl

end OnePointAction

/-! ### 3. The Miquelian Möbius Plane $M(E, F)$ and Stabilizer Identification -/

section MiquelianMobiusPlane

variable {E : Type*} [Field E]

/-- The base circle $\mathbb{P}^1(F) = \{\infty\} \cup F \subseteq \mathrm{OnePoint}\,E$ of a
ring automorphism $\sigma : E \simeq+* E$. -/
def miquelianBaseCircle (σ : E ≃+* E) : Set (OnePoint E) :=
  { z | OnePoint.map σ z = z }

lemma miquelianBaseCircle_def (σ : E ≃+* E) :
    miquelianBaseCircle σ = { z | OnePoint.map σ z = z } := rfl

@[simp, grind =] lemma mem_miquelianBaseCircle_iff {σ : E ≃+* E} {z : OnePoint E} :
    z ∈ miquelianBaseCircle σ ↔ OnePoint.map σ z = z := Iff.rfl

lemma infty_mem_miquelianBaseCircle (σ : E ≃+* E) :
    ∞ ∈ miquelianBaseCircle σ := rfl

lemma coe_mem_miquelianBaseCircle_iff {σ : E ≃+* E} {x : E} :
    (x : OnePoint E) ∈ miquelianBaseCircle σ ↔ x ∈ miquelianSubfield σ := by
  simp [miquelianBaseCircle]

/-- Canonical bijection between `OnePoint (miquelianSubfield σ)` and
`CircleGeometry.miquelianBaseCircle`. -/
def onePointSubfieldEquivBaseCircle (σ : E ≃+* E) :
    OnePoint (miquelianSubfield σ) ≃ miquelianBaseCircle σ where
  toFun z := ⟨OnePoint.map (miquelianSubfield σ).subtype z, by
    cases z with
    | infty => rfl
    | coe x => exact OnePoint.coe_eq_coe.mpr x.property⟩
  invFun z := match z with
    | ⟨∞, _⟩ => ∞
    | ⟨(x : E), hx⟩ => ↑(⟨x, coe_mem_miquelianBaseCircle_iff.mp hx⟩ : miquelianSubfield σ)
  left_inv z := by cases z <;> rfl
  right_inv z := by rcases z with ⟨_ | _, _⟩ <;> rfl

/-- Predicate characterizing subsets of `OnePoint E` that are $\mathrm{PGL}(2, E)$-translates of
$\mathbb{P}^1(F)$. -/
def IsMiquelianCircle (σ : E ≃+* E) (s : Set (OnePoint E)) : Prop :=
  ∃ g : PGL(2, E), s = pglToPermHom E g '' miquelianBaseCircle σ

lemma isMiquelianCircle_def (σ : E ≃+* E) (s : Set (OnePoint E)) :
    IsMiquelianCircle σ s = ∃ g : PGL(2, E), s = pglToPermHom E g '' miquelianBaseCircle σ := rfl

/-- Characterization of `CircleGeometry.IsMiquelianCircle` as the $\mathrm{PGL}(2, E)$-orbit of
`CircleGeometry.miquelianBaseCircle`. -/
@[grind =] lemma isMiquelianCircle_iff {σ : E ≃+* E} {s : Set (OnePoint E)} :
    IsMiquelianCircle σ s ↔ ∃ g : PGL(2, E), s = pglToPermHom E g '' miquelianBaseCircle σ :=
  Iff.rfl

/-- Carrier type of circles of the Miquelian plane associated to $\sigma : E \simeq+* E$. -/
abbrev MiquelianCircle (σ : E ≃+* E) : Type _ :=
  { s : Set (OnePoint E) // IsMiquelianCircle σ s }

/-- The circle $g \cdot \mathbb{P}^1(F)$ in `CircleGeometry.MiquelianCircle`. -/
noncomputable def mkMiquelianCircle (σ : E ≃+* E) (g : PGL(2, E)) : MiquelianCircle σ :=
  ⟨pglToPermHom E g '' miquelianBaseCircle σ, g, rfl⟩

/-- The base circle $\mathbb{P}^1(F)$ as an element of `CircleGeometry.MiquelianCircle`. -/
noncomputable def miquelianBaseCircleObj (σ : E ≃+* E) : MiquelianCircle σ :=
  mkMiquelianCircle σ 1

@[simp, grind =] lemma coe_miquelianBaseCircleObj (σ : E ≃+* E) :
    (miquelianBaseCircleObj σ).val = miquelianBaseCircle σ := by
  simp [miquelianBaseCircleObj, mkMiquelianCircle]

/-- Canonical injective embedding $\mathrm{PGL}(2, \mathrm{Fix}(\sigma)) \hookrightarrow
\mathrm{PGL}(2, E)$. -/
def pglSubfieldHom (σ : E ≃+* E) : PGL(2, miquelianSubfield σ) →* PGL(2, E) :=
  Matrix.ProjGenLinGroup.map (miquelianSubfield σ).subtype

theorem pglSubfieldHom_injective (σ : E ≃+* E) : Function.Injective (pglSubfieldHom σ) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  induction k using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [pglSubfieldHom, Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one,
    Subgroup.mem_center_iff] at hk
  let S : GL (Fin 2) E := Matrix.GeneralLinearGroup.mk''
    (Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0)
    (by simp [Matrix.det_fin_two])
  let T : GL (Fin 2) E := Matrix.GeneralLinearGroup.mk''
    (Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1)
    (by simp [Matrix.det_fin_two])
  have hS := congrArg (fun M : GL (Fin 2) E ↦ M 0 0) (hk S)
  have hT := congrArg (fun M : GL (Fin 2) E ↦ M 0 0) (hk T)
  have hSval : (S : Matrix (Fin 2) (Fin 2) E) =
      Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := rfl
  have hTval : (T : Matrix (Fin 2) (Fin 2) E) =
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := rfl
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply,
    Subfield.coe_subtype, hSval, hTval, Matrix.of_apply] at hS hT
  have h01 : (A 0 1 : E) = (A 1 0 : E) := by linear_combination -hS
  have h10 : (A 1 0 : E) = 0 := by linear_combination hT
  have hS10 := congrArg (fun M : GL (Fin 2) E ↦ M 1 0) (hk S)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply,
    Subfield.coe_subtype, hSval, Matrix.of_apply] at hS10
  have h00_11 : (A 1 1 : E) = (A 0 0 : E) := by linear_combination -hS10
  have ha0 : A 0 0 ≠ 0 := by
    intro h0
    have hd := A.det_ne_zero
    have h0' : (A 0 0 : E) = 0 := congrArg Subtype.val h0
    have h1' : (A 1 1 : E) = 0 := h00_11.trans h0'
    have hdet0 : (A 0 0 : E) * (A 1 1 : E) - (A 0 1 : E) * (A 1 0 : E) = 0 := by
      rw [h0', h1', h10]; ring
    exact hd (Subtype.ext (by rw [Matrix.det_fin_two]; exact hdet0))
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Subgroup.mem_center_iff]
  intro G
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have ha01 : (A 0 1 : E) = 0 := h01.trans h10
  fin_cases i <;> fin_cases j <;> simp [h00_11, h10, ha01] <;> ring

lemma pglSubfieldHom_affPGL (σ : E ≃+* E) (a : (miquelianSubfield σ)ˣ) (b : miquelianSubfield σ) :
    pglSubfieldHom σ (affPGL a b) =
      affPGL (Units.map (miquelianSubfield σ).subtype.toMonoidHom a) b.val := by
  rw [affPGL, affPGL, pglSubfieldHom, Matrix.ProjGenLinGroup.map_mk]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma pglSubfieldHom_smul_coe (σ : E ≃+* E) (k : PGL(2, miquelianSubfield σ))
    (z : OnePoint (miquelianSubfield σ)) :
    pglToPermHom E (pglSubfieldHom σ k) (OnePoint.map (miquelianSubfield σ).subtype z) =
      OnePoint.map (miquelianSubfield σ).subtype (pglToPermHom (miquelianSubfield σ) k z) := by
  classical
  induction k using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [pglSubfieldHom, Matrix.ProjGenLinGroup.map_mk, pglToPermHom_mk_eq_smul,
    pglToPermHom_mk_eq_smul]
  exact (OnePoint.map_smul (miquelianSubfield σ).subtype A z).symm

lemma pglSubfieldHom_smul_comm_map (σ : E ≃+* E) (k : PGL(2, miquelianSubfield σ))
    (z : OnePoint E) :
    onePointRingEquiv σ (pglToPermHom E (pglSubfieldHom σ k) z) =
      pglToPermHom E (pglSubfieldHom σ k) (onePointRingEquiv σ z) := by
  rw [onePointRingEquiv_pglPerm]
  congr 2
  induction k using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [pglSubfieldHom, Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk]
  congr 1; ext i j
  exact (A i j).property

lemma pglSubfieldHom_image_baseCircle (σ : E ≃+* E) (k : PGL(2, miquelianSubfield σ)) :
    pglToPermHom E (pglSubfieldHom σ k) '' miquelianBaseCircle σ = miquelianBaseCircle σ := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_miquelianBaseCircle_iff] at hw ⊢
    change onePointRingEquiv σ (pglToPermHom E (pglSubfieldHom σ k) w) = _
    rw [pglSubfieldHom_smul_comm_map, onePointRingEquiv_def, hw]
  · refine ⟨pglToPermHom E (pglSubfieldHom σ k⁻¹) z, ?_, ?_⟩
    · rw [mem_miquelianBaseCircle_iff] at hz ⊢
      change onePointRingEquiv σ (pglToPermHom E (pglSubfieldHom σ k⁻¹) z) = _
      rw [pglSubfieldHom_smul_comm_map, onePointRingEquiv_def, hz]
    · rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
        Equiv.Perm.one_apply]

/-- The setwise stabilizer of `CircleGeometry.miquelianBaseCircle` in $\mathrm{PGL}(2, E)$ is
precisely the range of `CircleGeometry.pglSubfieldHom`. -/
theorem pgl_smul_image_miquelianBaseCircle_eq_iff (σ : E ≃+* E) (g : PGL(2, E)) :
    pglToPermHom E g '' miquelianBaseCircle σ = miquelianBaseCircle σ ↔
      g ∈ (pglSubfieldHom σ).range := by
  refine ⟨fun hg ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ pglSubfieldHom_image_baseCircle σ k⟩
  have hin : ∀ z ∈ miquelianBaseCircle σ, pglToPermHom E g z ∈ miquelianBaseCircle σ :=
    fun z hz ↦ hg ▸ ⟨z, hz, rfl⟩
  let c₁ : miquelianBaseCircle σ := ⟨pglToPermHom E g ∞, hin ∞ (infty_mem_miquelianBaseCircle σ)⟩
  let c₂ : miquelianBaseCircle σ :=
    ⟨pglToPermHom E g ((0 : E) : OnePoint E), hin ((0 : E) : OnePoint E) (by simp)⟩
  let c₃ : miquelianBaseCircle σ :=
    ⟨pglToPermHom E g ((1 : E) : OnePoint E), hin ((1 : E) : OnePoint E) (by simp)⟩
  let b₁ := (onePointSubfieldEquivBaseCircle σ).symm c₁
  let b₂ := (onePointSubfieldEquivBaseCircle σ).symm c₂
  let b₃ := (onePointSubfieldEquivBaseCircle σ).symm c₃
  have h12 : (∞ : OnePoint (miquelianSubfield σ)) ≠
      ((0 : miquelianSubfield σ) : OnePoint (miquelianSubfield σ)) := by simp
  have h13 : (∞ : OnePoint (miquelianSubfield σ)) ≠
      ((1 : miquelianSubfield σ) : OnePoint (miquelianSubfield σ)) := by simp
  have h23 : ((0 : miquelianSubfield σ) : OnePoint (miquelianSubfield σ)) ≠
      ((1 : miquelianSubfield σ) : OnePoint (miquelianSubfield σ)) := by simp
  have hb_inj : ∀ {x y : OnePoint E} {u v : OnePoint (miquelianSubfield σ)},
      x ≠ y → (onePointSubfieldEquivBaseCircle σ u : OnePoint E) = x →
        (onePointSubfieldEquivBaseCircle σ v : OnePoint E) = y → u ≠ v :=
    fun hxy hu hv he ↦ hxy (by rw [← hu, ← hv, he])
  have hg12 : pglToPermHom E g ∞ ≠ pglToPermHom E g ((0 : E) : OnePoint E) :=
    (pglToPermHom E g).injective.ne (by simp)
  have hg13 : pglToPermHom E g ∞ ≠ pglToPermHom E g ((1 : E) : OnePoint E) :=
    (pglToPermHom E g).injective.ne (by simp)
  have hg23 : pglToPermHom E g ((0 : E) : OnePoint E) ≠ pglToPermHom E g ((1 : E) : OnePoint E) :=
    (pglToPermHom E g).injective.ne (by simp)
  have hb12 := hb_inj hg12
    (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₁))
    (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₂))
  have hb13 := hb_inj hg13
    (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₁))
    (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₃))
  have hb23 := hb_inj hg23
    (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₂))
    (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₃))
  obtain ⟨k, ⟨hk1, hk2, hk3⟩, -⟩ := existsUnique_pgl_onePoint_three h12 h13 h23 hb12 hb13 hb23
  refine ⟨k, ?_⟩
  have e1 : pglToPermHom E (pglSubfieldHom σ k) ∞ = pglToPermHom E g ∞ := by
    rw [← OnePoint.map_infty (miquelianSubfield σ).subtype, pglSubfieldHom_smul_coe, hk1]
    exact congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₁)
  have e2 : pglToPermHom E (pglSubfieldHom σ k) ((0 : E) : OnePoint E) =
      pglToPermHom E g ((0 : E) : OnePoint E) := by
    change pglToPermHom E (pglSubfieldHom σ k)
        (OnePoint.map (miquelianSubfield σ).subtype (0 : miquelianSubfield σ)) = _
    rw [pglSubfieldHom_smul_coe, hk2]
    exact congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₂)
  have e3 : pglToPermHom E (pglSubfieldHom σ k) ((1 : E) : OnePoint E) =
      pglToPermHom E g ((1 : E) : OnePoint E) := by
    change pglToPermHom E (pglSubfieldHom σ k)
        (OnePoint.map (miquelianSubfield σ).subtype (1 : miquelianSubfield σ)) = _
    rw [pglSubfieldHom_smul_coe, hk3]
    exact congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply c₃)
  exact (existsUnique_pgl_onePoint_three (a₁ := ∞) (a₂ := ((0 : E) : OnePoint E))
    (a₃ := ((1 : E) : OnePoint E)) (by simp) (by simp) (by simp)
    hg12 hg13 hg23).unique ⟨e1, e2, e3⟩ ⟨rfl, rfl, rfl⟩

lemma mkMiquelianCircle_eq_iff (σ : E ≃+* E) {g₁ g₂ : PGL(2, E)} :
    mkMiquelianCircle σ g₁ = mkMiquelianCircle σ g₂ ↔ g₂⁻¹ * g₁ ∈ (pglSubfieldHom σ).range := by
  rw [Subtype.ext_iff, ← pgl_smul_image_miquelianBaseCircle_eq_iff]
  change pglToPermHom E g₁ '' miquelianBaseCircle σ =
    pglToPermHom E g₂ '' miquelianBaseCircle σ ↔
    pglToPermHom E (g₂⁻¹ * g₁) '' miquelianBaseCircle σ = miquelianBaseCircle σ
  constructor
  · intro h
    rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp, h, ← Set.image_comp,
      ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one]
    simp
  · intro h
    calc pglToPermHom E g₁ '' miquelianBaseCircle σ
      _ = pglToPermHom E (g₂ * (g₂⁻¹ * g₁)) '' miquelianBaseCircle σ := by
          congr 2; group
      _ = pglToPermHom E g₂ '' (pglToPermHom E (g₂⁻¹ * g₁) '' miquelianBaseCircle σ) := by
          rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp]
      _ = pglToPermHom E g₂ '' miquelianBaseCircle σ := by rw [h]

/-- Canonical bijection between `CircleGeometry.MiquelianCircle` and the left coset space
$\mathrm{PGL}(2, E) / \mathrm{PGL}(2, \mathrm{Fix}(\sigma))$. -/
noncomputable def miquelianCircleEquivQuotient (σ : E ≃+* E) :
    MiquelianCircle σ ≃ PGL(2, E) ⧸ (pglSubfieldHom σ).range :=
  Equiv.symm <| Equiv.ofBijective
    (Quotient.lift (mkMiquelianCircle σ) fun g₁ g₂ h ↦ by
      change QuotientGroup.leftRel (pglSubfieldHom σ).range g₁ g₂ at h
      rw [QuotientGroup.leftRel_apply] at h
      rw [mkMiquelianCircle_eq_iff]
      simpa using (pglSubfieldHom σ).range.inv_mem h)
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ g₁ =>
      induction q₂ using Quotient.inductionOn with | _ g₂ =>
      exact Quotient.sound' (by
        rw [QuotientGroup.leftRel_apply]
        simpa using (pglSubfieldHom σ).range.inv_mem ((mkMiquelianCircle_eq_iff σ).mp h)),
     fun ⟨_, g, rfl⟩ ↦ ⟨QuotientGroup.mk g, rfl⟩⟩

/-- Miquelian inversive (Möbius) plane incidence structure $\mathcal{M}(E, \sigma)$ on
`OnePoint E` and `CircleGeometry.MiquelianCircle`. -/
def miquelianPlane (σ : E ≃+* E) : CircleGeometry 0 (OnePoint E) (MiquelianCircle σ) where
  circleSet c := c.val
  parallelRel := Fin.elim0

lemma miquelianPlane_def (σ : E ≃+* E) :
    miquelianPlane σ = ⟨Subtype.val, Fin.elim0⟩ := rfl

@[simp, grind =] lemma mem_miquelianPlane_circleSet {σ : E ≃+* E} {p : OnePoint E}
    {c : MiquelianCircle σ} : p ∈ (miquelianPlane σ).circleSet c ↔ p ∈ c.val := Iff.rfl

private lemma miquelian_existsUnique_circle (σ : E ≃+* E) {p₁ p₂ p₃ : OnePoint E}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    ∃! c : MiquelianCircle σ, p₁ ∈ c.val ∧ p₂ ∈ c.val ∧ p₃ ∈ c.val := by
  obtain ⟨g, ⟨hg1, hg2, hg3⟩, -⟩ := existsUnique_pgl_onePoint_three
    (a₁ := ∞) (a₂ := ((0 : E) : OnePoint E)) (a₃ := ((1 : E) : OnePoint E))
    (by simp) (by simp) (by simp) h₁₂ h₁₃ h₂₃
  refine ⟨mkMiquelianCircle σ g,
    ⟨⟨∞, infty_mem_miquelianBaseCircle σ, hg1⟩,
     ⟨((0 : E) : OnePoint E), by simp, hg2⟩,
     ⟨((1 : E) : OnePoint E), by simp, hg3⟩⟩, ?_⟩
  rintro ⟨_, h, rfl⟩ ⟨⟨x₁, hx₁, hx₁p⟩, ⟨x₂, hx₂, hx₂p⟩, ⟨x₃, hx₃, hx₃p⟩⟩
  let y₁ := (onePointSubfieldEquivBaseCircle σ).symm ⟨x₁, hx₁⟩
  let y₂ := (onePointSubfieldEquivBaseCircle σ).symm ⟨x₂, hx₂⟩
  let y₃ := (onePointSubfieldEquivBaseCircle σ).symm ⟨x₃, hx₃⟩
  have hy_val (z : miquelianBaseCircle σ) :
      ((onePointSubfieldEquivBaseCircle σ).symm z : OnePoint (miquelianSubfield σ)).map
        (miquelianSubfield σ).subtype = z.val :=
    congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply z)
  have hy_ne : ∀ {a b : OnePoint E} {u v : OnePoint (miquelianSubfield σ)},
      a ≠ b → (onePointSubfieldEquivBaseCircle σ u : OnePoint E) = a →
        (onePointSubfieldEquivBaseCircle σ v : OnePoint E) = b → u ≠ v :=
    fun hab hu hv he ↦ hab (by rw [← hu, ← hv, he])
  have hx12 : x₁ ≠ x₂ := fun hxe ↦
    h₁₂ (hx₁p.symm.trans ((congrArg (pglToPermHom E h) hxe).trans hx₂p))
  have hx13 : x₁ ≠ x₃ := fun hxe ↦
    h₁₃ (hx₁p.symm.trans ((congrArg (pglToPermHom E h) hxe).trans hx₃p))
  have hx23 : x₂ ≠ x₃ := fun hxe ↦
    h₂₃ (hx₂p.symm.trans ((congrArg (pglToPermHom E h) hxe).trans hx₃p))
  have h12' : y₁ ≠ y₂ := hy_ne hx12 (hy_val ⟨x₁, hx₁⟩) (hy_val ⟨x₂, hx₂⟩)
  have h13' : y₁ ≠ y₃ := hy_ne hx13 (hy_val ⟨x₁, hx₁⟩) (hy_val ⟨x₃, hx₃⟩)
  have h23' : y₂ ≠ y₃ := hy_ne hx23 (hy_val ⟨x₂, hx₂⟩) (hy_val ⟨x₃, hx₃⟩)
  obtain ⟨k, ⟨hk1, hk2, hk3⟩, -⟩ := existsUnique_pgl_onePoint_three
    (a₁ := ∞) (a₂ := ((0 : miquelianSubfield σ) : OnePoint (miquelianSubfield σ)))
    (a₃ := ((1 : miquelianSubfield σ) : OnePoint (miquelianSubfield σ)))
    (by simp) (by simp) (by simp) h12' h13' h23'
  have hk_eq : h * pglSubfieldHom σ k = g := by
    refine (existsUnique_pgl_onePoint_three (a₁ := ∞) (a₂ := ((0 : E) : OnePoint E))
      (a₃ := ((1 : E) : OnePoint E)) (by simp) (by simp) (by simp)
      h₁₂ h₁₃ h₂₃).unique ⟨?_, ?_, ?_⟩ ⟨hg1, hg2, hg3⟩
    · rw [map_mul, Equiv.Perm.mul_apply]
      have h1 := (congrArg (OnePoint.map (miquelianSubfield σ).subtype) hk1).trans
        (hy_val ⟨x₁, hx₁⟩)
      rw [← pglSubfieldHom_smul_coe] at h1
      exact (congrArg (pglToPermHom E h) h1).trans hx₁p
    · rw [map_mul, Equiv.Perm.mul_apply]
      have h2 := (congrArg (OnePoint.map (miquelianSubfield σ).subtype) hk2).trans
        (hy_val ⟨x₂, hx₂⟩)
      rw [← pglSubfieldHom_smul_coe] at h2
      exact (congrArg (pglToPermHom E h) h2).trans hx₂p
    · rw [map_mul, Equiv.Perm.mul_apply]
      have h3 := (congrArg (OnePoint.map (miquelianSubfield σ).subtype) hk3).trans
        (hy_val ⟨x₃, hx₃⟩)
      rw [← pglSubfieldHom_smul_coe] at h3
      exact (congrArg (pglToPermHom E h) h3).trans hx₃p
  change mkMiquelianCircle σ h = mkMiquelianCircle σ g
  rw [mkMiquelianCircle_eq_iff, ← hk_eq]
  refine ⟨k⁻¹, ?_⟩
  simp only [map_inv]; group

private lemma mem_transPGL_image_baseCircle_iff (σ : E ≃+* E)
    {x₀ : E} (z : OnePoint E) :
    z ∈ pglToPermHom E (affPGL 1 x₀) '' miquelianBaseCircle σ ↔
      z = ∞ ∨ ∃ t : miquelianSubfield σ, (z = ↑(t.val + x₀)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    cases w with
    | infty => exact Or.inl (affPGL_smul_infty 1 x₀)
    | coe w =>
      rw [coe_mem_miquelianBaseCircle_iff] at hw
      exact Or.inr ⟨⟨w, hw⟩, by simp⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨∞, infty_mem_miquelianBaseCircle σ, affPGL_smul_infty 1 x₀⟩
    · exact ⟨(t.val : OnePoint E), coe_mem_miquelianBaseCircle_iff.mpr t.property, by simp⟩

private lemma miquelian_existsUnique_tangentCircle {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ)
    {c : MiquelianCircle σ} {p q : OnePoint E} (hpc : p ∈ c.val) (_hpq : p ≠ q)
    (hqc : q ∉ c.val) :
    ∃! c' : MiquelianCircle σ, p ∈ c'.val ∧ q ∈ c'.val ∧ c'.val ∩ c.val = {p} := by
  rcases c with ⟨_, g, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hpc
  obtain ⟨k, hk⟩ := exists_pgl_onePoint_eq (∞ : OnePoint (miquelianSubfield σ))
    ((onePointSubfieldEquivBaseCircle σ).symm ⟨w, hw⟩)
  let g₁ : PGL(2, E) := g * pglSubfieldHom σ k
  have hg₁_inf : pglToPermHom E g₁ ∞ = pglToPermHom E g w := by
    rw [map_mul, Equiv.Perm.mul_apply]
    congr 1
    have := congrArg (OnePoint.map (miquelianSubfield σ).subtype) hk
    rw [← pglSubfieldHom_smul_coe] at this
    exact this.trans (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply _))
  have hg₁_c : pglToPermHom E g₁ '' miquelianBaseCircle σ =
      pglToPermHom E g '' miquelianBaseCircle σ := by
    rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp, pglSubfieldHom_image_baseCircle]
  let q₀ : OnePoint E := pglToPermHom E g₁⁻¹ q
  have hq₀_not : q₀ ∉ miquelianBaseCircle σ := fun hmem ↦ hqc <| by
    change q ∈ pglToPermHom E g '' miquelianBaseCircle σ
    rw [← hg₁_c]
    refine ⟨q₀, hmem, ?_⟩
    dsimp only [q₀]
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  have hq₀_ne_inf : q₀ ≠ ∞ := fun h ↦ hq₀_not (h ▸ infty_mem_miquelianBaseCircle σ)
  obtain ⟨x₀, hx₀_eq⟩ := OnePoint.ne_infty_iff_exists.mp hq₀_ne_inf
  have hx₀ : x₀ ∉ miquelianSubfield σ := fun hx ↦ hq₀_not
    (hx₀_eq ▸ coe_mem_miquelianBaseCircle_iff.mpr hx)
  have _ : Algebra.IsQuadraticExtension (miquelianSubfield σ) E := ⟨hσ.finrank_eq_two⟩
  refine ⟨mkMiquelianCircle σ (g₁ * affPGL 1 x₀), ⟨?_, ?_, ?_⟩, fun c' ⟨hpc', hqc', hinter'⟩ ↦ ?_⟩
  · rw [← hg₁_inf]
    change pglToPermHom E g₁ ∞ ∈ pglToPermHom E (g₁ * affPGL 1 x₀) '' miquelianBaseCircle σ
    refine ⟨∞, infty_mem_miquelianBaseCircle σ, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, affPGL_smul_infty]
  · change q ∈ pglToPermHom E (g₁ * affPGL 1 x₀) '' miquelianBaseCircle σ
    rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp]
    refine ⟨q₀, (mem_transPGL_image_baseCircle_iff σ q₀).mpr (Or.inr ⟨0, by simp [hx₀_eq]⟩), ?_⟩
    dsimp only [q₀]
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  · change (pglToPermHom E (g₁ * affPGL 1 x₀) '' miquelianBaseCircle σ) ∩
      (pglToPermHom E g '' miquelianBaseCircle σ) = {pglToPermHom E g w}
    rw [← hg₁_c, ← hg₁_inf, map_mul, Equiv.Perm.coe_mul, Set.image_comp,
      ← Set.image_inter (pglToPermHom E g₁).injective]
    have hdisj : (pglToPermHom E (affPGL 1 x₀) '' miquelianBaseCircle σ) ∩
        miquelianBaseCircle σ = {∞} := by
      ext z; simp only [Set.mem_inter_iff, mem_transPGL_image_baseCircle_iff σ,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | ⟨t, rfl⟩, hz⟩
        · rfl
        · exfalso
          rw [coe_mem_miquelianBaseCircle_iff] at hz
          exact hx₀ (by simpa using (miquelianSubfield σ).sub_mem hz t.property)
      · rintro rfl; exact ⟨Or.inl rfl, infty_mem_miquelianBaseCircle σ⟩
    rw [hdisj, Set.image_singleton]
  · rcases c' with ⟨_, h, rfl⟩
    let h₀ := g₁⁻¹ * h
    have h_inf : ∞ ∈ pglToPermHom E h₀ '' miquelianBaseCircle σ := by
      refine ⟨(pglToPermHom E h).symm (pglToPermHom E g₁ ∞), ?_, ?_⟩
      · have hp' : pglToPermHom E g₁ ∞ ∈ pglToPermHom E h '' miquelianBaseCircle σ := by
          rwa [hg₁_inf]
        rcases hp' with ⟨u, hu, hu_eq⟩
        simpa [← hu_eq] using hu
      · simp [h₀, map_mul]
    rcases h_inf with ⟨u, hu, hu_eq⟩
    obtain ⟨k', hk'⟩ := exists_pgl_onePoint_eq (∞ : OnePoint (miquelianSubfield σ))
      ((onePointSubfieldEquivBaseCircle σ).symm ⟨u, hu⟩)
    let h₁ := h₀ * pglSubfieldHom σ k'
    have hh₁_inf : pglToPermHom E h₁ ∞ = ∞ := by
      rw [map_mul, Equiv.Perm.mul_apply]
      have := congrArg (OnePoint.map (miquelianSubfield σ).subtype) hk'
      rw [← pglSubfieldHom_smul_coe] at this
      have hu' : pglToPermHom E (pglSubfieldHom σ k') ∞ = u :=
        this.trans (congrArg Subtype.val ((onePointSubfieldEquivBaseCircle σ).apply_symm_apply _))
      rw [hu', hu_eq]
    obtain ⟨a, b, ha_eq⟩ := pgl_fix_infty_iff_exists_affPGL.mp hh₁_inf
    have hh₁_img : pglToPermHom E h₁ '' miquelianBaseCircle σ =
        pglToPermHom E h₀ '' miquelianBaseCircle σ := by
      rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp, pglSubfieldHom_image_baseCircle]
    have hq₀_mem : q₀ ∈ pglToPermHom E h₁ '' miquelianBaseCircle σ := by
      rw [hh₁_img]
      refine ⟨(pglToPermHom E h).symm q, ?_, ?_⟩
      · rcases hqc' with ⟨v, hv, hv_eq⟩; simpa [← hv_eq] using hv
      · simp [h₀, q₀, map_mul]
    rcases hq₀_mem with ⟨v₀, hv₀, hv₀_eq⟩
    cases v₀ with
    | infty =>
      rw [ha_eq, affPGL_smul_infty] at hv₀_eq
      exact (hq₀_ne_inf hv₀_eq.symm).elim
    | coe v₀ =>
      rw [coe_mem_miquelianBaseCircle_iff] at hv₀
      have hxb : x₀ = a.val * v₀ + b := by
        rw [ha_eq, affPGL_smul_coe, ← hx₀_eq] at hv₀_eq
        exact (OnePoint.coe_eq_coe.mp hv₀_eq).symm
      have hx₀_range : x₀ ∉ Set.range (algebraMap (miquelianSubfield σ) E) := by
        rintro ⟨y, hy⟩
        change y.val = x₀ at hy
        exact hx₀ (hy ▸ y.property)
      obtain ⟨β, α, ha_decomp⟩ :=
        Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul
          (miquelianSubfield σ) E hx₀_range a.val
      have hβ0 : β = 0 := by
        by_contra hβ
        let t : E := -(β.val)⁻¹
        have ht : t ∈ miquelianSubfield σ :=
          (miquelianSubfield σ).neg_mem ((miquelianSubfield σ).inv_mem β.property)
        let y : E := a.val * (t + v₀) + b
        have hy_img : (y : OnePoint E) ∈ pglToPermHom E h₁ '' miquelianBaseCircle σ := by
          refine ⟨↑(t + v₀), coe_mem_miquelianBaseCircle_iff.mpr
            ((miquelianSubfield σ).add_mem ht hv₀), ?_⟩
          rw [ha_eq, affPGL_smul_coe]
        have hy_eq : y = α.val * t + (β.val * t + 1) * x₀ := by
          have : y = a.val * t + x₀ := by simp only [y, hxb]; ring
          rw [this, ha_decomp]; change (α.val + β.val * x₀) * t + x₀ = _; ring
        have hy_sub : y ∈ miquelianSubfield σ := by
          have hbt : β.val * t + 1 = 0 := by
            simp only [t, mul_neg, mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hβ), neg_add_cancel]
          rw [hy_eq, hbt, zero_mul, add_zero]
          exact (miquelianSubfield σ).mul_mem α.property ht
        have hinter0 : pglToPermHom E g₁ y ∈
            (pglToPermHom E h '' miquelianBaseCircle σ) ∩
              (pglToPermHom E g '' miquelianBaseCircle σ) := by
          refine ⟨?_, ?_⟩
          · rw [hh₁_img] at hy_img
            rcases hy_img with ⟨z, hz, hz_eq⟩
            refine ⟨z, hz, ?_⟩
            have hz' := congrArg (pglToPermHom E g₁) hz_eq
            have hmul : g₁ * h₀ = h := by simp [h₀]
            rw [← Equiv.Perm.mul_apply, ← map_mul, hmul] at hz'
            exact hz'
          · rw [← hg₁_c]
            exact ⟨y, coe_mem_miquelianBaseCircle_iff.mpr hy_sub, rfl⟩
        rw [hinter', Set.mem_singleton_iff, ← hg₁_inf] at hinter0
        exact OnePoint.coe_ne_infty y ((pglToPermHom E g₁).injective hinter0)
      have haF : a.val ∈ miquelianSubfield σ := by
        have h1 : a.val = α.val := by
          change a.val = α.val + β.val * x₀ at ha_decomp
          rw [hβ0, ZeroMemClass.coe_zero, zero_mul, add_zero] at ha_decomp
          exact ha_decomp
        exact h1 ▸ α.property
      let aF : (miquelianSubfield σ)ˣ :=
        Units.mk0 ⟨a.val, haF⟩ (fun he ↦ a.ne_zero (congrArg Subtype.val he))
      let vF : miquelianSubfield σ := ⟨v₀, hv₀⟩
      let k₀ : PGL(2, miquelianSubfield σ) := affPGL aF (-aF.val * vF)
      have h_eq : h₁ = affPGL 1 x₀ * pglSubfieldHom σ k₀ := by
        rw [ha_eq, pglSubfieldHom_affPGL, affPGL_mul, one_mul]
        congr 1
        · ext; rfl
        · simp [aF, vF, hxb]
      change mkMiquelianCircle σ h = mkMiquelianCircle σ (g₁ * affPGL 1 x₀)
      rw [mkMiquelianCircle_eq_iff]
      refine ⟨k₀ * k'⁻¹, ?_⟩
      have h1 : h₀ = h₁ * (pglSubfieldHom σ k')⁻¹ := by simp [h₁]
      rw [map_mul, map_inv]
      symm
      calc (g₁ * affPGL 1 x₀)⁻¹ * h
        _ = (affPGL 1 x₀)⁻¹ * h₀ := by simp [h₀]; group
        _ = (affPGL 1 x₀)⁻¹ * (h₁ * (pglSubfieldHom σ k')⁻¹) := by rw [h1]
        _ = (affPGL 1 x₀)⁻¹ * ((affPGL 1 x₀ * pglSubfieldHom σ k₀) *
            (pglSubfieldHom σ k')⁻¹) := by rw [h_eq]
        _ = pglSubfieldHom σ k₀ * (pglSubfieldHom σ k')⁻¹ := by group

/-- For every quadratic involution $\sigma$ on a field $E$, `CircleGeometry.miquelianPlane`
satisfies the Möbius (inversive) plane axioms `CircleGeometry.IsMobiusPlane`. -/
theorem isMobiusPlane_miquelianPlane {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ) :
    (miquelianPlane σ).IsMobiusPlane := by
  refine ⟨⟨by decide, fun i ↦ Fin.elim0 i, fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_,
    fun {c p q} hpc hpq hqc ↦ ?_, fun _ i ↦ Fin.elim0 i, fun {i _} _ ↦ Fin.elim0 i,
    fun ⟨_, g, rfl⟩ ↦ ?_, ?_⟩, rfl⟩
  · rw [parallel_zero_iff] at h₁₂ h₁₃ h₂₃
    exact miquelian_existsUnique_circle σ h₁₂ h₁₃ h₂₃
  · rw [parallel_zero_iff] at hpq
    exact miquelian_existsUnique_tangentCircle hσ hpc hpq hqc
  · refine ⟨pglToPermHom E g ∞, pglToPermHom E g ((0 : E) : OnePoint E),
      pglToPermHom E g ((1 : E) : OnePoint E),
      ⟨∞, infty_mem_miquelianBaseCircle σ, rfl⟩,
      ⟨((0 : E) : OnePoint E), by simp, rfl⟩,
      ⟨((1 : E) : OnePoint E), by simp, rfl⟩,
      (pglToPermHom E g).injective.ne (by simp),
      (pglToPermHom E g).injective.ne (by simp),
      (pglToPermHom E g).injective.ne (by simp)⟩
  · obtain ⟨x₀, hx₀⟩ := hσ.exists_notMem_miquelianSubfield
    refine ⟨miquelianBaseCircleObj σ, (x₀ : OnePoint E), fun hmem ↦ hx₀ ?_⟩
    rw [mem_miquelianPlane_circleSet, coe_miquelianBaseCircleObj,
      coe_mem_miquelianBaseCircle_iff] at hmem
    exact hmem

/-- When $E$ is finite and $\sigma$ is a quadratic involution, `CircleGeometry.miquelianPlane` has
finite order $q = |\mathrm{Fix}(\sigma)|$. -/
theorem hasOrder_miquelianPlane [Finite E] {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ) :
    (miquelianPlane σ).HasOrder (Nat.card (miquelianSubfield σ)) := by
  refine ⟨fun ⟨_, g, rfl⟩ ↦ ?_, hσ.two_le_natCard_miquelianSubfield⟩
  let e : OnePoint (miquelianSubfield σ) ≃ (pglToPermHom E g '' miquelianBaseCircle σ) :=
    (onePointSubfieldEquivBaseCircle σ).trans (Equiv.Set.image _ (miquelianBaseCircle σ)
      (pglToPermHom E g).injective)
  have _ : Fintype (miquelianSubfield σ) := Fintype.ofFinite _
  change Nat.card (pglToPermHom E g '' miquelianBaseCircle σ) = _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := miquelianSubfield σ)]
  change Fintype.card (Option (miquelianSubfield σ)) = Fintype.card (miquelianSubfield σ) + 1
  simp

/-- Over a finite field $E$ with quadratic involution $\sigma$ of fixed-field order $q$, the
Miquelian plane has $q^2 + 1$ points. -/
theorem miquelianPlane_card_point [Finite E] {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ) :
    Nat.card (OnePoint E) = Nat.card (miquelianSubfield σ) ^ 2 + 1 := by
  have h := (hasOrder_miquelianPlane hσ).card_point (isMobiusPlane_miquelianPlane hσ).1
  simpa using h

/-- Over a finite field $E$ with quadratic involution $\sigma$ of fixed-field order $q$, the
Miquelian plane has $q(q^2 + 1)$ circles. -/
theorem miquelianPlane_card_circle [Finite E] {σ : E ≃+* E} (hσ : IsQuadraticInvolution σ) :
    Nat.card (MiquelianCircle σ) =
      Nat.card (miquelianSubfield σ) * (Nat.card (miquelianSubfield σ) ^ 2 + 1) := by
  have h := (hasOrder_miquelianPlane hσ).card_circle (isMobiusPlane_miquelianPlane hσ).1
  simpa using h

end MiquelianMobiusPlane

/-! ### 4. Circle Inversion and $\mathrm{P\Gamma L}$ Automorphisms -/

section CircleInversionAndAut

variable {E : Type*} [Field E]

/-- Circle inversion across a circle $c \in \mathrm{MiquelianCircle}\,\sigma$: conjugation of
`CircleGeometry.onePointRingEquiv` by any $g \in \mathrm{PGL}(2, E)$ representing $c$. -/
noncomputable def circleInversion (σ : E ≃+* E) (c : MiquelianCircle σ) :
    Equiv.Perm (OnePoint E) :=
  let g : PGL(2, E) := c.property.choose
  pglToPermHom E g * onePointRingEquiv σ * pglToPermHom E g⁻¹

theorem circleInversion_mkCircle (σ : E ≃+* E) (g : PGL(2, E)) :
    circleInversion σ (mkMiquelianCircle σ g) =
      pglToPermHom E g * onePointRingEquiv σ * pglToPermHom E g⁻¹ := by
  dsimp only [circleInversion]
  let g₀ : PGL(2, E) := (mkMiquelianCircle σ g).property.choose
  have hmk : mkMiquelianCircle σ g₀ = mkMiquelianCircle σ g :=
    Subtype.ext (mkMiquelianCircle σ g).property.choose_spec.symm
  obtain ⟨k, hk⟩ := (mkMiquelianCircle_eq_iff σ).mp hmk
  have hg₀ : g₀ = g * pglSubfieldHom σ k := by
    calc g₀ = g * (g⁻¹ * g₀) := by group
    _ = g * pglSubfieldHom σ k := by rw [hk]
  ext z
  change pglToPermHom E g₀ (onePointRingEquiv σ (pglToPermHom E g₀⁻¹ z)) =
    pglToPermHom E g (onePointRingEquiv σ (pglToPermHom E g⁻¹ z))
  rw [hg₀, mul_inv_rev, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hcomm : onePointRingEquiv σ (pglToPermHom E (pglSubfieldHom σ k)⁻¹
      (pglToPermHom E g⁻¹ z)) =
      pglToPermHom E (pglSubfieldHom σ k)⁻¹
        (onePointRingEquiv σ (pglToPermHom E g⁻¹ z)) := by
    simpa [map_inv] using pglSubfieldHom_smul_comm_map σ k⁻¹ (pglToPermHom E g⁻¹ z)
  rw [hcomm]
  rw [← Equiv.Perm.mul_apply (pglToPermHom E (pglSubfieldHom σ k)), ← map_mul,
    mul_inv_cancel, map_one, Equiv.Perm.one_apply]

@[simp, grind =] theorem circleInversion_baseCircle (σ : E ≃+* E) :
    circleInversion σ (miquelianBaseCircleObj σ) = onePointRingEquiv σ := by
  rw [miquelianBaseCircleObj, circleInversion_mkCircle]
  simp

/-- Circle inversion is an involution when $\sigma$ is involutive. -/
theorem circleInversion_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (c : MiquelianCircle σ) : Function.Involutive (circleInversion σ c) := by
  rcases c with ⟨_, g, rfl⟩
  change Function.Involutive (circleInversion σ (mkMiquelianCircle σ g))
  rw [circleInversion_mkCircle]
  intro z
  change pglToPermHom E g (onePointRingEquiv σ (pglToPermHom E g⁻¹
    (pglToPermHom E g (onePointRingEquiv σ (pglToPermHom E g⁻¹ z))))) = z
  have hinv : ∀ y : OnePoint E, pglToPermHom E g⁻¹ (pglToPermHom E g y) = y := fun y ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have hsq : onePointRingEquiv σ (onePointRingEquiv σ (pglToPermHom E g⁻¹ z)) =
      pglToPermHom E g⁻¹ z := by
    cases pglToPermHom E g⁻¹ z <;> simp [hσ _]
  rw [hinv, hsq, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

/-- Circle inversion across $c$ fixes a point iff that point lies on $c$. -/
theorem circleInversion_fix_iff (σ : E ≃+* E) (c : MiquelianCircle σ) (z : OnePoint E) :
    circleInversion σ c z = z ↔ z ∈ c.val := by
  rcases c with ⟨_, g, rfl⟩
  change circleInversion σ (mkMiquelianCircle σ g) z = z ↔
    z ∈ pglToPermHom E g '' miquelianBaseCircle σ
  rw [circleInversion_mkCircle]
  change pglToPermHom E g (onePointRingEquiv σ (pglToPermHom E g⁻¹ z)) = z ↔ _
  constructor
  · intro h
    have h1 : onePointRingEquiv σ (pglToPermHom E g⁻¹ z) = pglToPermHom E g⁻¹ z := by
      have := congrArg (pglToPermHom E g⁻¹) h
      rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Equiv.Perm.one_apply] at this
    refine ⟨pglToPermHom E g⁻¹ z, h1, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  · rintro ⟨w, hw, rfl⟩
    have hw' : onePointRingEquiv σ w = w := hw
    have hg : pglToPermHom E g⁻¹ (pglToPermHom E g w) = w := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rw [hg, hw']

/-- `CircleGeometry.circleInversion` fixes every point of its defining circle. -/
theorem circleInversion_apply_of_mem (σ : E ≃+* E) {c : MiquelianCircle σ} {z : OnePoint E}
    (hz : z ∈ c.val) : circleInversion σ c z = z :=
  (circleInversion_fix_iff σ c z).mpr hz

/-- Circle permutation induced by $g \in \mathrm{PGL}(2, E)$ on `CircleGeometry.MiquelianCircle`. -/
noncomputable def pglCircleEquiv (σ : E ≃+* E) (g : PGL(2, E)) :
    Equiv.Perm (MiquelianCircle σ) where
  toFun c := ⟨pglToPermHom E g '' c.val, by
    rcases c with ⟨_, h, rfl⟩
    exact ⟨g * h, by rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp]⟩⟩
  invFun c := ⟨pglToPermHom E g⁻¹ '' c.val, by
    rcases c with ⟨_, h, rfl⟩
    exact ⟨g⁻¹ * h, by rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp]⟩⟩
  left_inv c := Subtype.ext <| by
    change pglToPermHom E g⁻¹ '' (pglToPermHom E g '' c.val) = c.val
    rw [← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one]
    simp
  right_inv c := Subtype.ext <| by
    change pglToPermHom E g '' (pglToPermHom E g⁻¹ '' c.val) = c.val
    rw [← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, mul_inv_cancel, map_one]
    simp

/-- Automorphism of `CircleGeometry.miquelianPlane` induced by $g \in \mathrm{PGL}(2, E)$. -/
noncomputable def pglAut (σ : E ≃+* E) (g : PGL(2, E)) : (miquelianPlane σ).Aut where
  pointEquiv := pglToPermHom E g
  circleEquiv := pglCircleEquiv σ g
  relEquiv := Equiv.refl (Fin 0)

@[simp, grind =] lemma pglAut_pointEquiv (σ : E ≃+* E) (g : PGL(2, E)) :
    (pglAut σ g).pointEquiv = pglToPermHom E g := rfl

/-- Every $g \in \mathrm{PGL}(2, E)$ lies in `(miquelianPlane σ).autSubgroup`. -/
theorem pglAut_mem_autSubgroup (σ : E ≃+* E) (g : PGL(2, E)) :
    pglAut σ g ∈ (miquelianPlane σ).autSubgroup := by
  refine ⟨fun p c ↦ ?_, fun i ↦ Fin.elim0 i⟩
  change pglToPermHom E g p ∈ pglToPermHom E g '' c.val ↔ p ∈ c.val
  exact (pglToPermHom E g).injective.mem_set_image

lemma pGammaL_image_isMiquelianCircle (σ : E ≃+* E) (g : PGL(2, E)) (τ : E ≃+* E)
    (hτ : ∀ x : E, τ (σ x) = σ (τ x)) {s : Set (OnePoint E)} (hs : IsMiquelianCircle σ s) :
    IsMiquelianCircle σ ((pglToPermHom E g * onePointRingEquiv τ) '' s) := by
  rcases hs with ⟨h, rfl⟩
  refine ⟨g * Matrix.ProjGenLinGroup.map τ.toRingHom h, ?_⟩
  rw [Equiv.Perm.coe_mul, Set.image_comp, map_mul, Equiv.Perm.coe_mul, Set.image_comp]
  congr 1
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨onePointRingEquiv τ u, ?_, (onePointRingEquiv_pglPerm τ h u).symm⟩
    cases u with
    | infty => exact infty_mem_miquelianBaseCircle σ
    | coe x =>
      rw [coe_mem_miquelianBaseCircle_iff, mem_miquelianSubfield_iff] at hu
      rw [onePointRingEquiv_coe, coe_mem_miquelianBaseCircle_iff, mem_miquelianSubfield_iff,
        ← hτ x, hu]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨pglToPermHom E h (onePointRingEquiv τ.symm v),
      ⟨onePointRingEquiv τ.symm v, ?_, rfl⟩, ?_⟩
    · cases v with
      | infty => exact infty_mem_miquelianBaseCircle σ
      | coe x =>
        rw [onePointRingEquiv_coe, coe_mem_miquelianBaseCircle_iff, mem_miquelianSubfield_iff]
        rw [coe_mem_miquelianBaseCircle_iff, mem_miquelianSubfield_iff] at hv
        have h1 := congrArg τ.symm (hτ (τ.symm x))
        rw [τ.symm_apply_apply, τ.apply_symm_apply] at h1
        rw [h1, hv]
    · rw [onePointRingEquiv_pglPerm]
      congr 1
      cases v <;> simp

lemma pGammaL_inv_eq (g : PGL(2, E)) (τ : E ≃+* E) :
    onePointRingEquiv τ.symm * pglToPermHom E g⁻¹ =
      pglToPermHom E (mapPGLMulAut E τ.symm g⁻¹) * onePointRingEquiv τ.symm := by
  ext z
  dsimp only [mapPGLMulAut]
  exact onePointRingEquiv_pglPerm τ.symm g⁻¹ z

/-- Circle automorphism induced by a ring automorphism $\tau : E \simeq+* E$ commuting with
$\sigma$. -/
noncomputable def pGammaLAutOfComm (σ : E ≃+* E) (g : PGL(2, E)) (τ : E ≃+* E)
    (hτ : ∀ x : E, τ (σ x) = σ (τ x)) : (miquelianPlane σ).Aut where
  pointEquiv := pglToPermHom E g * onePointRingEquiv τ
  circleEquiv :=
    { toFun := fun c ↦ ⟨(pglToPermHom E g * onePointRingEquiv τ) '' c.val,
        pGammaL_image_isMiquelianCircle σ g τ hτ c.property⟩
      invFun := fun c ↦ ⟨(onePointRingEquiv τ.symm * pglToPermHom E g⁻¹) '' c.val, by
        rw [pGammaL_inv_eq]
        refine pGammaL_image_isMiquelianCircle σ (mapPGLMulAut E τ.symm g⁻¹) τ.symm
          (fun x ↦ ?_) c.property
        have h1 := congrArg τ.symm (hτ (τ.symm x))
        rw [τ.symm_apply_apply, τ.apply_symm_apply] at h1
        exact h1.symm⟩
      left_inv := fun c ↦ Subtype.ext <| by
        ext z
        change z ∈ (onePointRingEquiv τ.symm * pglToPermHom E g⁻¹) ''
          ((pglToPermHom E g * onePointRingEquiv τ) '' c.val) ↔ z ∈ c.val
        simp only [Set.mem_image, Equiv.Perm.mul_apply]
        refine ⟨fun ⟨w, ⟨u, hu, hu_eq⟩, hw_eq⟩ ↦ ?_, fun hz ↦ ?_⟩
        · have : z = u := by
            rw [← hw_eq, ← hu_eq, ← Equiv.Perm.mul_apply (pglToPermHom E g⁻¹), ← map_mul,
              inv_mul_cancel, map_one, Equiv.Perm.one_apply]
            cases u <;> simp
          exact this ▸ hu
        · refine ⟨pglToPermHom E g (onePointRingEquiv τ z), ⟨z, hz, rfl⟩, ?_⟩
          rw [← Equiv.Perm.mul_apply (pglToPermHom E g⁻¹), ← map_mul, inv_mul_cancel,
            map_one, Equiv.Perm.one_apply]
          cases z <;> simp
      right_inv := fun c ↦ Subtype.ext <| by
        ext z
        change z ∈ (pglToPermHom E g * onePointRingEquiv τ) ''
          ((onePointRingEquiv τ.symm * pglToPermHom E g⁻¹) '' c.val) ↔ z ∈ c.val
        simp only [Set.mem_image, Equiv.Perm.mul_apply]
        refine ⟨fun ⟨w, ⟨u, hu, hu_eq⟩, hw_eq⟩ ↦ ?_, fun hz ↦ ?_⟩
        · have : z = u := by
            rw [← hw_eq, ← hu_eq]
            have h1 : onePointRingEquiv τ (onePointRingEquiv τ.symm (pglToPermHom E g⁻¹ u)) =
                pglToPermHom E g⁻¹ u := by cases pglToPermHom E g⁻¹ u <;> simp
            rw [h1, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
              Equiv.Perm.one_apply]
          exact this ▸ hu
        · refine ⟨onePointRingEquiv τ.symm (pglToPermHom E g⁻¹ z), ⟨z, hz, rfl⟩, ?_⟩
          have h1 : onePointRingEquiv τ (onePointRingEquiv τ.symm (pglToPermHom E g⁻¹ z)) =
              pglToPermHom E g⁻¹ z := by cases pglToPermHom E g⁻¹ z <;> simp
          rw [h1, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Equiv.Perm.one_apply] }
  relEquiv := Equiv.refl (Fin 0)

theorem pGammaLAutOfComm_mem_autSubgroup (σ : E ≃+* E) (g : PGL(2, E)) (τ : E ≃+* E)
    (hτ : ∀ x : E, τ (σ x) = σ (τ x)) :
    pGammaLAutOfComm σ g τ hτ ∈ (miquelianPlane σ).autSubgroup := by
  dsimp only [pGammaLAutOfComm]
  refine ⟨fun p c ↦ ?_, fun i ↦ Fin.elim0 i⟩
  change (pglToPermHom E g * onePointRingEquiv τ) p ∈
      (pglToPermHom E g * onePointRingEquiv τ) '' c.val ↔ p ∈ c.val
  exact (pglToPermHom E g * onePointRingEquiv τ).injective.mem_set_image

/-- Over a finite field $E$, every pair $(g, \tau) \in \mathrm{PGL}(2, E) \times \mathrm{Aut}(E)$
induces an automorphism `CircleGeometry.pGammaLAut` of `CircleGeometry.miquelianPlane`. -/
noncomputable def pGammaLAut [Finite E] (σ : E ≃+* E) (g : PGL(2, E)) (τ : E ≃+* E) :
    (miquelianPlane σ).Aut :=
  pGammaLAutOfComm σ g τ (ringEquiv_comm σ τ)

@[simp, grind =] lemma pGammaLAut_pointEquiv [Finite E] (σ : E ≃+* E) (g : PGL(2, E))
    (τ : E ≃+* E) : (pGammaLAut σ g τ).pointEquiv = pglToPermHom E g * onePointRingEquiv τ := by
  dsimp only [pGammaLAut, pGammaLAutOfComm]

theorem pGammaLAut_mem_autSubgroup [Finite E] (σ : E ≃+* E) (g : PGL(2, E)) (τ : E ≃+* E) :
    pGammaLAut σ g τ ∈ (miquelianPlane σ).autSubgroup :=
  pGammaLAutOfComm_mem_autSubgroup σ g τ (ringEquiv_comm σ τ)

/-- Circle inversion across $c$ viewed as an incidence-preserving automorphism of
`CircleGeometry.miquelianPlane`. -/
noncomputable def circleInversionAut (σ : E ≃+* E) (c : MiquelianCircle σ) :
    (miquelianPlane σ).Aut :=
  let g : PGL(2, E) := c.property.choose
  pGammaLAutOfComm σ (g * mapPGLMulAut E σ g⁻¹) σ fun _ ↦ rfl

theorem circleInversionAut_pointEquiv (σ : E ≃+* E) (c : MiquelianCircle σ) :
    (circleInversionAut σ c).pointEquiv = circleInversion σ c := by
  dsimp only [circleInversionAut, circleInversion, pGammaLAutOfComm]
  ext z
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, map_mul,
    Equiv.Perm.mul_apply]
  change pglToPermHom E c.property.choose (pglToPermHom E (Matrix.ProjGenLinGroup.map σ.toRingHom
    c.property.choose⁻¹) (onePointRingEquiv σ z)) = _
  rw [← onePointRingEquiv_pglPerm]

theorem circleInversionAut_mem_autSubgroup (σ : E ≃+* E) (c : MiquelianCircle σ) :
    circleInversionAut σ c ∈ (miquelianPlane σ).autSubgroup :=
  pGammaLAutOfComm_mem_autSubgroup σ _ σ fun _ ↦ rfl

end CircleInversionAndAut

/-! ### 5. Concrete Witnesses -/

section ConcreteWitnesses

/-- The identity ring automorphism on a field is never a `CircleGeometry.IsQuadraticInvolution`. -/
theorem not_isQuadraticInvolution_refl (E : Type*) [Field E] :
    ¬ IsQuadraticInvolution (RingEquiv.refl E) :=
  fun h ↦ h.1 rfl

/-- Over $\mathbb{F}_4 / \mathbb{F}_2$, the Miquelian plane $M(2)$ has $5$ points. -/
theorem miquelianGF4_card_point :
    Nat.card (OnePoint (GaloisField 2 2)) = 5 := by
  have hdeg : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  have hσ := isQuadraticInvolution_qFrobenius (F := ZMod 2) (E := GaloisField 2 2) hdeg
  have hne : qFrobenius (ZMod 2) (GaloisField 2 2) ≠ 1 := fun h ↦
    hσ.1 (by ext x; exact congrArg (· x) h)
  have hsub : Nat.card (miquelianSubfield (qFrobenius (ZMod 2) (GaloisField 2 2)).toRingEquiv) =
      2 := by
    have he := miquelianSubfieldRingEquiv hdeg hne
    rw [← Nat.card_congr he.toEquiv, Nat.card_zmod]
  have hcard := miquelianPlane_card_point hσ
  rw [hsub] at hcard
  simpa using hcard

/-- Over $\mathbb{F}_4 / \mathbb{F}_2$, the Miquelian plane $M(2)$ has $10$ circles. -/
theorem miquelianGF4_card_circle :
    Nat.card (MiquelianCircle (qFrobenius (ZMod 2) (GaloisField 2 2)).toRingEquiv) = 10 := by
  have hdeg : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  have hσ := isQuadraticInvolution_qFrobenius (F := ZMod 2) (E := GaloisField 2 2) hdeg
  have hne : qFrobenius (ZMod 2) (GaloisField 2 2) ≠ 1 := fun h ↦
    hσ.1 (by ext x; exact congrArg (· x) h)
  have hsub : Nat.card (miquelianSubfield (qFrobenius (ZMod 2) (GaloisField 2 2)).toRingEquiv) =
      2 := by
    have he := miquelianSubfieldRingEquiv hdeg hne
    rw [← Nat.card_congr he.toEquiv, Nat.card_zmod]
  have hcard := miquelianPlane_card_circle hσ
  rw [hsub] at hcard
  simpa using hcard

end ConcreteWitnesses

end CircleGeometry
