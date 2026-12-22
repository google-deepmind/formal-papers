module

public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.RingTheory.IwanagaGorenstein

import TauCeti.Algebra.Module.Injective.SelfInjective

/-!
# Annihilator Involution, Quasi-Frobenius Rings, and Artinian Principal Ideal Rings

This module develops colon-annihilator identities $\mathrm{Ann}_A(I N) = (\mathrm{Ann}_A(N) : I)$,
scalar-restriction annihilator pullbacks, annihilator ideals (`Ideal.IsAnnihilatorIdeal`) and the
order-reversing Galois involution (`Ideal.annihilatorOrderIso`), commutative quasi-Frobenius rings
(`IsQuasiFrobeniusRing`) bridged to `TauCeti.IsIwanagaGorenstein`, Ikeda–Nakayama characterizations,
associative nondegenerate multiplication pairings on finite-dimensional algebras, and quotient
quasi-Frobenius characterizations of commutative Artinian principal ideal rings.

## Main declarations

- `Submodule.annihilator_smul_eq_colon`, `Module.annihilator_smul_top_eq_colon`,
  `Submodule.annihilator_biSup`, `Submodule.annihilator_restrictScalars`,
  `Module.annihilator_restrictScalars`: colon-annihilator and scalar-restriction identities.
- `Ideal.IsAnnihilatorIdeal`, `Ideal.annihilatorOrderIso`,
  `Ideal.wellFoundedLT_isAnnihilatorIdeal_iff_wellFoundedGT`: annihilator ideals and involution.
- `IsQuasiFrobeniusRing`, `IsQuasiFrobeniusRing.isIwanagaGorenstein`,
  `Ideal.baer_of_forall_annihilator_annihilator`,
  `isQuasiFrobeniusRing_iff_isArtinianRing_and_annihilator_annihilator`,
  `isQuasiFrobeniusRing_iff_forall_exists_fg_annihilator`: quasi-Frobenius rings and Ikeda–Nakayama.
- `RingEquiv.isQuasiFrobeniusRing_iff`, `isQuasiFrobeniusRing_prod_iff`,
  `isQuasiFrobeniusRing_pi_iff`, `isQuasiFrobeniusRing_of_nondegenerate_mul_pairing`: stability and
  associative multiplication pairings.
- `IsQuasiFrobeniusRing.of_isPrincipalIdealRing`, `IsArtinianRing.exists_principal_annihilator_eq`,
  `isArtinian_and_isPrincipal_iff_forall_ne_top_isQuasiFrobeniusRing_quotient`,
  `isArtinian_and_isPrincipal_iff_forall_isQuasiFrobeniusRing_quotient`: Artinian principal ideal
  ring characterizations and witnesses (`Field`, `ZMod`, reduced Artinian rings, `ℤ`).

## References

* Ian Short, Matty Van Son, Andrei Zabolotskii, *Frieze patterns and Farey complexes*,
  arXiv:2312.12953 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
section ColonAnnihilatorIdentities
section Semiring
variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]

/-- Annihilator of a bounded indexed supremum of submodules equals the infimum of annihilators. -/
theorem Submodule.annihilator_biSup {ι : Sort*} {p : ι → Prop} (L : ι → Submodule A M) :
    (⨆ (i) (_ : p i), L i).annihilator = ⨅ (i) (_ : p i), (L i).annihilator := by
  simp_rw [Submodule.annihilator_iSup]

/-- For a finite set `s`, `(⨆ i ∈ s, L i).annihilator = ⨅ i ∈ s, (L i).annihilator`. -/
theorem Submodule.annihilator_biSup_finset {ι : Type*} (s : Finset ι) (L : ι → Submodule A M) :
    (⨆ i ∈ s, L i).annihilator = ⨅ i ∈ s, (L i).annihilator := Submodule.annihilator_biSup L
end Semiring
section RestrictScalars
variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

variable (R) in
/-- Scalar-restriction pullback of submodule annihilators along `algebraMap R A`. -/
theorem Submodule.annihilator_restrictScalars (N : Submodule A M) :
    (N.restrictScalars R).annihilator = N.annihilator.comap (algebraMap R A) := by
  ext r; simp [Submodule.mem_annihilator, algebraMap_smul]

variable (R A M) in
/-- Scalar-restriction pullback of module annihilators along `algebraMap R A`. -/
theorem Module.annihilator_restrictScalars :
    Module.annihilator R M = (Module.annihilator A M).comap (algebraMap R A) := by
  ext r; simp [Module.mem_annihilator, algebraMap_smul]
end RestrictScalars
section CommSemiring
variable {A R M M₁ M₂ : Type*} [CommSemiring A]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M₁] [Module A M₁] [AddCommMonoid M₂] [Module A M₂]

/-- Colon-annihilator identity `(I • N).annihilator = N.annihilator.colon I`. -/
theorem Submodule.annihilator_smul_eq_colon (I : Ideal A) (N : Submodule A M) :
    (I • N).annihilator = N.annihilator.colon I := by
  ext a
  rw [Submodule.mem_colon, ← Ideal.span_singleton_le_iff_mem, Submodule.le_annihilator_iff,
    ← Submodule.mul_smul, ← Submodule.le_annihilator_iff, Ideal.mul_le]
  refine ⟨fun h r hr ↦ h a (Ideal.mem_span_singleton_self a) r hr, fun h b hb r hr ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [mul_comm a c, mul_assoc]; exact Ideal.mul_mem_left _ c (h r hr)

/-- Submodules with equal annihilators have equal ideal-multiple annihilators. -/
theorem Submodule.annihilator_smul_congr {N₁ : Submodule A M₁} {N₂ : Submodule A M₂}
    (h : N₁.annihilator = N₂.annihilator) (I : Ideal A) :
    (I • N₁).annihilator = (I • N₂).annihilator := by
  rw [annihilator_smul_eq_colon, annihilator_smul_eq_colon, h]

variable (R) in
/-- Preimage of `((H.map (algebraMap R A)) • N).annihilator` along `algebraMap R A`. -/
theorem Submodule.annihilator_map_algebraMap_smul [CommSemiring R] [Algebra R A]
    [Module R M] [IsScalarTower R A M] (H : Ideal R) (N : Submodule A M) :
    ((H.map (algebraMap R A)) • N).annihilator.comap (algebraMap R A) =
      (H • N.restrictScalars R).annihilator := by
  rw [← Submodule.annihilator_restrictScalars R, Submodule.restrictScalars_map_smul_eq]

variable (M) in
/-- For an ideal `I` of `A`, `(I • (⊤ : Submodule A M)).annihilator = (annihilator A M).colon I`. -/
theorem Module.annihilator_smul_top_eq_colon (I : Ideal A) :
    (I • (⊤ : Submodule A M)).annihilator = (Module.annihilator A M).colon I := by
  rw [Submodule.annihilator_smul_eq_colon, Submodule.annihilator_top]

/-- Modules with equal annihilators have equal ideal-multiple annihilators `Ann_A(I M)`. -/
theorem Module.annihilator_smul_top_congr
    (h : Module.annihilator A M₁ = Module.annihilator A M₂) (I : Ideal A) :
    (I • (⊤ : Submodule A M₁)).annihilator = (I • (⊤ : Submodule A M₂)).annihilator := by
  rw [annihilator_smul_top_eq_colon, annihilator_smul_top_eq_colon, h]
end CommSemiring
end ColonAnnihilatorIdentities
section AnnihilatorIdeals

namespace Ideal
section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Every ideal `I` of a commutative semiring `R` satisfies `I ≤ I.annihilator.annihilator`. -/
theorem le_annihilator_annihilator (I : Ideal R) : I ≤ I.annihilator.annihilator := by
  rw [Submodule.le_annihilator_iff, Ideal.smul_eq_mul, Submodule.mul_annihilator]

/-- Galois adjunction for ideal annihilators: `I ≤ J.annihilator ↔ J ≤ I.annihilator`. -/
theorem le_annihilator_iff_le_annihilator {I J : Ideal R} :
    I ≤ J.annihilator ↔ J ≤ I.annihilator := by
  rw [Submodule.le_annihilator_iff, Submodule.le_annihilator_iff, Ideal.smul_eq_mul,
    Ideal.smul_eq_mul, mul_comm]

/-- Triple annihilation stabilizes on ideals of a commutative semiring. -/
@[simp]
theorem annihilator_annihilator_annihilator (I : Ideal R) :
    I.annihilator.annihilator.annihilator = I.annihilator :=
  le_antisymm (Submodule.annihilator_mono (le_annihilator_annihilator I))
    (le_annihilator_annihilator I.annihilator)

/-- An ideal `J` of a commutative semiring `R` is an *annihilator ideal* if `J = I.annihilator`
for some ideal `I` of `R`. -/
def IsAnnihilatorIdeal (J : Ideal R) : Prop := ∃ I : Ideal R, J = I.annihilator

/-- Unfolding characterization of `Ideal.IsAnnihilatorIdeal`. -/
lemma isAnnihilatorIdeal_def (J : Ideal R) :
    J.IsAnnihilatorIdeal ↔ ∃ I : Ideal R, J = I.annihilator := Iff.rfl

/-- Every ideal annihilator `I.annihilator` is an annihilator ideal. -/
theorem isAnnihilatorIdeal_annihilator (I : Ideal R) : I.annihilator.IsAnnihilatorIdeal := ⟨I, rfl⟩

/-- An ideal `J` is an annihilator ideal if and only if `J.annihilator.annihilator = J`. -/
@[simp, grind =]
theorem isAnnihilatorIdeal_iff_annihilator_annihilator {J : Ideal R} :
    J.IsAnnihilatorIdeal ↔ J.annihilator.annihilator = J :=
  ⟨by rintro ⟨I, rfl⟩; exact annihilator_annihilator_annihilator I,
   fun h ↦ ⟨J.annihilator, h.symm⟩⟩

/-- Every annihilator ideal equals its double annihilator. -/
theorem IsAnnihilatorIdeal.annihilator_annihilator {J : Ideal R} (hJ : J.IsAnnihilatorIdeal) :
    J.annihilator.annihilator = J := isAnnihilatorIdeal_iff_annihilator_annihilator.mp hJ

variable (R) in
/-- The zero ideal `⊥` of any commutative semiring `R` is an annihilator ideal. -/
theorem isAnnihilatorIdeal_bot : (⊥ : Ideal R).IsAnnihilatorIdeal := by
  refine ⟨⊤, le_antisymm bot_le fun r hr ↦ ?_⟩
  simpa using Submodule.mem_annihilator.mp hr 1 Submodule.mem_top

variable (R) in
/-- The unit ideal `⊤` of any commutative semiring `R` is an annihilator ideal. -/
theorem isAnnihilatorIdeal_top : (⊤ : Ideal R).IsAnnihilatorIdeal :=
  ⟨⊥, Submodule.annihilator_bot.symm⟩

variable (R) in
/-- The canonical order-reversing Galois involution `J ↦ J.annihilator` on annihilator ideals. -/
def annihilatorOrderIso :
    {J : Ideal R // J.IsAnnihilatorIdeal} ≃o {J : Ideal R // J.IsAnnihilatorIdeal}ᵒᵈ where
  toFun J := OrderDual.toDual ⟨J.val.annihilator, isAnnihilatorIdeal_annihilator J.val⟩
  invFun J := ⟨(OrderDual.ofDual J).val.annihilator, isAnnihilatorIdeal_annihilator _⟩
  left_inv J := Subtype.ext (isAnnihilatorIdeal_iff_annihilator_annihilator.mp J.property)
  right_inv J := Subtype.ext (isAnnihilatorIdeal_iff_annihilator_annihilator.mp
    (OrderDual.ofDual J).property)
  map_rel_iff' {J₁ J₂} := ⟨fun h ↦ by
    rw [← Subtype.coe_le_coe, ← J₁.property.annihilator_annihilator,
      ← J₂.property.annihilator_annihilator]
    exact Submodule.annihilator_mono h, fun h ↦ Submodule.annihilator_mono h⟩

/-- Underlying ideal of `Ideal.annihilatorOrderIso R J`. -/
@[simp, grind =]
theorem coe_ofDual_annihilatorOrderIso_apply (J : {J : Ideal R // J.IsAnnihilatorIdeal}) :
    ((OrderDual.ofDual (annihilatorOrderIso R J) : {J : Ideal R // J.IsAnnihilatorIdeal}) :
      Ideal R) = J.val.annihilator := rfl

/-- Underlying ideal of `(Ideal.annihilatorOrderIso R).symm J`. -/
@[simp, grind =]
theorem coe_annihilatorOrderIso_symm_apply (J : {J : Ideal R // J.IsAnnihilatorIdeal}ᵒᵈ) :
    ((annihilatorOrderIso R).symm J : Ideal R) = (OrderDual.ofDual J).val.annihilator := rfl

variable (R) in
/-- Equivalence of descending and ascending chain conditions on annihilator ideals of `R`. -/
theorem wellFoundedLT_isAnnihilatorIdeal_iff_wellFoundedGT :
    WellFoundedLT {J : Ideal R // J.IsAnnihilatorIdeal} ↔
      WellFoundedGT {J : Ideal R // J.IsAnnihilatorIdeal} :=
  ⟨fun _ ↦ (annihilatorOrderIso R).symm.toOrderEmbedding.wellFoundedLT,
   fun _ ↦ (annihilatorOrderIso R).toOrderEmbedding.wellFoundedLT⟩

variable (R) in
/-- Ascending chain condition (`WellFoundedGT`) on annihilator ideals of a Noetherian ring `R`. -/
theorem wellFoundedGT_isAnnihilatorIdeal_of_isNoetherianRing [IsNoetherianRing R] :
    WellFoundedGT {J : Ideal R // J.IsAnnihilatorIdeal} := inferInstance

/-- Descending chain condition (`WellFoundedLT`) on annihilator ideals of a Noetherian ring `R`. -/
instance instWellFoundedLTIsAnnihilatorIdeal [IsNoetherianRing R] :
    WellFoundedLT {J : Ideal R // J.IsAnnihilatorIdeal} :=
  (wellFoundedLT_isAnnihilatorIdeal_iff_wellFoundedGT R).mpr inferInstance

variable (R) in
/-- Theorem form of `Ideal.instWellFoundedLTIsAnnihilatorIdeal`. -/
theorem wellFoundedLT_isAnnihilatorIdeal_of_isNoetherianRing [IsNoetherianRing R] :
    WellFoundedLT {J : Ideal R // J.IsAnnihilatorIdeal} := inferInstance
end CommSemiring

/-- In `ZMod 4`, the principal ideal `(2)` equals its own annihilator. -/
theorem annihilator_span_two_zmod_four :
    (Ideal.span {(2 : ZMod 4)}).annihilator = Ideal.span {(2 : ZMod 4)} := by
  ext x; rw [Submodule.mem_annihilator_span_singleton, Ideal.mem_span_singleton', smul_eq_mul]
  revert x; decide

/-- Positive nontrivial witness: `(2) ≤ ZMod 4` is an annihilator ideal. -/
theorem isAnnihilatorIdeal_span_two_zmod_four : (Ideal.span {(2 : ZMod 4)}).IsAnnihilatorIdeal :=
  ⟨Ideal.span {(2 : ZMod 4)}, annihilator_span_two_zmod_four.symm⟩

/-- Negative nontrivial witness: `2ℤ ≤ ℤ` is not an annihilator ideal. -/
theorem not_isAnnihilatorIdeal_span_two_int : ¬ (Ideal.span {(2 : ℤ)}).IsAnnihilatorIdeal := by
  rw [isAnnihilatorIdeal_iff_annihilator_annihilator]
  intro h
  have h0 : (Ideal.span {(2 : ℤ)}).annihilator = ⊥ := by
    ext n; simp only [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_eq_zero,
      Ideal.mem_bot, OfNat.ofNat_ne_zero, or_false]
  rw [h0, Submodule.annihilator_bot] at h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (h ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
  omega
end Ideal
end AnnihilatorIdeals
section QuasiFrobeniusAndIkedaNakayama
universe u

/-- Following Storrer (1969) and Lam (1999), a commutative ring `R` is a *quasi-Frobenius ring* if
`R` is Artinian (`IsArtinianRing`) and self-injective as an `R`-module (`Module.Injective`). -/
class IsQuasiFrobeniusRing (R : Type u) [CommRing R] : Prop where
  /-- A commutative quasi-Frobenius ring is Artinian. -/
  isArtinianRing : IsArtinianRing R
  /-- A commutative quasi-Frobenius ring is self-injective as a module over itself. -/
  injective : Module.Injective R R

attribute [instance] IsQuasiFrobeniusRing.isArtinianRing

variable {R : Type u} [CommRing R]

/-- Unfolding characterization of `IsQuasiFrobeniusRing`. -/
@[grind =]
theorem isQuasiFrobeniusRing_iff :
    IsQuasiFrobeniusRing R ↔ IsArtinianRing R ∧ Module.Injective R R :=
  ⟨fun h ↦ ⟨h.isArtinianRing, h.injective⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every commutative quasi-Frobenius ring is Noetherian by Hopkins–Levitzki. -/
theorem IsQuasiFrobeniusRing.isNoetherianRing [IsQuasiFrobeniusRing R] : IsNoetherianRing R :=
  inferInstance

private def commMulOppositeRingEquiv (A : Type*) [CommSemiring A] : A ≃+* Aᵐᵒᵖ :=
  { MulOpposite.opAddEquiv with map_mul' := fun x y ↦ by simp [mul_comm] }

private theorem moduleInjective_mulOpposite [Module.Injective R R] : Module.Injective Rᵐᵒᵖ R := by
  refine Module.Baer.injective fun I g ↦ ?_
  let I' : Ideal R := I.comap (commMulOppositeRingEquiv R).toRingHom
  let g' : I' →ₗ[R] R :=
    { toFun := fun x ↦ g ⟨MulOpposite.op x.val, x.property⟩
      map_add' := fun x y ↦ g.map_add ⟨MulOpposite.op x.val, x.property⟩ ⟨MulOpposite.op y.val,
        y.property⟩
      map_smul' := fun c x ↦ by
        have hcx : (⟨MulOpposite.op ((c • x).val), (c • x).property⟩ : I) =
            MulOpposite.op c • ⟨MulOpposite.op x.val, x.property⟩ := Subtype.ext <| by
          change MulOpposite.op (c * x.val) = MulOpposite.op c * MulOpposite.op x.val
          rw [MulOpposite.op_mul, mul_comm]
        rw [congrArg g hcx, g.map_smul]; simp [MulOpposite.smul_eq_mul_unop, mul_comm] }
  obtain ⟨h', hh'⟩ := Module.Baer.of_injective (inferInstance : Module.Injective R R) I' g'
  refine ⟨{ toFun := fun x ↦ h' x.unop
            map_add' := fun x y ↦ h'.map_add x.unop y.unop
            map_smul' := fun c x ↦ by
              have hcx : (c • x).unop = c.unop • x.unop := by simp [smul_eq_mul, mul_comm]
              rw [hcx, h'.map_smul]; simp [MulOpposite.smul_eq_mul_unop, mul_comm] },
    fun a ha ↦ hh' a.unop ha⟩

namespace IsQuasiFrobeniusRing

/-- Every commutative quasi-Frobenius ring is an Iwanaga–Gorenstein ring
(`TauCeti.IsIwanagaGorenstein`) of self-injective dimension zero. -/
instance isIwanagaGorenstein [hR : IsQuasiFrobeniusRing R] :
    TauCeti.IsIwanagaGorenstein R := by
  have : Module.Injective R R := hR.injective
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (commMulOppositeRingEquiv R)
  have : Module.Injective Rᵐᵒᵖ R := moduleInjective_mulOpposite
  exact TauCeti.IsIwanagaGorenstein.of_injective R

end IsQuasiFrobeniusRing

namespace Ideal
/-- Over a self-injective commutative ring, `(I₁ ⊓ I₂).annihilator` splits as a supremum. -/
theorem annihilator_inf_eq_sup_of_injective [Module.Injective R R] (I₁ I₂ : Ideal R) :
    (I₁ ⊓ I₂).annihilator = I₁.annihilator ⊔ I₂.annihilator := by
  refine le_antisymm (fun a ha ↦ ?_)
    (sup_le (Submodule.annihilator_mono inf_le_left) (Submodule.annihilator_mono inf_le_right))
  let f : (I₁ × I₂) →ₗ[R] R := I₁.subtype.coprod I₂.subtype
  let g : (I₁ × I₂) →ₗ[R] R := a • (I₁.subtype.comp (LinearMap.fst R I₁ I₂))
  have hker : LinearMap.ker f ≤ LinearMap.ker g := fun ⟨x₁, x₂⟩ hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    have hx' : (x₁ : R) + (x₂ : R) = 0 := hx
    exact Submodule.mem_annihilator.mp ha x₁.val
      ⟨x₁.property, eq_neg_of_add_eq_zero_left hx' ▸ I₂.neg_mem x₂.property⟩
  obtain ⟨h, hh⟩ := (LinearMap.exists_comp_eq_iff_ker_le f g).mpr hker
  have hmul (z : R) : h z = z * h 1 := by simpa using h.map_smul z 1
  have ha1 : a - h 1 ∈ I₁.annihilator := Submodule.mem_annihilator.mpr fun x hx ↦ by
    have h1 := LinearMap.congr_fun hh (⟨x, hx⟩, 0)
    simp only [LinearMap.comp_apply, f, g, LinearMap.coprod_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_zero, add_zero, LinearMap.smul_apply, LinearMap.fst_apply,
      smul_eq_mul] at h1
    rw [smul_eq_mul, sub_mul, ← h1, hmul x, mul_comm x (h 1), sub_self]
  have ha2 : h 1 ∈ I₂.annihilator := Submodule.mem_annihilator.mpr fun y hy ↦ by
    have h2 := LinearMap.congr_fun hh (0, ⟨y, hy⟩)
    simp only [LinearMap.comp_apply, f, g, LinearMap.coprod_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_zero, zero_add, LinearMap.smul_apply, LinearMap.fst_apply, smul_zero] at h2
    rw [smul_eq_mul, mul_comm, ← hmul y, h2]
  exact sub_add_cancel a (h 1) ▸ Submodule.add_mem_sup ha1 ha2

/-- Over a self-injective commutative ring, principal ideals equal their double annihilators. -/
theorem annihilator_annihilator_span_singleton_of_injective [Module.Injective R R] (b : R) :
    (Ideal.span {b}).annihilator.annihilator = Ideal.span {b} :=
  Ideal.annihilator_annihilator_of_fg (Ideal.span {b}) (Submodule.fg_span_singleton b)

/-- If every ideal of `R` equals its double annihilator, then
`(A ⊓ B).annihilator = A.annihilator ⊔ B.annihilator`. -/
theorem annihilator_inf_eq_sup_of_forall_annihilator_annihilator
    (h : ∀ J : Ideal R, J.annihilator.annihilator = J) (A B : Ideal R) :
    (A ⊓ B).annihilator = A.annihilator ⊔ B.annihilator := by
  rw [← h A, ← h B, ← Submodule.annihilator_sup, h (A.annihilator ⊔ B.annihilator), h A, h B]

private lemma exists_mul_eq_of_span_singleton_of_forall_annihilator_annihilator
    (h : ∀ J : Ideal R, J.annihilator.annihilator = J) (a : R) (f : Ideal.span {a} →ₗ[R] R) :
    ∃ c : R, ∀ x : Ideal.span {a}, f x = c * x.val := by
  let x₀ : Ideal.span {a} := ⟨a, Ideal.mem_span_singleton_self a⟩
  have hfx₀ : f x₀ ∈ (Ideal.span {a}).annihilator.annihilator :=
    Submodule.mem_annihilator.mpr fun r hr ↦ by
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hr
      have hrx₀ : r • x₀ = 0 := Subtype.ext (by simpa [x₀, smul_eq_mul] using hr)
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← f.map_smul, hrx₀, map_zero]
  rw [h (Ideal.span {a}), Ideal.mem_span_singleton] at hfx₀
  obtain ⟨c, hc⟩ := hfx₀
  refine ⟨c, fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp x.property
  have hx : x = r • x₀ := Subtype.ext (by simpa [x₀, smul_eq_mul, mul_comm] using hr)
  rw [congrArg f hx, f.map_smul, smul_eq_mul, hc, hr]; ring

private lemma exists_mul_eq_of_sup_of_forall_annihilator_annihilator
    (h : ∀ J : Ideal R, J.annihilator.annihilator = J) {I₁ I₂ : Ideal R} (f : ↥(I₁ ⊔ I₂) →ₗ[R] R)
    (h₁ : ∃ c₁ : R, ∀ x : I₁, f ⟨x.val, Submodule.mem_sup_left x.property⟩ = c₁ * x.val)
    (h₂ : ∃ c₂ : R, ∀ x : I₂, f ⟨x.val, Submodule.mem_sup_right x.property⟩ = c₂ * x.val) :
    ∃ c : R, ∀ x : ↥(I₁ ⊔ I₂), f x = c * x.val := by
  obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
  have hsub : c₁ - c₂ ∈ (I₁ ⊓ I₂).annihilator := Submodule.mem_annihilator.mpr fun z hz ↦ by
    rw [smul_eq_mul, sub_mul, ← hc₁ ⟨z, hz.1⟩, ← hc₂ ⟨z, hz.2⟩, sub_self]
  rw [annihilator_inf_eq_sup_of_forall_annihilator_annihilator h, Submodule.mem_sup] at hsub
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := hsub
  refine ⟨c₁ - u₁, fun x ↦ ?_⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp x.property
  have hx : x = ⟨y₁, Submodule.mem_sup_left hy₁⟩ + ⟨y₂, Submodule.mem_sup_right hy₂⟩ :=
    Subtype.ext hy.symm
  have hu₁y₁ : u₁ * y₁ = 0 := Submodule.mem_annihilator.mp hu₁ y₁ hy₁
  have hu₂y₂ : u₂ * y₂ = 0 := Submodule.mem_annihilator.mp hu₂ y₂ hy₂
  calc
    f x = c₁ * y₁ + c₂ * y₂ := by rw [hx, map_add, hc₁ ⟨y₁, hy₁⟩, hc₂ ⟨y₂, hy₂⟩]
    _ = (c₁ - u₁) * x.val := by rw [← hy]; linear_combination hu₁y₁ - hu₂y₂ + y₂ * hu

/-- If every ideal of `R` equals its double annihilator, then every `R`-linear map from a finitely
generated ideal `I` into `R` is given by multiplication by some `c : R`. -/
theorem FG.exists_mul_eq_of_forall_annihilator_annihilator
    (h : ∀ J : Ideal R, J.annihilator.annihilator = J) {I : Ideal R} (hI : I.FG)
    (f : I →ₗ[R] R) : ∃ c : R, ∀ x : I, f x = c * x.val := by
  classical
  obtain ⟨s, hs⟩ := hI
  induction s using Finset.induction_on generalizing I with
  | empty =>
    refine ⟨0, fun x ↦ ?_⟩
    have hx : x.val ∈ Ideal.span (∅ : Set R) := by rw [← Finset.coe_empty, hs]; exact x.property
    rw [Ideal.span_empty, Ideal.mem_bot] at hx
    have hx' : x = 0 := Subtype.ext hx; simp [hx']
  | insert a t _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert] at hs
    obtain ⟨c, hc⟩ := exists_mul_eq_of_sup_of_forall_annihilator_annihilator h
      (f.comp (Submodule.inclusion hs.le))
      (exists_mul_eq_of_span_singleton_of_forall_annihilator_annihilator h a
        (f.comp (Submodule.inclusion (hs ▸ le_sup_left))))
      (ih (f.comp (Submodule.inclusion (hs ▸ le_sup_right))) rfl)
    exact ⟨c, fun x ↦ hc ⟨x.val, hs ▸ x.property⟩⟩

/-- In a Noetherian commutative ring `R` whose ideals all equal their double annihilator, the
regular module satisfies Baer's criterion (`Module.Baer R R`). -/
theorem baer_of_forall_annihilator_annihilator [IsNoetherianRing R]
    (h : ∀ J : Ideal R, J.annihilator.annihilator = J) : Module.Baer R R := fun I f ↦ by
  obtain ⟨c, hc⟩ :=
    FG.exists_mul_eq_of_forall_annihilator_annihilator h (IsNoetherian.noetherian I) f
  exact ⟨LinearMap.mulLeft R c, fun x hx ↦ (hc ⟨x, hx⟩).symm⟩
end Ideal

/-- In a commutative quasi-Frobenius ring `R`, every ideal `J` equals its double annihilator. -/
theorem IsQuasiFrobeniusRing.annihilator_annihilator_eq [hR : IsQuasiFrobeniusRing R]
    (J : Ideal R) : J.annihilator.annihilator = J := by
  have : Module.Injective R R := hR.injective
  exact Ideal.annihilator_annihilator_of_fg J (IsNoetherian.noetherian J)

/-- A commutative Artinian ring whose ideals equal their double annihilators is quasi-Frobenius. -/
theorem isQuasiFrobeniusRing_of_isArtinianRing_of_forall_annihilator_annihilator [IsArtinianRing R]
    (h : ∀ J : Ideal R, J.annihilator.annihilator = J) : IsQuasiFrobeniusRing R :=
  ⟨‹IsArtinianRing R›, (Ideal.baer_of_forall_annihilator_annihilator h).injective⟩

/-- **Ikeda–Nakayama / Storrer–Lam double-annihilator characterization**: `R` is quasi-Frobenius if
and only if `R` is Artinian and `J.annihilator.annihilator = J` for every ideal `J` of `R`. -/
theorem isQuasiFrobeniusRing_iff_isArtinianRing_and_annihilator_annihilator :
    IsQuasiFrobeniusRing R ↔ IsArtinianRing R ∧ ∀ J : Ideal R, J.annihilator.annihilator = J :=
  ⟨fun hR ↦ ⟨hR.isArtinianRing, hR.annihilator_annihilator_eq⟩,
   fun ⟨_, h⟩ ↦ isQuasiFrobeniusRing_of_isArtinianRing_of_forall_annihilator_annihilator h⟩

/-- If every ideal of `R` is the annihilator of a finitely generated ideal, then `R` is
Noetherian. -/
theorem isNoetherianRing_of_forall_exists_fg_annihilator
    (h : ∀ J : Ideal R, ∃ K : Ideal R, K.FG ∧ J = K.annihilator) : IsNoetherianRing R := by
  have hann : ∀ J : Ideal R, J.annihilator.annihilator = J := fun J ↦ by
    obtain ⟨K, _, rfl⟩ := h J; exact Ideal.annihilator_annihilator_annihilator K
  rw [isNoetherianRing_iff_ideal_fg]; intro J
  obtain ⟨K, hK, hJK⟩ := h J.annihilator
  exact (by rw [← hann J, hJK, hann K] : J = K) ▸ hK

/-- If every ideal of `R` is the annihilator of a finitely generated ideal, then `R` is Artinian. -/
theorem isArtinianRing_of_forall_exists_fg_annihilator
    (h : ∀ J : Ideal R, ∃ K : Ideal R, K.FG ∧ J = K.annihilator) : IsArtinianRing R := by
  have : IsNoetherianRing R := isNoetherianRing_of_forall_exists_fg_annihilator h
  let emb : Ideal R ↪o {J : Ideal R // J.IsAnnihilatorIdeal} :=
    { toFun := fun J ↦ ⟨J, by obtain ⟨K, _, hJK⟩ := h J; exact ⟨K, hJK⟩⟩
      inj' := fun _ _ hJ ↦ congrArg Subtype.val hJ
      map_rel_iff' := Iff.rfl }
  exact isArtinianRing_iff.mpr emb.wellFoundedLT

/-- **Finitely generated annihilator characterization**: a commutative ring `R` is quasi-Frobenius
if and only if every ideal of `R` is the annihilator of a finitely generated ideal of `R`. -/
theorem isQuasiFrobeniusRing_iff_forall_exists_fg_annihilator :
    IsQuasiFrobeniusRing R ↔ ∀ J : Ideal R, ∃ K : Ideal R, K.FG ∧ J = K.annihilator := by
  refine ⟨fun hR J ↦ ⟨J.annihilator, IsNoetherian.noetherian J.annihilator,
    (hR.annihilator_annihilator_eq J).symm⟩, fun h ↦ ?_⟩
  have : IsArtinianRing R := isArtinianRing_of_forall_exists_fg_annihilator h
  refine isQuasiFrobeniusRing_of_isArtinianRing_of_forall_annihilator_annihilator fun J ↦ ?_
  obtain ⟨K, _, rfl⟩ := h J; exact Ideal.annihilator_annihilator_annihilator K
end QuasiFrobeniusAndIkedaNakayama
section StabilityAndPairings
variable {R S R₁ R₂ : Type*} [CommRing R] [CommRing S] [CommRing R₁] [CommRing R₂]

/-- A ring equivalence `e : R ≃+* S` transports ideal annihilators. -/
theorem RingEquiv.annihilator_map (e : R ≃+* S) (I : Ideal R) :
    (I.map e.toRingHom).annihilator = I.annihilator.map e.toRingHom := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Submodule.mem_annihilator, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective,
    smul_eq_mul]
  refine ⟨fun h ↦ ⟨x, fun a ha ↦ e.injective ?_, rfl⟩, ?_⟩
  · rw [map_mul, map_zero]; exact h (e a) ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, he⟩ _ ⟨b, hb, rfl⟩; rw [← he, ← map_mul, ha b hb, map_zero]

/-- Transport of `IsQuasiFrobeniusRing` along a ring equivalence `e : R ≃+* S`. -/
theorem RingEquiv.isQuasiFrobeniusRing (e : R ≃+* S) (hR : IsQuasiFrobeniusRing R) :
    IsQuasiFrobeniusRing S := by
  rw [isQuasiFrobeniusRing_iff_isArtinianRing_and_annihilator_annihilator] at hR ⊢
  have : IsArtinianRing R := hR.1
  refine ⟨e.isArtinianRing, fun J ↦ ?_⟩
  rw [← Ideal.map_comap_of_surjective e.toRingHom e.surjective J, e.annihilator_map,
    e.annihilator_map, hR.2]

/-- A ring equivalence `e : R ≃+* S` preserves `IsQuasiFrobeniusRing`. -/
theorem RingEquiv.isQuasiFrobeniusRing_iff (e : R ≃+* S) :
    IsQuasiFrobeniusRing R ↔ IsQuasiFrobeniusRing S :=
  ⟨e.isQuasiFrobeniusRing, e.symm.isQuasiFrobeniusRing⟩

/-- In `R₁ × R₂`, `(Ideal.prod I J).annihilator = Ideal.prod I.annihilator J.annihilator`. -/
theorem Ideal.annihilator_prod (I : Ideal R₁) (J : Ideal R₂) :
    (Ideal.prod I J).annihilator = Ideal.prod I.annihilator J.annihilator := by
  ext ⟨a, b⟩
  simp only [Ideal.mem_prod, Submodule.mem_annihilator, Prod.forall, smul_eq_mul,
    Prod.mk_mul_mk, Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x 0 ⟨hx, J.zero_mem⟩).1,
    fun y hy ↦ (h 0 y ⟨I.zero_mem, hy⟩).2⟩, fun ⟨ha, hb⟩ x y ⟨hx, hy⟩ ↦ ⟨ha x hx, hb y hy⟩⟩

/-- Binary product characterization: `IsQuasiFrobeniusRing (R₁ × R₂)` holds iff both factors are
quasi-Frobenius. -/
theorem isQuasiFrobeniusRing_prod_iff :
    IsQuasiFrobeniusRing (R₁ × R₂) ↔ IsQuasiFrobeniusRing R₁ ∧ IsQuasiFrobeniusRing R₂ := by
  simp_rw [isQuasiFrobeniusRing_iff_isArtinianRing_and_annihilator_annihilator]
  refine ⟨fun ⟨_, hann⟩ ↦ ?_, fun ⟨⟨_, hann₁⟩, ⟨_, hann₂⟩⟩ ↦ ?_⟩
  · refine ⟨⟨Prod.fst_surjective.isArtinianRing (f := RingHom.fst R₁ R₂), fun I ↦ ?_⟩,
      ⟨Prod.snd_surjective.isArtinianRing (f := RingHom.snd R₁ R₂), fun J ↦ ?_⟩⟩
    · have hIJ := hann (Ideal.prod I ⊤)
      rw [Ideal.annihilator_prod, Ideal.annihilator_prod] at hIJ
      ext x; simpa using SetLike.ext_iff.mp hIJ (x, 0)
    · have hIJ := hann (Ideal.prod ⊤ J)
      rw [Ideal.annihilator_prod, Ideal.annihilator_prod] at hIJ
      ext y; simpa using SetLike.ext_iff.mp hIJ (0, y)
  · refine ⟨inferInstance, fun K ↦ ?_⟩
    rw [Ideal.ideal_prod_eq K, Ideal.annihilator_prod, Ideal.annihilator_prod, hann₁, hann₂]

namespace Prod

/-- Binary product of commutative quasi-Frobenius rings is quasi-Frobenius. -/
instance instIsQuasiFrobeniusRing [h₁ : IsQuasiFrobeniusRing R₁]
    [h₂ : IsQuasiFrobeniusRing R₂] : IsQuasiFrobeniusRing (R₁ × R₂) :=
  isQuasiFrobeniusRing_prod_iff.mpr ⟨h₁, h₂⟩

end Prod

/-- Finite indexed product characterization: `IsQuasiFrobeniusRing (∀ i, A i)` holds iff each `A i`
is quasi-Frobenius. -/
theorem isQuasiFrobeniusRing_pi_iff {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] :
    IsQuasiFrobeniusRing (∀ i, A i) ↔ ∀ i, IsQuasiFrobeniusRing (A i) := by
  revert A
  apply Finite.induction_empty_option _ _ _ ι
  · intro α β e ih A _
    refine (RingEquiv.piCongrLeft A e).symm.isQuasiFrobeniusRing_iff.trans (ih.trans ?_)
    exact ⟨fun h b ↦ e.apply_symm_apply b ▸ h (e.symm b), fun h a ↦ h (e a)⟩
  · intro A _
    exact ⟨fun _ i ↦ PEmpty.elim i, fun _ ↦
      isQuasiFrobeniusRing_iff_isArtinianRing_and_annihilator_annihilator.mpr
        ⟨inferInstance, fun _ ↦ Subsingleton.elim _ _⟩⟩
  · intro α _ ih A _
    exact RingEquiv.piOptionEquivProd.isQuasiFrobeniusRing_iff.trans
      (isQuasiFrobeniusRing_prod_iff.trans ((and_congr_right' ih).trans
        (Option.forall (p := fun i ↦ IsQuasiFrobeniusRing (A i))).symm))

namespace Pi

/-- Finite indexed product of commutative quasi-Frobenius rings is quasi-Frobenius. -/
instance instIsQuasiFrobeniusRing {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [h : ∀ i, IsQuasiFrobeniusRing (A i)] :
    IsQuasiFrobeniusRing (∀ i, A i) := isQuasiFrobeniusRing_pi_iff.mpr h

end Pi

/-- Under a left-nondegenerate associative `k`-bilinear pairing `B` on `R`, ideal annihilation is
characterized by orthogonal pairing `∀ x ∈ I, B a x = 0`. -/
theorem Ideal.mem_annihilator_iff_forall_mul_pairing_eq_zero {k : Type*} [Field k] [Algebra k R]
    (B : R →ₗ[k] R →ₗ[k] k) (hmul : ∀ a b c : R, B (a * b) c = B a (b * c))
    (hnondeg : ∀ a : R, (∀ b : R, B a b = 0) → a = 0) (I : Ideal R) (a : R) :
    a ∈ I.annihilator ↔ ∀ x ∈ I, B a x = 0 := by
  rw [Submodule.mem_annihilator]
  refine ⟨fun ha x hx ↦ ?_, fun ha x hx ↦ hnondeg (a * x) fun b ↦ ?_⟩
  · have hax : a * x = 0 := ha x hx; rw [← one_mul a, hmul 1 a x, hax, map_zero]
  · rw [hmul a x b, mul_comm x b]; exact ha (b * x) (I.mul_mem_left b hx)

/-- Self-injectivity of a finite-dimensional commutative `k`-algebra carrying an associative
left-nondegenerate `k`-bilinear pairing `B`. -/
theorem injective_of_nondegenerate_mul_pairing {k : Type*} [Field k] [Algebra k R]
    [Module.Finite k R] (B : R →ₗ[k] R →ₗ[k] k)
    (hmul : ∀ a b c : R, B (a * b) c = B a (b * c))
    (hnondeg : ∀ a : R, (∀ b : R, B a b = 0) → a = 0) : Module.Injective R R := by
  have hinj : Function.Injective B := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun a ha ↦
    hnondeg a fun b ↦ LinearMap.congr_fun ha b
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := k) (V := R)).symm).mp hinj
  have hflip : B.flip = B := LinearMap.ext₂ fun x y ↦ by
    calc
      B.flip x y = B (1 * y) x := by rw [LinearMap.flip_apply, one_mul]
      _ = B 1 (x * y) := by rw [hmul 1 y x, mul_comm]
      _ = B x y := by rw [← hmul 1 x y, one_mul]
  exact Function.Bijective.moduleInjective_self (B := B) (hflip ▸ ⟨hinj, hsurj⟩) hmul

/-- **Nondegenerate associative multiplication-pairing criterion**: a finite-dimensional commutative
`k`-algebra `R` carrying an associative left-nondegenerate `k`-bilinear pairing `B` is
quasi-Frobenius. -/
theorem isQuasiFrobeniusRing_of_nondegenerate_mul_pairing {k : Type*} [Field k] [Algebra k R]
    [Module.Finite k R] (B : R →ₗ[k] R →ₗ[k] k)
    (hmul : ∀ a b c : R, B (a * b) c = B a (b * c))
    (hnondeg : ∀ a : R, (∀ b : R, B a b = 0) → a = 0) : IsQuasiFrobeniusRing R :=
  ⟨IsArtinianRing.of_finite k R, injective_of_nondegenerate_mul_pairing B hmul hnondeg⟩
end StabilityAndPairings
section ArtinianPrincipalIdealRings
variable {R : Type*} [CommRing R]

/-- In a commutative Artinian principal ideal ring `R`, `J.annihilator.annihilator = J`. -/
theorem Ideal.annihilator_annihilator_eq_of_isArtinian_of_isPrincipal
    [IsArtinianRing R] [IsPrincipalIdealRing R] (J : Ideal R) :
    J.annihilator.annihilator = J := by
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
  obtain ⟨c, hc⟩ := IsPrincipalIdealRing.principal J.annihilator.annihilator
  have ha' : J = Ideal.span ({a} : Set R) := ha
  have hc' : J.annihilator.annihilator = Ideal.span ({c} : Set R) := hc
  have hle : J ≤ J.annihilator.annihilator := Ideal.le_annihilator_annihilator J
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    (hc' ▸ hle (ha' ▸ Ideal.mem_span_singleton_self a))
  have hann_eq : J.annihilator = (Ideal.span ({c} : Set R)).annihilator := by
    rw [← hc', Ideal.annihilator_annihilator_annihilator]
  let f : Ideal.span ({c} : Set R) →ₗ[R] Ideal.span ({c} : Set R) := r • LinearMap.id
  have hf_inj : Function.Injective f := LinearMap.ker_eq_bot.mp <|
    (Submodule.eq_bot_iff _).mpr fun ⟨x, hx⟩ hfx ↦ Subtype.ext <| by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      have h0 : r * (s * c) = 0 := congrArg Subtype.val hfx
      have hs_ann : s ∈ J.annihilator := by
        rw [ha', Submodule.mem_annihilator]; intro y hy
        obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        rw [smul_eq_mul, ← hr]; linear_combination u * h0
      rw [hann_eq, Submodule.mem_annihilator] at hs_ann
      simpa [smul_eq_mul] using hs_ann c (Ideal.mem_span_singleton_self c)
  obtain ⟨⟨y, hy⟩, hfy⟩ := IsArtinian.surjective_of_injective_endomorphism f hf_inj
    ⟨c, Ideal.mem_span_singleton_self c⟩
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have htc : r * (t * c) = c := congrArg Subtype.val hfy
  have hc_mem : c ∈ J :=
    ha' ▸ Ideal.mem_span_singleton'.mpr ⟨t, by rw [← hr]; linear_combination htc⟩
  exact le_antisymm (hc' ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc_mem)) hle

variable (R) in
/-- Every commutative Artinian principal ideal ring is a quasi-Frobenius ring. -/
theorem IsQuasiFrobeniusRing.of_isPrincipalIdealRing [IsArtinianRing R] [IsPrincipalIdealRing R] :
    IsQuasiFrobeniusRing R :=
  isQuasiFrobeniusRing_of_isArtinianRing_of_forall_annihilator_annihilator
    Ideal.annihilator_annihilator_eq_of_isArtinian_of_isPrincipal

/-- Every quotient `R ⧸ B` of a commutative Artinian principal ideal ring `R` is quasi-Frobenius. -/
theorem IsQuasiFrobeniusRing.quotient_of_isPrincipalIdealRing
    [IsArtinianRing R] [IsPrincipalIdealRing R] (B : Ideal R) : IsQuasiFrobeniusRing (R ⧸ B) :=
  have : IsPrincipalIdealRing (R ⧸ B) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk B) Ideal.Quotient.mk_surjective
  IsQuasiFrobeniusRing.of_isPrincipalIdealRing (R ⧸ B)

namespace Ideal
/-- In `R ⧸ B`, the annihilator of the image of `J` is the image of `B.colon J`. -/
theorem annihilator_map_quotientMk_eq {B J : Ideal R} :
    (J.map (Ideal.Quotient.mk B)).annihilator = (B.colon J).map (Ideal.Quotient.mk B) := by
  ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Submodule.mem_annihilator,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, Submodule.mem_colon,
    smul_eq_mul]
  refine ⟨fun h ↦ ⟨r, fun y hy ↦ ?_, rfl⟩, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact h (Ideal.Quotient.mk B y) ⟨y, hy, rfl⟩
  · rintro ⟨r', hr', hrr'⟩ _ ⟨y, hy, rfl⟩
    rw [← hrr', ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hr' y hy

/-- If `R ⧸ B` is quasi-Frobenius, then `B.colon (B.colon J) = J` for every ideal `J ≥ B`. -/
theorem colon_colon_eq_of_isQuasiFrobeniusRing_quotient {B J : Ideal R}
    (hQF : IsQuasiFrobeniusRing (R ⧸ B)) (hBJ : B ≤ J) : B.colon (B.colon J) = J := by
  have h1 : B ≤ B.colon (B.colon J) := fun b hb ↦
    Submodule.mem_colon.mpr fun x _ ↦ Ideal.mul_mem_right x B hb
  have hmap : (B.colon (B.colon J)).map (Ideal.Quotient.mk B) = J.map (Ideal.Quotient.mk B) := by
    rw [← annihilator_map_quotientMk_eq, ← annihilator_map_quotientMk_eq]
    exact hQF.annihilator_annihilator_eq _
  have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk B)) hmap
  rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr h1, sup_eq_left.mpr hBJ] at hcomap

/-- In a commutative Artinian principal ideal ring `R`, `B.colon (B.colon J) = J` for `B ≤ J`. -/
theorem colon_colon_eq_of_isArtinian_of_isPrincipal [IsArtinianRing R] [IsPrincipalIdealRing R]
    {B J : Ideal R} (hBJ : B ≤ J) : B.colon (B.colon J) = J :=
  colon_colon_eq_of_isQuasiFrobeniusRing_quotient
    (IsQuasiFrobeniusRing.quotient_of_isPrincipalIdealRing B) hBJ

private lemma inf_colon_self_left (I₁ I₂ : Ideal R) : (I₁ ⊓ I₂).colon I₁ = I₂.colon I₁ := by
  ext r; simp only [Submodule.mem_colon, Ideal.mem_inf, smul_eq_mul]
  exact ⟨fun h x hx ↦ (h x hx).2, fun h x hx ↦ ⟨Ideal.mul_mem_left I₁ r hx, h x hx⟩⟩

/-- If `B.colon (B.colon J) = J` holds for all `B ≤ J`, then `(I₂.colon I₁) ⊔ (I₁.colon I₂) = ⊤`. -/
theorem colon_sup_colon_eq_top_of_forall_colon_colon
    (hcol : ∀ ⦃B J : Ideal R⦄, B ≤ J → B.colon (B.colon J) = J)
    (I₁ I₂ : Ideal R) : (I₂.colon I₁) ⊔ (I₁.colon I₂) = ⊤ := by
  let B := I₁ ⊓ I₂
  have hB2 : B.colon I₂ = I₁.colon I₂ := by
    rw [show B = I₂ ⊓ I₁ from inf_comm _ _, inf_colon_self_left]
  let J := (B.colon I₁) ⊔ (B.colon I₂)
  have hB_le : ∀ K : Ideal R, B ≤ B.colon K := fun _ _ hb ↦
    Submodule.mem_colon.mpr fun x _ ↦ Ideal.mul_mem_right x B hb
  have hcolJ : B.colon J = B := by
    refine le_antisymm ?_ (hB_le J)
    have hle1 : B.colon J ≤ B.colon (B.colon I₁) := fun r hr ↦
      Submodule.mem_colon.mpr fun x hx ↦ Submodule.mem_colon.mp hr x (Submodule.mem_sup_left hx)
    have hle2 : B.colon J ≤ B.colon (B.colon I₂) := fun r hr ↦
      Submodule.mem_colon.mpr fun x hx ↦ Submodule.mem_colon.mp hr x (Submodule.mem_sup_right hx)
    rw [hcol (inf_le_left : B ≤ I₁)] at hle1; rw [hcol (inf_le_right : B ≤ I₂)] at hle2
    exact le_inf hle1 hle2
  have hBB : B.colon B = ⊤ := (Ideal.eq_top_iff_one _).mpr <|
    Submodule.mem_colon.mpr fun x hx ↦ by simpa using hx
  calc
    (I₂.colon I₁) ⊔ (I₁.colon I₂) = J := by rw [← inf_colon_self_left I₁ I₂, ← hB2]
    _ = B.colon (B.colon J) := (hcol (le_trans (hB_le I₁) le_sup_left)).symm
    _ = ⊤ := by rw [hcolJ, hBB]

/-- Preimages along `Ideal.Quotient.mk K` commute with ideal colons. -/
theorem comap_quotientMk_colon {K : Ideal R} (B₁ J₁ : Ideal (R ⧸ K)) :
    (B₁.colon J₁).comap (Ideal.Quotient.mk K) =
      (B₁.comap (Ideal.Quotient.mk K)).colon (J₁.comap (Ideal.Quotient.mk K)) := by
  ext r; simp only [Ideal.mem_comap, Submodule.mem_colon, smul_eq_mul]
  refine ⟨fun h s hs ↦ by simpa [map_mul] using h (Ideal.Quotient.mk K s) hs, fun h x hx ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x; simpa [map_mul] using h s hx

/-- Relative double-colon identity `B ≤ J → B.colon (B.colon J) = J` descends to `R ⧸ K`. -/
theorem colon_colon_eq_quotient_of_forall_colon_colon
    (hcol : ∀ ⦃B J : Ideal R⦄, B ≤ J → B.colon (B.colon J) = J)
    (K : Ideal R) {B' J' : Ideal (R ⧸ K)} (hBJ' : B' ≤ J') : B'.colon (B'.colon J') = J' := by
  have heq : (B'.colon (B'.colon J')).comap (Ideal.Quotient.mk K) =
      J'.comap (Ideal.Quotient.mk K) := by
    rw [comap_quotientMk_colon, comap_quotientMk_colon]; exact hcol (Ideal.comap_mono hBJ')
  have hmap := congrArg (Ideal.map (Ideal.Quotient.mk K)) heq
  rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap

private lemma le_of_isUnit_mem_colon {I₁ I₂ : Ideal R} {u : R} (hu : u ∈ I₂.colon I₁)
    (hu_unit : IsUnit u) : I₁ ≤ I₂ := fun x hx ↦ by
  obtain ⟨w, hw⟩ := hu_unit.exists_left_inv
  have hwx : w * (u * x) ∈ I₂ := Ideal.mul_mem_left I₂ w (Submodule.mem_colon.mp hu x hx)
  rwa [← mul_assoc, hw, one_mul] at hwx

/-- In a local ring `R` satisfying `B.colon (B.colon J) = J` for all `B ≤ J`, ideals are linearly
ordered by inclusion. -/
theorem le_or_le_of_isLocalRing_of_forall_colon_colon [IsLocalRing R]
    (hcol : ∀ ⦃B J : Ideal R⦄, B ≤ J → B.colon (B.colon J) = J)
    (I₁ I₂ : Ideal R) : I₁ ≤ I₂ ∨ I₂ ≤ I₁ := by
  have htop := colon_sup_colon_eq_top_of_forall_colon_colon hcol I₁ I₂
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
  obtain ⟨u, hu, v, hv, huv⟩ := htop
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one huv).imp
    (le_of_isUnit_mem_colon hu) (le_of_isUnit_mem_colon hv)

/-- A commutative Noetherian ring with linearly ordered ideals is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_isNoetherianRing_of_le_total [IsNoetherianRing R]
    (htot : ∀ I₁ I₂ : Ideal R, I₁ ≤ I₂ ∨ I₂ ≤ I₁) : IsPrincipalIdealRing R := by
  refine ⟨fun I ↦ ?_⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  suffices ∀ t : Finset R, ∃ a : R, Ideal.span (t : Set R) = Ideal.span ({a} : Set R) by
    obtain ⟨a, ha⟩ := this s; exact ⟨a, hs ▸ ha⟩
  intro t; induction t using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons b t _ ih =>
    obtain ⟨a, ha⟩ := ih
    rcases htot (Ideal.span {b}) (Ideal.span {a}) with hba | hab
    · exact ⟨a, by rw [Finset.coe_cons, Set.insert_eq, Ideal.span_union, ha, sup_eq_right.mpr hba]⟩
    · exact ⟨b, by rw [Finset.coe_cons, Set.insert_eq, Ideal.span_union, ha, sup_eq_left.mpr hab]⟩

/-- For a maximal ideal `m` of `R` and `a ∉ m`, `Ideal.Quotient.mk (m ^ k) a` is a unit. -/
theorem isUnit_quotientMk_pow_of_not_mem {m : Ideal R} [hm : m.IsMaximal] {k : ℕ}
    {a : R} (ha : a ∉ m) : IsUnit (Ideal.Quotient.mk (m ^ k) a) := by
  have hsup : m ⊔ Ideal.span {a} = ⊤ := by
    by_contra hne
    exact ha (hm.eq_of_le hne le_sup_left ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow_left
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (m ^ k) r, ?_⟩
  rw [← map_mul, mul_comm, eq_sub_iff_add_eq'.mpr huv, map_sub, map_one,
    Ideal.Quotient.eq_zero_iff_mem.mpr hu, sub_zero]

/-- For a maximal ideal `m` of `R` and `k ≠ 0`, `R ⧸ m ^ k` is a local ring. -/
theorem isLocalRing_quotient_pow_of_isMaximal (m : Ideal R) [hm : m.IsMaximal]
    (k : ℕ) (hk : k ≠ 0) : IsLocalRing (R ⧸ m ^ k) := by
  have : Nontrivial (R ⧸ m ^ k) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    hm.ne_top (top_unique (htop ▸ Ideal.pow_le_self hk))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases ha : a ∈ m
  · right; rw [← map_one (Ideal.Quotient.mk (m ^ k)), ← map_sub]
    refine isUnit_quotientMk_pow_of_not_mem fun h1a ↦ hm.ne_top ?_
    rw [Ideal.eq_top_iff_one]; simpa using m.add_mem ha h1a
  · exact Or.inl (isUnit_quotientMk_pow_of_not_mem ha)
end Ideal

/-- Principal annihilator representation over a commutative Artinian principal ideal ring `R`: for
every `R`-module `E` and `x : E`, there exists `a : R` with `Ann_R((R a) E) = Ann_R(R x)`. -/
theorem IsArtinianRing.exists_principal_annihilator_eq [IsArtinianRing R] [IsPrincipalIdealRing R]
    {E : Type*} [AddCommGroup E] [Module R E] (x : E) :
    ∃ a : R, (Ideal.span {a} • (⊤ : Submodule R E)).annihilator =
      (Submodule.span R {x}).annihilator := by
  let J : Ideal R := (Submodule.span R {x}).annihilator
  have hBJ : Module.annihilator R E ≤ J :=
    Submodule.annihilator_top (R := R) (M := E) ▸ Submodule.annihilator_mono le_top
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal ((Module.annihilator R E).colon J)
  have ha' : (Module.annihilator R E).colon J = Ideal.span {a} := ha
  exact ⟨a, by rw [Module.annihilator_smul_top_eq_colon, ← ha',
    Ideal.colon_colon_eq_of_isArtinian_of_isPrincipal hBJ]⟩

/-- If `R` is nontrivial and every proper quotient `R ⧸ B` (`B ≠ ⊤`) is quasi-Frobenius, then `R`
is an Artinian principal ideal ring. -/
theorem isArtinian_and_isPrincipal_of_forall_ne_top_isQuasiFrobeniusRing_quotient
    [Nontrivial R] (hQF : ∀ B : Ideal R, B ≠ ⊤ → IsQuasiFrobeniusRing (R ⧸ B)) :
    IsArtinianRing R ∧ IsPrincipalIdealRing R := by
  have hQF_R : IsQuasiFrobeniusRing R :=
    (RingEquiv.quotientBot R).isQuasiFrobeniusRing (hQF ⊥ bot_ne_top)
  have : IsArtinianRing R := hQF_R.isArtinianRing
  have hcol : ∀ ⦃B J : Ideal R⦄, B ≤ J → B.colon (B.colon J) = J := fun B J hBJ ↦ by
    by_cases hB : B = ⊤
    · subst hB; have hJ : J = ⊤ := top_unique hBJ; subst hJ; ext; simp
    · exact Ideal.colon_colon_eq_of_isQuasiFrobeniusRing_quotient (hQF B hB) hBJ
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
  have hn_succ : nilradical R ^ (n + 1) = ⊥ := by rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot]
  have h_loc_pir : ∀ I : MaximalSpectrum R,
      IsPrincipalIdealRing (R ⧸ I.asIdeal ^ (n + 1)) := fun I ↦ by
    let : I.asIdeal.IsMaximal := I.isMaximal
    have : IsLocalRing (R ⧸ I.asIdeal ^ (n + 1)) :=
      Ideal.isLocalRing_quotient_pow_of_isMaximal I.asIdeal (n + 1) (Nat.succ_ne_zero n)
    exact Ideal.isPrincipalIdealRing_of_isNoetherianRing_of_le_total <|
      Ideal.le_or_le_of_isLocalRing_of_forall_colon_colon fun _ _ hBJ' ↦
        Ideal.colon_colon_eq_quotient_of_forall_colon_colon hcol (I.asIdeal ^ (n + 1)) hBJ'
  have : IsPrincipalIdealRing (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ (n + 1)) :=
    isPrincipalIdealRing_pi_iff.mpr h_loc_pir
  let e : R ≃+* ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ (n + 1) :=
    ((RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hn_succ.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi R (n + 1)).toRingEquiv
  exact ⟨inferInstance, IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- **Quotient quasi-Frobenius characterization of nontrivial commutative Artinian principal ideal
rings**: `R` is an Artinian principal ideal ring iff `R ⧸ B` is quasi-Frobenius for all `B ≠ ⊤`. -/
theorem isArtinian_and_isPrincipal_iff_forall_ne_top_isQuasiFrobeniusRing_quotient [Nontrivial R] :
    (IsArtinianRing R ∧ IsPrincipalIdealRing R) ↔
      ∀ B : Ideal R, B ≠ ⊤ → IsQuasiFrobeniusRing (R ⧸ B) :=
  ⟨fun ⟨_, _⟩ B _ ↦ IsQuasiFrobeniusRing.quotient_of_isPrincipalIdealRing B,
   isArtinian_and_isPrincipal_of_forall_ne_top_isQuasiFrobeniusRing_quotient⟩

/-- **Unconditional quotient quasi-Frobenius characterization of commutative Artinian principal
ideal rings**: `R` is an Artinian principal ideal ring iff every quotient `R ⧸ B` is
quasi-Frobenius. -/
theorem isArtinian_and_isPrincipal_iff_forall_isQuasiFrobeniusRing_quotient :
    (IsArtinianRing R ∧ IsPrincipalIdealRing R) ↔ ∀ B : Ideal R, IsQuasiFrobeniusRing (R ⧸ B) := by
  refine ⟨fun ⟨_, _⟩ B ↦ IsQuasiFrobeniusRing.quotient_of_isPrincipalIdealRing B, fun hQF ↦ ?_⟩
  by_cases hnt : Nontrivial R
  · exact isArtinian_and_isPrincipal_of_forall_ne_top_isQuasiFrobeniusRing_quotient
      fun B _ ↦ hQF B
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨inferInstance, ⟨fun I ↦ ⟨0, Subsingleton.elim I (Ideal.span {0})⟩⟩⟩
end ArtinianPrincipalIdealRings
section ConcreteWitnesses

namespace Field

/-- Every field `K` is a commutative quasi-Frobenius ring. -/
instance instIsQuasiFrobeniusRing (K : Type*) [Field K] : IsQuasiFrobeniusRing K := by
  refine isQuasiFrobeniusRing_of_nondegenerate_mul_pairing (k := K) (LinearMap.mul K K)
    (fun a b c ↦ by simp [mul_assoc]) fun a ha ↦ ?_
  simpa using ha 1

end Field

namespace ZMod

/-- For every `n : ℕ`, `ZMod n` is a principal ideal ring. -/
instance instIsPrincipalIdealRing (n : ℕ) : IsPrincipalIdealRing (ZMod n) :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective

/-- For every nonzero `n : ℕ`, `ZMod n` is a commutative quasi-Frobenius ring. -/
instance instIsQuasiFrobeniusRing (n : ℕ) [NeZero n] : IsQuasiFrobeniusRing (ZMod n) :=
  have : IsArtinianRing (ZMod n) := Finite.wellFounded_of_trans_of_irrefl _
  IsQuasiFrobeniusRing.of_isPrincipalIdealRing (ZMod n)

end ZMod

/-- In `ZMod n` (`n ≠ 0`), every ideal `I` equals its double annihilator. -/
theorem ZMod.annihilator_annihilator_eq (n : ℕ) [NeZero n] (I : Ideal (ZMod n)) :
    I.annihilator.annihilator = I := IsQuasiFrobeniusRing.annihilator_annihilator_eq I

/-- Every reduced commutative Artinian ring `R` is a principal ideal ring. -/
theorem IsArtinianRing.isPrincipalIdealRing_of_isReduced (R : Type*) [CommRing R]
    [IsArtinianRing R] [IsReduced R] : IsPrincipalIdealRing R := by
  have : IsPrincipalIdealRing (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal) := by
    rw [isPrincipalIdealRing_pi_iff]; intro I
    let : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal; infer_instance
  exact IsPrincipalIdealRing.of_surjective
    (IsArtinianRing.equivPi R).symm.toRingEquiv.toRingHom
    (IsArtinianRing.equivPi R).symm.surjective

/-- Every reduced commutative Artinian ring `R` is a quasi-Frobenius ring. -/
theorem IsArtinianRing.isQuasiFrobeniusRing_of_isReduced (R : Type*) [CommRing R]
    [IsArtinianRing R] [IsReduced R] : IsQuasiFrobeniusRing R :=
  have : IsPrincipalIdealRing R := IsArtinianRing.isPrincipalIdealRing_of_isReduced R
  IsQuasiFrobeniusRing.of_isPrincipalIdealRing R

/-- Negative nontrivial witness: `ℤ` is not a quasi-Frobenius ring. -/
theorem not_isQuasiFrobeniusRing_int : ¬ IsQuasiFrobeniusRing ℤ := fun h ↦
  Ideal.not_isAnnihilatorIdeal_span_two_int <|
    Ideal.isAnnihilatorIdeal_iff_annihilator_annihilator.mpr
      (h.annihilator_annihilator_eq (Ideal.span {(2 : ℤ)}))

/-- Since `ℤ` is a principal ideal domain that is not quasi-Frobenius, `ℤ` is not Artinian. -/
theorem not_isArtinianRing_int : ¬ IsArtinianRing ℤ := fun _ ↦
  not_isQuasiFrobeniusRing_int (IsQuasiFrobeniusRing.of_isPrincipalIdealRing ℤ)
end ConcreteWitnesses

