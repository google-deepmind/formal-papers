module

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.RingTheory.Smooth.Exal.FormallySmooth
public import PaperLib.RingTheory.Smooth.Exal.JacobiZariski
public import Mathlib.Algebra.DualNumber

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.DualNumber
/-!
# Lower Cotangent Functors `T^0, T^1, T^2`, Jacobi–Zariski Exactness, and Tjurina Comparison
Formalizes Lichtenbaum–Schlessinger's lower cotangent functors $T^0, T^1$, presentation-model
$T^2_{\pi, \rho}$, module and Jacobi–Zariski six-term exact sequences, Koszul vs.\ dual-number
dichotomy, and $T^1(B/k, B) \simeq_B T_\partial(f)$ for $B = k[X_i : i \in \sigma]/(f)$.

## Main declarations
- `Algebra.CotangentT0`, `Algebra.IntrinsicCotangentT0`, `Algebra.CotangentT1`,
  `Algebra.IntrinsicCotangentT1`, `Algebra.presentationRelKer`, `Algebra.koszulRelSubmodule`,
  `Algebra.RelModKoszul`, `Algebra.t2ResLinearMap`, `Algebra.PresentationT2`
- `Algebra.CotangentT1.exact_six_term_module`, `Algebra.CotangentT1.exact_six_term_jacobiZariski`
- `Algebra.subsingleton_presentationT2_span_singleton_of_isSMulRegular`,
  `Algebra.dualNumberPresentationT2Equiv`, `Algebra.finrank_dualNumberPresentationT2`
- `RingTheory.quotientSpanToTjurina`, `RingTheory.quotMapJacobianEquivTjurina`,
  `MvPolynomial.hypersurfaceCotangentT1EquivTjurina`,
  `MvPolynomial.hypersurfaceCotangentT1EquivTjurina_restrictScalars`,
  `MvPolynomial.hypersurfaceCotangentT1EquivTjurina_symm_quotientSpanToTjurina`,
  `MvPolynomial.length_intrinsicCotangentT1_hypersurface`,
  `MvPolynomial.subsingleton_intrinsicCotangentT1_X_zero`,
  `MvPolynomial.nontrivial_intrinsicCotangentT1_X_zero_sq`
-/
public section
universe u v v' w t t'
open TensorProduct KaehlerDifferential TrivSqZeroExt DualNumber
open scoped PaperLib.Exal PaperLib.SquareZeroExtension PaperLib.Derivation PaperLib.Algebra
/-! ### 1. Lichtenbaum–Schlessinger functors `T^0`, `T^1`, and presentation-model `T^2` -/
namespace Algebra
section CotangentT0
/-- The zeroth Lichtenbaum–Schlessinger cotangent module $T^0(B/A, M) = \mathrm{Der}_A(B, M)$. -/
abbrev CotangentT0 (A : Type u) (B : Type v) (M : Type t) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] : Type (max v t) := Derivation A B M

/-- Intrinsic zeroth Lichtenbaum–Schlessinger tangent module $T^0(B/A) = T^0(B/A, B)$. -/
abbrev IntrinsicCotangentT0 (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    Type v := CotangentT0 A B B
namespace CotangentT0
variable {A : Type u} {B : Type v} {M N P : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
/-- Covariant $B$-bilinear functoriality $(M \to_B N) \to_B (T^0(B/A, M) \to_B T^0(B/A, N))$. -/
def lmap : (M →ₗ[B] N) →ₗ[B] (CotangentT0 A B M →ₗ[B] CotangentT0 A B N) :=
  Derivation.llcomp (R := A) (A := B) (M := M) (N := N)

/-- Definitional identity for `CotangentT0.lmap` via `LinearMap.compDer`. -/
theorem lmap_def (f : M →ₗ[B] N) : lmap (A := A) f = f.compDer := (rfl)

/-- Pointwise evaluation of `CotangentT0.lmap f D`. -/
@[simp, grind =] theorem lmap_apply (f : M →ₗ[B] N) (D : CotangentT0 A B M) (b : B) :
    lmap (A := A) f D b = f (D b) := (rfl)

/-- `CotangentT0.lmap` sends the identity map to the identity map. -/
@[simp] theorem lmap_id : lmap (A := A) (LinearMap.id : M →ₗ[B] M) = LinearMap.id := by ext; rfl

/-- `CotangentT0.lmap` preserves composition of $B$-linear maps. -/
theorem lmap_comp [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
    (g : N →ₗ[B] P) (f : M →ₗ[B] N) :
    lmap (A := A) (g ∘ₗ f) = lmap (A := A) g ∘ₗ lmap (A := A) f := by ext; rfl

/-- A $B$-linear equivalence $M \simeq_B N$ induces $T^0(B/A, M) \simeq_B T^0(B/A, N)$. -/
def congr (e : M ≃ₗ[B] N) : CotangentT0 A B M ≃ₗ[B] CotangentT0 A B N := e.compDer

/-- Underlying linear map of `CotangentT0.congr e`. -/
theorem congr_def (e : M ≃ₗ[B] N) :
    (CotangentT0.congr (A := A) e).toLinearMap = CotangentT0.lmap (A := A) e.toLinearMap := (rfl)

/-- Pointwise evaluation of `CotangentT0.congr e D`. -/
@[simp, grind =] theorem congr_apply (e : M ≃ₗ[B] N) (D : CotangentT0 A B M) (b : B) :
    congr (A := A) e D b = e (D b) := (rfl)

/-- The inverse of `CotangentT0.congr e` is `CotangentT0.congr e.symm`. -/
@[simp, grind =] theorem congr_symm (e : M ≃ₗ[B] N) :
    (congr (A := A) e).symm = congr (A := A) e.symm := (rfl)

/-- `CotangentT0.congr` sends `LinearEquiv.refl` to `LinearEquiv.refl`. -/
@[simp] theorem congr_refl :
    congr (A := A) (LinearEquiv.refl B M) = LinearEquiv.refl B (CotangentT0 A B M) := by ext; rfl

/-- `CotangentT0.congr` respects transitivity of linear equivalences. -/
@[simp] theorem congr_trans [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
    (e₁ : M ≃ₗ[B] N) (e₂ : N ≃ₗ[B] P) :
    congr (A := A) (e₁.trans e₂) = (congr (A := A) e₁).trans (congr (A := A) e₂) := by ext; rfl

/-- Binary product decomposition $T^0(B/A, M \times N) \simeq_B T^0(B/A, M) \times T^0(B/A, N)$. -/
def prodLinearEquiv : CotangentT0 A B (M × N) ≃ₗ[B] CotangentT0 A B M × CotangentT0 A B N where
  toLinearMap :=
    LinearMap.prod (lmap (A := A) (LinearMap.fst B M N)) (lmap (A := A) (LinearMap.snd B M N))
  invFun p := lmap (A := A) (LinearMap.inl B M N) p.1 + lmap (A := A) (LinearMap.inr B M N) p.2
  left_inv D := by ext b <;> simp
  right_inv p := by obtain ⟨D₁, D₂⟩ := p; ext b <;> simp

/-- Underlying linear map of `CotangentT0.prodLinearEquiv`. -/
theorem prodLinearEquiv_def : (prodLinearEquiv (A := A) (B := B) (M := M) (N := N)).toLinearMap =
    LinearMap.prod (lmap (LinearMap.fst B M N)) (lmap (LinearMap.snd B M N)) := (rfl)

/-- Evaluating `CotangentT0.prodLinearEquiv` on a derivation into `M × N`. -/
@[simp, grind =] theorem prodLinearEquiv_apply (D : CotangentT0 A B (M × N)) :
    prodLinearEquiv D =
      (lmap (A := A) (LinearMap.fst B M N) D, lmap (A := A) (LinearMap.snd B M N) D) := (rfl)

/-- Evaluating `CotangentT0.prodLinearEquiv.symm` on a pair of derivations at `b : B`. -/
@[simp, grind =] theorem prodLinearEquiv_symm_apply
    (p : CotangentT0 A B M × CotangentT0 A B N) (b : B) :
    prodLinearEquiv.symm p b = (p.1 b, p.2 b) := by
  change (p.1 b, (0 : N)) + ((0 : M), p.2 b) = (p.1 b, p.2 b); simp
end CotangentT0
end CotangentT0
section CotangentT1
/-- The first Lichtenbaum–Schlessinger cotangent module $T^1(B/A, M) = \mathrm{Exal}_A(B, M)$. -/
abbrev CotangentT1 (A : Type u) (B : Type v) (M : Type t) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] : Type (max (max (t + 1) u) (v + 1)) := TauCeti.Exal A B M

/-- Intrinsic first Lichtenbaum–Schlessinger cotangent module $T^1(B/A) = T^1(B/A, B)$, carrying
canonical `AddCommGroup`, `Module B`, `Module A`, and `IsScalarTower A B` instances. -/
abbrev IntrinsicCotangentT1 (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    Type (max u (v + 1)) := CotangentT1 A B B
end CotangentT1
section PresentationT2
variable {P : Type u} {B : Type v} [CommRing P] [CommRing B] [Algebra P B]
  {F : Type w} [AddCommGroup F] [Module P F] (ρ : F →ₗ[P] RingHom.ker (algebraMap P B))
/-- Relation submodule $R_\rho = \ker(\rho) \subseteq F$ of $\rho : F \to \ker(P \to B)$. -/
def presentationRelKer : Submodule P F := LinearMap.ker ρ

/-- Definitional identity for `Algebra.presentationRelKer`. -/
theorem presentationRelKer_def : presentationRelKer ρ = LinearMap.ker ρ := (rfl)

/-- Membership criterion for `Algebra.presentationRelKer ρ`. -/
@[simp, grind =] theorem mem_presentationRelKer {x : F} :
    x ∈ presentationRelKer ρ ↔ ρ x = 0 := LinearMap.mem_ker

/-- Koszul relation submodule $R_{\rho, \mathrm{Kos}} \subseteq F$ generated by $\rho(x) \cdot y
- \rho(y) \cdot x$ for $x, y \in F$. -/
def koszulRelSubmodule : Submodule P F :=
  Submodule.span P {w : F | ∃ x y : F, (ρ x : P) • y - (ρ y : P) • x = w}

/-- Definitional identity for `Algebra.koszulRelSubmodule`. -/
theorem koszulRelSubmodule_def :
    koszulRelSubmodule ρ =
      Submodule.span P {w : F | ∃ x y : F, (ρ x : P) • y - (ρ y : P) • x = w} := (rfl)

/-- Every generator `(ρ x : P) • y - (ρ y : P) • x` lies in `Algebra.koszulRelSubmodule ρ`. -/
@[simp] theorem smul_sub_smul_mem_koszulRelSubmodule (x y : F) :
    (ρ x : P) • y - (ρ y : P) • x ∈ koszulRelSubmodule ρ := Submodule.subset_span ⟨x, y, rfl⟩

/-- Every Koszul relation lies in the relation kernel $R_\rho = \ker(\rho)$. -/
theorem koszulRelSubmodule_le_relKer : koszulRelSubmodule ρ ≤ presentationRelKer ρ := by
  rw [koszulRelSubmodule_def, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
  change ρ ((ρ x : P) • y - (ρ y : P) • x) = 0; rw [map_sub, map_smul, map_smul]; ext
  change (ρ x : P) * (ρ y : P) - (ρ y : P) * (ρ x : P) = 0; rw [mul_comm, sub_self]

/-- The Koszul relation submodule viewed inside `presentationRelKer ρ`. -/
def koszulRelSubmoduleInKer : Submodule P (presentationRelKer ρ) :=
  (koszulRelSubmodule ρ).comap (presentationRelKer ρ).subtype

/-- Definitional identity for `Algebra.koszulRelSubmoduleInKer`. -/
theorem koszulRelSubmoduleInKer_def :
    koszulRelSubmoduleInKer ρ = (koszulRelSubmodule ρ).comap (presentationRelKer ρ).subtype := (rfl)

/-- Membership criterion for `Algebra.koszulRelSubmoduleInKer ρ`. -/
@[simp, grind =] theorem mem_koszulRelSubmoduleInKer {z : presentationRelKer ρ} :
    z ∈ koszulRelSubmoduleInKer ρ ↔ (z : F) ∈ koszulRelSubmodule ρ := Iff.rfl

/-- Quotient relation module $R_\rho / R_{\rho, \mathrm{Kos}}$ of a two-step presentation. -/
@[expose] def RelModKoszul : Type w := presentationRelKer ρ ⧸ koszulRelSubmoduleInKer ρ

/-- Additive group structure on `RelModKoszul ρ`. -/
instance instAddCommGroupRelModKoszul : AddCommGroup (RelModKoszul ρ) :=
  inferInstanceAs (AddCommGroup (presentationRelKer ρ ⧸ koszulRelSubmoduleInKer ρ))

/-- $P$-module structure on `RelModKoszul ρ`. -/
instance instModuleRelModKoszul : Module P (RelModKoszul ρ) :=
  inferInstanceAs (Module P (presentationRelKer ρ ⧸ koszulRelSubmoduleInKer ρ))

/-- Canonical $P$-linear projection $R_\rho \twoheadrightarrow R_\rho / R_{\rho, \mathrm{Kos}}$. -/
def mkRelModKoszul : presentationRelKer ρ →ₗ[P] RelModKoszul ρ := (koszulRelSubmoduleInKer ρ).mkQ

/-- Definitional identity for `Algebra.mkRelModKoszul`. -/
theorem mkRelModKoszul_def : mkRelModKoszul ρ = (koszulRelSubmoduleInKer ρ).mkQ := (rfl)

/-- The quotient projection `Algebra.mkRelModKoszul ρ` is surjective. -/
theorem mkRelModKoszul_surjective : Function.Surjective (mkRelModKoszul ρ) :=
  Submodule.Quotient.mk_surjective _

/-- Vanishing criterion for `Algebra.mkRelModKoszul ρ z`. -/
@[simp, grind =] theorem mkRelModKoszul_eq_zero_iff {z : presentationRelKer ρ} :
    mkRelModKoszul ρ z = 0 ↔ (z : F) ∈ koszulRelSubmodule ρ := Submodule.Quotient.mk_eq_zero _
section WithModule
variable (M : Type t) [AddCommGroup M] [Module B M] [Module P M] [IsScalarTower P B M]
/-- Viewing a $B$-module $M$ as a $P$-module via $P \to B$, every $P$-linear map $\psi : F \to M$
vanishes on the Koszul relation submodule $R_{\rho, \mathrm{Kos}}$. -/
theorem koszulRelSubmodule_le_ker_linearMap (ψ : F →ₗ[P] M) :
    koszulRelSubmodule ρ ≤ LinearMap.ker ψ := by
  rw [koszulRelSubmodule_def, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
  have hx : (ρ x : P) • ψ y = 0 := by
    rw [← algebraMap_smul B (ρ x : P) (ψ y), RingHom.mem_ker.mp (ρ x).property, zero_smul]
  have hy : (ρ y : P) • ψ x = 0 := by
    rw [← algebraMap_smul B (ρ y : P) (ψ x), RingHom.mem_ker.mp (ρ y).property, zero_smul]
  change ψ ((ρ x : P) • y - (ρ y : P) • x) = 0; rw [map_sub, map_smul, map_smul, hx, hy, sub_self]

/-- The $B$-linear restriction map $\mathrm{res}_{\pi, \rho} : \mathrm{Hom}_P(F, M) \to
\mathrm{Hom}_P(R_\rho / R_{\rho, \mathrm{Kos}}, M)$. -/
def t2ResLinearMap : (F →ₗ[P] M) →ₗ[B] (RelModKoszul ρ →ₗ[P] M) where
  toFun ψ := Submodule.liftQ (koszulRelSubmoduleInKer ρ) (ψ.comp (presentationRelKer ρ).subtype)
    fun _ hz ↦ koszulRelSubmodule_le_ker_linearMap ρ M ψ ((mem_koszulRelSubmoduleInKer ρ).mp hz)
  map_add' _ _ := by ext q; obtain ⟨_, rfl⟩ := mkRelModKoszul_surjective ρ q; rfl
  map_smul' _ _ := by ext q; obtain ⟨_, rfl⟩ := mkRelModKoszul_surjective ρ q; rfl

/-- Definitional characterization of `Algebra.t2ResLinearMap ρ M ψ`. -/
theorem t2ResLinearMap_def (ψ : F →ₗ[P] M) :
    t2ResLinearMap ρ M ψ = Submodule.liftQ (koszulRelSubmoduleInKer ρ)
      (ψ.comp (presentationRelKer ρ).subtype) fun _ hz ↦
        koszulRelSubmodule_le_ker_linearMap ρ M ψ ((mem_koszulRelSubmoduleInKer ρ).mp hz) := (rfl)

/-- Evaluating `Algebra.t2ResLinearMap ρ M ψ` on `mkRelModKoszul ρ z`. -/
@[simp, grind =] theorem t2ResLinearMap_mkRelModKoszul (ψ : F →ₗ[P] M) (z : presentationRelKer ρ) :
    t2ResLinearMap ρ M ψ (mkRelModKoszul ρ z) = ψ z.val := (rfl)

/-- Presentation-model second cotangent module $T^2_{\pi, \rho}(M) = \mathrm{Hom}_P(R_\rho /
R_{\rho, \mathrm{Kos}}, M) / \mathrm{im}(\mathrm{res}_{\pi, \rho})$. -/
@[expose] def PresentationT2 : Type (max w t) :=
  (RelModKoszul ρ →ₗ[P] M) ⧸ LinearMap.range (t2ResLinearMap ρ M)

/-- Additive group structure on `PresentationT2 ρ M`. -/
instance instAddCommGroupPresentationT2 : AddCommGroup (PresentationT2 ρ M) :=
  inferInstanceAs (AddCommGroup ((RelModKoszul ρ →ₗ[P] M) ⧸ LinearMap.range (t2ResLinearMap ρ M)))

/-- Canonical $B$-module structure on `PresentationT2 ρ M`. -/
instance instModulePresentationT2 : Module B (PresentationT2 ρ M) :=
  inferInstanceAs (Module B ((RelModKoszul ρ →ₗ[P] M) ⧸ LinearMap.range (t2ResLinearMap ρ M)))

/-- Scalar action on `PresentationT2 ρ M` along any tower `S → B → M` commuting with `P`. -/
instance instModulePresentationT2OfTower {S : Type*} [Semiring S] [SMul S B] [Module S M]
    [SMulCommClass P S M] [IsScalarTower S B M] : Module S (PresentationT2 ρ M) :=
  inferInstanceAs (Module S ((RelModKoszul ρ →ₗ[P] M) ⧸ LinearMap.range (t2ResLinearMap ρ M)))

/-- Scalar tower `S → B → PresentationT2 ρ M`. -/
instance instIsScalarTowerPresentationT2 {S : Type*} [Semiring S] [SMul S B] [Module S M]
    [SMulCommClass P S M] [IsScalarTower S B M] : IsScalarTower S B (PresentationT2 ρ M) :=
  inferInstanceAs
    (IsScalarTower S B ((RelModKoszul ρ →ₗ[P] M) ⧸ LinearMap.range (t2ResLinearMap ρ M)))

/-- Canonical $B$-linear cokernel projection onto `PresentationT2 ρ M`. -/
def mkPresentationT2 : (RelModKoszul ρ →ₗ[P] M) →ₗ[B] PresentationT2 ρ M :=
  (LinearMap.range (t2ResLinearMap ρ M)).mkQ

/-- Definitional identity for `Algebra.mkPresentationT2`. -/
theorem mkPresentationT2_def :
    mkPresentationT2 ρ M = (LinearMap.range (t2ResLinearMap ρ M)).mkQ := (rfl)

/-- The cokernel projection `Algebra.mkPresentationT2 ρ M` is surjective. -/
theorem mkPresentationT2_surjective : Function.Surjective (mkPresentationT2 ρ M) :=
  Submodule.Quotient.mk_surjective _

/-- Vanishing criterion for `Algebra.mkPresentationT2 ρ M φ` via lifting through
`Algebra.t2ResLinearMap`. -/
@[grind =] theorem mkPresentationT2_eq_zero_iff {φ : RelModKoszul ρ →ₗ[P] M} :
    mkPresentationT2 ρ M φ = 0 ↔ ∃ ψ : F →ₗ[P] M, t2ResLinearMap ρ M ψ = φ :=
  Submodule.Quotient.mk_eq_zero _

/-- Every restriction `Algebra.t2ResLinearMap ρ M ψ` vanishes in `PresentationT2 ρ M`. -/
@[simp, grind =] theorem mkPresentationT2_t2ResLinearMap (ψ : F →ₗ[P] M) :
    mkPresentationT2 ρ M (t2ResLinearMap ρ M ψ) = 0 :=
  (mkPresentationT2_eq_zero_iff ρ M).mpr ⟨ψ, rfl⟩
end WithModule
namespace PresentationT2
variable {ρ} {M : Type t} {N : Type t'} [AddCommGroup M] [Module B M] [Module P M]
  [IsScalarTower P B M] [AddCommGroup N] [Module B N] [Module P N] [IsScalarTower P B N]
/-- Covariant $B$-linear functoriality $T^2_{\pi, \rho}(M) \to_B T^2_{\pi, \rho}(N)$. -/
def lmap (f : M →ₗ[B] N) : PresentationT2 ρ M →ₗ[B] PresentationT2 ρ N :=
  Submodule.mapQ (LinearMap.range (t2ResLinearMap ρ M)) (LinearMap.range (t2ResLinearMap ρ N))
    { toFun φ := (f.restrictScalars P).comp φ, map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    (by rintro _ ⟨ψ, rfl⟩; exact ⟨(f.restrictScalars P).comp ψ,
          by ext q; obtain ⟨_, rfl⟩ := mkRelModKoszul_surjective ρ q; rfl⟩)

/-- Action of `PresentationT2.lmap f` on a cokernel class `mkPresentationT2 ρ M φ`. -/
@[simp, grind =] theorem lmap_mkPresentationT2 (f : M →ₗ[B] N) (φ : RelModKoszul ρ →ₗ[P] M) :
    lmap f (mkPresentationT2 ρ M φ) = mkPresentationT2 ρ N ((f.restrictScalars P).comp φ) := (rfl)

/-- `PresentationT2.lmap` sends the identity map to the identity map. -/
@[simp] theorem lmap_id : lmap (ρ := ρ) (LinearMap.id : M →ₗ[B] M) = LinearMap.id := by
  ext z; obtain ⟨φ, rfl⟩ := mkPresentationT2_surjective ρ M z; rw [lmap_mkPresentationT2]; rfl

/-- `PresentationT2.lmap` preserves composition of $B$-linear maps. -/
theorem lmap_comp {Q : Type*} [AddCommGroup Q] [Module B Q] [Module P Q] [IsScalarTower P B Q]
    (g : N →ₗ[B] Q) (f : M →ₗ[B] N) : lmap (ρ := ρ) (g ∘ₗ f) = lmap g ∘ₗ lmap f := by
  ext z; obtain ⟨φ, rfl⟩ := mkPresentationT2_surjective ρ M z
  rw [lmap_mkPresentationT2, LinearMap.comp_apply, lmap_mkPresentationT2, lmap_mkPresentationT2]
  rfl
end PresentationT2
end PresentationT2
/-! ### 2. Six-term exact sequences and `PresentationT2` dichotomy -/
namespace CotangentT1
section ModuleSixTerm
variable {A : Type u} {B : Type v} {M₁ M₂ M₃ : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M₁] [Module B M₁] [Module Bᵐᵒᵖ M₁] [IsCentralScalar B M₁]
  [Module A M₁] [IsScalarTower A B M₁] [IsScalarTower A Bᵐᵒᵖ M₁]
  [AddCommGroup M₂] [Module B M₂] [Module Bᵐᵒᵖ M₂] [IsCentralScalar B M₂]
  [Module A M₂] [IsScalarTower A B M₂] [IsScalarTower A Bᵐᵒᵖ M₂]
  [AddCommGroup M₃] [Module B M₃] [Module A M₃] [IsScalarTower A B M₃]
  {i : M₁ →ₗ[B] M₂} {p : M₂ →ₗ[B] M₃}
  (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p)
  [Module Bᵐᵒᵖ M₃] [IsCentralScalar B M₃] [IsScalarTower A Bᵐᵒᵖ M₃]
include hi hp hip in
/-- Exactness of $0 \to T^0(B/A, M_1) \to T^0(B/A, M_2) \to T^0(B/A, M_3) \xrightarrow{\delta}
T^1(B/A, M_1) \to T^1(B/A, M_2) \to T^1(B/A, M_3)$. -/
theorem exact_six_term_module :
    Function.Injective (CotangentT0.lmap (A := A) i) ∧
      Function.Exact (CotangentT0.lmap (A := A) i) (CotangentT0.lmap (A := A) p) ∧
      Function.Exact (CotangentT0.lmap (A := A) p)
        (PaperLib.Exal.connectingHom (A := A) hi hp hip) ∧
      Function.Exact (PaperLib.Exal.connectingHom (A := A) hi hp hip)
        (PaperLib.Exal.lmap (A := A) i) ∧
      Function.Exact (PaperLib.Exal.lmap (A := A) i) (PaperLib.Exal.lmap (A := A) p) :=
  ⟨PaperLib.Exal.injective_compDer hi, PaperLib.Exal.exact_compDer_compDer hi hip,
    PaperLib.Exal.exact_compDer_connectingHom hi hp hip,
    PaperLib.Exal.exact_connectingHom_lmap hi hp hip, PaperLib.Exal.exact_lmap_lmap hi hp hip⟩
end ModuleSixTerm
section JacobiZariskiSixTerm
variable {A : Type u} {B C : Type v} {M : Type t}
  [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower A B C] [AddCommGroup M] [Module C M] [Module Cᵐᵒᵖ M] [IsCentralScalar C M]
  [Module B M] [IsScalarTower B C M] [Module A M] [IsScalarTower A C M] [IsScalarTower A Cᵐᵒᵖ M]
  [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]
  [IsScalarTower B Cᵐᵒᵖ M]
/-- Exactness of the six-term $C$-linear Jacobi–Zariski sequence $0 \to T^0(C/B, M) \to T^0(C/A,
M) \to T^0(B/A, M) \xrightarrow{\partial} T^1(C/B, M) \to T^1(C/A, M) \to T^1(B/A, M)$ along a
tower $A \to B \to C$. -/
theorem exact_six_term_jacobiZariski :
    Function.Injective (PaperLib.Derivation.restrictScalarsLinearMap A :
        CotangentT0 B C M →ₗ[C] CotangentT0 A C M) ∧
      Function.Exact (PaperLib.Derivation.restrictScalarsLinearMap A :
        CotangentT0 B C M →ₗ[C] CotangentT0 A C M) (Derivation.compAlgebraMapL A B C M) ∧
      Function.Exact (Derivation.compAlgebraMapL A B C M)
        (PaperLib.Exal.jacobiZariskiConnectingHom (A := A) (B := B) (C := C) (M := M)) ∧
      Function.Exact
        (PaperLib.Exal.jacobiZariskiConnectingHom (A := A) (B := B) (C := C) (M := M))
        (PaperLib.Exal.restrictScalarsLinearMap A (B := B) (C := C) (M := M)) ∧
      Function.Exact
        (PaperLib.Exal.restrictScalarsLinearMap A (B := B) (C := C) (M := M))
        (PaperLib.Exal.pullbackLinearMap B C (A := A) (M := M)) :=
  ⟨PaperLib.Derivation.injective_restrictScalarsLinearMap A,
    PaperLib.Derivation.exact_restrictScalars_compAlgebraMap,
    PaperLib.Exal.exact_compAlgebraMap_jacobiZariskiConnectingHom,
    PaperLib.Exal.exact_jacobiZariskiConnectingHom_restrictScalars,
    PaperLib.Exal.exact_restrictScalars_pullback⟩
end JacobiZariskiSixTerm
end CotangentT1
section PresentationT2Dichotomy
section KoszulVanishing
variable {P : Type u} {B : Type v} [CommRing P] [CommRing B] [Algebra P B]
  {F : Type w} [AddCommGroup F] [Module P F] {ρ : F →ₗ[P] RingHom.ker (algebraMap P B)}
/-- Whenever $R_\rho \subseteq R_{\rho, \mathrm{Kos}}$, the quotient $R_\rho / R_{\rho,
\mathrm{Kos}}$ is a subsingleton. -/
theorem subsingleton_relModKoszul_of_relKer_le_koszul
    (h : presentationRelKer ρ ≤ koszulRelSubmodule ρ) : Subsingleton (RelModKoszul ρ) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨z₁, rfl⟩ := mkRelModKoszul_surjective ρ q₁
  obtain ⟨z₂, rfl⟩ := mkRelModKoszul_surjective ρ q₂
  exact ((mkRelModKoszul_eq_zero_iff ρ).mpr (h z₁.property)).trans
    ((mkRelModKoszul_eq_zero_iff ρ).mpr (h z₂.property)).symm

/-- **Koszul vanishing of `PresentationT2`**: whenever $R_\rho \subseteq R_{\rho, \mathrm{Kos}}$,
$T^2_{\pi, \rho}(M) = 0$ for every $B$-module $M$. -/
theorem subsingleton_presentationT2_of_relKer_le_koszul
    (h : presentationRelKer ρ ≤ koszulRelSubmodule ρ)
    (M : Type t) [AddCommGroup M] [Module B M] [Module P M] [IsScalarTower P B M] :
    Subsingleton (PresentationT2 ρ M) := by
  have : Subsingleton (RelModKoszul ρ) := subsingleton_relModKoszul_of_relKer_le_koszul h
  have : Subsingleton (RelModKoszul ρ →ₗ[P] M) :=
    ⟨fun φ₁ φ₂ ↦ LinearMap.ext fun q ↦ by rw [Subsingleton.elim q 0, map_zero, map_zero]⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨φ₁, rfl⟩ := mkPresentationT2_surjective ρ M x
  obtain ⟨φ₂, rfl⟩ := mkPresentationT2_surjective ρ M y
  exact congrArg (mkPresentationT2 ρ M) (Subsingleton.elim φ₁ φ₂)

/-- Whenever $R_\rho = R_{\rho, \mathrm{Kos}}$, $T^2_{\pi, \rho}(M) = 0$ for every $B$-module
$M$. -/
theorem subsingleton_presentationT2_of_relKer_eq_koszul
    (h : presentationRelKer ρ = koszulRelSubmodule ρ)
    (M : Type t) [AddCommGroup M] [Module B M] [Module P M] [IsScalarTower P B M] :
    Subsingleton (PresentationT2 ρ M) := subsingleton_presentationT2_of_relKer_le_koszul h.le M
end KoszulVanishing
section PrincipalPresentation
variable {P : Type u} [CommRing P]
/-- Canonical $P$-linear surjection $P \twoheadrightarrow \ker(P \to P / (f))$, $p \mapsto p f$,
presenting a principal ideal $(f) \subseteq P$. -/
def spanSingletonPresentation (f : P) :
    P →ₗ[P] RingHom.ker (algebraMap P (P ⧸ Ideal.span {f})) where
  toFun p := ⟨p * f, by
    rw [RingHom.mem_ker, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨p, mul_comm p f⟩⟩
  map_add' p₁ p₂ := Subtype.ext (add_mul p₁ p₂ f)
  map_smul' r p := Subtype.ext (mul_assoc r p f)

/-- Underlying element of `Algebra.spanSingletonPresentation f p`. -/
@[grind =] theorem coe_spanSingletonPresentation_apply (f p : P) :
    (spanSingletonPresentation f p : P) = p * f := (rfl)

/-- `spanSingletonPresentation f` is surjective onto $\ker(P \to P / (f))$. -/
theorem spanSingletonPresentation_surjective (f : P) :
    Function.Surjective (spanSingletonPresentation f) := fun ⟨_, hx⟩ ↦ by
  rw [RingHom.mem_ker, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at hx
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp hx; exact ⟨p, Subtype.ext (mul_comm p f)⟩

/-- When $f \in P$ is a nonzerodivisor (`IsSMulRegular P f`), the relation kernel of
`spanSingletonPresentation f` vanishes. -/
theorem presentationRelKer_spanSingletonPresentation_eq_bot {f : P} (hf : IsSMulRegular P f) :
    presentationRelKer (spanSingletonPresentation f) = ⊥ := by
  rw [eq_bot_iff]; intro p hp; rw [mem_presentationRelKer, Subtype.ext_iff] at hp
  change p * f = 0 at hp; exact hf (by simpa [smul_eq_mul, mul_comm] using hp)

/-- **Regular principal presentation vanishing**: for any nonzerodivisor $f \in P$
(`IsSMulRegular P f`), $T^2_{\pi, \rho_f}(M) = 0$ for every $(P / (f))$-module $M$. -/
theorem subsingleton_presentationT2_span_singleton_of_isSMulRegular {f : P}
    (hf : IsSMulRegular P f) (M : Type t) [AddCommGroup M]
    [Module (P ⧸ Ideal.span {f}) M] [Module P M] [IsScalarTower P (P ⧸ Ideal.span {f}) M] :
    Subsingleton (PresentationT2 (spanSingletonPresentation f) M) :=
  subsingleton_presentationT2_of_relKer_le_koszul
    (by rw [presentationRelKer_spanSingletonPresentation_eq_bot hf]; exact bot_le) M
end PrincipalPresentation
section DualNumberNonvanishing
variable (k : Type u) [Field k]
/-- Augmentation `DualNumber k`-algebra structure on `k` via `TrivSqZeroExt.fstHom`. -/
@[instance_reducible] def dualNumberAugAlgebra : Algebra (DualNumber k) k :=
  (TrivSqZeroExt.fstHom k k k).toRingHom.toAlgebra
attribute [local instance] dualNumberAugAlgebra
private lemma dualNumberAug_isScalarTower : IsScalarTower k (DualNumber k) k :=
  IsScalarTower.of_algebraMap_eq (R := k) (S := DualNumber k) (A := k) fun c ↦ by
    change c = (algebraMap k (DualNumber k) c).fst; simp [TrivSqZeroExt.algebraMap_eq_inl]
attribute [local instance] dualNumberAug_isScalarTower
/-- Surjective $k$-algebra augmentation $\pi : k[\varepsilon] \twoheadrightarrow k$. -/
theorem dualNumberAug_surjective : Function.Surjective (algebraMap (DualNumber k) k) := fun c ↦
  ⟨TrivSqZeroExt.inl c, rfl⟩

/-- Canonical $k[\varepsilon]$-linear presentation $\rho_\varepsilon : k[\varepsilon]
\twoheadrightarrow \ker(k[\varepsilon] \to k)$ sending $p \mapsto p \varepsilon$. -/
def dualNumberEpsPresentation :
    DualNumber k →ₗ[DualNumber k] RingHom.ker (algebraMap (DualNumber k) k) where
  toFun p := ⟨p * DualNumber.eps, by change (p * DualNumber.eps).fst = 0; simp⟩
  map_add' p₁ p₂ := Subtype.ext (add_mul p₁ p₂ DualNumber.eps)
  map_smul' r p := Subtype.ext (mul_assoc r p DualNumber.eps)

/-- Underlying element of `Algebra.dualNumberEpsPresentation k p`. -/
@[simp, grind =] theorem coe_dualNumberEpsPresentation_apply (p : DualNumber k) :
    (dualNumberEpsPresentation k p : DualNumber k) = p * DualNumber.eps := (rfl)

/-- `dualNumberEpsPresentation k` is surjective onto $\ker(k[\varepsilon] \to k) =
(\varepsilon)$. -/
theorem dualNumberEpsPresentation_surjective :
    Function.Surjective (dualNumberEpsPresentation k) := by
  rintro ⟨x, hx⟩; have hx' : x.fst = 0 := hx; refine ⟨TrivSqZeroExt.inl x.snd, Subtype.ext ?_⟩
  change TrivSqZeroExt.inl x.snd * DualNumber.eps = x; ext <;> simp [hx']

/-- For $\rho_\varepsilon : k[\varepsilon] \to (\varepsilon)$, the Koszul relation submodule
$R_{\rho_\varepsilon, \mathrm{Kos}}$ vanishes identically. -/
@[simp] theorem koszulRelSubmodule_dualNumberEpsPresentation :
    koszulRelSubmodule (dualNumberEpsPresentation k) = ⊥ := by
  rw [eq_bot_iff, koszulRelSubmodule_def, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩; change (x * DualNumber.eps) * y - (y * DualNumber.eps) * x = 0; ring

/-- For $\rho_\varepsilon : k[\varepsilon] \to (\varepsilon)$, the relation kernel
$R_{\rho_\varepsilon}$ equals the maximal ideal $(\varepsilon) \subseteq k[\varepsilon]$. -/
@[simp] theorem presentationRelKer_dualNumberEpsPresentation :
    presentationRelKer (dualNumberEpsPresentation k) = Ideal.span {DualNumber.eps} := by
  ext x; rw [mem_presentationRelKer, Subtype.ext_iff, Ideal.mem_span_singleton]
  change x * DualNumber.eps = 0 ↔ DualNumber.eps ∣ x; rw [← DualNumber.fst_eq_zero_iff_eps_dvd]
  exact ⟨fun h ↦ by simpa using congrArg TrivSqZeroExt.snd h, fun hx ↦ by ext <;> simp [hx]⟩

/-- For $\rho_\varepsilon : k[\varepsilon] \to (\varepsilon)$ and $M = k$, the restriction map
$\mathrm{res}_{\pi, \rho_\varepsilon}$ is identically zero. -/
@[simp] theorem t2ResLinearMap_dualNumberEpsPresentation :
    t2ResLinearMap (dualNumberEpsPresentation k) k = 0 := by
  ext ψ q; obtain ⟨z, rfl⟩ := mkRelModKoszul_surjective _ q
  have hz : z.val ∈ Ideal.span {DualNumber.eps} := by
    rw [← presentationRelKer_dualNumberEpsPresentation k]; exact z.property
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz; change ψ z.val = 0
  have hε : ψ DualNumber.eps = 0 := by
    have hsmul := ψ.map_smul DualNumber.eps 1; rw [smul_eq_mul, mul_one, Algebra.smul_def] at hsmul
    change ψ DualNumber.eps = (DualNumber.eps : DualNumber k).fst * ψ 1 at hsmul; simpa using hsmul
  rw [hr, mul_comm, ← smul_eq_mul, ψ.map_smul, hε, smul_zero]

/-- **Singular-ambient nonvanishing of `PresentationT2`**: over any field $k$, the dual-number
presentation $0 \to (\varepsilon) \to k[\varepsilon] \to k \to 0$ with $\rho_\varepsilon(p) =
p\varepsilon$ satisfies $T^2_{\pi, \rho_\varepsilon}(k) \simeq_k k$ via $[\varepsilon]$. -/
noncomputable def dualNumberPresentationT2Equiv :
    PresentationT2 (dualNumberEpsPresentation k) k ≃ₗ[k] k := by
  let ρ := dualNumberEpsPresentation k
  let z₀ : presentationRelKer ρ := ⟨DualNumber.eps, by
    rw [presentationRelKer_dualNumberEpsPresentation k]; exact Ideal.mem_span_singleton_self _⟩
  let q₀ : RelModKoszul ρ := mkRelModKoszul ρ z₀
  let ev : (RelModKoszul ρ →ₗ[DualNumber k] k) →ₗ[k] k :=
    { toFun φ := φ q₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hz_fst (z : presentationRelKer ρ) : z.val.fst = 0 := by
    have hz : z.val ∈ Ideal.span {DualNumber.eps} := by
      rw [← presentationRelKer_dualNumberEpsPresentation k]; exact z.property
    exact DualNumber.fst_eq_zero_iff_eps_dvd.mpr (Ideal.mem_span_singleton.mp hz)
  let mkHom (c : k) : RelModKoszul ρ →ₗ[DualNumber k] k :=
    Submodule.liftQ (koszulRelSubmoduleInKer ρ)
      { toFun z := z.val.snd * c, map_add' _ _ := by simp [add_mul]
        map_smul' r x := by
          change (r * x.val).snd * c = r.fst * (x.val.snd * c); simp [hz_fst x, mul_assoc] }
      fun z hz ↦ by
        have hbot : z.val ∈ (⊥ : Submodule (DualNumber k) (DualNumber k)) := by
          rw [← koszulRelSubmodule_dualNumberEpsPresentation k]; exact hz
        simp [show z.val = 0 from hbot]
  have hev_left : Function.LeftInverse mkHom ev := fun φ ↦ by
    ext q; obtain ⟨z, rfl⟩ := mkRelModKoszul_surjective ρ q
    have hzeq : z = (TrivSqZeroExt.inl z.val.snd : DualNumber k) • z₀ := Subtype.ext <| by
      rw [SetLike.val_smul, smul_eq_mul]; ext <;> simp [z₀, hz_fst z]
    change z.val.snd * φ q₀ = φ (mkRelModKoszul ρ z)
    conv_rhs => rw [hzeq, map_smul, φ.map_smul, Algebra.smul_def]
    rfl
  have hev_right : Function.RightInverse mkHom ev := fun c ↦ by
    change (DualNumber.eps : DualNumber k).snd * c = c; simp
  have hrange : LinearMap.range (t2ResLinearMap ρ k) = ⊥ := by
    rw [t2ResLinearMap_dualNumberEpsPresentation k, LinearMap.range_zero]
  exact (Submodule.quotEquivOfEq _ ⊥ hrange).trans
    ((Submodule.quotEquivOfEqBot (⊥ : Submodule k (RelModKoszul ρ →ₗ[DualNumber k] k)) rfl).trans
      { ev with invFun := mkHom, left_inv := hev_left, right_inv := hev_right })

/-- Evaluating `Algebra.dualNumberPresentationT2Equiv k` on a cokernel class evaluates at
`[DualNumber.eps]`. -/
@[simp, grind =] theorem dualNumberPresentationT2Equiv_mkPresentationT2
    (φ : RelModKoszul (dualNumberEpsPresentation k) →ₗ[DualNumber k] k) :
    dualNumberPresentationT2Equiv k (mkPresentationT2 (dualNumberEpsPresentation k) k φ) =
      φ (mkRelModKoszul (dualNumberEpsPresentation k) ⟨DualNumber.eps, by
        rw [presentationRelKer_dualNumberEpsPresentation k]
        exact Ideal.mem_span_singleton_self _⟩) := (rfl)

/-- Over any field $k$, $\dim_k T^2_{\pi, \rho_\varepsilon}(k) = 1$. -/
theorem finrank_dualNumberPresentationT2 :
    Module.finrank k (PresentationT2 (dualNumberEpsPresentation k) k) = 1 :=
  (dualNumberPresentationT2Equiv k).finrank_eq.trans (Module.finrank_self k)

/-- Over any field $k$, $T^2_{\pi, \rho_\varepsilon}(k)$ is nontrivial. -/
instance instNontrivialDualNumberPresentationT2 :
    Nontrivial (PresentationT2 (dualNumberEpsPresentation k) k) :=
  (dualNumberPresentationT2Equiv k).symm.injective.nontrivial
end DualNumberNonvanishing
end PresentationT2Dichotomy
end Algebra
/-! ### 3. Hypersurface `T^1`–Tjurina isomorphism and contrasting witnesses -/
namespace RingTheory
section HypersurfaceTjurinaStructure
variable {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A]
/-- Surjective $k$-algebra quotient map $A / (f) \twoheadrightarrow T_D(f)$ descending `mkTjurina
D f` modulo $(f)$. -/
noncomputable def quotientSpanToTjurina (D : σ → Derivation k A A) (f : A) :
    (A ⧸ Ideal.span {f}) →ₐ[k] TjurinaAlgebra D f :=
  Ideal.Quotient.liftₐ (Ideal.span {f}) (mkTjurina D f) fun _ ha ↦
    mkTjurina_eq_zero_iff.mpr <|
      (Ideal.span_singleton_le_iff_mem (I := tjurinaIdeal D f)).mpr (self_mem_tjurinaIdeal D f) ha

/-- Definitional characterization of `RingTheory.quotientSpanToTjurina`. -/
theorem quotientSpanToTjurina_def (D : σ → Derivation k A A) (f : A) :
    quotientSpanToTjurina D f = Ideal.Quotient.liftₐ (Ideal.span {f}) (mkTjurina D f) fun _ ha ↦
      mkTjurina_eq_zero_iff.mpr <| (Ideal.span_singleton_le_iff_mem (I := tjurinaIdeal D f)).mpr
        (self_mem_tjurinaIdeal D f) ha := (rfl)

/-- Action of `RingTheory.quotientSpanToTjurina D f` on a quotient class. -/
@[simp, grind =] theorem quotientSpanToTjurina_mk (D : σ → Derivation k A A) (f a : A) :
    quotientSpanToTjurina D f (Ideal.Quotient.mk (Ideal.span {f}) a) = mkTjurina D f a := (rfl)

/-- `quotientSpanToTjurina D f` is surjective. -/
theorem quotientSpanToTjurina_surjective (D : σ → Derivation k A A) (f : A) :
    Function.Surjective (quotientSpanToTjurina D f) := fun z ↦ by
  obtain ⟨a, rfl⟩ := mkTjurina_surjective D f z; exact ⟨Ideal.Quotient.mk (Ideal.span {f}) a, rfl⟩

/-- Canonical $(A / (f))$-algebra structure on $T_D(f) = A / ((f) + J_D(f))$. -/
noncomputable instance instAlgebraQuotientSpanTjurinaAlgebra
    (D : σ → Derivation k A A) (f : A) : Algebra (A ⧸ Ideal.span {f}) (TjurinaAlgebra D f) :=
  (quotientSpanToTjurina D f).toRingHom.toAlgebra

/-- Scalar tower $k \to A / (f) \to T_D(f)$. -/
instance instIsScalarTowerBaseQuotientSpanTjurinaAlgebra
    (D : σ → Derivation k A A) (f : A) :
    IsScalarTower k (A ⧸ Ideal.span {f}) (TjurinaAlgebra D f) :=
  IsScalarTower.of_algebraMap_eq (R := k) (S := A ⧸ Ideal.span {f}) (A := TjurinaAlgebra D f)
    fun c ↦ ((quotientSpanToTjurina D f).commutes c).symm

/-- Kernel of $A / (f) \twoheadrightarrow T_D(f)$ equals the image of $J_D(f)$ in $A / (f)$. -/
theorem ker_quotientSpanToTjurina (D : σ → Derivation k A A) (f : A) :
    RingHom.ker (quotientSpanToTjurina D f).toRingHom =
      (jacobianIdeal D f).map (Ideal.Quotient.mk (Ideal.span {f})) := by
  ext q; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  change quotientSpanToTjurina D f (Ideal.Quotient.mk (Ideal.span {f}) a) = 0 ↔ _
  rw [quotientSpanToTjurina_mk, mkTjurina_eq_zero_iff, tjurinaIdeal_def,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨fun ha ↦ ?_, fun ⟨v, hv, hveq⟩ ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ha
    exact ⟨v, hv, Ideal.Quotient.eq.mpr (by simpa using Submodule.neg_mem _ hu)⟩
  · rw [show a = -(v - a) + v by abel]
    exact add_mem (Ideal.mem_sup_left (Submodule.neg_mem _ (Ideal.Quotient.eq.mp hveq)))
      (Ideal.mem_sup_right hv)

/-- Canonical $(A / (f))$-linear isomorphism $(A / (f)) / \overline{J_D(f)} \simeq_{A/(f)}
T_D(f)$. -/
noncomputable def quotMapJacobianEquivTjurina (D : σ → Derivation k A A) (f : A) :
    ((A ⧸ Ideal.span {f}) ⧸ (jacobianIdeal D f).map (Ideal.Quotient.mk (Ideal.span {f})))
      ≃ₗ[A ⧸ Ideal.span {f}] TjurinaAlgebra D f :=
  let φ : (A ⧸ Ideal.span {f}) →ₗ[A ⧸ Ideal.span {f}] TjurinaAlgebra D f :=
    Algebra.linearMap (A ⧸ Ideal.span {f}) (TjurinaAlgebra D f)
  (Submodule.quotEquivOfEq _ (LinearMap.ker φ) (ker_quotientSpanToTjurina D f).symm).trans
    (φ.quotKerEquivOfSurjective (quotientSpanToTjurina_surjective D f))

/-- Definitional evaluation of `RingTheory.quotMapJacobianEquivTjurina` on a submodule quotient. -/
theorem quotMapJacobianEquivTjurina_def (D : σ → Derivation k A A) (f a : A) :
    quotMapJacobianEquivTjurina D f (Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f}) a)) =
      mkTjurina D f a := (rfl)

/-- Action of `RingTheory.quotMapJacobianEquivTjurina D f` on a double-quotient class. -/
@[simp, grind =] theorem quotMapJacobianEquivTjurina_mk (D : σ → Derivation k A A) (f a : A) :
    quotMapJacobianEquivTjurina D f (Ideal.Quotient.mk ((jacobianIdeal D f).map
      (Ideal.Quotient.mk (Ideal.span {f}))) (Ideal.Quotient.mk (Ideal.span {f}) a)) =
      mkTjurina D f a := (rfl)
end HypersurfaceTjurinaStructure
end RingTheory
namespace MvPolynomial
section HypersurfaceTjurinaComparison
variable {k : Type u} {σ : Type v} [CommRing k]
private lemma poly_quotient_smul (J : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k)
    (b : MvPolynomial σ k ⧸ J) : p • b = Ideal.Quotient.mk J p * b := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b; rw [← map_mul, ← smul_eq_mul]; rfl

/-- Evaluating all $k$-derivations $D : k[X_i : i \in \sigma] \to B$ ($B = k[X_i] / (f)$) at $f$
traces out the projected coordinate Jacobian ideal $\overline{J_\partial(f)} \subseteq B$. -/
theorem range_derivation_apply_eq_map_jacobianIdeal (f : MvPolynomial σ k) :
    Set.range (fun D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k ⧸ Ideal.span {f}) ↦ D f) =
      ((MvPolynomial.jacobianIdeal f).map (Ideal.Quotient.mk (Ideal.span {f})) :
        Set (MvPolynomial σ k ⧸ Ideal.span {f})) := by
  classical
  let P := MvPolynomial σ k; let B := P ⧸ Ideal.span {f}
  let r : σ →₀ P := (mvPolynomialBasis k σ).repr (KaehlerDifferential.D k P f)
  have hDf (D : Derivation k P B) : D f = r.sum fun i p ↦ p • D (X i) := by
    rw [(Derivation.liftKaehlerDifferential_comp_D D f).symm,
      ← (mvPolynomialBasis k σ).linearCombination_repr (KaehlerDifferential.D k P f),
      Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun i _ ↦ by
      rw [LinearMap.map_smul, mvPolynomialBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
  ext b; constructor
  · rintro ⟨D, rfl⟩; dsimp only [Finsupp.sum] at hDf ⊢; rw [hDf]
    refine Submodule.sum_mem (Ideal.map (Ideal.Quotient.mk (Ideal.span {f})) f.jacobianIdeal)
      fun i _ ↦ ?_
    rw [mvPolynomialBasis_repr_apply k σ f i, poly_quotient_smul, mul_comm]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (RingTheory.derivation_mem_jacobianIdeal _ f i))
  · intro hb
    have hspan : Ideal.map (Ideal.Quotient.mk (Ideal.span {f})) f.jacobianIdeal =
        Ideal.span (Set.range fun i : σ ↦ Ideal.Quotient.mk (Ideal.span {f}) (pderiv i f)) := by
      change Ideal.map _ (RingTheory.jacobianIdeal _ f) = _
      rw [RingTheory.jacobianIdeal_def, Ideal.map_span, ← Set.range_comp]; rfl
    have hmem : b ∈ Submodule.span B (Set.range fun i : σ ↦
        Ideal.Quotient.mk (Ideal.span {f}) (pderiv i f)) := by
      change b ∈ Ideal.span _; rwa [← hspan]
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine ⟨mkDerivation k c, ?_⟩; dsimp only [Finsupp.sum] at hDf ⊢; rw [hDf]
    have h1 : ∑ i ∈ r.support, r i • (mkDerivation k c) (X i) =
        ∑ i ∈ r.support ∪ c.support, pderiv i f • c i := by
      rw [Finset.sum_subset Finset.subset_union_left]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [mvPolynomialBasis_repr_apply, mkDerivation_X]
      · exact fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    have h2 : ∑ i ∈ c.support, c i • Ideal.Quotient.mk (Ideal.span {f}) (pderiv i f) =
        ∑ i ∈ r.support ∪ c.support, pderiv i f • c i := by
      rw [Finset.sum_subset Finset.subset_union_right]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, poly_quotient_smul, mul_comm]
      · exact fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    rw [h1, h2]

private noncomputable abbrev polyQuotientExtension (J : Ideal (MvPolynomial σ k)) :
    Algebra.Extension k (MvPolynomial σ k ⧸ J) where
  Ring := MvPolynomial σ k
  σ := Function.surjInv Ideal.Quotient.mk_surjective
  algebraMap_σ := Function.surjInv_eq Ideal.Quotient.mk_surjective

private noncomputable def polyQuotientCotangentEquiv (J : Ideal (MvPolynomial σ k)) :
    (polyQuotientExtension J).Cotangent ≃ₗ[MvPolynomial σ k ⧸ J] J.Cotangent :=
  let P := MvPolynomial σ k; let K₀ : Ideal P := RingHom.ker (algebraMap P (P ⧸ J))
  let e₀ : K₀.Cotangent ≃ₗ[P] J.Cotangent := Ideal.Cotangent.equivOfEq K₀ J Ideal.mk_ker
  { toFun c := e₀ c.val, invFun c := Algebra.Extension.Cotangent.of (e₀.symm c)
    left_inv c := by ext; exact e₀.symm_apply_apply c.val, right_inv := e₀.apply_symm_apply
    map_add' c₁ c₂ := map_add e₀ c₁.val c₂.val
    map_smul' b c := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hsmul :
          ((Ideal.Quotient.mk J r • c).val : K₀.Cotangent) = r • (c.val : K₀.Cotangent) := by
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
        exact Algebra.Extension.Cotangent.val_smul' (P := polyQuotientExtension J) r c
      exact (congrArg e₀ hsmul).trans (e₀.map_smul r c.val) }

private noncomputable def polyHypersurfaceDualCotangentEquiv {f : MvPolynomial σ k}
    (hf : IsRegular f) :
    ((polyQuotientExtension (Ideal.span {f})).Cotangent →ₗ[MvPolynomial σ k ⧸ Ideal.span {f}]
        (MvPolynomial σ k ⧸ Ideal.span {f})) ≃ₗ[MvPolynomial σ k ⧸ Ideal.span {f}]
      (MvPolynomial σ k ⧸ Ideal.span {f}) :=
  let B := MvPolynomial σ k ⧸ Ideal.span {f}
  let eCot : B ≃ₗ[B] (polyQuotientExtension (Ideal.span {f})).Cotangent :=
    (PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular hf).trans
      (polyQuotientCotangentEquiv (Ideal.span {f})).symm
  (eCot.symm.arrowCongr (LinearEquiv.refl B B)).trans (LinearMap.ringLmapEquivSelf B B B)

private lemma polyHypersurfaceDualCotangentEquiv_cotangentComplexDual {f : MvPolynomial σ k}
    (hf : IsRegular f)
    (β : (polyQuotientExtension (Ideal.span {f})).CotangentSpace
        →ₗ[MvPolynomial σ k ⧸ Ideal.span {f}] (MvPolynomial σ k ⧸ Ideal.span {f})) :
    polyHypersurfaceDualCotangentEquiv hf
        (PaperLib.Algebra.Extension.cotangentComplexDual
          (polyQuotientExtension (Ideal.span {f})) β) =
      PaperLib.Algebra.Extension.cotangentSpaceDualEquivDerivation
        (polyQuotientExtension (Ideal.span {f})) β f := by
  have happ (α : (polyQuotientExtension (Ideal.span {f})).Cotangent
      →ₗ[MvPolynomial σ k ⧸ Ideal.span {f}] (MvPolynomial σ k ⧸ Ideal.span {f})) :
      polyHypersurfaceDualCotangentEquiv hf α =
        α (Algebra.Extension.Cotangent.mk
          ⟨f, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)⟩) := by
    change α ((polyQuotientCotangentEquiv (Ideal.span {f})).symm
      (PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular hf 1)) = _
    rw [PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular_one]; rfl
  rw [happ, PaperLib.Algebra.Extension.cotangentComplexDual_apply,
    Algebra.Extension.cotangentComplex_mk,
    PaperLib.Algebra.Extension.cotangentSpaceDualEquivDerivation_apply]

private lemma map_range_cotangentComplexDual_eq_map_jacobianIdeal {f : MvPolynomial σ k}
    (hf : IsRegular f) :
    (LinearMap.range (PaperLib.Algebra.Extension.cotangentComplexDual
        (polyQuotientExtension (Ideal.span {f}))
        (M := MvPolynomial σ k ⧸ Ideal.span {f}))).map
      (polyHypersurfaceDualCotangentEquiv hf).toLinearMap =
      (MvPolynomial.jacobianIdeal f).map (Ideal.Quotient.mk (Ideal.span {f})) := by
  let extF := polyQuotientExtension (Ideal.span {f}); let B := MvPolynomial σ k ⧸ Ideal.span {f}
  ext b; constructor
  · rintro ⟨α, ⟨β, rfl⟩, rfl⟩
    change polyHypersurfaceDualCotangentEquiv hf
      (PaperLib.Algebra.Extension.cotangentComplexDual extF β) ∈ _
    rw [polyHypersurfaceDualCotangentEquiv_cotangentComplexDual]
    rw [← SetLike.mem_coe, ← range_derivation_apply_eq_map_jacobianIdeal]
    exact ⟨PaperLib.Algebra.Extension.cotangentSpaceDualEquivDerivation extF β, rfl⟩
  · intro hb
    have hmem : b ∈ Set.range (fun D : Derivation k (MvPolynomial σ k) B ↦ D f) := by
      rwa [range_derivation_apply_eq_map_jacobianIdeal]
    obtain ⟨D, rfl⟩ := hmem
    let β := (PaperLib.Algebra.Extension.cotangentSpaceDualEquivDerivation extF).symm D
    refine ⟨PaperLib.Algebra.Extension.cotangentComplexDual extF β, ⟨β, rfl⟩, ?_⟩
    change polyHypersurfaceDualCotangentEquiv hf
      (PaperLib.Algebra.Extension.cotangentComplexDual extF β) = D f
    rw [polyHypersurfaceDualCotangentEquiv_cotangentComplexDual]
    exact DFunLike.congr_fun
      ((PaperLib.Algebra.Extension.cotangentSpaceDualEquivDerivation extF).apply_symm_apply D) f

/-- **Hypersurface `T^1`–Tjurina isomorphism**: for any commutative ring $k$, variable index type
$\sigma$, and regular polynomial $f \in k[X_i : i \in \sigma]$ (`IsRegular f`), the first-order
cotangent module $T^1(B/k, B)$ of $B = k[X_i] / (f)$ is canonically $B$-linearly isomorphic to
the polynomial Tjurina algebra $T_\partial(f) = k[X_i] / ((f) + J_\partial(f))$. -/
noncomputable def hypersurfaceCotangentT1EquivTjurina {f : MvPolynomial σ k} (hf : IsRegular f) :
    Algebra.IntrinsicCotangentT1 k (MvPolynomial σ k ⧸ Ideal.span {f})
      ≃ₗ[MvPolynomial σ k ⧸ Ideal.span {f}] MvPolynomial.TjurinaAlgebra f :=
  let extF := polyQuotientExtension (Ideal.span {f}); let B := MvPolynomial σ k ⧸ Ideal.span {f}
  have : Algebra.FormallySmooth k extF.Ring :=
    inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial σ k))
  let eEval := polyHypersurfaceDualCotangentEquiv hf
  let R := LinearMap.range (PaperLib.Algebra.Extension.cotangentComplexDual extF (M := B))
  let Jbar : Ideal B := (MvPolynomial.jacobianIdeal f).map (Ideal.Quotient.mk (Ideal.span {f}))
  ((PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal extF (M := B)).symm.trans
    ((Submodule.Quotient.equiv R (R.map eEval.toLinearMap) eEval rfl).trans
      (Submodule.quotEquivOfEq _ Jbar
        (map_range_cotangentComplexDual_eq_map_jacobianIdeal hf)))).trans
    (RingTheory.quotMapJacobianEquivTjurina _ f)

/-- The inverse of `hypersurfaceCotangentT1EquivTjurina hf` sends the Tjurina class of
$b \in k[X_i] / (f)$ to the base-ring restriction to $k$ of the principal extension class
associated to $b$ in $\mathrm{Exal}_{k[X_i]}(B, B)$. -/
@[simp, grind =] theorem hypersurfaceCotangentT1EquivTjurina_symm_quotientSpanToTjurina
    {f : MvPolynomial σ k} (hf : IsRegular f) (b : MvPolynomial σ k ⧸ Ideal.span {f}) :
    (hypersurfaceCotangentT1EquivTjurina hf).symm
        (RingTheory.quotientSpanToTjurina (MvPolynomial.pderiv (R := k)) f b) =
      PaperLib.Exal.restrictScalars k
        ((PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular hf).symm b) := by
  let P := MvPolynomial σ k; let J : Ideal P := Ideal.span {f}; let B := P ⧸ J
  let extF := polyQuotientExtension J
  have : Algebra.FormallySmooth k extF.Ring :=
    inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial σ k))
  let eEval := polyHypersurfaceDualCotangentEquiv hf
  let β : J.Cotangent →ₗ[B] B :=
    LinearMap.toSpanSingleton B B b ∘ₗ
      (PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular hf).symm.toLinearMap
  have hβ_eval : eEval.symm b = β.comp (polyQuotientCotangentEquiv J).toLinearMap := by
    ext c; rfl
  have hlhs : (hypersurfaceCotangentT1EquivTjurina hf).symm
      (RingTheory.quotientSpanToTjurina (MvPolynomial.pderiv (R := k)) f b) =
      PaperLib.SquareZeroExtension.generalExtensionClass
        ((PaperLib.Algebra.Extension.infinitesimalSquareZero extF).pushout (eEval.symm b)) := by
    rw [LinearEquiv.symm_apply_eq, ← PaperLib.Algebra.Extension.exalClassifyingMap_apply extF,
      ← PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal_mk extF]
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    let R := LinearMap.range (PaperLib.Algebra.Extension.cotangentComplexDual extF (M := B))
    let Jbar : Ideal B := (MvPolynomial.jacobianIdeal f).map (Ideal.Quotient.mk J)
    change RingTheory.quotientSpanToTjurina (MvPolynomial.pderiv (R := k)) f
        (Ideal.Quotient.mk J p) =
      RingTheory.quotMapJacobianEquivTjurina (MvPolynomial.pderiv (R := k)) f
        (Submodule.quotEquivOfEq _ Jbar (map_range_cotangentComplexDual_eq_map_jacobianIdeal hf)
          (Submodule.Quotient.equiv R (R.map eEval.toLinearMap) eEval rfl
            ((PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal extF (M := B)).symm
              (PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal extF (M := B)
                (Submodule.Quotient.mk (eEval.symm (Ideal.Quotient.mk J p)))))))
    rw [LinearEquiv.symm_apply_apply]
    change RingTheory.quotientSpanToTjurina (MvPolynomial.pderiv (R := k)) f
        (Ideal.Quotient.mk J p) =
      RingTheory.quotMapJacobianEquivTjurina (MvPolynomial.pderiv (R := k)) f
        (Ideal.Quotient.mk _ (eEval (eEval.symm (Ideal.Quotient.mk J p))))
    rw [eEval.apply_symm_apply, RingTheory.quotientSpanToTjurina_mk,
      RingTheory.quotMapJacobianEquivTjurina_mk]
  have hrhs : PaperLib.Exal.restrictScalars k
      ((PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular hf).symm b) =
      PaperLib.SquareZeroExtension.generalExtensionClass
        (PaperLib.SquareZeroExtension.restrictScalars k
          ((PaperLib.Ideal.cotangentSquareZero J).pushout β)) := by
    rw [PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular_symm_apply hf b]
    generalize (PaperLib.Ideal.cotangentSquareZero J).pushout β = F
    rw [PaperLib.SquareZeroExtension.generalExtensionClass_def,
      PaperLib.Exal.restrictScalars_extensionClass,
      ← PaperLib.SquareZeroExtension.generalExtensionClass_eq_extensionClass]
    refine PaperLib.SquareZeroExtension.generalExtensionClass_eq_of_algHom
      { toRingHom := ((PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k F).symm.toRingHom
          |>.comp (PaperLib.SquareZeroExtension.shrinkAlgEquiv F).toRingHom).comp
            (PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k
              (PaperLib.SquareZeroExtension.shrink F)).toRingHom
        commutes' a :=
          (PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k F).injective <| by simp }
      (fun x ↦ (PaperLib.SquareZeroExtension.restrictScalars_π_symm k F _).trans
        ((PaperLib.SquareZeroExtension.shrink_π_apply F _).symm.trans
          (PaperLib.SquareZeroExtension.π_restrictScalarsRingEquiv k
            (PaperLib.SquareZeroExtension.shrink F) x)))
      (fun m ↦ by simp)
  rw [hlhs, hrhs, PaperLib.SquareZeroExtension.generalExtensionClass_pushout_eq_iff]
  let K₀ : Ideal P := RingHom.ker (algebraMap P B)
  let eAlg : (P ⧸ K₀ ^ 2) ≃ₐ[k] (P ⧸ J ^ 2) :=
    Ideal.quotientEquivAlgOfEq k (by rw [show K₀ = J from Ideal.mk_ker])
  let g : (PaperLib.Algebra.Extension.infinitesimalSquareZero extF).Ring →ₐ[k]
      (PaperLib.SquareZeroExtension.restrictScalars k
        ((PaperLib.Ideal.cotangentSquareZero J).pushout β)).Ring :=
    { toRingHom := ((PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k
          ((PaperLib.Ideal.cotangentSquareZero J).pushout β)).symm.toRingHom
        |>.comp ((PaperLib.Ideal.cotangentSquareZero J).toPushout β).toRingHom).comp
          eAlg.toRingHom
      commutes' a :=
        (PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k
          ((PaperLib.Ideal.cotangentSquareZero J).pushout β)).injective <| by
        change PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k
          ((PaperLib.Ideal.cotangentSquareZero J).pushout β)
          ((PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k
            ((PaperLib.Ideal.cotangentSquareZero J).pushout β)).symm
            ((PaperLib.Ideal.cotangentSquareZero J).toPushout β
              (algebraMap P (PaperLib.Ideal.cotangentSquareZero J).Ring (algebraMap k P a)))) = _
        rw [RingEquiv.apply_symm_apply, AlgHom.commutes,
          PaperLib.SquareZeroExtension.restrictScalarsRingEquiv_algebraMap] }
  refine ⟨g, fun z ↦ ?_, fun c ↦ ?_⟩
  · let z' : P ⧸ K₀ ^ 2 := z; obtain ⟨r, hz⟩ := Ideal.Quotient.mk_surjective z'
    change (PaperLib.SquareZeroExtension.restrictScalars k
        ((PaperLib.Ideal.cotangentSquareZero J).pushout β)).π
      ((PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k
        ((PaperLib.Ideal.cotangentSquareZero J).pushout β)).symm
        ((PaperLib.Ideal.cotangentSquareZero J).toPushout β (eAlg z'))) =
      (PaperLib.Algebra.Extension.infinitesimalSquareZero extF).π z'
    rw [PaperLib.SquareZeroExtension.restrictScalars_π_symm, ← hz]
    exact (PaperLib.Ideal.cotangentSquareZero J).π_toPushout β (Ideal.Quotient.mk (J ^ 2) r)
  · obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
    rw [hβ_eval]
    change (PaperLib.SquareZeroExtension.restrictScalarsRingEquiv k
        ((PaperLib.Ideal.cotangentSquareZero J).pushout β)).symm
      ((PaperLib.Ideal.cotangentSquareZero J).toPushout β
        ((PaperLib.Ideal.cotangentSquareZero J).ι
          (J.toCotangent ⟨x.val, Ideal.Quotient.eq_zero_iff_mem.1 x.property⟩))) = _
    rw [(PaperLib.Ideal.cotangentSquareZero J).toPushout_ι,
      PaperLib.SquareZeroExtension.restrictScalarsRingEquiv_symm_ι]
    rfl

/-- Evaluating `(hypersurfaceCotangentT1EquivTjurina hf).symm` on the Tjurina class of a polynomial
$p \in k[X_i : i \in \sigma]$. -/
@[simp, grind =] theorem hypersurfaceCotangentT1EquivTjurina_symm_mkTjurina
    {f : MvPolynomial σ k} (hf : IsRegular f) (p : MvPolynomial σ k) :
    (hypersurfaceCotangentT1EquivTjurina hf).symm
        (RingTheory.mkTjurina (MvPolynomial.pderiv (R := k)) f p) =
      PaperLib.Exal.restrictScalars k
        ((PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular hf).symm
          (Ideal.Quotient.mk (Ideal.span {f}) p)) := by
  rw [← RingTheory.quotientSpanToTjurina_mk (MvPolynomial.pderiv (R := k)) f p,
    hypersurfaceCotangentT1EquivTjurina_symm_quotientSpanToTjurina]

/-- Forward characterization of `hypersurfaceCotangentT1EquivTjurina`: on the base-ring restriction
of any $k[X_i]$-extension class $x \in \mathrm{Exal}_{k[X_i]}(B, B)$, it agrees with the quotient
map $B \twoheadrightarrow T_\partial(f)$ applied to the principal evaluation of $x$. -/
@[simp, grind =] theorem hypersurfaceCotangentT1EquivTjurina_restrictScalars
    {f : MvPolynomial σ k} (hf : IsRegular f)
    (x : TauCeti.Exal (MvPolynomial σ k) (MvPolynomial σ k ⧸ Ideal.span {f})
      (MvPolynomial σ k ⧸ Ideal.span {f})) :
    hypersurfaceCotangentT1EquivTjurina hf (PaperLib.Exal.restrictScalars k x) =
      RingTheory.quotientSpanToTjurina (MvPolynomial.pderiv (R := k)) f
        (PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular hf x) := by
  have h := hypersurfaceCotangentT1EquivTjurina_symm_quotientSpanToTjurina hf
    (PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular hf x)
  rw [LinearEquiv.symm_apply_apply] at h
  exact (congrArg (hypersurfaceCotangentT1EquivTjurina hf) h.symm).trans
    ((hypersurfaceCotangentT1EquivTjurina hf).apply_symm_apply _)

/-- Base $k$-linear restriction of `hypersurfaceCotangentT1EquivTjurina`. -/
noncomputable def hypersurfaceCotangentT1EquivTjurinaScalars {f : MvPolynomial σ k}
    (hf : IsRegular f) :
    Algebra.IntrinsicCotangentT1 k (MvPolynomial σ k ⧸ Ideal.span {f})
      ≃ₗ[k] MvPolynomial.TjurinaAlgebra f :=
  (hypersurfaceCotangentT1EquivTjurina hf).restrictScalars k

/-- Applying `MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf` agrees with
`hypersurfaceCotangentT1EquivTjurina hf`. -/
@[simp, grind =] theorem hypersurfaceCotangentT1EquivTjurinaScalars_apply {f : MvPolynomial σ k}
    (hf : IsRegular f)
    (x : Algebra.IntrinsicCotangentT1 k (MvPolynomial σ k ⧸ Ideal.span {f})) :
    hypersurfaceCotangentT1EquivTjurinaScalars hf x =
      hypersurfaceCotangentT1EquivTjurina hf x := (rfl)

/-- Applying `(MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf).symm` agrees with
`(hypersurfaceCotangentT1EquivTjurina hf).symm`. -/
@[simp, grind =] theorem hypersurfaceCotangentT1EquivTjurinaScalars_symm_apply
    {f : MvPolynomial σ k} (hf : IsRegular f) (z : MvPolynomial.TjurinaAlgebra f) :
    (hypersurfaceCotangentT1EquivTjurinaScalars hf).symm z =
      (hypersurfaceCotangentT1EquivTjurina hf).symm z := (rfl)

/-- Over any field $K$, the $K$-module length of $T^1(B/K, B)$ for a regular hypersurface $B =
K[X_i : i \in \sigma] / (f)$ equals its Tjurina number $\tau_\partial(f) \in \mathbb{N} \cup
\{\infty\}$. -/
theorem length_intrinsicCotangentT1_hypersurface {K : Type u} {σ : Type v} [Field K]
    {f : MvPolynomial σ K} (hf : IsRegular f) :
    Module.length K (Algebra.IntrinsicCotangentT1 K (MvPolynomial σ K ⧸ Ideal.span {f})) =
      MvPolynomial.tjurinaNumber f :=
  (hypersurfaceCotangentT1EquivTjurinaScalars hf).length_eq.trans
    (RingTheory.tjurinaNumber_def _ f).symm
end HypersurfaceTjurinaComparison
section HypersurfaceWitnesses
/-- The coordinate hyperplane polynomial $f = X_0 \in k[X_0, X_1]$ over any commutative ring $k$
is a regular element (nonzerodivisor). -/
theorem isRegular_X_zero {k : Type u} [CommRing k] :
    IsRegular (X (0 : Fin 2) : MvPolynomial (Fin 2) k) := MvPolynomial.isRegular_X

/-- For $f = X_0 \in k[X_0, X_1]$ over any `CommRing k`, $((X_0) + J_\partial(X_0)) = \top$. -/
@[simp] theorem tjurinaIdeal_X_zero_eq_top {k : Type u} [CommRing k] :
    MvPolynomial.tjurinaIdeal (X (0 : Fin 2) : MvPolynomial (Fin 2) k) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← pderiv_X_self (0 : Fin 2) (R := k)]
  exact RingTheory.derivation_mem_tjurinaIdeal _ _ 0

/-- **Smooth hyperplane witness**: for $f = X_0 \in k[X_0, X_1]$ over any commutative ring $k$,
$B = k[X_0, X_1] / (X_0)$ has trivial first cotangent module $T^1(B/k, B) = 0$. -/
theorem subsingleton_intrinsicCotangentT1_X_zero {k : Type u} [CommRing k] :
    Subsingleton (Algebra.IntrinsicCotangentT1 k
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) k)})) := by
  have hzero (z : MvPolynomial.TjurinaAlgebra (X (0 : Fin 2) : MvPolynomial (Fin 2) k)) :
      z = 0 := by
    obtain ⟨p, rfl⟩ := RingTheory.mkTjurina_surjective _ _ z
    rw [RingTheory.mkTjurina_eq_zero_iff]
    change p ∈ MvPolynomial.tjurinaIdeal (X (0 : Fin 2) : MvPolynomial (Fin 2) k)
    rw [tjurinaIdeal_X_zero_eq_top]; trivial
  have : Subsingleton (MvPolynomial.TjurinaAlgebra (X (0 : Fin 2) : MvPolynomial (Fin 2) k)) :=
    ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  exact (hypersurfaceCotangentT1EquivTjurina (k := k) isRegular_X_zero).injective.subsingleton

/-- Over a `[Nontrivial]` commutative ring $k$, $k[X_0, X_1] / (X_0)$ is `[Nontrivial]` while its
`IntrinsicCotangentT1` vanishes. -/
theorem nontrivial_quotient_and_subsingleton_intrinsicCotangentT1_X_zero
    {k : Type u} [CommRing k] [Nontrivial k] :
    Nontrivial (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) k)}) ∧
      Subsingleton (Algebra.IntrinsicCotangentT1 k
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) k)})) := by
  refine ⟨⟨⟨0, 1, fun h01 ↦ ?_⟩⟩, subsingleton_intrinsicCotangentT1_X_zero⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h01.symm)
  have hc := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff 0) hq
  have hrhs : (X (0 : Fin 2) * q).coeff 0 = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hz0 : z.1 0 + z.2 0 = 0 := by
      simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hz) 0
    have hX : (X (0 : Fin 2) : MvPolynomial (Fin 2) k).coeff z.1 = 0 := by
      rw [X, coeff_monomial]; exact ite_eq_right_iff.mpr fun heq ↦ by
        have h10 := DFunLike.congr_fun heq 0; simp only [Finsupp.single_eq_same] at h10; omega
    rw [hX, zero_mul]
  rw [coeff_one, hrhs] at hc; exact one_ne_zero hc

/-- For any commutative ring $k$, $X_0^2 \in k[X_0]$ is a regular element (nonzerodivisor). -/
theorem isRegular_X_zero_sq {k : Type u} [CommRing k] :
    IsRegular ((X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2) :=
  (MvPolynomial.isRegular_X (n := (0 : Fin 1))).pow 2

private lemma fin1_finsupp_ext {d₁ d₂ : Fin 1 →₀ ℕ} (h : d₁ 0 = d₂ 0) : d₁ = d₂ :=
  Finsupp.ext fun j ↦ by fin_cases j; exact h

private noncomputable def liftTjurinaLinear {k A σ M : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [AddCommGroup M] [Module k M] (D : σ → Derivation k A A) (f : A)
    (φ : A →ₗ[k] M) (hφ : ∀ a ∈ RingTheory.tjurinaIdeal D f, φ a = 0) :
    RingTheory.TjurinaAlgebra D f →ₗ[k] M :=
  ((RingTheory.mkTjurina D f).toLinearMap.liftOfSurjective (RingTheory.mkTjurina_surjective D f))
    ⟨φ, fun a ha ↦ hφ a (RingTheory.mkTjurina_eq_zero_iff.mp ha)⟩

private lemma liftTjurinaLinear_mkTjurina {k A σ M : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [AddCommGroup M] [Module k M] (D : σ → Derivation k A A) (f : A)
    (φ : A →ₗ[k] M) (hφ : ∀ a ∈ RingTheory.tjurinaIdeal D f, φ a = 0) (a : A) :
    liftTjurinaLinear D f φ hφ (RingTheory.mkTjurina D f a) = φ a :=
  LinearMap.equivOfSurjective_apply (RingTheory.mkTjurina_surjective D f) _

private lemma mem_tjurinaIdeal_X_zero_sq_iff {k : Type u} [Field k]
    {P : MvPolynomial (Fin 1) k} :
    P ∈ MvPolynomial.tjurinaIdeal ((X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2) ↔
      P.coeff 0 = 0 ∧ ((2 : k) = 0 → P.coeff (Finsupp.single 0 1) = 0) := by
  let f : MvPolynomial (Fin 1) k := X 0 ^ 2
  have hpd : pderiv (0 : Fin 1) f = C (2 : k) * X 0 := by
    rw [pderiv_pow, pderiv_X_self, mul_one, ← C_eq_natCast]; simp
  let S : Set (MvPolynomial (Fin 1) k) :=
    {Q | Q.coeff 0 = 0 ∧ ((2 : k) = 0 → Q.coeff (Finsupp.single 0 1) = 0)}
  let J₀ : Ideal (MvPolynomial (Fin 1) k) :=
    { carrier := S, zero_mem' := ⟨by simp, fun _ ↦ by simp⟩
      add_mem' := fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], fun h2 ↦ by simp [ha.2 h2, hb.2 h2]⟩
      smul_mem' := fun c {q} hq ↦ ⟨by
          rw [smul_eq_mul, coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx0 : x.1 0 + x.2 0 = 0 := by
            simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 0
          rw [fin1_finsupp_ext (by simp; omega : x.2 0 = (0 : Fin 1 →₀ ℕ) 0), hq.1, mul_zero],
        fun h2 ↦ by
          rw [smul_eq_mul, coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx1 : x.1 0 + x.2 0 = 1 := by
            simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 0
          rcases Nat.eq_zero_or_pos (x.2 0) with hx20 | _
          · rw [fin1_finsupp_ext (by simp [hx20] : x.2 0 = (0 : Fin 1 →₀ ℕ) 0), hq.1, mul_zero]
          · rw [fin1_finsupp_ext (by simp; omega : x.2 0 = (Finsupp.single 0 1 : Fin 1 →₀ ℕ) 0),
              hq.2 h2, mul_zero]⟩ }
  refine ⟨fun hP ↦ ?_, fun ⟨hc0, hc1⟩ ↦ ?_⟩
  · have hle : MvPolynomial.tjurinaIdeal f ≤ J₀ := by
      have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (by simp)
      have h02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := Ne.symm (by simp)
      rw [RingTheory.tjurinaIdeal_le_iff]; refine ⟨?_, fun j ↦ ?_⟩
      · change f ∈ S; refine ⟨?_, fun _ ↦ ?_⟩
        · simp [f, X_pow_eq_monomial, coeff_monomial, h02]
        · simp [f, X_pow_eq_monomial, coeff_monomial]
      · rw [Subsingleton.elim j 0, hpd]; change C (2 : k) * X 0 ∈ S
        exact ⟨by simp [X, coeff_C_mul, h01], fun h2 ↦ by simp [h2]⟩
    exact hle hP
  · rw [P.as_sum]; refine Ideal.sum_mem _ fun d hd ↦ ?_
    rcases Nat.lt_trichotomy (d 0) 1 with hd0 | hd1 | hd2
    · rw [fin1_finsupp_ext (by simp; omega : d 0 = (0 : Fin 1 →₀ ℕ) 0)] at hd
      exact absurd hc0 (mem_support_iff.mp hd)
    · have hdeq : d = Finsupp.single 0 1 := fin1_finsupp_ext (by simp [hd1])
      subst hdeq
      by_cases h2 : (2 : k) = 0
      · exact absurd (hc1 h2) (mem_support_iff.mp hd)
      · have hX0 : (X (0 : Fin 1) : MvPolynomial (Fin 1) k) ∈ MvPolynomial.tjurinaIdeal f := by
          have hm := RingTheory.derivation_mem_tjurinaIdeal (MvPolynomial.pderiv (R := k)) f 0
          rw [hpd] at hm; have hmul := Ideal.mul_mem_left _ (C (2 : k)⁻¹) hm
          rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul] at hmul
        rw [show monomial (Finsupp.single (0 : Fin 1) 1) (P.coeff (Finsupp.single 0 1)) =
          C (P.coeff (Finsupp.single 0 1)) * X 0 by rw [X, C_mul_monomial, mul_one]]
        exact Ideal.mul_mem_left _ _ hX0
    · have hle : Finsupp.single (0 : Fin 1) 2 ≤ d := fun j ↦ by
        rw [Subsingleton.elim j 0, Finsupp.single_eq_same]; omega
      rw [show monomial d (P.coeff d) = monomial (d - Finsupp.single 0 2) (P.coeff d) * f by
        rw [show f = monomial (Finsupp.single 0 2) 1 from X_pow_eq_monomial,
          monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]]
      exact Ideal.mul_mem_left _ _ (RingTheory.self_mem_tjurinaIdeal _ f)

private noncomputable def tjurinaXZeroSqEquivOfTwoNeZero {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) :
    MvPolynomial.TjurinaAlgebra ((X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2) ≃ₗ[k] k := by
  let f : MvPolynomial (Fin 1) k := X 0 ^ 2; let D := MvPolynomial.pderiv (R := k) (σ := Fin 1)
  let desc := liftTjurinaLinear D f (lcoeff k 0) fun _ hp ↦ (mem_tjurinaIdeal_X_zero_sq_iff.mp hp).1
  have hdesc (a) : desc (RingTheory.mkTjurina D f a) = lcoeff k 0 a :=
    liftTjurinaLinear_mkTjurina D f _ _ a
  let inv := (RingTheory.mkTjurina D f).toLinearMap.comp (Algebra.linearMap k _)
  refine LinearEquiv.ofLinearMap desc inv (LinearMap.ext fun c ↦ ?_) (LinearMap.ext fun z ↦ ?_)
  · change desc (RingTheory.mkTjurina D f (C c)) = c; rw [hdesc]; simp
  · obtain ⟨p, rfl⟩ := RingTheory.mkTjurina_surjective _ f z
    change RingTheory.mkTjurina D f (C (desc (RingTheory.mkTjurina D f p))) =
      RingTheory.mkTjurina D f p
    rw [hdesc, eq_comm, ← sub_eq_zero, ← map_sub, RingTheory.mkTjurina_eq_zero_iff]
    exact mem_tjurinaIdeal_X_zero_sq_iff.mpr ⟨by simp, fun h20 ↦ absurd h20 h2⟩

private noncomputable def tjurinaXZeroSqEquivOfTwoEqZero {k : Type u} [Field k] (h2 : (2 : k) = 0) :
    MvPolynomial.TjurinaAlgebra ((X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2) ≃ₗ[k] k × k := by
  let f : MvPolynomial (Fin 1) k := X 0 ^ 2; let D := MvPolynomial.pderiv (R := k) (σ := Fin 1)
  let c01 := LinearMap.prod (lcoeff k 0) (lcoeff k (Finsupp.single (0 : Fin 1) 1))
  let desc := liftTjurinaLinear D f c01 fun _ hp ↦
    Prod.ext (mem_tjurinaIdeal_X_zero_sq_iff.mp hp).1 ((mem_tjurinaIdeal_X_zero_sq_iff.mp hp).2 h2)
  have hdesc (a) : desc (RingTheory.mkTjurina D f a) = c01 a := liftTjurinaLinear_mkTjurina ..
  let invPoly : k × k →ₗ[k] MvPolynomial (Fin 1) k :=
    { toFun ab := C ab.1 + C ab.2 * X 0, map_add' _ _ := by simp [map_add, add_mul]; ring
      map_smul' _ _ := by simp [Algebra.smul_def, mul_add, mul_assoc] }
  let inv := (RingTheory.mkTjurina D f).toLinearMap.comp invPoly
  have hneq : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by simpa using DFunLike.congr_fun h 0
  refine LinearEquiv.ofLinearMap desc inv (LinearMap.ext fun ⟨a, b⟩ ↦ ?_) (LinearMap.ext fun z ↦ ?_)
  · change desc (RingTheory.mkTjurina D f (C a + C b * X 0)) = (a, b)
    rw [hdesc]; ext <;> simp [c01, X, coeff_C_mul, hneq]
  · obtain ⟨p, rfl⟩ := RingTheory.mkTjurina_surjective _ f z
    change RingTheory.mkTjurina D f (C (desc (RingTheory.mkTjurina D f p)).1 +
      C (desc (RingTheory.mkTjurina D f p)).2 * X 0) = RingTheory.mkTjurina D f p
    rw [hdesc, eq_comm, ← sub_eq_zero, ← map_sub, RingTheory.mkTjurina_eq_zero_iff]
    exact mem_tjurinaIdeal_X_zero_sq_iff.mpr
      ⟨by simp [c01, X, coeff_C_mul, hneq], fun _ ↦ by simp [c01, X, coeff_C_mul]⟩

/-- **Singular double-point witness**: over any field $k$, $T^1(k[X_0]/(X_0^2)/k)$ is nontrivial. -/
theorem nontrivial_intrinsicCotangentT1_X_zero_sq {k : Type u} [Field k] :
    Nontrivial (Algebra.IntrinsicCotangentT1 k
      (MvPolynomial (Fin 1) k ⧸ Ideal.span {((X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2)})) := by
  by_cases h2 : (2 : k) = 0
  · exact ((hypersurfaceCotangentT1EquivTjurinaScalars (k := k) isRegular_X_zero_sq).trans
      (tjurinaXZeroSqEquivOfTwoEqZero h2)).symm.injective.nontrivial
  · exact ((hypersurfaceCotangentT1EquivTjurinaScalars (k := k) isRegular_X_zero_sq).trans
      (tjurinaXZeroSqEquivOfTwoNeZero h2)).symm.injective.nontrivial

/-- Over any field $k$ with $(2 : k) \neq 0$, $B = k[X_0] / (X_0^2)$ satisfies $\dim_k T^1(B/k,
B) = 1$. -/
theorem finrank_intrinsicCotangentT1_X_zero_sq_of_two_ne_zero {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) : Module.finrank k (Algebra.IntrinsicCotangentT1 k
      (MvPolynomial (Fin 1) k ⧸ Ideal.span {((X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2)})) = 1 :=
  ((hypersurfaceCotangentT1EquivTjurinaScalars isRegular_X_zero_sq).trans
    (tjurinaXZeroSqEquivOfTwoNeZero h2)).finrank_eq.trans (Module.finrank_self k)

/-- Over any field $k$ with $(2 : k) = 0$, $B = k[X_0] / (X_0^2)$ has $\dim_k T^1(B/k, B) = 2$. -/
theorem finrank_intrinsicCotangentT1_X_zero_sq_of_two_eq_zero {k : Type u} [Field k]
    (h2 : (2 : k) = 0) : Module.finrank k (Algebra.IntrinsicCotangentT1 k
      (MvPolynomial (Fin 1) k ⧸ Ideal.span {((X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ 2)})) = 2 :=
  by rw [((hypersurfaceCotangentT1EquivTjurinaScalars isRegular_X_zero_sq).trans
    (tjurinaXZeroSqEquivOfTwoEqZero h2)).finrank_eq, Module.finrank_prod, Module.finrank_self]
end HypersurfaceWitnesses
end MvPolynomial
