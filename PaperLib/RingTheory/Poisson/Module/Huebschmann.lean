module

public import PaperLib.RingTheory.Poisson.Module.Basic
public import PaperLib.RingTheory.Poisson.Module.Cotangent

/-!
# Lie–Rinehart Modules and Huebschmann's Module Equivalence

Building on `PaperLib.RingTheory.Poisson.Module.Basic` and
`PaperLib.RingTheory.Poisson.Module.Cotangent`, this module defines Lie–Rinehart module
representations (`LieRinehartAlgebra.IsModule`), constructs Huebschmann's canonical equivalence
`LinearMap.IsPoissonBracket.cotangentLieRinehartModuleEquiv` between Lie–Rinehart module structures
over the cotangent Lie–Rinehart algebra `hB.CotangentLieRinehart` and Poisson module structures
over `(P, B)`, and provides `[Nontrivial R]` positive and negative separation witnesses over the
Heisenberg Lie–Poisson algebra.

## Main declarations

- `LieRinehartAlgebra.IsModule`, `LieRinehartAlgebra.isModule_iff`,
  `LieRinehartAlgebra.IsModule.map_smul_apply`, `LieRinehartAlgebra.IsModule.leibniz_smul`.
- `LinearMap.IsPoissonBracket.cotangentLieRinehartModuleEquiv`,
  `LinearMap.IsPoissonBracket.cotangentLieRinehartModuleEquiv_apply`,
  `LinearMap.IsPoissonBracket.cotangentLieRinehartModuleEquiv_symm_apply`.
- `LinearMap.exists_isModule_and_exists_not_isModule_heisenberg`.
-/

public section

open scoped LieRinehartAlgebra

/-! ### Lie–Rinehart modules and Huebschmann's module equivalence -/

namespace LieRinehartAlgebra
section Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R A L : Type*) [CommRing R] [CommRing A] [LieRing L] [LieAlgebra R L]
  [Module A L] [LieRingModule L A]

/-- A representation `ρ : L →ₗ⁅R⁆ Module.End R M` of `(A, L)` on an `A`-module `M` is a
Lie–Rinehart module structure if `ρ` is `A`-linear and satisfies the anchor Leibniz rule. -/
def IsModule {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    (ρ : L →ₗ⁅R⁆ Module.End R M) : Prop :=
  (∀ (a : A) (x : L) (m : M), ρ (a • x) m = a • ρ x m) ∧
    (∀ (x : L) (a : A) (m : M), ρ x (a • m) = ⁅x, a⁆ • m + a • ρ x m)

/-- Characterizes a Lie–Rinehart module representation by `A`-linearity and the anchor Leibniz
rule. -/
@[grind =]
theorem isModule_iff {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    (ρ : L →ₗ⁅R⁆ Module.End R M) :
    IsModule R A L ρ ↔ (∀ (a : A) (x : L) (m : M), ρ (a • x) m = a • ρ x m) ∧
      (∀ (x : L) (a : A) (m : M), ρ x (a • m) = ⁅x, a⁆ • m + a • ρ x m) := Iff.rfl

variable {R A L}

/-- `A`-linearity `ρ (a • x) m = a • ρ x m` of a Lie–Rinehart module action. -/
theorem IsModule.map_smul_apply {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    {ρ : L →ₗ⁅R⁆ Module.End R M} (hρ : IsModule R A L ρ) (a : A) (x : L) (m : M) :
    ρ (a • x) m = a • ρ x m := hρ.1 a x m

/-- Anchor Leibniz rule `ρ x (a • m) = ⁅x, a⁆ • m + a • ρ x m` of a Lie–Rinehart module action. -/
theorem IsModule.leibniz_smul {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    {ρ : L →ₗ⁅R⁆ Module.End R M} (hρ : IsModule R A L ρ) (x : L) (a : A) (m : M) :
    ρ x (a • m) = ⁅x, a⁆ • m + a • ρ x m := hρ.2 x a m
end Module
end LieRinehartAlgebra

namespace LinearMap
section HuebschmannEquivalence
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P}

@[elab_as_elim]
private lemma kaehler_span_induction {p : Ω[P⁄R] → Prop} (ω : Ω[P⁄R])
    (hD : ∀ f : P, p (KaehlerDifferential.D R P f)) (h0 : p 0)
    (hadd : ∀ x y : Ω[P⁄R], p x → p y → p (x + y))
    (hsmul : ∀ (a : P) (x : Ω[P⁄R]), p x → p (a • x)) : p ω := by
  have hmem : ω ∈ Submodule.span P (Set.range (KaehlerDifferential.D R P)) := by
    rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
  refine Submodule.span_induction (fun _ h ↦ ?_) h0 (fun x y _ _ ↦ hadd x y)
    (fun a x _ ↦ hsmul a x) hmem
  rcases h with ⟨f, rfl⟩; exact hD f

private lemma map_koszulBracket_of_D {L : Type*} [LieRing L] [Module P L]
    (hB : B.IsPoissonBracket) (F : Ω[P⁄R] →ₗ[P] L)
    (hleib : ∀ (u v : Ω[P⁄R]) (c : P),
      ⁅F u, c • F v⁆ = c • ⁅F u, F v⁆ + (hB.cotangentAnchor u c) • F v)
    (hgen : ∀ f g : P, F (KaehlerDifferential.D R P (B f g)) =
      ⁅F (KaehlerDifferential.D R P f), F (KaehlerDifferential.D R P g)⁆)
    (α β : Ω[P⁄R]) : F (hB.koszulBracket α β) = ⁅F α, F β⁆ := by
  have hleft : ∀ (f : P) (ω : Ω[P⁄R]),
      F (hB.koszulBracket (KaehlerDifferential.D R P f) ω) =
        ⁅F (KaehlerDifferential.D R P f), F ω⁆ := fun f ω ↦ by
    induction ω using kaehler_span_induction with
    | hD g => rw [hB.koszulBracket_D_D, hgen f g]
    | h0 => simp
    | hadd _ _ ih₁ ih₂ => simp only [map_add, lie_add, ih₁, ih₂]
    | hsmul _ _ ih =>
      rw [hB.koszulBracket_leibniz_smul_right, map_add, LinearMap.map_smul, LinearMap.map_smul,
        LinearMap.map_smul, hleib, ih]
  induction α using kaehler_span_induction with
  | hD f => exact hleft f β
  | h0 => simp
  | hadd _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, add_lie, ih₁, ih₂]
  | hsmul c x ih =>
    rw [hB.koszulBracket_skew (c • x) β, hB.koszulBracket_leibniz_smul_right, map_neg, map_add,
      LinearMap.map_smul, LinearMap.map_smul, hB.koszulBracket_skew β x, map_neg, ih,
      ← lie_skew (F (c • x)) (F β), LinearMap.map_smul, hleib, ← lie_skew (F x) (F β)]; abel_nf

private noncomputable def pullbackCotangentAction (hB : B.IsPoissonBracket)
    {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : hB.CotangentLieRinehart →ₗ⁅R⁆ Module.End R M) : P →ₗ[R] Module.End R M :=
  ρ.toLinearMap ∘ₗ (hB.toCotangentLieRinehart.restrictScalars R).toLinearMap ∘ₗ
    (KaehlerDifferential.D R P).toLinearMap

private lemma isPoissonModule_pullbackCotangentAction (hB : B.IsPoissonBracket)
    {M : Type*} [AddCommGroup M] [Module R M] [Module P M]
    {ρ : hB.CotangentLieRinehart →ₗ⁅R⁆ Module.End R M}
    (hρ : LieRinehartAlgebra.IsModule R P hB.CotangentLieRinehart ρ) :
    B.IsPoissonModule (pullbackCotangentAction hB ρ) := by
  rw [isPoissonModule_iff]
  refine ⟨fun f g m ↦ ?_, fun f g m ↦ ?_, fun f g m ↦ ?_⟩
  · change (⁅ρ (hB.toCotangentLieRinehart (KaehlerDifferential.D R P f)),
        ρ (hB.toCotangentLieRinehart (KaehlerDifferential.D R P g))⁆) m =
      ρ (hB.toCotangentLieRinehart (KaehlerDifferential.D R P (B f g))) m
    rw [← ρ.map_lie, hB.lie_toCotangentLieRinehart_D]
  · change ρ (hB.toCotangentLieRinehart (KaehlerDifferential.D R P f)) (g • m) = _
    rw [hρ.leibniz_smul, hB.lie_cotangentLieRinehart_apply, hB.toCotangentLieRinehart_apply,
      hB.cotangentAnchor_D, IsPoissonBracket.hamiltonianDerivation_apply]; rfl
  · change ρ (hB.toCotangentLieRinehart (KaehlerDifferential.D R P (f * g))) m = _
    rw [(KaehlerDifferential.D R P).leibniz, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul,
      map_add, LinearMap.add_apply, hρ.map_smul_apply, hρ.map_smul_apply]; rfl

private def poissonModuleAsDerivation {M : Type*} [AddCommGroup M] [Module R M] [Module P M]
    [IsScalarTower R P M] {conn : P →ₗ[R] Module.End R M} (hconn : B.IsPoissonModule conn) :
    Derivation R P (Module.End R M) :=
  Derivation.mk' conn hconn.map_mul

private noncomputable def liftPoissonModuleLinear {M : Type*} [AddCommGroup M] [Module R M]
    [Module P M] [IsScalarTower R P M] (hB : B.IsPoissonBracket) {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) : hB.CotangentLieRinehart →ₗ[P] Module.End R M :=
  (poissonModuleAsDerivation hconn).liftKaehlerDifferential ∘ₗ
    hB.toCotangentLieRinehart.symm.toLinearMap

private lemma liftPoissonModuleLinear_leibniz_smul {M : Type*} [AddCommGroup M] [Module R M]
    [Module P M] [IsScalarTower R P M] (hB : B.IsPoissonBracket) {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) (α : Ω[P⁄R]) (c : P) (m : M) :
    liftPoissonModuleLinear hB hconn (hB.toCotangentLieRinehart α) (c • m) =
      (hB.cotangentAnchor α c) • m +
        c • liftPoissonModuleLinear hB hconn (hB.toCotangentLieRinehart α) m := by
  induction α using kaehler_span_induction with
  | hD f =>
    simp only [liftPoissonModuleLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Derivation.liftKaehlerDifferential_comp_D,
      hB.cotangentAnchor_D, IsPoissonBracket.hamiltonianDerivation_apply]
    exact hconn.leibniz_smul f c m
  | h0 => simp
  | hadd _ _ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, _root_.add_apply, add_smul, smul_add, ih₁, ih₂]; abel
  | hsmul a _ ih =>
    simp only [LinearEquiv.map_smul, LinearMap.map_smul, LinearMap.smul_apply,
      _root_.smul_apply, smul_eq_mul, ih, smul_add, mul_smul, smul_comm c a]

private lemma liftPoissonModuleLinear_koszulBracket {M : Type*} [AddCommGroup M] [Module R M]
    [Module P M] [IsScalarTower R P M] (hB : B.IsPoissonBracket) {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) (α β : Ω[P⁄R]) :
    liftPoissonModuleLinear hB hconn (hB.toCotangentLieRinehart (hB.koszulBracket α β)) =
      ⁅liftPoissonModuleLinear hB hconn (hB.toCotangentLieRinehart α),
        liftPoissonModuleLinear hB hconn (hB.toCotangentLieRinehart β)⁆ :=
  map_koszulBracket_of_D hB (poissonModuleAsDerivation hconn).liftKaehlerDifferential
    (fun u v c ↦ DFunLike.ext _ _ fun m ↦ by
      simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
        LinearMap.add_apply, LinearMap.smul_apply, smul_sub]
      have hl := liftPoissonModuleLinear_leibniz_smul hB hconn u c
        ((poissonModuleAsDerivation hconn).liftKaehlerDifferential v m)
      simp only [liftPoissonModuleLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] at hl
      rw [hl]; abel)
    (fun f g ↦ by
      simp only [Derivation.liftKaehlerDifferential_comp_D]; exact (hconn.commutator f g).symm) α β

private noncomputable def liftPoissonModuleLieHom {M : Type*} [AddCommGroup M] [Module R M]
    [Module P M] [IsScalarTower R P M] (hB : B.IsPoissonBracket) {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) : hB.CotangentLieRinehart →ₗ⁅R⁆ Module.End R M :=
  { (liftPoissonModuleLinear hB hconn).restrictScalars R with
    map_lie' := fun {x y} ↦
      liftPoissonModuleLinear_koszulBracket hB hconn x.ofCotangent y.ofCotangent }

private lemma isModule_liftPoissonModuleLieHom {M : Type*} [AddCommGroup M] [Module R M]
    [Module P M] [IsScalarTower R P M] (hB : B.IsPoissonBracket) {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) :
    LieRinehartAlgebra.IsModule R P hB.CotangentLieRinehart (liftPoissonModuleLieHom hB hconn) :=
  ⟨fun a x m ↦ by
    change liftPoissonModuleLinear hB hconn (a • x) m = a • liftPoissonModuleLinear hB hconn x m
    rw [LinearMap.map_smul, LinearMap.smul_apply],
    fun x a m ↦ liftPoissonModuleLinear_leibniz_smul hB hconn x.ofCotangent a m⟩

/-- **Huebschmann's module equivalence**: pullback along `d : P → Ω[P⁄R]` establishes a canonical
equivalence between Lie–Rinehart module structures on a `P`-module `M` over
`hB.CotangentLieRinehart` and Poisson module structures on `M` over `(P, B)`. -/
noncomputable def IsPoissonBracket.cotangentLieRinehartModuleEquiv (hB : B.IsPoissonBracket)
    (M : Type*) [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M] :
    {ρ : hB.CotangentLieRinehart →ₗ⁅R⁆ Module.End R M //
      LieRinehartAlgebra.IsModule R P hB.CotangentLieRinehart ρ} ≃
      {conn : P →ₗ[R] Module.End R M // B.IsPoissonModule conn} where
  toFun ρ :=
    ⟨pullbackCotangentAction hB ρ.val, isPoissonModule_pullbackCotangentAction hB ρ.property⟩
  invFun conn :=
    ⟨liftPoissonModuleLieHom hB conn.property, isModule_liftPoissonModuleLieHom hB conn.property⟩
  left_inv ρ := by
    ext x m
    let ρP : Ω[P⁄R] →ₗ[P] Module.End R M :=
      { toFun := fun ω ↦ ρ.val (hB.toCotangentLieRinehart ω)
        map_add' := fun _ _ ↦ by simp only [map_add]
        map_smul' := fun a ω ↦ LinearMap.ext fun k ↦
          ρ.property.map_smul_apply a (hB.toCotangentLieRinehart ω) k }
    let dConn := poissonModuleAsDerivation (isPoissonModule_pullbackCotangentAction hB ρ.property)
    have heq : dConn.liftKaehlerDifferential = ρP :=
      Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun f ↦
        LinearMap.ext fun k ↦ by
          change (dConn.liftKaehlerDifferential (KaehlerDifferential.D R P f)) k = _
          rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
    exact LinearMap.congr_fun (LinearMap.congr_fun heq x.ofCotangent) m
  right_inv conn := by
    ext f m
    exact LinearMap.congr_fun
      (Derivation.liftKaehlerDifferential_comp_D (poissonModuleAsDerivation conn.property) f) m

/-- Forward evaluation formula for `IsPoissonBracket.cotangentLieRinehartModuleEquiv`. -/
@[simp, grind =]
theorem IsPoissonBracket.cotangentLieRinehartModuleEquiv_apply (hB : B.IsPoissonBracket)
    {M : Type*} [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
    (ρ : {ρ : hB.CotangentLieRinehart →ₗ⁅R⁆ Module.End R M //
      LieRinehartAlgebra.IsModule R P hB.CotangentLieRinehart ρ}) (f : P) :
    (hB.cotangentLieRinehartModuleEquiv M ρ).val f =
      ρ.val (hB.toCotangentLieRinehart (KaehlerDifferential.D R P f)) := by rfl

/-- Backward evaluation formula for `IsPoissonBracket.cotangentLieRinehartModuleEquiv`. -/
@[simp, grind =]
theorem IsPoissonBracket.cotangentLieRinehartModuleEquiv_symm_apply (hB : B.IsPoissonBracket)
    {M : Type*} [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
    (conn : {conn : P →ₗ[R] Module.End R M // B.IsPoissonModule conn}) (f : P) :
    ((hB.cotangentLieRinehartModuleEquiv M).symm conn).val
      (hB.toCotangentLieRinehart (KaehlerDifferential.D R P f)) = conn.val f :=
  Derivation.liftKaehlerDifferential_comp_D (poissonModuleAsDerivation conn.property) f
end HuebschmannEquivalence

/-! ### `[Nontrivial R]` non-vacuity and separation witnesses -/

section Witnesses
attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Positive and negative `[Nontrivial R]` witnesses for `LieRinehartAlgebra.IsModule` over the
cotangent Lie–Rinehart algebra of the Heisenberg Lie–Poisson algebra. -/
theorem exists_isModule_and_exists_not_isModule_heisenberg :
    let H := SymmetricAlgebra R (TauCeti.heisenberg R)
    let hB : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonBracket :=
      SymmetricAlgebra.isPoissonBracket_liePoissonBracket
    (∃ ρ : hB.CotangentLieRinehart →ₗ⁅R⁆ Module.End R H,
        ρ ≠ 0 ∧ LieRinehartAlgebra.IsModule R H hB.CotangentLieRinehart ρ) ∧
      ∃ ρ : hB.CotangentLieRinehart →ₗ⁅R⁆ Module.End R H,
        ¬ LieRinehartAlgebra.IsModule R H hB.CotangentLieRinehart ρ := by
  intro H hB
  let ρ_reg := (hB.cotangentLieRinehartModuleEquiv H).symm ⟨_, hB.isPoissonModule_self⟩
  refine ⟨⟨ρ_reg.val, fun h0 ↦ ?_, ρ_reg.property⟩, ⟨0, fun h0 ↦ ?_⟩⟩
  · have hxy : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R))
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)) = 0 := by
      have happ := LinearMap.congr_fun
        (hB.cotangentLieRinehartModuleEquiv_symm_apply ⟨_, hB.isPoissonModule_self⟩
          (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)))
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R))
      change (ρ_reg.val _) _ = _ at happ; rw [h0] at happ; exact happ.symm
    exact SymmetricAlgebra.liePoissonBracket_heisenbergX_heisenbergY_ne_zero R hxy
  · exact not_isPoissonModule_heisenberg_zero R
      (hB.cotangentLieRinehartModuleEquiv H ⟨0, h0⟩).property
end Witnesses
end LinearMap
