module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Quotient

/-!
# Isoclinism of Lie Algebras

This module develops the central-quotient commutator pairing and isoclinism equivalence relation
for Lie algebras over an arbitrary commutative ring `R`:

1. **Central-quotient bracket** (`LieAlgebra.centralQuotientBracket`): the well-defined `R`-bilinear
   commutator map `(L ⧸ center R L) →ₗ[R] (L ⧸ center R L) →ₗ[R] derivedSeries R L 1` sending
   `(x + Z(L), y + Z(L))` to `⁅x, y⁆`.
2. **Bundled isoclinisms and equivalence relation** (`LieAlgebra.Isoclinism`,
   `LieAlgebra.AreIsoclinic`): bundled pairs `(toQuotEquiv, toDerivedEquiv)` of `R`-Lie algebra
   isomorphisms `L ⧸ center R L ≃ₗ⁅R⁆ M ⧸ center R M` and
   `derivedSeries R L 1 ≃ₗ⁅R⁆ derivedSeries R M 1` commuting with `centralQuotientBracket`,
   together with reflexivity, symmetry, transitivity, isomorphism invariance (`ofLieEquiv`), and
   stabilization by abelian direct factors (`prodAbelian`).

## Main declarations

* `LieAlgebra.centralQuotientBracket`, `LieAlgebra.centralQuotientBracket_mk`,
  `LieAlgebra.centralQuotientBracket_self`.
* `LieAlgebra.Isoclinism`, `LieAlgebra.AreIsoclinic`, `LieAlgebra.areIsoclinic_def`,
  `LieAlgebra.areIsoclinic_iff`.
* `LieAlgebra.Isoclinism.refl`, `LieAlgebra.Isoclinism.symm`, `LieAlgebra.Isoclinism.trans`,
  `LieAlgebra.Isoclinism.ofLieEquiv`, `LieAlgebra.Isoclinism.prodAbelian`.
* `LieAlgebra.AreIsoclinic.refl`, `LieAlgebra.AreIsoclinic.symm`,
  `LieAlgebra.AreIsoclinic.trans`, `LieAlgebra.AreIsoclinic.of_lieEquiv`,
  `LieAlgebra.AreIsoclinic.prodAbelian`.

## References

* Pradeep K. Rai, *Bogomolov multiplier of Lie algebras*, arXiv:2301.01963 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

/-! ### Central-Quotient Bracket and Isoclinism of Lie Algebras -/

section CentralQuotientBracket

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every Lie bracket `⁅x, y⁆` lies in the first derived ideal `derivedSeries R L 1`. -/
theorem bracket_mem_derivedSeries_one (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

private def bracketToDerived : L →ₗ[R] L →ₗ[R] derivedSeries R L 1 where
  toFun x :=
    { toFun := fun y ↦ ⟨⁅x, y⁆, bracket_mem_derivedSeries_one R L x y⟩
      map_add' := fun _ _ ↦ Subtype.ext (lie_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (lie_smul _ _ _) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (add_lie _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (smul_lie _ _ _)

private lemma center_le_ker_bracketToDerived_left :
    (center R L).toSubmodule ≤ LinearMap.ker (bracketToDerived R L) := by
  intro x hx
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change ⁅x, y⁆ = 0
  rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L x).mp hx y, neg_zero]

private lemma center_le_ker_bracketToDerived_right (u : L ⧸ center R L) :
    (center R L).toSubmodule ≤
      LinearMap.ker ((center R L).toSubmodule.liftQ (bracketToDerived R L)
        (center_le_ker_bracketToDerived_left R L) u) := by
  obtain ⟨x, rfl⟩ := (center R L).toSubmodule.mkQ_surjective u
  intro y hy
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.liftQ_apply]
  apply Subtype.ext
  change ⁅x, y⁆ = 0
  exact (LieModule.mem_maxTrivSubmodule R L L y).mp hy x

/-- The well-defined `R`-bilinear central-quotient commutator map
`(L ⧸ center R L) →ₗ[R] (L ⧸ center R L) →ₗ[R] derivedSeries R L 1` sending
`(x + Z(L), y + Z(L))` to `⁅x, y⁆`. -/
def centralQuotientBracket :
    (L ⧸ center R L) →ₗ[R] (L ⧸ center R L) →ₗ[R] derivedSeries R L 1 where
  toFun u :=
    (center R L).toSubmodule.liftQ
      ((center R L).toSubmodule.liftQ (bracketToDerived R L)
        (center_le_ker_bracketToDerived_left R L) u)
      (center_le_ker_bracketToDerived_right R L u)
  map_add' u₁ u₂ := by
    ext v
    obtain ⟨y, rfl⟩ := (center R L).surjective_mkQ v
    simp [Submodule.liftQ_apply]
  map_smul' r u := by
    ext v
    obtain ⟨y, rfl⟩ := (center R L).surjective_mkQ v
    simp [Submodule.liftQ_apply]

variable {R L}

/-- Explicit evaluation of `LieAlgebra.centralQuotientBracket` on quotient cosets. -/
@[grind =]
theorem centralQuotientBracket_mk (x y : L) :
    centralQuotientBracket R L ((center R L).mkQ x) ((center R L).mkQ y) =
      ⟨⁅x, y⁆, bracket_mem_derivedSeries_one R L x y⟩ := by
  rfl

/-- `LieAlgebra.centralQuotientBracket` vanishes on the diagonal. -/
@[simp, grind =]
theorem centralQuotientBracket_self (u : L ⧸ center R L) :
    centralQuotientBracket R L u u = 0 := by
  obtain ⟨x, rfl⟩ := (center R L).surjective_mkQ u
  rw [centralQuotientBracket_mk]
  exact Subtype.ext (lie_self x)

end CentralQuotientBracket

section Isoclinism

variable (R : Type*) [CommRing R]

/-- An **isoclinism** between two `R`-Lie algebras `L` and `M` consists of Lie algebra isomorphisms
`toQuotEquiv : (L ⧸ center R L) ≃ₗ⁅R⁆ (M ⧸ center R M)` and
`toDerivedEquiv : derivedSeries R L 1 ≃ₗ⁅R⁆ derivedSeries R M 1` making the central-quotient
commutator diagram commute. -/
@[ext]
structure Isoclinism (L M : Type*) [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M] where
  /-- The Lie algebra isomorphism between the central quotients `L ⧸ Z(L)` and `M ⧸ Z(M)`. -/
  toQuotEquiv : (L ⧸ center R L) ≃ₗ⁅R⁆ (M ⧸ center R M)
  /-- The Lie algebra isomorphism between the derived ideals `L'` and `M'`. -/
  toDerivedEquiv : derivedSeries R L 1 ≃ₗ⁅R⁆ derivedSeries R M 1
  /-- Compatibility of `(toQuotEquiv, toDerivedEquiv)` with the central-quotient bracket. -/
  comm_bracket : ∀ u v : L ⧸ center R L,
    toDerivedEquiv (centralQuotientBracket R L u v) =
      centralQuotientBracket R M (toQuotEquiv u) (toQuotEquiv v)

/-- Two `R`-Lie algebras `L` and `M` are **isoclinic** if there exists an isoclinism between
them. -/
@[expose]
def AreIsoclinic (L M : Type*) [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M] : Prop :=
  Nonempty (Isoclinism R L M)

/-- Definitional expansion of `LieAlgebra.AreIsoclinic`. -/
theorem areIsoclinic_def (L M : Type*) [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M] :
    AreIsoclinic R L M = Nonempty (Isoclinism R L M) := by rfl

/-- `LieAlgebra.AreIsoclinic` holds iff an isoclinism exists. -/
@[simp, grind =]
theorem areIsoclinic_iff (L M : Type*) [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M] :
    AreIsoclinic R L M ↔ Nonempty (Isoclinism R L M) := Iff.rfl

namespace Isoclinism

variable {R} {L₁ L₂ L₃ : Type*}
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]

/-- Reflexive isoclinism on any Lie algebra. -/
def refl (L : Type*) [LieRing L] [LieAlgebra R L] : Isoclinism R L L where
  toQuotEquiv := LieEquiv.refl
  toDerivedEquiv := LieEquiv.refl
  comm_bracket _ _ := rfl

/-- Symmetric inverse of an isoclinism. -/
def symm (e : Isoclinism R L₁ L₂) : Isoclinism R L₂ L₁ where
  toQuotEquiv := e.toQuotEquiv.symm
  toDerivedEquiv := e.toDerivedEquiv.symm
  comm_bracket u v := by
    apply e.toDerivedEquiv.injective
    simp [e.comm_bracket]

@[simp]
theorem symm_toQuotEquiv (e : Isoclinism R L₁ L₂) :
    e.symm.toQuotEquiv = e.toQuotEquiv.symm := by rfl

@[simp]
theorem symm_toDerivedEquiv (e : Isoclinism R L₁ L₂) :
    e.symm.toDerivedEquiv = e.toDerivedEquiv.symm := by rfl

@[simp]
theorem symm_symm (e : Isoclinism R L₁ L₂) : e.symm.symm = e := by
  ext <;> rfl

/-- Composition of two isoclinisms. -/
def trans (e₁ : Isoclinism R L₁ L₂) (e₂ : Isoclinism R L₂ L₃) : Isoclinism R L₁ L₃ where
  toQuotEquiv := e₁.toQuotEquiv.trans e₂.toQuotEquiv
  toDerivedEquiv := e₁.toDerivedEquiv.trans e₂.toDerivedEquiv
  comm_bracket u v := by
    simp only [LieEquiv.trans_apply, e₁.comm_bracket, e₂.comm_bracket]

private lemma mem_center_map_iff (e : L₁ ≃ₗ⁅R⁆ L₂) (x : L₁) :
    e x ∈ center R L₂ ↔ x ∈ center R L₁ := by
  rw [LieModule.mem_maxTrivSubmodule, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h y ↦ e.injective ?_, fun h y ↦ ?_⟩
  · change e ⁅y, x⁆ = e 0
    rw [e.map_lie, map_zero]
    exact h (e y)
  · obtain ⟨z, rfl⟩ := e.surjective y
    change ⁅e z, e x⁆ = 0
    rw [← e.map_lie, h z, map_zero]

private lemma mem_derivedSeries_one_map_iff (e : L₁ ≃ₗ⁅R⁆ L₂) (x : L₁) :
    e x ∈ derivedSeries R L₂ 1 ↔ x ∈ derivedSeries R L₁ 1 := by
  have himg : (derivedSeries R L₁ 1).map e.toLieHom = derivedSeries R L₂ 1 :=
    LieIdeal.derivedSeries_map_eq 1 e.surjective
  constructor
  · intro hx
    have hmem : e x ∈ (derivedSeries R L₁ 1).map e.toLieHom := himg ▸ hx
    obtain ⟨⟨y, hy⟩, hyx⟩ := LieIdeal.mem_map_of_surjective e.surjective hmem
    have hyx' : e y = e x := hyx
    exact (e.injective hyx') ▸ hy
  · intro hx
    rw [← himg]
    exact LieIdeal.mem_map hx

/-- Every Lie algebra isomorphism `e : L₁ ≃ₗ⁅R⁆ L₂` induces a canonical isoclinism between `L₁`
and `L₂`. -/
noncomputable def ofLieEquiv (e : L₁ ≃ₗ⁅R⁆ L₂) : Isoclinism R L₁ L₂ where
  toQuotEquiv :=
    { toLieHom := (center R L₁).liftQ ((center R L₂).mkQ.comp e.toLieHom) fun x hx ↦ by
        rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero]
        exact (mem_center_map_iff e x).mpr hx
      invFun := (center R L₂).liftQ ((center R L₁).mkQ.comp e.symm.toLieHom) fun y hy ↦ by
        rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero]
        have hx : e (e.symm y) ∈ center R L₂ := by simpa using hy
        exact (mem_center_map_iff e (e.symm y)).mp hx
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := (center R L₁).surjective_mkQ q
        simp [LieIdeal.mkQ_apply]
      right_inv := fun q ↦ by
        obtain ⟨y, rfl⟩ := (center R L₂).surjective_mkQ q
        simp [LieIdeal.mkQ_apply] }
  toDerivedEquiv :=
    { toFun := fun x ↦ ⟨e x.val, (mem_derivedSeries_one_map_iff e x.val).mpr x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        have hy : e (e.symm y.val) ∈ derivedSeries R L₂ 1 := by simpa using y.property
        exact (mem_derivedSeries_one_map_iff e (e.symm y.val)).mp hy⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      map_lie' := fun {_ _} ↦ Subtype.ext (e.map_lie _ _)
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  comm_bracket u v := by
    obtain ⟨x, rfl⟩ := (center R L₁).surjective_mkQ u
    obtain ⟨y, rfl⟩ := (center R L₁).surjective_mkQ v
    rw [centralQuotientBracket_mk]
    have hl : (center R L₁).liftQ ((center R L₂).mkQ.comp e.toLieHom)
        (fun x hx ↦ by
          rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero]
          exact (mem_center_map_iff e x).mpr hx) ((center R L₁).mkQ x) =
        (center R L₂).mkQ (e x) := by
      simp [LieIdeal.mkQ_apply]
    have hr : (center R L₁).liftQ ((center R L₂).mkQ.comp e.toLieHom)
        (fun x hx ↦ by
          rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero]
          exact (mem_center_map_iff e x).mpr hx) ((center R L₁).mkQ y) =
        (center R L₂).mkQ (e y) := by
      simp [LieIdeal.mkQ_apply]
    change (⟨e ⁅x, y⁆, _⟩ : derivedSeries R L₂ 1) =
      centralQuotientBracket R L₂
        ((center R L₁).liftQ ((center R L₂).mkQ.comp e.toLieHom) _ ((center R L₁).mkQ x))
        ((center R L₁).liftQ ((center R L₂).mkQ.comp e.toLieHom) _ ((center R L₁).mkQ y))
    rw [hl, hr, centralQuotientBracket_mk]
    exact Subtype.ext (e.map_lie x y)

private lemma mem_derivedSeries_prod_of_mem {L A : Type*} [LieRing L] [LieAlgebra R L]
    [LieRing A] [LieAlgebra R A] {x : L} (hx : x ∈ derivedSeries R L 1) :
    (x, (0 : A)) ∈ derivedSeries R (L × A) 1 := by
  rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
    coe_derivedSeries_one_eq] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, v, rfl⟩ := h
    exact Submodule.subset_span ⟨(u, 0), (v, 0), by simp⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb =>
    simpa only [Prod.mk_add_mk, add_zero] using Submodule.add_mem _ ha hb
  | smul r _ _ ha =>
    simpa only [Prod.smul_mk, smul_zero] using Submodule.smul_mem _ r ha

private lemma fst_mem_derivedSeries_of_mem_prod {L A : Type*} [LieRing L] [LieAlgebra R L]
    [LieRing A] [LieAlgebra R A] [IsLieAbelian A] {p : L × A}
    (hp : p ∈ derivedSeries R (L × A) 1) :
    p.1 ∈ derivedSeries R L 1 ∧ p.2 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
    coe_derivedSeries_one_eq] at hp ⊢
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, v, rfl⟩ := h
    exact ⟨Submodule.subset_span ⟨u.1, v.1, rfl⟩, trivial_lie_zero A A u.2 v.2⟩
  | zero => simp
  | add _ _ _ _ ha hb => exact ⟨Submodule.add_mem _ ha.1 hb.1, by simp [ha.2, hb.2]⟩
  | smul r _ _ ha => exact ⟨Submodule.smul_mem _ r ha.1, by simp [ha.2]⟩

/-- Taking a direct product with an abelian Lie algebra `A` preserves the isoclinism class of
`L`. -/
def prodAbelian (L A : Type*) [LieRing L] [LieAlgebra R L] [LieRing A] [LieAlgebra R A]
    [IsLieAbelian A] : Isoclinism R L (L × A) where
  toQuotEquiv :=
    { toLieHom :=
        (center R L).liftQ ((center R (L × A)).mkQ.comp (LieHom.inl R L A)) fun x hx ↦ by
          rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero,
            LieModule.mem_maxTrivSubmodule]
          intro p
          ext
          · exact (LieModule.mem_maxTrivSubmodule R L L x).mp hx p.1
          · exact trivial_lie_zero A A p.2 0
      invFun :=
        (center R (L × A)).liftQ ((center R L).mkQ.comp (LieHom.fst R L A)) fun p hp ↦ by
          rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero,
            LieModule.mem_maxTrivSubmodule]
          intro x
          exact congrArg Prod.fst
            ((LieModule.mem_maxTrivSubmodule R (L × A) (L × A) p).mp hp (x, 0))
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := (center R L).surjective_mkQ q
        simp [LieIdeal.mkQ_apply]
      right_inv := fun q ↦ by
        obtain ⟨⟨x, a⟩, rfl⟩ := (center R (L × A)).surjective_mkQ q
        simp only [LieHom.toFun_eq_coe, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply,
          LieHom.comp_apply, LieHom.fst_apply, LieHom.inl_apply]
        rw [← LieIdeal.mkQ_apply, ← LieIdeal.mkQ_apply, ← sub_eq_zero, ← map_sub,
          LieIdeal.mkQ_eq_zero, LieModule.mem_maxTrivSubmodule]
        intro p
        ext
        · simp
        · exact trivial_lie_zero A A p.2 (0 - a) }
  toDerivedEquiv :=
    { toFun := fun x ↦ ⟨(x.val, 0), mem_derivedSeries_prod_of_mem x.property⟩
      invFun := fun p ↦ ⟨p.val.1, (fst_mem_derivedSeries_of_mem_prod p.property).1⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm)
      map_lie' := fun {_ _} ↦ Subtype.ext (Prod.ext rfl (lie_zero 0).symm)
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun p ↦
        Subtype.ext (Prod.ext rfl (fst_mem_derivedSeries_of_mem_prod p.property).2.symm) }
  comm_bracket u v := by
    obtain ⟨x, rfl⟩ := (center R L).surjective_mkQ u
    obtain ⟨y, rfl⟩ := (center R L).surjective_mkQ v
    rw [centralQuotientBracket_mk]
    have hl : (center R L).liftQ ((center R (L × A)).mkQ.comp (LieHom.inl R L A))
        (fun x hx ↦ by
          rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero,
            LieModule.mem_maxTrivSubmodule]
          intro p
          ext
          · exact (LieModule.mem_maxTrivSubmodule R L L x).mp hx p.1
          · exact trivial_lie_zero A A p.2 0) ((center R L).mkQ x) =
        (center R (L × A)).mkQ (x, 0) := by
      simp [LieIdeal.mkQ_apply]
    have hr : (center R L).liftQ ((center R (L × A)).mkQ.comp (LieHom.inl R L A))
        (fun x hx ↦ by
          rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero,
            LieModule.mem_maxTrivSubmodule]
          intro p
          ext
          · exact (LieModule.mem_maxTrivSubmodule R L L x).mp hx p.1
          · exact trivial_lie_zero A A p.2 0) ((center R L).mkQ y) =
        (center R (L × A)).mkQ (y, 0) := by
      simp [LieIdeal.mkQ_apply]
    change (⟨(⁅x, y⁆, 0), _⟩ : derivedSeries R (L × A) 1) =
      centralQuotientBracket R (L × A)
        ((center R L).liftQ ((center R (L × A)).mkQ.comp (LieHom.inl R L A)) _
          ((center R L).mkQ x))
        ((center R L).liftQ ((center R (L × A)).mkQ.comp (LieHom.inl R L A)) _
          ((center R L).mkQ y))
    rw [hl, hr, centralQuotientBracket_mk]
    exact Subtype.ext (Prod.ext rfl (lie_zero 0).symm)

end Isoclinism

namespace AreIsoclinic

variable {R} {L₁ L₂ L₃ : Type*}
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]

/-- Reflexivity of `LieAlgebra.AreIsoclinic`. -/
theorem refl (L : Type*) [LieRing L] [LieAlgebra R L] : AreIsoclinic R L L :=
  ⟨Isoclinism.refl L⟩

/-- Symmetry of `LieAlgebra.AreIsoclinic`. -/
theorem symm (h : AreIsoclinic R L₁ L₂) : AreIsoclinic R L₂ L₁ :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `LieAlgebra.AreIsoclinic`. -/
theorem trans (h₁ : AreIsoclinic R L₁ L₂) (h₂ : AreIsoclinic R L₂ L₃) : AreIsoclinic R L₁ L₃ :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Lie-algebra isomorphic Lie algebras are isoclinic. -/
theorem of_lieEquiv (e : L₁ ≃ₗ⁅R⁆ L₂) : AreIsoclinic R L₁ L₂ :=
  ⟨Isoclinism.ofLieEquiv e⟩

/-- A Lie algebra is isoclinic to its direct product with any abelian Lie algebra. -/
theorem prodAbelian (L A : Type*) [LieRing L] [LieAlgebra R L] [LieRing A] [LieAlgebra R A]
    [IsLieAbelian A] : AreIsoclinic R L (L × A) :=
  ⟨Isoclinism.prodAbelian L A⟩

end AreIsoclinic

end Isoclinism

end LieAlgebra
