module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.LinearAlgebra.GeneralLinearGroup.InvariantRestrict
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Prod
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent

/-!
# Parabolic Submodule Stabilizers, Levi Exact Sequences, Unipotent Shears, and Flag Nilpotency

Fixing an $R$-submodule $W \le M$ defines the parabolic stabilizer $P_R(M, W) \le \mathrm{GL}_R(M)$
and, over a ring $R$, the Levi homomorphism $L_W : P_R(M, W) \to \mathrm{GL}_R(W) \times
\mathrm{GL}_R(M / W)$. Its kernel $U_R(M, W) = \ker(L_W)$ is unconditionally isomorphic to
$\mathrm{Hom}_R(M / W, W)$ via shears $\mathrm{id}_M + \iota_W \circ \varphi \circ q_W$, while a
complement $W'$ splits $L_W$ into an explicit semidirect product. Automorphisms acting trivially on
successive quotients of a finite submodule filtration form a unipotent subgroup of
$\mathrm{GL}_R(M)$.

## Main declarations
* `submoduleStabilizer`, `submoduleStabilizerCongr`, `mem_submoduleStabilizer_iff_mapsTo`,
  `bilateralShiftGL`, `nonnegFinsuppSubmodule`: parabolic stabilizer over semirings, one-sided
  finite-dimensional criterion over division rings, and infinite-dimensional shift sharpness.
* `restrictSubmoduleHom`, `quotientSubmoduleHom`, `leviHom`, `unipotentRadical`, `unipotentShear`,
  `unipotentShearHom`, `unipotentShearEquiv`: Levi morphism, normal unipotent radical, and
  unconditional group isomorphism `Multiplicative ((M ⧸ W) →ₗ[R] W) ≃* unipotentRadical W`.
* `leviSection`, `leviMulAut`, `parabolicSemidirectEquiv`, `not_surjective_leviHom_span_five`:
  complemented Levi splitting, explicit semidirect product, and `5ℤ ≤ ℤ` uncomplemented sharpness.
* `flagUnipotentSubgroup`, `stdThreeFlag`, `heisenbergUpper12`, `heisenbergUpper23`: finite-flag
  unipotent subgroup and non-abelian Heisenberg witness on `Fin 3 → ℤ`.
-/

@[expose] public section

namespace LinearMap.GeneralLinearGroup

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The parabolic stabilizer `{g ∈ GL_R(M) | g(W) = W}` of an `R`-submodule `W ≤ M`. -/
def submoduleStabilizer (W : Submodule R M) : Subgroup (GeneralLinearGroup R M) where
  carrier := {g | W.map (g : M →ₗ[R] M) = W}
  one_mem' := Submodule.map_id W
  mul_mem' {g h} hg hh := by
    change W.map (((g : M →ₗ[R] M).comp (h : M →ₗ[R] M))) = W
    rw [Submodule.map_comp, hh, hg]
  inv_mem' {g} hg := by
    change W.map (↑g⁻¹ : M →ₗ[R] M) = W
    refine (congrArg (Submodule.map (↑g⁻¹ : M →ₗ[R] M)) hg.symm).trans ?_
    rw [← Submodule.map_comp, show ((↑g⁻¹ : M →ₗ[R] M).comp (g : M →ₗ[R] M)) = LinearMap.id from
      g.inv_val, Submodule.map_id]

@[simp, grind =] theorem mem_submoduleStabilizer_iff {W : Submodule R M}
    {g : GeneralLinearGroup R M} :
    g ∈ submoduleStabilizer W ↔ W.map (g : M →ₗ[R] M) = W := Iff.rfl

/-- `g ∈ submoduleStabilizer W` if and only if both `g` and `g⁻¹` map `W` into `W`. -/
theorem mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo {W : Submodule R M}
    {g : GeneralLinearGroup R M} :
    g ∈ submoduleStabilizer W ↔
      (∀ x ∈ W, (g : M →ₗ[R] M) x ∈ W) ∧ (∀ x ∈ W, (↑g⁻¹ : M →ₗ[R] M) x ∈ W) := by
  refine ⟨fun hg ↦ ⟨fun _ hx ↦ (mem_submoduleStabilizer_iff.mp hg) ▸ Submodule.mem_map_of_mem hx,
    fun _ hx ↦ (mem_submoduleStabilizer_iff.mp ((submoduleStabilizer W).inv_mem hg)) ▸
      Submodule.mem_map_of_mem hx⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  exact mem_submoduleStabilizer_iff.mpr <| le_antisymm (Submodule.map_le_iff_le_comap.mpr h1)
    fun w hw ↦ ⟨(↑g⁻¹ : M →ₗ[R] M) w, h2 w hw, LinearMap.congr_fun g.val_inv w⟩

/-- `g ∈ submoduleStabilizer W` if and only if `g x ∈ W ↔ x ∈ W` for every `x : M`. -/
theorem mem_submoduleStabilizer_iff_forall_mem_iff {W : Submodule R M}
    {g : GeneralLinearGroup R M} :
    g ∈ submoduleStabilizer W ↔ ∀ x : M, (g : M →ₗ[R] M) x ∈ W ↔ x ∈ W := by
  rw [mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo]
  refine ⟨fun ⟨h1, h2⟩ x ↦ ⟨fun hgx ↦ ?_, h1 x⟩,
    fun h ↦ ⟨fun x hx ↦ (h x).mpr hx, fun x hx ↦ (h ((↑g⁻¹ : M →ₗ[R] M) x)).mp ?_⟩⟩
  · have cancel : (↑g⁻¹ : M →ₗ[R] M) ((g : M →ₗ[R] M) x) = x := LinearMap.congr_fun g.inv_val x
    simpa [cancel] using h2 ((g : M →ₗ[R] M) x) hgx
  · have cancel : (g : M →ₗ[R] M) ((↑g⁻¹ : M →ₗ[R] M) x) = x := LinearMap.congr_fun g.val_inv x
    simpa [cancel] using hx

/-- The bottom submodule `{0}` is stabilized by every linear automorphism. -/
@[simp] theorem submoduleStabilizer_bot : submoduleStabilizer (⊥ : Submodule R M) = ⊤ := by
  ext g; simp

/-- The top submodule `M` is stabilized by every linear automorphism. -/
@[simp] theorem submoduleStabilizer_top : submoduleStabilizer (⊤ : Submodule R M) = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true, mem_submoduleStabilizer_iff]
  exact (Submodule.map_top (g.toLinearEquiv : M →ₗ[R] M)).trans g.toLinearEquiv.range

/-- The restricted `R`-linear automorphism of `W` induced by `g ∈ submoduleStabilizer W`. -/
def restrictSubmoduleLinearEquiv {W : Submodule R M} {g : GeneralLinearGroup R M}
    (hg : g ∈ submoduleStabilizer W) : W ≃ₗ[R] W :=
  g.toLinearEquiv.ofSubmodules W W (mem_submoduleStabilizer_iff.mp hg)

@[simp, grind =] theorem coe_restrictSubmoduleLinearEquiv_apply {W : Submodule R M}
    {g : GeneralLinearGroup R M} (hg : g ∈ submoduleStabilizer W) (w : W) :
    (restrictSubmoduleLinearEquiv hg w : M) = (g : M →ₗ[R] M) w := rfl

@[simp, grind =] theorem coe_restrictSubmoduleLinearEquiv_symm_apply {W : Submodule R M}
    {g : GeneralLinearGroup R M} (hg : g ∈ submoduleStabilizer W) (w : W) :
    ((restrictSubmoduleLinearEquiv hg).symm w : M) = (↑g⁻¹ : M →ₗ[R] M) w := rfl

/-- Conjugation by `e` maps `submoduleStabilizer W` onto `submoduleStabilizer (W.map e)`. -/
theorem map_congrLinearEquiv_submoduleStabilizer (e : M ≃ₗ[R] N) (W : Submodule R M) :
    (submoduleStabilizer W).map (congrLinearEquiv e : GeneralLinearGroup R M →* _) =
      submoduleStabilizer (W.map (e : M →ₗ[R] N)) := by
  ext h; simp only [Subgroup.mem_map, mem_submoduleStabilizer_iff_forall_mem_iff]
  refine ⟨fun ⟨g, hg, hgh⟩ y ↦ ?_, fun hh ↦
    ⟨(congrLinearEquiv e).symm h, fun x ↦ ?_, (congrLinearEquiv e).apply_symm_apply h⟩⟩
  · subst hgh; obtain ⟨x, rfl⟩ := e.surjective y
    have heq : (congrLinearEquiv e g : N →ₗ[R] N) (e x) = e ((g : M →ₗ[R] M) x) := by
      simp [congrLinearEquiv_apply]
    rw [show (((congrLinearEquiv e : GeneralLinearGroup R M →* _) g : GeneralLinearGroup R N) :
      N →ₗ[R] N) (e x) = (congrLinearEquiv e g : N →ₗ[R] N) (e x) from rfl, heq]
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hg x
  · have heq : e (((congrLinearEquiv e).symm h : M →ₗ[R] M) x) = (h : N →ₗ[R] N) (e x) := by
      simp [congrLinearEquiv_symm, congrLinearEquiv_apply]
    have hhx := hh (e x)
    rw [← heq] at hhx
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hhx

/-- Transport isomorphism `submoduleStabilizer W ≃* submoduleStabilizer (W.map e)`. -/
def submoduleStabilizerCongr (e : M ≃ₗ[R] N) (W : Submodule R M) :
    submoduleStabilizer W ≃* submoduleStabilizer (W.map (e : M →ₗ[R] N)) :=
  ((congrLinearEquiv e).subgroupMap (submoduleStabilizer W)).trans
    (MulEquiv.subgroupCongr (map_congrLinearEquiv_submoduleStabilizer e W))

theorem submoduleStabilizerCongr_def (e : M ≃ₗ[R] N) (W : Submodule R M) :
    submoduleStabilizerCongr e W = ((congrLinearEquiv e).subgroupMap (submoduleStabilizer W)).trans
      (MulEquiv.subgroupCongr (map_congrLinearEquiv_submoduleStabilizer e W)) := rfl

@[simp, grind =] theorem coe_submoduleStabilizerCongr_apply (e : M ≃ₗ[R] N) (W : Submodule R M)
    (p : submoduleStabilizer W) :
    (submoduleStabilizerCongr e W p : GeneralLinearGroup R N) = congrLinearEquiv e p.val := rfl

@[simp, grind =] theorem coe_submoduleStabilizerCongr_symm_apply (e : M ≃ₗ[R] N) (W : Submodule R M)
    (q : submoduleStabilizer (W.map (e : M →ₗ[R] N))) :
    ((submoduleStabilizerCongr e W).symm q : GeneralLinearGroup R M) =
      (congrLinearEquiv e).symm q.val := rfl

end Semiring

section IntInvariantRestrict

variable {M : Type*} [AddCommGroup M]

/-- Over `ℤ`, `restrictSubmoduleLinearEquiv` agrees with `AddEquiv.invariantRestrict`. -/
theorem restrictSubmoduleLinearEquiv_eq_invariantRestrict (W : Submodule ℤ M)
    {g : GeneralLinearGroup ℤ M} (hg : g ∈ submoduleStabilizer W) :
    restrictSubmoduleLinearEquiv hg = AddEquiv.invariantRestrict g.toLinearEquiv.toAddEquiv W
      (fun v ↦ by simpa using (mem_submoduleStabilizer_iff_forall_mem_iff.mp hg) v) :=
by
  refine LinearEquiv.ext fun w ↦ Subtype.ext ?_
  rw [coe_restrictSubmoduleLinearEquiv_apply, AddEquiv.coe_invariantRestrict_apply]; rfl

end IntInvariantRestrict

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Over a division ring `K`, if `W ≤ V` is finite-dimensional (with ambient `V` arbitrary),
then `g ∈ submoduleStabilizer W` iff `g` maps `W` into `W`. -/
theorem mem_submoduleStabilizer_iff_mapsTo {W : Submodule K V} [FiniteDimensional K W]
    {g : GeneralLinearGroup K V} :
    g ∈ submoduleStabilizer W ↔ ∀ x ∈ W, (g : V →ₗ[K] V) x ∈ W := by
  refine ⟨fun hg ↦ (mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo.mp hg).1, fun hmaps ↦ ?_⟩
  rw [mem_submoduleStabilizer_iff]
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hmaps)
    (g.toLinearEquiv.submoduleMap W).symm.finrank_eq

end DivisionRing

section ShiftSharpness

/-- The bilateral right-shift automorphism on `ℤ →₀ ℚ`, sending `e_k` to `e_{k + 1}`. -/
noncomputable def bilateralShiftGL : GeneralLinearGroup ℚ (ℤ →₀ ℚ) :=
  ofLinearEquiv (Finsupp.domLCongr (Equiv.addRight (1 : ℤ)))

theorem bilateralShiftGL_def :
    bilateralShiftGL = ofLinearEquiv (Finsupp.domLCongr (Equiv.addRight (1 : ℤ))) := rfl

@[simp, grind =] theorem bilateralShiftGL_apply_apply (f : ℤ →₀ ℚ) (k : ℤ) :
    ((bilateralShiftGL : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ)) f) k = f (k - 1) := by
  change (Finsupp.domCongr (Equiv.addRight (1 : ℤ)) f) k = f (k - 1)
  simp [sub_eq_add_neg]

@[simp, grind =] theorem bilateralShiftGL_single (k : ℤ) (c : ℚ) :
    (bilateralShiftGL : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ)) (Finsupp.single k c) =
      Finsupp.single (k + 1) c := by
  change (Finsupp.domLCongr (Equiv.addRight (1 : ℤ)) : (ℤ →₀ ℚ) ≃ₗ[ℚ] (ℤ →₀ ℚ))
      (Finsupp.single k c) = Finsupp.single (k + 1) c
  rw [Finsupp.domLCongr_single]; rfl

@[simp, grind =] theorem bilateralShiftGL_inv_single (k : ℤ) (c : ℚ) :
    (↑bilateralShiftGL⁻¹ : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ)) (Finsupp.single k c) =
      Finsupp.single (k - 1) c := by
  change ((Finsupp.domLCongr (Equiv.addRight (1 : ℤ))).symm : (ℤ →₀ ℚ) ≃ₗ[ℚ] (ℤ →₀ ℚ))
      (Finsupp.single k c) = Finsupp.single (k - 1) c
  rw [Finsupp.domLCongr_symm, Finsupp.domLCongr_single]
  simp [sub_eq_add_neg]

/-- The infinite-dimensional `ℚ`-subspace of `ℤ →₀ ℚ` supported on nonnegative indices. -/
def nonnegFinsuppSubmodule : Submodule ℚ (ℤ →₀ ℚ) where
  carrier := {f | ∀ k : ℤ, k < 0 → f k = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg k hk := by simp [hf k hk, hg k hk]
  smul_mem' c _ hf k hk := by simp [hf k hk]

@[simp, grind =] theorem mem_nonnegFinsuppSubmodule_iff {f : ℤ →₀ ℚ} :
    f ∈ nonnegFinsuppSubmodule ↔ ∀ k : ℤ, k < 0 → f k = 0 := Iff.rfl

/-- The bilateral right shift maps `nonnegFinsuppSubmodule` into itself. -/
theorem bilateralShiftGL_mapsTo :
    ∀ x ∈ nonnegFinsuppSubmodule,
      (bilateralShiftGL : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ)) x ∈ nonnegFinsuppSubmodule := by
  intro x hx k hk
  rw [bilateralShiftGL_apply_apply]
  exact hx (k - 1) (by omega)

/-- `bilateralShiftGL` does not belong to `submoduleStabilizer nonnegFinsuppSubmodule`. -/
theorem bilateralShiftGL_notMem_submoduleStabilizer :
    bilateralShiftGL ∉ submoduleStabilizer nonnegFinsuppSubmodule := by
  rw [mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo]
  rintro ⟨_, hinv⟩
  have he0 : Finsupp.single (0 : ℤ) (1 : ℚ) ∈ nonnegFinsuppSubmodule := fun _ hk ↦
    Finsupp.single_eq_of_ne (by omega)
  have hmem := hinv _ he0
  rw [bilateralShiftGL_inv_single, mem_nonnegFinsuppSubmodule_iff] at hmem
  exact (one_ne_zero (α := ℚ)) (by simpa using hmem (-1) (by omega))

end ShiftSharpness

section LeviAndUnipotent

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Restriction group homomorphism `submoduleStabilizer W →* GeneralLinearGroup R W`. -/
def restrictSubmoduleHom (W : Submodule R M) :
    submoduleStabilizer W →* GeneralLinearGroup R W where
  toFun p := ofLinearEquiv (restrictSubmoduleLinearEquiv p.property)
  map_one' := Units.ext <| LinearMap.ext fun _ ↦ rfl
  map_mul' _ _ := Units.ext <| LinearMap.ext fun _ ↦ rfl

theorem restrictSubmoduleHom_def (W : Submodule R M) (p : submoduleStabilizer W) :
    restrictSubmoduleHom W p = ofLinearEquiv (restrictSubmoduleLinearEquiv p.property) := rfl

@[simp, grind =] theorem coe_restrictSubmoduleHom_apply (W : Submodule R M)
    (p : submoduleStabilizer W) (w : W) :
    ((restrictSubmoduleHom W p : W →ₗ[R] W) w : M) = (p.val : M →ₗ[R] M) w := rfl

/-- Quotient group homomorphism `submoduleStabilizer W →* GeneralLinearGroup R (M ⧸ W)`. -/
def quotientSubmoduleHom (W : Submodule R M) :
    submoduleStabilizer W →* GeneralLinearGroup R (M ⧸ W) where
  toFun p := ofLinearEquiv (Submodule.Quotient.equiv W W p.val.toLinearEquiv
    (mem_submoduleStabilizer_iff.mp p.property))
  map_one' := Units.ext <| Submodule.quot_hom_ext W _ _ fun _ ↦ rfl
  map_mul' _ _ := Units.ext <| Submodule.quot_hom_ext W _ _ fun _ ↦ rfl

theorem quotientSubmoduleHom_def (W : Submodule R M) (p : submoduleStabilizer W) :
    quotientSubmoduleHom W p = ofLinearEquiv (Submodule.Quotient.equiv W W p.val.toLinearEquiv
      (mem_submoduleStabilizer_iff.mp p.property)) := rfl

@[simp, grind =] theorem quotientSubmoduleHom_mk (W : Submodule R M)
    (p : submoduleStabilizer W) (x : M) :
    (quotientSubmoduleHom W p : (M ⧸ W) →ₗ[R] (M ⧸ W)) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((p.val : M →ₗ[R] M) x) := rfl

/-- The Levi homomorphism `(restrictSubmoduleHom W, quotientSubmoduleHom W)`. -/
def leviHom (W : Submodule R M) :
    submoduleStabilizer W →* GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W) :=
  MonoidHom.prod (restrictSubmoduleHom W) (quotientSubmoduleHom W)

theorem leviHom_def (W : Submodule R M) :
    leviHom W = MonoidHom.prod (restrictSubmoduleHom W) (quotientSubmoduleHom W) := rfl

@[simp, grind =] theorem leviHom_apply (W : Submodule R M) (p : submoduleStabilizer W) :
    leviHom W p = (restrictSubmoduleHom W p, quotientSubmoduleHom W p) := rfl

/-- The unipotent radical of `submoduleStabilizer W`, defined as `(leviHom W).ker`. -/
def unipotentRadical (W : Submodule R M) : Subgroup (submoduleStabilizer W) :=
  (leviHom W).ker

theorem unipotentRadical_def (W : Submodule R M) :
    unipotentRadical W = (leviHom W).ker := rfl

/-- `unipotentRadical W` is a normal subgroup of `submoduleStabilizer W`. -/
instance instNormalUnipotentRadical (W : Submodule R M) : (unipotentRadical W).Normal :=
  (leviHom W).normal_ker

/-- `p ∈ unipotentRadical W` iff `p` fixes `W` pointwise and induces the identity on `M ⧸ W`. -/
@[simp, grind =] theorem mem_unipotentRadical_iff {W : Submodule R M} {p : submoduleStabilizer W} :
    p ∈ unipotentRadical W ↔
      (∀ w ∈ W, (p.val : M →ₗ[R] M) w = w) ∧ ∀ x : M, (p.val : M →ₗ[R] M) x - x ∈ W := by
  rw [unipotentRadical_def, MonoidHom.mem_ker, leviHom_apply, Prod.ext_iff]
  exact ⟨fun ⟨hres, hquot⟩ ↦
      ⟨fun w hw ↦ by
         simpa using congrArg (fun f : GeneralLinearGroup R W ↦ ((f : W →ₗ[R] W) ⟨w, hw⟩ : M)) hres,
       fun x ↦ (Submodule.Quotient.eq W).mp <| by
         exact congrArg (fun f : GeneralLinearGroup R (M ⧸ W) ↦
           (f : (M ⧸ W) →ₗ[R] (M ⧸ W)) (Submodule.Quotient.mk x)) hquot⟩,
    fun ⟨hfix, hmod⟩ ↦ ⟨Units.ext <| LinearMap.ext fun w ↦ Subtype.ext (hfix w.val w.property),
      Units.ext <| Submodule.quot_hom_ext W _ _ fun x ↦ (Submodule.Quotient.eq W).mpr (hmod x)⟩⟩

/-- Every element of `unipotentRadical W` has underlying endomorphism satisfying `(g - 1)^2 = 0`. -/
theorem sub_one_sq_eq_zero_of_mem_unipotentRadical {W : Submodule R M}
    {p : submoduleStabilizer W} (hp : p ∈ unipotentRadical W) :
    (((p : GeneralLinearGroup R M) : Module.End R M) - 1) ^ 2 = 0 := by
  rcases mem_unipotentRadical_iff.mp hp with ⟨hfix, hmod⟩
  ext x
  rw [sq, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self,
    one_apply_eq_self, LinearMap.zero_apply]
  exact sub_eq_zero.mpr (hfix _ (hmod x))

/-- Every element of `unipotentRadical W` is unipotent in `GeneralLinearGroup R M`. -/
theorem isUnipotent_of_mem_unipotentRadical {W : Submodule R M} {p : submoduleStabilizer W}
    (hp : p ∈ unipotentRadical W) :
    IsUnipotent (p : GeneralLinearGroup R M) :=
  (isUnipotent_def _).mpr ⟨2, sub_one_sq_eq_zero_of_mem_unipotentRadical hp⟩

/-- Unconditional unipotent shear `id_M + ι_W ∘ φ ∘ q_W` for `φ : (M ⧸ W) →ₗ[R] W`. -/
def unipotentShear (W : Submodule R M) (φ : (M ⧸ W) →ₗ[R] W) : GeneralLinearGroup R M where
  val := LinearMap.id + W.subtype ∘ₗ φ ∘ₗ W.mkQ
  inv := LinearMap.id - W.subtype ∘ₗ φ ∘ₗ W.mkQ
  val_inv := by ext x; simp [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.coe_mem _)]
  inv_val := by ext x; simp [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.coe_mem _)]

@[simp, grind =] theorem val_unipotentShear (W : Submodule R M) (φ : (M ⧸ W) →ₗ[R] W) :
    (unipotentShear W φ : Module.End R M) = LinearMap.id + W.subtype ∘ₗ φ ∘ₗ W.mkQ := rfl

@[simp, grind =] theorem unipotentShear_apply (W : Submodule R M) (φ : (M ⧸ W) →ₗ[R] W) (x : M) :
    (unipotentShear W φ : M →ₗ[R] M) x = x + (φ (W.mkQ x) : M) := rfl

@[simp, grind =] theorem unipotentShear_inv_apply (W : Submodule R M)
    (φ : (M ⧸ W) →ₗ[R] W) (x : M) :
    (↑(unipotentShear W φ)⁻¹ : M →ₗ[R] M) x = x - (φ (W.mkQ x) : M) := rfl

@[simp] theorem unipotentShear_zero (W : Submodule R M) : unipotentShear W 0 = 1 := by ext x; simp

@[simp] theorem unipotentShear_add (W : Submodule R M) (φ₁ φ₂ : (M ⧸ W) →ₗ[R] W) :
    unipotentShear W (φ₁ + φ₂) = unipotentShear W φ₁ * unipotentShear W φ₂ := by
  ext x
  simp only [Units.val_mul, mul_apply_eq_comp, unipotentShear_apply, map_add, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.coe_mem _), add_zero, map_zero,
    ZeroMemClass.coe_zero, LinearMap.add_apply, Submodule.coe_add]
  abel

@[simp] theorem unipotentShear_neg (W : Submodule R M) (φ : (M ⧸ W) →ₗ[R] W) :
    unipotentShear W (-φ) = (unipotentShear W φ)⁻¹ := by ext x; simp [sub_eq_add_neg]

/-- Every `unipotentShear W φ` stabilizes `W`. -/
theorem unipotentShear_mem_submoduleStabilizer (W : Submodule R M) (φ : (M ⧸ W) →ₗ[R] W) :
    unipotentShear W φ ∈ submoduleStabilizer W :=
  mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo.mpr
    ⟨fun x hx ↦ W.add_mem hx (φ (W.mkQ x)).property, fun x hx ↦ W.sub_mem hx (φ (W.mkQ x)).property⟩

/-- Group homomorphism `Multiplicative ((M ⧸ W) →ₗ[R] W) →* submoduleStabilizer W`. -/
def unipotentShearHom (W : Submodule R M) :
    Multiplicative ((M ⧸ W) →ₗ[R] W) →* submoduleStabilizer W where
  toFun φ := ⟨unipotentShear W (Multiplicative.toAdd φ),
    unipotentShear_mem_submoduleStabilizer W (Multiplicative.toAdd φ)⟩
  map_one' := Subtype.ext (unipotentShear_zero W)
  map_mul' φ₁ φ₂ := Subtype.ext (unipotentShear_add W (Multiplicative.toAdd φ₁)
    (Multiplicative.toAdd φ₂))

@[simp, grind =] theorem coe_unipotentShearHom_apply (W : Submodule R M)
    (φ : Multiplicative ((M ⧸ W) →ₗ[R] W)) :
    (unipotentShearHom W φ : GeneralLinearGroup R M) =
      unipotentShear W (Multiplicative.toAdd φ) := rfl

/-- Every `unipotentShearHom W φ` lies in `unipotentRadical W`. -/
theorem unipotentShearHom_mem_unipotentRadical (W : Submodule R M)
    (φ : Multiplicative ((M ⧸ W) →ₗ[R] W)) :
    unipotentShearHom W φ ∈ unipotentRadical W :=
  mem_unipotentRadical_iff.mpr
    ⟨fun _ hw ↦ by simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw],
     fun _ ↦ by simp⟩

/-- Homomorphism `(M ⧸ W) →ₗ[R] W` extracted unconditionally from `u : unipotentRadical W`. -/
def shearLinearMapOfMemUnipotentRadical {W : Submodule R M} (u : unipotentRadical W) :
    (M ⧸ W) →ₗ[R] W :=
  W.liftQ (((u.val.val : M →ₗ[R] M) - LinearMap.id).codRestrict W
      (fun x ↦ (mem_unipotentRadical_iff.mp u.property).2 x))
    (fun w hw ↦
      by rw [LinearMap.mem_ker]; ext; simp [(mem_unipotentRadical_iff.mp u.property).1 w hw])

@[simp, grind =] theorem coe_shearLinearMapOfMemUnipotentRadical_mk {W : Submodule R M}
    (u : unipotentRadical W) (x : M) :
    (shearLinearMapOfMemUnipotentRadical u (Submodule.Quotient.mk x) : M) =
      (u.val.val : M →ₗ[R] M) x - x := rfl

/-- Unconditional group isomorphism `Multiplicative ((M ⧸ W) →ₗ[R] W) ≃* unipotentRadical W`. -/
def unipotentShearEquiv (W : Submodule R M) :
    Multiplicative ((M ⧸ W) →ₗ[R] W) ≃* unipotentRadical W where
  toFun φ := ⟨unipotentShearHom W φ, unipotentShearHom_mem_unipotentRadical W φ⟩
  invFun u := Multiplicative.ofAdd (shearLinearMapOfMemUnipotentRadical u)
  left_inv φ := Multiplicative.toAdd.injective <|
    Submodule.quot_hom_ext W _ _ fun _ ↦ Subtype.ext (by simp)
  right_inv u := by ext x; simp [add_sub_cancel]
  map_mul' φ₁ φ₂ := Subtype.ext (map_mul (unipotentShearHom W) φ₁ φ₂)

theorem unipotentShearEquiv_def (W : Submodule R M) (φ : Multiplicative ((M ⧸ W) →ₗ[R] W)) :
    (unipotentShearEquiv W φ : submoduleStabilizer W) = unipotentShearHom W φ := rfl

@[simp, grind =] theorem coe_unipotentShearEquiv_apply (W : Submodule R M)
    (φ : Multiplicative ((M ⧸ W) →ₗ[R] W)) :
    ((unipotentShearEquiv W φ : submoduleStabilizer W) : GeneralLinearGroup R M) =
      unipotentShear W (Multiplicative.toAdd φ) := rfl

@[simp, grind =] theorem unipotentShearEquiv_symm_apply (W : Submodule R M)
    (u : unipotentRadical W) : (unipotentShearEquiv W).symm u =
      Multiplicative.ofAdd (shearLinearMapOfMemUnipotentRadical u) := rfl

/-- The unconditional shear homomorphism `unipotentShearHom W` is injective. -/
theorem unipotentShearHom_injective (W : Submodule R M) :
    Function.Injective (unipotentShearHom W) :=
  fun _ _ h ↦ (unipotentShearEquiv W).injective (Subtype.ext h)

@[simp] theorem range_unipotentShearHom (W : Submodule R M) :
    (unipotentShearHom W).range = unipotentRadical W := by
  ext p
  exact ⟨by rintro ⟨φ, rfl⟩; exact unipotentShearHom_mem_unipotentRadical W φ,
    fun hp ↦ ⟨(unipotentShearEquiv W).symm ⟨p, hp⟩,
      congrArg Subtype.val ((unipotentShearEquiv W).apply_symm_apply ⟨p, hp⟩)⟩⟩

/-- Elements of `unipotentRadical W` commute with one another. -/
theorem mul_comm_of_mem_unipotentRadical {W : Submodule R M} {p q : submoduleStabilizer W}
    (hp : p ∈ unipotentRadical W) (hq : q ∈ unipotentRadical W) :
    p * q = q * p := by
  have hcomm : (⟨p, hp⟩ : unipotentRadical W) * ⟨q, hq⟩ = ⟨q, hq⟩ * ⟨p, hp⟩ :=
    (unipotentShearEquiv W).symm.injective (by rw [map_mul, map_mul, mul_comm])
  exact congrArg Subtype.val hcomm

/-- Conjugation action of `GL_R(W) × GL_R(M ⧸ W)` on `Multiplicative ((M ⧸ W) →ₗ[R] W)`
sending `(g₁, g₂)` to `φ ↦ g₁ ∘ₗ φ ∘ₗ g₂⁻¹`. -/
def leviMulAut (W : Submodule R M) :
    GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W) →*
      MulAut (Multiplicative ((M ⧸ W) →ₗ[R] W)) where
  toFun g :=
    { toFun := fun φ ↦ Multiplicative.ofAdd
        ((g.1 : W →ₗ[R] W) ∘ₗ Multiplicative.toAdd φ ∘ₗ (↑g.2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W)))
      invFun := fun φ ↦ Multiplicative.ofAdd
        ((↑g.1⁻¹ : W →ₗ[R] W) ∘ₗ Multiplicative.toAdd φ ∘ₗ (g.2 : (M ⧸ W) →ₗ[R] (M ⧸ W)))
      left_inv := fun φ ↦ Multiplicative.toAdd.injective <| by
        change ((↑g.1⁻¹ : W →ₗ[R] W) * (g.1 : W →ₗ[R] W)) ∘ₗ Multiplicative.toAdd φ ∘ₗ
          ((↑g.2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W)) * (g.2 : (M ⧸ W) →ₗ[R] (M ⧸ W))) = _
        simp only [Units.inv_mul]; rfl
      right_inv := fun φ ↦ Multiplicative.toAdd.injective <| by
        change ((g.1 : W →ₗ[R] W) * (↑g.1⁻¹ : W →ₗ[R] W)) ∘ₗ Multiplicative.toAdd φ ∘ₗ
          ((g.2 : (M ⧸ W) →ₗ[R] (M ⧸ W)) * (↑g.2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W))) = _
        simp only [Units.mul_inv]; rfl
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective <|
        Submodule.quot_hom_ext W _ _ fun _ ↦ by simp }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' g h := MulEquiv.ext fun φ ↦ Multiplicative.toAdd.injective <| by
    have hinv : (↑(g * h).2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W)) =
        (↑h.2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W)) ∘ₗ (↑g.2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W)) := by
      change (↑(g.2 * h.2)⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W)) = _; rw [mul_inv_rev]; rfl
    change ((g.1 : W →ₗ[R] W) ∘ₗ (h.1 : W →ₗ[R] W)) ∘ₗ Multiplicative.toAdd φ ∘ₗ
        (↑(g * h).2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W)) = _
    rw [hinv]; rfl

@[simp, grind =] theorem toAdd_leviMulAut_apply (W : Submodule R M)
    (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W))
    (φ : Multiplicative ((M ⧸ W) →ₗ[R] W)) : Multiplicative.toAdd (leviMulAut W g φ) =
      (g.1 : W →ₗ[R] W) ∘ₗ Multiplicative.toAdd φ ∘ₗ (↑g.2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W)) := rfl

@[simp, grind =] theorem leviMulAut_ofAdd (W : Submodule R M)
    (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) (φ : (M ⧸ W) →ₗ[R] W) :
    leviMulAut W g (Multiplicative.ofAdd φ) =
      Multiplicative.ofAdd ((g.1 : W →ₗ[R] W) ∘ₗ φ ∘ₗ (↑g.2⁻¹ : (M ⧸ W) →ₗ[R] (M ⧸ W))) := rfl

/-- Conjugation of `unipotentShearHom W φ` by `p` acts via `leviMulAut W (leviHom W p)`. -/
theorem conj_unipotentShearHom_eq (W : Submodule R M) (p : submoduleStabilizer W)
    (φ : Multiplicative ((M ⧸ W) →ₗ[R] W)) :
    p * unipotentShearHom W φ * p⁻¹ = unipotentShearHom W (leviMulAut W (leviHom W p) φ) := by
  refine Subtype.ext <| Units.ext <| LinearMap.ext fun x ↦ ?_
  change (p.val : M →ₗ[R] M)
      ((unipotentShear W (Multiplicative.toAdd φ) : M →ₗ[R] M) ((↑p.val⁻¹ : M →ₗ[R] M) x)) =
    (unipotentShear W (Multiplicative.toAdd (leviMulAut W (leviHom W p) φ)) : M →ₗ[R] M) x
  have hcancel : (p.val : M →ₗ[R] M) ((↑p.val⁻¹ : M →ₗ[R] M) x) = x :=
    LinearMap.congr_fun p.val.val_inv x
  rw [unipotentShear_apply, map_add, unipotentShear_apply, toAdd_leviMulAut_apply, hcancel]; rfl

/-- Given `IsCompl W W'`, transporting `(g₁, g₂)` across `W.prodEquivOfIsCompl W' hW` and
`W.quotientEquivOfIsCompl W' hW` defines a group homomorphism into `GeneralLinearGroup R M`. -/
noncomputable def leviSectionAmbientHom {W W' : Submodule R M} (hW : IsCompl W W') :
    GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W) →* GeneralLinearGroup R M where
  toFun g := congrLinearEquiv (W.prodEquivOfIsCompl W' hW)
    (prodMap g.1 (congrLinearEquiv (W.quotientEquivOfIsCompl W' hW) g.2))
  map_one' := by
    change congrLinearEquiv (W.prodEquivOfIsCompl W' hW)
      (prodMap 1 (congrLinearEquiv (W.quotientEquivOfIsCompl W' hW) 1)) = 1
    rw [map_one, prodMap_one, map_one]
  map_mul' g h := by
    change congrLinearEquiv (W.prodEquivOfIsCompl W' hW)
      (prodMap (g.1 * h.1) (congrLinearEquiv (W.quotientEquivOfIsCompl W' hW) (g.2 * h.2))) = _
    rw [map_mul, prodMap_mul, map_mul]

/-- Action of `leviSectionAmbientHom hW g` on a decomposed sum `w + w'`. -/
theorem leviSectionAmbientHom_apply_add {W W' : Submodule R M} (hW : IsCompl W W')
    (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) (w : W) (w' : W') :
    (leviSectionAmbientHom hW g : M →ₗ[R] M) ((w : M) + (w' : M)) =
      ((g.1 : W →ₗ[R] W) w : M) +
        (W.quotientEquivOfIsCompl W' hW
          ((g.2 : (M ⧸ W) →ₗ[R] (M ⧸ W)) (W.mkQ (w' : M))) : M) := by
  have hpair : (W.prodEquivOfIsCompl W' hW).symm ((w : M) + (w' : M)) = (w, w') :=
    (W.prodEquivOfIsCompl W' hW).injective (by simp)
  change (W.prodEquivOfIsCompl W' hW)
    ((prodMap g.1 (congrLinearEquiv (W.quotientEquivOfIsCompl W' hW) g.2)).toLinearEquiv
      ((W.prodEquivOfIsCompl W' hW).symm ((w : M) + (w' : M)))) = _
  rw [hpair]
  change (W.prodEquivOfIsCompl W' hW)
    ((prodMap g.1 (congrLinearEquiv (W.quotientEquivOfIsCompl W' hW) g.2) :
      Module.End R (W × W')) (w, w')) = _
  rw [prodMap_apply, Submodule.coe_prodEquivOfIsCompl']; rfl

/-- Canonical Levi splitting `GL_R(W) × GL_R(M ⧸ W) →* submoduleStabilizer W` for `IsCompl W W'`. -/
noncomputable def leviSection {W W' : Submodule R M} (hW : IsCompl W W') :
    GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W) →* submoduleStabilizer W :=
  (leviSectionAmbientHom hW).codRestrict (submoduleStabilizer W) fun g ↦
    mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo.mpr
      ⟨fun x hx ↦ by
         have hl : (leviSectionAmbientHom hW g : M →ₗ[R] M) x = ((g.1 : W →ₗ[R] W) ⟨x, hx⟩ : M) :=
           by simpa using leviSectionAmbientHom_apply_add hW g ⟨x, hx⟩ 0
         rw [hl]; exact ((g.1 : W →ₗ[R] W) ⟨x, hx⟩).property,
       fun x hx ↦ by
         rw [← map_inv]
         have hl : (leviSectionAmbientHom hW g⁻¹ : M →ₗ[R] M) x =
             ((↑g.1⁻¹ : W →ₗ[R] W) ⟨x, hx⟩ : M) :=
           by simpa using leviSectionAmbientHom_apply_add hW g⁻¹ ⟨x, hx⟩ 0
         rw [hl]; exact ((↑g.1⁻¹ : W →ₗ[R] W) ⟨x, hx⟩).property⟩

theorem leviSection_def {W W' : Submodule R M} (hW : IsCompl W W')
    (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) :
    (leviSection hW g : GeneralLinearGroup R M) = leviSectionAmbientHom hW g := rfl

@[simp, grind =] theorem coe_leviSection_apply_left {W W' : Submodule R M} (hW : IsCompl W W')
    (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) (w : W) :
    ((leviSection hW g : GeneralLinearGroup R M) : M →ₗ[R] M) (w : M) =
      ((g.1 : W →ₗ[R] W) w : M) := by
  simpa [leviSection_def] using leviSectionAmbientHom_apply_add hW g w 0

@[simp, grind =] theorem coe_leviSection_apply_right {W W' : Submodule R M} (hW : IsCompl W W')
    (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) (w' : W') :
    ((leviSection hW g : GeneralLinearGroup R M) : M →ₗ[R] M) (w' : M) =
      (W.quotientEquivOfIsCompl W' hW
        ((g.2 : (M ⧸ W) →ₗ[R] (M ⧸ W)) (W.mkQ (w' : M))) : M) := by
  simpa [leviSection_def] using leviSectionAmbientHom_apply_add hW g 0 w'

@[simp, grind =] theorem restrictSubmoduleHom_leviSection {W W' : Submodule R M}
    (hW : IsCompl W W') (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) :
    restrictSubmoduleHom W (leviSection hW g) = g.1 :=
  Units.ext <| LinearMap.ext fun w ↦ Subtype.ext (coe_leviSection_apply_left hW g w)

@[simp, grind =] theorem quotientSubmoduleHom_leviSection {W W' : Submodule R M}
    (hW : IsCompl W W') (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) :
    quotientSubmoduleHom W (leviSection hW g) = g.2 := by
  refine Units.ext <| Submodule.quot_hom_ext W _ _ fun x ↦ ?_
  obtain ⟨⟨w, w'⟩, hsum⟩ := (W.prodEquivOfIsCompl W' hW).surjective x
  change (w : M) + (w' : M) = x at hsum
  rw [← hsum, quotientSubmoduleHom_mk]
  change W.mkQ ((leviSectionAmbientHom hW g : M →ₗ[R] M) ((w : M) + (w' : M))) =
    (g.2 : (M ⧸ W) →ₗ[R] (M ⧸ W)) (W.mkQ ((w : M) + (w' : M)))
  rw [leviSectionAmbientHom_apply_add hW g w w', map_add, map_add,
    show W.mkQ (((g.1 : W →ₗ[R] W) w : M)) = 0 from
      (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.coe_mem _),
    show W.mkQ (w : M) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.coe_mem _),
    zero_add, zero_add]
  exact Submodule.mk_quotientEquivOfIsCompl_apply hW _

/-- `leviSection hW` splits `leviHom W` on the right: `leviHom W (leviSection hW g) = g`. -/
@[grind =] theorem leviHom_leviSection {W W' : Submodule R M} (hW : IsCompl W W')
    (g : GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) :
    leviHom W (leviSection hW g) = g := by simp

/-- Composition of `leviHom W` with `leviSection hW` is the identity homomorphism. -/
@[simp] theorem leviHom_comp_leviSection {W W' : Submodule R M} (hW : IsCompl W W') :
    (leviHom W).comp (leviSection hW) = MonoidHom.id _ :=
  MonoidHom.ext (leviHom_leviSection hW)

/-- The Levi section associated to a direct-sum complement `W'` is injective. -/
theorem leviSection_injective {W W' : Submodule R M} (hW : IsCompl W W') :
    Function.Injective (leviSection hW) :=
  Function.LeftInverse.injective (leviHom_leviSection hW)

/-- Whenever `W` admits a complementary submodule `W'`, `leviHom W` is surjective. -/
theorem leviHom_surjective_of_isCompl {W W' : Submodule R M} (hW : IsCompl W W') :
    Function.Surjective (leviHom W) :=
  Function.RightInverse.surjective (leviHom_leviSection hW)

/-- `p * (leviSection hW (leviHom W p))⁻¹` lies in `unipotentRadical W`. -/
theorem mul_inv_leviSection_mem_unipotentRadical {W W' : Submodule R M} (hW : IsCompl W W')
    (p : submoduleStabilizer W) : p * (leviSection hW (leviHom W p))⁻¹ ∈ unipotentRadical W := by
  rw [unipotentRadical_def, MonoidHom.mem_ker, map_mul, map_inv, leviHom_leviSection,
    mul_inv_cancel]

/-- Explicit semidirect product isomorphism for `submoduleStabilizer W` when `IsCompl W W'`. -/
noncomputable def parabolicSemidirectEquiv {W W' : Submodule R M} (hW : IsCompl W W') :
    Multiplicative ((M ⧸ W) →ₗ[R] W) ⋊[leviMulAut W]
      (GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) ≃* submoduleStabilizer W :=
  let toHom : Multiplicative ((M ⧸ W) →ₗ[R] W) ⋊[leviMulAut W]
      (GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W)) →* submoduleStabilizer W :=
    SemidirectProduct.lift (unipotentShearHom W) (leviSection hW) fun g ↦ MonoidHom.ext fun φ ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have hconj := conj_unipotentShearHom_eq W (leviSection hW g) φ
      rw [leviHom_leviSection hW g] at hconj; exact hconj.symm
  { toFun := toHom
    invFun := fun p ↦
      ⟨(unipotentShearEquiv W).symm ⟨p * (leviSection hW (leviHom W p))⁻¹,
          mul_inv_leviSection_mem_unipotentRadical hW p⟩, leviHom W p⟩
    left_inv := fun ⟨φ, g⟩ ↦ by
      have hto : toHom ⟨φ, g⟩ = unipotentShearHom W φ * leviSection hW g := rfl
      have hlevi : leviHom W (toHom ⟨φ, g⟩) = g := by
        rw [hto, map_mul, show leviHom W (unipotentShearHom W φ) = 1 from
          unipotentShearHom_mem_unipotentRadical W φ, one_mul, leviHom_leviSection]
      refine SemidirectProduct.ext ?_ hlevi
      have hsub : (⟨toHom ⟨φ, g⟩ * (leviSection hW (leviHom W (toHom ⟨φ, g⟩)))⁻¹,
          mul_inv_leviSection_mem_unipotentRadical hW (toHom ⟨φ, g⟩)⟩ :
          unipotentRadical W) = unipotentShearEquiv W φ :=
        Subtype.ext <| by
          change toHom ⟨φ, g⟩ * (leviSection hW (leviHom W (toHom ⟨φ, g⟩)))⁻¹ =
            unipotentShearHom W φ
          rw [hlevi, hto, mul_inv_cancel_right]
      exact (congrArg (unipotentShearEquiv W).symm hsub).trans
        ((unipotentShearEquiv W).symm_apply_apply φ)
    right_inv := fun p ↦ by
      let u : unipotentRadical W :=
        ⟨p * (leviSection hW (leviHom W p))⁻¹, mul_inv_leviSection_mem_unipotentRadical hW p⟩
      change unipotentShearHom W ((unipotentShearEquiv W).symm u) * leviSection hW (leviHom W p) = p
      have happly : unipotentShearHom W ((unipotentShearEquiv W).symm u) = u.val :=
        congrArg Subtype.val ((unipotentShearEquiv W).apply_symm_apply u)
      rw [happly]; exact inv_mul_cancel_right _ _
    map_mul' := toHom.map_mul }

@[simp, grind =] theorem parabolicSemidirectEquiv_apply {W W' : Submodule R M} (hW : IsCompl W W')
    (x : Multiplicative ((M ⧸ W) →ₗ[R] W) ⋊[leviMulAut W]
      (GeneralLinearGroup R W × GeneralLinearGroup R (M ⧸ W))) :
    parabolicSemidirectEquiv hW x = unipotentShearHom W x.left * leviSection hW x.right := rfl

@[simp, grind =] theorem right_parabolicSemidirectEquiv_symm_apply {W W' : Submodule R M}
    (hW : IsCompl W W') (p : submoduleStabilizer W) :
    ((parabolicSemidirectEquiv hW).symm p).right = leviHom W p := rfl

@[simp, grind =] theorem left_parabolicSemidirectEquiv_symm_apply {W W' : Submodule R M}
    (hW : IsCompl W W') (p : submoduleStabilizer W) :
    ((parabolicSemidirectEquiv hW).symm p).left =
      (unipotentShearEquiv W).symm ⟨p * (leviSection hW (leviHom W p))⁻¹,
        mul_inv_leviSection_mem_unipotentRadical hW p⟩ := rfl

end LeviAndUnipotent

section UncomplementedSharpness

private lemma smul_six_mod_five_eq_self (x : ℤ) :
    ((6 : ℤ) • (Submodule.Quotient.mk x : ℤ ⧸ Submodule.span ℤ {(5 : ℤ)})) =
      Submodule.Quotient.mk x := by
  change Submodule.Quotient.mk ((6 : ℤ) * x) = Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq, Ideal.mem_span_singleton]; exact ⟨x, by ring⟩

/-- Multiplication by `2` modulo `5` as an element of `GL_ℤ(ℤ ⧸ 5ℤ)` (with inverse `3`). -/
def mulTwoModFiveGL : GeneralLinearGroup ℤ (ℤ ⧸ Submodule.span ℤ {(5 : ℤ)}) where
  val := (2 : ℤ) • LinearMap.id
  inv := (3 : ℤ) • LinearMap.id
  val_inv := Submodule.quot_hom_ext _ _ _ fun x ↦ by
    change (2 : ℤ) • ((3 : ℤ) • (Submodule.Quotient.mk x : ℤ ⧸ Submodule.span ℤ {(5 : ℤ)})) = _
    rw [← mul_smul]; exact smul_six_mod_five_eq_self x
  inv_val := Submodule.quot_hom_ext _ _ _ fun x ↦ by
    change (3 : ℤ) • ((2 : ℤ) • (Submodule.Quotient.mk x : ℤ ⧸ Submodule.span ℤ {(5 : ℤ)})) = _
    rw [← mul_smul]; exact smul_six_mod_five_eq_self x

theorem mulTwoModFiveGL_def : (mulTwoModFiveGL : Module.End ℤ (ℤ ⧸ Submodule.span ℤ {(5 : ℤ)})) =
    (2 : ℤ) • LinearMap.id := rfl

@[simp, grind =] theorem mulTwoModFiveGL_apply (q : ℤ ⧸ Submodule.span ℤ {(5 : ℤ)}) :
    (mulTwoModFiveGL : Module.End ℤ (ℤ ⧸ Submodule.span ℤ {(5 : ℤ)})) q = (2 : ℤ) • q := rfl

/-- `mulTwoModFiveGL` lies outside the range of `quotientSubmoduleHom (5ℤ)`. -/
theorem mulTwoModFiveGL_notMem_range_quotientSubmoduleHom :
    mulTwoModFiveGL ∉ (quotientSubmoduleHom (Submodule.span ℤ {(5 : ℤ)})).range := by
  rintro ⟨p, hp⟩
  have hunit : IsUnit ((p.val : ℤ →ₗ[ℤ] ℤ) 1) :=
    isUnit_iff_dvd_one.mpr ⟨(↑p.val⁻¹ : ℤ →ₗ[ℤ] ℤ) 1, by
    have hmul : (p.val : ℤ →ₗ[ℤ] ℤ) ((↑p.val⁻¹ : ℤ →ₗ[ℤ] ℤ) 1) = 1 :=
      LinearMap.congr_fun p.val.val_inv 1
    have hlin : (p.val : ℤ →ₗ[ℤ] ℤ) ((↑p.val⁻¹ : ℤ →ₗ[ℤ] ℤ) 1) =
        ((↑p.val⁻¹ : ℤ →ₗ[ℤ] ℤ) 1) * ((p.val : ℤ →ₗ[ℤ] ℤ) 1) := by
      simpa [zsmul_eq_mul] using map_zsmul (p.val : ℤ →ₗ[ℤ] ℤ) ((↑p.val⁻¹ : ℤ →ₗ[ℤ] ℤ) 1) 1
    linarith⟩
  let Q := ℤ ⧸ Submodule.span ℤ {(5 : ℤ)}
  have hm2 := congrArg (fun f : GeneralLinearGroup ℤ Q ↦
    (f : Q →ₗ[ℤ] Q) (Submodule.Quotient.mk (1 : ℤ))) hp
  change Submodule.Quotient.mk ((p.val : ℤ →ₗ[ℤ] ℤ) 1) = Submodule.Quotient.mk (2 : ℤ) at hm2
  rw [Submodule.Quotient.eq, Ideal.mem_span_singleton] at hm2
  rcases hm2 with ⟨k, hk⟩; rcases Int.isUnit_iff.mp hunit with h1 | hm1 <;> omega

/-- For the uncomplemented `ℤ`-submodule `5ℤ ≤ ℤ`, `leviHom (5ℤ)` is not surjective. -/
theorem not_surjective_leviHom_span_five :
    ¬ Function.Surjective (leviHom (Submodule.span ℤ {(5 : ℤ)})) := fun hsurj ↦
  let ⟨p, hp⟩ := hsurj (1, mulTwoModFiveGL)
  mulTwoModFiveGL_notMem_range_quotientSubmoduleHom ⟨p, (Prod.ext_iff.mp hp).2⟩

end UncomplementedSharpness

section FlagUnipotent

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma end_sub_one_pow_apply_mem_of_filtration {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    {f : Module.End R M} (hf : ∀ i : Fin n, ∀ x ∈ F i.succ, (f - 1) x ∈ F i.castSucc) :
    ∀ k : ℕ, ∀ hk : k ≤ n, ∀ x ∈ F (Fin.last n),
      ((f - 1) ^ k) x ∈ F ⟨n - k, by omega⟩
  | 0, _, x, hx => by
      have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
      rw [pow_zero, one_apply_eq_self, hlast]; exact hx
  | k + 1, hk, x, hx => by
      have hih := end_sub_one_pow_apply_mem_of_filtration hf k (by omega) x hx
      let i : Fin n := ⟨n - (k + 1), by omega⟩
      have hi_succ : i.succ = ⟨n - k, by omega⟩ := by ext; change (n - (k + 1)) + 1 = n - k; omega
      rw [pow_succ', mul_apply_eq_comp]
      rw [← hi_succ] at hih
      exact hf i _ hih

/-- If `(f - 1)(F_{i+1}) ⊆ F_i` along `0 = F_0 ≤ ⋯ ≤ F_n = ⊤`, then `(f - 1) ^ n = 0`. -/
theorem end_sub_one_pow_eq_zero_of_filtration {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hbot : F 0 = ⊥) (htop : F (Fin.last n) = ⊤) {f : Module.End R M}
    (hf : ∀ i : Fin n, ∀ x ∈ F i.succ, (f - 1) x ∈ F i.castSucc) :
    (f - 1) ^ n = 0 := by
  ext x
  have hmem := end_sub_one_pow_apply_mem_of_filtration hf n le_rfl x (htop ▸ Submodule.mem_top)
  have hzero_idx : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
  rwa [hzero_idx, hbot, Submodule.mem_bot] at hmem

private lemma mapsTo_filtration_of_sub_mem {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hmono : Monotone F) (hbot : F 0 = ⊥) {f : Module.End R M}
    (hf : ∀ i : Fin n, ∀ x ∈ F i.succ, f x - x ∈ F i.castSucc) (j : Fin (n + 1)) :
    ∀ x ∈ F j, f x ∈ F j :=
  Fin.cases (fun x hx ↦ by rw [hbot, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
    (fun i x hx ↦ by
      simpa [sub_add_cancel] using
        (F i.succ).add_mem (hmono (Fin.castSucc_le_succ i) (hf i x hx)) hx) j

private lemma neg_sub_one_pow_mem_of_pos {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hmono : Monotone F) (hbot : F 0 = ⊥) {f : Module.End R M}
    (hf : ∀ i : Fin n, ∀ x ∈ F i.succ, f x - x ∈ F i.castSucc) (i : Fin n) {x : M}
    (hx : x ∈ F i.succ) :
    ∀ m : ℕ, (((-(f - 1)) ^ (m + 1)) x) ∈ F i.castSucc
  | 0 => by
      simp only [zero_add, pow_one, LinearMap.neg_apply, LinearMap.sub_apply, one_apply_eq_self]
      exact (F i.castSucc).neg_mem (hf i x hx)
  | m + 1 => by
      rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.sub_apply,
        one_apply_eq_self]
      refine (F i.castSucc).neg_mem ?_
      refine Fin.cases (fun hm0 ↦ ?_) (fun k hmk ↦ hmono (Fin.castSucc_le_succ k) (hf k _ hmk))
        i.castSucc (neg_sub_one_pow_mem_of_pos hmono hbot hf i hx m)
      rw [hbot, Submodule.mem_bot] at hm0 ⊢
      rw [hm0, map_zero, sub_self]

/-- Subgroup of automorphisms acting trivially on the successive quotients of a finite filtration
`0 = F 0 ≤ ⋯ ≤ F n = ⊤`. -/
def flagUnipotentSubgroup {n : ℕ} (F : Fin (n + 1) → Submodule R M) (hmono : Monotone F)
    (hbot : F 0 = ⊥) (htop : F (Fin.last n) = ⊤) : Subgroup (GeneralLinearGroup R M) where
  carrier := {g | ∀ i : Fin n, ∀ x ∈ F i.succ, (g : Module.End R M) x - x ∈ F i.castSucc}
  one_mem' _ _ _ := by simp
  mul_mem' {g h} hg hh i x hx := by
    have hhx := mapsTo_filtration_of_sub_mem hmono hbot hh i.succ x hx
    simpa [Units.val_mul, mul_apply_eq_comp, sub_add_sub_cancel] using
      (F i.castSucc).add_mem (hg i _ hhx) (hh i x hx)
  inv_mem' {g} hg i x hx := by
    rcases n with _ | k
    · exact Fin.elim0 i
    · let η : Module.End R M := (g : Module.End R M) - 1
      have hη_pow : (-η) ^ (k + 1) = 0 := by
        rw [neg_pow, end_sub_one_pow_eq_zero_of_filtration hbot htop fun j y hy ↦ by
          simpa [η, LinearMap.sub_apply, one_apply_eq_self] using hg j y hy, mul_zero]
      let S : Module.End R M := ∑ m ∈ Finset.range (k + 1), (-η) ^ m
      have hmul : (g : Module.End R M) * S = 1 := by
        rw [show (g : Module.End R M) = 1 - (-η) by simp [η]]
        simpa [S, hη_pow] using mul_neg_geom_sum (-η) (k + 1)
      have hinv_eq : (↑g⁻¹ : Module.End R M) = S := by
        calc (↑g⁻¹ : Module.End R M) = (↑g⁻¹ : Module.End R M) * ((g : Module.End R M) * S) := by
               rw [hmul, mul_one]
          _ = ((↑g⁻¹ : Module.End R M) * (g : Module.End R M)) * S := (mul_assoc _ _ _).symm
          _ = S := by simp
      change (↑g⁻¹ : Module.End R M) x - x ∈ F i.castSucc
      have hsum : S = 1 + ∑ m ∈ Finset.range k, (-η) ^ (m + 1) := by
        simpa [S, add_comm] using Finset.sum_range_succ' (fun m ↦ (-η) ^ m) k
      rw [hinv_eq, hsum, LinearMap.add_apply, one_apply_eq_self, add_sub_cancel_left,
        LinearMap.sum_apply]
      exact Submodule.sum_mem (F i.castSucc) fun m _ ↦
        neg_sub_one_pow_mem_of_pos hmono hbot hg i hx m

@[simp, grind =] theorem mem_flagUnipotentSubgroup_iff {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hmono : Monotone F) (hbot : F 0 = ⊥) (htop : F (Fin.last n) = ⊤) {g : GeneralLinearGroup R M} :
    g ∈ flagUnipotentSubgroup F hmono hbot htop ↔
      ∀ i : Fin n, ∀ x ∈ F i.succ, (g : Module.End R M) x - x ∈ F i.castSucc := Iff.rfl

/-- Every element of `flagUnipotentSubgroup` stabilizes every filtration step `F j`. -/
theorem flagUnipotentSubgroup_le_submoduleStabilizer {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hmono : Monotone F) (hbot : F 0 = ⊥) (htop : F (Fin.last n) = ⊤) (j : Fin (n + 1)) :
    flagUnipotentSubgroup F hmono hbot htop ≤ submoduleStabilizer (F j) := fun _ hg ↦
  mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo.mpr
    ⟨mapsTo_filtration_of_sub_mem hmono hbot
      ((mem_flagUnipotentSubgroup_iff hmono hbot htop).mp hg) j,
     mapsTo_filtration_of_sub_mem hmono hbot
      ((mem_flagUnipotentSubgroup_iff hmono hbot htop).mp
        ((flagUnipotentSubgroup F hmono hbot htop).inv_mem hg)) j⟩

/-- Every `g ∈ flagUnipotentSubgroup` satisfies `((g : Module.End R M) - 1) ^ n = 0`. -/
theorem sub_one_pow_eq_zero_of_mem_flagUnipotentSubgroup {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hmono : Monotone F) (hbot : F 0 = ⊥)
    (htop : F (Fin.last n) = ⊤) {g : GeneralLinearGroup R M}
    (hg : g ∈ flagUnipotentSubgroup F hmono hbot htop) :
    ((g : Module.End R M) - 1) ^ n = 0 :=
  end_sub_one_pow_eq_zero_of_filtration hbot htop fun i x hx ↦ by
    simpa [LinearMap.sub_apply, one_apply_eq_self] using
      (mem_flagUnipotentSubgroup_iff hmono hbot htop).mp hg i x hx

/-- Every element of `flagUnipotentSubgroup` is unipotent in `GeneralLinearGroup R M`. -/
theorem isUnipotent_of_mem_flagUnipotentSubgroup {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hmono : Monotone F) (hbot : F 0 = ⊥) (htop : F (Fin.last n) = ⊤)
    {g : GeneralLinearGroup R M} (hg : g ∈ flagUnipotentSubgroup F hmono hbot htop) :
    IsUnipotent g :=
  (isUnipotent_def g).mpr ⟨n, sub_one_pow_eq_zero_of_mem_flagUnipotentSubgroup hmono hbot htop hg⟩

/-- The product of any two elements of `flagUnipotentSubgroup` is unipotent. -/
theorem isUnipotent_mul_of_mem_flagUnipotentSubgroup {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hmono : Monotone F) (hbot : F 0 = ⊥) (htop : F (Fin.last n) = ⊤)
    {g h : GeneralLinearGroup R M} (hg : g ∈ flagUnipotentSubgroup F hmono hbot htop)
    (hh : h ∈ flagUnipotentSubgroup F hmono hbot htop) :
    IsUnipotent (g * h) :=
  isUnipotent_of_mem_flagUnipotentSubgroup hmono hbot htop
    ((flagUnipotentSubgroup F hmono hbot htop).mul_mem hg hh)

end FlagUnipotent

section HeisenbergFlagWitness

/-- The standard three-step coordinate flag `F_0 = {0} ≤ F_1 ≤ F_2 ≤ F_3 = ℤ³` on `Fin 3 → ℤ`,
where `F_j` consists of vectors supported on coordinates `< j`. -/
def stdThreeFlag (j : Fin 4) : Submodule ℤ (Fin 3 → ℤ) where
  carrier := {v | ∀ k : Fin 3, j.val ≤ k.val → v k = 0}
  zero_mem' _ _ := rfl
  add_mem' hv hw k hk := by simp [hv k hk, hw k hk]
  smul_mem' c _ hv k hk := by simp [hv k hk]

@[simp, grind =] theorem mem_stdThreeFlag_iff {j : Fin 4} {v : Fin 3 → ℤ} :
    v ∈ stdThreeFlag j ↔ ∀ k : Fin 3, j.val ≤ k.val → v k = 0 := Iff.rfl

/-- `stdThreeFlag` is monotone on `Fin 4`. -/
theorem stdThreeFlag_mono : Monotone stdThreeFlag :=
  fun _ _ hij _ hv k hjk ↦ hv k (le_trans hij hjk)

@[simp] theorem stdThreeFlag_zero : stdThreeFlag 0 = ⊥ := by
  ext v; rw [mem_stdThreeFlag_iff, Submodule.mem_bot]
  exact ⟨fun hv ↦ funext fun k ↦ hv k (Nat.zero_le _), by rintro rfl _ _; rfl⟩

@[simp] theorem stdThreeFlag_last : stdThreeFlag (Fin.last 3) = ⊤ := by
  ext v; simp only [mem_stdThreeFlag_iff, Submodule.mem_top, iff_true, Fin.val_last]; omega

/-- The elementary coordinate shear `v ↦ v + (v b) • e_a` on `Fin 3 → ℤ` for `a ≠ b`. -/
def finThreeCoordShear (a b : Fin 3) (hab : a ≠ b) : GeneralLinearGroup ℤ (Fin 3 → ℤ) where
  val := LinearMap.id + LinearMap.single ℤ (fun _ : Fin 3 ↦ ℤ) a ∘ₗ LinearMap.proj b
  inv := LinearMap.id - LinearMap.single ℤ (fun _ : Fin 3 ↦ ℤ) a ∘ₗ LinearMap.proj b
  val_inv := by
    ext v i; by_cases h : i = a
    · subst h; simp [Pi.single_eq_of_ne hab.symm]
    · simp [Pi.single_eq_of_ne h]
  inv_val := by
    ext v i; by_cases h : i = a
    · subst h; simp [Pi.single_eq_of_ne hab.symm]
    · simp [Pi.single_eq_of_ne h]

theorem finThreeCoordShear_def (a b : Fin 3) (hab : a ≠ b) :
    (finThreeCoordShear a b hab : Module.End ℤ (Fin 3 → ℤ)) =
      LinearMap.id + LinearMap.single ℤ (fun _ : Fin 3 ↦ ℤ) a ∘ₗ LinearMap.proj b := rfl

@[simp, grind =] theorem finThreeCoordShear_apply (a b : Fin 3) (hab : a ≠ b) (v : Fin 3 → ℤ)
    (i : Fin 3) :
    (finThreeCoordShear a b hab : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ)) v i =
      if i = a then v a + v b else v i := by
  change v i + (Pi.single a (v b) : Fin 3 → ℤ) i = _; by_cases h : i = a <;> simp [h]

/-- The `(1, 2)`-shear `u₁₂(x, y, z) = (x + y, y, z)` in `GeneralLinearGroup ℤ (Fin 3 → ℤ)`. -/
def heisenbergUpper12 : GeneralLinearGroup ℤ (Fin 3 → ℤ) := finThreeCoordShear 0 1 (by decide)

theorem heisenbergUpper12_def : heisenbergUpper12 = finThreeCoordShear 0 1 (by decide) := rfl

@[simp, grind =] theorem heisenbergUpper12_apply (v : Fin 3 → ℤ) (i : Fin 3) :
    (heisenbergUpper12 : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ)) v i =
      if i = 0 then v 0 + v 1 else v i := finThreeCoordShear_apply 0 1 (by decide) v i

/-- The `(2, 3)`-shear `u₂₃(x, y, z) = (x, y + z, z)` in `GeneralLinearGroup ℤ (Fin 3 → ℤ)`. -/
def heisenbergUpper23 : GeneralLinearGroup ℤ (Fin 3 → ℤ) := finThreeCoordShear 1 2 (by decide)

theorem heisenbergUpper23_def : heisenbergUpper23 = finThreeCoordShear 1 2 (by decide) := rfl

@[simp, grind =] theorem heisenbergUpper23_apply (v : Fin 3 → ℤ) (i : Fin 3) :
    (heisenbergUpper23 : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ)) v i =
      if i = 1 then v 1 + v 2 else v i :=
  finThreeCoordShear_apply 1 2 (by decide) v i

private lemma finThreeCoordShear_mem_flagUnipotentSubgroup (a b : Fin 3) (hab : a ≠ b)
    (hlt : a.val < b.val) : finThreeCoordShear a b hab ∈
      flagUnipotentSubgroup stdThreeFlag stdThreeFlag_mono stdThreeFlag_zero stdThreeFlag_last := by
  rw [mem_flagUnipotentSubgroup_iff]; intro i v hv k hk
  change (v k + (Pi.single a (v b) : Fin 3 → ℤ) k) - v k ∈ ({0} : Set ℤ)
  rw [Set.mem_singleton_iff, add_sub_cancel_left]
  by_cases hka : k = a
  · subst hka; rw [Fin.val_castSucc] at hk; rw [Pi.single_eq_same]
    exact hv b (by simp [Fin.val_succ]; omega)
  · exact Pi.single_eq_of_ne hka _

/-- `heisenbergUpper12` belongs to the unipotent subgroup of `stdThreeFlag`. -/
theorem heisenbergUpper12_mem_flagUnipotentSubgroup : heisenbergUpper12 ∈
    flagUnipotentSubgroup stdThreeFlag stdThreeFlag_mono stdThreeFlag_zero stdThreeFlag_last :=
  finThreeCoordShear_mem_flagUnipotentSubgroup 0 1 (by decide) (by decide)

/-- `heisenbergUpper23` belongs to the unipotent subgroup of `stdThreeFlag`. -/
theorem heisenbergUpper23_mem_flagUnipotentSubgroup : heisenbergUpper23 ∈
    flagUnipotentSubgroup stdThreeFlag stdThreeFlag_mono stdThreeFlag_zero stdThreeFlag_last :=
  finThreeCoordShear_mem_flagUnipotentSubgroup 1 2 (by decide) (by decide)

/-- The Heisenberg shears `heisenbergUpper12` and `heisenbergUpper23` do not commute. -/
theorem not_commute_heisenbergUpper : ¬ Commute heisenbergUpper12 heisenbergUpper23 := fun h ↦ by
  have heval := congrFun (LinearMap.congr_fun (congrArg Units.val h.eq) ![0, 0, 1]) 0
  simp [Units.val_mul, mul_apply_eq_comp] at heval

/-- The non-commuting product `heisenbergUpper12 * heisenbergUpper23` is unipotent. -/
theorem isUnipotent_heisenbergUpper_mul : IsUnipotent (heisenbergUpper12 * heisenbergUpper23) :=
  isUnipotent_mul_of_mem_flagUnipotentSubgroup stdThreeFlag_mono stdThreeFlag_zero stdThreeFlag_last
    heisenbergUpper12_mem_flagUnipotentSubgroup heisenbergUpper23_mem_flagUnipotentSubgroup

end HeisenbergFlagWitness

end LinearMap.GeneralLinearGroup
