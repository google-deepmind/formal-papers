module

public import PaperLib.Combinatorics.Network.BalancedWeighting
public import PaperLib.GroupTheory.Semigroup.GrahamHoughton

/-!
# Permutation Matchings, Regular $\mathcal{D}$-Classes, and Principal Factors

Permutation matchings on semigroups and subsets (`Semigroup.IsPermutationMatching`,
`Semigroup.HasPermutationMatching`, `Semigroup.HasPermutationMatchingOn`), $\mathcal{D}$-class
decomposition, Howie's inverse characterization in a regular $\mathcal{D}$-class, structure
matrices `Semigroup.dClassIdemRel`, egg-box bijections `Semigroup.dClassEquivProd`, Higgins's
balanced-weighting characterization for combinatorial and general finite $\mathcal{D}$-classes,
$0$-rectangular bands (`Semigroup.ZeroRectangularBand`, `Semigroup.IsZeroRectangularBand`),
principal factors `Semigroup.PrincipalFactor` and their $\mathcal{H}$-quotients
`Semigroup.PrincipalFactorHQuot`, and finite examples of $0$-rectangular bands.

## Main declarations

- `Semigroup.IsPermutationMatching`, `Semigroup.IsPermutationMatching.symm`,
  `MulEquiv.isPermutationMatching_iff`, `Semigroup.isPermutationMatching_mulOpposite_iff`,
  `Semigroup.HasPermutationMatching`, `MulEquiv.hasPermutationMatching_iff`,
  `Semigroup.hasPermutationMatching_mulOpposite_iff`, `Semigroup.HasPermutationMatchingOn`,
  `Semigroup.hasPermutationMatchingOn_univ_iff`, `MulEquiv.hasPermutationMatchingOn_image_iff`,
  `Semigroup.hasPermutationMatchingOn_op_iff`, `IsSemigroupInverse.greenD`,
  `Semigroup.hasPermutationMatching_iff_forall_greenDSetoid`,
  `Semigroup.hasPermutationMatching_iff_forall_greenDClass`.
- `IsSemigroupInverse.isIdempotentElem_mul_greenR_greenL`,
  `Semigroup.eq_of_isSemigroupInverse_of_greenH`,
  `Semigroup.existsUnique_isSemigroupInverse_in_greenHClass`,
  `Semigroup.existsUnique_isSemigroupInverse_in_greenHClass_and_mul_eq`,
  `Semigroup.IsRegularDClass`, `Semigroup.isRegularDClass_iff_exists_isIdempotentElem`,
  `Semigroup.IsRegular.isRegularDClass`.
- `Semigroup.IsCombinatorialOn`, `Semigroup.IsCombinatorial.isCombinatorialOn`,
  `Semigroup.dClassIdemRel`, `Semigroup.dClassIdemRel_eq_ghAdjRL`,
  `Semigroup.dClassIdemRel_rows_nonempty`, `Semigroup.dClassIdemRel_cols_nonempty`,
  `Semigroup.dClassEquivProd`, `Semigroup.dClassIdemRel_iff_isIdempotentElem_symm_dClassEquivProd`,
  `Semigroup.isSemigroupInverse_iff_crossedSquare_dClassEquivProd`,
  `Semigroup.hasPermutationMatchingOn_greenDClass_iff_hasBalancedWeighting_of_isCombinatorialOn`,
  `Semigroup.hasPermutationMatchingOn_greenDClass_iff_hasBalancedWeighting`.
- `Semigroup.ZeroRectangularBand`, `Semigroup.IsZeroRectangularBand`,
  `Semigroup.ZeroRectangularBand.isZeroRectangularBand`, `Semigroup.PrincipalFactor`,
  `Semigroup.IsStable.mul_mem_greenDClass_iff`, `Semigroup.principalFactorHCon`,
  `Semigroup.PrincipalFactorHQuot`, `Semigroup.principalFactorHQuotMulEquivZeroRectangularBand`,
  `Semigroup.IsRegularDClass.isZeroRectangularBand_principalFactorHQuot`,
  `Semigroup.hasPermutationMatching_iff_forall_hasBalancedWeighting_principalFactorHQuot`.
- `Semigroup.hasPermutationMatching_zeroRectangularBand_exPassRel`,
  `Semigroup.not_hasPermutationMatchingOn_zeroRectangularBand_exFailRel`,
  `Semigroup.not_hasPermutationMatching_zeroRectangularBand_exFailRel`.

## References

* Peter M. Higgins, *Balanced weightings and permutation matchings applied to the monoid of
  order-preserving mappings*, arXiv:2610.01912 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Semigroup Inverses and Permutation Matchings -/

namespace IsSemigroupInverse
open Semigroup
variable {S : Type*} [Semigroup S] {a b : S}

/-- If $a$ and $b$ are semigroup inverses, then $a b$ and $b a$ are idempotents with
$a b \mathrel{\mathcal{R}} a$, $a b \mathrel{\mathcal{L}} b$, $b a \mathrel{\mathcal{R}} b$, and
$b a \mathrel{\mathcal{L}} a$. -/
theorem isIdempotentElem_mul_greenR_greenL (h : IsSemigroupInverse a b) :
    (IsIdempotentElem (a * b) ∧ GreenR (a * b) a ∧ GreenL (a * b) b) ∧
      (IsIdempotentElem (b * a) ∧ GreenR (b * a) b ∧ GreenL (b * a) a) := by
  have h1 : ∀ {x y : S}, IsSemigroupInverse x y →
      IsIdempotentElem (x * y) ∧ GreenR (x * y) x ∧ GreenL (x * y) y := fun hxy ↦
    ⟨hxy.mul_right_idempotent,
      ⟨⟨_, (WithOne.coe_mul _ _).symm⟩, ⟨_, by rw [← WithOne.coe_mul, hxy.1]⟩⟩,
      ⟨⟨_, (WithOne.coe_mul _ _).symm⟩, ⟨_, by rw [← WithOne.coe_mul, ← mul_assoc, hxy.2]⟩⟩⟩
  exact ⟨h1 h, h1 h.symm⟩

/-- Semigroup inverses lie in the same Green $\mathcal{D}$-class. -/
theorem greenD (h : IsSemigroupInverse a b) : GreenD a b := by
  obtain ⟨⟨_, hRa, hLb⟩, -⟩ := h.isIdempotentElem_mul_greenR_greenL
  exact exists_greenL_and_greenR_iff.mpr ⟨a * b, hRa.symm, hLb⟩

end IsSemigroupInverse

namespace Semigroup
section PermutationMatchingDefs

/-- A permutation $\sigma \in \mathrm{Sym}(S)$ is a *permutation matching* of $S$ if $\sigma(x)$
is a semigroup inverse of $x$ for every $x \in S$. -/
def IsPermutationMatching {S : Type*} [Semigroup S] (σ : Equiv.Perm S) : Prop :=
  ∀ x : S, IsSemigroupInverse x (σ x)

lemma isPermutationMatching_def {S : Type*} [Semigroup S] (σ : Equiv.Perm S) :
    IsPermutationMatching σ = ∀ x : S, IsSemigroupInverse x (σ x) := rfl

theorem isPermutationMatching_iff {S : Type*} [Semigroup S]
    {σ : Equiv.Perm S} :
    IsPermutationMatching σ ↔ ∀ x : S, IsSemigroupInverse x (σ x) := Iff.rfl

/-- The inverse permutation of a permutation matching is again a permutation matching. -/
theorem IsPermutationMatching.symm {S : Type*} [Semigroup S] {σ : Equiv.Perm S}
    (h : IsPermutationMatching σ) : IsPermutationMatching σ.symm := fun x ↦ by
  simpa only [Equiv.apply_symm_apply] using (h (σ.symm x)).symm

theorem isPermutationMatching_symm_iff {S : Type*} [Semigroup S] {σ : Equiv.Perm S} :
    IsPermutationMatching σ.symm ↔ IsPermutationMatching σ :=
  ⟨fun h ↦ by simpa only [Equiv.symm_symm] using h.symm, IsPermutationMatching.symm⟩

/-- A semigroup $S$ *has a permutation matching* if it admits a permutation matching. -/
def HasPermutationMatching (S : Type*) [Semigroup S] : Prop :=
  ∃ σ : Equiv.Perm S, IsPermutationMatching σ

lemma hasPermutationMatching_def (S : Type*) [Semigroup S] :
    HasPermutationMatching S = ∃ σ : Equiv.Perm S, IsPermutationMatching σ := rfl

theorem hasPermutationMatching_iff {S : Type*} [Semigroup S] :
    HasPermutationMatching S ↔ ∃ σ : Equiv.Perm S, IsPermutationMatching σ := Iff.rfl

/-- Any semigroup admitting a permutation matching is regular. -/
theorem HasPermutationMatching.isRegular {S : Type*} [Semigroup S]
    (h : HasPermutationMatching S) : IsRegular S :=
  let ⟨σ, hσ⟩ := h; fun x ↦ isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr ⟨σ x, hσ x⟩

/-- A subset $J \subseteq S$ *has a permutation matching* if there is a bijection
$\sigma \in \mathrm{Sym}(J)$ sending every $x \in J$ to a semigroup inverse of $x$. -/
def HasPermutationMatchingOn {S : Type*} [Semigroup S] (J : Set S) : Prop :=
  ∃ σ : Equiv.Perm J, ∀ x : J, IsSemigroupInverse x.val (σ x).val

lemma hasPermutationMatchingOn_def {S : Type*} [Semigroup S] (J : Set S) :
    HasPermutationMatchingOn J =
      ∃ σ : Equiv.Perm J, ∀ x : J, IsSemigroupInverse x.val (σ x).val := rfl

theorem hasPermutationMatchingOn_iff {S : Type*} [Semigroup S] {J : Set S} :
    HasPermutationMatchingOn J ↔ ∃ σ : Equiv.Perm J, ∀ x : J, IsSemigroupInverse x.val (σ x).val :=
  Iff.rfl

/-- A permutation matching on `Set.univ` is equivalent to a permutation matching of `S`. -/
theorem hasPermutationMatchingOn_univ_iff (S : Type*) [Semigroup S] :
    HasPermutationMatchingOn (Set.univ : Set S) ↔ HasPermutationMatching S :=
  let e := Equiv.Set.univ S
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨e.permCongr σ, fun x ↦ hσ ⟨x, trivial⟩⟩,
   fun ⟨σ, hσ⟩ ↦ ⟨e.symm.permCongr σ, fun x ↦ hσ x.val⟩⟩

/-- Passing to `MulOpposite` preserves and reflects `Semigroup.IsPermutationMatching`. -/
theorem isPermutationMatching_mulOpposite_iff {S : Type*} [Semigroup S] (σ : Equiv.Perm S) :
    IsPermutationMatching (MulOpposite.opEquiv.permCongr σ) ↔ IsPermutationMatching σ :=
  ⟨fun h x ↦ isSemigroupInverse_op_iff.mp <| by
      simpa only [Equiv.permCongr_apply, MulOpposite.opEquiv_apply,
        MulOpposite.opEquiv_symm_apply, MulOpposite.unop_op] using h (MulOpposite.op x),
   fun h y ↦ by
      simpa only [Equiv.permCongr_apply, MulOpposite.opEquiv_apply,
        MulOpposite.opEquiv_symm_apply, MulOpposite.op_unop] using
        isSemigroupInverse_op_iff.mpr (h y.unop)⟩

/-- Passing to `MulOpposite` preserves and reflects `Semigroup.HasPermutationMatching`. -/
theorem hasPermutationMatching_mulOpposite_iff (S : Type*) [Semigroup S] :
    HasPermutationMatching Sᵐᵒᵖ ↔ HasPermutationMatching S :=
  ⟨fun ⟨τ, hτ⟩ ↦ ⟨MulOpposite.opEquiv.symm.permCongr τ, fun x ↦ isSemigroupInverse_op_iff.mp <| by
      simpa only [Equiv.permCongr_apply, Equiv.symm_symm, MulOpposite.opEquiv_apply,
        MulOpposite.opEquiv_symm_apply, MulOpposite.op_unop] using hτ (MulOpposite.op x)⟩,
   fun ⟨σ, hσ⟩ ↦ ⟨MulOpposite.opEquiv.permCongr σ,
      (isPermutationMatching_mulOpposite_iff σ).mpr hσ⟩⟩

/-- Passing to `MulOpposite` preserves and reflects `Semigroup.HasPermutationMatchingOn`. -/
theorem hasPermutationMatchingOn_op_iff {S : Type*} [Semigroup S] (J : Set S) :
    HasPermutationMatchingOn (MulOpposite.op '' J) ↔ HasPermutationMatchingOn J := by
  let e : J ≃ (MulOpposite.op '' J) := MulOpposite.opEquiv.image J
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨e.symm.permCongr τ, fun x ↦ ?_⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨e.permCongr σ, fun y ↦ ?_⟩⟩
  · have h := hτ (e x)
    have h2 : (τ (e x)).val = MulOpposite.op (e.symm (τ (e x))).val :=
      (MulOpposite.op_unop (τ (e x)).val).symm
    change IsSemigroupInverse (MulOpposite.op x.val) _ at h
    rw [h2, isSemigroupInverse_op_iff] at h
    simpa only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using h
  · rw [← e.apply_symm_apply y, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact isSemigroupInverse_op_iff.mpr (hσ (e.symm y))

end PermutationMatchingDefs
end Semigroup

namespace MulEquiv
open Semigroup
variable {S T : Type*} [Semigroup S] [Semigroup T]

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsPermutationMatching`. -/
theorem isPermutationMatching_iff (e : S ≃* T) (σ : Equiv.Perm S) :
    IsPermutationMatching (e.toEquiv.permCongr σ) ↔ IsPermutationMatching σ :=
  ⟨fun h x ↦ (e.isSemigroupInverse_iff).mp <| by
      have h2 := h (e x); rw [Equiv.permCongr_apply] at h2
      change IsSemigroupInverse (e x) (e (σ (e.toEquiv.symm (e x)))) at h2
      rwa [show e.toEquiv.symm (e x) = x from e.symm_apply_apply x] at h2,
   fun h y ↦ by
      rw [Equiv.permCongr_apply]; change IsSemigroupInverse y (e (σ (e.symm y)))
      simpa only [MulEquiv.apply_symm_apply] using (e.isSemigroupInverse_iff).mpr (h (e.symm y))⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.HasPermutationMatching`. -/
theorem hasPermutationMatching_iff (e : S ≃* T) :
    HasPermutationMatching S ↔ HasPermutationMatching T :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨e.toEquiv.permCongr σ, (isPermutationMatching_iff e σ).mpr hσ⟩,
   fun ⟨τ, hτ⟩ ↦ ⟨e.symm.toEquiv.permCongr τ, (isPermutationMatching_iff e.symm τ).mpr hτ⟩⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.HasPermutationMatchingOn`. -/
theorem hasPermutationMatchingOn_image_iff (e : S ≃* T) (J : Set S) :
    HasPermutationMatchingOn (e '' J) ↔ HasPermutationMatchingOn J := by
  let f : J ≃ (e '' J) := e.toEquiv.image J
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨f.symm.permCongr τ, fun x ↦ ?_⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨f.permCongr σ, fun y ↦ ?_⟩⟩
  · have h := hτ (f x)
    have h2 : (τ (f x)).val = e (f.symm (τ (f x))).val :=
      congrArg Subtype.val (f.apply_symm_apply (τ (f x))).symm
    change IsSemigroupInverse (e x.val) _ at h
    rw [h2, e.isSemigroupInverse_iff] at h
    simpa only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using h
  · rw [← f.apply_symm_apply y, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact (e.isSemigroupInverse_iff).mpr (hσ (f.symm y))

end MulEquiv

namespace Semigroup
section DClassDecomposition
variable {S : Type*} [Semigroup S]

/-- A semigroup admits a permutation matching iff every fiber of `greenDSetoid S` admits one. -/
theorem hasPermutationMatching_iff_forall_greenDSetoid :
    HasPermutationMatching S ↔
      ∀ c : Quotient (greenDSetoid S),
        HasPermutationMatchingOn {x : S | Quotient.mk (greenDSetoid S) x = c} := by
  refine ⟨fun ⟨σ, hσ⟩ c ↦ ⟨⟨fun y ↦ ⟨σ y.val, (Quotient.sound (hσ _).greenD.symm).trans y.property⟩,
      fun y ↦ ⟨σ.symm y.val, (Quotient.sound (hσ.symm _).greenD.symm).trans y.property⟩,
      fun y ↦ Subtype.ext (σ.left_inv y.val), fun y ↦ Subtype.ext (σ.right_inv y.val)⟩,
    fun y ↦ hσ y.val⟩, fun h ↦ ?_⟩
  classical
  choose σ hσ using h
  exact ⟨(Equiv.sigmaFiberEquiv (Quotient.mk (greenDSetoid S))).permCongr
      (Equiv.Perm.sigmaCongrRight σ), fun x ↦ hσ _ ⟨x, rfl⟩⟩

/-- A semigroup admits a permutation matching iff each of its $\mathcal{D}$-classes does. -/
theorem hasPermutationMatching_iff_forall_greenDClass :
    HasPermutationMatching S ↔ ∀ x : S, HasPermutationMatchingOn (greenDClass x) := by
  rw [hasPermutationMatching_iff_forall_greenDSetoid]
  have hEq : ∀ x : S, {y : S | Quotient.mk (greenDSetoid S) y = Quotient.mk (greenDSetoid S) x} =
      greenDClass x := fun x ↦ Set.ext fun _ ↦ Quotient.eq
  refine ⟨fun h x ↦ hEq x ▸ h (Quotient.mk (greenDSetoid S) x), fun h c ↦ ?_⟩
  have hc : {y : S | Quotient.mk (greenDSetoid S) y = c} = greenDClass c.out := by
    conv_lhs => rw [← Quotient.out_eq c]
    exact hEq c.out
  exact hc ▸ h c.out

end DClassDecomposition

/-! ### 2. Howie's Inverse Theorem and Regular $\mathcal{D}$-Classes -/

section HowieTheorem234
variable {S : Type*} [Semigroup S]

/-- **Uniqueness of inverses in an $\mathcal{H}$-class**: if $b_1, b_2$ are semigroup inverses
of $a$ with $b_1 \mathrel{\mathcal{H}} b_2$, then $b_1 = b_2$. -/
theorem eq_of_isSemigroupInverse_of_greenH {a b₁ b₂ : S}
    (h₁ : IsSemigroupInverse a b₁) (h₂ : IsSemigroupInverse a b₂) (hH : GreenH b₁ b₂) :
    b₁ = b₂ := by
  obtain ⟨⟨hi1, hr1, hl1⟩, ⟨hi1', hr1', hl1'⟩⟩ := h₁.isIdempotentElem_mul_greenR_greenL
  obtain ⟨⟨hi2, hr2, hl2⟩, ⟨hi2', hr2', hl2'⟩⟩ := h₂.isIdempotentElem_mul_greenR_greenL
  have hab : a * b₁ = a * b₂ := eq_of_mem_greenHClass_of_isIdempotentElem hi2
    ⟨(hl1.trans hH.greenL).trans hl2.symm, hr1.trans hr2.symm⟩ hi1
  have hba : b₁ * a = b₂ * a := eq_of_mem_greenHClass_of_isIdempotentElem hi2'
    ⟨hl1'.trans hl2'.symm, (hr1'.trans hH.greenR).trans hr2'.symm⟩ hi1'
  calc b₁ = (b₁ * a) * b₁ := h₁.2.symm
    _ = b₂ * (a * b₁) := by rw [hba, mul_assoc]
    _ = b₂ * (a * b₂) := by rw [hab]
    _ = b₂ := by rw [← mul_assoc, h₂.2]

/-- **Existence and uniqueness of an inverse in a targeted $\mathcal{H}$-class**: if
$R_a \cap L_b$ contains an idempotent and $R_b \cap L_a$ contains an idempotent, then $H_b$
contains a unique semigroup inverse of $a$. -/
theorem existsUnique_isSemigroupInverse_in_greenHClass {a b : S}
    (he : ∃ e : S, IsIdempotentElem e ∧ GreenR e a ∧ GreenL e b)
    (hf : ∃ f : S, IsIdempotentElem f ∧ GreenR f b ∧ GreenL f a) :
    ∃! y : S, y ∈ greenHClass b ∧ IsSemigroupInverse a y := by
  obtain ⟨e, he_idem, hRea, hLeb⟩ := he; obtain ⟨f, hf_idem, hRfb, hLfa⟩ := hf
  have hea : e * a = a := he_idem.mul_eq_right_of_greenRLE hRea.2
  have haf : a * f = a := hf_idem.mul_eq_left_of_greenLLE hLfa.2
  obtain ⟨u, hu⟩ := hRea.1
  let φ := greenLClassEquiv (a := a) (b := e) hu (by rw [← WithOne.coe_mul, hea])
  let ySub := φ ⟨f, hLfa⟩
  have hy_mem : ySub.val ∈ greenHClass b :=
    ⟨ySub.property.trans hLeb, (greenR_greenLClassEquiv _ _ ⟨f, hLfa⟩).symm.trans hRfb⟩
  have hay : a * ySub.val = e := WithOne.coe_inj.mp (by
    rw [WithOne.coe_mul, show (ySub.val : WithOne S) = (f : WithOne S) * u from
        (coe_greenLClassEquiv _ _ ⟨f, hLfa⟩).symm ▸ coe_mulWithOneRight f u,
      ← mul_assoc, ← WithOne.coe_mul, haf, hu])
  have hya : ySub.val * a = f := congrArg (Subtype.val : greenLClass a → S) (φ.left_inv ⟨f, hLfa⟩)
  have hfy : f * ySub.val = ySub.val :=
    hf_idem.mul_eq_right_of_greenRLE ((greenR_greenLClassEquiv _ _ ⟨f, hLfa⟩).symm).1
  have hy_inv : IsSemigroupInverse a ySub.val := ⟨by rw [hay, hea], by rw [hya, hfy]⟩
  exact ⟨ySub.val, ⟨hy_mem, hy_inv⟩, fun z ⟨hz_mem, hz_inv⟩ ↦
    eq_of_isSemigroupInverse_of_greenH hz_inv hy_inv (hz_mem.trans hy_mem.symm)⟩

/-- Strengthened form of `Semigroup.existsUnique_isSemigroupInverse_in_greenHClass` recording
that the unique inverse $y \in H_b$ also satisfies $a y = e$ and $y a = f$. -/
theorem existsUnique_isSemigroupInverse_in_greenHClass_and_mul_eq {a b e f : S}
    (he_idem : IsIdempotentElem e) (hRea : GreenR e a) (hLeb : GreenL e b)
    (hf_idem : IsIdempotentElem f) (hRfb : GreenR f b) (hLfa : GreenL f a) :
    ∃! y : S, y ∈ greenHClass b ∧ IsSemigroupInverse a y ∧ a * y = e ∧ y * a = f := by
  obtain ⟨y, ⟨hy_mem, hy_inv⟩, hy_uniq⟩ := existsUnique_isSemigroupInverse_in_greenHClass
    ⟨e, he_idem, hRea, hLeb⟩ ⟨f, hf_idem, hRfb, hLfa⟩
  obtain ⟨⟨hay_idem, hRay, hLay⟩, ⟨hya_idem, hRya, hLya⟩⟩ :=
    hy_inv.isIdempotentElem_mul_greenR_greenL
  have hay : a * y = e := eq_of_mem_greenHClass_of_isIdempotentElem he_idem
    ⟨(hLay.trans hy_mem.greenL).trans hLeb.symm, hRay.trans hRea.symm⟩ hay_idem
  have hya : y * a = f := eq_of_mem_greenHClass_of_isIdempotentElem hf_idem
    ⟨hLya.trans hLfa.symm, (hRya.trans hy_mem.greenR).trans hRfb.symm⟩ hya_idem
  exact ⟨y, ⟨hy_mem, hy_inv, hay, hya⟩, fun z ⟨hz_mem, hz_inv, _⟩ ↦ hy_uniq z ⟨hz_mem, hz_inv⟩⟩

/-- A $\mathcal{D}$-class $D_a$ is *regular* if every element of $D_a$ is von Neumann regular. -/
def IsRegularDClass (a : S) : Prop := ∀ x ∈ greenDClass a, IsVonNeumannRegularElem x

lemma isRegularDClass_def (a : S) :
    IsRegularDClass a = ∀ x ∈ greenDClass a, IsVonNeumannRegularElem x := rfl

theorem isRegularDClass_iff {a : S} :
    IsRegularDClass a ↔ ∀ x ∈ greenDClass a, IsVonNeumannRegularElem x := Iff.rfl

theorem IsRegular.isRegularDClass (hS : IsRegular S) (a : S) : IsRegularDClass a := fun x _ ↦ hS x

/-- Every $\mathcal{D}$-class containing an idempotent is regular. -/
theorem isRegularDClass_iff_exists_isIdempotentElem {a : S} :
    IsRegularDClass a ↔ ∃ e ∈ greenDClass a, IsIdempotentElem e := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he_mem, he_idem⟩ x hx ↦
    isVonNeumannRegularElem_of_greenD_of_isIdempotentElem he_idem (hx.trans he_mem.symm)⟩
  obtain ⟨y, hy⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (h a (GreenD.refl a))
  obtain ⟨⟨he_idem, hRea, -⟩, -⟩ := hy.isIdempotentElem_mul_greenR_greenL
  exact ⟨a * y, hRea.greenD, he_idem⟩

theorem IsIdempotentElem.isRegularDClass {e : S} (he : IsIdempotentElem e) : IsRegularDClass e :=
  isRegularDClass_iff_exists_isIdempotentElem.mpr ⟨e, GreenD.refl e, he⟩

theorem IsRegularDClass.of_greenD {a b : S} (hReg : IsRegularDClass a) (hD : GreenD a b) :
    IsRegularDClass b := fun x hx ↦ hReg x (hx.trans hD.symm)

theorem IsRegularDClass.exists_isIdempotentElem_greenR {a x : S}
    (hReg : IsRegularDClass a) (hx : x ∈ greenDClass a) :
    ∃ e : S, IsIdempotentElem e ∧ GreenR e x := by
  obtain ⟨y, hy⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hReg x hx)
  obtain ⟨⟨he, hRx, -⟩, -⟩ := hy.isIdempotentElem_mul_greenR_greenL; exact ⟨x * y, he, hRx⟩

theorem IsRegularDClass.exists_isIdempotentElem_greenL {a x : S}
    (hReg : IsRegularDClass a) (hx : x ∈ greenDClass a) :
    ∃ e : S, IsIdempotentElem e ∧ GreenL e x := by
  obtain ⟨y, hy⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hReg x hx)
  obtain ⟨⟨he, -, hLx⟩, -⟩ := hy.symm.isIdempotentElem_mul_greenR_greenL; exact ⟨y * x, he, hLx⟩

/-- **Two-way Miller–Clifford lemma**: $x y \in R_x \cap L_y$ if and only if $L_x \cap R_y$
contains an idempotent. -/
theorem greenR_and_greenL_mul_iff_exists_isIdempotentElem {x y : S} :
    (GreenR (x * y) x ∧ GreenL (x * y) y) ↔
      ∃ e : S, IsIdempotentElem e ∧ GreenL x e ∧ GreenR e y := by
  refine ⟨fun ⟨hR, hL⟩ ↦ ?_, fun ⟨e, he, hLx, hRy⟩ ↦
    greenR_and_greenL_mul_of_greenL_greenR he hLx hRy⟩
  obtain ⟨u, hu⟩ := hR.2
  let φ := greenLClassEquiv (a := x * y) (b := x) hu (WithOne.coe_mul x y).symm
  let eSub := φ ⟨y, hL.symm⟩
  have hxe : (x : WithOne S) * (eSub.val : WithOne S) = (x : WithOne S) := by
    rw [show (eSub.val : WithOne S) = (y : WithOne S) * u from
        (coe_greenLClassEquiv _ _ ⟨y, hL.symm⟩).symm ▸ coe_mulWithOneRight y u,
      ← mul_assoc, ← WithOne.coe_mul, hu]
  obtain ⟨w, hw⟩ := eSub.property.1
  have he_idem : IsIdempotentElem eSub.val := WithOne.coe_inj.mp (by
    calc ((eSub.val * eSub.val : S) : WithOne S) =
        (eSub.val : WithOne S) * (eSub.val : WithOne S) :=
          WithOne.coe_mul _ _
      _ = (w * (x : WithOne S)) * (eSub.val : WithOne S) := by rw [← hw]
      _ = w * ((x : WithOne S) * (eSub.val : WithOne S)) := mul_assoc _ _ _
      _ = (eSub.val : WithOne S) := by rw [hxe, hw])
  exact ⟨eSub.val, he_idem, eSub.property.symm, (greenR_greenLClassEquiv _ _ ⟨y, hL.symm⟩).symm⟩

end HowieTheorem234

/-! ### 3. Structure Matrix and Balanced-Weighting Characterizations -/

section StructureMatrix

/-- A subset $J \subseteq S$ is *combinatorial* if $x \mathrel{\mathcal{H}} y$ implies $x = y$
for all $x, y \in J$. -/
def IsCombinatorialOn {S : Type*} [Semigroup S] (J : Set S) : Prop :=
  ∀ ⦃x y : S⦄, x ∈ J → y ∈ J → GreenH x y → x = y

lemma isCombinatorialOn_def {S : Type*} [Semigroup S] (J : Set S) :
    IsCombinatorialOn J = ∀ ⦃x y : S⦄, x ∈ J → y ∈ J → GreenH x y → x = y := rfl

theorem isCombinatorialOn_iff {S : Type*} [Semigroup S] {J : Set S} :
    IsCombinatorialOn J ↔ ∀ ⦃x y : S⦄, x ∈ J → y ∈ J → GreenH x y → x = y := Iff.rfl

/-- Every subset of a combinatorial semigroup is combinatorial. -/
theorem IsCombinatorial.isCombinatorialOn {S : Type*} [Semigroup S] (hS : IsCombinatorial S)
    (J : Set S) : IsCombinatorialOn J := fun _ _ _ _ hH ↦ hS hH

/-- A semigroup is combinatorial on `Set.univ` iff it is combinatorial. -/
theorem isCombinatorialOn_univ_iff (S : Type*) [Semigroup S] :
    IsCombinatorialOn (Set.univ : Set S) ↔ IsCombinatorial S :=
  ⟨fun h _ _ hH ↦ h trivial trivial hH, fun h ↦ h.isCombinatorialOn _⟩

variable {S : Type*} [Semigroup S]

/-- The *structure matrix* of a $\mathcal{D}$-class $D_a$: pairs $(R_x, L_y)$ in
$(D_a / \mathcal{R}) \times (D_a / \mathcal{L})$ such that $R_x \cap L_y$ contains an idempotent. -/
def dClassIdemRel (a : S) :
    Quotient (greenRDSetoid a) → Quotient (greenLDSetoid a) → Prop :=
  Quotient.lift₂ (fun x y ↦ ∃ e : S, IsIdempotentElem e ∧ GreenR e x.val ∧ GreenL e y.val)
    fun _ _ _ _ hx hy ↦ propext
      ⟨fun ⟨e, he, hR, hL⟩ ↦ ⟨e, he, hR.trans hx, hL.trans hy⟩,
       fun ⟨e, he, hR, hL⟩ ↦ ⟨e, he, hR.trans hx.symm, hL.trans hy.symm⟩⟩

theorem dClassIdemRel_mk (a : S) (x y : greenDClass a) :
    dClassIdemRel a (Quotient.mk (greenRDSetoid a) x) (Quotient.mk (greenLDSetoid a) y) ↔
      ∃ e : S, IsIdempotentElem e ∧ GreenR e x.val ∧ GreenL e y.val := Iff.rfl

theorem dClassIdemRel_eq_ghAdjRL (e₀ : IdempotentPoset S) :
    dClassIdemRel e₀.val = ghAdjRL (e₀ := e₀) := rfl

theorem dClassIdemRel_rows_nonempty {a : S} (hReg : IsRegularDClass a)
    (i : Quotient (greenRDSetoid a)) : ∃ j : Quotient (greenLDSetoid a), dClassIdemRel a i j :=
  Quotient.inductionOn i fun x ↦ let ⟨e, he, hRe⟩ := hReg.exists_isIdempotentElem_greenR x.property
  ⟨Quotient.mk (greenLDSetoid a) ⟨e, hRe.greenD.trans x.property⟩, e, he, hRe, GreenL.refl e⟩

theorem dClassIdemRel_cols_nonempty {a : S} (hReg : IsRegularDClass a)
    (j : Quotient (greenLDSetoid a)) : ∃ i : Quotient (greenRDSetoid a), dClassIdemRel a i j :=
  Quotient.inductionOn j fun y ↦ let ⟨e, he, hLe⟩ := hReg.exists_isIdempotentElem_greenL y.property
  ⟨Quotient.mk (greenRDSetoid a) ⟨e, hLe.greenD.trans y.property⟩, e, he, GreenR.refl e, hLe⟩

/-- Every pair $(R_x, L_y)$ in $(D_a / \mathcal{R}) \times (D_a / \mathcal{L})$ has a common
representative $z \in D_a$. -/
theorem exists_greenDClass_mk_eq (a : S) (i : Quotient (greenRDSetoid a))
    (j : Quotient (greenLDSetoid a)) :
    ∃ z : greenDClass a,
      Quotient.mk (greenRDSetoid a) z = i ∧ Quotient.mk (greenLDSetoid a) z = j :=
  Quotient.inductionOn₂ i j fun x y ↦
    let ⟨z, hxz, hzy⟩ := exists_greenL_and_greenR_iff.mp (x.property.trans y.property.symm)
    ⟨⟨z, hxz.symm.greenD.trans x.property⟩, Quotient.sound hxz.symm, Quotient.sound hzy⟩

/-- Canonical egg-box bijection $D_a \simeq (D_a / \mathcal{R}) \times (D_a / \mathcal{L})$ for a
combinatorial $\mathcal{D}$-class $D_a$. -/
noncomputable def dClassEquivProd {a : S} (hComb : IsCombinatorialOn (greenDClass a)) :
    greenDClass a ≃ Quotient (greenRDSetoid a) × Quotient (greenLDSetoid a) where
  toFun x := (Quotient.mk (greenRDSetoid a) x, Quotient.mk (greenLDSetoid a) x)
  invFun p := Classical.choose (exists_greenDClass_mk_eq a p.1 p.2)
  left_inv x := by
    have hs := Classical.choose_spec (exists_greenDClass_mk_eq a
      (Quotient.mk (greenRDSetoid a) x) (Quotient.mk (greenLDSetoid a) x))
    exact Subtype.ext (hComb (Classical.choose (exists_greenDClass_mk_eq a
      (Quotient.mk (greenRDSetoid a) x) (Quotient.mk (greenLDSetoid a) x))).property x.property
      ⟨Quotient.exact hs.2, Quotient.exact hs.1⟩)
  right_inv p :=
    let hs := Classical.choose_spec (exists_greenDClass_mk_eq a p.1 p.2); Prod.ext hs.1 hs.2

@[simp, grind =] theorem dClassEquivProd_apply {a : S}
    (hComb : IsCombinatorialOn (greenDClass a)) (x : greenDClass a) :
    dClassEquivProd hComb x =
      (Quotient.mk (greenRDSetoid a) x, Quotient.mk (greenLDSetoid a) x) := rfl

theorem dClassEquivProd_apply_fst {a : S} (hComb : IsCombinatorialOn (greenDClass a))
    (x : greenDClass a) : (dClassEquivProd hComb x).1 = Quotient.mk (greenRDSetoid a) x := rfl

theorem dClassEquivProd_apply_snd {a : S} (hComb : IsCombinatorialOn (greenDClass a))
    (x : greenDClass a) : (dClassEquivProd hComb x).2 = Quotient.mk (greenLDSetoid a) x := rfl

@[simp, grind =] theorem mk_rd_dClassEquivProd_symm {a : S}
    (hComb : IsCombinatorialOn (greenDClass a))
    (p : Quotient (greenRDSetoid a) × Quotient (greenLDSetoid a)) :
    Quotient.mk (greenRDSetoid a) ((dClassEquivProd hComb).symm p) = p.1 :=
  (Classical.choose_spec (exists_greenDClass_mk_eq a p.1 p.2)).1

@[simp, grind =] theorem mk_ld_dClassEquivProd_symm {a : S}
    (hComb : IsCombinatorialOn (greenDClass a))
    (p : Quotient (greenRDSetoid a) × Quotient (greenLDSetoid a)) :
    Quotient.mk (greenLDSetoid a) ((dClassEquivProd hComb).symm p) = p.2 :=
  (Classical.choose_spec (exists_greenDClass_mk_eq a p.1 p.2)).2

theorem dClassIdemRel_iff_isIdempotentElem_symm_dClassEquivProd {a : S}
    (hComb : IsCombinatorialOn (greenDClass a))
    (i : Quotient (greenRDSetoid a)) (j : Quotient (greenLDSetoid a)) :
    dClassIdemRel a i j ↔ IsIdempotentElem ((dClassEquivProd hComb).symm (i, j)).val := by
  let z := (dClassEquivProd hComb).symm (i, j)
  have hi : Quotient.mk (greenRDSetoid a) z = i := mk_rd_dClassEquivProd_symm hComb (i, j)
  have hj : Quotient.mk (greenLDSetoid a) z = j := mk_ld_dClassEquivProd_symm hComb (i, j)
  refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · rw [← hi, ← hj, dClassIdemRel_mk] at h; obtain ⟨e, he_idem, hR, hL⟩ := h
    rwa [hComb (hR.greenD.trans z.property) z.property ⟨hL, hR⟩] at he_idem
  · rw [← hi, ← hj, dClassIdemRel_mk]; exact ⟨z.val, hz, GreenR.refl z.val, GreenL.refl z.val⟩

theorem isSemigroupInverse_iff_crossedSquare_dClassEquivProd {a : S}
    (hComb : IsCombinatorialOn (greenDClass a)) (x y : greenDClass a) :
    IsSemigroupInverse x.val y.val ↔
      Relation.crossedSquare (dClassIdemRel a)
        (dClassEquivProd hComb x) (dClassEquivProd hComb y) := by
  rw [Relation.crossedSquare_iff, dClassEquivProd_apply, dClassEquivProd_apply]
  dsimp only; rw [dClassIdemRel_mk, dClassIdemRel_mk]
  refine ⟨fun h ↦ ?_, fun ⟨he, hf⟩ ↦ ?_⟩
  · obtain ⟨⟨h1, hR1, hL1⟩, ⟨h2, hR2, hL2⟩⟩ := h.isIdempotentElem_mul_greenR_greenL
    exact ⟨⟨x.val * y.val, h1, hR1, hL1⟩, ⟨y.val * x.val, h2, hR2, hL2⟩⟩
  · obtain ⟨z, ⟨hz_mem, hz_inv⟩, -⟩ := existsUnique_isSemigroupInverse_in_greenHClass he hf
    exact (hComb (hz_mem.greenD.trans y.property) y.property hz_mem) ▸ hz_inv

/-- **Higgins's theorem for combinatorial $\mathcal{D}$-classes**. -/
theorem hasPermutationMatchingOn_greenDClass_iff_hasBalancedWeighting_of_isCombinatorialOn
    (a : S) [Fintype (Quotient (greenRDSetoid a))] [Fintype (Quotient (greenLDSetoid a))]
    (hComb : IsCombinatorialOn (greenDClass a)) :
    HasPermutationMatchingOn (greenDClass a) ↔ Relation.HasBalancedWeighting (dClassIdemRel a) := by
  let _ : Nonempty (Quotient (greenRDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  let _ : Nonempty (Quotient (greenLDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  rw [Relation.hasBalancedWeighting_iff_exists_perm_crossedSquare]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨(dClassEquivProd hComb).permCongr σ, fun u ↦ ?_⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨(dClassEquivProd hComb).symm.permCongr τ, fun x ↦ ?_⟩⟩
  · have hu := hσ ((dClassEquivProd hComb).symm u)
    rw [isSemigroupInverse_iff_crossedSquare_dClassEquivProd hComb] at hu
    simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using hu
  · rw [isSemigroupInverse_iff_crossedSquare_dClassEquivProd hComb, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hτ (dClassEquivProd hComb x)

/-- Every pair of elements in the same $\mathcal{D}$-class has bijective $\mathcal{H}$-classes. -/
theorem nonempty_equiv_greenHClass_of_greenD {a c : S} (hD : GreenD c a) :
    Nonempty (greenHClass c ≃ greenHClass a) := by
  obtain ⟨d, hLcd, hRda⟩ := hD
  obtain ⟨p, hp⟩ := hLcd.2; obtain ⟨q, hq⟩ := hLcd.1
  obtain ⟨u, hu⟩ := hRda.2; obtain ⟨v, hv⟩ := hRda.1
  exact ⟨(greenHClassEquivOfLeftMul hp hq).trans (greenHClassEquivOfRightMul hu hv)⟩

private lemma existsUnique_dClass_inverse (a : S)
    {p q : Quotient (greenRDSetoid a) × Quotient (greenLDSetoid a)}
    (hpq : Relation.crossedSquare (dClassIdemRel a) p q) (z : greenDClass a)
    (hzp : (Quotient.mk (greenRDSetoid a) z, Quotient.mk (greenLDSetoid a) z) = p) :
    ∃! w : greenDClass a,
      (Quotient.mk (greenRDSetoid a) w, Quotient.mk (greenLDSetoid a) w) = q ∧
        IsSemigroupInverse z.val w.val := by
  obtain ⟨y₀, hy₀R, hy₀L⟩ := exists_greenDClass_mk_eq a q.1 q.2
  have h1 : dClassIdemRel a (Quotient.mk (greenRDSetoid a) z)
      (Quotient.mk (greenLDSetoid a) y₀) := by
    rw [show Quotient.mk (greenRDSetoid a) z = p.1 from congrArg Prod.fst hzp, hy₀L]; exact hpq.1
  have h2 : dClassIdemRel a (Quotient.mk (greenRDSetoid a) y₀)
      (Quotient.mk (greenLDSetoid a) z) := by
    rw [hy₀R, show Quotient.mk (greenLDSetoid a) z = p.2 from congrArg Prod.snd hzp]; exact hpq.2
  obtain ⟨w, ⟨hw_mem, hw_inv⟩, hw_uniq⟩ := existsUnique_isSemigroupInverse_in_greenHClass
    ((dClassIdemRel_mk a z y₀).mp h1) ((dClassIdemRel_mk a y₀ z).mp h2)
  refine ⟨⟨w, hw_mem.greenD.trans y₀.property⟩, ⟨Prod.ext
      ((Quotient.sound hw_mem.greenR).trans hy₀R)
      ((Quotient.sound hw_mem.greenL).trans hy₀L), hw_inv⟩, fun w' ⟨hw'_eq, hw'_inv⟩ ↦ ?_⟩
  exact Subtype.ext (hw_uniq w'.val ⟨⟨Quotient.exact ((congrArg Prod.snd hw'_eq).trans hy₀L.symm),
    Quotient.exact ((congrArg Prod.fst hw'_eq).trans hy₀R.symm)⟩, hw'_inv⟩)

private noncomputable def dClassPermOfCrossedSquarePerm (a : S)
    (τ : Equiv.Perm (Quotient (greenRDSetoid a) × Quotient (greenLDSetoid a)))
    (hτ : ∀ p, Relation.crossedSquare (dClassIdemRel a) p (τ p)) :
    Equiv.Perm (greenDClass a) := by
  let coords : greenDClass a → Quotient (greenRDSetoid a) × Quotient (greenLDSetoid a) :=
    fun z ↦ (Quotient.mk (greenRDSetoid a) z, Quotient.mk (greenLDSetoid a) z)
  have hInv : ∀ w : greenDClass a,
      Relation.crossedSquare (dClassIdemRel a) (coords w) (τ.symm (coords w)) := fun w ↦ by
    have h := Relation.crossedSquare_symm (hτ (τ.symm (coords w)))
    rwa [τ.apply_symm_apply] at h
  let f : greenDClass a → greenDClass a := fun z ↦
    Classical.choose (existsUnique_dClass_inverse a (hτ (coords z)) z rfl)
  let g : greenDClass a → greenDClass a := fun w ↦
    Classical.choose (existsUnique_dClass_inverse a (hInv w) w rfl)
  refine ⟨f, g, fun z ↦ ?_, fun w ↦ ?_⟩
  · have hf := Classical.choose_spec (existsUnique_dClass_inverse a (hτ (coords z)) z rfl)
    have hg := Classical.choose_spec (existsUnique_dClass_inverse a (hInv (f z)) (f z) rfl)
    exact (hg.2 z ⟨by simpa [coords, f] using (congrArg τ.symm hf.1.1).symm, hf.1.2.symm⟩).symm
  · have hg := Classical.choose_spec (existsUnique_dClass_inverse a (hInv w) w rfl)
    have hf := Classical.choose_spec (existsUnique_dClass_inverse a (hτ (coords (g w))) (g w) rfl)
    exact (hf.2 w ⟨by simpa [coords, g] using (congrArg τ hg.1.1).symm, hg.1.2.symm⟩).symm

private lemma dClassPermOfCrossedSquarePerm_spec (a : S)
    (τ : Equiv.Perm (Quotient (greenRDSetoid a) × Quotient (greenLDSetoid a)))
    (hτ : ∀ p, Relation.crossedSquare (dClassIdemRel a) p (τ p)) (z : greenDClass a) :
    IsSemigroupInverse z.val (dClassPermOfCrossedSquarePerm a τ hτ z).val :=
  (Classical.choose_spec (existsUnique_dClass_inverse a (hτ _) z rfl)).1.2

private lemma card_dClassHCell_eq (a : S) [Fintype (greenDClass a)]
    (A : Quotient (greenRDSetoid a)) (B : Quotient (greenLDSetoid a))
    [DecidablePred fun u : greenDClass a ↦
      Quotient.mk (greenRDSetoid a) u = A ∧ Quotient.mk (greenLDSetoid a) u = B] :
    (Finset.univ.filter fun u : greenDClass a ↦
      Quotient.mk (greenRDSetoid a) u = A ∧ Quotient.mk (greenLDSetoid a) u = B).card =
      Nat.card (greenHClass a) := by
  obtain ⟨c, hcR, hcL⟩ := exists_greenDClass_mk_eq a A B
  have heq : {u : greenDClass a //
      Quotient.mk (greenRDSetoid a) u = A ∧ Quotient.mk (greenLDSetoid a) u = B} ≃
      greenHClass c.val :=
    ⟨fun ⟨u, huR, huL⟩ ↦
        ⟨u.val, Quotient.exact (huL.trans hcL.symm), Quotient.exact (huR.trans hcR.symm)⟩,
      fun ⟨u, huH⟩ ↦ ⟨⟨u, huH.greenD.trans c.property⟩, (Quotient.sound huH.greenR).trans hcR,
        (Quotient.sound huH.greenL).trans hcL⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  obtain ⟨hc_eq⟩ := nonempty_equiv_greenHClass_of_greenD c.property
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (heq.trans hc_eq)]

private lemma sum_card_filter_eq {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (p : α → Prop) [DecidablePred p]
    [∀ b, DecidablePred fun a ↦ p a ∧ f a = b] :
    (∑ b : β, (Finset.univ.filter fun a ↦ p a ∧ f a = b).card) =
      (Finset.univ.filter p).card := by
  classical
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a <;> simp [ha]

/-- **Higgins's balanced-weighting theorem for arbitrary finite $\mathcal{D}$-classes**: a finite
$\mathcal{D}$-class $D_a$ (not necessarily combinatorial) admits a permutation matching if and only
if its structure matrix `dClassIdemRel a` admits a balanced weighting. -/
theorem hasPermutationMatchingOn_greenDClass_iff_hasBalancedWeighting (a : S)
    [Finite (greenDClass a)]
    [Fintype (Quotient (greenRDSetoid a))] [Fintype (Quotient (greenLDSetoid a))] :
    HasPermutationMatchingOn (greenDClass a) ↔ Relation.HasBalancedWeighting (dClassIdemRel a) := by
  classical
  let _ : Nonempty (Quotient (greenRDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  let _ : Nonempty (Quotient (greenLDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun hBW ↦ ?_⟩
  · have : Fintype (greenDClass a) := Fintype.ofFinite (greenDClass a)
    have : Finite (greenHClass a) :=
      Finite.of_injective (f :=
          fun x : greenHClass a ↦ (⟨x.val, x.property.greenD⟩ : greenDClass a))
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : greenDClass a → S) h)
    have hH_pos : 0 < Nat.card (greenHClass a) :=
      Nat.card_pos_iff.mpr ⟨⟨a, mem_greenHClass_self a⟩, inferInstance⟩
    let mkR := Quotient.mk (greenRDSetoid a)
    let mkL := Quotient.mk (greenLDSetoid a)
    let w : Quotient (greenRDSetoid a) → Quotient (greenLDSetoid a) → ℝ := fun A D ↦
      ((Finset.univ.filter fun u : greenDClass a ↦ mkR u = A ∧ mkL (σ u) = D).card : ℝ)
    refine ⟨(Fintype.card (Quotient (greenLDSetoid a)) : ℝ) * (Nat.card (greenHClass a) : ℝ),
      (Fintype.card (Quotient (greenRDSetoid a)) : ℝ) * (Nat.card (greenHClass a) : ℝ), w,
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hH_pos),
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hH_pos),
      fun _ _ ↦ Nat.cast_nonneg _, fun A D hnot ↦ ?_, fun A ↦ ?_, fun D ↦ ?_⟩
    · have hempty : (Finset.univ.filter fun u : greenDClass a ↦
          mkR u = A ∧ mkL (σ u) = D) = ∅ := Finset.filter_eq_empty_iff.mpr <| by
        rintro u _ ⟨rfl, rfl⟩
        obtain ⟨⟨he, hRu, hLσu⟩, -⟩ := (hσ u).isIdempotentElem_mul_greenR_greenL
        exact hnot ⟨u.val * (σ u).val, he, hRu, hLσu⟩
      dsimp only [w]; rw [hempty]; simp
    · have hsum_nat : ∑ D : Quotient (greenLDSetoid a),
          (Finset.univ.filter fun u : greenDClass a ↦ mkR u = A ∧ mkL (σ u) = D).card =
          Fintype.card (Quotient (greenLDSetoid a)) * Nat.card (greenHClass a) := by
        rw [sum_card_filter_eq (fun u ↦ mkL (σ u)) (fun u ↦ mkR u = A),
          ← sum_card_filter_eq mkL (fun u ↦ mkR u = A),
          Finset.sum_congr rfl fun B _ ↦ card_dClassHCell_eq a A B]
        simp [Finset.sum_const]
      rw [show (∑ D, w A D) = _ from (Nat.cast_sum ..).symm, hsum_nat, Nat.cast_mul]
    · have hsum_nat : ∑ A : Quotient (greenRDSetoid a),
          (Finset.univ.filter fun u : greenDClass a ↦ mkR u = A ∧ mkL (σ u) = D).card =
          Fintype.card (Quotient (greenRDSetoid a)) * Nat.card (greenHClass a) := by
        rw [Finset.sum_congr rfl fun A _ ↦ congrArg Finset.card
            (Finset.filter_congr fun _ _ ↦ and_comm),
          sum_card_filter_eq mkR (fun u ↦ mkL (σ u) = D)]
        have hbij : (Finset.univ.filter fun u : greenDClass a ↦ mkL (σ u) = D).card =
            (Finset.univ.filter fun v : greenDClass a ↦ mkL v = D).card := by
          simp_rw [Finset.card_filter]; exact Fintype.sum_bijective σ σ.bijective _ _ fun _ ↦ rfl
        rw [hbij, ← sum_card_filter_eq mkR (fun v ↦ mkL v = D),
          Finset.sum_congr rfl fun C _ ↦ (congrArg Finset.card
            (Finset.filter_congr fun _ _ ↦ and_comm)).trans (card_dClassHCell_eq a C D)]
        simp [Finset.sum_const]
      rw [show (∑ A, w A D) = _ from (Nat.cast_sum ..).symm, hsum_nat, Nat.cast_mul]
  · obtain ⟨τ, hτ⟩ := (Relation.hasBalancedWeighting_iff_exists_perm_crossedSquare _).mp hBW
    exact ⟨dClassPermOfCrossedSquarePerm a τ hτ, dClassPermOfCrossedSquarePerm_spec a τ hτ⟩

end StructureMatrix

/-! ### 4. $0$-Rectangular Bands and Principal Factors -/

section ZeroRectangularBands

/-- The $0$-rectangular band `{0} ⊔ (P × Q)` associated with a relation `R : P → Q → Prop`. -/
inductive ZeroRectangularBand {P Q : Type*} (_R : P → Q → Prop) where
  /-- The absorbing zero element. -/
  | zero : ZeroRectangularBand _R
  /-- A nonzero element `(fst, snd) ∈ P × Q`. -/
  | mk (fst : P) (snd : Q) : ZeroRectangularBand _R
  deriving DecidableEq

namespace ZeroRectangularBand
variable {P Q : Type*} {R : P → Q → Prop}

/-- Canonical bijection between `Semigroup.ZeroRectangularBand R` and `Option (P × Q)`. -/
def equivOption (P Q : Type*) (R : P → Q → Prop) : ZeroRectangularBand R ≃ Option (P × Q) where
  toFun | .zero => none | .mk a b => some (a, b)
  invFun | none => .zero | some (a, b) => .mk a b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

instance instZero (R : P → Q → Prop) : Zero (ZeroRectangularBand R) := ⟨ZeroRectangularBand.zero⟩

noncomputable instance instMul (R : P → Q → Prop) : Mul (ZeroRectangularBand R) :=
  ⟨fun x y ↦ match x, y with
    | .zero, _ => .zero
    | _, .zero => .zero
    | .mk a b, .mk c d => have := Classical.propDecidable (R c b); if R c b then .mk a d else .zero⟩

lemma zero_def : (0 : ZeroRectangularBand R) = ZeroRectangularBand.zero := rfl

@[simp] theorem mk_ne_zero (p : P) (q : Q) : (mk p q : ZeroRectangularBand R) ≠ 0 :=
  fun h ↦ by cases h

@[simp] theorem zero_ne_mk (p : P) (q : Q) : (0 : ZeroRectangularBand R) ≠ mk p q :=
  fun h ↦ by cases h

theorem eq_zero_or_exists_mk (x : ZeroRectangularBand R) : x = 0 ∨ ∃ p q, x = mk p q := by
  cases x with | zero => exact Or.inl rfl | mk p q => exact Or.inr ⟨p, q, rfl⟩

theorem exists_mk_of_ne_zero {x : ZeroRectangularBand R} (hx : x ≠ 0) : ∃ p q, x = mk p q :=
  (eq_zero_or_exists_mk x).elim (fun h ↦ absurd h hx) id

theorem zero_mul_eq (x : ZeroRectangularBand R) : (0 : ZeroRectangularBand R) * x = 0 := rfl

theorem mul_zero_eq (x : ZeroRectangularBand R) : x * (0 : ZeroRectangularBand R) = 0 := by
  cases x <;> rfl

@[simp, grind =] theorem mk_mul_mk_of_rel {a c : P} {b d : Q} (h : R c b) :
    (mk a b : ZeroRectangularBand R) * mk c d = mk a d := by
  classical change (if R c b then (mk a d : ZeroRectangularBand R) else 0) = mk a d; simp [h]

@[simp, grind =] theorem mk_mul_mk_of_not_rel {a c : P} {b d : Q} (h : ¬ R c b) :
    (mk a b : ZeroRectangularBand R) * mk c d = 0 := by
  classical change (if R c b then (mk a d : ZeroRectangularBand R) else 0) = 0; simp [h]

/-- `SemigroupWithZero` structure on `Semigroup.ZeroRectangularBand R` for any relation `R`. -/
noncomputable instance instSemigroupWithZero (R : P → Q → Prop) :
    SemigroupWithZero (ZeroRectangularBand R) where
  zero_mul := zero_mul_eq
  mul_zero := mul_zero_eq
  mul_assoc x y z := by
    cases x with
    | zero => simp only [← zero_def, zero_mul_eq]
    | mk a b => cases y with
      | zero => simp only [← zero_def, mul_zero_eq, zero_mul_eq]
      | mk c d => cases z with
        | zero => simp only [← zero_def, mul_zero_eq]
        | mk e f => by_cases hcb : R c b <;> by_cases hed : R e d <;>
            simp [hcb, hed, zero_mul_eq, mul_zero_eq]

instance instFintype [Fintype P] [Fintype Q] : Fintype (ZeroRectangularBand R) :=
  Fintype.ofEquiv (Option (P × Q)) (equivOption P Q R).symm

instance instNontrivial [Nonempty P] [Nonempty Q] : Nontrivial (ZeroRectangularBand R) :=
  let ⟨p⟩ := ‹Nonempty P›; let ⟨q⟩ := ‹Nonempty Q›; ⟨⟨mk p q, 0, mk_ne_zero p q⟩⟩

theorem card_eq [Fintype P] [Fintype Q] :
    Fintype.card (ZeroRectangularBand R) = Fintype.card P * Fintype.card Q + 1 := by
  rw [Fintype.card_congr (equivOption P Q R), Fintype.card_option, Fintype.card_prod]

theorem isSemigroupInverse_mk_iff (u v : P × Q) :
    IsSemigroupInverse (mk u.1 u.2 : ZeroRectangularBand R) (mk v.1 v.2) ↔
      Relation.crossedSquare R u v := by
  rw [isSemigroupInverse_iff, Relation.crossedSquare_iff]
  refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    simp only [mk_mul_mk_of_rel h1, mk_mul_mk_of_rel h2, and_self]⟩
  by_cases hcb : R v.1 u.2
  · rw [mk_mul_mk_of_rel hcb] at h1
    by_cases had : R u.1 v.2
    · exact ⟨had, hcb⟩
    · rw [mk_mul_mk_of_not_rel had] at h1; exact False.elim (zero_ne_mk u.1 u.2 h1)
  · rw [mk_mul_mk_of_not_rel hcb, zero_mul] at h1; exact False.elim (zero_ne_mk u.1 u.2 h1)

theorem hasPermutationMatching_iff_exists_perm_crossedSquare :
    HasPermutationMatching (ZeroRectangularBand R) ↔
      ∃ σ : Equiv.Perm (P × Q), ∀ u : P × Q, Relation.crossedSquare R u (σ u) := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · have h0 : σ 0 = 0 := isSemigroupInverse_zero_iff.mp (hσ 0)
    have hne : ∀ u : P × Q, (equivOption P Q R (σ (mk u.1 u.2))).isSome := fun u ↦
      Option.isSome_iff_ne_none.mpr fun heq ↦ mk_ne_zero u.1 u.2 <| σ.injective <| by
        have h' := congrArg (equivOption P Q R).symm heq
        rw [(equivOption P Q R).symm_apply_apply] at h'; exact h'.trans h0.symm
    let f : P × Q → P × Q := fun u ↦ (equivOption P Q R (σ (mk u.1 u.2))).get (hne u)
    have hf_mk : ∀ u : P × Q, mk (f u).1 (f u).2 = σ (mk u.1 u.2) := fun u ↦ by
      change (equivOption P Q R).symm (some (f u)) = σ (mk u.1 u.2)
      rw [Option.some_get]; exact (equivOption P Q R).symm_apply_apply _
    refine ⟨Equiv.ofBijective f ⟨fun u₁ u₂ h ↦ ?_, fun v ↦ ?_⟩, fun u ↦
      (isSemigroupInverse_mk_iff u (f u)).mp (hf_mk u ▸ hσ (mk u.1 u.2))⟩
    · have hm := σ.injective ((hf_mk u₁).symm.trans ((congrArg (fun p ↦ mk p.1 p.2) h).trans
        (hf_mk u₂)))
      exact Prod.ext (mk.inj hm).1 (mk.inj hm).2
    · obtain ⟨w, hw⟩ := σ.surjective (mk v.1 v.2)
      have hw0 : w ≠ 0 := fun h ↦ zero_ne_mk v.1 v.2 ((h ▸ hw).symm.trans h0).symm
      obtain ⟨p, q, rfl⟩ := exists_mk_of_ne_zero hw0
      have hm : (mk (f (p, q)).1 (f (p, q)).2 : ZeroRectangularBand R) = mk v.1 v.2 :=
        (hf_mk (p, q)).trans hw
      exact ⟨(p, q), Prod.ext (mk.inj hm).1 (mk.inj hm).2⟩
  · let e : Option (P × Q) ≃ ZeroRectangularBand R := (equivOption P Q R).symm
    refine ⟨e.permCongr (Equiv.optionCongr τ), fun x ↦ ?_⟩
    cases x with
    | zero => exact isSemigroupInverse_zero_iff.mpr rfl
    | mk p q =>
      have hstep : (e.permCongr (Equiv.optionCongr τ)) (mk p q) =
          mk (τ (p, q)).1 (τ (p, q)).2 := rfl
      rw [hstep]; exact (isSemigroupInverse_mk_iff (p, q) (τ (p, q))).mpr (hτ (p, q))

theorem hasPermutationMatching_iff_hasBalancedWeighting [Fintype P] [Fintype Q]
    [Nonempty P] [Nonempty Q] :
    HasPermutationMatching (ZeroRectangularBand R) ↔ Relation.HasBalancedWeighting R :=
  hasPermutationMatching_iff_exists_perm_crossedSquare.trans
    (Relation.hasBalancedWeighting_iff_exists_perm_crossedSquare R).symm

end ZeroRectangularBand

/-- A semigroup with zero $B$ is a *$0$-rectangular band* if $B$ is nontrivial, $0$-simple,
regular, and satisfies $x y x \in \{x, 0\}$ for all $x, y \in B$. -/
def IsZeroRectangularBand (B : Type*) [SemigroupWithZero B] : Prop :=
  Nontrivial B ∧ (∀ x y : B, x ≠ 0 → y ≠ 0 → ∃ u v : B, u * x * v = y) ∧
    IsRegular B ∧ ∀ x y : B, x * y * x = x ∨ x * y * x = 0

lemma isZeroRectangularBand_def (B : Type*) [SemigroupWithZero B] :
    IsZeroRectangularBand B =
      (Nontrivial B ∧ (∀ x y : B, x ≠ 0 → y ≠ 0 → ∃ u v : B, u * x * v = y) ∧
        IsRegular B ∧ ∀ x y : B, x * y * x = x ∨ x * y * x = 0) := rfl

theorem isZeroRectangularBand_iff {B : Type*} [SemigroupWithZero B] :
    IsZeroRectangularBand B ↔
      Nontrivial B ∧ (∀ x y : B, x ≠ 0 → y ≠ 0 → ∃ u v : B, u * x * v = y) ∧
        IsRegular B ∧ ∀ x y : B, x * y * x = x ∨ x * y * x = 0 := Iff.rfl

private lemma eq_zero_of_greenRLE_zero {B : Type*} [SemigroupWithZero B] {x : B}
    (h : GreenRLE x 0) : x = 0 := by
  obtain ⟨u, hu⟩ := h; cases u with
  | one => exact WithOne.coe_inj.mp (by simpa using hu.symm)
  | coe s => exact (WithOne.coe_inj.mp (by simpa [← WithOne.coe_mul] using hu)).symm

private lemma eq_zero_of_greenLLE_zero {B : Type*} [SemigroupWithZero B] {x : B}
    (h : GreenLLE x 0) : x = 0 := by
  obtain ⟨u, hu⟩ := h; cases u with
  | one => exact WithOne.coe_inj.mp (by simpa using hu.symm)
  | coe s => exact (WithOne.coe_inj.mp (by simpa [← WithOne.coe_mul] using hu)).symm

private lemma eq_zero_of_greenJLE_zero {B : Type*} [SemigroupWithZero B] {x : B}
    (h : GreenJLE x 0) : x = 0 := by
  obtain ⟨u, v, huv⟩ := h
  have hz : u * ((0 : B) : WithOne B) * v = ((0 : B) : WithOne B) := by
    cases u <;> cases v <;> simp [← WithOne.coe_mul]
  exact WithOne.coe_inj.mp (huv.symm.trans hz)

namespace IsZeroRectangularBand
variable {B : Type*} [SemigroupWithZero B]

theorem nontrivial (hB : IsZeroRectangularBand B) : Nontrivial B := hB.1

theorem isRegular (hB : IsZeroRectangularBand B) : IsRegular B := hB.2.2.1

theorem mul_mul_self_eq_or_zero (hB : IsZeroRectangularBand B) (x y : B) :
    x * y * x = x ∨ x * y * x = 0 := hB.2.2.2 x y

/-- Every $0$-rectangular band is combinatorial ($\mathcal{H}$-trivial). -/
theorem isCombinatorial (hB : IsZeroRectangularBand B) : IsCombinatorial B := by
  intro x y hH
  by_cases hx0 : x = 0
  · exact hx0.trans (eq_zero_of_greenRLE_zero (hx0 ▸ hH.greenR.2)).symm
  · have hy0 : y ≠ 0 := fun h0 ↦ hx0 (eq_zero_of_greenRLE_zero (h0 ▸ hH.greenR.1))
    obtain ⟨v, hv⟩ := hH.greenL.2; cases v with
    | one => exact WithOne.coe_inj.mp (by simpa using hv)
    | coe s =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
      obtain ⟨z, hz⟩ := hB.isRegular x
      have hRe : GreenR (x * z) x :=
        ⟨⟨z, (WithOne.coe_mul x z).symm⟩, ⟨x, by rw [← WithOne.coe_mul, hz.eq]⟩⟩
      have hey : (x * z) * y = y :=
        hz.isIdempotentElem_mul_right.mul_eq_right_of_greenRLE (hH.greenR.symm.trans hRe.symm).1
      have hez : (x * z) * y = x * (z * s) * x := by rw [← hv]; simp only [mul_assoc]
      rcases hB.mul_mul_self_eq_or_zero x (z * s) with h | h
      · exact (hey.symm.trans (hez.trans h)).symm
      · exact False.elim (hy0 (hey.symm.trans (hez.trans h)))

/-- Every nonzero idempotent in a $0$-rectangular band is $0$-primitive. -/
theorem eq_of_isZeroPrimitiveIdempotent (hB : IsZeroRectangularBand B) {e f : B}
    (_he : IsIdempotentElem e) (_hf : IsIdempotentElem f) (hf0 : f ≠ 0)
    (hef : e * f = f) (hfe : f * e = f) : f = e := by
  have h1 : e * f * e = f := by rw [hef, hfe]
  rcases hB.mul_mul_self_eq_or_zero e f with h | h
  · exact h1.symm.trans h
  · exact False.elim (hf0 (h1.symm.trans h))

private lemma greenL_mul_of_ne_zero (hB : IsZeroRectangularBand B) {x y : B} (hxy : x * y ≠ 0) :
    GreenL (x * y) y := by
  obtain ⟨p, hp⟩ := hB.isRegular (x * y); obtain ⟨y', hy'⟩ := hB.isRegular y
  let f : B := p * (x * y); let e : B := y' * y
  have hf0 : f ≠ 0 := fun h ↦ hxy <| by
    have := hp.eq; rw [mul_assoc, show p * (x * y) = f from rfl, h, mul_zero] at this
    exact this.symm
  have hfe : f * e = f := by
    dsimp only [f, e]; rw [mul_assoc p (x * y) (y' * y), mul_assoc x y (y' * y),
      ← mul_assoc y y' y, hy'.eq]
  have hef0 : e * f ≠ 0 := fun h ↦ hf0 <| by
    calc f = (f * e) * f := by rw [hfe, hp.isIdempotentElem_mul_left.eq]
      _ = 0 := by rw [mul_assoc, h, mul_zero]
  have hef_idem : IsIdempotentElem (e * f) := by
    rw [IsIdempotentElem]; calc (e * f) * (e * f) = e * (f * e) * f := by simp only [mul_assoc]
      _ = e * (f * f) := by rw [hfe, mul_assoc]
      _ = e * f := by rw [hp.isIdempotentElem_mul_left.eq]
  have hef_eq : e * f = e := hB.eq_of_isZeroPrimitiveIdempotent hy'.isIdempotentElem_mul_left
    hef_idem hef0 (by rw [← mul_assoc, hy'.isIdempotentElem_mul_left.eq]) (by rw [mul_assoc, hfe])
  refine ⟨⟨x, (WithOne.coe_mul x y).symm⟩,
    ⟨y * p, (WithOne.coe_mul (y * p) (x * y)).symm.trans (congrArg WithOne.coe ?_)⟩⟩
  calc (y * p) * (x * y) = (y * (y' * y)) * f := by rw [mul_assoc y p, ← mul_assoc y y' y, hy'.eq]
    _ = y * e := by simp only [e, mul_assoc, hef_eq]
    _ = y := by dsimp only [e]; rw [← mul_assoc, hy'.eq]

private lemma greenR_mul_of_ne_zero (hB : IsZeroRectangularBand B) {x y : B} (hxy : x * y ≠ 0) :
    GreenR (x * y) x := by
  obtain ⟨p, hp⟩ := hB.isRegular (x * y); obtain ⟨x', hx'⟩ := hB.isRegular x
  let f : B := (x * y) * p; let e : B := x * x'
  have hf0 : f ≠ 0 := fun h ↦ hxy <| by
    have := hp.eq; rw [show (x * y) * p = f from rfl, h, zero_mul] at this; exact this.symm
  have hef : e * f = f := by
    calc (x * x') * ((x * y) * p) = ((x * x' * x) * y) * p := by simp only [mul_assoc]
      _ = (x * y) * p := by rw [hx'.eq]
  have hfe0 : f * e ≠ 0 := fun h ↦ hf0 <| by
    calc f = f * (e * f) := by rw [hef, hp.isIdempotentElem_mul_right.eq]
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  have hfe_idem : IsIdempotentElem (f * e) := by
    rw [IsIdempotentElem]; calc (f * e) * (f * e) = f * (e * f) * e := by simp only [mul_assoc]
      _ = f * f * e := by rw [hef]
      _ = f * e := by rw [hp.isIdempotentElem_mul_right.eq]
  have hfe_eq : f * e = e := hB.eq_of_isZeroPrimitiveIdempotent hx'.isIdempotentElem_mul_right
    hfe_idem hfe0 (by rw [← mul_assoc, hef]) (by rw [mul_assoc, hx'.isIdempotentElem_mul_right.eq])
  refine ⟨⟨y, (WithOne.coe_mul x y).symm⟩,
    ⟨p * x, (WithOne.coe_mul (x * y) (p * x)).symm.trans (congrArg WithOne.coe ?_)⟩⟩
  calc (x * y) * (p * x) = f * ((x * x') * x) := by simp only [f, mul_assoc, hx'.eq]
    _ = e * x := by simp only [e, ← mul_assoc, hfe_eq]
    _ = x := by dsimp only [e]; exact hx'.eq

/-- Every $0$-rectangular band is categorical at zero. -/
theorem mul_ne_zero_of_mul_ne_zero (hB : IsZeroRectangularBand B) {x y z : B}
    (hxy : x * y ≠ 0) (hyz : y * z ≠ 0) : x * y * z ≠ 0 := fun h0 ↦ by
  obtain ⟨u, hu⟩ := (hB.greenL_mul_of_ne_zero hxy).2; cases u with
  | one => rw [one_mul, WithOne.coe_inj] at hu; exact hyz (by rw [← hu, h0])
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
             exact hyz (by rw [← hu, mul_assoc, h0, mul_zero])

/-- Every $0$-rectangular band is stable. -/
theorem isStable (hB : IsZeroRectangularBand B) : IsStable B := fun a b ↦ by
  classical
  refine ⟨fun hJ ↦ ?_, fun hJ ↦ ?_⟩
  · by_cases hab : a * b = 0
    · have ha0 := eq_zero_of_greenJLE_zero (hab ▸ hJ.2)
      rw [ha0, zero_mul]
    · exact hB.greenR_mul_of_ne_zero hab
  · by_cases hba : b * a = 0
    · have ha0 := eq_zero_of_greenJLE_zero (hba ▸ hJ.2)
      rw [ha0, mul_zero]
    · exact hB.greenL_mul_of_ne_zero hba

/-- In a $0$-rectangular band, all nonzero elements lie in a single $\mathcal{D}$-class. -/
theorem greenD_of_ne_zero (hB : IsZeroRectangularBand B) {x y : B} (hx : x ≠ 0) (hy : y ≠ 0) :
    GreenD x y := by
  obtain ⟨u, v, huv⟩ := hB.2.1 x y hx hy
  have hux : u * x ≠ 0 := fun h ↦ hy (by rw [← huv, h, zero_mul])
  exact (hB.greenL_mul_of_ne_zero hux).symm.greenD.trans
    (huv ▸ (hB.greenR_mul_of_ne_zero (huv.symm ▸ hy)).symm.greenD)

theorem greenDClass_eq_ne_zero (hB : IsZeroRectangularBand B) {x : B} (hx : x ≠ 0) :
    greenDClass x = {y : B | y ≠ 0} := Set.ext fun y ↦
  ⟨fun ⟨c, hyc, hcx⟩ hy0 ↦ hx <| by
      have hc0 := eq_zero_of_greenLLE_zero (hy0 ▸ hyc.2)
      rw [hc0] at hcx; exact eq_zero_of_greenRLE_zero hcx.2,
   fun hy ↦ hB.greenD_of_ne_zero hy hx⟩

theorem twoSidedIdeal_eq_singleton_zero_or_univ (hB : IsZeroRectangularBand B) {I : Set B}
    (hI : IsTwoSidedIdeal I) (hne : I.Nonempty) : I = {0} ∨ I = Set.univ := by
  by_cases h : ∃ x ∈ I, x ≠ 0
  · obtain ⟨x, hxI, hx0⟩ := h; refine Or.inr (Set.eq_univ_iff_forall.mpr fun y ↦ ?_)
    by_cases hy0 : y = 0
    · exact hy0 ▸ zero_mul x ▸ hI.mul_left 0 hxI
    · obtain ⟨u, v, rfl⟩ := hB.2.1 x y hx0 hy0; exact hI.mul_right (hI.mul_left u hxI) v
  · push Not at h; obtain ⟨a, haI⟩ := hne
    exact Or.inl (Set.ext fun y ↦ ⟨fun hyI ↦ h y hyI, fun hy0 ↦ hy0 ▸ h a haI ▸ haI⟩)

end IsZeroRectangularBand

end ZeroRectangularBands
end Semigroup

namespace MulEquiv
open Semigroup

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsZeroRectangularBand`. -/
theorem isZeroRectangularBand_iff {B₁ B₂ : Type*} [SemigroupWithZero B₁] [SemigroupWithZero B₂]
    (e : B₁ ≃* B₂) : IsZeroRectangularBand B₁ ↔ IsZeroRectangularBand B₂ := by
  have he0 : e 0 = 0 := map_zero e
  have he0' : e.symm 0 = 0 := map_zero e.symm
  have hnt : Nontrivial B₁ ↔ Nontrivial B₂ :=
    ⟨fun ⟨⟨a, b, hab⟩⟩ ↦ ⟨⟨e a, e b, e.injective.ne hab⟩⟩,
     fun ⟨⟨a, b, hab⟩⟩ ↦ ⟨⟨e.symm a, e.symm b, e.symm.injective.ne hab⟩⟩⟩
  have hreg : IsRegular B₁ ↔ IsRegular B₂ :=
    ⟨fun h y ↦ by
        simpa only [MulEquiv.apply_symm_apply] using
          (e.isVonNeumannRegularElem_iff).mpr (h (e.symm y)),
     fun h x ↦ (e.isVonNeumannRegularElem_iff).mp (h (e x))⟩
  rw [Semigroup.isZeroRectangularBand_iff (B := B₁), Semigroup.isZeroRectangularBand_iff (B := B₂),
    hnt]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr hreg ?_)
  · refine ⟨fun h x y hx hy ↦ ?_, fun h x y hx hy ↦ ?_⟩
    · obtain ⟨u, v, huv⟩ := h (e.symm x) (e.symm y)
        (fun h0 ↦ hx (by simpa [he0] using congrArg e h0))
        (fun h0 ↦ hy (by simpa [he0] using congrArg e h0))
      exact ⟨e u, e v, by simpa only [map_mul, e.apply_symm_apply] using congrArg e huv⟩
    · obtain ⟨u, v, huv⟩ := h (e x) (e y)
        (fun h0 ↦ hx (e.injective (h0.trans he0.symm)))
        (fun h0 ↦ hy (e.injective (h0.trans he0.symm)))
      exact ⟨e.symm u, e.symm v, by
        simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm huv⟩
  · refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
    · rcases h (e.symm x) (e.symm y) with h1 | h1
      · exact Or.inl (by simpa only [map_mul, e.apply_symm_apply] using congrArg e h1)
      · exact Or.inr (by simpa only [map_mul, e.apply_symm_apply, he0] using congrArg e h1)
    · rcases h (e x) (e y) with h1 | h1
      · exact Or.inl (by simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm h1)
      · exact Or.inr (by simpa only [map_mul, e.symm_apply_apply, he0'] using congrArg e.symm h1)

end MulEquiv

namespace Semigroup
section PrincipalFactor

namespace ZeroRectangularBand

/-- `ZeroRectangularBand R` is a $0$-rectangular band iff $P, Q$ are nonempty and every row and
column of `R` is nonempty. -/
theorem isZeroRectangularBand {P Q : Type*} {R : P → Q → Prop} [Nonempty P] [Nonempty Q]
    (hRows : ∀ i : P, ∃ j : Q, R i j) (hCols : ∀ j : Q, ∃ i : P, R i j) :
    IsZeroRectangularBand (ZeroRectangularBand R) := by
  refine ⟨inferInstance, fun x y hx hy ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := exists_mk_of_ne_zero hx; obtain ⟨c, d, rfl⟩ := exists_mk_of_ne_zero hy
    obtain ⟨b', hab'⟩ := hRows a; obtain ⟨a', ha'b⟩ := hCols b
    exact ⟨mk c b', mk a' d, by rw [mk_mul_mk_of_rel hab', mk_mul_mk_of_rel ha'b]⟩
  · cases x with
    | zero => exact ⟨0, by rw [← zero_def, isInnerInverse_iff, zero_mul, zero_mul]⟩
    | mk a b =>
      obtain ⟨d, had⟩ := hRows a; obtain ⟨c, hcb⟩ := hCols b
      exact ⟨mk c d, by rw [isInnerInverse_iff, mk_mul_mk_of_rel hcb, mk_mul_mk_of_rel had]⟩
  · cases x with
    | zero => exact Or.inr (by rw [← zero_def, zero_mul, zero_mul])
    | mk a b => cases y with
      | zero => exact Or.inr (by rw [← zero_def, mul_zero, zero_mul])
      | mk c d =>
        by_cases hcb : R c b
        · by_cases had : R a d
          · exact Or.inl (by rw [mk_mul_mk_of_rel hcb, mk_mul_mk_of_rel had])
          · exact Or.inr (by rw [mk_mul_mk_of_rel hcb, mk_mul_mk_of_not_rel had])
        · exact Or.inr (by rw [mk_mul_mk_of_not_rel hcb, zero_mul])

theorem isZeroRectangularBand_iff {P Q : Type*} (R : P → Q → Prop) :
    IsZeroRectangularBand (ZeroRectangularBand R) ↔
      Nonempty P ∧ Nonempty Q ∧ (∀ i : P, ∃ j : Q, R i j) ∧ (∀ j : Q, ∃ i : P, R i j) := by
  refine ⟨fun hB ↦ ?_, fun ⟨_, _, hR, hC⟩ ↦ isZeroRectangularBand hR hC⟩
  have hne : ∃ p : P, ∃ q : Q, True := by
    obtain ⟨x, y, hxy⟩ := hB.nontrivial.exists_pair_ne
    by_cases hx : x = 0
    · subst hx; obtain ⟨p, q, rfl⟩ := exists_mk_of_ne_zero hxy.symm; exact ⟨p, q, trivial⟩
    · obtain ⟨p, q, rfl⟩ := exists_mk_of_ne_zero hx; exact ⟨p, q, trivial⟩
  obtain ⟨p₀, q₀, _⟩ := hne; refine ⟨⟨p₀⟩, ⟨q₀⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hB.isRegular (mk i q₀)
    cases y with
    | zero =>
      rw [← zero_def, isInnerInverse_iff, mul_zero, zero_mul] at hy
      exact False.elim (zero_ne_mk i q₀ hy)
    | mk c d =>
      by_cases hid : R i d
      · exact ⟨d, hid⟩
      · by_cases hcq : R c q₀
        · rw [isInnerInverse_iff, mk_mul_mk_of_rel hcq, mk_mul_mk_of_not_rel hid] at hy
          exact False.elim (zero_ne_mk i q₀ hy)
        · rw [isInnerInverse_iff, mk_mul_mk_of_not_rel hcq, zero_mul] at hy
          exact False.elim (zero_ne_mk i q₀ hy)
  · obtain ⟨y, hy⟩ := hB.isRegular (mk p₀ j)
    cases y with
    | zero =>
      rw [← zero_def, isInnerInverse_iff, mul_zero, zero_mul] at hy
      exact False.elim (zero_ne_mk p₀ j hy)
    | mk c d =>
      by_cases hcj : R c j
      · exact ⟨c, hcj⟩
      · rw [isInnerInverse_iff, mk_mul_mk_of_not_rel hcj, zero_mul] at hy
        exact False.elim (zero_ne_mk p₀ j hy)

end ZeroRectangularBand

theorem IsStable.mul_mem_greenDClass_iff {S : Type*} [Semigroup S] (hSt : IsStable S)
    {a x y : S} (hx : x ∈ greenDClass a) (hy : y ∈ greenDClass a) :
    x * y ∈ greenDClass a ↔ GreenR (x * y) x ∧ GreenL (x * y) y :=
  ⟨fun hxy ↦ ⟨hSt.1 (hxy.trans hx.symm).greenJ, hSt.2 (hxy.trans hy.symm).greenJ⟩,
    fun ⟨hR, _⟩ ↦ hR.greenD.trans hx⟩

theorem IsStable.mul_mem_greenDClass_iff_exists_isIdempotentElem {S : Type*} [Semigroup S]
    (hSt : IsStable S) {a x y : S} (hx : x ∈ greenDClass a) (hy : y ∈ greenDClass a) :
    x * y ∈ greenDClass a ↔ ∃ e : S, IsIdempotentElem e ∧ GreenL x e ∧ GreenR e y :=
  (hSt.mul_mem_greenDClass_iff hx hy).trans greenR_and_greenL_mul_iff_exists_isIdempotentElem

/-- The principal factor $D_a \cup \{0\}$ of a $\mathcal{D}$-class $D_a$ in $S$. -/
def PrincipalFactor {S : Type*} [Semigroup S] (a : S) : Type _ := Option (greenDClass a)

namespace PrincipalFactor
variable {S : Type*} [Semigroup S]

/-- Embed `x : greenDClass a` into `Semigroup.PrincipalFactor a`. -/
def mk {a : S} (x : greenDClass a) : PrincipalFactor a := some x

noncomputable instance instMulZeroClass (a : S) : MulZeroClass (PrincipalFactor a) where
  zero := none
  mul x y := match (x : Option (greenDClass a)), (y : Option (greenDClass a)) with
    | none, _ => none
    | _, none => none
    | some u, some v =>
      have := Classical.propDecidable (u.val * v.val ∈ greenDClass a)
      if h : u.val * v.val ∈ greenDClass a then some ⟨u.val * v.val, h⟩ else none
  zero_mul _ := rfl
  mul_zero x := by cases (x : Option (greenDClass a)) <;> rfl

instance instNontrivial (a : S) : Nontrivial (PrincipalFactor a) :=
  ⟨⟨mk ⟨a, GreenD.refl a⟩, 0, fun h ↦ by cases h⟩⟩

instance instFinite (a : S) [Finite (greenDClass a)] : Finite (PrincipalFactor a) :=
  inferInstanceAs (Finite (Option (greenDClass a)))

@[simp] theorem mk_ne_zero {a : S} (x : greenDClass a) : (mk x : PrincipalFactor a) ≠ 0 :=
  fun h ↦ by cases h

@[simp] theorem zero_ne_mk {a : S} (x : greenDClass a) : (0 : PrincipalFactor a) ≠ mk x :=
  fun h ↦ by cases h

theorem eq_zero_or_exists_mk {a : S} (x : PrincipalFactor a) :
    x = 0 ∨ ∃ u : greenDClass a, x = mk u := by
  rcases (x : Option (greenDClass a)) with _ | u; exacts [Or.inl rfl, Or.inr ⟨u, rfl⟩]

theorem mk_mul_mk_of_mem {a : S} {x y : greenDClass a} (h : x.val * y.val ∈ greenDClass a) :
    (mk x : PrincipalFactor a) * mk y = mk ⟨x.val * y.val, h⟩ := by
  classical
  change (if h' : x.val * y.val ∈ greenDClass a then mk ⟨x.val * y.val, h'⟩ else
      (0 : PrincipalFactor a)) =
    mk ⟨x.val * y.val, h⟩; simp [h]

theorem mk_mul_mk_of_notMem {a : S} {x y : greenDClass a} (h : x.val * y.val ∉ greenDClass a) :
    (mk x : PrincipalFactor a) * mk y = 0 := by
  classical
  change (if h' : x.val * y.val ∈ greenDClass a then mk ⟨x.val * y.val, h'⟩ else
      (0 : PrincipalFactor a)) =
    (0 : PrincipalFactor a); simp [h]

theorem mul_assoc {a : S} (hSt : IsStable S) (x y z : PrincipalFactor a) :
    (x * y) * z = x * (y * z) := by
  rcases eq_zero_or_exists_mk x with rfl | ⟨u, rfl⟩; · simp
  rcases eq_zero_or_exists_mk y with rfl | ⟨v, rfl⟩; · simp
  rcases eq_zero_or_exists_mk z with rfl | ⟨w, rfl⟩; · simp
  have h1 : ∀ {p q r : S}, p ∈ greenDClass a → q ∈ greenDClass a → r ∈ greenDClass a →
      (p * q) * r ∈ greenDClass a → p * q ∈ greenDClass a ∧ q * r ∈ greenDClass a :=
    fun {p q r} hp _ hr hpqr ↦
      ⟨hSt.greenD_iff_greenJ.mpr ⟨(greenJLE_mul_right p q).trans hp.greenJ.1,
          hpqr.greenJ.2.trans (greenJLE_mul_right (p * q) r)⟩,
       hSt.greenD_iff_greenJ.mpr ⟨(greenJLE_mul_left q r).trans hr.greenJ.1,
          hpqr.greenJ.2.trans ((_root_.mul_assoc p q r).symm ▸ greenJLE_mul_left p (q * r))⟩⟩
  by_cases huv : u.val * v.val ∈ greenDClass a <;> by_cases hvw : v.val * w.val ∈ greenDClass a
  · rw [mk_mul_mk_of_mem huv, mk_mul_mk_of_mem hvw]
    by_cases huvw : (u.val * v.val) * w.val ∈ greenDClass a
    · have huvw' : u.val * (v.val * w.val) ∈ greenDClass a :=
        _root_.mul_assoc u.val v.val w.val ▸ huvw
      rw [mk_mul_mk_of_mem huvw, mk_mul_mk_of_mem huvw']
      exact congrArg mk (Subtype.ext (_root_.mul_assoc u.val v.val w.val))
    · have huvw' : u.val * (v.val * w.val) ∉ greenDClass a :=
        _root_.mul_assoc u.val v.val w.val ▸ huvw
      rw [mk_mul_mk_of_notMem huvw, mk_mul_mk_of_notMem huvw']
  · rw [mk_mul_mk_of_mem huv, mk_mul_mk_of_notMem hvw, mul_zero]
    exact mk_mul_mk_of_notMem fun h ↦ hvw (h1 u.property v.property w.property h).2
  · rw [mk_mul_mk_of_notMem huv, zero_mul, mk_mul_mk_of_mem hvw]
    exact (mk_mul_mk_of_notMem fun h ↦
      huv (h1 u.property v.property w.property (_root_.mul_assoc u.val v.val w.val ▸ h)).1).symm
  · rw [mk_mul_mk_of_notMem huv, mk_mul_mk_of_notMem hvw, zero_mul, mul_zero]

/-- `SemigroupWithZero` structure on `Semigroup.PrincipalFactor a` in a stable semigroup. -/
@[instance_reducible]
noncomputable def semigroupWithZero (hSt : IsStable S) (a : S) :
    SemigroupWithZero (PrincipalFactor a) :=
  { PrincipalFactor.instMulZeroClass a with mul_assoc := PrincipalFactor.mul_assoc hSt }

end PrincipalFactor

/-- Congruence on `Semigroup.PrincipalFactor a` identifying $\mathcal{H}$-related nonzero
elements while isolating $0$. -/
def principalFactorHCon {S : Type*} [Semigroup S] (hSt : IsStable S) (a : S) :
    Con (PrincipalFactor a) where
  r x y := match (x : Option (greenDClass a)), (y : Option (greenDClass a)) with
    | none, none => True
    | some u, some v => GreenH u.val v.val
    | _, _ => False
  iseqv :=
    { refl := fun x ↦ by cases (x : Option (greenDClass a)) <;> [exact trivial; exact GreenH.refl _]
      symm := fun {x y} h ↦ by
        cases (x : Option (greenDClass a)) <;> cases (y : Option (greenDClass a)) <;>
          first | exact trivial | exact False.elim h | exact h.symm
      trans := fun {x y z} hxy hyz ↦ by
        cases (x : Option (greenDClass a)) <;> cases (y : Option (greenDClass a)) <;>
          cases (z : Option (greenDClass a)) <;>
          first | exact trivial | exact False.elim hxy | exact False.elim hyz |
            exact hxy.trans hyz }
  mul' := fun {x₁ x₂ y₁ y₂} hx hy ↦ by
    rcases PrincipalFactor.eq_zero_or_exists_mk x₁ with rfl | ⟨u₁, rfl⟩
    · rcases PrincipalFactor.eq_zero_or_exists_mk x₂ with rfl | ⟨u₂, rfl⟩
      · simp
      · exact False.elim hx
    · rcases PrincipalFactor.eq_zero_or_exists_mk x₂ with rfl | ⟨u₂, rfl⟩
      · exact False.elim hx
      · rcases PrincipalFactor.eq_zero_or_exists_mk y₁ with rfl | ⟨v₁, rfl⟩
        · rcases PrincipalFactor.eq_zero_or_exists_mk y₂ with rfl | ⟨v₂, rfl⟩
          · simp
          · exact False.elim hy
        · rcases PrincipalFactor.eq_zero_or_exists_mk y₂ with rfl | ⟨v₂, rfl⟩
          · exact False.elim hy
          · have hxH : GreenH u₁.val u₂.val := hx; have hyH : GreenH v₁.val v₂.val := hy
            have hmem : u₁.val * v₁.val ∈ greenDClass a ↔ u₂.val * v₂.val ∈ greenDClass a := by
              rw [hSt.mul_mem_greenDClass_iff_exists_isIdempotentElem u₁.property v₁.property,
                hSt.mul_mem_greenDClass_iff_exists_isIdempotentElem u₂.property v₂.property]
              exact exists_congr fun e ↦ and_congr_right fun _ ↦
                and_congr ⟨fun h ↦ hxH.greenL.symm.trans h, fun h ↦ hxH.greenL.trans h⟩
                  ⟨fun h ↦ h.trans hyH.greenR, fun h ↦ h.trans hyH.greenR.symm⟩
            by_cases hm1 : u₁.val * v₁.val ∈ greenDClass a
            · have hm2 : u₂.val * v₂.val ∈ greenDClass a := hmem.mp hm1
              rw [PrincipalFactor.mk_mul_mk_of_mem hm1, PrincipalFactor.mk_mul_mk_of_mem hm2]
              have hr1 := (hSt.mul_mem_greenDClass_iff u₁.property v₁.property).mp hm1
              have hr2 := (hSt.mul_mem_greenDClass_iff u₂.property v₂.property).mp hm2
              exact ⟨(hr1.2.trans hyH.greenL).trans hr2.2.symm,
                (hr1.1.trans hxH.greenR).trans hr2.1.symm⟩
            · have hm2 : u₂.val * v₂.val ∉ greenDClass a := mt hmem.mpr hm1
              rw [PrincipalFactor.mk_mul_mk_of_notMem hm1, PrincipalFactor.mk_mul_mk_of_notMem hm2]
              exact trivial

/-- The principal factor quotient $(D_a \cup \{0\}) / \mathcal{H}$ of $D_a$ in a stable
semigroup. -/
def PrincipalFactorHQuot {S : Type*} [Semigroup S] (hSt : IsStable S) (a : S) : Type _ :=
  (principalFactorHCon hSt a).Quotient

namespace PrincipalFactorHQuot
variable {S : Type*} [Semigroup S] (hSt : IsStable S) (a : S)

/-- Embed `x : PrincipalFactor a` into `Semigroup.PrincipalFactorHQuot hSt a`. -/
def mk (x : PrincipalFactor a) : PrincipalFactorHQuot hSt a :=
  Quotient.mk (principalFactorHCon hSt a).toSetoid x

noncomputable instance instSemigroupWithZero : SemigroupWithZero (PrincipalFactorHQuot hSt a) where
  zero := mk hSt a 0
  mul q₁ q₂ := Quotient.liftOn₂ q₁ q₂ (fun x y ↦ mk hSt a (x * y))
    fun _ _ _ _ hx hy ↦ Quotient.sound ((principalFactorHCon hSt a).mul hx hy)
  zero_mul q := Quotient.inductionOn q fun x ↦ by
    change mk hSt a (0 * x) = mk hSt a 0; rw [zero_mul]
  mul_zero q := Quotient.inductionOn q fun x ↦ by
    change mk hSt a (x * 0) = mk hSt a 0; rw [mul_zero]
  mul_assoc q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦ by
    change mk hSt a ((x * y) * z) = mk hSt a (x * (y * z)); rw [PrincipalFactor.mul_assoc hSt]

instance instFinite [Finite (greenDClass a)] : Finite (PrincipalFactorHQuot hSt a) :=
  Finite.of_surjective (mk hSt a) Quotient.mk_surjective

instance instNontrivial : Nontrivial (PrincipalFactorHQuot hSt a) :=
  ⟨⟨mk hSt a (PrincipalFactor.mk ⟨a, GreenD.refl a⟩), 0, fun h ↦
    Quotient.exact (h : mk hSt a (PrincipalFactor.mk ⟨a, GreenD.refl a⟩) = mk hSt a 0)⟩⟩

@[simp] theorem mk_mul (x y : PrincipalFactor a) :
    mk hSt a x * mk hSt a y = mk hSt a (x * y) := rfl

@[simp] theorem mk_zero : mk hSt a 0 = (0 : PrincipalFactorHQuot hSt a) := rfl

end PrincipalFactorHQuot

/-- Canonical isomorphism $(D_a \cup \{0\}) / \mathcal{H} \simeq^* \mathrm{ZRB}(R_a)$. -/
noncomputable def principalFactorHQuotMulEquivZeroRectangularBand {S : Type*} [Semigroup S]
    (hSt : IsStable S) (a : S) :
    PrincipalFactorHQuot hSt a ≃* ZeroRectangularBand (dClassIdemRel a) where
  toFun q := Quotient.liftOn q (fun (x : PrincipalFactor a) ↦
      match (x : Option (greenDClass a)) with
      | none => 0
      | some u => ZeroRectangularBand.mk (Quotient.mk (greenRDSetoid a) u)
          (Quotient.mk (greenLDSetoid a) u))
    fun x y hxy ↦ by
      rcases (x : Option (greenDClass a)) with _ | u <;>
        rcases (y : Option (greenDClass a)) with _ | v
      · rfl
      · exact False.elim hxy
      · exact False.elim hxy
      · exact congrArg₂ ZeroRectangularBand.mk (Quotient.sound (hxy : GreenH u.val v.val).greenR)
          (Quotient.sound (hxy : GreenH u.val v.val).greenL)
  invFun z := match z with
    | .zero => 0
    | .mk i j => PrincipalFactorHQuot.mk hSt a
        (PrincipalFactor.mk (Classical.choose (exists_greenDClass_mk_eq a i j)))
  left_inv q := Quotient.inductionOn q fun x ↦ by
    rcases PrincipalFactor.eq_zero_or_exists_mk x with rfl | ⟨u, rfl⟩
    · rfl
    · have hs := Classical.choose_spec (exists_greenDClass_mk_eq a
        (Quotient.mk (greenRDSetoid a) u) (Quotient.mk (greenLDSetoid a) u))
      exact Quotient.sound ⟨Quotient.exact hs.2, Quotient.exact hs.1⟩
  right_inv z := by
    cases z with
    | zero => rfl
    | mk i j =>
      have hs := Classical.choose_spec (exists_greenDClass_mk_eq a i j)
      change ZeroRectangularBand.mk (Quotient.mk (greenRDSetoid a) _)
          (Quotient.mk (greenLDSetoid a) _) = ZeroRectangularBand.mk i j
      rw [hs.1, hs.2]
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
    rcases PrincipalFactor.eq_zero_or_exists_mk x with rfl | ⟨u, rfl⟩
    · change _ = (0 : ZeroRectangularBand (dClassIdemRel a)) * _; rw [zero_mul]; rfl
    rcases PrincipalFactor.eq_zero_or_exists_mk y with rfl | ⟨v, rfl⟩
    · change _ = _ * (0 : ZeroRectangularBand (dClassIdemRel a)); rw [mul_zero]; rfl
    change Quotient.liftOn (PrincipalFactorHQuot.mk hSt a (PrincipalFactor.mk u) *
        PrincipalFactorHQuot.mk hSt a (PrincipalFactor.mk v)) _ _ = _
    rw [PrincipalFactorHQuot.mk_mul]
    by_cases huv : u.val * v.val ∈ greenDClass a
    · have hRL := (hSt.mul_mem_greenDClass_iff u.property v.property).mp huv
      have hRel : dClassIdemRel a
          (Quotient.mk (greenRDSetoid a) v) (Quotient.mk (greenLDSetoid a) u) := by
        obtain ⟨e, he, hLu, hRv⟩ := greenR_and_greenL_mul_iff_exists_isIdempotentElem.mp hRL
        exact ⟨e, he, hRv, hLu.symm⟩
      rw [PrincipalFactor.mk_mul_mk_of_mem huv]
      change ZeroRectangularBand.mk (Quotient.mk (greenRDSetoid a) ⟨u.val * v.val, huv⟩)
          (Quotient.mk (greenLDSetoid a) ⟨u.val * v.val, huv⟩) =
        ZeroRectangularBand.mk (Quotient.mk (greenRDSetoid a) u)
          (Quotient.mk (greenLDSetoid a) u) *
        ZeroRectangularBand.mk (Quotient.mk (greenRDSetoid a) v)
          (Quotient.mk (greenLDSetoid a) v)
      rw [ZeroRectangularBand.mk_mul_mk_of_rel hRel]
      exact congrArg₂ ZeroRectangularBand.mk (Quotient.sound hRL.1) (Quotient.sound hRL.2)
    · have hNotRel : ¬ dClassIdemRel a
          (Quotient.mk (greenRDSetoid a) v) (Quotient.mk (greenLDSetoid a) u) := fun h ↦ by
        obtain ⟨e, he, hRv, hLu⟩ := (dClassIdemRel_mk a v u).mp h
        exact huv ((hSt.mul_mem_greenDClass_iff_exists_isIdempotentElem u.property v.property).mpr
          ⟨e, he, hLu.symm, hRv⟩)
      rw [PrincipalFactor.mk_mul_mk_of_notMem huv]
      change (0 : ZeroRectangularBand (dClassIdemRel a)) =
        ZeroRectangularBand.mk (Quotient.mk (greenRDSetoid a) u)
          (Quotient.mk (greenLDSetoid a) u) *
        ZeroRectangularBand.mk (Quotient.mk (greenRDSetoid a) v)
          (Quotient.mk (greenLDSetoid a) v)
      rw [ZeroRectangularBand.mk_mul_mk_of_not_rel hNotRel]

@[simp, grind =] theorem principalFactorHQuotMulEquivZeroRectangularBand_zero
    {S : Type*} [Semigroup S] (hSt : IsStable S) (a : S) :
    principalFactorHQuotMulEquivZeroRectangularBand hSt a 0 = 0 := rfl

@[simp, grind =] theorem principalFactorHQuotMulEquivZeroRectangularBand_mk
    {S : Type*} [Semigroup S] (hSt : IsStable S) (a : S) (u : greenDClass a) :
    principalFactorHQuotMulEquivZeroRectangularBand hSt a
        (PrincipalFactorHQuot.mk hSt a (PrincipalFactor.mk u)) =
      ZeroRectangularBand.mk (Quotient.mk (greenRDSetoid a) u)
        (Quotient.mk (greenLDSetoid a) u) := rfl

/-- When $D_a$ is regular in a stable semigroup, `(D_a ∪ {0})/H` is a $0$-rectangular band. -/
theorem IsRegularDClass.isZeroRectangularBand_principalFactorHQuot {S : Type*} [Semigroup S]
    (hSt : IsStable S) {a : S} (hReg : IsRegularDClass a) :
    IsZeroRectangularBand (PrincipalFactorHQuot hSt a) := by
  let _ : Nonempty (Quotient (greenRDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  let _ : Nonempty (Quotient (greenLDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  exact (principalFactorHQuotMulEquivZeroRectangularBand hSt a).isZeroRectangularBand_iff.mpr
    (ZeroRectangularBand.isZeroRectangularBand (dClassIdemRel_rows_nonempty hReg)
      (dClassIdemRel_cols_nonempty hReg))

/-- Every principal factor $\mathcal{H}$-quotient of a stable regular semigroup is a
$0$-rectangular band. -/
theorem IsRegular.isZeroRectangularBand_principalFactorHQuot {S : Type*} [Semigroup S]
    (hSt : IsStable S) (hReg : IsRegular S) (a : S) :
    IsZeroRectangularBand (PrincipalFactorHQuot hSt a) :=
  IsRegularDClass.isZeroRectangularBand_principalFactorHQuot hSt (hReg.isRegularDClass a)

/-- Balanced-weighting criterion for a single principal factor $\mathcal{H}$-quotient. -/
theorem hasPermutationMatching_principalFactorHQuot_iff_hasBalancedWeighting
    {S : Type*} [Semigroup S] (hSt : IsStable S) (a : S)
    [Fintype (Quotient (greenRDSetoid a))] [Fintype (Quotient (greenLDSetoid a))] :
    HasPermutationMatching (PrincipalFactorHQuot hSt a) ↔
      Relation.HasBalancedWeighting (dClassIdemRel a) := by
  let _ : Nonempty (Quotient (greenRDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  let _ : Nonempty (Quotient (greenLDSetoid a)) := ⟨Quotient.mk _ ⟨a, GreenD.refl a⟩⟩
  exact (principalFactorHQuotMulEquivZeroRectangularBand hSt a).hasPermutationMatching_iff.trans
    ZeroRectangularBand.hasPermutationMatching_iff_hasBalancedWeighting

/-- Reduction of permutation matchings on a finite $\mathcal{D}$-class to its principal factor
$\mathcal{H}$-quotient. -/
theorem hasPermutationMatchingOn_greenDClass_iff_hasPermutationMatching_principalFactorHQuot
    {S : Type*} [Semigroup S] (hSt : IsStable S) (a : S) [Finite (greenDClass a)] :
    HasPermutationMatchingOn (greenDClass a) ↔
      HasPermutationMatching (PrincipalFactorHQuot hSt a) := by
  let _ := Fintype.ofFinite (Quotient (greenRDSetoid a))
  let _ := Fintype.ofFinite (Quotient (greenLDSetoid a))
  exact (hasPermutationMatchingOn_greenDClass_iff_hasBalancedWeighting a).trans
    (hasPermutationMatching_principalFactorHQuot_iff_hasBalancedWeighting hSt a).symm

/-- **Higgins's reduction to principal factors**: a finite semigroup admits a permutation matching
if and only if every principal factor $\mathcal{H}$-quotient $(D_x \cup \{0\}) / \mathcal{H}$
admits a permutation matching. -/
theorem hasPermutationMatching_iff_forall_hasPermutationMatching_principalFactorHQuot
    {S : Type*} [Semigroup S] [Finite S] :
    HasPermutationMatching S ↔
      ∀ x : S, HasPermutationMatching (PrincipalFactorHQuot isStable_of_finite x) :=
  hasPermutationMatching_iff_forall_greenDClass.trans
    (forall_congr' fun x ↦
      hasPermutationMatchingOn_greenDClass_iff_hasPermutationMatching_principalFactorHQuot
        isStable_of_finite x)

/-- **Corollary (balanced-weighting criterion for finite semigroups via principal factors)**: a
finite semigroup admits a permutation matching if and only if `dClassIdemRel x` admits a balanced
weighting for every $x \in S$. -/
theorem hasPermutationMatching_iff_forall_hasBalancedWeighting_principalFactorHQuot
    {S : Type*} [Semigroup S] [Finite S]
    [∀ x : S, Fintype (Quotient (greenRDSetoid x))]
    [∀ x : S, Fintype (Quotient (greenLDSetoid x))] :
    HasPermutationMatching S ↔ ∀ x : S, Relation.HasBalancedWeighting (dClassIdemRel x) :=
  hasPermutationMatching_iff_forall_hasPermutationMatching_principalFactorHQuot.trans
    (forall_congr' fun x ↦
      hasPermutationMatching_principalFactorHQuot_iff_hasBalancedWeighting isStable_of_finite x)

theorem hasPermutationMatching_iff_forall_hasBalancedWeighting_of_finite
    {S : Type*} [Semigroup S] [Finite S] :
    HasPermutationMatching S ↔
      ∀ x : S, @Relation.HasBalancedWeighting _ _
        (Fintype.ofFinite (Quotient (greenRDSetoid x)))
        (Fintype.ofFinite (Quotient (greenLDSetoid x)))
        (dClassIdemRel x) :=
  hasPermutationMatching_iff_forall_hasPermutationMatching_principalFactorHQuot.trans
    (forall_congr' fun x ↦ by
      let _ := Fintype.ofFinite (Quotient (greenRDSetoid x))
      let _ := Fintype.ofFinite (Quotient (greenLDSetoid x))
      exact hasPermutationMatching_principalFactorHQuot_iff_hasBalancedWeighting
        isStable_of_finite x)

end PrincipalFactor

/-! ### 5. `[Nontrivial]` Positive and Negative Benchmark Witnesses -/

section NontrivialWitnesses

theorem exPassRel_rows_nonempty : ∀ i : Fin 2, ∃ j : Fin 3, Relation.exPassRel i j := by
  intro i; fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

theorem exPassRel_cols_nonempty : ∀ j : Fin 3, ∃ i : Fin 2, Relation.exPassRel i j := by
  intro j; fin_cases j <;> [exact ⟨0, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- Positive `[Nontrivial]` witness: `ZeroRectangularBand Relation.exPassRel` is a $7$-element
nontrivial $0$-rectangular band. -/
theorem isZeroRectangularBand_zeroRectangularBand_exPassRel :
    Nontrivial (ZeroRectangularBand Relation.exPassRel) ∧
      Fintype.card (ZeroRectangularBand Relation.exPassRel) = 7 ∧
      IsZeroRectangularBand (ZeroRectangularBand Relation.exPassRel) :=
  ⟨inferInstance, by rw [ZeroRectangularBand.card_eq]; decide,
    ZeroRectangularBand.isZeroRectangularBand exPassRel_rows_nonempty exPassRel_cols_nonempty⟩

/-- Positive `[Nontrivial]` witness: `ZeroRectangularBand Relation.exPassRel` admits a permutation
matching. -/
theorem hasPermutationMatching_zeroRectangularBand_exPassRel :
    HasPermutationMatching (ZeroRectangularBand Relation.exPassRel) :=
  ZeroRectangularBand.hasPermutationMatching_iff_hasBalancedWeighting.mpr
    ⟨3, 2, Relation.exPassWeight, Relation.isBalancedWeighting_exPassRel⟩

/-- Negative `[Nontrivial]` witness: `ZeroRectangularBand Relation.exFailRel` is a $7$-element
nontrivial $0$-rectangular band. -/
theorem isZeroRectangularBand_zeroRectangularBand_exFailRel :
    Nontrivial (ZeroRectangularBand Relation.exFailRel) ∧
      Fintype.card (ZeroRectangularBand Relation.exFailRel) = 7 ∧
      IsZeroRectangularBand (ZeroRectangularBand Relation.exFailRel) :=
  ⟨inferInstance, by rw [ZeroRectangularBand.card_eq]; decide,
    ZeroRectangularBand.isZeroRectangularBand
      Relation.exFailRel_rows_nonempty Relation.exFailRel_cols_nonempty⟩

/-- Negative `[Nontrivial]` witness: `ZeroRectangularBand Relation.exFailRel` admits no permutation
matching. -/
theorem not_hasPermutationMatching_zeroRectangularBand_exFailRel :
    ¬ HasPermutationMatching (ZeroRectangularBand Relation.exFailRel) := fun h ↦
  Relation.not_hasBalancedWeighting_exFailRel
    (ZeroRectangularBand.hasPermutationMatching_iff_hasBalancedWeighting.mp h)

/-- Negative `[Nontrivial]` witness: the unique nonzero $\mathcal{D}$-class of
`ZeroRectangularBand Relation.exFailRel` admits no permutation matching. -/
theorem not_hasPermutationMatchingOn_zeroRectangularBand_exFailRel
    {x : ZeroRectangularBand Relation.exFailRel} (hx : x ≠ 0) :
    ¬ HasPermutationMatchingOn (greenDClass x) := fun h ↦ by
  apply not_hasPermutationMatching_zeroRectangularBand_exFailRel
  rw [hasPermutationMatching_iff_forall_greenDClass]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hD0 : greenDClass (0 : ZeroRectangularBand Relation.exFailRel) = {0} := Set.ext fun z ↦
      ⟨fun ⟨c, hzc, hc0⟩ ↦ by
          have hc0' := eq_zero_of_greenRLE_zero hc0.1
          rw [hc0'] at hzc; exact eq_zero_of_greenLLE_zero hzc.1,
        fun hz ↦ hz ▸ GreenD.refl 0⟩
    rw [hD0]
    refine ⟨Equiv.refl _, fun z ↦ ?_⟩
    exact (Set.mem_singleton_iff.mp z.property).symm ▸ isSemigroupInverse_zero_iff.mpr rfl
  · have hB := isZeroRectangularBand_zeroRectangularBand_exFailRel.2.2
    rw [hB.greenDClass_eq_ne_zero hy, ← hB.greenDClass_eq_ne_zero hx]
    exact h

end NontrivialWitnesses

end Semigroup
