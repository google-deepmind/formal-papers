module

public import PaperLib.GroupTheory.Semigroup.Regular

/-!
# One-Sided Simplicity, Right Regular Congruences, and Rees Matrix Semigroups

One-sided ideals, left/right simple semigroups, right/left groups and Clifford–Preston's product
decomposition, right translations and the right regular congruence $\theta_S$, right colon
congruences $\varrho^*$, left equalizer simple semigroups and Nagy's quotient theorem, left/right
commutative and medial semigroups, bundled two-sided ideals and group-ideal retractions, Rees
matrix semigroups without zero, and `[Nontrivial]` separation witnesses.

## Main declarations

- `Semigroup.IsLeftIdealSet`, `Semigroup.IsRightIdealSet`, `Semigroup.IsLeftSimple`,
  `Semigroup.IsRightSimple`, `Semigroup.isSimple_iff_forall_exists_mul_mul`,
  `Semigroup.IsRightGroup`, `Semigroup.IsLeftGroup`,
  `Semigroup.isRightGroup_iff_exists_mulEquiv_prod`.
- `Semigroup.RightTranslation`, `Semigroup.innerRightTranslation`, `Semigroup.rightRegHom`,
  `Semigroup.rightRegCon`, `Semigroup.IsLeftReductive.quotientRightRegConMulEquiv`,
  `Con.rightColon`, `Semigroup.IsLeftEqualizerSimple`,
  `Semigroup.isLeftEqualizerSimple_iff_isLeftCancelMul_quotient`, `Semigroup.IsLeftCommutative`,
  `Semigroup.IsRightCommutative`, `Semigroup.IsMedial`.
- `Semigroup.TwoSidedIdeal`, `Semigroup.IsRetractHom`, `Semigroup.IsRetractIdeal`,
  `Semigroup.groupIdealIdentity`, `Semigroup.groupIdealRetractHom`,
  `Semigroup.quotientRightColonGroupIdealMulEquiv`.
- `Semigroup.ReesMatrix`, `Semigroup.ReesColMatrix`,
  `Semigroup.ReesColMatrix.mulEquivReesMatrixUnit`, `Semigroup.ReesColMatrix.isRightSimple_iff`,
  `Semigroup.ReesColMatrix.isSimple_iff`, `Semigroup.ReesColMatrix.instIsLeftCancelMul`,
  `Semigroup.ReesColMatrix.isRightGroup_of`, `Semigroup.ReesColMatrix.isLeftEqualizerSimple`,
  `Semigroup.ReesColMatrix.isLeftReductive_of_surjective`,
  `Semigroup.ReesColMatrix.isLeftReductive_base_of`.

## References

* Csaba Tóth, *Right regular triples of semigroups*, arXiv:2211.06600 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

/-! ### 1. One-Sided Ideals, Simplicity, and Right/Left Groups -/

section OneSidedIdeals
variable {S : Type*} [Semigroup S]
/-- A subset $L \subseteq S$ is a *left ideal* if $s x \in L$ for all $s \in S$ and $x \in L$. -/
def IsLeftIdealSet (L : Set S) : Prop := ∀ s x, x ∈ L → s * x ∈ L

lemma isLeftIdealSet_def (L : Set S) : IsLeftIdealSet L = ∀ s x, x ∈ L → s * x ∈ L := rfl

@[simp, grind =] theorem isLeftIdealSet_iff {L : Set S} :
    IsLeftIdealSet L ↔ ∀ s x, x ∈ L → s * x ∈ L := Iff.rfl

/-- A subset $R \subseteq S$ is a *right ideal* if $x s \in R$ for all $x \in R$ and $s \in S$. -/
def IsRightIdealSet (R : Set S) : Prop := ∀ x s, x ∈ R → x * s ∈ R

lemma isRightIdealSet_def (R : Set S) : IsRightIdealSet R = ∀ x s, x ∈ R → x * s ∈ R := rfl

@[simp, grind =] theorem isRightIdealSet_iff {R : Set S} :
    IsRightIdealSet R ↔ ∀ x s, x ∈ R → x * s ∈ R := Iff.rfl

/-- A subset $I \subseteq S$ is a two-sided ideal iff it is both a left ideal and a right ideal. -/
theorem isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet {I : Set S} :
    IsTwoSidedIdeal I ↔ IsLeftIdealSet I ∧ IsRightIdealSet I := isTwoSidedIdeal_iff

private lemma isLeftIdealSet_leftPrincipalIdeal (a : S) : IsLeftIdealSet (leftPrincipalIdeal a) :=
  fun s x hx ↦ mem_leftPrincipalIdeal_iff.mpr
    ((greenLLE_mul_left s x).trans (mem_leftPrincipalIdeal_iff.mp hx))

private lemma leftPrincipalIdeal_subset_of_mem {L : Set S} (hL : IsLeftIdealSet L) {a : S}
    (ha : a ∈ L) : leftPrincipalIdeal a ⊆ L := fun _ hb ↦ by
  rcases greenLLE_iff.mp (mem_leftPrincipalIdeal_iff.mp hb) with ⟨u, hu⟩
  cases u with
  | one => rw [one_mul, WithOne.coe_inj] at hu; exact hu ▸ ha
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu ▸ hL s a ha

private lemma isRightIdealSet_rightPrincipalIdeal (a : S) :
    IsRightIdealSet (rightPrincipalIdeal a) :=
  fun x s hx ↦ mem_rightPrincipalIdeal_iff.mpr
    ((greenRLE_mul_right x s).trans (mem_rightPrincipalIdeal_iff.mp hx))

private lemma rightPrincipalIdeal_subset_of_mem {R : Set S} (hR : IsRightIdealSet R) {a : S}
    (ha : a ∈ R) : rightPrincipalIdeal a ⊆ R := fun _ hb ↦ by
  rcases greenRLE_iff.mp (mem_rightPrincipalIdeal_iff.mp hb) with ⟨u, hu⟩
  cases u with
  | one => rw [mul_one, WithOne.coe_inj] at hu; exact hu ▸ ha
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu ▸ hR a s ha
end OneSidedIdeals

section OneSidedSimplicityDefs
/-- A semigroup $S$ is *left simple* if Green's $\mathcal{L}$-relation is universal on $S$. -/
def IsLeftSimple (S : Type*) [Semigroup S] : Prop := ∀ a b : S, GreenL a b

lemma isLeftSimple_def (S : Type*) [Semigroup S] : IsLeftSimple S = ∀ a b : S, GreenL a b := rfl

@[simp, grind =] theorem isLeftSimple_iff {S : Type*} [Semigroup S] :
    IsLeftSimple S ↔ ∀ a b : S, GreenL a b := Iff.rfl

/-- A semigroup $S$ is *right simple* if Green's $\mathcal{R}$-relation is universal on $S$. -/
def IsRightSimple (S : Type*) [Semigroup S] : Prop := ∀ a b : S, GreenR a b

lemma isRightSimple_def (S : Type*) [Semigroup S] : IsRightSimple S = ∀ a b : S, GreenR a b := rfl

@[simp, grind =] theorem isRightSimple_iff {S : Type*} [Semigroup S] :
    IsRightSimple S ↔ ∀ a b : S, GreenR a b := Iff.rfl

/-- A semigroup $S$ is a *right group* if it is right simple and left cancellative. -/
def IsRightGroup (S : Type*) [Semigroup S] : Prop := IsRightSimple S ∧ IsLeftCancelMul S

lemma isRightGroup_def (S : Type*) [Semigroup S] :
    IsRightGroup S = (IsRightSimple S ∧ IsLeftCancelMul S) := rfl

@[simp, grind =] theorem isRightGroup_iff {S : Type*} [Semigroup S] :
    IsRightGroup S ↔ IsRightSimple S ∧ IsLeftCancelMul S := Iff.rfl

/-- A semigroup $S$ is a *left group* if it is left simple and right cancellative. -/
def IsLeftGroup (S : Type*) [Semigroup S] : Prop := IsLeftSimple S ∧ IsRightCancelMul S

lemma isLeftGroup_def (S : Type*) [Semigroup S] :
    IsLeftGroup S = (IsLeftSimple S ∧ IsRightCancelMul S) := rfl

@[simp, grind =] theorem isLeftGroup_iff {S : Type*} [Semigroup S] :
    IsLeftGroup S ↔ IsLeftSimple S ∧ IsRightCancelMul S := Iff.rfl
end OneSidedSimplicityDefs

section OneSidedSimplicityLemmas
variable {S : Type*} [Semigroup S]
/-- A semigroup $S$ is left simple iff $S a = S$ ($\forall a, b \in S,\, \exists x,\, x a = b$). -/
theorem isLeftSimple_iff_forall_exists_mul : IsLeftSimple S ↔ ∀ a b : S, ∃ x : S, x * a = b := by
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · rcases greenLLE_iff.mp (greenL_iff.mp (h b (a * a))).1 with ⟨u, hu⟩
    cases u with
    | one => rw [one_mul, WithOne.coe_inj] at hu; exact ⟨a, hu⟩
    | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj, ← mul_assoc] at hu; exact ⟨s * a, hu⟩
  · obtain ⟨x, hx⟩ := h b a; obtain ⟨y, hy⟩ := h a b
    exact greenL_iff.mpr
      ⟨greenLLE_iff.mpr ⟨x, (WithOne.coe_mul x b).symm.trans (congrArg WithOne.coe hx)⟩,
       greenLLE_iff.mpr ⟨y, (WithOne.coe_mul y a).symm.trans (congrArg WithOne.coe hy)⟩⟩

/-- A semigroup $S$ is right simple iff $a S = S$ ($\forall a, b \in S,\, \exists x,\, a x = b$). -/
theorem isRightSimple_iff_forall_exists_mul : IsRightSimple S ↔ ∀ a b : S, ∃ x : S, a * x = b := by
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · rcases greenRLE_iff.mp (greenR_iff.mp (h b (a * a))).1 with ⟨u, hu⟩
    cases u with
    | one => rw [mul_one, WithOne.coe_inj] at hu; exact ⟨a, hu⟩
    | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj, mul_assoc] at hu; exact ⟨a * s, hu⟩
  · obtain ⟨x, hx⟩ := h b a; obtain ⟨y, hy⟩ := h a b
    exact greenR_iff.mpr
      ⟨greenRLE_iff.mpr ⟨x, (WithOne.coe_mul b x).symm.trans (congrArg WithOne.coe hx)⟩,
       greenRLE_iff.mpr ⟨y, (WithOne.coe_mul a y).symm.trans (congrArg WithOne.coe hy)⟩⟩

/-- Clifford–Preston characterization: a semigroup $S$ (possibly empty) is simple iff
$\forall a, b \in S,\, \exists x, y \in S,\, x a y = b$. -/
theorem isSimple_iff_forall_exists_mul_mul : IsSimple S ↔ ∀ a b : S, ∃ x y : S, x * a * y = b := by
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · rcases greenJLE_iff.mp (greenJ_iff.mp (isSimple_iff.mp h b (a * a * a))).1 with ⟨u, v, huv⟩
    cases u <;> cases v <;>
      simp only [one_mul, mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv
    · exact ⟨a, a, huv⟩
    · exact ⟨a, a * _, by simpa only [mul_assoc] using huv⟩
    · exact ⟨_ * a, a, by simpa only [mul_assoc] using huv⟩
    · exact ⟨_ * a, a * _, by simpa only [mul_assoc] using huv⟩
  · obtain ⟨x, y, hxy⟩ := h b a; obtain ⟨x', y', hxy'⟩ := h a b
    exact greenJ_iff.mpr
      ⟨greenJLE_iff.mpr ⟨x, y, by rw [← WithOne.coe_mul, ← WithOne.coe_mul, hxy]⟩,
       greenJLE_iff.mpr ⟨x', y', by rw [← WithOne.coe_mul, ← WithOne.coe_mul, hxy']⟩⟩

/-- A semigroup $S$ is left simple iff every nonempty left ideal of $S$ equals `Set.univ`. -/
theorem isLeftSimple_iff_forall_isLeftIdealSet_eq_univ :
    IsLeftSimple S ↔ ∀ L : Set S, IsLeftIdealSet L → L.Nonempty → L = Set.univ := by
  refine ⟨fun h L hL ⟨a, ha⟩ ↦ Set.eq_univ_iff_forall.mpr fun b ↦
      leftPrincipalIdeal_subset_of_mem hL ha
        (mem_leftPrincipalIdeal_iff.mpr (greenL_iff.mp (h b a)).1),
    fun h a b ↦ ?_⟩
  have hLa :=
    h _ (isLeftIdealSet_leftPrincipalIdeal a) ⟨a, mem_leftPrincipalIdeal_iff.mpr (.refl a)⟩
  have hLb :=
    h _ (isLeftIdealSet_leftPrincipalIdeal b) ⟨b, mem_leftPrincipalIdeal_iff.mpr (.refl b)⟩
  exact greenL_iff.mpr
    ⟨mem_leftPrincipalIdeal_iff.mp (hLb ▸ trivial), mem_leftPrincipalIdeal_iff.mp (hLa ▸ trivial)⟩

/-- A semigroup $S$ is right simple iff every nonempty right ideal of $S$ equals `Set.univ`. -/
theorem isRightSimple_iff_forall_isRightIdealSet_eq_univ :
    IsRightSimple S ↔ ∀ R : Set S, IsRightIdealSet R → R.Nonempty → R = Set.univ := by
  refine ⟨fun h R hR ⟨a, ha⟩ ↦ Set.eq_univ_iff_forall.mpr fun b ↦
      rightPrincipalIdeal_subset_of_mem hR ha
        (mem_rightPrincipalIdeal_iff.mpr (greenR_iff.mp (h b a)).1),
    fun h a b ↦ ?_⟩
  have hRa :=
    h _ (isRightIdealSet_rightPrincipalIdeal a) ⟨a, mem_rightPrincipalIdeal_iff.mpr (.refl a)⟩
  have hRb :=
    h _ (isRightIdealSet_rightPrincipalIdeal b) ⟨b, mem_rightPrincipalIdeal_iff.mpr (.refl b)⟩
  exact greenR_iff.mpr
    ⟨mem_rightPrincipalIdeal_iff.mp (hRb ▸ trivial), mem_rightPrincipalIdeal_iff.mp (hRa ▸ trivial)⟩

/-- Every left simple semigroup is simple. -/
theorem IsLeftSimple.isSimple (hS : IsLeftSimple S) : IsSimple S :=
  isSimple_iff.mpr fun a b ↦ (hS a b).greenD.greenJ

/-- Every right simple semigroup is simple. -/
theorem IsRightSimple.isSimple (hS : IsRightSimple S) : IsSimple S :=
  isSimple_iff.mpr fun a b ↦ (hS a b).greenD.greenJ

/-- Left simplicity pushes forward along surjective multiplicative homomorphisms. -/
theorem IsLeftSimple.of_surjective {T : Type*} [Semigroup T] (hS : IsLeftSimple S)
    (f : S →ₙ* T) (hf : Function.Surjective f) : IsLeftSimple T := fun x y ↦ by
  obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; exact (hS a b).map f

/-- Right simplicity pushes forward along surjective multiplicative homomorphisms. -/
theorem IsRightSimple.of_surjective {T : Type*} [Semigroup T] (hS : IsRightSimple S)
    (f : S →ₙ* T) (hf : Function.Surjective f) : IsRightSimple T := fun x y ↦ by
  obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; exact (hS a b).map f

/-- Two-sided simplicity pushes forward along surjective multiplicative homomorphisms. -/
theorem IsSimple.of_surjective {T : Type*} [Semigroup T] (hS : IsSimple S)
    (f : S →ₙ* T) (hf : Function.Surjective f) : IsSimple T :=
  isSimple_iff.mpr fun x y ↦ by
    obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; exact (isSimple_iff.mp hS a b).map f

/-- Passing to `MulOpposite` swaps `IsLeftSimple` and `IsRightSimple`. -/
theorem isLeftSimple_op_iff_isRightSimple : IsLeftSimple Sᵐᵒᵖ ↔ IsRightSimple S :=
  ⟨fun h a b ↦ greenL_op_iff_greenR.mp (h (MulOpposite.op a) (MulOpposite.op b)),
   fun h a b ↦ greenL_op_iff_greenR.mpr (h a.unop b.unop)⟩

/-- Passing to `MulOpposite` swaps `IsRightSimple` and `IsLeftSimple`. -/
theorem isRightSimple_op_iff_isLeftSimple : IsRightSimple Sᵐᵒᵖ ↔ IsLeftSimple S :=
  ⟨fun h a b ↦ greenR_op_iff_greenL.mp (h (MulOpposite.op a) (MulOpposite.op b)),
   fun h a b ↦ greenR_op_iff_greenL.mpr (h a.unop b.unop)⟩

/-- Every right group is right simple. -/
theorem IsRightGroup.isRightSimple (hS : IsRightGroup S) : IsRightSimple S := hS.1

/-- Every right group is left cancellative. -/
theorem IsRightGroup.isLeftCancelMul (hS : IsRightGroup S) : IsLeftCancelMul S := hS.2

/-- Every left group is left simple. -/
theorem IsLeftGroup.isLeftSimple (hS : IsLeftGroup S) : IsLeftSimple S := hS.1

/-- Every left group is right cancellative. -/
theorem IsLeftGroup.isRightCancelMul (hS : IsLeftGroup S) : IsRightCancelMul S := hS.2

/-- Every right-zero semigroup is a right group. -/
theorem IsRightZeroSemigroup.isRightGroup (hS : IsRightZeroSemigroup S) : IsRightGroup S :=
  ⟨isRightSimple_iff_forall_exists_mul.mpr fun a b ↦ ⟨b, isRightZeroSemigroup_iff.mp hS a b⟩,
   { mul_left_cancel := fun x y z h ↦ by
       dsimp only at h
       rwa [isRightZeroSemigroup_iff.mp hS x y, isRightZeroSemigroup_iff.mp hS x z] at h }⟩

/-- Every left-zero semigroup is a left group. -/
theorem IsLeftZeroSemigroup.isLeftGroup (hS : IsLeftZeroSemigroup S) : IsLeftGroup S :=
  ⟨isLeftSimple_iff_forall_exists_mul.mpr fun a b ↦ ⟨b, isLeftZeroSemigroup_iff.mp hS b a⟩,
   { mul_right_cancel := fun y x z h ↦ by
       dsimp only at h
       rwa [isLeftZeroSemigroup_iff.mp hS x y, isLeftZeroSemigroup_iff.mp hS z y] at h }⟩

/-- Binary direct products of right groups are right groups. -/
theorem IsRightGroup.prod {T : Type*} [Semigroup T] (hS : IsRightGroup S) (hT : IsRightGroup T) :
    IsRightGroup (S × T) := by
  have := hS.2; have := hT.2
  refine ⟨isRightSimple_iff_forall_exists_mul.mpr fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ ?_, inferInstance⟩
  obtain ⟨x₁, hx₁⟩ := isRightSimple_iff_forall_exists_mul.mp hS.1 a₁ b₁
  obtain ⟨x₂, hx₂⟩ := isRightSimple_iff_forall_exists_mul.mp hT.1 a₂ b₂
  exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

/-- Binary direct products of left groups are left groups. -/
theorem IsLeftGroup.prod {T : Type*} [Semigroup T] (hS : IsLeftGroup S) (hT : IsLeftGroup T) :
    IsLeftGroup (S × T) := by
  have := hS.2; have := hT.2
  refine ⟨isLeftSimple_iff_forall_exists_mul.mpr fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ ?_, inferInstance⟩
  obtain ⟨x₁, hx₁⟩ := isLeftSimple_iff_forall_exists_mul.mp hS.1 a₁ b₁
  obtain ⟨x₂, hx₂⟩ := isLeftSimple_iff_forall_exists_mul.mp hT.1 a₂ b₂
  exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩
end OneSidedSimplicityLemmas

section GroupRightLeftGroups
variable (G : Type*) [Group G]
/-- Every group $G$ is a right group. -/
theorem Group.isRightGroup : IsRightGroup G := ⟨fun a b ↦ (Group.greenH a b).greenR, inferInstance⟩

/-- Every group $G$ is a left group. -/
theorem Group.isLeftGroup : IsLeftGroup G := ⟨fun a b ↦ (Group.greenH a b).greenL, inferInstance⟩
end GroupRightLeftGroups

end Semigroup

namespace MulEquiv
section SimplicityAndRightGroupEquiv
open Semigroup
variable {S T : Type*} [Semigroup S] [Semigroup T]
/-- Multiplicative equivalences preserve and reflect `Semigroup.IsLeftSimple`. -/
theorem isLeftSimple_iff (e : S ≃* T) : IsLeftSimple S ↔ IsLeftSimple T :=
  ⟨fun h ↦ h.of_surjective e.toMulHom e.surjective,
   fun h ↦ h.of_surjective e.symm.toMulHom e.symm.surjective⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsRightSimple`. -/
theorem isRightSimple_iff (e : S ≃* T) : IsRightSimple S ↔ IsRightSimple T :=
  ⟨fun h ↦ h.of_surjective e.toMulHom e.surjective,
   fun h ↦ h.of_surjective e.symm.toMulHom e.symm.surjective⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsRightGroup`. -/
theorem isRightGroup_iff (e : S ≃* T) : IsRightGroup S ↔ IsRightGroup T :=
  ⟨fun ⟨hR, hC⟩ ↦
      have := hC; ⟨e.isRightSimple_iff.mp hR, e.symm.injective.isLeftCancelMul e.symm (map_mul _)⟩,
   fun ⟨hR, hC⟩ ↦
      have := hC; ⟨e.isRightSimple_iff.mpr hR, e.injective.isLeftCancelMul e (map_mul _)⟩⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsLeftGroup`. -/
theorem isLeftGroup_iff (e : S ≃* T) : IsLeftGroup S ↔ IsLeftGroup T :=
  ⟨fun ⟨hL, hC⟩ ↦
      have := hC
      ⟨e.isLeftSimple_iff.mp hL, e.symm.injective.isRightCancelMul e.symm (map_mul _)⟩,
   fun ⟨hL, hC⟩ ↦
      have := hC; ⟨e.isLeftSimple_iff.mpr hL, e.injective.isRightCancelMul e (map_mul _)⟩⟩
end SimplicityAndRightGroupEquiv
end MulEquiv

namespace Semigroup

section CliffordPrestonRightGroup
/-- Clifford–Preston decomposition of right groups: a nonempty semigroup $S$ is a right group iff
$S \simeq^* G \times Z$ for a group $G$ and a nonempty right-zero semigroup $Z$ in `Type u`. -/
theorem isRightGroup_iff_exists_mulEquiv_prod.{u} {S : Type u} [Semigroup S] [Nonempty S] :
    IsRightGroup S ↔ ∃ (G Z : Type u) (_ : Group G) (_ : Semigroup Z) (_ : Nonempty Z),
      IsRightZeroSemigroup Z ∧ Nonempty (S ≃* G × Z) := by
  refine ⟨fun ⟨hR, hC⟩ ↦ ?_, fun ⟨G, Z, _, _, _, hZ, ⟨e⟩⟩ ↦
    e.isRightGroup_iff.mpr ((Group.isRightGroup G).prod hZ.isRightGroup)⟩
  classical
  have := hC
  have hIdL : ∀ {e : S}, IsIdempotentElem e → ∀ x : S, e * x = x := fun {e} he x ↦
    mul_left_cancel (a := e) (by rw [← mul_assoc, he.eq])
  have hEx : ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ a * e = a := fun a ↦ by
    obtain ⟨e, hae⟩ := isRightSimple_iff_forall_exists_mul.mp hR a a
    exact ⟨e, mul_left_cancel (a := a) ((mul_assoc a e e).symm.trans (congrArg (· * e) hae)), hae⟩
  obtain ⟨a₀⟩ := ‹Nonempty S›; obtain ⟨e₀, he₀, -⟩ := hEx a₀
  let Z : Type u := {e : S // IsIdempotentElem e}
  let semZ : Semigroup Z := { mul := fun _ f ↦ f, mul_assoc := fun _ _ _ ↦ rfl }
  let G : Type u := {g : S // g * e₀ = g}
  have hInv : ∀ g : G, ∃ h : G, g.val * h.val = e₀ ∧ h.val * g.val = e₀ := fun g ↦ by
    obtain ⟨u, hu⟩ := isRightSimple_iff_forall_exists_mul.mp hR g.val e₀
    let h : G := ⟨u * e₀, by rw [mul_assoc, he₀.eq]⟩
    have hgh : g.val * h.val = e₀ := by change g.val * (u * e₀) = e₀; rw [← mul_assoc, hu, he₀.eq]
    exact ⟨h, hgh, mul_left_cancel (a :=
        g.val) (by rw [← mul_assoc, hgh, hIdL he₀ g.val, g.property])⟩
  let grpG : Group G :=
    { mul := fun g h ↦ ⟨g.val * h.val, by rw [mul_assoc, h.property]⟩
      mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.val b.val c.val)
      one := ⟨e₀, he₀.eq⟩
      one_mul := fun g ↦ Subtype.ext (hIdL he₀ g.val)
      mul_one := fun g ↦ Subtype.ext g.property
      inv := fun g ↦ (hInv g).choose
      inv_mul_cancel := fun g ↦ Subtype.ext (hInv g).choose_spec.2 }
  have hhs : ∀ s : S,
      IsIdempotentElem (((hInv ⟨s * e₀, by rw [mul_assoc, he₀.eq]⟩).choose).val * s) := fun s ↦ by
    obtain ⟨e, he, hse⟩ := hEx s
    let g : G := ⟨s * e₀, by rw [mul_assoc, he₀.eq]⟩
    have hge : g.val * e = s := by change (s * e₀) * e = s; rw [mul_assoc, hIdL he₀ e, hse]
    have hhe : (hInv g).choose.val * s = e := by
      rw [← hge, ← mul_assoc, (hInv g).choose_spec.2, hIdL he₀ e]
    exact hhe ▸ he
  let isoRev : @MulEquiv (G × Z) S (@Prod.instMul G Z grpG.toMul semZ.toMul) _ :=
    { toFun := fun p ↦ p.1.val * p.2.val
      invFun := fun s ↦
        (⟨s * e₀, by rw [mul_assoc, he₀.eq]⟩,
         ⟨((hInv ⟨s * e₀, by rw [mul_assoc, he₀.eq]⟩).choose).val * s, hhs s⟩)
      left_inv := fun ⟨g, e⟩ ↦ by
        have hge₀ : (g.val * e.val) * e₀ = g.val := by
            rw [mul_assoc, hIdL e.property e₀, g.property]
        have hgEq : (⟨(g.val * e.val) * e₀, by rw [mul_assoc, he₀.eq]⟩ : G) = g := Subtype.ext hge₀
        refine Prod.ext hgEq (Subtype.ext ?_)
        change (hInv ⟨(g.val * e.val) * e₀, _⟩).choose.val * (g.val * e.val) = e.val
        rw [hgEq, ← mul_assoc, (hInv g).choose_spec.2, hIdL he₀ e.val]
      right_inv := fun s ↦ by
        let g : G := ⟨s * e₀, by rw [mul_assoc, he₀.eq]⟩
        change g.val * ((hInv g).choose.val * s) = s
        rw [← mul_assoc, (hInv g).choose_spec.1, hIdL he₀ s]
      map_mul' := fun p₁ p₂ ↦ by
        change (p₁.1.val * p₂.1.val) * p₂.2.val = (p₁.1.val * p₁.2.val) * (p₂.1.val * p₂.2.val)
        rw [mul_assoc p₁.1.val p₁.2.val, hIdL p₁.2.property, mul_assoc] }
  exact ⟨G, Z, grpG, semZ, ⟨⟨e₀, he₀⟩⟩, @isRightZeroSemigroup_iff Z semZ |>.mpr fun _ _ ↦ rfl,
    ⟨@MulEquiv.symm (G × Z) S (@Prod.instMul G Z grpG.toMul semZ.toMul) _ isoRev⟩⟩
end CliffordPrestonRightGroup

/-! ### 2. Right Translations, $\theta_S$, Colon Congruences, Equalizer Simplicity, and Mediality -/

/-- A *right translation* of a magma $S$ is a self-map $\rho : S \to S$ satisfying
$\rho(x y) = x \rho(y)$ for all $x, y \in S$. -/
structure RightTranslation (S : Type*) [Mul S] where
  /-- The underlying function $S \to S$. -/
  toFun : S → S
  /-- Left-multiplication compatibility $\rho(x y) = x \rho(y)$. -/
  map_mul_left' : ∀ x y : S, toFun (x * y) = x * toFun y

namespace RightTranslation
section Magma
variable {S : Type*} [Mul S]
/-- `FunLike` instance on `Semigroup.RightTranslation S`. -/
instance instFunLike : FunLike (RightTranslation S) S S where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `Semigroup.RightTranslation`. -/
@[ext] theorem ext {ρ₁ ρ₂ : RightTranslation S} (h : ∀ x : S, ρ₁ x = ρ₂ x) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

@[simp, grind =] theorem coe_mk (f : S → S) (hf : ∀ x y : S, f (x * y) = x * f y) :
    ⇑(⟨f, hf⟩ : RightTranslation S) = f := rfl

@[simp, grind =] theorem map_mul_left (ρ : RightTranslation S) (x y : S) :
    ρ (x * y) = x * ρ y := ρ.map_mul_left' x y

/-- Monoid structure on `RightTranslation S` with $(\rho_1 \rho_2)(x) = \rho_2(\rho_1(x))$. -/
instance instMonoid : Monoid (RightTranslation S) where
  mul ρ₁ ρ₂ := ⟨fun x ↦ ρ₂ (ρ₁ x), fun x y ↦ by rw [ρ₁.map_mul_left, ρ₂.map_mul_left]⟩
  one := ⟨id, fun _ _ ↦ rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp, grind =] theorem mul_apply (ρ₁ ρ₂ : RightTranslation S) (x : S) :
    (ρ₁ * ρ₂) x = ρ₂ (ρ₁ x) := rfl

@[simp, grind =] theorem one_apply (x : S) : (1 : RightTranslation S) x = x := rfl
end Magma
end RightTranslation

section RightRegDefs
/-- The *inner right translation* $\rho_a : x \mapsto x a$ induced by $a \in S$. -/
def innerRightTranslation {S : Type*} [Semigroup S] (a : S) : RightTranslation S :=
  ⟨fun x ↦ x * a, fun x y ↦ mul_assoc x y a⟩

lemma innerRightTranslation_def {S : Type*} [Semigroup S] (a : S) :
    innerRightTranslation a = ⟨fun x ↦ x * a, fun x y ↦ mul_assoc x y a⟩ := rfl

@[simp, grind =] theorem innerRightTranslation_apply {S : Type*} [Semigroup S] (a x : S) :
    innerRightTranslation a x = x * a := rfl

/-- The *right regular representation* $\Phi_S : S \to_{\mathrm{n}*} \mathrm{RTrans}(S)$. -/
def rightRegHom (S : Type*) [Semigroup S] : S →ₙ* RightTranslation S :=
  ⟨innerRightTranslation, fun a b ↦ by ext x; exact (mul_assoc x a b).symm⟩

lemma rightRegHom_def (S : Type*) [Semigroup S] :
    rightRegHom S = ⟨innerRightTranslation, fun a b ↦ by ext x; exact (mul_assoc x a b).symm⟩ := rfl

@[simp, grind =] theorem rightRegHom_apply {S : Type*} [Semigroup S] (a : S) :
    rightRegHom S a = innerRightTranslation a := rfl

/-- The *right regular kernel congruence* $\theta_S = \ker(\Phi_S)$ on a semigroup $S$. -/
def rightRegCon (S : Type*) [Semigroup S] : Con S := Con.ker (rightRegHom S)

lemma rightRegCon_def (S : Type*) [Semigroup S] : rightRegCon S = Con.ker (rightRegHom S) := rfl

@[simp, grind =] theorem rightRegCon_iff {S : Type*} [Semigroup S] {a b : S} :
    rightRegCon S a b ↔ ∀ x : S, x * a = x * b := DFunLike.ext_iff
end RightRegDefs

section RightRegReductive
variable {S : Type*} [Semigroup S]
/-- A semigroup $S$ is left reductive iff its right regular congruence $\theta_S$ is `⊥`. -/
theorem isLeftReductive_iff_rightRegCon_eq_bot : IsLeftReductive S ↔ rightRegCon S = ⊥ :=
  ⟨fun hS ↦ Con.ext fun a b ↦
      ⟨fun hab ↦ isLeftReductive_iff.mp hS (rightRegCon_iff.mp hab),
       fun hab ↦ hab ▸ (rightRegCon S).refl a⟩,
   fun hbot ↦ isLeftReductive_iff.mpr fun _ _ hab ↦ by
     have h := rightRegCon_iff.mpr hab; rwa [hbot] at h⟩

/-- Canonical multiplicative equivalence $(S / \theta_S) \simeq^* S$ when $S$ is left reductive. -/
def IsLeftReductive.quotientRightRegConMulEquiv (hS : IsLeftReductive S) :
    (rightRegCon S).Quotient ≃* S where
  toFun q := Con.liftOn q id fun _ _ hab ↦ isLeftReductive_iff.mp hS (rightRegCon_iff.mp hab)
  invFun a := (rightRegCon S).toQuotient a
  left_inv q := Con.induction_on q fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun _ _ ↦ rfl

@[simp, grind =] theorem IsLeftReductive.quotientRightRegConMulEquiv_mk (hS : IsLeftReductive S)
    (a : S) : hS.quotientRightRegConMulEquiv ((rightRegCon S).toQuotient a) = a := rfl

@[simp, grind =] theorem IsLeftReductive.quotientRightRegConMulEquiv_symm_apply
    (hS : IsLeftReductive S) (a : S) :
    hS.quotientRightRegConMulEquiv.symm a = (rightRegCon S).toQuotient a := rfl

/-- Every nonempty left cancellative semigroup is left reductive. -/
theorem isLeftReductive_of_isLeftCancelMul [Nonempty S] [IsLeftCancelMul S] :
    IsLeftReductive S := by
  obtain ⟨x₀⟩ := ‹Nonempty S›; exact isLeftReductive_iff.mpr fun _ _ h ↦ mul_left_cancel (h x₀)
end RightRegReductive

end Semigroup

namespace Con
section RightColon
variable {S : Type*} [Semigroup S]
/-- The *right colon congruence* $\varrho^*$ of $\varrho \in \mathrm{Con}(S)$, relating $a, b$ iff
$\varrho(s a, s b)$ holds for all $s \in S$. -/
def rightColon (c : Con S) : Con S where
  r a b := ∀ s : S, c (s * a) (s * b)
  iseqv := ⟨fun _ _ ↦ c.refl _, fun h s ↦ c.symm (h s), fun h₁ h₂ s ↦ c.trans (h₁ s) (h₂ s)⟩
  mul' {a₁ b₁ a₂ _} h₁ h₂ s := by
    rw [← mul_assoc, ← mul_assoc]; exact c.trans (c.mul (h₁ s) (c.refl a₂)) (h₂ (s * b₁))

lemma rightColon_def (c : Con S) (a b : S) : c.rightColon a b = ∀ s : S, c (s * a) (s * b) := rfl

@[simp, grind =] theorem rightColon_iff {c : Con S} {a b : S} :
    c.rightColon a b ↔ ∀ s : S, c (s * a) (s * b) := Iff.rfl

/-- Every congruence is contained in its right colon congruence: $\varrho \le \varrho^*$. -/
theorem le_rightColon (c : Con S) : c ≤ c.rightColon := fun _ _ hab s ↦ c.mul (c.refl s) hab
end RightColon
end Con

namespace Semigroup

section EqualizerAndMedialDefs
/-- A semigroup $S$ is *left equalizer simple* if $x a = x b$ implies $\forall y,\, y a = y b$. -/
def IsLeftEqualizerSimple (S : Type*) [Semigroup S] : Prop :=
  ∀ ⦃a b x : S⦄, x * a = x * b → ∀ y : S, y * a = y * b

lemma isLeftEqualizerSimple_def (S : Type*) [Semigroup S] :
    IsLeftEqualizerSimple S = ∀ ⦃a b x : S⦄, x * a = x * b → ∀ y : S, y * a = y * b := rfl

@[simp, grind =] theorem isLeftEqualizerSimple_iff {S : Type*} [Semigroup S] :
    IsLeftEqualizerSimple S ↔ ∀ ⦃a b x : S⦄, x * a = x * b → ∀ y : S, y * a = y * b := Iff.rfl

/-- A semigroup $S$ is *left commutative* if $x y z = y x z$ for all $x, y, z \in S$. -/
def IsLeftCommutative (S : Type*) [Semigroup S] : Prop := ∀ x y z : S, x * y * z = y * x * z

lemma isLeftCommutative_def (S : Type*) [Semigroup S] :
    IsLeftCommutative S = ∀ x y z : S, x * y * z = y * x * z := rfl

@[simp, grind =] theorem isLeftCommutative_iff {S : Type*} [Semigroup S] :
    IsLeftCommutative S ↔ ∀ x y z : S, x * y * z = y * x * z := Iff.rfl

/-- A semigroup $S$ is *right commutative* if $x y z = x z y$ for all $x, y, z \in S$. -/
def IsRightCommutative (S : Type*) [Semigroup S] : Prop := ∀ x y z : S, x * y * z = x * z * y

lemma isRightCommutative_def (S : Type*) [Semigroup S] :
    IsRightCommutative S = ∀ x y z : S, x * y * z = x * z * y := rfl

@[simp, grind =] theorem isRightCommutative_iff {S : Type*} [Semigroup S] :
    IsRightCommutative S ↔ ∀ x y z : S, x * y * z = x * z * y := Iff.rfl

/-- A semigroup $S$ is *medial* if $a x y b = a y x b$ for all $a, x, y, b \in S$. -/
def IsMedial (S : Type*) [Semigroup S] : Prop := ∀ a x y b : S, a * x * y * b = a * y * x * b

lemma isMedial_def (S : Type*) [Semigroup S] :
    IsMedial S = ∀ a x y b : S, a * x * y * b = a * y * x * b := rfl

@[simp, grind =] theorem isMedial_iff {S : Type*} [Semigroup S] :
    IsMedial S ↔ ∀ a x y b : S, a * x * y * b = a * y * x * b := Iff.rfl

/-- Every commutative semigroup is left commutative. -/
theorem isLeftCommutative_of_commSemigroup {S : Type*} [CommSemigroup S] : IsLeftCommutative S :=
  fun x y z ↦ congrArg (· * z) (mul_comm x y)

/-- Every commutative semigroup is right commutative. -/
theorem isRightCommutative_of_commSemigroup {S : Type*} [CommSemigroup S] : IsRightCommutative S :=
  fun x y z ↦ by rw [mul_assoc, mul_comm y z, ← mul_assoc]
end EqualizerAndMedialDefs

section EqualizerAndMedialLemmas
variable {S : Type*} [Semigroup S]
@[simp high, grind =] theorem rightColon_rightRegCon_iff {a b : S} :
    (rightRegCon S).rightColon a b ↔ ∀ x s : S, x * s * a = x * s * b := by
  simp only [Con.rightColon_iff, rightRegCon_iff, mul_assoc]; exact forall_comm

/-- Every left cancellative semigroup is left equalizer simple. -/
theorem isLeftEqualizerSimple_of_isLeftCancelMul [IsLeftCancelMul S] : IsLeftEqualizerSimple S :=
  fun _ _ _ h y ↦ congrArg (y * ·) (mul_left_cancel h)

/-- Nagy's quotient characterization: a semigroup $S$ is left equalizer simple iff the quotient
semigroup $S / \theta_S$ by `Semigroup.rightRegCon S` is left cancellative. -/
theorem isLeftEqualizerSimple_iff_isLeftCancelMul_quotient :
    IsLeftEqualizerSimple S ↔ IsLeftCancelMul (rightRegCon S).Quotient := by
  refine ⟨fun hS ↦ { mul_left_cancel := fun q r₁ r₂ h ↦ ?_ }, fun hC a b x hxa y ↦ ?_⟩
  · revert h
    refine Con.induction_on q fun x ↦ Con.induction_on₂ r₁ r₂ fun a b hq ↦ ?_
    have hxx : (x * x) * a = (x * x) * b := by
      simpa only [mul_assoc] using rightRegCon_iff.mp ((rightRegCon S).eq.mp hq) x
    exact (rightRegCon S).eq.mpr (rightRegCon_iff.mpr (hS hxx))
  · have := hC
    have hq : ((x : (rightRegCon S).Quotient) * a) = (x : (rightRegCon S).Quotient) * b :=
      (rightRegCon S).eq.mpr (rightRegCon_iff.mpr fun u ↦ congrArg (u * ·) hxa)
    exact rightRegCon_iff.mp ((rightRegCon S).eq.mp (mul_left_cancel hq)) y

/-- Every left commutative semigroup is medial. -/
theorem IsLeftCommutative.isMedial (hS : IsLeftCommutative S) : IsMedial S := fun a x y b ↦
  calc a * x * y * b = y * (a * x) * b := hS (a * x) y b
    _ = (y * a) * (x * b) := by simp only [mul_assoc]
    _ = (a * y) * (x * b) := hS y a (x * b)
    _ = a * y * x * b := by simp only [mul_assoc]

/-- Every right commutative semigroup is medial. -/
theorem IsRightCommutative.isMedial (hS : IsRightCommutative S) : IsMedial S := fun a x y b ↦
  calc a * x * y * b = (a * x) * b * y := hS (a * x) y b
    _ = (a * b * x) * y := congrArg (· * y) (hS a x b)
    _ = (a * b) * y * x := hS (a * b) x y
    _ = (a * y * b) * x := congrArg (· * x) (hS a y b).symm
    _ = a * y * x * b := (hS (a * y) x b).symm

/-- Congruence quotients of left commutative semigroups are left commutative. -/
theorem IsLeftCommutative.quotient (hS : IsLeftCommutative S) (c : Con S) :
    IsLeftCommutative c.Quotient :=
  fun q₁ q₂ q₃ ↦ Con.induction_on q₁ fun x ↦ Con.induction_on₂ q₂ q₃ fun y z ↦
    congrArg c.toQuotient (hS x y z)

/-- Congruence quotients of right commutative semigroups are right commutative. -/
theorem IsRightCommutative.quotient (hS : IsRightCommutative S) (c : Con S) :
    IsRightCommutative c.Quotient :=
  fun q₁ q₂ q₃ ↦ Con.induction_on q₁ fun x ↦ Con.induction_on₂ q₂ q₃ fun y z ↦
    congrArg c.toQuotient (hS x y z)

/-- Congruence quotients of medial semigroups are medial. -/
theorem IsMedial.quotient (hS : IsMedial S) (c : Con S) : IsMedial c.Quotient :=
  fun q₁ q₂ q₃ q₄ ↦ Con.induction_on₂ q₁ q₂ fun a x ↦ Con.induction_on₂ q₃ q₄ fun y b ↦
    congrArg c.toQuotient (hS a x y b)

/-- Binary direct products of left commutative semigroups are left commutative. -/
theorem IsLeftCommutative.prod {T : Type*} [Semigroup T] (hS : IsLeftCommutative S)
    (hT : IsLeftCommutative T) : IsLeftCommutative (S × T) :=
  fun x y z ↦ Prod.ext (hS x.1 y.1 z.1) (hT x.2 y.2 z.2)

/-- Binary direct products of right commutative semigroups are right commutative. -/
theorem IsRightCommutative.prod {T : Type*} [Semigroup T] (hS : IsRightCommutative S)
    (hT : IsRightCommutative T) : IsRightCommutative (S × T) :=
  fun x y z ↦ Prod.ext (hS x.1 y.1 z.1) (hT x.2 y.2 z.2)

/-- Binary direct products of medial semigroups are medial. -/
theorem IsMedial.prod {T : Type*} [Semigroup T] (hS : IsMedial S) (hT : IsMedial T) :
    IsMedial (S × T) :=
  fun a x y b ↦ Prod.ext (hS a.1 x.1 y.1 b.1) (hT a.2 x.2 y.2 b.2)
end EqualizerAndMedialLemmas

end Semigroup

namespace MulEquiv
section EqualizerAndMedialEquiv
open Semigroup
variable {S T : Type*} [Semigroup S] [Semigroup T]
/-- Multiplicative equivalences preserve and reflect `Semigroup.IsLeftEqualizerSimple`. -/
theorem isLeftEqualizerSimple_iff (e : S ≃* T) :
    IsLeftEqualizerSimple S ↔ IsLeftEqualizerSimple T :=
  ⟨fun h _ _ _ hx y ↦ e.symm.injective (by
      simpa only [map_mul] using h (by simpa only [map_mul] using congrArg e.symm hx) (e.symm y)),
   fun h _ _ _ hx y ↦ e.injective (by
      simpa only [map_mul] using h (by simpa only [map_mul] using congrArg e hx) (e y))⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsLeftCommutative`. -/
theorem isLeftCommutative_iff (e : S ≃* T) : IsLeftCommutative S ↔ IsLeftCommutative T :=
  ⟨fun h x y z ↦
      e.symm.injective (by simpa only [map_mul] using h (e.symm x) (e.symm y) (e.symm z)),
   fun h x y z ↦ e.injective (by simpa only [map_mul] using h (e x) (e y) (e z))⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsRightCommutative`. -/
theorem isRightCommutative_iff (e : S ≃* T) : IsRightCommutative S ↔ IsRightCommutative T :=
  ⟨fun h x y z ↦
      e.symm.injective (by simpa only [map_mul] using h (e.symm x) (e.symm y) (e.symm z)),
   fun h x y z ↦ e.injective (by simpa only [map_mul] using h (e x) (e y) (e z))⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsMedial`. -/
theorem isMedial_iff (e : S ≃* T) : IsMedial S ↔ IsMedial T :=
  ⟨fun h a x y b ↦ e.symm.injective
      (by simpa only [map_mul] using h (e.symm a) (e.symm x) (e.symm y) (e.symm b)),
   fun h a x y b ↦ e.injective
      (by simpa only [map_mul] using h (e a) (e x) (e y) (e b))⟩
end EqualizerAndMedialEquiv
end MulEquiv

namespace Semigroup

/-! ### 3. Bundled Two-Sided Ideals and Retract Ideals -/

/-- A bundled *two-sided ideal* of a semigroup $S$: a subsemigroup closed under left and right
multiplication by arbitrary elements of $S$. -/
structure TwoSidedIdeal (S : Type*) [Semigroup S] extends Subsemigroup S where
  /-- Left ideal absorption: $x \in I \implies s x \in I$ for all $s \in S$. -/
  mul_left_mem' : ∀ (s : S) ⦃x : S⦄, x ∈ carrier → s * x ∈ carrier
  /-- Right ideal absorption: $x \in I \implies x s \in I$ for all $s \in S$. -/
  mul_right_mem' : ∀ ⦃x : S⦄ (s : S), x ∈ carrier → x * s ∈ carrier

namespace TwoSidedIdeal
variable {S : Type*} [Semigroup S]
/-- Constructs a bundled `Semigroup.TwoSidedIdeal S` from a set satisfying `IsTwoSidedIdeal`. -/
def ofSet (I : Set S) (hI : IsTwoSidedIdeal I) : TwoSidedIdeal S where
  carrier := I
  mul_mem' {a b} _ hb := (isTwoSidedIdeal_iff.mp hI).1 a b hb
  mul_left_mem' s {_} hx := (isTwoSidedIdeal_iff.mp hI).1 s _ hx
  mul_right_mem' {_} s hx := (isTwoSidedIdeal_iff.mp hI).2 _ s hx

/-- `SetLike` instance on `Semigroup.TwoSidedIdeal S`. -/
instance instSetLike : SetLike (TwoSidedIdeal S) S where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr; exact SetLike.coe_injective h

/-- Partial order on `Semigroup.TwoSidedIdeal S` by set inclusion. -/
instance instPartialOrder : PartialOrder (TwoSidedIdeal S) := .ofSetLike (TwoSidedIdeal S)

/-- `MulMemClass` instance on `TwoSidedIdeal S`, giving the induced `Semigroup I` instance. -/
instance instMulMemClass : MulMemClass (TwoSidedIdeal S) S where
  mul_mem {I _ _} ha hb := I.mul_mem' ha hb

/-- Extensionality for `Semigroup.TwoSidedIdeal`. -/
@[ext] theorem ext {I J : TwoSidedIdeal S} (h : ∀ x : S, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

theorem mem_carrier {I : TwoSidedIdeal S} {x : S} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toSubsemigroup {I : TwoSidedIdeal S} {x : S} :
    x ∈ I.toSubsemigroup ↔ x ∈ I := Iff.rfl

@[simp] theorem coe_toSubsemigroup (I : TwoSidedIdeal S) : (I.toSubsemigroup : Set S) = I := rfl

@[simp, norm_cast] theorem coe_ofSet (I : Set S) (hI : IsTwoSidedIdeal I) :
    (ofSet I hI : Set S) = I := rfl

@[simp, grind =] theorem mem_ofSet {I : Set S} (hI : IsTwoSidedIdeal I) {x : S} :
    x ∈ ofSet I hI ↔ x ∈ I := Iff.rfl

/-- Left ideal absorption for a bundled `TwoSidedIdeal`. -/
theorem mul_left_mem (I : TwoSidedIdeal S) (s : S) {x : S} (hx : x ∈ I) : s * x ∈ I :=
  I.mul_left_mem' s hx

/-- Right ideal absorption for a bundled `TwoSidedIdeal`. -/
theorem mul_right_mem (I : TwoSidedIdeal S) {x : S} (hx : x ∈ I) (s : S) : x * s ∈ I :=
  I.mul_right_mem' s hx

/-- The underlying set of a bundled `TwoSidedIdeal` satisfies `Semigroup.IsTwoSidedIdeal`. -/
theorem isTwoSidedIdeal (I : TwoSidedIdeal S) : IsTwoSidedIdeal (I : Set S) :=
  isTwoSidedIdeal_iff.mpr ⟨fun s _ hx ↦ I.mul_left_mem s hx, fun _ s hx ↦ I.mul_right_mem hx s⟩
end TwoSidedIdeal

section RetractAndGroupIdeals
variable {S : Type*} [Semigroup S]
/-- A homomorphism $\varphi : S \to_{\mathrm{n}*} I$ is a *retract homomorphism* if
$\varphi(x) = x$ for every $x \in I$. -/
def IsRetractHom (I : TwoSidedIdeal S) (φ : S →ₙ* I) : Prop := ∀ x : I, φ x = x

lemma isRetractHom_def (I : TwoSidedIdeal S) (φ : S →ₙ* I) :
    IsRetractHom I φ = ∀ x : I, φ x = x := rfl

@[simp, grind =] theorem isRetractHom_iff {I : TwoSidedIdeal S} {φ : S →ₙ* I} :
    IsRetractHom I φ ↔ ∀ x : I, φ x = x := Iff.rfl

/-- A bundled two-sided ideal $I \subseteq S$ is a *retract ideal* if it admits a retract
homomorphism $\varphi : S \to_{\mathrm{n}*} I$. -/
def IsRetractIdeal (I : TwoSidedIdeal S) : Prop := ∃ φ : S →ₙ* I, IsRetractHom I φ

lemma isRetractIdeal_def (I : TwoSidedIdeal S) :
    IsRetractIdeal I = ∃ φ : S →ₙ* I, IsRetractHom I φ := rfl

@[simp, grind =] theorem isRetractIdeal_iff {I : TwoSidedIdeal S} :
    IsRetractIdeal I ↔ ∃ φ : S →ₙ* I, IsRetractHom I φ := Iff.rfl

/-- Every retract homomorphism onto $I$ is surjective. -/
theorem IsRetractHom.surjective {I : TwoSidedIdeal S} {φ : S →ₙ* I} (hφ : IsRetractHom I φ) :
    Function.Surjective φ := fun x ↦ ⟨x, hφ x⟩

/-- Any retract homomorphism witnesses `Semigroup.IsRetractIdeal`. -/
theorem IsRetractHom.isRetractIdeal {I : TwoSidedIdeal S} {φ : S →ₙ* I} (hφ : IsRetractHom I φ) :
    IsRetractIdeal I := ⟨φ, hφ⟩

/-- Every bundled two-sided ideal $I$ whose carrier is a subgroup subset of $S$ possesses a unique
two-sided identity element $e \in I$. -/
theorem existsUnique_identity_of_isSubgroupSet_twoSidedIdeal (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) : ∃! e : I, ∀ x : I, e * x = x ∧ x * e = x := by
  obtain ⟨e₀, he₀, -, hid, -, -⟩ := isSubgroupSet_iff.mp hI
  exact ⟨⟨e₀, he₀⟩, fun x ↦ ⟨Subtype.ext (hid x.val x.property).1, Subtype.ext
      (hid x.val x.property).2⟩,
    fun e' he' ↦ (Subtype.ext (hid e'.val e'.property).1).symm.trans (he' ⟨e₀, he₀⟩).2⟩

/-- The unique two-sided identity element of a group two-sided ideal $I \subseteq S$. -/
noncomputable def groupIdealIdentity (I : TwoSidedIdeal S) (hI : IsSubgroupSet (I : Set S)) : I :=
  (existsUnique_identity_of_isSubgroupSet_twoSidedIdeal I hI).choose

lemma groupIdealIdentity_def (I : TwoSidedIdeal S) (hI : IsSubgroupSet (I : Set S)) :
    groupIdealIdentity I hI =
      (existsUnique_identity_of_isSubgroupSet_twoSidedIdeal I hI).choose := rfl

@[simp, grind =] theorem groupIdealIdentity_mul (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) (x : I) : groupIdealIdentity I hI * x = x :=
  ((existsUnique_identity_of_isSubgroupSet_twoSidedIdeal I hI).choose_spec.1 x).1

@[simp, grind =] theorem mul_groupIdealIdentity (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) (x : I) : x * groupIdealIdentity I hI = x :=
  ((existsUnique_identity_of_isSubgroupSet_twoSidedIdeal I hI).choose_spec.1 x).2

/-- Uniqueness of `Semigroup.groupIdealIdentity`. -/
theorem groupIdealIdentity_unique (I : TwoSidedIdeal S) (hI : IsSubgroupSet (I : Set S)) {e : I}
    (he : ∀ x : I, e * x = x ∧ x * e = x) : e = groupIdealIdentity I hI :=
  (existsUnique_identity_of_isSubgroupSet_twoSidedIdeal I hI).choose_spec.2 e he

/-- Any bundled two-sided ideal whose carrier is a subgroup subset of $S$ is nonempty. -/
theorem nonempty_of_isSubgroupSet_twoSidedIdeal (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) : Nonempty I := ⟨groupIdealIdentity I hI⟩

/-- The canonical retract homomorphism $\varphi_I : S \to_{\mathrm{n}*} I$, $a \mapsto a e$, onto
a group two-sided ideal $I \subseteq S$ with identity $e$. -/
noncomputable def groupIdealRetractHom (I : TwoSidedIdeal S) (hI : IsSubgroupSet (I : Set S)) :
    S →ₙ* I where
  toFun a := ⟨a * (groupIdealIdentity I hI : S), I.mul_left_mem' a
      (groupIdealIdentity I hI).property⟩
  map_mul' a b := Subtype.ext <| by
    let e := groupIdealIdentity I hI
    have hbe : (e : S) * (b * (e : S)) = b * (e : S) :=
      congrArg Subtype.val (groupIdealIdentity_mul I hI ⟨b * (e : S), I.mul_left_mem' b e.property⟩)
    change (a * b) * (e : S) = (a * (e : S)) * (b * (e : S))
    rw [mul_assoc a (e : S) (b * (e : S)), hbe, mul_assoc]

lemma groupIdealRetractHom_def (I : TwoSidedIdeal S) (hI : IsSubgroupSet (I : Set S)) (a : S) :
    groupIdealRetractHom I hI a =
      ⟨a * (groupIdealIdentity I hI : S), I.mul_left_mem' a
          (groupIdealIdentity I hI).property⟩ := rfl

@[simp, grind =] theorem coe_groupIdealRetractHom_apply (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) (a : S) :
    (groupIdealRetractHom I hI a : S) = a * (groupIdealIdentity I hI : S) := rfl

/-- `Semigroup.groupIdealRetractHom I hI` is a retract homomorphism onto $I$. -/
theorem isRetractHom_groupIdealRetractHom (I : TwoSidedIdeal S) (hI : IsSubgroupSet (I : Set S)) :
    IsRetractHom I (groupIdealRetractHom I hI) := fun x ↦ mul_groupIdealIdentity I hI x

/-- Every group two-sided ideal of $S$ is a retract ideal. -/
theorem isRetractIdeal_of_isSubgroupSet (I : TwoSidedIdeal S) (hI : IsSubgroupSet (I : Set S)) :
    IsRetractIdeal I := (isRetractHom_groupIdealRetractHom I hI).isRetractIdeal

/-- `Semigroup.groupIdealRetractHom I hI` is surjective. -/
theorem groupIdealRetractHom_surjective (I : TwoSidedIdeal S) (hI : IsSubgroupSet (I : Set S)) :
    Function.Surjective (groupIdealRetractHom I hI) :=
  (isRetractHom_groupIdealRetractHom I hI).surjective

/-- On a group two-sided ideal $I \subseteq S$, the right colon congruence $\theta_I^*$ is `⊥`. -/
theorem rightColon_rightRegCon_eq_bot_of_isSubgroupSet (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) : (rightRegCon I).rightColon = ⊥ := by
  refine Con.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ (rightRegCon I).rightColon.refl x⟩
  have h := rightColon_rightRegCon_iff.mp hxy (groupIdealIdentity I hI) (groupIdealIdentity I hI)
  rw [groupIdealIdentity_mul, groupIdealIdentity_mul, groupIdealIdentity_mul] at h; exact h

/-- Canonical multiplicative equivalence $(I / \theta_I^*) \simeq^* I$ for a group ideal $I$. -/
noncomputable def quotientRightColonGroupIdealMulEquiv (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) : (rightRegCon I).rightColon.Quotient ≃* I where
  toFun q := Con.liftOn q id fun x y hxy ↦ by
    rwa [rightColon_rightRegCon_eq_bot_of_isSubgroupSet I hI] at hxy
  invFun x := (rightRegCon I).rightColon.toQuotient x
  left_inv q := Con.induction_on q fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun _ _ ↦ rfl

@[simp, grind =] theorem quotientRightColonGroupIdealMulEquiv_mk (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) (x : I) :
    quotientRightColonGroupIdealMulEquiv I hI ((rightRegCon I).rightColon.toQuotient x) = x := rfl

@[simp, grind =] theorem quotientRightColonGroupIdealMulEquiv_symm_apply (I : TwoSidedIdeal S)
    (hI : IsSubgroupSet (I : Set S)) (x : I) :
    (quotientRightColonGroupIdealMulEquiv I hI).symm x =
      (rightRegCon I).rightColon.toQuotient x := rfl
end RetractAndGroupIdeals

/-! ### 4. Rees Matrix Semigroups without Zero and Separation Witnesses -/

/-- The *Rees $I \times \Lambda$ matrix semigroup without zero* $\mathcal{M}(S; I, \Lambda; P)$
with multiplication $(i, a, \lambda)(j, b, \mu) = (i, a P(\lambda, j) b, \mu)$. -/
@[ext]
structure ReesMatrix (S I Λ : Type*) (P : Λ → I → S) where
  /-- Row index in $I$. -/
  row : I
  /-- Semigroup entry in $S$. -/
  val : S
  /-- Column index in $\Lambda$. -/
  col : Λ

namespace ReesMatrix
section Basic
variable {S I Λ : Type*} {P : Λ → I → S}
/-- Canonical bijection `ReesMatrix S I Λ P ≃ I × S × Λ`. -/
def equivProd (S I Λ : Type*) (P : Λ → I → S) : ReesMatrix S I Λ P ≃ I × S × Λ :=
  ⟨fun x ↦ (x.row, x.val, x.col), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩,
   fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply (x : ReesMatrix S I Λ P) :
    equivProd S I Λ P x = (x.row, x.val, x.col) := rfl

@[simp, grind =] theorem equivProd_symm_apply (p : I × S × Λ) :
    (equivProd S I Λ P).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Decidable equality on `Semigroup.ReesMatrix S I Λ P`. -/
instance instDecidableEq [DecidableEq S] [DecidableEq I] [DecidableEq Λ] :
    DecidableEq (ReesMatrix S I Λ P) := (equivProd S I Λ P).decidableEq

/-- `Nonempty` instance on `Semigroup.ReesMatrix S I Λ P`. -/
instance instNonempty [Nonempty S] [Nonempty I] [Nonempty Λ] : Nonempty (ReesMatrix S I Λ P) :=
  let ⟨i⟩ := ‹Nonempty I›; let ⟨s⟩ := ‹Nonempty S›; let ⟨l⟩ := ‹Nonempty Λ›; ⟨⟨i, s, l⟩⟩

/-- `Nontrivial` instance on `Semigroup.ReesMatrix S I Λ P` from `Nontrivial S`. -/
instance instNontrivialVal [Nontrivial S] [Nonempty I] [Nonempty Λ] :
    Nontrivial (ReesMatrix S I Λ P) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›; obtain ⟨l₀⟩ := ‹Nonempty Λ›; obtain ⟨a, b, hab⟩ := exists_pair_ne S
  exact ⟨⟨⟨i₀, a, l₀⟩, ⟨i₀, b, l₀⟩, fun h ↦ hab (congrArg val h)⟩⟩

/-- `Finite` instance on `Semigroup.ReesMatrix S I Λ P`. -/
instance instFinite [Finite S] [Finite I] [Finite Λ] : Finite (ReesMatrix S I Λ P) :=
  Finite.of_equiv (I × S × Λ) (equivProd S I Λ P).symm
end Basic

section SemigroupInstance
variable {S I Λ : Type*} [Semigroup S] {P : Λ → I → S}
/-- Semigroup structure on `ReesMatrix S I Λ P` via $(i, a, \lambda)(j, b, \mu) =
(i, a P(\lambda, j) b, \mu)$. -/
instance instSemigroup : Semigroup (ReesMatrix S I Λ P) where
  mul x y := ⟨x.row, x.val * P x.col y.row * y.val, y.col⟩
  mul_assoc x y z := ReesMatrix.ext rfl (by
    change (x.val * P x.col y.row * y.val) * P y.col z.row * z.val =
      x.val * P x.col y.row * (y.val * P y.col z.row * z.val)
    simp only [_root_.mul_assoc]) rfl

theorem mul_def (x y : ReesMatrix S I Λ P) :
    x * y = ⟨x.row, x.val * P x.col y.row * y.val, y.col⟩ := rfl

@[simp, grind =] theorem mk_mul_mk (i j : I) (a b : S) (l m : Λ) :
    (⟨i, a, l⟩ : ReesMatrix S I Λ P) * ⟨j, b, m⟩ = ⟨i, a * P l j * b, m⟩ := rfl

@[simp, grind =] theorem mul_row (x y : ReesMatrix S I Λ P) : (x * y).row = x.row := rfl

@[simp, grind =] theorem mul_val (x y : ReesMatrix S I Λ P) :
    (x * y).val = x.val * P x.col y.row * y.val := rfl

@[simp, grind =] theorem mul_col (x y : ReesMatrix S I Λ P) : (x * y).col = y.col := rfl
end SemigroupInstance

section Functoriality
variable {S T I Λ : Type*} [Semigroup S] [Semigroup T] {P : Λ → I → S} {P' : Λ → I → T}
/-- Functorial semigroup homomorphism `ReesMatrix S I Λ P →ₙ* ReesMatrix T I Λ P'`. -/
def mapMulHom (f : S →ₙ* T) (hf : ∀ (b : Λ) (i : I), f (P b i) = P' b i) :
    ReesMatrix S I Λ P →ₙ* ReesMatrix T I Λ P' where
  toFun x := ⟨x.row, f x.val, x.col⟩
  map_mul' x y := ReesMatrix.ext rfl (by simp only [mul_val, map_mul, hf]) rfl

lemma mapMulHom_def (f : S →ₙ* T) (hf : ∀ (b : Λ) (i : I), f (P b i) = P' b i)
    (x : ReesMatrix S I Λ P) : mapMulHom f hf x = ⟨x.row, f x.val, x.col⟩ := rfl

@[simp, grind =] theorem mapMulHom_apply (f : S →ₙ* T)
    (hf : ∀ (b : Λ) (i : I), f (P b i) = P' b i) (x : ReesMatrix S I Λ P) :
    mapMulHom f hf x = ⟨x.row, f x.val, x.col⟩ := rfl

/-- Functorial multiplicative equivalence `ReesMatrix S I Λ P ≃* ReesMatrix T I Λ P'`. -/
def mapMulEquiv (e : S ≃* T) (he : ∀ (b : Λ) (i : I), e (P b i) = P' b i) :
    ReesMatrix S I Λ P ≃* ReesMatrix T I Λ P' where
  toFun x := ⟨x.row, e x.val, x.col⟩
  invFun y := ⟨y.row, e.symm y.val, y.col⟩
  left_inv x := ReesMatrix.ext rfl (e.symm_apply_apply x.val) rfl
  right_inv y := ReesMatrix.ext rfl (e.apply_symm_apply y.val) rfl
  map_mul' x y := ReesMatrix.ext rfl (by simp only [mul_val, map_mul, he]) rfl

lemma mapMulEquiv_def (e : S ≃* T) (he : ∀ (b : Λ) (i : I), e (P b i) = P' b i)
    (x : ReesMatrix S I Λ P) : mapMulEquiv e he x = ⟨x.row, e x.val, x.col⟩ := rfl

@[simp, grind =] theorem mapMulEquiv_apply (e : S ≃* T)
    (he : ∀ (b : Λ) (i : I), e (P b i) = P' b i) (x : ReesMatrix S I Λ P) :
    mapMulEquiv e he x = ⟨x.row, e x.val, x.col⟩ := rfl

@[simp, grind =] theorem mapMulEquiv_symm_apply (e : S ≃* T)
    (he : ∀ (b : Λ) (i : I), e (P b i) = P' b i) (y : ReesMatrix T I Λ P') :
    (mapMulEquiv e he).symm y = ⟨y.row, e.symm y.val, y.col⟩ := rfl
end Functoriality
end ReesMatrix

/-- The column-indexed *Rees matrix semigroup without zero* $\mathcal{M}(S; \Lambda; P)$
($|I| = 1$ specialization) with $(a, \lambda)(b, \mu) = (a P(\lambda) b, \mu)$. -/
@[ext]
structure ReesColMatrix (S Λ : Type*) (P : Λ → S) where
  /-- Semigroup entry in $S$. -/
  val : S
  /-- Column index in $\Lambda$. -/
  col : Λ

namespace ReesColMatrix
section Basic
variable {S Λ : Type*} {P : Λ → S}
/-- Canonical bijection `ReesColMatrix S Λ P ≃ S × Λ`. -/
def equivProd (S Λ : Type*) (P : Λ → S) : ReesColMatrix S Λ P ≃ S × Λ :=
  ⟨fun x ↦ (x.val, x.col), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply (x : ReesColMatrix S Λ P) :
    equivProd S Λ P x = (x.val, x.col) := rfl

@[simp, grind =] theorem equivProd_symm_apply (p : S × Λ) :
    (equivProd S Λ P).symm p = ⟨p.1, p.2⟩ := rfl

/-- Decidable equality on `Semigroup.ReesColMatrix S Λ P`. -/
instance instDecidableEq [DecidableEq S] [DecidableEq Λ] : DecidableEq (ReesColMatrix S Λ P) :=
  (equivProd S Λ P).decidableEq

/-- `Nonempty` instance on `Semigroup.ReesColMatrix S Λ P`. -/
instance instNonempty [Nonempty S] [Nonempty Λ] : Nonempty (ReesColMatrix S Λ P) :=
  let ⟨s⟩ := ‹Nonempty S›; let ⟨l⟩ := ‹Nonempty Λ›; ⟨⟨s, l⟩⟩

/-- `Nontrivial` instance on `Semigroup.ReesColMatrix S Λ P` from `Nontrivial S`. -/
instance instNontrivialVal [Nontrivial S] [Nonempty Λ] : Nontrivial (ReesColMatrix S Λ P) := by
  obtain ⟨l₀⟩ := ‹Nonempty Λ›; obtain ⟨a, b, hab⟩ := exists_pair_ne S
  exact ⟨⟨⟨a, l₀⟩, ⟨b, l₀⟩, fun h ↦ hab (congrArg val h)⟩⟩

/-- `Finite` instance on `Semigroup.ReesColMatrix S Λ P`. -/
instance instFinite [Finite S] [Finite Λ] : Finite (ReesColMatrix S Λ P) :=
  Finite.of_equiv (S × Λ) (equivProd S Λ P).symm
end Basic

section SemigroupInstance
variable {S Λ : Type*} [Semigroup S] {P : Λ → S}
/-- Semigroup structure on `ReesColMatrix S Λ P` via $(a, \lambda)(b, \mu) =
(a P(\lambda) b, \mu)$. -/
instance instSemigroup : Semigroup (ReesColMatrix S Λ P) where
  mul x y := ⟨x.val * P x.col * y.val, y.col⟩
  mul_assoc x y z := ReesColMatrix.ext (by
    change (x.val * P x.col * y.val) * P y.col * z.val =
      x.val * P x.col * (y.val * P y.col * z.val)
    simp only [_root_.mul_assoc]) rfl

theorem mul_def (x y : ReesColMatrix S Λ P) :
    x * y = ⟨x.val * P x.col * y.val, y.col⟩ := rfl

@[simp, grind =] theorem mk_mul_mk (a b : S) (l m : Λ) :
    (⟨a, l⟩ : ReesColMatrix S Λ P) * ⟨b, m⟩ = ⟨a * P l * b, m⟩ := rfl

@[simp, grind =] theorem mul_val (x y : ReesColMatrix S Λ P) :
    (x * y).val = x.val * P x.col * y.val := rfl

@[simp, grind =] theorem mul_col (x y : ReesColMatrix S Λ P) : (x * y).col = y.col := rfl

/-- Canonical multiplicative equivalence `ReesColMatrix S Λ P ≃* ReesMatrix S Unit Λ _`. -/
def mulEquivReesMatrixUnit : ReesColMatrix S Λ P ≃* ReesMatrix S Unit Λ (fun l _ ↦ P l) where
  toFun x := ⟨(), x.val, x.col⟩
  invFun y := ⟨y.val, y.col⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨(), _, _⟩ ↦ rfl
  map_mul' _ _ := rfl

lemma mulEquivReesMatrixUnit_def (x : ReesColMatrix S Λ P) :
    mulEquivReesMatrixUnit x = ⟨(), x.val, x.col⟩ := rfl

@[simp, grind =] theorem mulEquivReesMatrixUnit_apply (x : ReesColMatrix S Λ P) :
    mulEquivReesMatrixUnit x = ⟨(), x.val, x.col⟩ := rfl

@[simp, grind =] theorem mulEquivReesMatrixUnit_symm_apply
    (y : ReesMatrix S Unit Λ (fun l _ ↦ P l)) :
    (mulEquivReesMatrixUnit : ReesColMatrix S Λ P ≃* _).symm y = ⟨y.val, y.col⟩ := rfl
end SemigroupInstance

section Functoriality
variable {S T Λ : Type*} [Semigroup S] [Semigroup T] {P : Λ → S} {P' : Λ → T}
/-- Functorial semigroup homomorphism `ReesColMatrix S Λ P →ₙ* ReesColMatrix T Λ P'`. -/
def mapMulHom (f : S →ₙ* T) (hf : ∀ b : Λ, f (P b) = P' b) :
    ReesColMatrix S Λ P →ₙ* ReesColMatrix T Λ P' where
  toFun x := ⟨f x.val, x.col⟩
  map_mul' x y := ReesColMatrix.ext (by simp only [mul_val, map_mul, hf]) rfl

lemma mapMulHom_def (f : S →ₙ* T) (hf : ∀ b : Λ, f (P b) = P' b) (x : ReesColMatrix S Λ P) :
    mapMulHom f hf x = ⟨f x.val, x.col⟩ := rfl

@[simp, grind =] theorem mapMulHom_apply (f : S →ₙ* T) (hf : ∀ b : Λ, f (P b) = P' b)
    (x : ReesColMatrix S Λ P) : mapMulHom f hf x = ⟨f x.val, x.col⟩ := rfl

/-- Functorial multiplicative equivalence `ReesColMatrix S Λ P ≃* ReesColMatrix T Λ P'`. -/
def mapMulEquiv (e : S ≃* T) (he : ∀ b : Λ, e (P b) = P' b) :
    ReesColMatrix S Λ P ≃* ReesColMatrix T Λ P' where
  toFun x := ⟨e x.val, x.col⟩
  invFun y := ⟨e.symm y.val, y.col⟩
  left_inv x := ReesColMatrix.ext (e.symm_apply_apply x.val) rfl
  right_inv y := ReesColMatrix.ext (e.apply_symm_apply y.val) rfl
  map_mul' x y := ReesColMatrix.ext (by simp only [mul_val, map_mul, he]) rfl

lemma mapMulEquiv_def (e : S ≃* T) (he : ∀ b : Λ, e (P b) = P' b) (x : ReesColMatrix S Λ P) :
    mapMulEquiv e he x = ⟨e x.val, x.col⟩ := rfl

@[simp, grind =] theorem mapMulEquiv_apply (e : S ≃* T) (he : ∀ b : Λ, e (P b) = P' b)
    (x : ReesColMatrix S Λ P) : mapMulEquiv e he x = ⟨e x.val, x.col⟩ := rfl

@[simp, grind =] theorem mapMulEquiv_symm_apply (e : S ≃* T) (he : ∀ b : Λ, e (P b) = P' b)
    (y : ReesColMatrix T Λ P') : (mapMulEquiv e he).symm y = ⟨e.symm y.val, y.col⟩ := rfl
end Functoriality

section TransferAndReflection
variable {S Λ : Type*} [Semigroup S] {P : Λ → S}
/-- If $S$ is right simple, then `ReesColMatrix S Λ P` is right simple. -/
theorem isRightSimple_of (hS : IsRightSimple S) : IsRightSimple (ReesColMatrix S Λ P) :=
  isRightSimple_iff_forall_exists_mul.mpr fun x y ↦ by
    obtain ⟨s, hs⟩ := isRightSimple_iff_forall_exists_mul.mp hS (x.val * P x.col) y.val
    exact ⟨⟨s, y.col⟩, ReesColMatrix.ext hs rfl⟩

/-- When $\Lambda$ is nonempty, `ReesColMatrix S Λ P` is right simple iff $S$ is right simple. -/
theorem isRightSimple_iff [Nonempty Λ] :
    IsRightSimple (ReesColMatrix S Λ P) ↔ IsRightSimple S := by
  refine ⟨fun hM ↦ isRightSimple_iff_forall_exists_mul.mpr fun a b ↦ ?_, isRightSimple_of⟩
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  obtain ⟨z, hz⟩ := isRightSimple_iff_forall_exists_mul.mp hM ⟨a, l₀⟩ ⟨b, l₀⟩
  exact ⟨P l₀ * z.val, by simpa only [mul_val, mul_assoc] using congrArg val hz⟩

/-- When $S$ is nonempty and simple, `ReesColMatrix S Λ P` is simple. -/
theorem isSimple_of [Nonempty S] (hS : IsSimple S) : IsSimple (ReesColMatrix S Λ P) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  refine isSimple_iff_forall_exists_mul_mul.mpr fun x y ↦ ?_
  obtain ⟨u, v, huv⟩ :=
    isSimple_iff_forall_exists_mul_mul.mp hS (P y.col * x.val * P x.col * s₀) y.val
  exact ⟨⟨u, y.col⟩, ⟨s₀ * v, y.col⟩,
    ReesColMatrix.ext (by simpa only [mul_val, mul_col, mul_assoc] using huv) rfl⟩

/-- When $S$ and $\Lambda$ are nonempty, `ReesColMatrix S Λ P` is simple iff $S$ is simple. -/
theorem isSimple_iff [Nonempty S] [Nonempty Λ] :
    IsSimple (ReesColMatrix S Λ P) ↔ IsSimple S := by
  refine ⟨fun hM ↦ isSimple_iff_forall_exists_mul_mul.mpr fun a b ↦ ?_, isSimple_of⟩
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  obtain ⟨u, v, huv⟩ := isSimple_iff_forall_exists_mul_mul.mp hM ⟨a, l₀⟩ ⟨b, l₀⟩
  exact ⟨u.val * P u.col, P l₀ * v.val,
    by simpa only [mul_val, mul_col, mul_assoc] using congrArg val huv⟩

/-- Left cancellation transfers from $S$ to `ReesColMatrix S Λ P`. -/
instance instIsLeftCancelMul [IsLeftCancelMul S] : IsLeftCancelMul (ReesColMatrix S Λ P) where
  mul_left_cancel x y z h := by
    dsimp only at h; have hc := congrArg col h
    exact ReesColMatrix.ext (mul_left_cancel (a := x.val * P x.col) (congrArg val h)) hc

/-- If $S$ is a right group, then `ReesColMatrix S Λ P` is a right group. -/
theorem isRightGroup_of (hS : IsRightGroup S) : IsRightGroup (ReesColMatrix S Λ P) := by
  have := hS.2; exact ⟨isRightSimple_of hS.1, inferInstance⟩

/-- If $S$ is left equalizer simple, then `ReesColMatrix S Λ P` is left equalizer simple. -/
theorem isLeftEqualizerSimple (hS : IsLeftEqualizerSimple S) :
    IsLeftEqualizerSimple (ReesColMatrix S Λ P) := fun _ _ _ h w ↦ by
  have hc := congrArg col h
  exact ReesColMatrix.ext (hS (congrArg val h) (w.val * P w.col)) hc

/-- When $S$ and $\Lambda$ are nonempty, $S$ is left reductive, and $P : \Lambda \to S$ is
surjective, `ReesColMatrix S Λ P` is left reductive. -/
theorem isLeftReductive_of_surjective [Nonempty S] [Nonempty Λ] (hS : IsLeftReductive S)
    (hP : Function.Surjective P) : IsLeftReductive (ReesColMatrix S Λ P) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›; obtain ⟨l₀⟩ := ‹Nonempty Λ›
  refine isLeftReductive_iff.mpr fun x y hxy ↦ ?_
  have hc := congrArg col (hxy ⟨s₀, l₀⟩)
  refine ReesColMatrix.ext ?_ hc
  refine isLeftReductive_iff.mp hS fun t ↦ ?_
  obtain ⟨l, rfl⟩ := hP t
  exact isLeftReductive_iff.mp hS fun s ↦ by
    simpa only [mul_val, mul_assoc] using congrArg val (hxy ⟨s, l⟩)

/-- When $\Lambda$ is nonempty, left reductivity of `ReesColMatrix S Λ P` implies left reductivity
of $S$. -/
theorem isLeftReductive_base_of [Nonempty Λ] (hM : IsLeftReductive (ReesColMatrix S Λ P)) :
    IsLeftReductive S := by
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  refine isLeftReductive_iff.mpr fun a b hab ↦ ?_
  have hEq : (⟨a, l₀⟩ : ReesColMatrix S Λ P) = ⟨b, l₀⟩ :=
    isLeftReductive_iff.mp hM fun z ↦ ReesColMatrix.ext (hab (z.val * P z.col)) rfl
  exact congrArg val hEq
end TransferAndReflection
end ReesColMatrix

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses -/

section SeparationWitnesses
/-- `FinMonogenic 2 1` is nontrivial and left equalizer simple, yet neither left cancellative nor
left reductive. -/
theorem finMonogenic_two_one_isLeftEqualizerSimple_not_isLeftCancelMul :
    Nontrivial (FinMonogenic 2 1) ∧ IsLeftEqualizerSimple (FinMonogenic 2 1) ∧
      ¬ IsLeftCancelMul (FinMonogenic 2 1) ∧ ¬ IsLeftReductive (FinMonogenic 2 1) := by
  have := nontrivial_finMonogenic_two_one
  obtain ⟨z, hz⟩ := isNullSemigroup_finMonogenic_two_one
  have hNotRed : ¬ IsLeftReductive (FinMonogenic 2 1) := fun hRed ↦ by
    obtain ⟨u, v, huv⟩ := exists_pair_ne (FinMonogenic 2 1)
    exact huv (isLeftReductive_iff.mp hRed fun x ↦ (hz x u).trans (hz x v).symm)
  exact ⟨this, fun _ _ _ _ y ↦ (hz y _).trans (hz y _).symm,
    fun hC ↦ hNotRed (@isLeftReductive_of_isLeftCancelMul _ _ ⟨z⟩ hC), hNotRed⟩

/-- `LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)` is nontrivial and medial, yet neither
left commutative nor right commutative. -/
theorem leftZero_prod_rightZero_isMedial_not_isLeftCommutative :
    Nontrivial (LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)) ∧
      IsMedial (LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)) ∧
      ¬ IsLeftCommutative (LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)) ∧
      ¬ IsRightCommutative (LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)) := by
  have hL : IsMedial (LeftZeroSemigroup (Fin 2)) := IsRightCommutative.isMedial fun _ _ _ ↦ rfl
  have hR : IsMedial (RightZeroSemigroup (Fin 2)) := IsLeftCommutative.isMedial fun _ _ _ ↦ rfl
  refine ⟨inferInstance, hL.prod hR, fun hLC ↦ ?_, fun hRC ↦ ?_⟩
  · exact absurd (congrArg (fun p ↦ p.1.val) (hLC (⟨0⟩, ⟨0⟩) (⟨1⟩, ⟨0⟩) (⟨0⟩, ⟨0⟩))) (by decide)
  · exact absurd (congrArg (fun p ↦ p.2.val) (hRC (⟨0⟩, ⟨0⟩) (⟨0⟩, ⟨0⟩) (⟨0⟩, ⟨1⟩))) (by decide)

/-- `Multiplicative (ZMod 2) × RightZeroSemigroup (Fin 2)` is a nontrivial right group that has no
right identity element, is not commutative, and is not a right-zero semigroup. -/
theorem zmod2_prod_rightZero_isRightGroup_separation :
    Nontrivial (Multiplicative (ZMod 2) × RightZeroSemigroup (Fin 2)) ∧
      IsRightGroup (Multiplicative (ZMod 2) × RightZeroSemigroup (Fin 2)) ∧
      (¬ ∃ e : Multiplicative (ZMod 2) × RightZeroSemigroup (Fin 2), ∀ x, x * e = x) ∧
      (¬ ∀ x y : Multiplicative (ZMod 2) × RightZeroSemigroup (Fin 2), x * y = y * x) ∧
      ¬ IsRightZeroSemigroup (Multiplicative (ZMod 2) × RightZeroSemigroup (Fin 2)) := by
  have hRG := (Group.isRightGroup (Multiplicative (ZMod 2))).prod
    (RightZeroSemigroup.isRightZeroSemigroup (Fin 2)).isRightGroup
  refine ⟨inferInstance, hRG, ?_, ?_, ?_⟩
  · rintro ⟨⟨g, ⟨r⟩⟩, he⟩
    have h0 : r = (0 : Fin 2) := congrArg (fun p ↦ p.2.val) (he (g, ⟨0⟩))
    have h1 : r = (1 : Fin 2) := congrArg (fun p ↦ p.2.val) (he (g, ⟨1⟩))
    exact absurd (h0.symm.trans h1) (by decide)
  · exact fun hC ↦ absurd (congrArg (fun p ↦ p.2.val)
      (hC (Multiplicative.ofAdd 0, ⟨0⟩) (Multiplicative.ofAdd 0, ⟨1⟩))) (by decide)
  · exact fun hRZ ↦ absurd (congrArg (fun p ↦ Multiplicative.toAdd p.1)
      (isRightZeroSemigroup_iff.mp hRZ (Multiplicative.ofAdd 1, ⟨0⟩)
        (Multiplicative.ofAdd 1, ⟨0⟩))) (by decide)
end SeparationWitnesses

end Semigroup
