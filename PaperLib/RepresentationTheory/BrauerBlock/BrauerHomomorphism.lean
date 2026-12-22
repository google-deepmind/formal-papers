module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.RepresentationTheory.BrauerBlock.HenselianLift
public import TauCeti.GroupTheory.Subgroup.Centralizer
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
public import TauCeti.RingTheory.Idempotents.Corner.Local
import TauCeti.Algebra.MonoidAlgebra.Center
import TauCeti.GroupTheory.PGroup.FixedPointSum

/-!
# The Brauer Homomorphism, $p$-Singular Class Ideals, and Sylow Centralizers

This module develops the modular Brauer homomorphism for arbitrary prime `p` (`[Fact p.Prime]`):

## Main declarations

- `MulAut.fixedSubgroup`, `Subgroup.conjAction`, `MonoidAlgebra.brauerRestrictAut`: fixed-point
  subgroup of a group action by automorphisms and Brauer support restriction `F[H] → F[H^R]`.
- `MonoidAlgebra.brauerRestrict`, `MonoidAlgebra.brauerRestrictCenterAlgHom`,
  `MonoidAlgebra.brauerRestrict_trans`, `MonoidAlgebra.brauerRestrict_sup_of_le_centralizer`,
  `MonoidAlgebra.brauerRestrict_conj_smul`, `MonoidAlgebra.brauerRestrict_conj_of_mem_center`,
  `MonoidAlgebra.brauerRestrict_eq_zero_of_mem_relTraceIdeal`: subgroup Brauer support
  restriction `F[G] → F[C_G(Q)]`, bundled central algebra homomorphism, transitivity, conjugation
  equivariance, and annihilation of relative trace ideals not subconjugately covering `Q`.
- `MonoidAlgebra.pSingularClassIdeal`,
  `MonoidAlgebra.augmentation_eq_zero_of_mem_pSingularClassIdeal`,
  `MonoidAlgebra.isNilpotent_mul_principalBlockIdempotent_of_mem_pSingularClassIdeal`: ideal of
  `Z(F[G])` supported on conjugacy classes of size divisible by `p`.
- `Sylow.isPNilpotent_centralizer`: `C_G(P)` is `p`-nilpotent for any `P : Sylow p G`.
- `MonoidAlgebra.brauerRestrict_zmod_three_multiplicative_zmod_three_witness`,
  `MonoidAlgebra.brauerRestrict_not_mul_and_not_augmentation_perm_fin_three_witness`: positive and
  negative `[Nontrivial]` witnesses demonstrating sharpness of the `IsPGroup p Q` hypothesis.
-/

@[expose] public section

open scoped MonoidAlgebra Pointwise

/-! ### 1. Automorphism Fixed Subgroups and `brauerRestrictAut` -/

namespace MulAut

section FixedSubgroup

variable {R H : Type*} [Group R] [Group H]

/-- Fixed-point subgroup `H^R` of a group action by automorphisms `φ : R →* MulAut H`. -/
def fixedSubgroup (φ : R →* MulAut H) : Subgroup H where
  carrier := {h : H | ∀ r : R, φ r h = h}
  mul_mem' {a b} ha hb r := by rw [map_mul, ha r, hb r]
  one_mem' r := map_one (φ r)
  inv_mem' {a} ha r := by rw [map_inv, ha r]

theorem fixedSubgroup_def (φ : R →* MulAut H) :
    (fixedSubgroup φ : Set H) = {h : H | ∀ r : R, φ r h = h} := rfl

@[simp, grind =]
theorem mem_fixedSubgroup (φ : R →* MulAut H) {h : H} :
    h ∈ fixedSubgroup φ ↔ ∀ r : R, φ r h = h := Iff.rfl

end FixedSubgroup

end MulAut

namespace Subgroup

section ConjAction

/-- Conjugation action `Q →* MulAut G` of a subgroup `Q ≤ G` on the ambient group `G`. -/
def conjAction {G : Type*} [Group G] (Q : Subgroup G) : Q →* MulAut G :=
  MulAut.conj.comp Q.subtype

theorem conjAction_def {G : Type*} [Group G] (Q : Subgroup G) :
    conjAction Q = MulAut.conj.comp Q.subtype := rfl

@[simp, grind =]
theorem conjAction_apply {G : Type*} [Group G] (Q : Subgroup G) (q : Q) (g : G) :
    conjAction Q q g = q.val * g * q.val⁻¹ := rfl

@[simp, grind =]
theorem fixedSubgroup_conjAction {G : Type*} [Group G] (Q : Subgroup G) :
    MulAut.fixedSubgroup (conjAction Q) = Subgroup.centralizer (Q : Set G) := by
  ext g
  simp only [MulAut.mem_fixedSubgroup, conjAction_apply, Subgroup.mem_centralizer_iff]
  refine ⟨fun hg q hq ↦ ?_, fun hg ⟨q, hq⟩ ↦ ?_⟩
  · calc q * g = (q * g * q⁻¹) * q := by group
      _ = g * q := by rw [hg ⟨q, hq⟩]
  · calc q * g * q⁻¹ = (g * q) * q⁻¹ := by rw [hg q hq]
      _ = g := by group

end ConjAction

end Subgroup

namespace MonoidAlgebra

private lemma coeff_finset_sum_apply {F G ι : Type*} [CommRing F] {s : Finset ι}
    (f : ι → F[G]) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma coeff_mul_group_eq_sum {F G : Type*} [CommRing F] [Group G] [Fintype G]
    (u v : F[G]) (c : G) :
    (u * v).coeff c = ∑ g : G, u.coeff g * v.coeff (g⁻¹ * c) := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rw [Finset.sum_eq_single (a⁻¹ * c)]
  · simp [mul_inv_cancel_left]
  · intro b _ hne
    have hneq : a * b ≠ c := fun heq ↦ hne (eq_inv_mul_of_mul_eq heq)
    simp [hneq]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

section BrauerRestrictAut

variable {F R H : Type*}

/-- Brauer support restriction `F[H] → F[MulAut.fixedSubgroup φ]` for an automorphism action
`φ : R →* MulAut H`. -/
noncomputable def brauerRestrictAut (F : Type*) [CommRing F] {R H : Type*} [Group R] [Group H]
    [Finite H] (φ : R →* MulAut H) (z : F[H]) : F[MulAut.fixedSubgroup φ] := by
  classical
  have : Fintype (MulAut.fixedSubgroup φ) := Fintype.ofFinite _
  exact ∑ c : MulAut.fixedSubgroup φ, MonoidAlgebra.single c (z.coeff c.val)

theorem brauerRestrictAut_def (F : Type*) [CommRing F] {R H : Type*} [Group R] [Group H]
    [Finite H] (φ : R →* MulAut H) (z : F[H]) [Fintype (MulAut.fixedSubgroup φ)] :
    brauerRestrictAut F φ z =
      ∑ c : MulAut.fixedSubgroup φ, MonoidAlgebra.single c (z.coeff c.val) := by
  classical
  dsimp [brauerRestrictAut]
  congr!

@[simp, grind =]
theorem brauerRestrictAut_coeff [CommRing F] [Group R] [Group H] [Finite H]
    (φ : R →* MulAut H) (z : F[H]) (c : MulAut.fixedSubgroup φ) :
    (brauerRestrictAut F φ z).coeff c = z.coeff c.val := by
  classical
  have : Fintype (MulAut.fixedSubgroup φ) := Fintype.ofFinite _
  rw [brauerRestrictAut_def]
  simp only [coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

@[simp]
theorem brauerRestrictAut_zero [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H) :
    brauerRestrictAut F φ 0 = 0 := by
  ext c; simp

@[simp]
theorem brauerRestrictAut_one [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H) :
    brauerRestrictAut F φ 1 = 1 := by
  classical
  ext c
  simp [MonoidAlgebra.one_def, Finsupp.single_apply]

@[simp]
theorem brauerRestrictAut_add [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H)
    (u v : F[H]) :
    brauerRestrictAut F φ (u + v) = brauerRestrictAut F φ u + brauerRestrictAut F φ v := by
  ext c; simp

@[simp]
theorem brauerRestrictAut_sub [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H)
    (u v : F[H]) :
    brauerRestrictAut F φ (u - v) = brauerRestrictAut F φ u - brauerRestrictAut F φ v := by
  ext c; simp

@[simp]
theorem brauerRestrictAut_smul [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H)
    (a : F) (u : F[H]) :
    brauerRestrictAut F φ (a • u) = a • brauerRestrictAut F φ u := by
  ext c; simp

/-- Support restriction `brauerRestrictAut` preserves centrality in the group algebra. -/
theorem brauerRestrictAut_mem_center [CommRing F] [Group R] [Group H] [Finite H]
    (φ : R →* MulAut H) {z : F[H]} (hz : z ∈ Subalgebra.center F F[H]) :
    brauerRestrictAut F φ z ∈ Subalgebra.center F F[MulAut.fixedSubgroup φ] := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | single c r =>
    ext d
    have hcomm := congrArg (fun w : F[H] ↦ w.coeff d.val)
      (Subalgebra.mem_center_iff.mp hz (MonoidAlgebra.single c.val r))
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      brauerRestrictAut_coeff] at hcomm ⊢
    exact hcomm

/-- For a finite `p`-group `R` acting on `H` over a commutative ring `F` of characteristic `p`,
`brauerRestrictAut F φ` is multiplicative on `R`-invariant elements of `F[H]`. -/
theorem brauerRestrictAut_mul_of_inv {p : ℕ} [Fact p.Prime] [CommRing F] [CharP F p]
    [Group R] [Finite R] [Group H] [Finite H] {φ : R →* MulAut H} (hR : IsPGroup p R)
    {u v : F[H]} (hu : ∀ (r : R) (h : H), u.coeff (φ r h) = u.coeff h)
    (hv : ∀ (r : R) (h : H), v.coeff (φ r h) = v.coeff h) :
    brauerRestrictAut F φ (u * v) = brauerRestrictAut F φ u * brauerRestrictAut F φ v := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have : Fintype (MulAut.fixedSubgroup φ) := Fintype.ofFinite _
  let : MulAction R H := MulAction.compHom H φ
  ext c
  rw [brauerRestrictAut_coeff, coeff_mul_group_eq_sum, coeff_mul_group_eq_sum]
  have hinv : ∀ (r : R) (h : H),
      u.coeff (r • h) * v.coeff ((r • h)⁻¹ * c.val) = u.coeff h * v.coeff (h⁻¹ * c.val) :=
          fun r h ↦ by
    change u.coeff (φ r h) * v.coeff ((φ r h)⁻¹ * c.val) = u.coeff h * v.coeff (h⁻¹ * c.val)
    have h1 : (φ r h)⁻¹ * c.val = φ r (h⁻¹ * c.val) := by
      rw [map_mul, map_inv, c.property r]
    rw [hu r h, h1, hv r (h⁻¹ * c.val)]
  rw [hR.sum_eq_sum_fixedPoints _ hinv]
  refine Finset.sum_bij
    (fun (a : H) ha ↦ (⟨a, (Finset.mem_filter.mp ha).2⟩ : MulAut.fixedSubgroup φ))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun d _ ↦ ⟨d.val, Finset.mem_filter.mpr ⟨Finset.mem_univ d.val, d.property⟩, Subtype.ext rfl⟩)
    (fun a ha ↦ by simp only [brauerRestrictAut_coeff]; rfl)

/-- For a finite `p`-group `R` acting on `H` over a commutative ring `F` of characteristic `p`,
`brauerRestrictAut F φ` preserves powers of `R`-invariant elements of `F[H]`. -/
theorem brauerRestrictAut_pow_of_inv {p : ℕ} [Fact p.Prime] [CommRing F] [CharP F p]
    [Group R] [Finite R] [Group H] [Finite H] {φ : R →* MulAut H} (hR : IsPGroup p R)
    {u : F[H]} (hu : ∀ (r : R) (h : H), u.coeff (φ r h) = u.coeff h) (k : ℕ) :
    brauerRestrictAut F φ (u ^ k) = (brauerRestrictAut F φ u) ^ k := by
  have hum : ∀ (m : ℕ) (r : R) (h : H), (u ^ m).coeff (φ r h) = (u ^ m).coeff h := by
    intro m
    classical
    induction m with
    | zero =>
      intro r h
      simp [MonoidAlgebra.one_def, Finsupp.single_apply]
    | succ n ihn =>
      intro r h
      have : Fintype H := Fintype.ofFinite H
      rw [pow_succ, coeff_mul_group_eq_sum, coeff_mul_group_eq_sum]
      symm
      refine Fintype.sum_equiv (φ r).toEquiv _ _ fun x ↦ ?_
      have hmul : φ r (x⁻¹ * h) = (φ r x)⁻¹ * φ r h := by rw [map_mul, map_inv]
      have hcoe : (φ r).toEquiv x = φ r x := rfl
      rw [hcoe, ihn r x, ← hmul, hu r (x⁻¹ * h)]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, brauerRestrictAut_mul_of_inv hR (hum m) hu, ih]

/-- For a finite `p`-group `R` acting on `H` over a commutative ring `F` of characteristic `p`,
`brauerRestrictAut F φ` preserves augmentation on `R`-invariant elements of `F[H]`. -/
theorem augmentation_brauerRestrictAut_of_inv {p : ℕ} [Fact p.Prime] [CommRing F] [CharP F p]
    [Group R] [Finite R] [Group H] [Finite H] {φ : R →* MulAut H} (hR : IsPGroup p R)
    {z : F[H]} (hz : ∀ (r : R) (h : H), z.coeff (φ r h) = z.coeff h) :
    MonoidAlgebra.augmentation F (MulAut.fixedSubgroup φ) (brauerRestrictAut F φ z) =
      MonoidAlgebra.augmentation F H z := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have : Fintype (MulAut.fixedSubgroup φ) := Fintype.ofFinite _
  let : MulAction R H := MulAction.compHom H φ
  rw [augmentation_eq_sum_coeff_of_fintype, augmentation_eq_sum_coeff_of_fintype]
  rw [hR.sum_eq_sum_fixedPoints _ (fun r h ↦ hz r h)]
  symm
  refine Finset.sum_bij
    (fun (a : H) ha ↦ (⟨a, (Finset.mem_filter.mp ha).2⟩ : MulAut.fixedSubgroup φ))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun d _ ↦ ⟨d.val, Finset.mem_filter.mpr ⟨Finset.mem_univ d.val, d.property⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ by simp only [brauerRestrictAut_coeff])

end BrauerRestrictAut

/-! ### 2. The Subgroup Brauer Homomorphism `brauerRestrict` -/

section BrauerRestrictSubgroup

/-- Coefficients of a central element `z ∈ Z(F[G])` are invariant under conjugation. -/
theorem coeff_conj_eq_of_mem_center {F G : Type*} [CommRing F] [Group G]
    {z : F[G]} (hz : z ∈ Subalgebra.center F F[G]) (g x : G) :
    z.coeff (g * x * g⁻¹) = z.coeff x := by
  have hcomm := congrArg (fun w : F[G] ↦ w.coeff (g * x))
    (Subalgebra.mem_center_iff.mp hz (MonoidAlgebra.single g (1 : F)))
  simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
    one_mul, mul_one, inv_mul_cancel_left] at hcomm
  exact hcomm.symm

/-- Build a central element of `F[G]` from a conjugation-invariant coefficient function `G → F`. -/
noncomputable def centralElemOfConjInv {F G : Type*} [CommRing F] [Group G] [Finite G]
    (f : G → F) (hf : ∀ g x : G, f (g * x * g⁻¹) = f x) : Subalgebra.center F F[G] := by
  classical
  have : Fintype G := Fintype.ofFinite G
  refine ⟨∑ g : G, MonoidAlgebra.single g (f g), ?_⟩
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | single g r =>
    ext x
    have hcoeff : ∀ y : G, (∑ c : G, MonoidAlgebra.single c (f c)).coeff y = f y := by
      intro y
      have hsum : ∀ s : Finset G,
          (∑ c ∈ s, MonoidAlgebra.single c (f c)).coeff y =
            ∑ c ∈ s, (MonoidAlgebra.single c (f c)).coeff y := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hsum]
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      hcoeff, hcoeff, mul_comm]
    congr 1
    have h1 := hf g (g⁻¹ * x)
    simpa [mul_assoc] using h1.symm

@[simp, grind =]
theorem centralElemOfConjInv_coeff {F G : Type*} [CommRing F] [Group G] [Finite G]
    (f : G → F) (hf : ∀ g x : G, f (g * x * g⁻¹) = f x) (g : G) :
    (centralElemOfConjInv f hf).val.coeff g = f g := by
  classical
  have : Fintype G := Fintype.ofFinite G
  dsimp [centralElemOfConjInv]
  simp only [coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Brauer support restriction `F[G] → F[C_G(Q)]` for a subgroup `Q ≤ G`. -/
noncomputable def brauerRestrict (F : Type*) [CommRing F] {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (z : F[G]) : F[Subgroup.centralizer (Q : Set G)] := by
  classical
  have : Fintype (Subgroup.centralizer (Q : Set G)) := Fintype.ofFinite _
  exact ∑ c : Subgroup.centralizer (Q : Set G), MonoidAlgebra.single c (z.coeff c.val)

theorem brauerRestrict_def (F : Type*) [CommRing F] {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (z : F[G]) [Fintype (Subgroup.centralizer (Q : Set G))] :
    brauerRestrict F Q z =
      ∑ c : Subgroup.centralizer (Q : Set G), MonoidAlgebra.single c (z.coeff c.val) := by
  classical
  dsimp [brauerRestrict]
  congr!

@[simp, grind =]
theorem brauerRestrict_coeff {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) (z : F[G]) (c : Subgroup.centralizer (Q : Set G)) :
    (brauerRestrict F Q z).coeff c = z.coeff c.val := by
  classical
  have : Fintype (Subgroup.centralizer (Q : Set G)) := Fintype.ofFinite _
  rw [brauerRestrict_def]
  simp only [coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Equivalence identifying `F[MulAut.fixedSubgroup Q.conjAction]` with `F[C_G(Q)]`. -/
private noncomputable def brauerRestrictEquiv (F : Type*) [CommRing F] {G : Type*} [Group G]
    (Q : Subgroup G) :
    F[MulAut.fixedSubgroup (Subgroup.conjAction Q)] ≃ₐ[F] F[Subgroup.centralizer (Q : Set G)] :=
  MonoidAlgebra.domCongr F F (MulEquiv.subgroupCongr (Subgroup.fixedSubgroup_conjAction Q))

private lemma brauerRestrict_eq_equiv_aut {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) (z : F[G]) :
    brauerRestrict F Q z =
      brauerRestrictEquiv F Q (brauerRestrictAut F (Subgroup.conjAction Q) z) := by
  ext c
  rw [brauerRestrict_coeff, brauerRestrictEquiv, MonoidAlgebra.coeff_domCongr,
    brauerRestrictAut_coeff]
  rfl

@[simp]
theorem brauerRestrict_zero {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G) :
    brauerRestrict F Q 0 = 0 := by
  ext c; simp

@[simp]
theorem brauerRestrict_one {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G) :
    brauerRestrict F Q 1 = 1 := by
  rw [brauerRestrict_eq_equiv_aut, brauerRestrictAut_one, map_one]

@[simp]
theorem brauerRestrict_add {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G)
    (u v : F[G]) :
    brauerRestrict F Q (u + v) = brauerRestrict F Q u + brauerRestrict F Q v := by
  ext c; simp

@[simp]
theorem brauerRestrict_sub {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G)
    (u v : F[G]) :
    brauerRestrict F Q (u - v) = brauerRestrict F Q u - brauerRestrict F Q v := by
  ext c; simp

@[simp]
theorem brauerRestrict_smul {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G)
    (a : F) (u : F[G]) :
    brauerRestrict F Q (a • u) = a • brauerRestrict F Q u := by
  ext c; simp

/-- `brauerRestrict F Q` maps `Z(F[G])` into `Z(F[C_G(Q)])`. -/
theorem brauerRestrict_mem_center {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) {z : F[G]} (hz : z ∈ Subalgebra.center F F[G]) :
    brauerRestrict F Q z ∈ Subalgebra.center F F[Subgroup.centralizer (Q : Set G)] := by
  rw [brauerRestrict_eq_equiv_aut, Subalgebra.mem_center_iff]
  intro y
  have h1 := brauerRestrictAut_mem_center (Subgroup.conjAction Q) hz
  have hy := Subalgebra.mem_center_iff.mp h1 ((brauerRestrictEquiv F Q).symm y)
  have hmap := congrArg (brauerRestrictEquiv F Q) hy
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using hmap

/-- For a `p`-subgroup `Q ≤ G` in characteristic `p`, `brauerRestrict F Q` is multiplicative on
central elements `u, v ∈ Z(F[G])`. -/
theorem brauerRestrict_mul {p : ℕ} [Fact p.Prime] {F G : Type*} [CommRing F] [CharP F p]
    [Group G] [Finite G] {Q : Subgroup G} (hQ : IsPGroup p Q) {u v : F[G]}
    (hu : u ∈ Subalgebra.center F F[G]) (hv : v ∈ Subalgebra.center F F[G]) :
    brauerRestrict F Q (u * v) = brauerRestrict F Q u * brauerRestrict F Q v := by
  rw [brauerRestrict_eq_equiv_aut, brauerRestrict_eq_equiv_aut, brauerRestrict_eq_equiv_aut,
    ← map_mul]
  congr 1
  exact brauerRestrictAut_mul_of_inv hQ
    (fun q g ↦ coeff_conj_eq_of_mem_center hu q.val g)
    (fun q g ↦ coeff_conj_eq_of_mem_center hv q.val g)

/-- For a `p`-subgroup `Q ≤ G` in characteristic `p`, `brauerRestrict F Q` preserves all powers
of central elements `u ∈ Z(F[G])`. -/
theorem brauerRestrict_pow {p : ℕ} [Fact p.Prime] {F G : Type*} [CommRing F] [CharP F p]
    [Group G] [Finite G] {Q : Subgroup G} (hQ : IsPGroup p Q) {u : F[G]}
    (hu : u ∈ Subalgebra.center F F[G]) (k : ℕ) :
    brauerRestrict F Q (u ^ k) = (brauerRestrict F Q u) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, brauerRestrict_mul hQ (Subalgebra.pow_mem _ hu m) hu, ih]

/-- The **Brauer homomorphism** on the center: for a `p`-subgroup `Q ≤ G` over a commutative ring
`F` of characteristic `p`, the bundled `F`-algebra homomorphism
`Z(F[G]) →ₐ[F] Z(F[C_G(Q)])`. -/
noncomputable def brauerRestrictCenterAlgHom (F : Type*) {p : ℕ} [Fact p.Prime]
    [CommRing F] [CharP F p] {G : Type*} [Group G] [Finite G] (Q : Subgroup G)
    (hQ : IsPGroup p Q) :
    Subalgebra.center F F[G] →ₐ[F] Subalgebra.center F F[Subgroup.centralizer (Q : Set G)] where
  toFun z := ⟨brauerRestrict F Q z.val, brauerRestrict_mem_center Q z.property⟩
  map_one' := Subtype.ext (brauerRestrict_one Q)
  map_mul' u v := Subtype.ext (brauerRestrict_mul hQ u.property v.property)
  map_zero' := Subtype.ext (brauerRestrict_zero Q)
  map_add' u v := Subtype.ext (brauerRestrict_add Q u.val v.val)
  commutes' r := Subtype.ext (by
    change brauerRestrict F Q (algebraMap F F[G] r) =
      algebraMap F F[Subgroup.centralizer (Q : Set G)] r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      brauerRestrict_smul, brauerRestrict_one])

theorem brauerRestrictCenterAlgHom_def (F : Type*) {p : ℕ} [Fact p.Prime]
    [CommRing F] [CharP F p] {G : Type*} [Group G] [Finite G] (Q : Subgroup G)
    (hQ : IsPGroup p Q) (z : Subalgebra.center F F[G]) :
    brauerRestrictCenterAlgHom F Q hQ z =
      ⟨brauerRestrict F Q z.val, brauerRestrict_mem_center Q z.property⟩ := rfl

@[simp, grind =]
theorem coe_brauerRestrictCenterAlgHom_apply (F : Type*) {p : ℕ} [Fact p.Prime]
    [CommRing F] [CharP F p] {G : Type*} [Group G] [Finite G] (Q : Subgroup G)
    (hQ : IsPGroup p Q) (z : Subalgebra.center F F[G]) :
    (brauerRestrictCenterAlgHom F Q hQ z : F[Subgroup.centralizer (Q : Set G)]) =
      brauerRestrict F Q z.val := rfl

/-- For a `p`-subgroup `Q ≤ G` in characteristic `p`, `brauerRestrict F Q` sends central
idempotents of `F[G]` to central idempotents of `F[C_G(Q)]`. -/
theorem brauerRestrict_mem_centralIdempotents {p : ℕ} [Fact p.Prime] {F G : Type*}
    [CommRing F] [CharP F p] [Group G] [Finite G] {Q : Subgroup G} (hQ : IsPGroup p Q)
    {e : F[G]} (he : e ∈ TauCeti.centralIdempotents F[G]) :
    brauerRestrict F Q e ∈ TauCeti.centralIdempotents F[Subgroup.centralizer (Q : Set G)] := by
  rcases TauCeti.mem_centralIdempotents.mp he with ⟨heid, hcent⟩
  have hz : e ∈ Subalgebra.center F F[G] :=
    Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp hcent)
  refine TauCeti.mem_centralIdempotents.mpr ⟨?_, ?_⟩
  · change brauerRestrict F Q e * brauerRestrict F Q e = brauerRestrict F Q e
    rw [← brauerRestrict_mul hQ hz hz, heid.eq]
  · exact Subring.mem_center_iff.mpr
      (Subalgebra.mem_center_iff.mp (brauerRestrict_mem_center Q hz))

/-- For a `p`-subgroup `Q ≤ G` in characteristic `p`, `brauerRestrict F Q` preserves augmentation on
central elements `z ∈ Z(F[G])`. -/
theorem augmentation_brauerRestrict {p : ℕ} [Fact p.Prime] {F G : Type*} [CommRing F]
    [CharP F p] [Group G] [Finite G] {Q : Subgroup G} (hQ : IsPGroup p Q) {z : F[G]}
    (hz : z ∈ Subalgebra.center F F[G]) :
    MonoidAlgebra.augmentation F (Subgroup.centralizer (Q : Set G))
        (brauerRestrict F Q z) =
      MonoidAlgebra.augmentation F G z := by
  rw [brauerRestrict_eq_equiv_aut]
  have haug_dom :
      MonoidAlgebra.augmentation F (Subgroup.centralizer (Q : Set G))
        (brauerRestrictEquiv F Q (brauerRestrictAut F (Subgroup.conjAction Q) z)) =
      MonoidAlgebra.augmentation F (MulAut.fixedSubgroup (Subgroup.conjAction Q))
        (brauerRestrictAut F (Subgroup.conjAction Q) z) := by
    induction brauerRestrictAut F (Subgroup.conjAction Q) z using
        MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g r => simp [brauerRestrictEquiv]
  rw [haug_dom]
  exact augmentation_brauerRestrictAut_of_inv hQ (fun q g ↦ coeff_conj_eq_of_mem_center hz q.val g)

end BrauerRestrictSubgroup

/-! ### 3. Transitivity, Conjugation Equivariance, and Relative-Trace Annihilation -/

end MonoidAlgebra

namespace Subgroup

section CentralizerMaps

/-- Conjugation action of `N_G(R)` on `C_G(R)`. -/
noncomputable def normalizerConjAut {G : Type*} [Group G] (R : Subgroup G) :
    Subgroup.normalizer (R : Set G) →* MulAut (Subgroup.centralizer (R : Set G)) where
  toFun n :=
    { toFun := fun c ↦ ⟨n.val * c.val * n.val⁻¹, by
        rw [Subgroup.mem_centralizer_iff]
        intro r hr
        have hr' : n.val⁻¹ * r * n.val ∈ R := by
          have := (Subgroup.mem_normalizer_iff.mp
            ((Subgroup.normalizer (R : Set G)).inv_mem n.property) r).mp hr
          simpa using this
        have hc := c.property (n.val⁻¹ * r * n.val) hr'
        calc r * (n.val * c.val * n.val⁻¹) =
            n.val * ((n.val⁻¹ * r * n.val) * c.val) * n.val⁻¹ := by group
          _ = n.val * (c.val * (n.val⁻¹ * r * n.val)) * n.val⁻¹ := by rw [← hc]
          _ = (n.val * c.val * n.val⁻¹) * r := by group⟩
      invFun := fun c ↦ ⟨n.val⁻¹ * c.val * n.val, by
        rw [Subgroup.mem_centralizer_iff]
        intro r hr
        have hr' : n.val * r * n.val⁻¹ ∈ R := (Subgroup.mem_normalizer_iff.mp n.property r).mp hr
        have hc := c.property (n.val * r * n.val⁻¹) hr'
        calc r * (n.val⁻¹ * c.val * n.val) =
            n.val⁻¹ * ((n.val * r * n.val⁻¹) * c.val) * n.val := by group
          _ = n.val⁻¹ * (c.val * (n.val * r * n.val⁻¹)) * n.val := by rw [← hc]
          _ = (n.val⁻¹ * c.val * n.val) * r := by group⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by
        change n.val * (a.val * b.val) * n.val⁻¹ =
            (n.val * a.val * n.val⁻¹) * (n.val * b.val * n.val⁻¹)
        group) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' m n := MulEquiv.ext fun c ↦ Subtype.ext (by
    change (m.val * n.val) * c.val * (m.val * n.val)⁻¹ = m.val * (n.val * c.val * n.val⁻¹) * m.val⁻¹
    group)

@[simp, grind =]
theorem coe_normalizerConjAut_apply {G : Type*} [Group G] (R : Subgroup G)
    (n : Subgroup.normalizer (R : Set G)) (c : Subgroup.centralizer (R : Set G)) :
    (normalizerConjAut R n c : G) = n.val * c.val * n.val⁻¹ := rfl

@[simp, grind =]
theorem coe_normalizerConjAut_symm_apply {G : Type*} [Group G] (R : Subgroup G)
    (n : Subgroup.normalizer (R : Set G)) (c : Subgroup.centralizer (R : Set G)) :
    ((normalizerConjAut R n).symm c : G) = n.val⁻¹ * c.val * n.val := rfl

/-- When `R ≤ Q` and `Q ≤ N_G(R)`, the fixed points of `Q` acting on `C_G(R)` via
`normalizerConjAut R` are canonically isomorphic to `C_G(Q)`. -/
def centralizerFixedEquivOfLe {G : Type*} [Group G] {R Q : Subgroup G}
    (hRQ : R ≤ Q) (hQN : Q ≤ Subgroup.normalizer (R : Set G)) :
    MulAut.fixedSubgroup ((normalizerConjAut R).comp (Subgroup.inclusion hQN)) ≃*
      Subgroup.centralizer (Q : Set G) where
  toFun c := ⟨c.val.val, by
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    have h := congrArg Subtype.val (c.property ⟨q, hq⟩)
    simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, coe_normalizerConjAut_apply] at h
    calc q * c.val.val = (q * c.val.val * q⁻¹) * q := by group
      _ = c.val.val * q := by rw [h]⟩
  invFun x := ⟨⟨x.val, fun r hr ↦ x.property r (hRQ hr)⟩, fun q ↦ Subtype.ext <| by
    simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, coe_normalizerConjAut_apply]
    have h := x.property q.val q.property
    calc q.val * x.val * q.val⁻¹ = (x.val * q.val) * q.val⁻¹ := by rw [← h]
      _ = x.val := by group⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem coe_centralizerFixedEquivOfLe_apply {G : Type*} [Group G] {R Q : Subgroup G}
    (hRQ : R ≤ Q) (hQN : Q ≤ Subgroup.normalizer (R : Set G))
    (c : MulAut.fixedSubgroup ((normalizerConjAut R).comp (Subgroup.inclusion hQN))) :
    (centralizerFixedEquivOfLe hRQ hQN c : G) = c.val.val := rfl

@[simp, grind =]
theorem coe_centralizerFixedEquivOfLe_symm_apply {G : Type*} [Group G] {R Q : Subgroup G}
    (hRQ : R ≤ Q) (hQN : Q ≤ Subgroup.normalizer (R : Set G))
    (x : Subgroup.centralizer (Q : Set G)) :
    ((centralizerFixedEquivOfLe hRQ hQN).symm x : G) = x.val := rfl

/-- When `K ≤ C_G(R)`, `C_{C_G(R)}(K)` is canonically isomorphic to `C_G(R ⊔ K)`. -/
def centralizerSupEquivOfLeCentralizer {G : Type*} [Group G] {R K : Subgroup G}
    (hK : K ≤ Subgroup.centralizer (R : Set G)) :
    Subgroup.centralizer (K.subgroupOf (Subgroup.centralizer (R : Set G)) :
        Set (Subgroup.centralizer (R : Set G))) ≃*
      Subgroup.centralizer ((R ⊔ K : Subgroup G) : Set G) where
  toFun c := ⟨c.val.val, by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    change x ∈ R ⊔ K at hx
    rw [← R.closure_eq, ← K.closure_eq, ← Subgroup.closure_union] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hr | hk
      · exact c.val.property y hr
      · exact congrArg Subtype.val (c.property ⟨y, hK hk⟩ hk)
    | one => simp
    | mul a b _ _ ha hb =>
      calc (a * b) * c.val.val = a * (b * c.val.val) := by group
        _ = a * (c.val.val * b) := by rw [hb]
        _ = (a * c.val.val) * b := by group
        _ = (c.val.val * a) * b := by rw [ha]
        _ = c.val.val * (a * b) := by group
    | inv a _ ha =>
      calc a⁻¹ * c.val.val = a⁻¹ * (c.val.val * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * c.val.val) * a⁻¹ := by rw [ha]
        _ = c.val.val * a⁻¹ := by group⟩
  invFun x := ⟨⟨x.val, fun r hr ↦ x.property r ((le_sup_left : R ≤
      R ⊔ K) hr)⟩, fun k hk ↦ Subtype.ext
    (x.property k.val ((le_sup_right : K ≤ R ⊔ K) hk))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem coe_centralizerSupEquivOfLeCentralizer_apply {G : Type*} [Group G] {R K : Subgroup G}
    (hK : K ≤ Subgroup.centralizer (R : Set G))
    (c : Subgroup.centralizer (K.subgroupOf (Subgroup.centralizer (R : Set G)) :
        Set (Subgroup.centralizer (R : Set G)))) :
    (centralizerSupEquivOfLeCentralizer hK c : G) = c.val.val := rfl

@[simp, grind =]
theorem coe_centralizerSupEquivOfLeCentralizer_symm_apply {G : Type*} [Group G] {R K : Subgroup G}
    (hK : K ≤ Subgroup.centralizer (R : Set G))
    (x : Subgroup.centralizer ((R ⊔ K : Subgroup G) : Set G)) :
    ((centralizerSupEquivOfLeCentralizer hK).symm x : G) = x.val := rfl

end CentralizerMaps

end Subgroup

namespace MonoidAlgebra

section TransitivityAndConjugation

/-- When `R ≤ Q`, coefficients of `brauerRestrict F Q z` agree with those of `brauerRestrict F R z`
on `C_G(Q) ≤ C_G(R)`. -/
theorem brauerRestrict_coeff_of_le {F G : Type*} [CommRing F] [Group G] [Finite G]
    {R Q : Subgroup G} (hRQ : R ≤ Q) (z : F[G]) (c : Subgroup.centralizer (Q : Set G)) :
    (brauerRestrict F Q z).coeff c =
      (brauerRestrict F R z).coeff ⟨c.val, Subgroup.centralizer_le hRQ c.property⟩ := by
  rw [brauerRestrict_coeff, brauerRestrict_coeff]

/-- **Transitivity of the Brauer homomorphism** across normalizer inclusions: if `R ≤ Q` and
`Q ≤ N_G(R)`, restricting from `G` to `C_G(R)` and then restricting along the conjugation action
of `Q` on `C_G(R)` identifies canonically with `brauerRestrict F Q`. -/
theorem brauerRestrict_trans {F G : Type*} [CommRing F] [Group G] [Finite G]
    {R Q : Subgroup G} (hRQ : R ≤ Q) (hQN : Q ≤ Subgroup.normalizer (R : Set G)) (z : F[G]) :
    MonoidAlgebra.domCongr F F (Subgroup.centralizerFixedEquivOfLe hRQ hQN)
        (brauerRestrictAut F ((Subgroup.normalizerConjAut R).comp (Subgroup.inclusion hQN))
          (brauerRestrict F R z)) =
      brauerRestrict F Q z := by
  ext c
  rw [MonoidAlgebra.coeff_domCongr, brauerRestrictAut_coeff, brauerRestrict_coeff,
    brauerRestrict_coeff]
  rfl

/-- **Transitivity of the Brauer homomorphism** across commuting subgroups: if `K ≤ C_G(R)`,
restricting from `G` to `C_G(R)` and then to `C_{C_G(R)}(K)` identifies canonically with
`brauerRestrict F (R ⊔ K)`. -/
theorem brauerRestrict_sup_of_le_centralizer {F G : Type*} [CommRing F] [Group G] [Finite G]
    {R K : Subgroup G} (hK : K ≤ Subgroup.centralizer (R : Set G)) (z : F[G]) :
    MonoidAlgebra.domCongr F F (Subgroup.centralizerSupEquivOfLeCentralizer hK)
        (brauerRestrict F (K.subgroupOf (Subgroup.centralizer (R : Set G)))
          (brauerRestrict F R z)) =
      brauerRestrict F (R ⊔ K) z := by
  ext c
  rw [MonoidAlgebra.coeff_domCongr, brauerRestrict_coeff, brauerRestrict_coeff,
    brauerRestrict_coeff]
  rfl

/-- **Conjugation equivariance of `brauerRestrict`**: for any `g : G`, `Q : Subgroup G`, and
`z : F[G]`, `brauerRestrict F (g Q g⁻¹) (TauCeti.conjRepresentation F G g z)` equals the transport
of `brauerRestrict F Q z` along `(MulAut.conj g).centralizerMap`. -/
theorem brauerRestrict_conj_smul {F G : Type*} [CommRing F] [Group G] [Finite G]
    (g : G) (Q : Subgroup G) (z : F[G]) :
    brauerRestrict F (MulAut.conj g • Q) (TauCeti.conjRepresentation F G g z) =
      MonoidAlgebra.domCongr F F
        ((MulAut.conj g).centralizerMap (Subgroup.coe_pointwise_smul (MulAut.conj g) Q).symm)
        (brauerRestrict F Q z) := by
  ext d
  rw [brauerRestrict_coeff, TauCeti.coeff_conjRepresentation, MonoidAlgebra.coeff_domCongr,
    brauerRestrict_coeff, MulEquiv.centralizerMap_symm_apply_coe, MulAut.conj_symm_apply]

/-- For central elements `z ∈ Z(F[G])`, `brauerRestrict F (g Q g⁻¹) z` equals the conjugation
transport of `brauerRestrict F Q z`. -/
theorem brauerRestrict_conj_of_mem_center {F G : Type*} [CommRing F] [Group G] [Finite G]
    (g : G) (Q : Subgroup G) {z : F[G]} (hz : z ∈ Subalgebra.center F F[G]) :
    brauerRestrict F (MulAut.conj g • Q) z =
      MonoidAlgebra.domCongr F F
        ((MulAut.conj g).centralizerMap (Subgroup.coe_pointwise_smul (MulAut.conj g) Q).symm)
        (brauerRestrict F Q z) := by
  have hgz : TauCeti.conjRepresentation F G g z = z := by
    rw [TauCeti.conjRepresentation_apply_eq_mul, Subalgebra.mem_center_iff.mp hz (of F G g),
      mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  simpa [hgz] using brauerRestrict_conj_smul g Q z

/-- **Brauer's trace-annihilation lemma**: if `Q ≤ P` is a `p`-subgroup not `P`-subconjugate
to `D ≤ P`, then `brauerRestrict F Q` vanishes on `TauCeti.relTraceIdeal F hDP`. -/
theorem brauerRestrict_eq_zero_of_mem_relTraceIdeal {p : ℕ} [Fact p.Prime] {F G : Type*}
    [CommRing F] [CharP F p] [Group G] [Finite G] {Q D P : Subgroup G} (hQ : IsPGroup p Q)
    (hQP : Q ≤ P) (hDP : D ≤ P) (hnot : ∀ g ∈ P, ¬ Q ≤ MulAut.conj g • D)
    {z : TauCeti.conjInvariants F P} (hz : z ∈ TauCeti.relTraceIdeal F hDP) :
    brauerRestrict F Q z.val = 0 := by
  classical
  let : Fintype (P ⧸ D.subgroupOf P) := Subgroup.fintypeQuotientOfFiniteIndex
  rcases (TauCeti.mem_relTraceIdeal_iff hDP).mp hz with ⟨a, rfl⟩
  ext c
  rw [brauerRestrict_coeff, coeff_zero, TauCeti.coeff_relTrace]
  let : MulAction Q (P ⧸ D.subgroupOf P) :=
    MulAction.compHom (P ⧸ D.subgroupOf P) (Subgroup.inclusion hQP)
  have hf_inv : ∀ (r : Q) (q : P ⧸ D.subgroupOf P),
      a.val.coeff ((Quotient.out (r • q) : P).val⁻¹ * c.val * (Quotient.out (r • q) : P).val) =
        a.val.coeff ((Quotient.out q : P).val⁻¹ * c.val * (Quotient.out q : P).val) := by
    intro r q
    have hrel : (Quotient.out (r • q) : P)⁻¹ * (Subgroup.inclusion hQP r * Quotient.out q) ∈
        D.subgroupOf P := by
      rw [← QuotientGroup.leftRel_apply]
      refine Quotient.exact ?_
      change QuotientGroup.mk (Quotient.out (r • q)) =
        QuotientGroup.mk (Subgroup.inclusion hQP r * Quotient.out q)
      rw [QuotientGroup.out_eq']
      exact congrArg (fun x : P ⧸ D.subgroupOf P ↦ Subgroup.inclusion hQP r • x)
        (QuotientGroup.out_eq' q).symm
    have hd : (Quotient.out (r • q) : P).val⁻¹ * (r.val * (Quotient.out q : P).val) ∈ D := hrel
    have hcr : r.val⁻¹ * c.val * r.val = c.val := by
      have hc := c.property r.val r.property
      calc r.val⁻¹ * c.val * r.val = r.val⁻¹ * (c.val * r.val) := by rw [mul_assoc]
        _ = r.val⁻¹ * (r.val * c.val) := by rw [← hc]
        _ = c.val := by group
    set d := (Quotient.out (r • q) : P).val⁻¹ * (r.val * (Quotient.out q : P).val)
    have heq : (Quotient.out (r • q) : P).val⁻¹ * c.val * (Quotient.out (r • q) : P).val =
        d * ((Quotient.out q : P).val⁻¹ * c.val * (Quotient.out q : P).val) * d⁻¹ := by
      calc (Quotient.out (r • q) : P).val⁻¹ * c.val * (Quotient.out (r • q) : P).val
          = (Quotient.out (r • q) : P).val⁻¹ * (r.val * (r.val⁻¹ * c.val * r.val) * r.val⁻¹) *
              (Quotient.out (r • q) : P).val := by group
        _ = (Quotient.out (r • q) : P).val⁻¹ * (r.val * c.val * r.val⁻¹) *
              (Quotient.out (r • q) : P).val := by rw [hcr]
        _ = d * ((Quotient.out q : P).val⁻¹ * c.val * (Quotient.out q : P).val) * d⁻¹ := by
            simp only [d]; group
    rw [heq]
    exact (TauCeti.mem_conjInvariants_iff_coeff.mp a.property) d hd _
  rw [hQ.sum_eq_sum_fixedPoints _ hf_inv]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  exfalso
  have hfix := (Finset.mem_filter.mp hq).2
  apply hnot (Quotient.out q).val (Quotient.out q).property
  intro r hr
  have hq_eq : (Subgroup.inclusion hQP ⟨r, hr⟩ • q : P ⧸ D.subgroupOf P) = q := hfix ⟨r, hr⟩
  have hmk : (QuotientGroup.mk (Subgroup.inclusion hQP ⟨r, hr⟩ * Quotient.out q) :
      P ⧸ D.subgroupOf P) = QuotientGroup.mk (Quotient.out q) := by
    calc (QuotientGroup.mk (Subgroup.inclusion hQP ⟨r, hr⟩ * Quotient.out q) :
            P ⧸ D.subgroupOf P)
        = Subgroup.inclusion hQP ⟨r, hr⟩ • QuotientGroup.mk (Quotient.out q) := rfl
      _ = Subgroup.inclusion hQP ⟨r, hr⟩ • q := by rw [QuotientGroup.out_eq']
      _ = q := hq_eq
      _ = QuotientGroup.mk (Quotient.out q) := (QuotientGroup.out_eq' q).symm
  have hmemD : (Quotient.out q : P).val⁻¹ * r * (Quotient.out q : P).val ∈ D := by
    have hinv := (D.subgroupOf P).inv_mem (QuotientGroup.eq.mp hmk)
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using hinv
  change r ∈ MulAut.conj (Quotient.out q).val • D
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  exact ⟨_, hmemD, by simp only [MulAut.smul_def, MulAut.conj_apply]; group⟩

end TransitivityAndConjugation

end MonoidAlgebra

/-! ### 4. The $p$-Singular Class Ideal -/

section BlockCornerNilpotency

/-- In the corner ring of a primitive idempotent of a commutative Artinian ring, every non-unit
is nilpotent. -/
theorem TauCeti.IsPrimitiveIdempotent.isNilpotent_corner_of_not_isUnit {A : Type*} [CommRing A]
    [IsArtinianRing A] {e : A} (he : TauCeti.IsPrimitiveIdempotent e)
    {c : he.isIdempotentElem.Corner} (hc : ¬ IsUnit c) : IsNilpotent c := by
  have : IsLocalRing he.isIdempotentElem.Corner := he.isLocalRing_corner
  have : Module.Finite A he.isIdempotentElem.Corner := he.isIdempotentElem.finite_corner
  have : IsArtinianRing he.isIdempotentElem.Corner := IsArtinianRing.of_finite A _
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal he.isIdempotentElem.Corner) :=
    (_root_.isArtinianRing_iff_isNilpotent_maximalIdeal _).mp inferInstance
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, ?_⟩
  have hcm : c ∈ IsLocalRing.maximalIdeal he.isIdempotentElem.Corner :=
    (IsLocalRing.mem_maximalIdeal _).mpr hc
  have hpow : c ^ n ∈ (IsLocalRing.maximalIdeal he.isIdempotentElem.Corner) ^ n :=
    Ideal.pow_mem_pow hcm n
  rwa [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at hpow

end BlockCornerNilpotency

namespace MonoidAlgebra

section PSingularClassIdeal

/-- The ideal of `Z(F[G])` supported on conjugacy classes whose size `[G : C_G(g)]` is divisible
by `p`. -/
def pSingularClassIdeal (p : ℕ) [Fact p.Prime] (F G : Type*) [Field F] [CharP F p]
    [Group G] [Finite G] : Ideal (Subalgebra.center F F[G]) where
  carrier := {z | ∀ g : G, z.val.coeff g ≠ 0 → p ∣ (Subgroup.centralizer ({g} : Set G)).index}
  zero_mem' g hg := absurd (by simp) hg
  add_mem' {a b} ha hb g hg := by
    have hcoeff : a.val.coeff g + b.val.coeff g ≠ 0 := by simpa using hg
    by_cases ha0 : a.val.coeff g = 0
    · rw [ha0, zero_add] at hcoeff; exact hb g hcoeff
    · exact ha g ha0
  smul_mem' a {b} hb z hz := by
    classical
    have : Fintype G := Fintype.ofFinite G
    change (a.val * b.val).coeff z ≠ 0 at hz
    let Cz := Subgroup.centralizer ({z} : Set G)
    obtain ⟨S⟩ : Nonempty (Sylow p Cz) := inferInstance
    let S' : Subgroup G := S.map Cz.subtype
    have hS'_p : IsPGroup p S' := S.isPGroup.map Cz.subtype
    let : MulAction S' G := MulAction.compHom G (Subgroup.conjAction S')
    have hS'_fix_z : ∀ s : S', s.val * z * s.val⁻¹ = z := fun ⟨s, hs⟩ ↦ by
      rcases hs with ⟨⟨x, hx⟩, _, rfl⟩
      have hxz : z * x = x * z := hx z rfl
      calc x * z * x⁻¹ = (z * x) * x⁻¹ := by rw [← hxz]
        _ = z := by group
    have hinv : ∀ (s : S') (g : G),
        a.val.coeff (s • g) * b.val.coeff ((s • g)⁻¹ * z) =
            a.val.coeff g * b.val.coeff (g⁻¹ * z) := by
      intro s g
      change a.val.coeff (s.val * g * s.val⁻¹) * b.val.coeff ((s.val * g * s.val⁻¹)⁻¹ * z) =
        a.val.coeff g * b.val.coeff (g⁻¹ * z)
      have h1 : (s.val * g * s.val⁻¹)⁻¹ * z = s.val * (g⁻¹ * z) * s.val⁻¹ := by
        calc (s.val * g * s.val⁻¹)⁻¹ * z = s.val * g⁻¹ * s.val⁻¹ * (s.val * z * s.val⁻¹) := by
              rw [hS'_fix_z s]; group
          _ = s.val * (g⁻¹ * z) * s.val⁻¹ := by group
      rw [coeff_conj_eq_of_mem_center a.property s.val g, h1,
        coeff_conj_eq_of_mem_center b.property s.val (g⁻¹ * z)]
    rw [coeff_mul_group_eq_sum, hS'_p.sum_eq_sum_fixedPoints _ hinv] at hz
    obtain ⟨g, hg_mem, hg_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hfix_g := (Finset.mem_filter.mp hg_mem).2
    have hb_ne : b.val.coeff (g⁻¹ * z) ≠ 0 := right_ne_zero_of_mul hg_ne
    have hpw : p ∣ (Subgroup.centralizer ({g⁻¹ * z} : Set G)).index := hb (g⁻¹ * z) hb_ne
    have hS'_le_Cw : S' ≤ Subgroup.centralizer ({g⁻¹ * z} : Set G) := by
      intro s hs
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      have hsg : s * g * s⁻¹ = g := hfix_g ⟨s, hs⟩
      have hsz : s * z * s⁻¹ = z := hS'_fix_z ⟨s, hs⟩
      have hsw : s * (g⁻¹ * z) * s⁻¹ = g⁻¹ * z := by
        calc s * (g⁻¹ * z) * s⁻¹ = (s * g * s⁻¹)⁻¹ * (s * z * s⁻¹) := by group
          _ = g⁻¹ * z := by rw [hsg, hsz]
      calc (g⁻¹ * z) * s = (s * (g⁻¹ * z) * s⁻¹) * s := by rw [hsw]
        _ = s * (g⁻¹ * z) := by group
    have hS'_card : Nat.card S' = Nat.card S :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ Cz.subtype_injective).symm.toEquiv
    have hS'_dvd_Cw : Nat.card S ∣ Nat.card (Subgroup.centralizer ({g⁻¹ * z} : Set G)) := by
      rw [← hS'_card]
      exact Subgroup.card_dvd_of_le hS'_le_Cw
    have hCz_mul := Subgroup.card_mul_index Cz
    have hCw_mul := Subgroup.card_mul_index (Subgroup.centralizer ({g⁻¹ * z} : Set G))
    have hS_mul := Subgroup.card_mul_index (S : Subgroup Cz)
    have hS_ndvd : ¬ p ∣ (S : Subgroup Cz).index := S.not_dvd_index
    by_contra hCz_ndvd
    have hp_ndvd_prod : ¬ p ∣ (S : Subgroup Cz).index * Cz.index :=
      (Fact.out : p.Prime).not_dvd_mul hS_ndvd hCz_ndvd
    have hG_eq : Nat.card S * ((S : Subgroup Cz).index * Cz.index) = Nat.card G := by
      rw [← mul_assoc, hS_mul, hCz_mul]
    obtain ⟨q, hq⟩ := hS'_dvd_Cw
    obtain ⟨r, hr⟩ := hpw
    have hG_eq2 : Nat.card S * (q * (p * r)) = Nat.card G := by
      calc Nat.card S * (q * (p * r)) = (Nat.card S * q) * (p * r) := by ring
        _ = Nat.card (Subgroup.centralizer ({g⁻¹ * z} : Set G)) *
              (Subgroup.centralizer ({g⁻¹ * z} : Set G)).index := by rw [← hq, ← hr]
        _ = Nat.card G := hCw_mul
    have heq_cancel : (S : Subgroup Cz).index * Cz.index = q * (p * r) :=
      mul_left_cancel₀ Nat.card_pos.ne' (hG_eq.trans hG_eq2.symm)
    exact hp_ndvd_prod ⟨q * r, by rw [heq_cancel]; ring⟩

theorem pSingularClassIdeal_def (p : ℕ) [Fact p.Prime] (F G : Type*) [Field F] [CharP F p]
    [Group G] [Finite G] :
    (pSingularClassIdeal p F G : Set (Subalgebra.center F F[G])) =
      {z | ∀ g : G, z.val.coeff g ≠ 0 → p ∣ (Subgroup.centralizer ({g} : Set G)).index} := rfl

@[simp, grind =]
theorem mem_pSingularClassIdeal_iff {p : ℕ} [Fact p.Prime] {F G : Type*} [Field F] [CharP F p]
    [Group G] [Finite G] {z : Subalgebra.center F F[G]} :
    z ∈ pSingularClassIdeal p F G ↔
      ∀ g : G, z.val.coeff g ≠ 0 → p ∣ (Subgroup.centralizer ({g} : Set G)).index := Iff.rfl

variable {p : ℕ} [Fact p.Prime] {F G : Type*} [Field F] [CharP F p] [Group G] [Finite G]

/-- Every element of `pSingularClassIdeal p F G` has augmentation `0`. -/
theorem augmentation_eq_zero_of_mem_pSingularClassIdeal {z : Subalgebra.center F F[G]}
    (hz : z ∈ pSingularClassIdeal p F G) :
    MonoidAlgebra.augmentation F G z.val = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [augmentation_eq_sum_coeff_of_fintype]
  let Ω := MulAction.orbitRel.Quotient (ConjAct G) G
  have : Fintype Ω := Fintype.ofFinite Ω
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : G ↦ (⟦a⟧ : Ω))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  obtain ⟨g, rfl⟩ := Quotient.exists_rep ω
  set S := Finset.univ.filter (fun a : G ↦ (⟦a⟧ : Ω) = ⟦g⟧)
  have hmemS : ∀ a : G, a ∈ S ↔ a ∈ MulAction.orbit (ConjAct G) g := fun a ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.eq (r := MulAction.orbitRel (ConjAct G) G)
  have hconst : ∀ a ∈ S, z.val.coeff a = z.val.coeff g := fun a ha ↦ by
    obtain ⟨x, rfl⟩ := (hmemS a).mp ha
    change z.val.coeff (ConjAct.ofConjAct x * g * (ConjAct.ofConjAct x)⁻¹) = z.val.coeff g
    exact coeff_conj_eq_of_mem_center z.property (ConjAct.ofConjAct x) g
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  by_cases hg0 : z.val.coeff g = 0
  · rw [hg0, mul_zero]
  · have hpdvd : p ∣ (Subgroup.centralizer ({g} : Set G)).index := hz g hg0
    have hstab_equiv :
        MulAction.stabilizer (ConjAct G) g ≃ Subgroup.centralizer ({g} : Set G) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.ofConjAct x, by
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          have hxg : ConjAct.ofConjAct x * g * (ConjAct.ofConjAct x)⁻¹ = g := hx
          calc g * ConjAct.ofConjAct x
              = (ConjAct.ofConjAct x * g * (ConjAct.ofConjAct x)⁻¹) * ConjAct.ofConjAct x := by
                rw [hxg]
            _ = ConjAct.ofConjAct x * g := by group⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.toConjAct x, by
          change x * g * x⁻¹ = g
          have h := hx g rfl
          calc x * g * x⁻¹ = (g * x) * x⁻¹ := by rw [← h]
            _ = g := by group⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
    have hstab_idx : (MulAction.stabilizer (ConjAct G) g).index =
        (Subgroup.centralizer ({g} : Set G)).index := by
      have h1 := Subgroup.card_mul_index (MulAction.stabilizer (ConjAct G) g)
      have h2 := Subgroup.card_mul_index (Subgroup.centralizer ({g} : Set G))
      have hG_eq : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
      rw [Nat.card_congr hstab_equiv, hG_eq] at h1
      exact mul_left_cancel₀ Nat.card_pos.ne' (h1.trans h2.symm)
    have hScard : S.card = (Subgroup.centralizer ({g} : Set G)).index := by
      have heq : (S : Set G) = MulAction.orbit (ConjAct G) g := Set.ext hmemS
      have h1 : S.card = Nat.card (MulAction.orbit (ConjAct G) g) := by
        rw [← heq, Nat.card_eq_fintype_card]; simp
      rw [h1, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) g)]
      exact hstab_idx
    obtain ⟨q, hq⟩ := hpdvd
    rw [hScard, hq, Nat.cast_mul, CharP.cast_eq_zero F p, zero_mul, zero_mul]

/-- Multiplying any element `z ∈ pSingularClassIdeal p F G` by `principalBlockIdempotent F G`
yields a nilpotent element. -/
theorem isNilpotent_mul_principalBlockIdempotent_of_mem_pSingularClassIdeal
    {z : Subalgebra.center F F[G]} (hz : z ∈ pSingularClassIdeal p F G) :
    IsNilpotent (principalBlockIdempotent F G * z.val) := by
  set b₀ := principalBlockIdempotent F G
  have hb₀ : Ring.IsBlockIdempotent b₀ := isBlockIdempotent_principalBlockIdempotent F G
  let e : Subalgebra.center F F[G] :=
    ⟨b₀, Subalgebra.mem_center_iff.mpr
      (Subring.mem_center_iff.mp (TauCeti.mem_centralIdempotents.mp hb₀.mem_centralIdempotents).2)⟩
  have he_idem : IsIdempotentElem e := Subtype.ext hb₀.isIdempotentElem.eq
  have he_prim : TauCeti.IsPrimitiveIdempotent e := by
    refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq he_idem
      (fun h ↦ hb₀.ne_zero (congrArg Subtype.val h)) fun f hf hef _ ↦ ?_
    have hf_cent : f.val ∈ TauCeti.centralIdempotents F[G] :=
      TauCeti.mem_centralIdempotents.mpr
        ⟨congrArg Subtype.val hf.eq,
          Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp f.property)⟩
    have hfb : f.val * b₀ = f.val := by
      have h1 := congrArg Subtype.val hef
      exact (Subalgebra.mem_center_iff.mp f.property b₀).symm.trans h1
    rcases hb₀.mul_eq_zero_or_eq hf_cent with h0 | h1
    · exact Or.inl (Subtype.ext (hfb.symm.trans h0))
    · exact Or.inr (Subtype.ext (hfb.symm.trans h1))
  have : IsArtinianRing (Subalgebra.center F F[G]) := TauCeti.isArtinianRing_center_monoidAlgebra
  let c : he_prim.isIdempotentElem.Corner :=
    ⟨e * z, (Subsemigroup.mem_corner_iff he_prim.isIdempotentElem).mpr
      ⟨by rw [← mul_assoc, he_prim.isIdempotentElem.eq],
       by rw [mul_comm e z, mul_assoc, he_prim.isIdempotentElem.eq, mul_comm z e]⟩⟩
  have hc_not_unit : ¬ IsUnit c := by
    rintro ⟨u, hu⟩
    have hmul : (c * (u⁻¹ : Units _).val).val.val = b₀ := by
      have h1 : (c * (u⁻¹ : Units _).val : he_prim.isIdempotentElem.Corner) = 1 := by
        rw [← hu]; exact Units.mul_inv u
      exact congrArg (fun x : he_prim.isIdempotentElem.Corner ↦ x.val.val) h1
    have haug := congrArg (MonoidAlgebra.augmentation F G) hmul
    rw [augmentation_principalBlockIdempotent] at haug
    have hmul_val : (c * (u⁻¹ : Units _).val).val.val =
        b₀ * z.val * (u⁻¹ : Units _).val.val.val := rfl
    rw [hmul_val, map_mul, map_mul, augmentation_eq_zero_of_mem_pSingularClassIdeal hz,
      mul_zero, zero_mul] at haug
    exact zero_ne_one haug
  obtain ⟨n, hn⟩ := he_prim.isNilpotent_corner_of_not_isUnit hc_not_unit
  refine ⟨n + 1, ?_⟩
  have hpow_val : ∀ k : ℕ, 1 ≤ k → (c ^ k).val.val = (b₀ * z.val) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; rw [pow_one, pow_one]; rfl
      · rw [pow_succ, pow_succ, ← ih (by omega)]; rfl
  have h0 : (c ^ (n + 1)).val.val = 0 := by
    rw [pow_succ, hn, zero_mul]; rfl
  rwa [hpow_val (n + 1) (Nat.succ_pos n)] at h0

end PSingularClassIdeal

end MonoidAlgebra

/-! ### 5. $p$-Nilpotency of Sylow Centralizers -/

namespace Sylow

/-- If `P` is a Sylow `p`-subgroup of a finite group `G`, then `C_G(P)` is `p`-nilpotent. -/
theorem isPNilpotent_centralizer {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (P : Sylow p G) : Group.IsPNilpotent p (Subgroup.centralizer (P : Set G)) := by
  set C := Subgroup.centralizer (P : Set G)
  let Z : Subgroup C := (P : Subgroup G).subgroupOf C
  have hZ_p : IsPGroup p Z := fun ⟨⟨x, _⟩, hxP⟩ ↦ by
    obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hxP⟩
    have hval : x ^ p ^ k = 1 := by
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hval
  have hZ_sylow : ∀ Q : Subgroup C, IsPGroup p Q → Z ≤ Q → Q ≤ Z := fun Q hQ _ ↦ by
    let Q' : Subgroup G := Q.map C.subtype
    have hQ'_p : IsPGroup p Q' := hQ.map C.subtype
    have hcomm : ∀ x ∈ (P : Subgroup G), ∀ y ∈ Q', x * y = y * x := by
      rintro x hx _ ⟨⟨y, hyC⟩, -, rfl⟩
      exact hyC x hx
    have hmul_sub : ∀ a b : G, a ∈ (P : Subgroup G) → b ∈ Q' →
        ∃ k : ℕ, (a * b) ^ (p ^ k) = 1 := fun a b ha hb ↦ by
      obtain ⟨k₁, hk₁⟩ := P.isPGroup ⟨a, ha⟩
      obtain ⟨k₂, hk₂⟩ := hQ'_p ⟨b, hb⟩
      have ha1 : a ^ p ^ k₁ = 1 := by
        simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk₁
      have hb1 : b ^ p ^ k₂ = 1 := by
        simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk₂
      refine ⟨max k₁ k₂, ?_⟩
      rw [Commute.mul_pow (hcomm a ha b hb)]
      obtain ⟨r₁, hr₁⟩ := Nat.pow_dvd_pow p (le_max_left k₁ k₂)
      obtain ⟨r₂, hr₂⟩ := Nat.pow_dvd_pow p (le_max_right k₁ k₂)
      have ha' : a ^ p ^ max k₁ k₂ = 1 := by rw [hr₁, pow_mul, ha1, one_pow]
      have hb' : b ^ p ^ max k₁ k₂ = 1 := by rw [hr₂, pow_mul, hb1, one_pow]
      rw [ha', hb', one_mul]
    let PQ : Subgroup G :=
      { carrier := {g : G | ∃ a ∈ (P : Subgroup G), ∃ b ∈ Q', a * b = g}
        one_mem' := ⟨1, P.one_mem, 1, Q'.one_mem, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, P.mul_mem ha₁ ha₂, b₁ * b₂, Q'.mul_mem hb₁ hb₂, ?_⟩
          calc (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by simp only [mul_assoc]
            _ = a₁ * (b₁ * a₂) * b₂ := by rw [hcomm a₂ ha₂ b₁ hb₁]
            _ = (a₁ * b₁) * (a₂ * b₂) := by simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨a⁻¹, P.inv_mem ha, b⁻¹, Q'.inv_mem hb, ?_⟩
          rw [mul_inv_rev, ← hcomm a⁻¹ (P.inv_mem ha) b⁻¹ (Q'.inv_mem hb)] }
    have hPQ_p : IsPGroup p PQ := fun ⟨g, a, ha, b, hb, hab⟩ ↦ by
      obtain ⟨k, hk⟩ := hmul_sub a b ha hb
      exact ⟨k, Subtype.ext (by simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one, ← hab])⟩
    have hP_le_PQ : (P : Subgroup G) ≤ PQ := fun a ha ↦ ⟨a, ha, 1, Q'.one_mem, mul_one a⟩
    have hQ'_le_PQ : Q' ≤ PQ := fun b hb ↦ ⟨1, P.one_mem, b, hb, one_mul b⟩
    have hQ'_le_P : Q' ≤ P := hQ'_le_PQ.trans (P.maximal_isPGroup.le_of_ge hPQ_p hP_le_PQ)
    intro ⟨x, hxC⟩ hxQ
    exact hQ'_le_P ⟨⟨x, hxC⟩, hxQ, rfl⟩
  let S : Sylow p C :=
    { toSubgroup := Z
      maximal_isPGroup := ⟨hZ_p, fun Q hQ hZQ ↦ hZ_sylow Q hQ hZQ⟩ }
  have hS_cent : Subgroup.normalizer (S : Set C) ≤ Subgroup.centralizer (S : Set C) :=
    fun ⟨_, hgC⟩ _ ⟨x, _⟩ hxS ↦ Subtype.ext (hgC x hxS)
  have hcomp : (MonoidHom.transferSylow S hS_cent).ker.IsComplement' (S : Subgroup C) :=
    MonoidHom.ker_transferSylow_isComplement' S hS_cent
  set N := (MonoidHom.transferSylow S hS_cent).ker
  have hN_ndvd : ¬ p ∣ Nat.card N := by
    rw [← hcomp.index_eq_card]
    exact S.not_dvd_index
  have hN_pi : IsPiGroup ({p}ᶜ : Set ℕ) N := by
    rw [isPiGroup_iff_prime_dvd_card]
    intro q _ hqdvd hqp
    rw [Set.mem_singleton_iff] at hqp
    exact hN_ndvd (hqp ▸ hqdvd)
  obtain ⟨hN_eq, hQ_p⟩ :=
    Group.eq_piCore_of_normal_of_isComplement'_sylow (Fact.out : p.Prime) hN_pi hcomp
  exact Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hQ_p.of_equiv (QuotientGroup.quotientMulEquivOfEq hN_eq))

end Sylow

/-! ### 6. `[Nontrivial]` Positive and Negative Witnesses -/

namespace MonoidAlgebra

section Witnesses

/-- Positive `[Nontrivial]` witness: for `G = Multiplicative (ZMod 3)` at `p = 3` and `Q = ⊤`
(`IsPGroup 3 Q`), `brauerRestrict (ZMod 3) Q` is multiplicative on `Z((ZMod 3)[G])` and preserves
augmentation. -/
theorem brauerRestrict_zmod_three_multiplicative_zmod_three_witness :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      IsPGroup 3 (⊤ : Subgroup (Multiplicative (ZMod 3))) ∧
      (∀ u, u ∈ Subalgebra.center (ZMod 3) (ZMod 3)[Multiplicative (ZMod 3)] →
        ∀ v, v ∈ Subalgebra.center (ZMod 3) (ZMod 3)[Multiplicative (ZMod 3)] →
        brauerRestrict (ZMod 3) ⊤ (u * v) =
          brauerRestrict (ZMod 3) ⊤ u * brauerRestrict (ZMod 3) ⊤ v) ∧
      (∀ z ∈ Subalgebra.center (ZMod 3) (ZMod 3)[Multiplicative (ZMod 3)],
        MonoidAlgebra.augmentation (ZMod 3)
          (Subgroup.centralizer ((⊤ : Subgroup (Multiplicative (ZMod 3))) :
            Set (Multiplicative (ZMod 3)))) (brauerRestrict (ZMod 3) ⊤ z) =
          MonoidAlgebra.augmentation (ZMod 3) (Multiplicative (ZMod 3)) z) := by
  have hnt : Nontrivial (Multiplicative (ZMod 3)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hp : IsPGroup 3 (⊤ : Subgroup (Multiplicative (ZMod 3))) := by
    rw [IsPGroup.iff_card]
    refine ⟨1, ?_⟩
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 3,
      pow_one]
  refine ⟨hnt, hp, fun u hu v hv ↦ brauerRestrict_mul hp hu hv,
    fun z hz ↦ augmentation_brauerRestrict hp hz⟩

/-- Negative `[Nontrivial]` sharpness witness for `IsPGroup p Q`: on `Equiv.Perm (Fin 3)` over
`ZMod 3` (`p = 3`), the non-`3`-subgroup `Q = ⊤` admits a central element `z ∈ Z((ZMod 3)[S_3])`
(the sum of the two `3`-cycles) for which `brauerRestrict (ZMod 3) ⊤` fails both multiplicativity
and augmentation preservation. -/
theorem brauerRestrict_not_mul_and_not_augmentation_perm_fin_three_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ IsPGroup 3 (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∧
      ∃ z ∈ Subalgebra.center (ZMod 3) (ZMod 3)[Equiv.Perm (Fin 3)],
        brauerRestrict (ZMod 3) ⊤ (z * z) ≠
          brauerRestrict (ZMod 3) ⊤ z * brauerRestrict (ZMod 3) ⊤ z ∧
        MonoidAlgebra.augmentation (ZMod 3)
          (Subgroup.centralizer ((⊤ : Subgroup (Equiv.Perm (Fin 3))) :
            Set (Equiv.Perm (Fin 3)))) (brauerRestrict (ZMod 3) ⊤ z) ≠
          MonoidAlgebra.augmentation (ZMod 3) (Equiv.Perm (Fin 3)) z := by
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := inferInstance
  have hnot3 : ¬ IsPGroup 3 (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
    intro hp
    obtain ⟨k, hk⟩ := hp.exists_card_eq
    have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
      rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [hcard] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · omega
    · have h2 : 2 ∣ 6 := by decide
      have h2p : 2 ∣ 3 ^ k := hk ▸ h2
      exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2p) (by decide)
  let c₁ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  let c₂ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
  let f : Equiv.Perm (Fin 3) → ZMod 3 := fun g ↦ if g = c₁ ∨ g = c₂ then 1 else 0
  have hf_conj : ∀ g x : Equiv.Perm (Fin 3), f (g * x * g⁻¹) = f x := by
    decide
  let z := centralElemOfConjInv f hf_conj
  have hcent_one : ∀ c : Equiv.Perm (Fin 3),
      (∀ q : Equiv.Perm (Fin 3), q * c = c * q) → c = 1 := by decide
  have hf1 : f 1 = 0 := by decide
  have hz_br : brauerRestrict (ZMod 3) ⊤ z.val = 0 := by
    ext ⟨c, hc⟩
    have hc1 : c = 1 := hcent_one c fun q ↦ hc q (Subgroup.mem_top q)
    rw [brauerRestrict_coeff, centralElemOfConjInv_coeff, coeff_zero]
    change f c = 0
    rw [hc1, hf1]
  have hz_sq_one : (z.val * z.val).coeff 1 = 2 := by
    rw [coeff_mul_group_eq_sum]
    simp only [z, centralElemOfConjInv_coeff, mul_one]
    decide
  have hz_aug : MonoidAlgebra.augmentation (ZMod 3) (Equiv.Perm (Fin 3)) z.val = 2 := by
    rw [augmentation_eq_sum_coeff_of_fintype]
    simp only [z, centralElemOfConjInv_coeff]
    decide
  refine ⟨hnt, hnot3, z.val, z.property, ?_, ?_⟩
  · intro heq
    have hcoeff := congrArg (fun w ↦ w.coeff (1 : Subgroup.centralizer
      ((⊤ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))))) heq
    rw [brauerRestrict_coeff, OneMemClass.coe_one, hz_sq_one, hz_br, zero_mul, coeff_zero] at hcoeff
    exact absurd hcoeff (by decide)
  · rw [hz_br, map_zero, hz_aug]
    decide

end Witnesses

end MonoidAlgebra
