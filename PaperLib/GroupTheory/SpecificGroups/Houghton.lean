module

public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Houghton's Groups of Eventually Translating Ray Permutations

This module develops the permutation-group-theoretic foundations of Houghton's groups
$\mathcal{G}_n \le \mathrm{Sym}(X_n)$ ($n \in \mathbb{N}$) acting on the disjoint union
$X_n = \mathrm{Fin}\,n \times \mathbb{N}$ of $n$ countably infinite rays:

1. **Ray carrier, eventual ray shifts, and shift homomorphism**: `HoughtonRaySet n := Fin n × ℕ`
   and `houghtonRaySetEquivPnat`, the eventual ray-shift predicate `Equiv.Perm.IsEventuallyRayShift`
   over `ℤ`, `HoughtonGroup n`, the additive shift homomorphism `HoughtonGroup.shiftAddHom`
   (`HoughtonGroup.shift`), its normal finitary kernel `HoughtonGroup.finitarySubgroup`, and the
   zero-sum balance `HoughtonGroup.sum_shift_eq_zero`.
2. **Degenerate degrees and finitary torsion / non-finite generation**: torsion of finitary
   permutations (`Equiv.Perm.isOfFinOrder_of_mem_finitary`), non-finite generation of
   `Equiv.Perm.finitary α` on infinite types (`Equiv.Perm.not_fg_finitary`), triviality of
   `HoughtonGroup 0`, `HoughtonGroup.houghtonGroup_one_eq_finitary`, and
   `HoughtonGroup.not_fg_houghtonGroup_one`.
3. **Standard ray generators and Lee's finite generation theorem ($n \ge 2$)**: ray-shift
   generators `HoughtonGroup.gen`, origin swap `HoughtonGroup.beta`, generating finset
   `HoughtonGroup.genFinset`, Lee's theorem `HoughtonGroup.closure_genFinset_eq_top`,
   `HoughtonGroup.fg_houghtonGroup`, and surjectivity of `HoughtonGroup.shift` onto the zero-sum
   hyperplane.
4. **Transitivity, basepoint stabilizer $H_n$, and self-similarity isomorphism**: right ray action
   `HoughtonGroup.rayRightAct` and `MulAction (HoughtonGroup n)ᵐᵒᵖ (HoughtonRaySet n)`, basepoint
   `HoughtonGroup.basepoint`, stabilizer `HoughtonGroup.baseStabilizer`, transitivity of
   `HoughtonGroup n` and $2$-transitivity of `Equiv.Perm.finitary` on distinct pairs, two-orbit
   decomposition and complement transitivity of `baseStabilizer n`, stabilizer shift generators
   `HoughtonGroup.stabilizerGen`, and the shift-preserving self-similarity isomorphism
   `HoughtonGroup.baseStabilizerMulEquiv`.

## Main declarations

- `HoughtonRaySet`, `houghtonRaySetEquivPnat`
- `Equiv.Perm.IsEventuallyRayShift`, `Equiv.Perm.isEventuallyRayShift_iff_exists_finset`,
  `Equiv.Perm.isEventuallyRayShift_iff_exists_nat_bound`, `Equiv.Perm.IsEventuallyRayShift.unique`
- `Equiv.Perm.isOfFinOrder_of_mem_finitary`, `Equiv.Perm.not_fg_finitary`,
  `Equiv.Perm.exists_mem_finitary_apply_pair_eq`
- `HoughtonGroup`, `HoughtonGroup.shift`, `HoughtonGroup.shiftAddHom`,
  `HoughtonGroup.sum_shift_eq_zero`, `HoughtonGroup.exists_shift_eq_of_sum_eq_zero`,
  `HoughtonGroup.finitarySubgroup`, `HoughtonGroup.mem_finitary_iff_shift_eq_zero`,
  `HoughtonGroup.houghtonGroup_lt_top`
- `HoughtonGroup.houghtonGroup_zero_eq_top`, `HoughtonGroup.houghtonGroup_one_eq_finitary`,
  `HoughtonGroup.not_fg_houghtonGroup_one`
- `HoughtonGroup.gen`, `HoughtonGroup.beta`, `HoughtonGroup.genFinset`,
  `HoughtonGroup.commutator_gen_zero_one`, `HoughtonGroup.closure_genFinset_eq_top`,
  `HoughtonGroup.fg_houghtonGroup`
- `HoughtonGroup.rayRightAct`, `HoughtonGroup.basepoint`, `HoughtonGroup.baseStabilizer`,
  `HoughtonGroup.orbit_baseStabilizer_eq`, `HoughtonGroup.stabilizerGen`,
  `HoughtonGroup.exists_mem_baseStabilizer_shift_eq`,
  `HoughtonGroup.surjective_shift_zero_baseStabilizer_two`,
  `HoughtonGroup.baseStabilizerMulEquiv`, `HoughtonGroup.shift_baseStabilizerMulEquiv`
-/

public section

/-! ### 1. Finitary permutation torsion, non-finite generation, and pair transitivity -/

namespace Equiv.Perm

section FinitaryGeneral

variable {α : Type*}

/-- Every finitary permutation of an arbitrary type `α` has finite order in `Equiv.Perm α`. -/
theorem isOfFinOrder_of_mem_finitary {σ : Perm α} (hσ : σ ∈ finitary α) :
    IsOfFinOrder σ := by
  have hfin : {x : α | σ x ≠ x}.Finite :=
    (mem_finitary.mp hσ).subset fun x hx ↦ by simpa [MulAction.mem_fixedBy, smul_def] using hx
  set S : _root_.Set α := {x : α | σ x ≠ x}
  let _ : Fintype S := hfin.fintype
  let σS : Perm S :=
    { toFun := fun x ↦ ⟨σ x.val, fun h ↦ x.property (σ.injective h)⟩
      invFun := fun x ↦ ⟨σ⁻¹ x.val, fun h ↦ x.property (by have h' := congrArg σ h; simpa using h')⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.val) }
  obtain ⟨d, hd_pos, hd_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σS)
  have hpowS : ∀ (k : ℕ) (x : S), (σ ^ k) x.val = ((σS ^ k) x).val := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl
  have hpowCompl : ∀ (k : ℕ) {x : α}, x ∉ S → (σ ^ k) x = x := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro x hx; rw [pow_succ', Perm.mul_apply, ih hx, not_not.mp hx]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd_pos, Equiv.ext fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · have hval := hpowS d ⟨x, hx⟩; rw [hd_eq] at hval; exact hval
  · exact hpowCompl d hx

/-- Every element of the subgroup `Equiv.Perm.finitary α` has finite order. -/
theorem isOfFinOrder_finitary (σ : finitary α) : IsOfFinOrder σ :=
  Submonoid.isOfFinOrder_coe.mp (isOfFinOrder_of_mem_finitary σ.property)

/-- On any infinite type `α`, `Equiv.Perm.finitary α` is not finitely generated. -/
theorem not_fg_finitary [Infinite α] : ¬ Group.FG (finitary α) := by
  intro hfg
  rcases Group.fg_iff.mp hfg with ⟨S, hS_gen, hS_fin⟩
  let U : _root_.Set α := ⋃ g ∈ S, {x : α | (g : Perm α) x ≠ x}
  have hU_fin : U.Finite := hS_fin.biUnion fun g _ ↦
    (mem_finitary.mp g.property).subset fun x hx ↦ by simpa [MulAction.mem_fixedBy,
      smul_def] using hx
  let H : Subgroup (finitary α) :=
    { carrier := {g : finitary α | {x : α | (g : Perm α) x ≠ x} ⊆ U}
      one_mem' := by simp
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ x hx ↦ by
        by_contra hxU
        have h₂ : (g₂ : Perm α) x = x := by_contra fun h ↦ hxU (hg₂ h)
        have h₁ : (g₁ : Perm α) x = x := by_contra fun h ↦ hxU (hg₁ h)
        exact hx ((congrArg (⇑(g₁ : Perm α)) h₂).trans h₁)
      inv_mem' := fun {g} hg x hx ↦ hg fun hgx ↦ hx
        ((congrArg (⇑(g : Perm α)⁻¹) hgx).symm.trans ((g : Perm α).symm_apply_apply x)) }
  have hle : Subgroup.closure S ≤ H :=
    (Subgroup.closure_le H).mpr fun g hg _ hx ↦ _root_.Set.mem_biUnion hg hx
  rw [hS_gen] at hle
  obtain ⟨a, -, haU⟩ := _root_.Set.infinite_univ.exists_notMem_finite hU_fin
  obtain ⟨b, -, hbU⟩ := _root_.Set.infinite_univ.exists_notMem_finite (hU_fin.insert a)
  have hab : a ≠ b := fun h ↦ hbU (h ▸ _root_.Set.mem_insert a U)
  classical
  let τ : finitary α := ⟨Equiv.swap a b, mem_finitary.mpr finite_compl_fixedBy_swap⟩
  have ha_moved : a ∈ {x : α | (τ : Perm α) x ≠ x} := by
    change Equiv.swap a b a ≠ a; rw [Equiv.swap_apply_left]; exact hab.symm
  exact haU (hle (Subgroup.mem_top τ) ha_moved)

/-- `Equiv.Perm.finitary α` acts pretransitively on any type `α`. -/
instance instIsPretransitiveFinitary (α : Type*) : MulAction.IsPretransitive (finitary α) α where
  exists_smul_eq x y := by
    classical
    exact ⟨⟨Equiv.swap x y, mem_finitary.mpr finite_compl_fixedBy_swap⟩, Equiv.swap_apply_left x y⟩

/-- **2-transitivity of `Equiv.Perm.finitary`**: for any distinct pairs `x ≠ y` and `x' ≠ y'` in
`α`, there exists a finitary permutation mapping `x ↦ x'` and `y ↦ y'`. -/
theorem exists_mem_finitary_apply_pair_eq {x y x' y' : α} (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    ∃ σ ∈ finitary α, σ x = x' ∧ σ y = y' := by
  classical
  let τ₁ : Perm α := Equiv.swap x x'
  let τ₂ : Perm α := Equiv.swap (τ₁ y) y'
  have hx'ne : x' ≠ τ₁ y := fun h ↦ hxy (τ₁.injective ((Equiv.swap_apply_left x x').trans h))
  refine ⟨τ₂ * τ₁, Subgroup.mul_mem _ (mem_finitary.mpr finite_compl_fixedBy_swap)
    (mem_finitary.mpr finite_compl_fixedBy_swap), ?_, Equiv.swap_apply_left (τ₁ y) y'⟩
  change τ₂ (τ₁ x) = x'
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx'ne hx'y']

end FinitaryGeneral

end Equiv.Perm

/-! ### 2. The $n$-ray carrier and eventual ray translations -/

/-- The $n$-ray set $X_n = \mathrm{Fin}\,n \times \mathbb{N}$ on which Houghton's group of
degree $n$ acts by permutations. -/
abbrev HoughtonRaySet (n : ℕ) : Type := Fin n × ℕ

/-- Canonical coordinate successor bijection between `HoughtonRaySet n = Fin n × ℕ` and
`Fin n × ℕ+`. -/
def houghtonRaySetEquivPnat (n : ℕ) : HoughtonRaySet n ≃ Fin n × ℕ+ where
  toFun x := (x.1, ⟨x.2 + 1, Nat.succ_pos x.2⟩)
  invFun y := (y.1, (y.2 : ℕ) - 1)
  left_inv x := by ext <;> simp
  right_inv y := Prod.ext rfl (Subtype.ext (Nat.sub_add_cancel y.2.pos))

/-- Definitional formula for `houghtonRaySetEquivPnat`. -/
theorem houghtonRaySetEquivPnat_def (n : ℕ) (x : HoughtonRaySet n) :
    houghtonRaySetEquivPnat n x = (x.1, ⟨x.2 + 1, Nat.succ_pos x.2⟩) := by rfl

@[simp, grind =]
theorem houghtonRaySetEquivPnat_apply (n : ℕ) (i : Fin n) (m : ℕ) :
    houghtonRaySetEquivPnat n (i, m) = (i, ⟨m + 1, Nat.succ_pos m⟩) := by rfl

@[simp, grind =]
theorem houghtonRaySetEquivPnat_symm_apply (n : ℕ) (i : Fin n) (k : ℕ+) :
    (houghtonRaySetEquivPnat n).symm (i, k) = (i, (k : ℕ) - 1) := by rfl

namespace Equiv.Perm

/-- A permutation `σ : Equiv.Perm (HoughtonRaySet n)` is an **eventual ray shift** with shift
vector `t : Fin n → ℤ` if outside a finite subset of `HoughtonRaySet n`, `σ` preserves the ray
index and translates the `ℕ`-coordinate by `t x.1` in `ℤ`. -/
def IsEventuallyRayShift {n : ℕ} (σ : Perm (HoughtonRaySet n)) (t : Fin n → ℤ) : Prop :=
  {x : HoughtonRaySet n | ¬ ((σ x).1 = x.1 ∧ ((σ x).2 : ℤ) = (x.2 : ℤ) + t x.1)}.Finite

/-- Definitional unfolding of `Equiv.Perm.IsEventuallyRayShift`. -/
theorem isEventuallyRayShift_def {n : ℕ} (σ : Perm (HoughtonRaySet n)) (t : Fin n → ℤ) :
    σ.IsEventuallyRayShift t ↔
      {x : HoughtonRaySet n | ¬ ((σ x).1 = x.1 ∧ ((σ x).2 : ℤ) = (x.2 : ℤ) + t x.1)}.Finite := by
  rfl

/-- `Finset`-exceptional-set characterization of `Equiv.Perm.IsEventuallyRayShift`. -/
theorem isEventuallyRayShift_iff_exists_finset {n : ℕ} {σ : Perm (HoughtonRaySet n)}
    {t : Fin n → ℤ} :
    σ.IsEventuallyRayShift t ↔
      ∃ K : Finset (HoughtonRaySet n),
        ∀ x ∉ K, (σ x).1 = x.1 ∧ ((σ x).2 : ℤ) = (x.2 : ℤ) + t x.1 := by
  rw [isEventuallyRayShift_def]
  refine ⟨fun h ↦ ⟨h.toFinset, fun x hx ↦ not_not.mp (by rwa [h.mem_toFinset] at hx)⟩, ?_⟩
  rintro ⟨K, hK⟩
  exact K.finite_toSet.subset fun x hx ↦ by
    rw [Finset.mem_coe]; by_contra hxK; exact hx (hK x hxK)

/-- Uniform raywise tail threshold characterization of `Equiv.Perm.IsEventuallyRayShift`. -/
theorem isEventuallyRayShift_iff_exists_nat_bound {n : ℕ} {σ : Perm (HoughtonRaySet n)}
    {t : Fin n → ℤ} :
    σ.IsEventuallyRayShift t ↔
      ∃ M : ℕ, ∀ (i : Fin n) (m : ℕ),
        M ≤ m → (σ (i, m)).1 = i ∧ ((σ (i, m)).2 : ℤ) = (m : ℤ) + t i := by
  rw [isEventuallyRayShift_iff_exists_finset]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨(K.image Prod.snd).sup id + 1, fun i m hm ↦ hK (i, m) fun him ↦ ?_⟩
    have hle : m ≤ (K.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd him)
    omega
  · rintro ⟨M, hM⟩
    exact ⟨Finset.univ ×ˢ Finset.range M, fun ⟨i, m⟩ hx ↦ hM i m (by simpa using hx)⟩

/-- **Uniqueness of the ray-shift vector**: a permutation of `HoughtonRaySet n` admits at most one
shift vector `t : Fin n → ℤ`. -/
theorem IsEventuallyRayShift.unique {n : ℕ} {σ : Perm (HoughtonRaySet n)}
    {t₁ t₂ : Fin n → ℤ} (h₁ : σ.IsEventuallyRayShift t₁) (h₂ : σ.IsEventuallyRayShift t₂) :
    t₁ = t₂ := by
  obtain ⟨M₁, hM₁⟩ := isEventuallyRayShift_iff_exists_nat_bound.mp h₁
  obtain ⟨M₂, hM₂⟩ := isEventuallyRayShift_iff_exists_nat_bound.mp h₂
  funext i
  have ha := (hM₁ i (max M₁ M₂) (le_max_left M₁ M₂)).2
  have hb := (hM₂ i (max M₁ M₂) (le_max_right M₁ M₂)).2
  omega

@[simp, grind =]
theorem isEventuallyRayShift_one_iff {n : ℕ} {t : Fin n → ℤ} :
    (1 : Perm (HoughtonRaySet n)).IsEventuallyRayShift t ↔ t = 0 :=
  ⟨fun h ↦ h.unique (by simp [IsEventuallyRayShift]),
    fun h ↦ by subst h; simp [IsEventuallyRayShift]⟩

theorem isEventuallyRayShift_one (n : ℕ) :
    (1 : Perm (HoughtonRaySet n)).IsEventuallyRayShift 0 :=
  isEventuallyRayShift_one_iff.mpr rfl

/-- Eventual ray shift with shift `0` is equivalent to membership in `Equiv.Perm.finitary`. -/
@[simp, grind =]
theorem isEventuallyRayShift_zero_iff {n : ℕ} {σ : Perm (HoughtonRaySet n)} :
    σ.IsEventuallyRayShift 0 ↔ σ ∈ finitary (HoughtonRaySet n) := by
  rw [isEventuallyRayShift_def, mem_finitary]
  have heq :
      {x : HoughtonRaySet n |
          ¬ ((σ x).1 = x.1 ∧ ((σ x).2 : ℤ) = (x.2 : ℤ) + (0 : Fin n → ℤ) x.1)} =
        (MulAction.fixedBy (HoughtonRaySet n) σ)ᶜ := by
    ext ⟨i, m⟩; simp [MulAction.mem_fixedBy, Equiv.Perm.smul_def, Prod.ext_iff]
  rw [heq]

/-- Composition of eventual ray shifts adds their shift vectors. -/
theorem IsEventuallyRayShift.mul {n : ℕ} {σ τ : Perm (HoughtonRaySet n)}
    {t s : Fin n → ℤ} (hσ : σ.IsEventuallyRayShift t) (hτ : τ.IsEventuallyRayShift s) :
    (σ * τ).IsEventuallyRayShift (t + s) := by
  rw [isEventuallyRayShift_def] at hσ hτ ⊢
  refine (hτ.union (hσ.preimage τ.injective.injOn)).subset fun x hx ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hnot
  have hxτ := not_not.mp hnot.1
  have hxσ := not_not.mp hnot.2
  refine hx ⟨by simp [Perm.mul_apply, hxσ.1, hxτ.1], ?_⟩
  simp only [Perm.mul_apply, Pi.add_apply]
  rw [hxσ.2, hxτ.2, hxτ.1]; omega

/-- Inversion of an eventual ray shift negates its shift vector. -/
theorem IsEventuallyRayShift.inv {n : ℕ} {σ : Perm (HoughtonRaySet n)}
    {t : Fin n → ℤ} (hσ : σ.IsEventuallyRayShift t) :
    σ⁻¹.IsEventuallyRayShift (-t) := by
  rw [isEventuallyRayShift_def] at hσ ⊢
  refine (hσ.image σ).subset fun y hy ↦ ?_
  by_contra hnot
  have hxnot :
      σ⁻¹ y ∉
        {x : HoughtonRaySet n | ¬ ((σ x).1 = x.1 ∧ ((σ x).2 : ℤ) = (x.2 : ℤ) + t x.1)} :=
    fun hx ↦ hnot ⟨σ⁻¹ y, hx, σ.apply_symm_apply y⟩
  have hx := not_not.mp hxnot
  have hy_eq : σ (σ⁻¹ y) = y := σ.apply_symm_apply y
  rw [hy_eq] at hx
  have hty : t (σ⁻¹ y).1 = t y.1 := congrArg t hx.1.symm
  refine hy ⟨hx.1.symm, ?_⟩
  simp only [Pi.neg_apply]; omega

end Equiv.Perm

/-! ### 3. Houghton's group $\mathcal{G}_n$, shift homomorphism, kernel, and zero-sum law -/

/-- **Houghton's group** $\mathcal{G}_n \le \mathrm{Perm}(X_n)$: the subgroup of permutations of
`HoughtonRaySet n` that act eventually as a translation along each of the $n$ rays. -/
def HoughtonGroup (n : ℕ) : Subgroup (Equiv.Perm (HoughtonRaySet n)) where
  carrier := {σ | ∃ t : Fin n → ℤ, σ.IsEventuallyRayShift t}
  one_mem' := ⟨0, Equiv.Perm.isEventuallyRayShift_one n⟩
  mul_mem' := by rintro _ _ ⟨t, ht⟩ ⟨s, hs⟩; exact ⟨t + s, ht.mul hs⟩
  inv_mem' := by rintro _ ⟨t, ht⟩; exact ⟨-t, ht.inv⟩

theorem mem_houghtonGroup_iff {n : ℕ} {σ : Equiv.Perm (HoughtonRaySet n)} :
    σ ∈ HoughtonGroup n ↔ ∃ t : Fin n → ℤ, σ.IsEventuallyRayShift t := by rfl

namespace HoughtonGroup

/-- The unique ray-shift vector $t(\sigma) \in \mathbb{Z}^n$ of $\sigma \in \mathcal{G}_n$. -/
noncomputable def shift {n : ℕ} (σ : HoughtonGroup n) : Fin n → ℤ :=
  (mem_houghtonGroup_iff.mp σ.property).choose

/-- Definitional characterization of `HoughtonGroup.shift`. -/
theorem shift_def {n : ℕ} (σ : HoughtonGroup n) :
    shift σ = (mem_houghtonGroup_iff.mp σ.property).choose := by rfl

/-- Every element `σ : HoughtonGroup n` is an eventual ray shift with shift vector `shift σ`. -/
@[simp]
theorem isEventuallyRayShift_shift {n : ℕ} (σ : HoughtonGroup n) :
    (σ : Equiv.Perm (HoughtonRaySet n)).IsEventuallyRayShift (shift σ) :=
  (mem_houghtonGroup_iff.mp σ.property).choose_spec

/-- `shift σ = t` holds if and only if `σ` is an eventual ray shift with vector `t`. -/
theorem shift_eq_iff {n : ℕ} {σ : HoughtonGroup n} {t : Fin n → ℤ} :
    shift σ = t ↔ (σ : Equiv.Perm (HoughtonRaySet n)).IsEventuallyRayShift t :=
  ⟨fun h ↦ h ▸ isEventuallyRayShift_shift σ, fun h ↦ (isEventuallyRayShift_shift σ).unique h⟩

@[simp, grind =]
theorem shift_one {n : ℕ} : shift (1 : HoughtonGroup n) = 0 :=
  shift_eq_iff.mpr (Equiv.Perm.isEventuallyRayShift_one n)

@[simp, grind =]
theorem shift_mul {n : ℕ} (σ τ : HoughtonGroup n) : shift (σ * τ) = shift σ + shift τ :=
  shift_eq_iff.mpr ((isEventuallyRayShift_shift σ).mul (isEventuallyRayShift_shift τ))

@[simp, grind =]
theorem shift_inv {n : ℕ} (σ : HoughtonGroup n) : shift σ⁻¹ = -shift σ :=
  shift_eq_iff.mpr (isEventuallyRayShift_shift σ).inv

@[simp, grind =]
theorem shift_div {n : ℕ} (σ τ : HoughtonGroup n) : shift (σ / τ) = shift σ - shift τ := by
  rw [div_eq_mul_inv, shift_mul, shift_inv, sub_eq_add_neg]

@[simp, grind =]
theorem shift_pow {n : ℕ} (σ : HoughtonGroup n) (k : ℕ) : shift (σ ^ k) = k • shift σ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', shift_mul, ih, succ_nsmul']

@[simp, grind =]
theorem shift_zpow {n : ℕ} (σ : HoughtonGroup n) (k : ℤ) : shift (σ ^ k) = k • shift σ := by
  cases k with
  | ofNat m => simp [Int.ofNat_eq_natCast]
  | negSucc m => simp [negSucc_zsmul]

/-- The ray-shift homomorphism packaged as an additive group homomorphism
`Additive (HoughtonGroup n) →+ (Fin n → ℤ)`. -/
noncomputable def shiftAddHom (n : ℕ) : Additive (HoughtonGroup n) →+ (Fin n → ℤ) where
  toFun x := shift (Additive.toMul x)
  map_zero' := shift_one
  map_add' x y := shift_mul (Additive.toMul x) (Additive.toMul y)

/-- Definitional evaluation of `HoughtonGroup.shiftAddHom`. -/
theorem shiftAddHom_def (n : ℕ) (x : Additive (HoughtonGroup n)) :
    shiftAddHom n x = shift (Additive.toMul x) := by rfl

@[simp, grind =]
theorem shiftAddHom_ofMul {n : ℕ} (σ : HoughtonGroup n) :
    shiftAddHom n (Additive.ofMul σ) = shift σ := by rfl

/-- Every finitary permutation of `HoughtonRaySet n` belongs to `HoughtonGroup n`. -/
theorem finitary_le_houghtonGroup (n : ℕ) :
    Equiv.Perm.finitary (HoughtonRaySet n) ≤ HoughtonGroup n := fun _ hσ ↦
  mem_houghtonGroup_iff.mpr ⟨0, Equiv.Perm.isEventuallyRayShift_zero_iff.mpr hσ⟩

/-- The normal subgroup of finitary permutations inside `HoughtonGroup n`. -/
def finitarySubgroup (n : ℕ) : Subgroup (HoughtonGroup n) :=
  (Equiv.Perm.finitary (HoughtonRaySet n)).comap (HoughtonGroup n).subtype

theorem finitarySubgroup_def (n : ℕ) :
    finitarySubgroup n =
      (Equiv.Perm.finitary (HoughtonRaySet n)).comap (HoughtonGroup n).subtype := by rfl

@[simp, grind =]
theorem mem_finitarySubgroup_iff {n : ℕ} {σ : HoughtonGroup n} :
    σ ∈ finitarySubgroup n ↔
      (σ : Equiv.Perm (HoughtonRaySet n)) ∈ Equiv.Perm.finitary (HoughtonRaySet n) := by rfl

/-- `HoughtonGroup.finitarySubgroup n` is a normal subgroup of `HoughtonGroup n`. -/
instance instNormalFinitarySubgroup (n : ℕ) : (finitarySubgroup n).Normal where
  conj_mem σ hσ g := by
    rw [mem_finitarySubgroup_iff, ← Equiv.Perm.isEventuallyRayShift_zero_iff,
      ← shift_eq_iff] at hσ ⊢
    rw [shift_mul, shift_mul, shift_inv, hσ, add_zero, add_neg_cancel]

/-- **Kernel characterization of `shift`**: an element of `HoughtonGroup n` is finitary iff
`shift σ = 0`. -/
theorem mem_finitary_iff_shift_eq_zero {n : ℕ} {σ : HoughtonGroup n} :
    (σ : Equiv.Perm (HoughtonRaySet n)) ∈ Equiv.Perm.finitary (HoughtonRaySet n) ↔
      shift σ = 0 := by
  rw [← Equiv.Perm.isEventuallyRayShift_zero_iff, shift_eq_iff]

/-- Subgroup-level kernel characterization: `σ ∈ finitarySubgroup n ↔ shift σ = 0`. -/
theorem mem_finitarySubgroup_iff_shift_eq_zero {n : ℕ} {σ : HoughtonGroup n} :
    σ ∈ finitarySubgroup n ↔ shift σ = 0 :=
  mem_finitary_iff_shift_eq_zero

/-- Every element of `HoughtonGroup n` whose underlying permutation is finitary has finite order. -/
theorem isOfFinOrder_of_mem_finitary {n : ℕ} {σ : HoughtonGroup n}
    (hσ : (σ : Equiv.Perm (HoughtonRaySet n)) ∈ Equiv.Perm.finitary (HoughtonRaySet n)) :
    IsOfFinOrder σ :=
  Submonoid.isOfFinOrder_coe.mp (Equiv.Perm.isOfFinOrder_of_mem_finitary hσ)

/-- **Zero-sum balance of ray shifts**: for every `σ : HoughtonGroup n`,
$\sum_{i=0}^{n-1} t_i(\sigma) = 0$. -/
theorem sum_shift_eq_zero {n : ℕ} (σ : HoughtonGroup n) :
    ∑ i : Fin n, shift σ i = 0 := by
  obtain ⟨K₁, hK₁⟩ :=
    Equiv.Perm.isEventuallyRayShift_iff_exists_finset.mp (isEventuallyRayShift_shift σ)
  obtain ⟨K₂, hK₂⟩ :=
    Equiv.Perm.isEventuallyRayShift_iff_exists_finset.mp (isEventuallyRayShift_shift σ⁻¹)
  rw [shift_inv] at hK₂
  let N₀ : ℕ :=
    (K₁.sup fun x ↦ ((σ : Equiv.Perm (HoughtonRaySet n)) x).2 + 1) +
      (K₂.sup fun y ↦ (((σ⁻¹ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) y).2 + 1)
  let M : ℕ := N₀ + ∑ i : Fin n, (shift σ i).natAbs
  have hMN₀ : N₀ ≤ M := Nat.le_add_right N₀ _
  have hMt_nonneg : ∀ i : Fin n, (N₀ : ℤ) ≤ (M : ℤ) + shift σ i := fun i ↦ by
    have hi_le : (shift σ i).natAbs ≤ ∑ j : Fin n, (shift σ j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (shift σ j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    dsimp only [M]; omega
  let B : Finset (HoughtonRaySet n) := Finset.univ ×ˢ Finset.range M
  let rowFinset : Fin n → Finset (HoughtonRaySet n) := fun i ↦
    (Finset.range ((M : ℤ) + shift σ i).toNat).map ⟨fun k ↦ (i, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let C : Finset (HoughtonRaySet n) := Finset.univ.biUnion rowFinset
  have hmem_C : ∀ y : HoughtonRaySet n, y ∈ C ↔ (y.2 : ℤ) < (M : ℤ) + shift σ y.1 := by
    rintro ⟨i, k⟩
    simp only [C, rowFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_range]
    have h0 := hMt_nonneg i
    refine ⟨?_, fun hk ↦ ⟨i, k, by omega, rfl⟩⟩
    rintro ⟨j, m, hm, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
  have hcard_eq : B.card = C.card := by
    refine Finset.card_bij (fun x _ ↦ (σ : Equiv.Perm (HoughtonRaySet n)) x)
      (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ (σ : Equiv.Perm (HoughtonRaySet n)).injective h)
      (fun y hy ↦ ⟨((σ⁻¹ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) y, ?_, by simp⟩)
    · rw [hmem_C]
      simp only [B, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hx
      by_cases hxK : x ∈ K₁
      · have hsup := Finset.le_sup (f := fun z ↦ ((σ : Equiv.Perm (HoughtonRaySet n)) z).2 + 1) hxK
        have hltN : (((σ : Equiv.Perm (HoughtonRaySet n)) x).2 : ℤ) < (N₀ : ℤ) := by
          dsimp only [N₀]; omega
        exact lt_of_lt_of_le hltN (hMt_nonneg _)
      · obtain ⟨h1, h2⟩ := hK₁ x hxK; rw [h2, h1]; omega
    · simp only [B, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      rw [hmem_C] at hy
      by_cases hyK : y ∈ K₂
      · have hsup := Finset.le_sup
          (f := fun z ↦ (((σ⁻¹ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) z).2 + 1) hyK
        dsimp only [N₀] at hMN₀ ⊢; omega
      · obtain ⟨_, h2⟩ := hK₂ y hyK; simp only [Pi.neg_apply] at h2; omega
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint rowFinset := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
    rintro z hzi hzj; simp only [rowFinset, Finset.mem_map] at hzi hzj
    rcases hzi with ⟨_, _, rfl⟩; rcases hzj with ⟨_, _, heq⟩
    exact hij (Prod.mk.inj heq).1.symm
  have hcard_C : (C.card : ℤ) = ∑ i : Fin n, ((M : ℤ) + shift σ i) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [rowFinset, Finset.card_map, Finset.card_range]
    have h0 := hMt_nonneg i; omega
  have hZ : (n : ℤ) * (M : ℤ) = ∑ i : Fin n, ((M : ℤ) + shift σ i) := by
    have hcard_B : (B.card : ℤ) = (n : ℤ) * (M : ℤ) := by simp [B]
    rw [← hcard_B, ← hcard_C]; exact congrArg Nat.cast hcard_eq
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hZ
  omega

/-! ### 4. Degenerate cases $n = 0, 1$, properness, and instances -/

/-- At degree `0`, `HoughtonGroup 0` is the whole trivial symmetric group `⊤`. -/
@[simp, grind =]
theorem houghtonGroup_zero_eq_top : HoughtonGroup 0 = ⊤ := by
  ext σ
  simp only [mem_houghtonGroup_iff, Subgroup.mem_top, iff_true]
  exact ⟨0, Equiv.Perm.isEventuallyRayShift_def _ _ |>.mpr (Set.toFinite _)⟩

/-- `HoughtonGroup 0` has a unique element. -/
instance instUniqueZero : Unique (HoughtonGroup 0) where
  default := 1
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- When `n ≤ 1`, every element of `HoughtonGroup n` has shift vector `0`. -/
theorem shift_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (σ : HoughtonGroup n) :
    shift σ = 0 := by
  funext i; have hi := i.isLt; have hn1 : n = 1 := by omega
  subst hn1
  have hsum := sum_shift_eq_zero σ
  rw [Fin.sum_univ_one] at hsum
  rwa [Subsingleton.elim i 0]

/-- **Degenerate degree $n = 1$**: `HoughtonGroup 1` coincides with
`Equiv.Perm.finitary (HoughtonRaySet 1)`. -/
@[simp, grind =]
theorem houghtonGroup_one_eq_finitary :
    HoughtonGroup 1 = Equiv.Perm.finitary (HoughtonRaySet 1) :=
  le_antisymm (fun σ hσ ↦ mem_finitary_iff_shift_eq_zero.mpr
    (shift_eq_zero_of_le_one le_rfl ⟨σ, hσ⟩)) (finitary_le_houghtonGroup 1)

/-- Every element of `HoughtonGroup 1` has finite order. -/
theorem isOfFinOrder_houghtonGroup_one (σ : HoughtonGroup 1) : IsOfFinOrder σ :=
  isOfFinOrder_of_mem_finitary (by rw [← houghtonGroup_one_eq_finitary]; exact σ.property)

/-- For `[NeZero n]`, `HoughtonRaySet n` is infinite. -/
instance instInfiniteRaySet (n : ℕ) [NeZero n] : Infinite (HoughtonRaySet n) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩; infer_instance

/-- **Failure of finite generation at degree $1$**: `HoughtonGroup 1` is not finitely generated. -/
theorem not_fg_houghtonGroup_one : ¬ Group.FG (HoughtonGroup 1) := by
  intro hfg
  rcases Group.fg_iff.mp hfg with ⟨S, hS, hS_fin⟩
  let e : HoughtonGroup 1 ≃* Equiv.Perm.finitary (HoughtonRaySet 1) :=
    MulEquiv.subgroupCongr houghtonGroup_one_eq_finitary
  refine Equiv.Perm.not_fg_finitary (α := HoughtonRaySet 1)
    (Group.fg_iff.mpr ⟨⇑e.toMonoidHom '' S, ?_, hS_fin.image _⟩)
  rw [← MonoidHom.map_closure, hS]
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
  exact ⟨e.symm x, e.apply_symm_apply x⟩

/-- For `[NeZero n]`, `HoughtonGroup n` is infinite (hence also `[Nontrivial]`). -/
instance instInfinite (n : ℕ) [NeZero n] : Infinite (HoughtonGroup n) := by
  refine Infinite.of_injective
    (fun m : ℕ ↦ (⟨Equiv.swap (⟨0, NeZero.pos n⟩, 0) (⟨0, NeZero.pos n⟩, m + 1),
      finitary_le_houghtonGroup n (Equiv.Perm.mem_finitary.mpr finite_compl_fixedBy_swap)⟩ :
      HoughtonGroup n))
    fun m₁ m₂ hm ↦ ?_
  have heval := congrArg (fun g : HoughtonGroup n ↦
    ((g : Equiv.Perm (HoughtonRaySet n)) (⟨0, NeZero.pos n⟩, 0)).2) hm
  simp only [Equiv.swap_apply_left] at heval; omega

/-- Parity-swapping involution on ray `0` of `HoughtonRaySet n`, fixing all other rays pointwise. -/
private def rayZeroParitySwap (n : ℕ) : Equiv.Perm (HoughtonRaySet n) where
  toFun x := if x.1.val = 0 then (x.1, if x.2 % 2 = 0 then x.2 + 1 else x.2 - 1) else x
  invFun x := if x.1.val = 0 then (x.1, if x.2 % 2 = 0 then x.2 + 1 else x.2 - 1) else x
  left_inv x := by
    rcases x with ⟨i, m⟩; dsimp only; split_ifs <;> first | rfl | (ext <;> [rfl; omega])
  right_inv x := by
    rcases x with ⟨i, m⟩; dsimp only; split_ifs <;> first | rfl | (ext <;> [rfl; omega])

/-- Definitional formula for `HoughtonGroup.rayZeroParitySwap`. -/
private theorem rayZeroParitySwap_def (n : ℕ) (x : HoughtonRaySet n) :
    rayZeroParitySwap n x =
      if x.1.val = 0 then (x.1, if x.2 % 2 = 0 then x.2 + 1 else x.2 - 1) else x := by rfl

/-- For `[NeZero n]`, `rayZeroParitySwap n` does not belong to `HoughtonGroup n`. -/
private theorem rayZeroParitySwap_notMem (n : ℕ) [NeZero n] :
    rayZeroParitySwap n ∉ HoughtonGroup n := by
  intro hmem
  rcases mem_houghtonGroup_iff.mp hmem with ⟨t, ht⟩
  obtain ⟨M, hM⟩ := Equiv.Perm.isEventuallyRayShift_iff_exists_nat_bound.mp ht
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have heven := (hM i₀ (2 * M) (by omega)).2
  have hodd := (hM i₀ (2 * M + 1) (by omega)).2
  simp only [rayZeroParitySwap_def, i₀, ↓reduceIte] at heven hodd
  split_ifs at heven hodd <;> omega

/-- For `[NeZero n]`, `HoughtonGroup n` is a strictly proper subgroup of
`Equiv.Perm (HoughtonRaySet n)`. -/
theorem houghtonGroup_lt_top (n : ℕ) [NeZero n] : HoughtonGroup n < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦ rayZeroParitySwap_notMem n (h ▸ Subgroup.mem_top _)

/-! ### 5. Standard ray generators and Lee's finite generation theorem ($n \ge 2$) -/

/-- Existence of `r : Fin (n - 1)` implies `0 < n`. -/
theorem pos_of_fin_pred {n : ℕ} (r : Fin (n - 1)) : 0 < n := by have := r.isLt; omega

/-- Existence of `r : Fin (n - 1)` implies `r.1 + 1 < n`. -/
theorem succ_lt_of_fin_pred {n : ℕ} (r : Fin (n - 1)) : r.val + 1 < n := by have := r.isLt; omega

/-- Underlying permutation of the $r$-th standard ray-translation generator $g_{r+1}$
(`r : Fin (n - 1)`), translating ray `0` downward into `(r + 1, 0)`, translating ray `r + 1`
upward, and fixing all other rays pointwise. -/
def genPerm {n : ℕ} (r : Fin (n - 1)) : Equiv.Perm (HoughtonRaySet n) where
  toFun x :=
    if x.1.val = 0 then
      if x.2 = 0 then (⟨r.val + 1, succ_lt_of_fin_pred r⟩, 0) else (⟨0, pos_of_fin_pred r⟩, x.2 - 1)
    else if x.1.val = r.val + 1 then (⟨r.val + 1, succ_lt_of_fin_pred r⟩, x.2 + 1) else x
  invFun x :=
    if x.1.val = 0 then (⟨0, pos_of_fin_pred r⟩, x.2 + 1)
    else if x.1.val = r.val + 1 then
      if x.2 = 0 then (⟨0, pos_of_fin_pred r⟩, 0) else (⟨r.val + 1, succ_lt_of_fin_pred r⟩, x.2 - 1)
    else x
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, m⟩
    by_cases h0 : j = 0
    · subst h0; cases m <;> simp
    · by_cases hr : j = r.val + 1
      · subst hr; simp
      · simp [h0, hr]
  right_inv x := by
    rcases x with ⟨⟨j, hj⟩, m⟩
    by_cases h0 : j = 0
    · subst h0; simp
    · by_cases hr : j = r.val + 1
      · subst hr; cases m <;> simp
      · simp [h0, hr]

/-- Definitional evaluation formula for `HoughtonGroup.genPerm`. -/
theorem genPerm_def {n : ℕ} (r : Fin (n - 1)) (x : HoughtonRaySet n) :
    genPerm r x =
      if x.1.val = 0 then
        if x.2 = 0 then (⟨r.val + 1, succ_lt_of_fin_pred r⟩, 0)
        else (⟨0, pos_of_fin_pred r⟩, x.2 - 1)
      else if x.1.val = r.val + 1 then (⟨r.val + 1, succ_lt_of_fin_pred r⟩, x.2 + 1) else x := by
        rfl

@[simp, grind =]
theorem genPerm_zero_zero {n : ℕ} (r : Fin (n - 1)) (h0 : 0 < n) :
    genPerm r (⟨0, h0⟩, 0) = (⟨r.val + 1, succ_lt_of_fin_pred r⟩, 0) := by rfl

@[simp, grind =]
theorem genPerm_zero_succ {n : ℕ} (r : Fin (n - 1)) (h0 : 0 < n) (m : ℕ) :
    genPerm r (⟨0, h0⟩, m + 1) = (⟨0, h0⟩, m) := by rfl

@[simp, grind =]
theorem genPerm_ray {n : ℕ} (r : Fin (n - 1)) (hr : r.val + 1 < n) (m : ℕ) :
    genPerm r (⟨r.val + 1, hr⟩, m) = (⟨r.val + 1, hr⟩, m + 1) := by
  rw [genPerm_def]; dsimp; split_ifs <;> first | omega | rfl

theorem genPerm_of_ne {n : ℕ} (r : Fin (n - 1)) {j : Fin n} (hj0 : j.val ≠ 0)
    (hjr : j.val ≠ r.val + 1) (m : ℕ) : genPerm r (j, m) = (j, m) := by
  rw [genPerm_def]; dsimp only; split_ifs <;> first | contradiction | rfl

@[simp, grind =]
theorem genPerm_inv_zero {n : ℕ} (r : Fin (n - 1)) (h0 : 0 < n) (m : ℕ) :
    (genPerm r)⁻¹ (⟨0, h0⟩, m) = (⟨0, h0⟩, m + 1) := by rfl

@[simp, grind =]
theorem genPerm_inv_ray_zero {n : ℕ} (r : Fin (n - 1)) (hr : r.val + 1 < n) :
    (genPerm r)⁻¹ (⟨r.val + 1, hr⟩, 0) = (⟨0, pos_of_fin_pred r⟩, 0) := by
  change (genPerm r).symm (⟨r.val + 1, hr⟩, 0) = _
  dsimp [genPerm]; split_ifs <;> first | omega | rfl

@[simp, grind =]
theorem genPerm_inv_ray_succ {n : ℕ} (r : Fin (n - 1)) (hr : r.val + 1 < n) (m : ℕ) :
    (genPerm r)⁻¹ (⟨r.val + 1, hr⟩, m + 1) = (⟨r.val + 1, hr⟩, m) := by
  change (genPerm r).symm (⟨r.val + 1, hr⟩, m + 1) = _
  dsimp [genPerm]; split_ifs <;> first | omega | rfl

theorem genPerm_inv_of_ne {n : ℕ} (r : Fin (n - 1)) {j : Fin n} (hj0 : j.val ≠ 0)
    (hjr : j.val ≠ r.val + 1) (m : ℕ) : (genPerm r)⁻¹ (j, m) = (j, m) := by
  change (genPerm r).symm (j, m) = (j, m)
  dsimp [genPerm]; split_ifs <;> first | contradiction | rfl

private theorem isEventuallyRayShift_genPerm {n : ℕ} (r : Fin (n - 1)) :
    (genPerm r).IsEventuallyRayShift
      (fun i : Fin n ↦ if i.val = 0 then -1 else if i.val = r.val + 1 then 1 else 0) := by
  rw [Equiv.Perm.isEventuallyRayShift_iff_exists_nat_bound]
  refine ⟨1, fun ⟨j, hj⟩ m hm ↦ ?_⟩
  rw [genPerm_def]; dsimp only
  split_ifs with h0 hm0 hr
  · omega
  · exact ⟨Fin.ext (by dsimp; omega), by dsimp only; omega⟩
  · exact ⟨Fin.ext (by dsimp; omega), by dsimp only; omega⟩
  · exact ⟨rfl, by omega⟩

/-- The $r$-th standard ray-translation generator $g_{r+1} \in \mathcal{G}_n$
(`r : Fin (n - 1)`), with shift `-1` on ray `0`, `+1` on ray `r + 1`, and `0` elsewhere. -/
def gen {n : ℕ} (r : Fin (n - 1)) : HoughtonGroup n :=
  ⟨genPerm r, mem_houghtonGroup_iff.mpr ⟨_, isEventuallyRayShift_genPerm r⟩⟩

/-- Definitional coercion formula for `HoughtonGroup.gen`. -/
theorem gen_def {n : ℕ} (r : Fin (n - 1)) :
    (gen r : Equiv.Perm (HoughtonRaySet n)) = genPerm r := by rfl

@[simp, grind =]
theorem coe_gen {n : ℕ} (r : Fin (n - 1)) :
    ((gen r : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) = genPerm r := by rfl

@[simp, grind =]
theorem shift_gen {n : ℕ} (r : Fin (n - 1)) (i : Fin n) :
    shift (gen r) i = if i.val = 0 then -1 else if i.val = r.val + 1 then 1 else 0 :=
  congrFun (shift_eq_iff.mpr (isEventuallyRayShift_genPerm r) : shift (gen r) = _) i

/-- `HoughtonGroup.gen` is injective in the ray index `r : Fin (n - 1)`. -/
theorem gen_injective {n : ℕ} : Function.Injective (gen (n := n)) := by
  intro r₁ r₂ h
  have hs := congrFun (congrArg shift h) ⟨r₁.val + 1, succ_lt_of_fin_pred r₁⟩
  simp only [shift_gen, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hs
  split_ifs at hs with h12 <;> [exact Fin.ext (by omega); omega]

/-- Transposition in `HoughtonGroup n` interchanging `(0, 0)` and `(r + 1, 0)`. -/
def betaRay {n : ℕ} (r : Fin (n - 1)) : HoughtonGroup n :=
  ⟨Equiv.swap (⟨0, pos_of_fin_pred r⟩, 0) (⟨r.val + 1, succ_lt_of_fin_pred r⟩, 0),
    finitary_le_houghtonGroup n (Equiv.Perm.mem_finitary.mpr finite_compl_fixedBy_swap)⟩

/-- Definitional coercion formula for `HoughtonGroup.betaRay`. -/
theorem betaRay_def {n : ℕ} (r : Fin (n - 1)) :
    (betaRay r : Equiv.Perm (HoughtonRaySet n)) =
      Equiv.swap (⟨0, pos_of_fin_pred r⟩, 0) (⟨r.val + 1, succ_lt_of_fin_pred r⟩, 0) := by rfl

@[simp, grind =]
theorem coe_betaRay {n : ℕ} (r : Fin (n - 1)) :
    ((betaRay r : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) =
      Equiv.swap (⟨0, pos_of_fin_pred r⟩, 0) (⟨r.val + 1, succ_lt_of_fin_pred r⟩, 0) := by rfl

@[simp, grind =]
theorem shift_betaRay {n : ℕ} (r : Fin (n - 1)) : shift (betaRay r) = 0 :=
  mem_finitary_iff_shift_eq_zero.mp
    (by rw [coe_betaRay]; exact Equiv.Perm.mem_finitary.mpr finite_compl_fixedBy_swap)

/-- The origin transposition $\beta = \mathrm{swap}((0, 0), (1, 0)) \in \mathcal{G}_n$ (`2 ≤ n`). -/
def beta {n : ℕ} (hn : 2 ≤ n) : HoughtonGroup n := betaRay ⟨0, by omega⟩

/-- Definitional formula for `HoughtonGroup.beta`. -/
theorem beta_def {n : ℕ} (hn : 2 ≤ n) : beta hn = betaRay ⟨0, by omega⟩ := by rfl

@[simp, grind =]
theorem coe_beta {n : ℕ} (hn : 2 ≤ n) :
    ((beta hn : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) =
      Equiv.swap (⟨0, by omega⟩, 0) (⟨1, by omega⟩, 0) := by rfl

@[simp, grind =]
theorem shift_beta {n : ℕ} (hn : 2 ≤ n) : shift (beta hn) = 0 := by rw [beta_def, shift_betaRay]

theorem beta_ne_gen {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 1)) : beta hn ≠ gen r := by
  intro h
  have hs := congrFun (congrArg shift h) ⟨0, by omega⟩
  simp only [shift_beta, Pi.zero_apply, shift_gen, ↓reduceIte] at hs; omega

/-- Standard finite generating set $S_n \subseteq \mathcal{G}_n$ for `2 ≤ n`:
$S_2 = \{\beta, g_1\}$ for $n = 2$ and $S_n = \{g_1, \dots, g_{n-1}\}$ for $n \ge 3$. -/
def genFinset (n : ℕ) (hn : 2 ≤ n) : Finset (HoughtonGroup n) :=
  let G₀ : Finset (HoughtonGroup n) := Finset.univ.map ⟨gen, gen_injective⟩
  if n = 2 then
    G₀.cons (beta hn) (by
      simp only [G₀, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
      rintro ⟨r, hr⟩; exact beta_ne_gen hn r hr.symm)
  else G₀

/-- Definitional unfolding of `HoughtonGroup.genFinset`. -/
theorem genFinset_def (n : ℕ) (hn : 2 ≤ n) :
    genFinset n hn =
      let G₀ : Finset (HoughtonGroup n) := Finset.univ.map ⟨gen, gen_injective⟩
      if n = 2 then
        G₀.cons (beta hn) (by
          simp only [G₀, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
          rintro ⟨r, hr⟩; exact beta_ne_gen hn r hr.symm)
      else G₀ := by rfl

@[simp]
theorem gen_mem_genFinset {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 1)) :
    gen r ∈ genFinset n hn := by
  rw [genFinset_def]; dsimp only; split_ifs
  · exact Finset.mem_cons_of_mem (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)
  · exact Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩

@[simp]
theorem beta_mem_genFinset_two (hn : 2 ≤ 2) : beta hn ∈ genFinset 2 hn := by
  rw [genFinset_def]; simp

@[simp, grind =]
theorem card_genFinset (n : ℕ) (hn : 2 ≤ n) :
    (genFinset n hn).card = if n = 2 then 2 else n - 1 := by
  rw [genFinset_def]; dsimp only; split_ifs with h2 <;> [subst h2; skip] <;> simp

private theorem shift_list_prod {n : ℕ} (L : List (HoughtonGroup n)) :
    shift L.prod = (L.map shift).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.prod_cons, shift_mul, ih, List.map_cons, List.sum_cons]

private theorem shift_prod_finRange_eq {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (n - 1) → HoughtonGroup n) (hf : ∀ r, shift (f r) = shift (gen r))
    {v : Fin n → ℤ} (hv : ∑ i : Fin n, v i = 0) :
    shift (((List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
      f r ^ v ⟨r.val + 1, succ_lt_of_fin_pred r⟩).prod) = v := by
  set σ₀ : HoughtonGroup n :=
    ((List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
      f r ^ v ⟨r.val + 1, succ_lt_of_fin_pred r⟩).prod
  have htail : ∀ i : Fin n, i.val ≠ 0 → shift σ₀ i = v i := by
    intro i hi0
    have hmap : shift σ₀ =
        ∑ r : Fin (n - 1), v ⟨r.val + 1, succ_lt_of_fin_pred r⟩ • shift (gen r) := by
      rw [shift_list_prod, List.map_map, Fin.sum_univ_def]; congr 1
      exact List.map_congr_left fun r _ ↦ by simp [Function.comp_apply, hf r]
    have hsum : shift σ₀ i =
        ∑ r : Fin (n - 1), (v ⟨r.val + 1, succ_lt_of_fin_pred r⟩ • shift (gen r)) i := by
      rw [hmap]
      exact map_sum (Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) i)
        (fun r : Fin (n - 1) ↦ v ⟨r.val + 1, succ_lt_of_fin_pred r⟩ • shift (gen r)) Finset.univ
    rw [hsum]
    have hi_lt := i.isLt
    let r₀ : Fin (n - 1) := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single r₀]
    · have hr₀ : i.val = r₀.val + 1 := by dsimp only [r₀]; omega
      have hfin : (⟨r₀.val + 1, succ_lt_of_fin_pred r₀⟩ : Fin n) = i := Fin.ext hr₀.symm
      simp only [Pi.smul_apply, shift_gen, hr₀, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, hfin, smul_eq_mul, mul_one]
    · intro r _ hne
      have hne' : i.val ≠ r.val + 1 := fun heq ↦ hne (Fin.ext (by dsimp only [r₀]; omega))
      simp only [Pi.smul_apply, shift_gen, hi0, hne', ↓reduceIte, smul_zero]
    · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
  funext i
  by_cases hi0 : i.val = 0
  · let i₀ : Fin n := ⟨0, by omega⟩
    rw [show i = i₀ from Fin.ext hi0]
    have h1 := Finset.add_sum_erase Finset.univ (shift σ₀) (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i₀)
    rw [sum_shift_eq_zero σ₀] at h1; rw [hv] at h2
    have herase : ∑ j ∈ Finset.univ.erase i₀, shift σ₀ j = ∑ j ∈ Finset.univ.erase i₀, v j :=
      Finset.sum_congr rfl fun j hj ↦ htail j fun hval ↦
        (Finset.mem_erase.mp hj).1 (Fin.ext hval)
    omega
  · exact htail i hi0

/-- **Surjectivity of `shift` onto the zero-sum hyperplane**: for every `n : ℕ` and every vector
`v : Fin n → ℤ` satisfying `∑ i, v i = 0`, there exists `σ : HoughtonGroup n` with `shift σ = v`. -/
theorem exists_shift_eq_of_sum_eq_zero {n : ℕ} {v : Fin n → ℤ} (hv : ∑ i : Fin n, v i = 0) :
    ∃ σ : HoughtonGroup n, shift σ = v := by
  by_cases hn : 2 ≤ n
  · exact ⟨((List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
        gen r ^ v ⟨r.val + 1, succ_lt_of_fin_pred r⟩).prod,
      shift_prod_finRange_eq hn gen (fun _ ↦ rfl) hv⟩
  · refine ⟨1, ?_⟩
    rw [shift_one]; funext i; have hi := i.isLt; have hn1 : n = 1 := by omega
    subst hn1; rw [Fin.sum_univ_one] at hv; rwa [Pi.zero_apply, Subsingleton.elim i 0, eq_comm]

private def rayLineEmb {n : ℕ} (r : Fin (n - 1)) (k : ℤ) : HoughtonRaySet n :=
  if 0 ≤ k then (⟨r.val + 1, succ_lt_of_fin_pred r⟩, k.toNat)
  else (⟨0, pos_of_fin_pred r⟩, (-k - 1).toNat)

private theorem genPerm_rayLineEmb {n : ℕ} (r : Fin (n - 1)) (k : ℤ) :
    genPerm r (rayLineEmb r k) = rayLineEmb r (k + 1) := by
  dsimp only [rayLineEmb]
  by_cases hk : 0 ≤ k
  · have hk' : 0 ≤ k + 1 := by omega
    simp only [hk, hk', ↓reduceIte, genPerm_ray]; exact Prod.ext rfl (by omega)
  · simp only [hk, ↓reduceIte]
    by_cases hk1 : k = -1
    · subst hk1; simp [genPerm_zero_zero]
    · have hk1' : ¬ (0 ≤ k + 1) := by omega
      simp only [hk1', ↓reduceIte]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (-k - 1).toNat = m + 1 := ⟨(-k - 2).toNat, by omega⟩
      rw [hm, genPerm_zero_succ]; exact Prod.ext rfl (by omega)

private theorem genPerm_zpow_rayLineEmb {n : ℕ} (r : Fin (n - 1)) (d k : ℤ) :
    ((genPerm r) ^ d) (rayLineEmb r k) = rayLineEmb r (k + d) := by
  induction d using Int.induction_on generalizing k with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, genPerm_rayLineEmb, ih]; congr 1; omega
  | pred m ih =>
    rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply, ih]
    apply (genPerm r).injective
    change (genPerm r * (genPerm r)⁻¹) (rayLineEmb r (k + -↑m)) = _
    rw [mul_inv_cancel, Equiv.Perm.one_apply, genPerm_rayLineEmb]; congr 1; omega

private theorem genPerm_zpow_of_ne {n : ℕ} (r : Fin (n - 1)) (d : ℤ) {j : Fin n}
    (hj0 : j.val ≠ 0) (hjr : j.val ≠ r.val + 1) (m : ℕ) : ((genPerm r) ^ d) (j, m) = (j, m) := by
  induction d using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, genPerm_of_ne r hj0 hjr, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      genPerm_inv_of_ne r hj0 hjr, ih]

/-- **Commutator identity for $g_1$ and $g_2$ ($n \ge 3$)**:
$g_1 g_2 g_1^{-1} g_2^{-1} = \mathrm{swap}((1, 0), (2, 0))$. -/
theorem commutator_gen_zero_one {n : ℕ} (hn : 3 ≤ n) :
    ((gen ⟨0, by omega⟩ * gen ⟨1, by omega⟩ *
        (gen ⟨0, by omega⟩)⁻¹ * (gen ⟨1, by omega⟩)⁻¹ : HoughtonGroup n) :
      Equiv.Perm (HoughtonRaySet n)) =
      Equiv.swap (⟨1, by omega⟩, 0) (⟨2, by omega⟩, 0) := by
  refine Equiv.ext fun ⟨j, m⟩ ↦ ?_
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_gen, Equiv.Perm.mul_apply]
  by_cases hj0 : j.val = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
    have hne1 : ((⟨0, by omega⟩ : Fin n), m) ≠ (⟨1, by omega⟩, 0) := fun h ↦ by
      have hv := congrArg (fun p : HoughtonRaySet n ↦ p.1.val) h; simp at hv
    have hne2 : ((⟨0, by omega⟩ : Fin n), m) ≠ (⟨2, by omega⟩, 0) := fun h ↦ by
      have hv := congrArg (fun p : HoughtonRaySet n ↦ p.1.val) h; simp at hv
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, genPerm_inv_zero, genPerm_inv_zero,
      genPerm_zero_succ, genPerm_zero_succ]
  · by_cases hj1 : j.val = 1
    · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1,
        genPerm_inv_of_ne ⟨1, by omega⟩ (by simp) (by simp)]
      cases m with
      | zero =>
        rw [Equiv.swap_apply_left, genPerm_inv_ray_zero ⟨0, by omega⟩ (by omega),
          genPerm_zero_zero, genPerm_of_ne ⟨0, by omega⟩ (by simp) (by simp)]
      | succ k =>
        have hne1 : ((⟨1, by omega⟩ : Fin n), k + 1) ≠ (⟨1, by omega⟩, 0) := by simp
        have hne2 : ((⟨1, by omega⟩ : Fin n), k + 1) ≠ (⟨2, by omega⟩, 0) := fun h ↦ by
          have hv := congrArg (fun p : HoughtonRaySet n ↦ p.1.val) h; simp at hv
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, genPerm_inv_ray_succ ⟨0, by omega⟩ (by omega),
          genPerm_of_ne ⟨1, by omega⟩ (by simp) (by simp), genPerm_ray ⟨0, by omega⟩ (by omega)]
    · by_cases hj2 : j.val = 2
      · rw [show j = ⟨2, by omega⟩ from Fin.ext hj2]
        cases m with
        | zero =>
          rw [Equiv.swap_apply_right, genPerm_inv_ray_zero ⟨1, by omega⟩ (by omega),
            genPerm_inv_zero, genPerm_zero_succ, genPerm_zero_zero]
        | succ k =>
          have hne1 : ((⟨2, by omega⟩ : Fin n), k + 1) ≠ (⟨1, by omega⟩, 0) := fun h ↦ by
            have hv := congrArg (fun p : HoughtonRaySet n ↦ p.1.val) h; simp at hv
          have hne2 : ((⟨2, by omega⟩ : Fin n), k + 1) ≠ (⟨2, by omega⟩, 0) := by simp
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            genPerm_inv_ray_succ ⟨1, by omega⟩ (by omega),
            genPerm_inv_of_ne ⟨0, by omega⟩ (by simp) (by simp),
            genPerm_ray ⟨1, by omega⟩ (by omega),
            genPerm_of_ne ⟨0, by omega⟩ (by simp) (by simp)]
      · have hne1 : (j, m) ≠ (⟨1, by omega⟩, 0) := fun h ↦ hj1 (congrArg (·.1.val) h)
        have hne2 : (j, m) ≠ (⟨2, by omega⟩, 0) := fun h ↦ hj2 (congrArg (·.1.val) h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
          genPerm_inv_of_ne ⟨1, by omega⟩ hj0 (by dsimp; omega),
          genPerm_inv_of_ne ⟨0, by omega⟩ hj0 (by dsimp; omega),
          genPerm_of_ne ⟨1, by omega⟩ hj0 (by dsimp; omega),
          genPerm_of_ne ⟨0, by omega⟩ hj0 (by dsimp; omega)]

private theorem conj_swap_perm {α : Type*} [DecidableEq α] (w : Equiv.Perm α) (a b : α) :
    w * Equiv.swap a b * w⁻¹ = Equiv.swap (w a) (w b) := by
  rw [Equiv.mul_swap_eq_swap_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- Every finitary permutation in `HoughtonGroup n` (`2 ≤ n`) lies in the subgroup generated by
`genFinset n hn`. -/
theorem finitarySubgroup_le_closure_genFinset {n : ℕ} (hn : 2 ≤ n) :
    finitarySubgroup n ≤ Subgroup.closure (genFinset n hn : Set (HoughtonGroup n)) := by
  let K : Subgroup (HoughtonGroup n) := Subgroup.closure (genFinset n hn : Set (HoughtonGroup n))
  let K' : Subgroup (Equiv.Perm (HoughtonRaySet n)) := K.map (HoughtonGroup n).subtype
  have hgenK' : ∀ r : Fin (n - 1), genPerm r ∈ K' := fun r ↦
    ⟨gen r, Subgroup.subset_closure (gen_mem_genFinset hn r), by simp⟩
  have hconjK' : ∀ {g : Equiv.Perm (HoughtonRaySet n)} {a b : HoughtonRaySet n},
      g ∈ K' → Equiv.swap a b ∈ K' → Equiv.swap (g a) (g b) ∈ K' := fun hg hsw ↦ by
    rw [← conj_swap_perm]; exact K'.mul_mem (K'.mul_mem hg hsw) (K'.inv_mem hg)
  have hall_swaps : ∀ x y : HoughtonRaySet n, Equiv.swap x y ∈ K' := by
    by_cases h2 : n = 2
    · subst h2
      have hbetaK' : Equiv.swap (rayLineEmb 0 (-1)) (rayLineEmb 0 0) ∈ K' :=
        ⟨beta hn, Subgroup.subset_closure (beta_mem_genFinset_two hn), by simp [rayLineEmb]⟩
      have hadj : ∀ k : ℤ, Equiv.swap (rayLineEmb 0 (k - 1)) (rayLineEmb 0 k) ∈ K' := fun k ↦ by
        have hc := hconjK' (K'.zpow_mem (hgenK' 0) k) hbetaK'
        rwa [genPerm_zpow_rayLineEmb, genPerm_zpow_rayLineEmb,
          show (-1 : ℤ) + k = k - 1 by omega, zero_add] at hc
      have hdist : ∀ (a : ℤ) (d : ℕ),
          Equiv.swap (rayLineEmb 0 a) (rayLineEmb 0 (a + d)) ∈ K' := fun a d ↦ by
        induction d with
        | zero => rw [Nat.cast_zero, add_zero, Equiv.swap_self]; exact K'.one_mem
        | succ d ih =>
          have hstep := hadj (a + (d : ℤ) + 1)
          rw [show a + (d : ℤ) + 1 - 1 = a + (d : ℤ) by omega] at hstep
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
            SubmonoidClass.swap_mem_trans K' ih hstep
      have hint : ∀ a b : ℤ, Equiv.swap (rayLineEmb 0 a) (rayLineEmb 0 b) ∈ K' := fun a b ↦ by
        rcases le_total a b with hab | hba
        · have h := hdist a (b - a).toNat
          rwa [Int.toNat_of_nonneg (by omega), show a + (b - a) = b by omega] at h
        · rw [Equiv.swap_comm]; have h := hdist b (a - b).toNat
          rwa [Int.toNat_of_nonneg (by omega), show b + (a - b) = a by omega] at h
      have hsurj : Function.Surjective (rayLineEmb (n := 2) 0) := by
        rintro ⟨⟨j, hj⟩, m⟩
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · refine ⟨-((m : ℤ) + 1), ?_⟩
          simp only [rayLineEmb, show ¬ (0 ≤ -((m : ℤ) + 1)) by omega, ↓reduceIte]
          exact Prod.ext rfl (by omega)
        · obtain rfl : j = 1 := by omega
          refine ⟨(m : ℤ), ?_⟩
          simp only [rayLineEmb, Nat.cast_nonneg m, ↓reduceIte]; exact Prod.ext rfl (by simp)
      intro x y; rcases hsurj x with ⟨a, rfl⟩; rcases hsurj y with ⟨b, rfl⟩; exact hint a b
    · have h3 : 3 ≤ n := by omega
      let x₀ : HoughtonRaySet n := (⟨0, by omega⟩, 0)
      let x₁ : HoughtonRaySet n := (⟨1, by omega⟩, 0)
      let x₂ : HoughtonRaySet n := (⟨2, by omega⟩, 0)
      let r₀ : Fin (n - 1) := ⟨0, by omega⟩
      let r₁ : Fin (n - 1) := ⟨1, by omega⟩
      have hsw12 : Equiv.swap x₁ x₂ ∈ K' := by
        rw [← commutator_gen_zero_one h3]
        exact K'.mul_mem (K'.mul_mem (K'.mul_mem (hgenK' r₀) (hgenK' r₁))
          (K'.inv_mem (hgenK' r₀))) (K'.inv_mem (hgenK' r₁))
      have hsw02 : Equiv.swap x₀ x₂ ∈ K' := by
        have hc := hconjK' (K'.inv_mem (hgenK' r₀)) hsw12
        simpa [x₀, x₁, x₂, r₀, genPerm_inv_of_ne r₀ (j := ⟨2, by omega⟩) (by simp) (by simp)]
          using hc
      have hsw01 : Equiv.swap x₀ x₁ ∈ K' := by
        have hc := hconjK' (K'.inv_mem (hgenK' r₁)) hsw12
        have hc' : Equiv.swap x₁ x₀ ∈ K' := by
          simpa [x₀, x₁, x₂, r₁, genPerm_inv_of_ne r₁ (j := ⟨1, by omega⟩) (by simp) (by simp)]
            using hc
        rwa [Equiv.swap_comm] at hc'
      have hray01 : ∀ k : ℤ, Equiv.swap (rayLineEmb r₀ k) x₀ ∈ K' := fun k ↦ by
        have hc := hconjK' (K'.zpow_mem (hgenK' r₀) (k + 1))
          (show Equiv.swap (rayLineEmb r₀ (-1)) x₂ ∈ K' from hsw02)
        rw [genPerm_zpow_rayLineEmb, show (-1 : ℤ) + (k + 1) = k by omega,
          genPerm_zpow_of_ne r₀ (k + 1) (j := ⟨2, by omega⟩) (by simp) (by simp)] at hc
        exact SubmonoidClass.swap_mem_trans K' hc (Equiv.swap_comm x₀ x₂ ▸ hsw02)
      have hall_x₀ : ∀ x : HoughtonRaySet n, Equiv.swap x x₀ ∈ K' := by
        rintro ⟨j, m⟩
        by_cases hj0 : j.val = 0
        · have heq : (j, m) = rayLineEmb r₀ (-((m : ℤ) + 1)) := by
            simp only [rayLineEmb, show ¬ (0 ≤ -((m : ℤ) + 1)) by omega, ↓reduceIte]
            exact Prod.ext (Fin.ext hj0) (by omega)
          rw [heq]; exact hray01 (-((m : ℤ) + 1))
        · by_cases hj1 : j.val = 1
          · have heq : (j, m) = rayLineEmb r₀ (m : ℤ) := by
              simp only [rayLineEmb, Nat.cast_nonneg m, ↓reduceIte]
              exact Prod.ext (Fin.ext hj1) (by simp)
            rw [heq]; exact hray01 (m : ℤ)
          · have hj_lt := j.isLt
            let r : Fin (n - 1) := ⟨j.val - 1, by omega⟩
            have hc := hconjK' (K'.zpow_mem (hgenK' r) ((m : ℤ) + 1))
              (show Equiv.swap (rayLineEmb r (-1)) x₁ ∈ K' from hsw01)
            have hr1 : (1 : ℕ) ≠ r.val + 1 := by dsimp only [r]; omega
            rw [genPerm_zpow_rayLineEmb, show (-1 : ℤ) + ((m : ℤ) + 1) = (m : ℤ) by omega,
              genPerm_zpow_of_ne r ((m : ℤ) + 1) (j := ⟨1, by omega⟩) (by simp) hr1] at hc
            have heq : rayLineEmb r (m : ℤ) = (j, m) := by
              simp only [rayLineEmb, Nat.cast_nonneg m, ↓reduceIte]
              exact Prod.ext (Fin.ext (by dsimp only [r]; omega)) (by simp)
            rw [heq] at hc
            exact SubmonoidClass.swap_mem_trans K' hc (Equiv.swap_comm x₀ x₁ ▸ hsw01)
      exact fun x y ↦
        SubmonoidClass.swap_mem_trans K' (hall_x₀ x) (Equiv.swap_comm y x₀ ▸ hall_x₀ y)
  have hfin_le : Equiv.Perm.finitary (HoughtonRaySet n) ≤ K' := fun σ hσ ↦ by
    rw [Equiv.Perm.mem_finitary, ← mem_closure_isSwap'] at hσ
    exact (Subgroup.closure_le K').mpr (by rintro _ ⟨x, y, -, rfl⟩; exact hall_swaps x y) hσ
  intro σ hσ; rcases hfin_le hσ with ⟨τ, hτK, hτeq⟩; rwa [← Subtype.ext hτeq]

/-- **Lee's finite generation theorem**: for every `n ≥ 2`, `HoughtonGroup n` is generated by
`genFinset n hn`. -/
theorem closure_genFinset_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure (genFinset n hn : Set (HoughtonGroup n)) = ⊤ := by
  rw [eq_top_iff]; intro σ _
  let K := Subgroup.closure (genFinset n hn : Set (HoughtonGroup n))
  let σ₀ : HoughtonGroup n :=
    ((List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
      gen r ^ shift σ ⟨r.val + 1, succ_lt_of_fin_pred r⟩).prod
  have hσ₀_mem : σ₀ ∈ K := K.list_prod_mem fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨r, -, rfl⟩
    exact K.zpow_mem (Subgroup.subset_closure (gen_mem_genFinset hn r)) _
  have hshift_eq : shift σ₀ = shift σ :=
    shift_prod_finRange_eq hn gen (fun _ ↦ rfl) (sum_shift_eq_zero σ)
  have hdiff_fin : σ * σ₀⁻¹ ∈ finitarySubgroup n := by
    rw [mem_finitarySubgroup_iff_shift_eq_zero, shift_mul, shift_inv, hshift_eq, add_neg_cancel]
  simpa using K.mul_mem (finitarySubgroup_le_closure_genFinset hn hdiff_fin) hσ₀_mem

/-- **Finite generation of Houghton's groups**: for every `2 ≤ n`, `HoughtonGroup n` is finitely
generated. -/
theorem fg_houghtonGroup {n : ℕ} (hn : 2 ≤ n) : Group.FG (HoughtonGroup n) :=
  Group.fg_iff.mpr ⟨(genFinset n hn : Set (HoughtonGroup n)),
    closure_genFinset_eq_top hn, (genFinset n hn).finite_toSet⟩

/-! ### 6. Right action, basepoint stabilizer $H_n$, orbits, and self-similarity -/

/-- Standard right action of `HoughtonGroup n` on `HoughtonRaySet n` defined by
$x \cdot \sigma = \sigma^{-1}(x)$. -/
def rayRightAct {n : ℕ} (x : HoughtonRaySet n) (σ : HoughtonGroup n) : HoughtonRaySet n :=
  ((σ⁻¹ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) x

/-- Definitional formula for `HoughtonGroup.rayRightAct`. -/
theorem rayRightAct_def {n : ℕ} (x : HoughtonRaySet n) (σ : HoughtonGroup n) :
    rayRightAct x σ = ((σ⁻¹ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) x := by rfl

@[simp, grind =]
theorem rayRightAct_one {n : ℕ} (x : HoughtonRaySet n) :
    rayRightAct x (1 : HoughtonGroup n) = x := by rfl

@[simp, grind =]
theorem rayRightAct_mul {n : ℕ} (x : HoughtonRaySet n) (σ τ : HoughtonGroup n) :
    rayRightAct x (σ * τ) = rayRightAct (rayRightAct x σ) τ := by
  simp [rayRightAct_def, mul_inv_rev]

@[simp, grind =]
theorem rayRightAct_inv {n : ℕ} (x : HoughtonRaySet n) (σ : HoughtonGroup n) :
    rayRightAct x σ⁻¹ = (σ : Equiv.Perm (HoughtonRaySet n)) x := by
  simp [rayRightAct_def]

/-- Right action of `HoughtonGroup n` on `HoughtonRaySet n` via `(HoughtonGroup n)ᵐᵒᵖ`. -/
instance instMulActionMulOpposite (n : ℕ) :
    MulAction (HoughtonGroup n)ᵐᵒᵖ (HoughtonRaySet n) where
  smul g x := rayRightAct x g.unop
  one_smul x := rayRightAct_one x
  mul_smul g₁ g₂ x := rayRightAct_mul x g₂.unop g₁.unop

@[simp, grind =]
theorem op_smul_eq_rayRightAct {n : ℕ} (σ : HoughtonGroup n) (x : HoughtonRaySet n) :
    MulOpposite.op σ • x = rayRightAct x σ := by rfl

/-- `HoughtonGroup n` acts pretransitively on `HoughtonRaySet n` on the left. -/
instance instIsPretransitive (n : ℕ) :
    MulAction.IsPretransitive (HoughtonGroup n) (HoughtonRaySet n) where
  exists_smul_eq x y :=
    ⟨⟨Equiv.swap x y, finitary_le_houghtonGroup n
      (Equiv.Perm.mem_finitary.mpr finite_compl_fixedBy_swap)⟩, Equiv.swap_apply_left x y⟩

/-- `(HoughtonGroup n)ᵐᵒᵖ` acts pretransitively on `HoughtonRaySet n` via `rayRightAct`. -/
instance instIsPretransitiveMulOpposite (n : ℕ) :
    MulAction.IsPretransitive (HoughtonGroup n)ᵐᵒᵖ (HoughtonRaySet n) where
  exists_smul_eq x y := by
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (HoughtonGroup n) x y
    exact ⟨MulOpposite.op σ⁻¹, (rayRightAct_inv x σ).trans hσ⟩

/-- 2-transitivity of `HoughtonGroup.finitarySubgroup n` on distinct pairs in `HoughtonRaySet n`. -/
theorem exists_mem_finitarySubgroup_apply_pair_eq {n : ℕ} {x y x' y' : HoughtonRaySet n}
    (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    ∃ σ ∈ finitarySubgroup n,
      (σ : Equiv.Perm (HoughtonRaySet n)) x = x' ∧
        (σ : Equiv.Perm (HoughtonRaySet n)) y = y' := by
  obtain ⟨π, hπ, hx, hy⟩ := Equiv.Perm.exists_mem_finitary_apply_pair_eq hxy hx'y'
  exact ⟨⟨π, finitary_le_houghtonGroup n hπ⟩, hπ, hx, hy⟩

/-- The canonical basepoint $x_0 = (0, 0) \in X_n$ for `[NeZero n]`. -/
def basepoint (n : ℕ) [NeZero n] : HoughtonRaySet n := (⟨0, NeZero.pos n⟩, 0)

/-- Definitional formula for `HoughtonGroup.basepoint`. -/
theorem basepoint_def (n : ℕ) [NeZero n] : basepoint n = (⟨0, NeZero.pos n⟩, 0) := by rfl

@[simp, grind =]
theorem basepoint_fst_val (n : ℕ) [NeZero n] : (basepoint n).1.val = 0 := by rfl

@[simp, grind =]
theorem basepoint_snd (n : ℕ) [NeZero n] : (basepoint n).2 = 0 := by rfl

/-- The basepoint stabilizer $H_n = \mathrm{Stab}_{\mathcal{G}_n}(x_0) \le \mathcal{G}_n$ (equal
to `⊤` when `n = 0`). -/
def baseStabilizer (n : ℕ) : Subgroup (HoughtonGroup n) where
  carrier := {σ : HoughtonGroup n |
    ∀ h : 0 < n, (σ : Equiv.Perm (HoughtonRaySet n)) (⟨0, h⟩, 0) = (⟨0, h⟩, 0)}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ h := by
    change (σ : Equiv.Perm (HoughtonRaySet n)) ((τ : Equiv.Perm (HoughtonRaySet n)) (⟨0, h⟩, 0)) =
      (⟨0, h⟩, 0)
    rw [hτ h, hσ h]
  inv_mem' {σ} hσ h :=
    (congrArg (⇑(σ : Equiv.Perm (HoughtonRaySet n))⁻¹) (hσ h).symm).trans
      ((σ : Equiv.Perm (HoughtonRaySet n)).symm_apply_apply _)

/-- Definitional membership characterization for `HoughtonGroup.baseStabilizer`. -/
theorem baseStabilizer_def (n : ℕ) (σ : HoughtonGroup n) :
    σ ∈ baseStabilizer n ↔
      ∀ h : 0 < n, (σ : Equiv.Perm (HoughtonRaySet n)) (⟨0, h⟩, 0) = (⟨0, h⟩, 0) := by rfl

@[simp, grind =]
theorem mem_baseStabilizer_iff {n : ℕ} [NeZero n] {σ : HoughtonGroup n} :
    σ ∈ baseStabilizer n ↔
      (σ : Equiv.Perm (HoughtonRaySet n)) (basepoint n) = basepoint n :=
  ⟨fun h ↦ (baseStabilizer_def n σ).mp h (NeZero.pos n),
    fun h ↦ (baseStabilizer_def n σ).mpr fun _ ↦ h⟩

theorem mem_baseStabilizer_iff_rayRightAct {n : ℕ} [NeZero n] {σ : HoughtonGroup n} :
    σ ∈ baseStabilizer n ↔ rayRightAct (basepoint n) σ = basepoint n := by
  rw [← (baseStabilizer n).inv_mem_iff, mem_baseStabilizer_iff, rayRightAct_def]

@[grind =]
theorem baseStabilizer_eq_stabilizer (n : ℕ) [NeZero n] :
    baseStabilizer n = MulAction.stabilizer (HoughtonGroup n) (basepoint n) := by
  ext σ; exact mem_baseStabilizer_iff

/-- Transitivity of `baseStabilizer n` on `X_n \ {basepoint n}`. -/
theorem exists_mem_baseStabilizer_apply_eq {n : ℕ} [NeZero n] {x y : HoughtonRaySet n}
    (hx : x ≠ basepoint n) (hy : y ≠ basepoint n) :
    ∃ σ ∈ baseStabilizer n, (σ : Equiv.Perm (HoughtonRaySet n)) x = y :=
  ⟨⟨Equiv.swap x y, finitary_le_houghtonGroup n
    (Equiv.Perm.mem_finitary.mpr finite_compl_fixedBy_swap)⟩,
    mem_baseStabilizer_iff.mpr (Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm),
    Equiv.swap_apply_left x y⟩

/-- Restricted left action of `baseStabilizer n` on `{x : HoughtonRaySet n // x ≠ basepoint n}`. -/
instance instMulActionBaseStabilizerCompl (n : ℕ) [NeZero n] :
    MulAction (baseStabilizer n) {x : HoughtonRaySet n // x ≠ basepoint n} where
  smul σ x := ⟨((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) x.val, fun h ↦
    x.property (((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)).injective
      (h.trans (mem_baseStabilizer_iff.mp σ.property).symm))⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- `baseStabilizer n` acts pretransitively on `{x : HoughtonRaySet n // x ≠ basepoint n}`. -/
instance instIsPretransitiveBaseStabilizerCompl (n : ℕ) [NeZero n] :
    MulAction.IsPretransitive (baseStabilizer n) {x : HoughtonRaySet n // x ≠ basepoint n} where
  exists_smul_eq x y := by
    obtain ⟨σ, hσ, hxy⟩ := exists_mem_baseStabilizer_apply_eq x.property y.property
    exact ⟨⟨σ, hσ⟩, Subtype.ext hxy⟩

/-- **Two-orbit decomposition of $X_n$ under $H_n$**: for `[NeZero n]`, the `baseStabilizer n`-orbit
of `x` is `{basepoint n}` if `x = basepoint n`, and `{y | y ≠ basepoint n}` otherwise. -/
theorem orbit_baseStabilizer_eq {n : ℕ} [NeZero n] (x : HoughtonRaySet n) :
    MulAction.orbit (baseStabilizer n) x =
      if x = basepoint n then {basepoint n} else {y : HoughtonRaySet n | y ≠ basepoint n} := by
  split_ifs with hx
  · subst hx; ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨_, hσ⟩, h⟩ ↦ h.symm.trans (mem_baseStabilizer_iff.mp hσ), fun hy ↦ ⟨1, hy.symm⟩⟩
  · ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨σ, hσ⟩, h⟩ hy ↦ hx (((σ : Equiv.Perm (HoughtonRaySet n))).injective
      ((h.trans hy).trans (mem_baseStabilizer_iff.mp hσ).symm)), fun hy ↦ ?_⟩
    obtain ⟨σ, hσ, hxy⟩ := exists_mem_baseStabilizer_apply_eq hx hy
    exact ⟨⟨σ, hσ⟩, hxy⟩

/-- The $r$-th stabilizer shift generator $h_{r+1} = \mathrm{swap}(x_0, (r+1, 0)) \cdot g_{r+1} \in
H_n$ (`r : Fin (n - 1)`). -/
def stabilizerGen {n : ℕ} (r : Fin (n - 1)) : baseStabilizer n :=
  ⟨betaRay r * gen r, (baseStabilizer_def n _).mpr fun _ ↦ by
    simp only [Subgroup.coe_mul, coe_betaRay, coe_gen, Equiv.Perm.mul_apply, genPerm_zero_zero,
      Equiv.swap_apply_right]⟩

/-- Definitional coercion formula for `HoughtonGroup.stabilizerGen`. -/
theorem stabilizerGen_def {n : ℕ} (r : Fin (n - 1)) :
    (stabilizerGen r : HoughtonGroup n) = betaRay r * gen r := by rfl

@[simp, grind =]
theorem coe_stabilizerGen {n : ℕ} (r : Fin (n - 1)) :
    ((stabilizerGen r : baseStabilizer n) : HoughtonGroup n) = betaRay r * gen r := by rfl

@[grind =]
theorem shift_stabilizerGen {n : ℕ} (r : Fin (n - 1)) :
    shift (stabilizerGen r : HoughtonGroup n) = shift (gen r) := by
  rw [coe_stabilizerGen, shift_mul, shift_betaRay, zero_add]

/-- `stabilizerGen r` fixes pointwise every ray outside `{0, r + 1}`. -/
theorem stabilizerGen_apply_of_ne {n : ℕ} (r : Fin (n - 1)) {j : Fin n}
    (hj0 : j.val ≠ 0) (hjr : j.val ≠ r.val + 1) (m : ℕ) :
    (((stabilizerGen r : baseStabilizer n) : HoughtonGroup n) :
      Equiv.Perm (HoughtonRaySet n)) (j, m) = (j, m) := by
  simp only [coe_stabilizerGen, Subgroup.coe_mul, coe_betaRay, coe_gen, Equiv.Perm.mul_apply,
    genPerm_of_ne r hj0 hjr]
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hj0 (congrArg (·.1.val) h))
    (fun h ↦ hjr (congrArg (·.1.val) h))

/-- For `3 ≤ n`, every stabilizer shift generator `stabilizerGen r` fixes infinitely many points
of `HoughtonRaySet n`. -/
theorem infinite_fixedPoints_stabilizerGen {n : ℕ} (hn : 3 ≤ n) (r : Fin (n - 1)) :
    {x : HoughtonRaySet n |
      (((stabilizerGen r : baseStabilizer n) : HoughtonGroup n) :
        Equiv.Perm (HoughtonRaySet n)) x = x}.Infinite := by
  let j : Fin n := if r.val = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  have hj0 : j.val ≠ 0 := by dsimp only [j]; split_ifs <;> simp
  have hjr : j.val ≠ r.val + 1 := by
    have hr := r.isLt; dsimp only [j]; split_ifs <;> simp <;> omega
  refine Set.Infinite.mono (s := Set.range fun m : ℕ ↦ (j, m)) ?_
    (Set.infinite_range_of_injective fun _ _ h ↦ (Prod.mk.inj h).2)
  rintro _ ⟨m, rfl⟩; exact stabilizerGen_apply_of_ne r hj0 hjr m

/-- **Surjectivity of `shift` on `baseStabilizer n` onto the zero-sum hyperplane**: for every
`n : ℕ`, every `v : Fin n → ℤ` with `∑ i, v i = 0` is the shift vector of an element of
`baseStabilizer n` (built explicitly from `stabilizerGen` when `2 ≤ n`). -/
theorem exists_mem_baseStabilizer_shift_eq {n : ℕ} {v : Fin n → ℤ}
    (hv : ∑ i : Fin n, v i = 0) :
    ∃ h : baseStabilizer n, shift (h : HoughtonGroup n) = v := by
  by_cases hn : 2 ≤ n
  · let L : List (baseStabilizer n) :=
      (List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
        stabilizerGen r ^ v ⟨r.val + 1, succ_lt_of_fin_pred r⟩
    refine ⟨L.prod, ?_⟩
    have hcoe : ((L.prod : baseStabilizer n) : HoughtonGroup n) =
        ((List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
          (stabilizerGen r : HoughtonGroup n) ^ v ⟨r.val + 1, succ_lt_of_fin_pred r⟩).prod := by
      change (baseStabilizer n).subtype L.prod = _
      rw [map_list_prod]; dsimp only [L]; rw [List.map_map]; rfl
    rw [hcoe]
    exact shift_prod_finRange_eq hn (fun r ↦ (stabilizerGen r : HoughtonGroup n))
      shift_stabilizerGen hv
  · refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, shift_one]; funext i
    have hi := i.isLt; have hn1 : n = 1 := by omega
    subst hn1; rw [Fin.sum_univ_one] at hv; rwa [Pi.zero_apply, Subsingleton.elim i 0, eq_comm]

/-- In `HoughtonGroup 2`, `beta (le_refl 2) * gen 0` belongs to `baseStabilizer 2`. -/
theorem beta_mul_gen_mem_baseStabilizer_two : beta (le_refl 2) * gen 0 ∈ baseStabilizer 2 := by
  simpa [beta_def] using (stabilizerGen (n := 2) 0).property

@[simp, grind =]
theorem shift_beta_mul_gen_two_zero :
    shift (beta (le_refl 2) * gen (0 : Fin (2 - 1))) 0 = -1 := by simp

/-- **Surjectivity of $t_0 : H_2 \to \mathbb{Z}$**: the ray-`0` shift homomorphism on
`baseStabilizer 2` is surjective onto `ℤ` (witnessed by powers of `beta * gen 0`). -/
theorem surjective_shift_zero_baseStabilizer_two :
    Function.Surjective (fun h : baseStabilizer 2 ↦ shift (h : HoughtonGroup 2) 0) := fun k ↦ by
  refine ⟨(stabilizerGen (n := 2) 0) ^ (-k), ?_⟩
  change shift (((stabilizerGen (n := 2) 0 : HoughtonGroup 2)) ^ (-k)) 0 = k
  rw [shift_zpow, shift_stabilizerGen]; simp

@[simp, grind =]
theorem range_shift_zero_baseStabilizer_two :
    Set.range (fun h : baseStabilizer 2 ↦ shift (h : HoughtonGroup 2) 0) = Set.univ :=
  Set.eq_univ_of_forall surjective_shift_zero_baseStabilizer_two

private def rayZeroUp (n : ℕ) (x : HoughtonRaySet n) : HoughtonRaySet n :=
  if x.1.val = 0 then (x.1, x.2 + 1) else x

private def rayZeroDown (n : ℕ) (x : HoughtonRaySet n) : HoughtonRaySet n :=
  if x.1.val = 0 then (x.1, x.2 - 1) else x

private theorem rayZeroDown_rayZeroUp (n : ℕ) (x : HoughtonRaySet n) :
    rayZeroDown n (rayZeroUp n x) = x := by
  rcases x with ⟨i, m⟩; dsimp only [rayZeroUp, rayZeroDown]; split_ifs <;> simp

private theorem rayZeroUp_rayZeroDown {n : ℕ} {x : HoughtonRaySet n}
    (hx : ¬ (x.1.val = 0 ∧ x.2 = 0)) : rayZeroUp n (rayZeroDown n x) = x := by
  rcases x with ⟨i, m⟩; dsimp only [rayZeroUp, rayZeroDown] at hx ⊢
  split_ifs with h
  · exact Prod.ext rfl (by omega)
  · rfl

private theorem not_isOrigin_rayZeroUp (n : ℕ) (x : HoughtonRaySet n) :
    ¬ ((rayZeroUp n x).1.val = 0 ∧ (rayZeroUp n x).2 = 0) := by
  rcases x with ⟨i, m⟩; dsimp only [rayZeroUp]; split_ifs with h <;> simp [h]

private theorem not_isOrigin_apply_of_mem_baseStabilizer {n : ℕ} {σ : HoughtonGroup n}
    (hσ : σ ∈ baseStabilizer n) {x : HoughtonRaySet n} (hx : ¬ (x.1.val = 0 ∧ x.2 = 0)) :
    ¬ (((σ : Equiv.Perm (HoughtonRaySet n)) x).1.val = 0 ∧
        ((σ : Equiv.Perm (HoughtonRaySet n)) x).2 = 0) := by
  rintro ⟨h1, h2⟩
  have h0 : 0 < n := by have := ((σ : Equiv.Perm (HoughtonRaySet n)) x).1.isLt; omega
  have heq : (σ : Equiv.Perm (HoughtonRaySet n)) x = (⟨0, h0⟩, 0) := Prod.ext (Fin.ext h1) h2
  have hx_eq : x = (⟨0, h0⟩, 0) :=
    (σ : Equiv.Perm (HoughtonRaySet n)).injective
      (heq.trans ((baseStabilizer_def n σ).mp hσ h0).symm)
  exact hx ⟨by rw [hx_eq], by rw [hx_eq]⟩

private def compressStabilizerPerm {n : ℕ} (σ : baseStabilizer n) :
    Equiv.Perm (HoughtonRaySet n) where
  toFun x := rayZeroDown n (((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) (rayZeroUp n x))
  invFun x := rayZeroDown n
    ((((σ⁻¹ : baseStabilizer n) : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) (rayZeroUp n x))
  left_inv x := by
    dsimp only
    rw [rayZeroUp_rayZeroDown
      (not_isOrigin_apply_of_mem_baseStabilizer σ.property (not_isOrigin_rayZeroUp n x))]
    change rayZeroDown n ((((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))⁻¹ *
      ((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))) (rayZeroUp n x)) = x
    rw [inv_mul_cancel, Equiv.Perm.one_apply, rayZeroDown_rayZeroUp]
  right_inv x := by
    dsimp only
    rw [rayZeroUp_rayZeroDown
      (not_isOrigin_apply_of_mem_baseStabilizer (σ⁻¹ : baseStabilizer n).property
        (not_isOrigin_rayZeroUp n x))]
    change rayZeroDown n ((((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) *
      ((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))⁻¹) (rayZeroUp n x)) = x
    rw [mul_inv_cancel, Equiv.Perm.one_apply, rayZeroDown_rayZeroUp]

private def expandStabilizerPerm {n : ℕ} (τ : Equiv.Perm (HoughtonRaySet n)) :
    Equiv.Perm (HoughtonRaySet n) where
  toFun x := if x.1.val = 0 ∧ x.2 = 0 then x else rayZeroUp n (τ (rayZeroDown n x))
  invFun x := if x.1.val = 0 ∧ x.2 = 0 then x else rayZeroUp n (τ⁻¹ (rayZeroDown n x))
  left_inv x := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact absurd h2 (not_isOrigin_rayZeroUp n _)
    · rw [rayZeroDown_rayZeroUp]
      change rayZeroUp n ((τ⁻¹ * τ) (rayZeroDown n x)) = x
      rw [inv_mul_cancel, Equiv.Perm.one_apply, rayZeroUp_rayZeroDown h1]
  right_inv x := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact absurd h2 (not_isOrigin_rayZeroUp n _)
    · rw [rayZeroDown_rayZeroUp]
      change rayZeroUp n ((τ * τ⁻¹) (rayZeroDown n x)) = x
      rw [mul_inv_cancel, Equiv.Perm.one_apply, rayZeroUp_rayZeroDown h1]

private theorem isEventuallyRayShift_compressStabilizerPerm {n : ℕ} (σ : baseStabilizer n) :
    (compressStabilizerPerm σ).IsEventuallyRayShift (shift (σ : HoughtonGroup n)) := by
  obtain ⟨M, hM⟩ := Equiv.Perm.isEventuallyRayShift_iff_exists_nat_bound.mp
    (isEventuallyRayShift_shift (σ : HoughtonGroup n))
  rw [Equiv.Perm.isEventuallyRayShift_iff_exists_nat_bound]
  by_cases hn : 0 < n
  · refine ⟨M + (shift (σ : HoughtonGroup n) ⟨0, hn⟩).natAbs + 1, fun i m hm ↦ ?_⟩
    have heval : compressStabilizerPerm σ (i, m) =
        rayZeroDown n (((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))
          (rayZeroUp n (i, m))) := rfl
    rw [heval]
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, hn⟩ from Fin.ext hi0]
      have hup : rayZeroUp n (⟨0, hn⟩, m) = (⟨0, hn⟩, m + 1) := rfl
      rw [hup]
      obtain ⟨h1, h2⟩ := hM ⟨0, hn⟩ (m + 1) (by omega)
      have h10 : (((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))
          (⟨0, hn⟩, m + 1)).1.val = 0 := by rw [h1]
      simp only [rayZeroDown, h10, ↓reduceIte]; exact ⟨h1, by omega⟩
    · have hup : rayZeroUp n (i, m) = (i, m) := by simp [rayZeroUp, hi0]
      rw [hup]
      obtain ⟨h1, h2⟩ := hM i m (by omega)
      have h10 : (((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) (i, m)).1.val ≠ 0 := by
        rw [h1]; exact hi0
      simp only [rayZeroDown, h10, ↓reduceIte]; exact ⟨h1, h2⟩
  · exact ⟨0, fun i ↦ absurd i.isLt (by omega)⟩

private theorem isEventuallyRayShift_expandStabilizerPerm {n : ℕ} (τ : HoughtonGroup n) :
    (expandStabilizerPerm (τ : Equiv.Perm (HoughtonRaySet n))).IsEventuallyRayShift (shift τ) := by
  obtain ⟨M, hM⟩ :=
    Equiv.Perm.isEventuallyRayShift_iff_exists_nat_bound.mp (isEventuallyRayShift_shift τ)
  rw [Equiv.Perm.isEventuallyRayShift_iff_exists_nat_bound]
  refine ⟨M + 1, fun i m hm ↦ ?_⟩
  have hm0 : ¬ (i.val = 0 ∧ m = 0) := by omega
  have heval : expandStabilizerPerm (τ : Equiv.Perm (HoughtonRaySet n)) (i, m) =
      rayZeroUp n ((τ : Equiv.Perm (HoughtonRaySet n)) (rayZeroDown n (i, m))) := by
    simp [expandStabilizerPerm, hm0]
  rw [heval]
  by_cases hi0 : i.val = 0
  · have hdown : rayZeroDown n (i, m) = (i, m - 1) := by simp [rayZeroDown, hi0]
    rw [hdown]
    obtain ⟨h1, h2⟩ := hM i (m - 1) (by omega)
    have h10 : ((τ : Equiv.Perm (HoughtonRaySet n)) (i, m - 1)).1.val = 0 := by rw [h1]; exact hi0
    simp only [rayZeroUp, h10, ↓reduceIte]; exact ⟨h1, by omega⟩
  · have hdown : rayZeroDown n (i, m) = (i, m) := by simp [rayZeroDown, hi0]
    rw [hdown]
    obtain ⟨h1, h2⟩ := hM i m (by omega)
    have h10 : ((τ : Equiv.Perm (HoughtonRaySet n)) (i, m)).1.val ≠ 0 := by rw [h1]; exact hi0
    simp only [rayZeroUp, h10, ↓reduceIte]; exact ⟨h1, h2⟩

/-- **Self-similarity group isomorphism $H_n \simeq* \mathcal{G}_n$**: conjugation by the ray-`0`
tail shift $(0, m) \mapsto (0, m + 1)$ induces a group isomorphism between `baseStabilizer n`
and `HoughtonGroup n` for every `n : ℕ`. -/
def baseStabilizerMulEquiv (n : ℕ) : baseStabilizer n ≃* HoughtonGroup n where
  toFun σ := ⟨compressStabilizerPerm σ,
    mem_houghtonGroup_iff.mpr ⟨_, isEventuallyRayShift_compressStabilizerPerm σ⟩⟩
  invFun τ := ⟨⟨expandStabilizerPerm (τ : Equiv.Perm (HoughtonRaySet n)),
    mem_houghtonGroup_iff.mpr ⟨_, isEventuallyRayShift_expandStabilizerPerm τ⟩⟩,
    (baseStabilizer_def n _).mpr fun _ ↦ rfl⟩
  left_inv σ := Subtype.ext <| Subtype.ext <| Equiv.ext fun x ↦ by
    change (if x.1.val = 0 ∧ x.2 = 0 then x else
      rayZeroUp n (rayZeroDown n (((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))
        (rayZeroUp n (rayZeroDown n x))))) =
      ((σ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) x
    split_ifs with hx
    · have h0 : 0 < n := by have := x.1.isLt; omega
      have hx_eq : x = (⟨0, h0⟩, 0) := Prod.ext (Fin.ext hx.1) hx.2
      rw [hx_eq, (baseStabilizer_def n _).mp σ.property h0]
    · rw [rayZeroUp_rayZeroDown hx,
        rayZeroUp_rayZeroDown (not_isOrigin_apply_of_mem_baseStabilizer σ.property hx)]
  right_inv τ := Subtype.ext <| Equiv.ext fun x ↦ by
    have hno := not_isOrigin_rayZeroUp n x
    change rayZeroDown n (if (rayZeroUp n x).1.val = 0 ∧ (rayZeroUp n x).2 = 0 then rayZeroUp n x
      else rayZeroUp n ((τ : Equiv.Perm (HoughtonRaySet n)) (rayZeroDown n (rayZeroUp n x)))) =
      (τ : Equiv.Perm (HoughtonRaySet n)) x
    simp only [hno, ↓reduceIte, rayZeroDown_rayZeroUp]
  map_mul' σ₁ σ₂ := Subtype.ext <| Equiv.ext fun x ↦ by
    change rayZeroDown n (((σ₁ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))
      (((σ₂ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n)) (rayZeroUp n x))) =
      rayZeroDown n (((σ₁ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))
        (rayZeroUp n (rayZeroDown n (((σ₂ : HoughtonGroup n) : Equiv.Perm (HoughtonRaySet n))
          (rayZeroUp n x)))))
    rw [rayZeroUp_rayZeroDown
      (not_isOrigin_apply_of_mem_baseStabilizer σ₂.property (not_isOrigin_rayZeroUp n x))]

/-- `baseStabilizerMulEquiv n` preserves the ray-shift vector `shift`. -/
@[simp, grind =]
theorem shift_baseStabilizerMulEquiv {n : ℕ} (σ : baseStabilizer n) :
    shift (baseStabilizerMulEquiv n σ) = shift (σ : HoughtonGroup n) :=
  shift_eq_iff.mpr (isEventuallyRayShift_compressStabilizerPerm σ)

@[simp, grind =]
theorem shift_baseStabilizerMulEquiv_symm {n : ℕ} (τ : HoughtonGroup n) :
    shift ((baseStabilizerMulEquiv n).symm τ : HoughtonGroup n) = shift τ :=
  shift_eq_iff.mpr (isEventuallyRayShift_expandStabilizerPerm τ)

end HoughtonGroup
