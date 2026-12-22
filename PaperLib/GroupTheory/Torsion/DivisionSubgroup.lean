module

public import PaperLib.Algebra.Divisibility.GrothendieckRank
public import Mathlib.GroupTheory.Divisible

import Mathlib.RingTheory.Flat.Localization

/-!
# Division Subgroups, Divisibility, Rational Rank, and Torsion Permanence

This module develops the division closure (saturation) $\overline{\Gamma}^{\mathrm{div}}$ of an
additive subgroup $\Gamma \le M$ inside an additive commutative group $M$, the divisibility mixin
`PaperLib.AddCommGroup.IsDivisible`, the finite rational rank mixin
  `PaperLib.AddCommGroup.HasFiniteRatRank` and
rational rank characterizations for `AddCommGroup.ratRank` and `AddCommGroup.cardinalRatRank` via
$\mathbb{Q} \otimes_{\mathbb{Z}} \Gamma$, and multiplicative and additive torsion permanence
and dependent-product equivalences.

## Main declarations

- `(divisionSubgroup AddSubgroup)`, `AddSubgroup.divisionSubgroup_eq_comap_torsion`,
  `AddSubgroup.instIsAddTorsionFreeQuotientDivisionSubgroup`: division closure, quotient torsion
  preimage characterization, and torsion-freeness of $M / \overline{\Gamma}^{\mathrm{div}}$.
- `PaperLib.AddCommGroup.IsDivisible`: `Prop`-valued mixin class for divisible additive
  commutative groups.
- `PaperLib.AddCommGroup.HasFiniteRatRank`, `AddCommGroup.ratRank_eq_zero_iff`: finite rational
  rank mixin
  and periodicity characterization of rational rank zero.
- `(divisionSubgroupRatEquiv AddSubgroup)`, `AddSubgroup.cardinalRatRank_divisionSubgroup_eq`,
  `AddSubgroup.ratRank_divisionSubgroup_eq`,
  `AddSubgroup.hasFiniteRatRank_iff_le_divisionSubgroup_fg`:
  rationalization equivalence, rational rank invariance, and finite-generation division-closure
  characterization.
- `IsMulTorsion.prod`, `isMulTorsion_prod_iff`, `IsMulTorsion.pi`,
  `not_isMulTorsion_of_surjective_prod`, `Subgroup.isMulTorsion_iff_of_finiteIndex`,
  `Subgroup.exists_not_isOfFinOrder_iff_of_finiteIndex`: torsion and infinite-order permanence.
- `MulEquiv.piFinZero`, `MulEquiv.piFinSucc`, `MulEquiv.piFinTwo`, `MulEquiv.piCongrLeft'`:
  dependent product equivalences.

## References

* Emiliano Ambrosi, *Perfect points of abelian varieties*, arXiv:2103.16568 (2021) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### Division Subgroups -/

section DivisionSubgroup

namespace PaperLib.AddSubgroup
open _root_.AddSubgroup

section AmbientGroup

variable {M : Type*} [AddCommGroup M]

/-- The division subgroup (or saturation) $\overline{\Gamma}^{\mathrm{div}}$ of an additive subgroup
$\Gamma \le M$, consisting of all elements $x \in M$ such that $n \cdot x \in \Gamma$ for some
positive integer $n \ge 1$. -/
def divisionSubgroup (Γ : AddSubgroup M) : AddSubgroup M where
  carrier := {x : M | ∃ n : ℕ, 0 < n ∧ n • x ∈ Γ}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have hmx : (m * n) • x ∈ Γ := by rw [mul_comm, mul_smul]; exact nsmul_mem hx n
    have hny : (m * n) • y ∈ Γ := by rw [mul_smul]; exact nsmul_mem hy m
    simpa only [smul_add] using Γ.add_mem hmx hny
  neg_mem' := fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, by simpa only [smul_neg] using Γ.neg_mem hx⟩

/-- Definitional carrier formula for `(divisionSubgroup AddSubgroup) Γ`. -/
lemma divisionSubgroup_def (Γ : AddSubgroup M) :
    (divisionSubgroup Γ : Set M) = {x : M | ∃ n : ℕ, 0 < n ∧ n • x ∈ Γ} := by rfl

/-- Membership criterion for the division subgroup `(divisionSubgroup AddSubgroup) Γ`. -/
@[grind =]
lemma mem_divisionSubgroup_iff {Γ : AddSubgroup M} {x : M} :
    x ∈ divisionSubgroup Γ ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ Γ := Iff.rfl

/-- Every additive subgroup $\Gamma \le M$ is contained in $\overline{\Gamma}^{\mathrm{div}}$. -/
theorem le_divisionSubgroup (Γ : AddSubgroup M) : Γ ≤ divisionSubgroup Γ :=
  fun x hx ↦ ⟨1, Nat.one_pos, by simpa only [one_smul] using hx⟩

/-- The division subgroup of the full group $\top \le M$ is $\top$. -/
@[simp, grind =]
theorem divisionSubgroup_top : divisionSubgroup (⊤ : AddSubgroup M) = ⊤ :=
  eq_top_iff.mpr (le_divisionSubgroup ⊤)

/-- The torsion subgroup $M_{\mathrm{tors}}$ is contained in $\overline{\Gamma}^{\mathrm{div}}$. -/
theorem torsion_le_divisionSubgroup (Γ : AddSubgroup M) :
    AddCommGroup.torsion M ≤ divisionSubgroup Γ := fun x hx ↦ by
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion x).mp hx)
  exact ⟨n, hn, hnx.symm ▸ Γ.zero_mem⟩

/-- For any $\Gamma \le M$, $\Gamma + M_{\mathrm{tors}} \le \overline{\Gamma}^{\mathrm{div}}$. -/
theorem sup_torsion_le_divisionSubgroup (Γ : AddSubgroup M) :
    Γ ⊔ AddCommGroup.torsion M ≤ divisionSubgroup Γ :=
  sup_le (le_divisionSubgroup Γ) (torsion_le_divisionSubgroup Γ)

/-- The division subgroup of $\{0\} \le M$ equals $M_{\mathrm{tors}}$. -/
@[simp, grind =]
theorem divisionSubgroup_bot :
    divisionSubgroup (⊥ : AddSubgroup M) = AddCommGroup.torsion M := by
  ext x
  simp only [mem_divisionSubgroup_iff, AddSubgroup.mem_bot, AddCommGroup.mem_torsion,
    isOfFinAddOrder_iff_nsmul_eq_zero]

/-- Forming the division subgroup is monotone with respect to subgroup inclusion. -/
theorem divisionSubgroup_mono {Γ₁ Γ₂ : AddSubgroup M} (h : Γ₁ ≤ Γ₂) :
    divisionSubgroup Γ₁ ≤ divisionSubgroup Γ₂ :=
  fun _ ⟨n, hn, hx⟩ ↦ ⟨n, hn, h hx⟩

/-- Forming the division subgroup is idempotent:
$\overline{\overline{\Gamma}^{\mathrm{div}}}^{\mathrm{div}} = \overline{\Gamma}^{\mathrm{div}}$. -/
@[simp, grind =]
theorem divisionSubgroup_idem (Γ : AddSubgroup M) :
    divisionSubgroup (divisionSubgroup Γ) = divisionSubgroup Γ :=
  le_antisymm (fun x ⟨m, hm, n, hn, hmn⟩ ↦ ⟨n * m, Nat.mul_pos hn hm, (mul_smul n m x).symm ▸ hmn⟩)
    (le_divisionSubgroup (divisionSubgroup Γ))

/-- Forming the division subgroup absorbs the torsion subgroup:
$\overline{\Gamma + M_{\mathrm{tors}}}^{\mathrm{div}} = \overline{\Gamma}^{\mathrm{div}}$. -/
@[simp, grind =]
theorem divisionSubgroup_sup_torsion (Γ : AddSubgroup M) :
    divisionSubgroup (Γ ⊔ AddCommGroup.torsion M) = divisionSubgroup Γ :=
  le_antisymm
    ((divisionSubgroup_mono (sup_torsion_le_divisionSubgroup Γ)).trans (divisionSubgroup_idem Γ).le)
    (divisionSubgroup_mono le_sup_left)

/-- Any element $x \in M$ with a nonzero integer multiple $k \cdot x \in \Gamma$ ($k \ne 0$) lies
in the division subgroup $\overline{\Gamma}^{\mathrm{div}}$. -/
theorem mem_divisionSubgroup_of_zsmul {Γ : AddSubgroup M} {x : M} {k : ℤ}
    (hk : k ≠ 0) (hx : k • x ∈ Γ) : x ∈ divisionSubgroup Γ := by
  refine ⟨k.natAbs, Int.natAbs_pos.mpr hk, ?_⟩
  rcases Int.natAbs_eq k with hsign | hsign
  · rwa [← natCast_zsmul, ← hsign]
  · have hneg : -((k.natAbs : ℤ) • x) = k • x := by rw [← neg_smul, ← hsign]
    rw [← natCast_zsmul, neg_eq_iff_eq_neg.mp hneg]
    exact Γ.neg_mem hx

/-- Characterization of $\overline{\Gamma}^{\mathrm{div}}$ via nonzero integer multiples. -/
theorem mem_divisionSubgroup_iff_zsmul {Γ : AddSubgroup M} {x : M} :
    x ∈ divisionSubgroup Γ ↔ ∃ k : ℤ, k ≠ 0 ∧ k • x ∈ Γ :=
  ⟨fun ⟨n, hn, hnx⟩ ↦ ⟨n, Nat.cast_ne_zero.mpr hn.ne', (natCast_zsmul x n).symm ▸ hnx⟩,
    fun ⟨_, hk, hkx⟩ ↦ mem_divisionSubgroup_of_zsmul hk hkx⟩

/-- The division subgroup $\overline{\Gamma}^{\mathrm{div}}$ equals the preimage of the torsion
subgroup of the quotient $M \mathbin{/} \Gamma$ under the canonical quotient projection. -/
theorem divisionSubgroup_eq_comap_torsion (Γ : AddSubgroup M) :
    divisionSubgroup Γ = (AddCommGroup.torsion (M ⧸ Γ)).comap (QuotientAddGroup.mk' Γ) := by
  ext x
  simp only [mem_divisionSubgroup_iff, mem_comap, QuotientAddGroup.mk'_apply,
    AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.eq_zero_iff]

/-- The quotient of an additive commutative group $M$ by the division subgroup
$\overline{\Gamma}^{\mathrm{div}}$ of any subgroup $\Gamma \le M$ is torsion-free. -/
instance instIsAddTorsionFreeQuotientDivisionSubgroup (Γ : AddSubgroup M) :
    IsAddTorsionFree (M ⧸ divisionSubgroup Γ) where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn a b _ hab := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    rw [← sub_eq_zero, ← smul_sub, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff] at hab
    have hmem : x - y ∈ divisionSubgroup (divisionSubgroup Γ) :=
      ⟨n, Nat.pos_of_ne_zero hn, hab⟩
    rwa [divisionSubgroup_idem] at hmem

end AmbientGroup

section Functoriality

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Image inclusion $f(\overline{\Gamma}^{\mathrm{div}}) \le \overline{f(\Gamma)}^{\mathrm{div}}$
for any additive homomorphism $f : M \to+ N$. -/
theorem map_divisionSubgroup_le (f : M →+ N) (Γ : AddSubgroup M) :
    (divisionSubgroup Γ).map f ≤ divisionSubgroup (Γ.map f) := by
  rintro _ ⟨x, ⟨n, hn, hnx⟩, rfl⟩
  exact ⟨n, hn, n • x, hnx, map_nsmul f n x⟩

/-- Preimage commutes with division closure:
$f^{-1}(\overline{\Lambda}^{\mathrm{div}}) = \overline{f^{-1}(\Lambda)}^{\mathrm{div}}$. -/
@[simp, grind =]
theorem comap_divisionSubgroup (f : M →+ N) (Λ : AddSubgroup N) :
    (divisionSubgroup Λ).comap f = divisionSubgroup (Λ.comap f) := by
  ext x; simp only [mem_comap, mem_divisionSubgroup_iff, map_nsmul]

/-- Additive group isomorphisms commute with `(divisionSubgroup AddSubgroup)`. -/
@[simp, grind =]
theorem map_divisionSubgroup_equiv (e : M ≃+ N) (Γ : AddSubgroup M) :
    (divisionSubgroup Γ).map (e : M →+ N) = divisionSubgroup (Γ.map (e : M →+ N)) := by
  refine le_antisymm (map_divisionSubgroup_le (e : M →+ N) Γ) ?_
  rintro y ⟨n, hn, x, hx, hnx⟩
  refine ⟨e.symm y, ⟨n, hn, ?_⟩, e.apply_symm_apply y⟩
  have h1 : e (n • e.symm y) = e x := by
    rw [map_nsmul, e.apply_symm_apply]; exact hnx.symm
  rwa [e.injective h1]

end Functoriality

end PaperLib.AddSubgroup

end DivisionSubgroup

/-! ### Divisible Additive Commutative Groups -/

section DivisibleAddGroup
open PaperLib.AddSubgroup

namespace PaperLib.AddCommGroup
open _root_.AddCommGroup
open PaperLib.AddSubgroup

/-- Mixin class asserting that an additive commutative group $M$ is divisible: for every $x \in M$
and every positive integer $n \ge 1$, there exists $y \in M$ with $n \cdot y = x$. -/
class IsDivisible (M : Type*) [AddCommGroup M] : Prop where
  /-- Existence of an $n$-th division preimage for every $x \in M$ and $n \ge 1$. -/
  exists_nsmul_eq : ∀ (x : M) (n : ℕ), 0 < n → ∃ y : M, n • y = x

/-- Characterization of `PaperLib.AddCommGroup.IsDivisible M` by surjectivity of positive-integer
multiples. -/
@[grind =]
lemma isDivisible_iff (M : Type*) [AddCommGroup M] :
    IsDivisible M ↔ ∀ (x : M) (n : ℕ), 0 < n → ∃ y : M, n • y = x :=
  ⟨fun h ↦ h.exists_nsmul_eq, fun h ↦ ⟨h⟩⟩

/-- An additive commutative group $M$ satisfies `PaperLib.AddCommGroup.IsDivisible` if and only if
it satisfies `IsDivisibleBy M ℕ`. -/
theorem isDivisible_iff_divisibleByNat (M : Type*) [AddCommGroup M] :
    IsDivisible M ↔ IsDivisibleBy M ℕ :=
  ⟨fun h ↦ (isDivisibleBy_iff_smul_surjective M ℕ).mpr fun hn x ↦
      h.exists_nsmul_eq x _ (Nat.pos_of_ne_zero hn),
    fun _ ↦ ⟨fun x _ hn ↦ IsDivisibleBy.surjective_smul M ℕ hn.ne' x⟩⟩

/-- Every `IsDivisibleBy M ℕ` additive commutative group satisfies
`PaperLib.AddCommGroup.IsDivisible`. -/
instance instIsDivisibleOfDivisibleByNat (M : Type*) [AddCommGroup M] [IsDivisibleBy M ℕ] :
    IsDivisible M :=
  (isDivisible_iff_divisibleByNat M).mpr inferInstance

/-- Divisibility of additive commutative groups is invariant under additive group isomorphisms. -/
theorem isDivisible_congr {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) :
    IsDivisible M ↔ IsDivisible N := by
  simp only [isDivisible_iff]
  exact ⟨fun h y n hn ↦ let ⟨x, hx⟩ := h (e.symm y) n hn
      ⟨e x, by rw [← map_nsmul, hx, e.apply_symm_apply]⟩,
    fun h x n hn ↦ let ⟨y, hy⟩ := h (e x) n hn
      ⟨e.symm y, by rw [← map_nsmul, hy, e.symm_apply_apply]⟩⟩

/-- The additive group $\mathbb{Q}$ of rational numbers is divisible. -/
instance instIsDivisibleRat : IsDivisible ℚ where
  exists_nsmul_eq q n hn :=
    ⟨q / (n : ℚ), by rw [nsmul_eq_mul, mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hn.ne')]⟩

/-- Non-vacuity witness: there exists a nontrivial divisible additive commutative group. -/
theorem exists_isDivisible :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Nontrivial M), IsDivisible M :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance⟩

/-- The additive group $\mathbb{Z}$ of integers is not divisible. -/
theorem not_isDivisible_int : ¬ IsDivisible ℤ := fun h ↦ by
  obtain ⟨y, hy⟩ := h.exists_nsmul_eq 1 2 Nat.two_pos
  rw [nsmul_eq_mul] at hy; omega

/-- Non-tautology witness: there exists a nontrivial additive commutative group that is not
divisible. -/
theorem exists_not_isDivisible :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Nontrivial M), ¬ IsDivisible M :=
  ⟨ℤ, inferInstance, inferInstance, not_isDivisible_int⟩

end PaperLib.AddCommGroup

namespace PaperLib.AddSubgroup
open _root_.AddSubgroup

/-- If an additive commutative group $M$ is divisible, then for every subgroup $\Gamma \le M$, its
division subgroup $\overline{\Gamma}^{\mathrm{div}}$ is also a divisible additive group. -/
instance instIsDivisibleDivisionSubgroup {M : Type*} [AddCommGroup M]
  [PaperLib.AddCommGroup.IsDivisible M]
    (Γ : AddSubgroup M) : PaperLib.AddCommGroup.IsDivisible (divisionSubgroup Γ) where
  exists_nsmul_eq := by
    rintro ⟨x, m, hm, hmx⟩ n hn
    obtain ⟨y, rfl⟩ := PaperLib.AddCommGroup.IsDivisible.exists_nsmul_eq x n hn
    exact ⟨⟨y, m * n, Nat.mul_pos hm hn, (mul_smul m n y).symm ▸ hmx⟩, Subtype.ext rfl⟩

/-- Explicit theorem form of divisibility of $\overline{\Gamma}^{\mathrm{div}}$ when $M$ is
divisible. -/
theorem isDivisible_divisionSubgroup {M : Type*} [AddCommGroup M]
    (hM : PaperLib.AddCommGroup.IsDivisible M) (Γ : AddSubgroup M) :
    PaperLib.AddCommGroup.IsDivisible (divisionSubgroup Γ) :=
  @instIsDivisibleDivisionSubgroup M _ hM Γ

end PaperLib.AddSubgroup

end DivisibleAddGroup

/-! ### Finite Rational Rank and Rationalization Isomorphism -/

section RationalRank
open PaperLib.AddSubgroup PaperLib.AddCommGroup

open scoped TensorProduct

namespace PaperLib.AddCommGroup
open _root_.AddCommGroup
open PaperLib.AddSubgroup

/-- Mixin class asserting that an additive commutative group $\Gamma$ has finite rational rank,
i.e., $\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} \Gamma) < \infty$. -/
class HasFiniteRatRank (Γ : Type*) [AddCommGroup Γ] : Prop where
  /-- Finite-dimensionality of $\mathbb{Q} \otimes_{\mathbb{Z}} \Gamma$ over $\mathbb{Q}$. -/
  finite_rat_tensor : Module.Finite ℚ (ℚ ⊗[ℤ] Γ)

attribute [instance] HasFiniteRatRank.finite_rat_tensor

/-- Characterization of `PaperLib.AddCommGroup.HasFiniteRatRank Γ` as finite-dimensionality of
$\mathbb{Q} \otimes_{\mathbb{Z}} \Gamma$ over $\mathbb{Q}$. -/
@[grind =]
lemma hasFiniteRatRank_iff (Γ : Type*) [AddCommGroup Γ] :
    HasFiniteRatRank Γ ↔ Module.Finite ℚ (ℚ ⊗[ℤ] Γ) :=
  ⟨fun h ↦ h.finite_rat_tensor, fun h ↦ ⟨h⟩⟩

/-- Any subsingleton additive commutative group has rational rank $0$. -/
@[grind =]
theorem ratRank_subsingleton (Γ : Type*) [AddCommGroup Γ] [Subsingleton Γ] :
    ratRank Γ = 0 := by
  rw [ratRank_def]
  exact Module.finrank_zero_of_subsingleton

private lemma isLocalizedModule_mk_rat (Γ : Type*) [AddCommGroup Γ] :
    IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ Γ 1) :=
  (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr
    (TensorProduct.isBaseChange ℤ Γ ℚ)

/-- Finite rational rank is invariant under additive group isomorphisms. -/
theorem hasFiniteRatRank_congr {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) : HasFiniteRatRank M ↔ HasFiniteRatRank N := by
  simp only [hasFiniteRatRank_iff]
  let eQ := LinearEquiv.baseChange ℤ ℚ M N e.toIntLinearEquiv
  exact ⟨fun _ ↦ Module.Finite.equiv eQ, fun _ ↦ Module.Finite.equiv eQ.symm⟩

/-- For an additive commutative group $\Gamma$ of finite rational rank, its rational rank is $0$
if and only if every element of $\Gamma$ has finite additive order. -/
theorem ratRank_eq_zero_iff {Γ : Type*} [AddCommGroup Γ] (hΓ : HasFiniteRatRank Γ) :
    ratRank Γ = 0 ↔ ∀ x : Γ, IsOfFinAddOrder x := by
  have : Module.Finite ℚ (ℚ ⊗[ℤ] Γ) := hΓ.finite_rat_tensor
  let mkG := TensorProduct.mk ℤ ℚ Γ 1
  have : IsLocalizedModule (nonZeroDivisors ℤ) mkG := isLocalizedModule_mk_rat Γ
  rw [ratRank_def, Module.finrank_zero_iff]
  constructor
  · intro hsub x
    obtain ⟨m, hm⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) mkG).mp
      (Subsingleton.elim (mkG x) 0)
    exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m.val, mem_nonZeroDivisors_iff_ne_zero.mp
        m.property,
      by simpa only [Submonoid.smul_def] using hm⟩
  · intro htor
    refine ⟨fun u v ↦ ?_⟩
    suffices hzero : ∀ z : ℚ ⊗[ℤ] Γ, z = 0 from (hzero u).trans (hzero v).symm
    refine fun z ↦ TensorProduct.inductionOn z (fun q x ↦ ?_)
      (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htor x)
    have hq : q = (n : ℤ) • (q / (n : ℚ)) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hn.ne')]
    rw [hq, TensorProduct.smul_tmul, natCast_zsmul, hnx, TensorProduct.tmul_zero]

/-- The additive group $\mathbb{Z}$ has finite rational rank. -/
instance instHasFiniteRatRankInt : HasFiniteRatRank ℤ where
  finite_rat_tensor := Module.Finite.base_change ℤ ℚ ℤ

/-- Non-vacuity witness: there exists a nontrivial additive group of finite rational rank. -/
theorem exists_hasFiniteRatRank :
    ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Nontrivial Γ), HasFiniteRatRank Γ :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance⟩

/-- The free abelian group $\bigoplus_{i \in \mathbb{N}} \mathbb{Z}$ on infinitely many generators
does not have finite rational rank. -/
theorem not_hasFiniteRatRank_finsupp : ¬ HasFiniteRatRank (ℕ →₀ ℤ) := fun hfin ↦ by
  have : Module.Finite ℚ (ℚ ⊗[ℤ] (ℕ →₀ ℤ)) := hfin.finite_rat_tensor
  let φ : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℚ) := Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ)
  let ψ : (ℚ ⊗[ℤ] (ℕ →₀ ℤ)) →ₗ[ℚ] (ℕ →₀ ℚ) := LinearMap.liftBaseChange ℚ φ
  have hsurj : Function.Surjective ψ := fun f ↦
    Finsupp.induction f ⟨0, map_zero ψ⟩ fun i q _ _ _ ⟨t, ht⟩ ↦
      ⟨q ⊗ₜ[ℤ] Finsupp.single i 1 + t, by rw [map_add, LinearMap.liftBaseChange_tmul, ht]; simp [φ]⟩
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.of_surjective ψ hsurj
  have : Finite ℕ := (Finsupp.linearIndependent_single_one ℚ ℕ).finite
  exact not_finite ℕ

/-- Non-tautology witness: there exists a nontrivial additive commutative group without finite
rational rank. -/
theorem exists_not_hasFiniteRatRank :
    ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Nontrivial Γ), ¬ HasFiniteRatRank Γ :=
  ⟨ℕ →₀ ℤ, inferInstance, inferInstance, not_hasFiniteRatRank_finsupp⟩

end PaperLib.AddCommGroup

namespace PaperLib.AddSubgroup
open _root_.AddSubgroup

variable {M : Type*} [AddCommGroup M]

/-- Base change to $\mathbb{Q}$ preserves injectivity of additive subgroup inclusions. -/
theorem injective_inclusion_baseChange_rat {Γ₁ Γ₂ : AddSubgroup M} (h : Γ₁ ≤ Γ₂) :
    Function.Injective ((AddSubgroup.inclusion h).toIntLinearMap.baseChange ℚ) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (AddSubgroup.inclusion h).toIntLinearMap (AddSubgroup.inclusion_injective h)

/-- Canonical $\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} \Gamma \simeq_{\mathbb{Q}}
\mathbb{Q} \otimes_{\mathbb{Z}} \overline{\Gamma}^{\mathrm{div}}$ induced by the subgroup
inclusion $\Gamma \hookrightarrow \overline{\Gamma}^{\mathrm{div}}$. -/
noncomputable def divisionSubgroupRatEquiv (Γ : AddSubgroup M) :
    (ℚ ⊗[ℤ] Γ) ≃ₗ[ℚ] (ℚ ⊗[ℤ] divisionSubgroup Γ) :=
  LinearEquiv.ofBijective
    ((AddSubgroup.inclusion (le_divisionSubgroup Γ)).toIntLinearMap.baseChange ℚ)
    ⟨injective_inclusion_baseChange_rat (le_divisionSubgroup Γ), by
      let incl := (AddSubgroup.inclusion (le_divisionSubgroup Γ)).toIntLinearMap
      refine fun z ↦ TensorProduct.inductionOn z (fun q y ↦ ?_)
        (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
      obtain ⟨n, hn, hny⟩ := y.property
      refine ⟨(q / (n : ℚ)) ⊗ₜ[ℤ] ⟨n • y.val, hny⟩, ?_⟩
      have hy_eq : incl ⟨n • y.val, hny⟩ = (n : ℤ) • y := Subtype.ext (natCast_zsmul y.val n).symm
      rw [LinearMap.baseChange_tmul, hy_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hn.ne')]⟩

/-- Definitional equation for the linear map underlying `(divisionSubgroupRatEquiv AddSubgroup)`. -/
lemma divisionSubgroupRatEquiv_def (Γ : AddSubgroup M) :
    (divisionSubgroupRatEquiv Γ).toLinearMap =
      (AddSubgroup.inclusion (le_divisionSubgroup Γ)).toIntLinearMap.baseChange ℚ := by rfl

/-- Evaluation of `(divisionSubgroupRatEquiv AddSubgroup) Γ` on a pure tensor $q \otimes g$. -/
@[simp, grind =]
theorem divisionSubgroupRatEquiv_tmul (Γ : AddSubgroup M) (q : ℚ) (g : Γ) :
    divisionSubgroupRatEquiv Γ (q ⊗ₜ[ℤ] g) =
        q ⊗ₜ[ℤ] ⟨g.val, le_divisionSubgroup Γ g.property⟩ := by rfl

/-- Evaluation of `((divisionSubgroupRatEquiv AddSubgroup) Γ).symm` on an embedded pure tensor. -/
@[simp, grind =]
theorem divisionSubgroupRatEquiv_symm_tmul (Γ : AddSubgroup M) (q : ℚ) (g : Γ) :
    (divisionSubgroupRatEquiv Γ).symm (q ⊗ₜ[ℤ] ⟨g.val, le_divisionSubgroup Γ g.property⟩) =
        q ⊗ₜ[ℤ] g :=
  (divisionSubgroupRatEquiv Γ).symm_apply_apply (q ⊗ₜ[ℤ] g)

/-- Inverse formula for `(divisionSubgroupRatEquiv AddSubgroup)` given $n \cdot y \in \Gamma$. -/
theorem divisionSubgroupRatEquiv_symm_nsmul (Γ : AddSubgroup M) (q : ℚ)
    (y : divisionSubgroup Γ) {n : ℕ} (hn : 0 < n) (hny : n • y.val ∈ Γ) :
    (divisionSubgroupRatEquiv Γ).symm (q ⊗ₜ[ℤ] y) = (q / (n : ℚ)) ⊗ₜ[ℤ] ⟨n • y.val, hny⟩ := by
  apply (divisionSubgroupRatEquiv Γ).injective
  have hy_eq : (⟨n • y.val, le_divisionSubgroup Γ hny⟩ : divisionSubgroup Γ) = (n : ℤ) • y :=
    Subtype.ext (natCast_zsmul y.val n).symm
  rw [LinearEquiv.apply_symm_apply, divisionSubgroupRatEquiv_tmul, hy_eq, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast,
    mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hn.ne')]

/-- $\overline{\Gamma}^{\mathrm{div}}$ has finite rational rank if and only if $\Gamma$ does. -/
theorem hasFiniteRatRank_divisionSubgroup_iff (Γ : AddSubgroup M) :
    PaperLib.AddCommGroup.HasFiniteRatRank (divisionSubgroup Γ) ↔
        PaperLib.AddCommGroup.HasFiniteRatRank Γ := by
  simp only [AddCommGroup.hasFiniteRatRank_iff]
  exact ⟨fun _ ↦ Module.Finite.equiv (divisionSubgroupRatEquiv Γ).symm,
    fun _ ↦ Module.Finite.equiv (divisionSubgroupRatEquiv Γ)⟩

/-- Whenever $\Gamma \le M$ has finite rational rank, its division subgroup
$\overline{\Gamma}^{\mathrm{div}}$ has finite rational rank. -/
instance instHasFiniteRatRankDivisionSubgroup (Γ : AddSubgroup M)
    [PaperLib.AddCommGroup.HasFiniteRatRank Γ] : PaperLib.AddCommGroup.HasFiniteRatRank
        (divisionSubgroup Γ) :=
  (hasFiniteRatRank_divisionSubgroup_iff Γ).mpr inferInstance

/-- Cardinal $\mathbb{Q}$-rank invariance for $\overline{\Gamma}^{\mathrm{div}}$. -/
theorem rank_divisionSubgroup_eq (Γ : AddSubgroup M) :
    Module.rank ℚ (ℚ ⊗[ℤ] divisionSubgroup Γ) = Module.rank ℚ (ℚ ⊗[ℤ] Γ) :=
  (divisionSubgroupRatEquiv Γ).symm.rank_eq

/-- The cardinal rational rank of $\overline{\Gamma}^{\mathrm{div}}$ equals the cardinal rational
rank of $\Gamma$. -/
theorem cardinalRatRank_divisionSubgroup_eq (Γ : AddSubgroup M) :
    AddCommGroup.cardinalRatRank (divisionSubgroup Γ) = AddCommGroup.cardinalRatRank Γ := by
  rw [AddCommGroup.cardinalRatRank_def, AddCommGroup.cardinalRatRank_def]
  exact rank_divisionSubgroup_eq Γ

/-- The rational rank of $\overline{\Gamma}^{\mathrm{div}}$ equals the rational rank of $\Gamma$. -/
@[simp]
theorem ratRank_divisionSubgroup_eq (Γ : AddSubgroup M) :
    AddCommGroup.ratRank (divisionSubgroup Γ) = AddCommGroup.ratRank Γ := by
  rw [AddCommGroup.ratRank_def, AddCommGroup.ratRank_def]
  exact (divisionSubgroupRatEquiv Γ).symm.finrank_eq

/-- Any subgroup contained in a subgroup of finite rational rank also has finite rational rank. -/
theorem hasFiniteRatRank_of_le {Γ₁ Γ₂ : AddSubgroup M}
    (h : Γ₁ ≤ Γ₂) (hfin : PaperLib.AddCommGroup.HasFiniteRatRank Γ₂) :
    PaperLib.AddCommGroup.HasFiniteRatRank Γ₁ := by
  rw [AddCommGroup.hasFiniteRatRank_iff] at hfin ⊢
  exact Module.Finite.of_injective _ (injective_inclusion_baseChange_rat h)

/-- Every finitely generated subgroup $\Gamma \le M$ has finite rational rank. -/
theorem hasFiniteRatRank_of_fg {Γ : AddSubgroup M} (hΓ : Γ.FG) :
    PaperLib.AddCommGroup.HasFiniteRatRank Γ := by
  rw [AddCommGroup.hasFiniteRatRank_iff]
  have hmod : (AddSubgroup.toIntSubmodule Γ).FG := by
    rwa [Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup]
  have : Module.Finite ℤ Γ := Module.Finite.iff_fg.mpr hmod
  exact Module.Finite.base_change ℤ ℚ Γ

/-- For any finitely generated $\Gamma \le M$, $\overline{\Gamma}^{\mathrm{div}}$ has finite
rational rank. -/
theorem hasFiniteRatRank_divisionSubgroup_of_fg {Γ : AddSubgroup M} (hΓ : Γ.FG) :
    PaperLib.AddCommGroup.HasFiniteRatRank (divisionSubgroup Γ) :=
  (hasFiniteRatRank_divisionSubgroup_iff Γ).mpr (hasFiniteRatRank_of_fg hΓ)

variable (M) in
/-- The torsion subgroup $M_{\mathrm{tors}}$ of any `AddCommGroup` has finite rational rank. -/
instance instHasFiniteRatRankTorsion :
    PaperLib.AddCommGroup.HasFiniteRatRank (AddCommGroup.torsion M) := by
  rw [← divisionSubgroup_bot (M := M)]
  exact hasFiniteRatRank_divisionSubgroup_of_fg AddSubgroup.FG.bot

variable (M) in
/-- Explicit theorem form of finite rational rank for $M_{\mathrm{tors}}$. -/
theorem hasFiniteRatRank_torsion :
    PaperLib.AddCommGroup.HasFiniteRatRank (AddCommGroup.torsion M) :=
  inferInstance

variable (M) in
/-- The torsion subgroup $M_{\mathrm{tors}}$ of any `AddCommGroup` has rational rank $0$. -/
@[simp, grind =]
theorem ratRank_torsion_eq_zero :
    AddCommGroup.ratRank (AddCommGroup.torsion M) = 0 := by
  rw [← divisionSubgroup_bot (M := M), ratRank_divisionSubgroup_eq,
    AddCommGroup.ratRank_subsingleton]

/-- If $\Gamma_0 \le \Gamma$ induces a surjective $\mathbb{Q}$-base-change homomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} \Gamma_0 \to \mathbb{Q} \otimes_{\mathbb{Z}} \Gamma$, then
$\Gamma \le \overline{\Gamma_0}^{\mathrm{div}}$. -/
theorem le_divisionSubgroup_of_surjective_baseChange {Γ₀ Γ : AddSubgroup M} (hle : Γ₀ ≤ Γ)
    (hsurj : Function.Surjective ((AddSubgroup.inclusion hle).toIntLinearMap.baseChange ℚ)) :
    Γ ≤ divisionSubgroup Γ₀ := by
  let incl := (AddSubgroup.inclusion hle).toIntLinearMap
  let mkG := TensorProduct.mk ℤ ℚ Γ 1
  let mkG₀ := TensorProduct.mk ℤ ℚ Γ₀ 1
  have : IsLocalizedModule (nonZeroDivisors ℤ) mkG :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr
      (TensorProduct.isBaseChange ℤ Γ ℚ)
  have : IsLocalizedModule (nonZeroDivisors ℤ) mkG₀ :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr
      (TensorProduct.isBaseChange ℤ Γ₀ ℚ)
  intro x hx
  obtain ⟨u, hu⟩ := hsurj ((1 : ℚ) ⊗ₜ[ℤ] ⟨x, hx⟩)
  obtain ⟨⟨y₀, d⟩, hdu⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) mkG₀ u
  have heq : mkG (d.val • ⟨x, hx⟩ - incl y₀) = 0 := by
    rw [map_sub, map_zsmul]
    have hdu' : d.val • u = mkG₀ y₀ := by simpa only [Submonoid.smul_def] using hdu
    have h1 : mkG ⟨x, hx⟩ = (1 : ℚ) ⊗ₜ[ℤ] ⟨x, hx⟩ := by rfl
    have h2 : mkG (incl y₀) = incl.baseChange ℚ (mkG₀ y₀) := by rfl
    rw [h1, ← hu, h2, ← hdu', map_zsmul, sub_self]
  obtain ⟨m, hm⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) mkG).mp heq
  have hmd0 : m.val * d.val ≠ 0 := mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp m.property)
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have hsub0 : (m.val * d.val) • x = m.val • y₀.val := by
    have hval := congrArg Subtype.val hm
    simp only [Submonoid.smul_def, smul_sub, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      ZeroMemClass.coe_zero, sub_eq_zero] at hval
    rwa [mul_smul]
  exact mem_divisionSubgroup_of_zsmul hmd0 (hsub0.symm ▸ zsmul_mem y₀.property m.val)

/-- An additive subgroup $\Gamma \le M$ has finite rational rank if and only if $\Gamma$ is
contained in the division subgroup $\overline{\Gamma_0}^{\mathrm{div}}$ of some finitely generated
subgroup $\Gamma_0 \le M$. -/
theorem hasFiniteRatRank_iff_le_divisionSubgroup_fg (Γ : AddSubgroup M) :
    PaperLib.AddCommGroup.HasFiniteRatRank Γ ↔ ∃ Γ₀ : AddSubgroup M, Γ₀.FG ∧ Γ ≤ divisionSubgroup
        Γ₀ := by
  constructor
  · intro hfin
    have : Module.Finite ℚ (ℚ ⊗[ℤ] Γ) := hfin.finite_rat_tensor
    let mkG := TensorProduct.mk ℤ ℚ Γ 1
    have : IsLocalizedModule (nonZeroDivisors ℤ) mkG :=
      (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr
        (TensorProduct.isBaseChange ℤ Γ ℚ)
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℚ) (M := ℚ ⊗[ℤ] Γ)
    choose f hf using fun v : s ↦ IsLocalizedModule.surj (nonZeroDivisors ℤ) mkG v.val
    classical
    let S : Finset M := s.attach.image (fun v ↦ (f v).1.val)
    let Γ₀ : AddSubgroup M := AddSubgroup.closure (S : Set M)
    have hle : Γ₀ ≤ Γ := (AddSubgroup.closure_le Γ).mpr fun a ha ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha); exact (f v).1.property
    let incl : Γ₀ →ₗ[ℤ] Γ := (AddSubgroup.inclusion hle).toIntLinearMap
    have hsurj : Function.Surjective (incl.baseChange ℚ) := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
      intro v hv
      let v' : s := ⟨v, hv⟩
      have hd0 : ((f v').2.val : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp (f v').2.property)
      have hmemS : (f v').1.val ∈ Γ₀ := AddSubgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v', Finset.mem_attach s v', rfl⟩))
      refine ⟨((f v').2.val : ℚ)⁻¹ ⊗ₜ[ℤ] ⟨(f v').1.val, hmemS⟩, ?_⟩
      have hg : incl ⟨(f v').1.val, hmemS⟩ = (f v').1 := Subtype.ext rfl
      have hfv : (1 : ℚ) ⊗ₜ[ℤ] (f v').1 = (f v').2.val • v := by
        simpa only [Submonoid.smul_def, TensorProduct.mk_apply, mkG] using (hf v').symm
      have h1 : ((f v').2.val : ℚ)⁻¹ ⊗ₜ[ℤ] (f v').1 =
          ((f v').2.val : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] (f v').1) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.baseChange_tmul, hg, h1, hfv, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
        inv_mul_cancel₀ hd0, one_smul]
    exact ⟨Γ₀, AddSubgroup.isAddFG_iff.mpr ⟨S, rfl⟩,
      le_divisionSubgroup_of_surjective_baseChange hle hsurj⟩
  · rintro ⟨Γ₀, hΓ₀, hle⟩
    exact hasFiniteRatRank_of_le hle (hasFiniteRatRank_divisionSubgroup_of_fg hΓ₀)

end PaperLib.AddSubgroup

end RationalRank

/-! ### Torsion Permanence and Indexed Product Equivalences -/

namespace PaperLib.GroupTheory.Torsion

section TorsionPermanence

/-- The binary product of two multiplicative torsion monoids is a multiplicative torsion monoid. -/
@[to_additive PaperLib.GroupTheory.Torsion.IsAddTorsion.prod
  /-- The binary product of two additive torsion monoids is an additive torsion monoid. -/]
theorem IsMulTorsion.prod {K₁ K₂ : Type*} [Monoid K₁] [Monoid K₂]
    (h₁ : IsMulTorsion K₁) (h₂ : IsMulTorsion K₂) :
    IsMulTorsion (K₁ × K₂) :=
  fun x ↦ IsOfFinOrder.prod_iff.mpr ⟨h₁ x.1, h₂ x.2⟩

/-- A binary product $K_1 \times K_2$ of monoids is multiplicative torsion if and only if both
factors $K_1$ and $K_2$ are multiplicative torsion. -/
@[to_additive (attr := simp, grind =) PaperLib.GroupTheory.Torsion.isAddTorsion_prod_iff
  /-- A binary product $K_1 \times K_2$ of additive monoids is additive torsion if and only if both
  factors $K_1$ and $K_2$ are additive torsion. -/]
theorem isMulTorsion_prod_iff {K₁ K₂ : Type*} [Monoid K₁] [Monoid K₂] :
    IsMulTorsion (K₁ × K₂) ↔ IsMulTorsion K₁ ∧ IsMulTorsion K₂ :=
  ⟨fun h ↦ ⟨fun k₁ ↦ (IsOfFinOrder.prod_iff.mp (h (k₁, 1))).1,
      fun k₂ ↦ (IsOfFinOrder.prod_iff.mp (h (1, k₂))).2⟩,
    fun ⟨h₁, h₂⟩ ↦ IsMulTorsion.prod h₁ h₂⟩

/-- A finite dependent product $\prod_{i \in \iota} K_i$ of multiplicative torsion monoids is a
multiplicative torsion monoid. -/
@[to_additive PaperLib.GroupTheory.Torsion.IsAddTorsion.pi
  /-- A finite dependent product $\prod_{i \in \iota} K_i$ of additive torsion monoids is an
  additive torsion monoid. -/]
theorem IsMulTorsion.pi {ι : Type*} [Finite ι] {K : ι → Type*} [∀ i, Monoid (K i)]
    (h : ∀ i, IsMulTorsion (K i)) :
    IsMulTorsion (∀ i, K i) :=
  fun x ↦ IsOfFinOrder.pi fun i ↦ h i (x i)

/-- If $\psi : K_1 \times K_2 \to Q$ is a surjective group homomorphism onto a non-torsion group
$Q$, then at least one of the factor groups $K_1$ and $K_2$ is non-torsion. -/
@[to_additive PaperLib.GroupTheory.Torsion.not_isAddTorsion_of_surjective_prod
  /-- If $\psi : K_1 \times K_2 \to Q$ is a surjective additive group homomorphism onto a
  non-torsion additive group $Q$, then at least one of the factor groups $K_1$ and $K_2$ is
  non-torsion. -/]
theorem not_isMulTorsion_of_surjective_prod {K₁ K₂ Q : Type*} [Group K₁] [Group K₂] [Group Q]
    (ψ : K₁ × K₂ →* Q) (hψ : Function.Surjective ψ) (hQ : ¬ IsMulTorsion Q) :
    ¬ IsMulTorsion K₁ ∨ ¬ IsMulTorsion K₂ := by
  by_contra! h; exact hQ ((IsMulTorsion.prod h.1 h.2).of_surjective hψ)

/-- For an element $g \in G$ and natural numbers $n < m$ whose powers $g^n$ and $g^m$ lie in the
same left coset of a subgroup $K \le G$, the positive power $g^{m - n}$ lies in $K$. -/
@[to_additive PaperLib.GroupTheory.Torsion.AddSubgroup.pow_sub_mem_of_quotientGroup_mk_eq
  /-- For an element $g \in G$ and natural numbers $n < m$ whose multiples $n \cdot g$ and
  $m \cdot g$ lie in the same coset of an additive subgroup $K \le G$, $(m - n) \cdot g$ lies in
  $K$. -/]
theorem Subgroup.pow_sub_mem_of_quotientGroup_mk_eq {G : Type*} [Group G] {K : Subgroup G}
    {g : G} {n m : ℕ} (hlt : n < m)
    (heq : (QuotientGroup.mk (s := K) (g ^ n) : G ⧸ K) = QuotientGroup.mk (s := K) (g ^ m)) :
    g ^ (m - n) ∈ K := by
  have hmem : (g ^ n)⁻¹ * g ^ m ∈ K := QuotientGroup.eq.mp heq
  rw [(Nat.add_sub_of_le hlt.le).symm, pow_add, inv_mul_cancel_left] at hmem
  exact hmem

/-- For a finite-index subgroup $K \le G$, $K$ is multiplicative torsion if and only if $G$ is
multiplicative torsion. -/
@[to_additive PaperLib.GroupTheory.Torsion.AddSubgroup.isAddTorsion_iff_of_finiteIndex
  /-- For a finite-index additive subgroup $K \le G$, $K$ is additive torsion if and only if $G$
  is additive torsion. -/]
theorem Subgroup.isMulTorsion_iff_of_finiteIndex {G : Type*} [Group G] (K : Subgroup G)
    [K.FiniteIndex] :
    IsMulTorsion K ↔ IsMulTorsion G := by
  refine ⟨fun hK g ↦ ?_, fun hG ↦ hG.subgroup K⟩
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ (QuotientGroup.mk (s := K) (g ^ n) : G ⧸ K)) :=
    not_injective_infinite_finite _
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  have hpow : ∀ {u v : ℕ}, u < v →
      (QuotientGroup.mk (s := K) (g ^ u) : G ⧸ K) = QuotientGroup.mk (s := K) (g ^ v) →
      IsOfFinOrder g := fun {u v} hlt heq ↦ by
    have hmem : g ^ (v - u) ∈ K := Subgroup.pow_sub_mem_of_quotientGroup_mk_eq hlt heq
    have hfin : IsOfFinOrder (g ^ (v - u)) :=
      Submonoid.isOfFinOrder_coe.mpr (hK ⟨g ^ (v - u), hmem⟩)
    exact (isOfFinOrder_pow.mp hfin).resolve_right (Nat.sub_ne_zero_of_lt hlt)
  rcases lt_or_gt_of_ne hab_ne with hlt | hlt
  · exact hpow hlt hab_eq
  · exact hpow hlt hab_eq.symm

/-- For a finite-index subgroup $K \le G$, $K$ contains an element of infinite multiplicative order
if and only if $G$ does. -/
@[to_additive PaperLib.GroupTheory.Torsion.AddSubgroup.exists_not_isOfFinOrder_iff_of_finiteIndex
  /-- For a finite-index additive subgroup $K \le G$, $K$ contains an element of infinite additive
  order if and only if $G$ does. -/]
theorem Subgroup.exists_not_isOfFinOrder_iff_of_finiteIndex {G : Type*} [Group G] (K : Subgroup G)
    [K.FiniteIndex] :
    (∃ k : K, ¬ IsOfFinOrder k) ↔ ∃ g : G, ¬ IsOfFinOrder g := by
  simp only [← not_isMulTorsion_iff, (Subgroup.isMulTorsion_iff_of_finiteIndex K)]

end TorsionPermanence

section InlInr

/-- In a binary product of groups $G \times H$, the supremum of the ranges of the left and right
inclusions `MonoidHom.inl` and `MonoidHom.inr` is the whole product group. -/
@[to_additive PaperLib.GroupTheory.Torsion.AddMonoidHom.sup_inl_range_inr_range_eq_top
  /-- In a binary product of additive groups $G \times H$, the supremum of the ranges of the left
  and right inclusions `AddMonoidHom.inl` and `AddMonoidHom.inr` is the whole product group. -/]
theorem MonoidHom.sup_inl_range_inr_range_eq_top {G H : Type*} [Group G] [Group H] :
    (MonoidHom.inl G H).range ⊔ (MonoidHom.inr G H).range = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, y⟩ _
  have hxy : (x, y) = (x, (1 : H)) * ((1 : G), y) := by ext <;> simp
  exact hxy ▸ Subgroup.mul_mem_sup ⟨x, rfl⟩ ⟨y, rfl⟩

end InlInr
end PaperLib.GroupTheory.Torsion

section PiMulEquiv

universe u

namespace PaperLib.MulEquiv
open _root_.MulEquiv

/-- The canonical multiplicative equivalence between `PUnit` and an empty dependent product over
`Fin 0`. -/
@[to_additive PaperLib.AddEquiv.piFinZero
  /-- The canonical additive equivalence between `PUnit` and an empty dependent product over
  `Fin 0`. -/]
def piFinZero (G : Fin 0 → Type u) [∀ i, Mul (G i)] :
    PUnit.{u + 1} ≃* (∀ i, G i) where
  toFun _ i := i.elim0
  invFun _ := PUnit.unit
  left_inv _ := by rfl
  right_inv _ := funext fun i ↦ i.elim0
  map_mul' _ _ := funext fun i ↦ i.elim0

/-- Definitional formula for `MulEquiv.piFinZero`. -/
@[to_additive PaperLib.AddEquiv.piFinZero_def
  /-- Definitional formula for `AddEquiv.piFinZero`. -/]
lemma piFinZero_def (G : Fin 0 → Type u) [∀ i, Mul (G i)] (x : PUnit.{u + 1}) :
    piFinZero G x = fun i ↦ i.elim0 := by rfl

/-- Evaluation of `MulEquiv.piFinZero G x` at `i : Fin 0`. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piFinZero_apply
  /-- Evaluation of `AddEquiv.piFinZero G x` at `i : Fin 0`. -/]
lemma piFinZero_apply (G : Fin 0 → Type u) [∀ i, Mul (G i)]
    (x : PUnit.{u + 1}) (i : Fin 0) :
    piFinZero G x i = i.elim0 := by rfl

/-- Inverse evaluation of `MulEquiv.piFinZero G` returns `PUnit.unit`. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piFinZero_symm_apply
  /-- Inverse evaluation of `AddEquiv.piFinZero G` returns `PUnit.unit`. -/]
lemma piFinZero_symm_apply (G : Fin 0 → Type u) [∀ i, Mul (G i)] (f : ∀ i, G i) :
    (piFinZero G).symm f = PUnit.unit := by rfl

/-- The canonical multiplicative equivalence splitting an $(n + 1)$-fold dependent product over
`Fin (n + 1)` into the head factor times the $n$-fold tail product. -/
@[to_additive PaperLib.AddEquiv.piFinSucc
  /-- The canonical additive equivalence splitting an $(n + 1)$-fold dependent product over
  `Fin (n + 1)` into the head factor times the $n$-fold tail product. -/]
def piFinSucc {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)] :
    (G 0 × (∀ i : Fin n, G i.succ)) ≃* (∀ i : Fin (n + 1), G i) where
  toEquiv := Fin.consEquiv G
  map_mul' _ _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

/-- Underlying equivalence of `MulEquiv.piFinSucc G` is `Fin.consEquiv G`. -/
@[to_additive PaperLib.AddEquiv.piFinSucc_def
  /-- Underlying equivalence of `AddEquiv.piFinSucc G` is `Fin.consEquiv G`. -/]
lemma piFinSucc_def {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)] :
    (piFinSucc G).toEquiv = Fin.consEquiv G := by rfl

/-- Forward application of `MulEquiv.piFinSucc G` equals `Fin.cons p.1 p.2`. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piFinSucc_apply
  /-- Forward application of `AddEquiv.piFinSucc G` equals `Fin.cons p.1 p.2`. -/]
lemma piFinSucc_apply {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)]
    (p : G 0 × (∀ i : Fin n, G i.succ)) :
    piFinSucc G p = Fin.cons p.1 p.2 := by rfl

/-- Inverse application of `MulEquiv.piFinSucc G` extracts head and tail coordinates. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piFinSucc_symm_apply
  /-- Inverse application of `AddEquiv.piFinSucc G` extracts head and tail coordinates. -/]
lemma piFinSucc_symm_apply {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)]
    (f : ∀ i : Fin (n + 1), G i) :
    (piFinSucc G).symm f = (f 0, fun i : Fin n ↦ f i.succ) := by rfl

/-- The canonical multiplicative equivalence between a dependent product over `Fin 2` and the
binary product $G_0 \times G_1$, extending `piFinTwoEquiv`. -/
@[to_additive PaperLib.AddEquiv.piFinTwo
  /-- The canonical additive equivalence between a dependent product over `Fin 2` and the binary
  product $G_0 \times G_1$, extending `piFinTwoEquiv`. -/]
def piFinTwo (G : Fin 2 → Type*) [∀ i, Mul (G i)] :
    (∀ i, G i) ≃* G 0 × G 1 where
  toEquiv := piFinTwoEquiv G
  map_mul' _ _ := by rfl

/-- Underlying equivalence of `MulEquiv.piFinTwo G` is `piFinTwoEquiv G`. -/
@[to_additive PaperLib.AddEquiv.piFinTwo_def
  /-- Underlying equivalence of `AddEquiv.piFinTwo G` is `piFinTwoEquiv G`. -/]
lemma piFinTwo_def (G : Fin 2 → Type*) [∀ i, Mul (G i)] :
    (piFinTwo G).toEquiv = piFinTwoEquiv G := by rfl

/-- Forward application of `MulEquiv.piFinTwo G` maps `f` to `(f 0, f 1)`. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piFinTwo_apply
  /-- Forward application of `AddEquiv.piFinTwo G` maps `f` to `(f 0, f 1)`. -/]
lemma piFinTwo_apply (G : Fin 2 → Type*) [∀ i, Mul (G i)] (f : ∀ i, G i) :
    piFinTwo G f = (f 0, f 1) := by rfl

/-- Inverse application of `MulEquiv.piFinTwo G` coincides with `(piFinTwoEquiv G).symm`. -/
@[to_additive PaperLib.AddEquiv.piFinTwo_symm_apply
  /-- Inverse application of `AddEquiv.piFinTwo G` coincides with `(piFinTwoEquiv G).symm`. -/]
lemma piFinTwo_symm_apply (G : Fin 2 → Type*) [∀ i, Mul (G i)] (p : G 0 × G 1) :
    (piFinTwo G).symm p = (piFinTwoEquiv G).symm p := by rfl

/-- Evaluating `(MulEquiv.piFinTwo G).symm p` at `0` yields `p.1`. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piFinTwo_symm_apply_zero
  /-- Evaluating `(AddEquiv.piFinTwo G).symm p` at `0` yields `p.1`. -/]
lemma piFinTwo_symm_apply_zero (G : Fin 2 → Type*) [∀ i, Mul (G i)] (p : G 0 × G 1) :
    (piFinTwo G).symm p 0 = p.1 := by rfl

/-- Evaluating `(MulEquiv.piFinTwo G).symm p` at `1` yields `p.2`. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piFinTwo_symm_apply_one
  /-- Evaluating `(AddEquiv.piFinTwo G).symm p` at `1` yields `p.2`. -/]
lemma piFinTwo_symm_apply_one (G : Fin 2 → Type*) [∀ i, Mul (G i)] (p : G 0 × G 1) :
    (piFinTwo G).symm p 1 = p.2 := by rfl

/-- Reindexing a dependent product along an equivalence of index types $e : \iota \simeq \kappa$
yields a multiplicative equivalence, extending `Equiv.piCongrLeft'`. -/
@[to_additive PaperLib.AddEquiv.piCongrLeft'
  /-- Reindexing a dependent product along an equivalence of index types $e : \iota \simeq \kappa$
  yields an additive equivalence, extending `Equiv.piCongrLeft'`. -/]
def piCongrLeft' {ι κ : Type*} (G : ι → Type*) (e : ι ≃ κ) [∀ i, Mul (G i)] :
    (∀ i : ι, G i) ≃* (∀ k : κ, G (e.symm k)) where
  toEquiv := Equiv.piCongrLeft' G e
  map_mul' _ _ := by rfl

/-- Underlying equivalence of `MulEquiv.piCongrLeft' G e` is `Equiv.piCongrLeft' G e`. -/
@[to_additive PaperLib.AddEquiv.piCongrLeft'_def
  /-- Underlying equivalence of `AddEquiv.piCongrLeft' G e` is `Equiv.piCongrLeft' G e`. -/]
lemma piCongrLeft'_def {ι κ : Type*} (G : ι → Type*) (e : ι ≃ κ) [∀ i, Mul (G i)] :
    (piCongrLeft' G e).toEquiv = Equiv.piCongrLeft' G e := by rfl

/-- Forward evaluation of `MulEquiv.piCongrLeft' G e` at coordinate `k`. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piCongrLeft'_apply
  /-- Forward evaluation of `AddEquiv.piCongrLeft' G e` at coordinate `k`. -/]
lemma piCongrLeft'_apply {ι κ : Type*} (G : ι → Type*) (e : ι ≃ κ) [∀ i, Mul (G i)]
    (f : ∀ i : ι, G i) (k : κ) :
    piCongrLeft' G e f k = f (e.symm k) := by rfl

/-- Inverse evaluation of `MulEquiv.piCongrLeft' G e` agrees with `Equiv.piCongrLeft'`. -/
@[to_additive (attr := simp, grind =) PaperLib.AddEquiv.piCongrLeft'_symm_apply
  /-- Inverse evaluation of `AddEquiv.piCongrLeft' G e` agrees with `Equiv.piCongrLeft'`. -/]
lemma piCongrLeft'_symm_apply {ι κ : Type*} (G : ι → Type*) (e : ι ≃ κ) [∀ i, Mul (G i)]
    (g : ∀ k : κ, G (e.symm k)) (i : ι) :
    (piCongrLeft' G e).symm g i = (Equiv.piCongrLeft' G e).symm g i := by rfl

/-- Evaluating `(MulEquiv.piCongrLeft' G e).symm g` at `e.symm k` recovers `g k`. -/
@[to_additive PaperLib.AddEquiv.piCongrLeft'_symm_apply_apply
  /-- Evaluating `(AddEquiv.piCongrLeft' G e).symm g` at `e.symm k` recovers `g k`. -/]
lemma piCongrLeft'_symm_apply_apply {ι κ : Type*} (G : ι → Type*) (e : ι ≃ κ) [∀ i, Mul (G i)]
    (g : ∀ k : κ, G (e.symm k)) (k : κ) :
    (piCongrLeft' G e).symm g (e.symm k) = g k :=
  Equiv.piCongrLeft'_symm_apply_apply G e g k
end PaperLib.MulEquiv

end PiMulEquiv

end
