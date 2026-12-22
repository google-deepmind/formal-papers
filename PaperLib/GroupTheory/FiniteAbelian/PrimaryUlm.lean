module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Group.Primary.Decomposition
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.ElementaryDivisors

import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Decomposition
import TauCeti.Data.ZMod.Torsion
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.GroupTheory.Torsion.Decomposition

/-!
# Primary Sylow Decomposition, Finite Ulm–Kaplansky Invariants, and Elementary Divisors

Canonical primary Sylow decomposition, Ulm filtration and finite Ulm–Kaplansky invariants, and
multi-prime elementary-divisor uniqueness and isomorphism theorems for finite additive abelian
groups, building on `Mathlib.GroupTheory.FiniteAbelian.Basic` and `TauCeti`.

## Main declarations

* **Multiple subgroups and order identity**: `AddCommGroup.nsmulSubgroup`,
  `AddEquiv.nsmulSubgroupCongr`, `AddCommGroup.nsmulSubgroupProdEquiv`,
  `AddCommGroup.nsmulSubgroupPiEquiv`, `AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy`.
* **Primary Sylow decomposition**: `AddCommGroup.primaryComponent_eq_torsionBy_pow_factorization`,
  `TauCeti.AddCommGroup.natCard_primaryComponent`,
  `AddCommGroup.primaryComponent_eq_bot_of_not_dvd`,
  `AddCommGroup.primaryComponentDirectSumEquiv`, `TauCeti.AddCommGroup.primaryDecomposition`,
  `AddCommGroup.primaryDecomposition_single`, `AddCommGroup.primaryDecomposition_symm_coe`,
  `AddCommGroup.nonempty_addEquiv_iff_forall_prime_primaryComponent`.
* **$p$-rank, Ulm filtration, quotients, and invariants**: `AddCommGroup.pRank`,
  `AddCommGroup.ulmSubgroup`, `AddCommGroup.UlmQuotient`, `AddCommGroup.ulmQuotientMk`,
  `AddCommGroup.ulmInvariant`, `AddEquiv.ulmSubgroupCongr`, `AddEquiv.ulmQuotientCongr`,
  `AddCommGroup.ulmQuotientProdEquiv`, `AddCommGroup.ulmQuotientPiEquiv`,
  `AddCommGroup.card_ulmSubgroup_zmod`, `AddCommGroup.ulmInvariant_zmod`,
  `AddCommGroup.ulmInvariant_zmod_prime_pow`, `AddCommGroup.ulmInvariant_prod`,
  `AddCommGroup.ulmInvariant_pi`, `AddCommGroup.ulmInvariant_eq_zero_of_le_factorization`,
  `AddCommGroup.sum_ulmInvariant_eq_pRank`,
  `AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv`,
  `AddCommGroup.sum_succ_mul_ulmInvariant_eq_factorization`.
* **Classification and order-$4$ separation**: `AddCommGroup.exists_equiv_prime_pow_of_addEquiv`,
  `AddCommGroup.nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq`,
  `AddCommGroup.ulmInvariant_zmod_four_two_zero`, `AddCommGroup.ulmInvariant_zmod_four_two_one`,
  `AddCommGroup.ulmInvariant_klein_two_zero`, `AddCommGroup.ulmInvariant_klein_two_one`,
  `AddCommGroup.nontrivial_and_card_zmod_four_and_klein`,
  `AddCommGroup.isEmpty_addEquiv_zmod_four_prod_zmod_two`.

## References

* Ziqi Liu, *Finite Hyperfields of Order $n\leq 5$*, arXiv:2004.07241 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open scoped DirectSum

/-! ### 1. Multiple subgroups and the multiple–torsion order identity -/

namespace AddCommGroup

section NsmulSubgroup

variable (G : Type*) [AddCommGroup G]

/-- The *$n$-multiple subgroup* $nG = \{nx \mid x \in G\}$ of an additive commutative group $G$,
defined as `(nsmulAddMonoidHom n).range`. -/
def nsmulSubgroup (n : ℕ) : AddSubgroup G := (nsmulAddMonoidHom n).range

/-- Definitional unfolding of `AddCommGroup.nsmulSubgroup` as `(nsmulAddMonoidHom n).range`. -/
theorem nsmulSubgroup_def (n : ℕ) : nsmulSubgroup G n = (nsmulAddMonoidHom n).range := (rfl)

variable {G}

/-- An element $x \in G$ lies in $nG$ if and only if $x = n \cdot y$ for some $y \in G$. -/
@[grind =]
theorem mem_nsmulSubgroup_iff {n : ℕ} {x : G} :
    x ∈ nsmulSubgroup G n ↔ ∃ y : G, n • y = x := AddMonoidHom.mem_range

/-- For every $n \in \mathbb{N}$ and $x \in G$, the scalar multiple $n \cdot x$ belongs to $nG$. -/
theorem nsmul_mem_nsmulSubgroup (n : ℕ) (x : G) : n • x ∈ nsmulSubgroup G n :=
  mem_nsmulSubgroup_iff.mpr ⟨x, rfl⟩

/-- The $0$-multiple subgroup $0G$ is trivial. -/
@[simp]
theorem nsmulSubgroup_zero : nsmulSubgroup G 0 = ⊥ := by
  ext x; simp [mem_nsmulSubgroup_iff, eq_comm]

/-- The $1$-multiple subgroup $1G$ is the whole group $G$. -/
@[simp]
theorem nsmulSubgroup_one : nsmulSubgroup G 1 = ⊤ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_nsmulSubgroup_iff.mpr ⟨x, one_nsmul x⟩⟩

/-- If $m \mid n$, then $nG \le mG$. -/
theorem nsmulSubgroup_le_of_dvd {m n : ℕ} (h : m ∣ n) : nsmulSubgroup G n ≤ nsmulSubgroup G m := by
  rcases h with ⟨k, rfl⟩
  rintro _ ⟨y, rfl⟩
  exact mem_nsmulSubgroup_iff.mpr ⟨k • y, (mul_nsmul' y m k).symm⟩

/-- Iterated scalar multiples satisfy $(mn)G = m(nG)$ as subgroups of $G$. -/
theorem nsmulSubgroup_mul (m n : ℕ) :
    nsmulSubgroup G (m * n) = (nsmulSubgroup G n).map (nsmulAddMonoidHom m) := by
  ext x
  simp only [mem_nsmulSubgroup_iff, AddSubgroup.mem_map, nsmulAddMonoidHom_apply]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨n • y, ⟨y, rfl⟩, (mul_nsmul' y m n).symm.trans hy⟩,
    fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, (mul_nsmul' y m n).trans hy⟩⟩

end NsmulSubgroup

end AddCommGroup

namespace AddEquiv

open AddCommGroup

/-- An additive equivalence $G \simeq_+ H$ restricts to $nG \simeq_+ nH$. -/
def nsmulSubgroupCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (n : ℕ) : nsmulSubgroup G n ≃+ nsmulSubgroup H n where
  toFun x := ⟨e x.val, mem_nsmulSubgroup_iff.mpr <|
    (mem_nsmulSubgroup_iff.mp x.property).elim fun y hy ↦ ⟨e y, by rw [← map_nsmul, hy]⟩⟩
  invFun x := ⟨e.symm x.val, mem_nsmulSubgroup_iff.mpr <|
    (mem_nsmulSubgroup_iff.mp x.property).elim fun y hy ↦ ⟨e.symm y, by rw [← map_nsmul, hy]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

/-- Evaluation of `AddEquiv.nsmulSubgroupCongr` on the underlying element. -/
@[simp]
theorem nsmulSubgroupCongr_apply_coe {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (n : ℕ) (x : nsmulSubgroup G n) :
    (e.nsmulSubgroupCongr n x : H) = e x.val := (rfl)

/-- Inverse evaluation of `AddEquiv.nsmulSubgroupCongr` on the underlying element. -/
@[simp]
theorem nsmulSubgroupCongr_symm_apply_coe {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (n : ℕ) (x : nsmulSubgroup H n) :
    ((e.nsmulSubgroupCongr n).symm x : G) = e.symm x.val := (rfl)

end AddEquiv

namespace AddCommGroup

/-- Canonical additive equivalence $n(G \times H) \simeq_+ (nG) \times (nH)$. -/
def nsmulSubgroupProdEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) :
    nsmulSubgroup (G × H) n ≃+ nsmulSubgroup G n × nsmulSubgroup H n :=
  (AddEquiv.addSubgroupCongr <| by
    ext x; simp [mem_nsmulSubgroup_iff, AddSubgroup.mem_prod, Prod.ext_iff]).trans
    (AddSubgroup.prodEquiv _ _)

/-- First coordinate of `nsmulSubgroupProdEquiv G H n x`. -/
@[simp]
theorem nsmulSubgroupProdEquiv_apply_fst_coe {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (n : ℕ) (x : nsmulSubgroup (G × H) n) :
    ((nsmulSubgroupProdEquiv G H n x).1 : G) = x.val.1 := (rfl)

/-- Second coordinate of `nsmulSubgroupProdEquiv G H n x`. -/
@[simp]
theorem nsmulSubgroupProdEquiv_apply_snd_coe {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (n : ℕ) (x : nsmulSubgroup (G × H) n) :
    ((nsmulSubgroupProdEquiv G H n x).2 : H) = x.val.2 := (rfl)

/-- Underlying pair of `(nsmulSubgroupProdEquiv G H n).symm x`. -/
@[simp]
theorem nsmulSubgroupProdEquiv_symm_apply_coe {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (n : ℕ) (x : nsmulSubgroup G n × nsmulSubgroup H n) :
    ((nsmulSubgroupProdEquiv G H n).symm x : G × H) = (x.1.val, x.2.val) := (rfl)

/-- Canonical additive equivalence $n(\prod_i A_i) \simeq_+ \prod_i n(A_i)$. -/
def nsmulSubgroupPiEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)] (n : ℕ) :
    nsmulSubgroup (∀ i, A i) n ≃+ ∀ i, nsmulSubgroup (A i) n where
  toFun x i := ⟨x.val i, mem_nsmulSubgroup_iff.mpr <|
    (mem_nsmulSubgroup_iff.mp x.property).elim fun y hy ↦ ⟨y i, congrFun hy i⟩⟩
  invFun x := ⟨fun i ↦ (x i).val, mem_nsmulSubgroup_iff.mpr <| by
    choose y hy using fun i ↦ mem_nsmulSubgroup_iff.mp (x i).property
    exact ⟨y, funext hy⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- Coordinatewise evaluation of `nsmulSubgroupPiEquiv A n x`. -/
@[simp]
theorem nsmulSubgroupPiEquiv_apply_coe {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (n : ℕ) (x : nsmulSubgroup (∀ i, A i) n) (i : ι) :
    (nsmulSubgroupPiEquiv A n x i : A i) = x.val i := (rfl)

/-- Coordinatewise evaluation of `(nsmulSubgroupPiEquiv A n).symm x`. -/
@[simp]
theorem nsmulSubgroupPiEquiv_symm_apply_coe {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (n : ℕ) (x : ∀ i, nsmulSubgroup (A i) n) (i : ι) :
    ((nsmulSubgroupPiEquiv A n).symm x : ∀ i, A i) i = (x i).val := (rfl)

/-- **Multiple–torsion order identity**: for every finite additive abelian group $G$ and every
$n \in \mathbb{N}$ (including $n = 0$), $|nG| \cdot |G[n]| = |G|$. -/
theorem card_nsmulSubgroup_mul_card_torsionBy (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) :
    Nat.card (nsmulSubgroup G n) * Nat.card (AddSubgroup.torsionBy G (n : ℤ)) = Nat.card G := by
  have hker : (nsmulAddMonoidHom (α := G) n).ker = AddSubgroup.torsionBy G (n : ℤ) := by
    ext x; simp
  rw [nsmulSubgroup_def, ← hker, ← AddSubgroup.index_range, AddSubgroup.card_mul_index]

/-! ### 2. Boundedness, order, and canonical primary Sylow decomposition -/

/-- In a finite additive abelian group $G$, for every prime $p$, the $p$-primary component
$G_{(p)}$ coincides with the bounded torsion subgroup $G[p^{v_p(|G|)}]$. -/
theorem primaryComponent_eq_torsionBy_pow_factorization {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    primaryComponent G p =
      AddSubgroup.torsionBy G ((p ^ (Nat.card G).factorization p : ℕ) : ℤ) := by
  ext x
  rw [AddSubgroup.torsionBy.nsmul_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_primaryComponent.mpr ⟨(Nat.card G).factorization p, hx⟩⟩
  have hcop : p.Coprime (Nat.card G / p ^ (Nat.card G).factorization p) :=
    Nat.coprime_ordCompl hp Nat.card_pos.ne'
  have hmul : (p ^ (Nat.card G).factorization p *
      (Nat.card G / p ^ (Nat.card G).factorization p)) • x = 0 := by
    rw [Nat.ordProj_mul_ordCompl_eq_self, card_nsmul_eq_zero']
  exact TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent hcop hmul hx

/-- If a prime $p$ does not divide $|G|$, then $G_{(p)} = \bot$. -/
@[simp]
theorem primaryComponent_eq_bot_of_not_dvd {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hnd : ¬ p ∣ Nat.card G) : primaryComponent G p = ⊥ := by
  refine AddSubgroup.card_eq_one.mp ?_
  rw [TauCeti.AddCommGroup.natCard_primaryComponent G hp,
    Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]

/-- For a finite additive abelian group $G$, the prime-factor primary components
$(G_{(p)})_{p \in \mathcal{P}(G)}$ form an internal direct sum in $G$. -/
theorem primaryComponent_primeFactors_isInternal (G : Type*) [AddCommGroup G] [Finite G] :
    DirectSum.IsInternal fun p : (Nat.card G).primeFactors ↦ primaryComponent G p.val := by
  have hmod : Module.IsTorsionBy ℤ G (Nat.card G : ℤ) := fun x ↦
    (natCast_zsmul x (Nat.card G)).trans card_nsmul_eq_zero'
  have hint := TauCeti.Submodule.torsionBy_primeFactors_isInternal (R := ℤ) (M := G)
    Nat.card_pos.ne' hmod
  have heq : (fun p : (Nat.card G).primeFactors ↦ primaryComponent G p.val) =
      fun p : (Nat.card G).primeFactors ↦
        AddSubgroup.torsionBy G ((p.val ^ (Nat.card G).factorization p.val : ℕ) : ℤ) :=
    funext fun p ↦
      primaryComponent_eq_torsionBy_pow_factorization (Nat.prime_of_mem_primeFactors p.property)
  rwa [heq]

private lemma bijective_coeAddMonoidHom_primaryComponent (G : Type*) [AddCommGroup G] [Finite G] :
    Function.Bijective
      (DirectSum.coeAddMonoidHom fun p : (Nat.card G).primeFactors ↦ primaryComponent G p.val) :=
  primaryComponent_primeFactors_isInternal G

/-- Canonical additive group isomorphism $\bigoplus_{p \in \mathcal{P}(G)} G_{(p)} \simeq_+ G$
induced by summation of the subgroup inclusions $G_{(p)} \hookrightarrow G$. -/
noncomputable def primaryComponentDirectSumEquiv (G : Type*) [AddCommGroup G] [Finite G] :
    (⨁ p : (Nat.card G).primeFactors, primaryComponent G p.val) ≃+ G :=
  AddEquiv.ofBijective
    (DirectSum.coeAddMonoidHom fun p : (Nat.card G).primeFactors ↦ primaryComponent G p.val)
    (bijective_coeAddMonoidHom_primaryComponent G)

/-- Forward evaluation of `primaryComponentDirectSumEquiv` on a single direct-sum summand. -/
@[simp]
theorem primaryComponentDirectSumEquiv_of {G : Type*} [AddCommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) (x : primaryComponent G p.val) :
    primaryComponentDirectSumEquiv G
      (DirectSum.of (fun q : (Nat.card G).primeFactors ↦ primaryComponent G q.val) p x) =
        x.val := by
  rw [primaryComponentDirectSumEquiv, AddEquiv.ofBijective_apply, DirectSum.coeAddMonoidHom_of]

/-- Inverse evaluation of `primaryComponentDirectSumEquiv` on a primary-component element. -/
@[simp]
theorem primaryComponentDirectSumEquiv_symm_coe {G : Type*} [AddCommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) (x : primaryComponent G p.val) :
    (primaryComponentDirectSumEquiv G).symm (x : G) =
      DirectSum.of (fun q : (Nat.card G).primeFactors ↦ primaryComponent G q.val) p x :=
  (primaryComponentDirectSumEquiv G).symm_apply_eq.mpr
    (primaryComponentDirectSumEquiv_of p x).symm

/-- Evaluating `TauCeti.AddCommGroup.primaryDecomposition G` at `Pi.single p x` yields `(x : G)`. -/
theorem primaryDecomposition_single {G : Type*} [AddCommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) (x : primaryComponent G p.val) :
    TauCeti.AddCommGroup.primaryDecomposition G (Pi.single p x) = x.val := by
  rw [TauCeti.AddCommGroup.primaryDecomposition_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Inverse evaluation of `TauCeti.AddCommGroup.primaryDecomposition G` on a primary element
`(x : G)` yields `Pi.single p x`. -/
@[simp]
theorem primaryDecomposition_symm_coe {G : Type*} [AddCommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) (x : primaryComponent G p.val) :
    (TauCeti.AddCommGroup.primaryDecomposition G).symm (x : G) = Pi.single p x :=
  (TauCeti.AddCommGroup.primaryDecomposition G).symm_apply_eq.mpr
    (primaryDecomposition_single p x).symm

/-- Two finite additive abelian groups $G$ and $H$ are additively isomorphic if and only if their
$p$-primary components $G_{(p)}$ and $H_{(p)}$ are additively isomorphic for every prime $p$. -/
theorem nonempty_addEquiv_iff_forall_prime_primaryComponent {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] [Finite H] :
    Nonempty (G ≃+ H) ↔
      ∀ p : ℕ, p.Prime → Nonempty (primaryComponent G p ≃+ primaryComponent H p) := by
  refine ⟨fun ⟨e⟩ p _ ↦ ⟨e.primaryComponent p⟩, fun h ↦ ?_⟩
  have hcard : Nat.card G = Nat.card H := by
    refine Nat.eq_of_factorization_eq Nat.card_pos.ne' Nat.card_pos.ne' fun p ↦ ?_
    by_cases hp : p.Prime
    · rcases h p hp with ⟨ep⟩
      have hc := Nat.card_congr ep.toEquiv
      rw [TauCeti.AddCommGroup.natCard_primaryComponent G hp,
        TauCeti.AddCommGroup.natCard_primaryComponent H hp] at hc
      exact Nat.pow_right_injective hp.two_le hc
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  let reidx : (∀ p : (Nat.card G).primeFactors, primaryComponent H p.val) ≃+
      ∀ p : (Nat.card H).primeFactors, primaryComponent H p.val :=
    { toFun := fun x q ↦ x ⟨q.val, by rw [hcard]; exact q.property⟩
      invFun := fun y p ↦ y ⟨p.val, by rw [← hcard]; exact p.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let ep : ∀ p : (Nat.card G).primeFactors, primaryComponent G p.val ≃+ primaryComponent H p.val :=
    fun p ↦ (h p.val (Nat.prime_of_mem_primeFactors p.property)).some
  exact ⟨(TauCeti.AddCommGroup.primaryDecomposition G).symm.trans <|
    (AddEquiv.piCongrRight ep).trans <|
      reidx.trans (TauCeti.AddCommGroup.primaryDecomposition H)⟩

/-! ### 3. $p$-rank, Ulm filtration, Ulm quotients, and finite Ulm–Kaplansky invariants -/

/-- The *$p$-rank* $r_p(G) = v_p(|G[p]|)$ of an additive commutative group $G$. -/
noncomputable def pRank (G : Type*) [AddCommGroup G] (p : ℕ) : ℕ :=
  (Nat.card (AddSubgroup.torsionBy G (p : ℤ))).factorization p

/-- Definitional unfolding of `AddCommGroup.pRank`. -/
theorem pRank_def (G : Type*) [AddCommGroup G] (p : ℕ) :
    pRank G p = (Nat.card (AddSubgroup.torsionBy G (p : ℤ))).factorization p := (rfl)

private lemma card_eq_prime_pow_factorization {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ}
    (hp : p.Prime) (hkill : ∀ x : A, p • x = 0) :
    Nat.card A = p ^ (Nat.card A).factorization p := by
  have huniq : ∀ {q : ℕ}, q.Prime → q ∣ Nat.card A → q = p := fun {q} hq hqd ↦ by
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' q hqd
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hkill x))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Nat.card A = p ^ m :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' huniq⟩
  rw [hm, hp.factorization_pow, Finsupp.single_eq_same]

/-- In a finite additive abelian group $G$, for every prime $p$, $|G[p]| = p^{r_p(G)}$. -/
theorem card_torsionBy_prime_eq_pow_pRank {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) : Nat.card (AddSubgroup.torsionBy G (p : ℤ)) = p ^ pRank G p :=
  card_eq_prime_pow_factorization hp AddSubgroup.torsionBy.nsmul

/-- Additive equivalences preserve the $p$-rank for every $p \in \mathbb{N}$. -/
theorem pRank_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (p : ℕ) :
    pRank G p = pRank H p := by
  rw [pRank_def, pRank_def, Nat.card_congr (e.torsionByCongr (p : ℤ)).toEquiv]

/-- Binary product additivity of $p$-rank on finite additive abelian groups. -/
theorem pRank_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H] (p : ℕ) :
    pRank (G × H) p = pRank G p + pRank H p := by
  have hker : AddSubgroup.torsionBy (G × H) (p : ℤ) =
      (AddSubgroup.torsionBy G (p : ℤ)).prod (AddSubgroup.torsionBy H (p : ℤ)) := by
    ext x; simp [AddSubgroup.mem_prod]
  rw [pRank_def, pRank_def, pRank_def, hker, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', add_apply]

/-- Finite indexed-product additivity of $p$-rank on finite additive abelian groups. -/
theorem pRank_pi {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (A i)] (p : ℕ) : pRank (∀ i, A i) p = ∑ i, pRank (A i) p := by
  rw [pRank_def, Nat.card_congr (TauCeti.AddSubgroup.torsionByPiEquiv A (p : ℤ)).toEquiv,
    Nat.card_pi, Nat.factorization_prod (fun i _ ↦ Nat.card_pos.ne'), sum_apply]
  rfl

/-- Cyclic evaluation of $p$-rank: for $n \ge 1$ and prime $p$, $r_p(\mathbb{Z}/n\mathbb{Z}) = 1$
if $p \mid n$ and $0$ otherwise. -/
theorem pRank_zmod {p n : ℕ} (hp : p.Prime) [NeZero n] :
    pRank (ZMod n) p = if p ∣ n then 1 else 0 := by
  have hker : AddSubgroup.torsionBy (ZMod n) (p : ℤ) = (nsmulAddMonoidHom p).ker := by ext x; simp
  have hcard : Nat.card (AddSubgroup.torsionBy (ZMod n) (p : ℤ)) = p.gcd n := by
    rw [hker, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]
  rw [pRank_def, hcard]
  split_ifs with hdvd
  · rw [Nat.gcd_eq_left hdvd, hp.factorization_self]
  · rw [(hp.coprime_iff_not_dvd.mpr hdvd).gcd_eq_one, Nat.factorization_one, zero_apply]

/-- The *$k$-th Ulm filtration subgroup* $S_p(k, G) = (p^k G) \cap G[p]$ of $G$ at $p$. -/
def ulmSubgroup (G : Type*) [AddCommGroup G] (p k : ℕ) : AddSubgroup G :=
  nsmulSubgroup G (p ^ k) ⊓ AddSubgroup.torsionBy G (p : ℤ)

/-- Definitional unfolding of `AddCommGroup.ulmSubgroup`. -/
theorem ulmSubgroup_def (G : Type*) [AddCommGroup G] (p k : ℕ) :
    ulmSubgroup G p k = nsmulSubgroup G (p ^ k) ⊓ AddSubgroup.torsionBy G (p : ℤ) := (rfl)

/-- Membership in the Ulm subgroup $S_p(k, G)$ means being a $p^k$-multiple annihilated by $p$. -/
@[grind =]
theorem mem_ulmSubgroup_iff {G : Type*} [AddCommGroup G] {p k : ℕ} {x : G} :
    x ∈ ulmSubgroup G p k ↔ (∃ y : G, p ^ k • y = x) ∧ p • x = 0 := by
  rw [ulmSubgroup_def, AddSubgroup.mem_inf, mem_nsmulSubgroup_iff, AddSubgroup.torsionBy.nsmul_iff]

/-- At $k = 0$, the Ulm subgroup $S_p(0, G)$ equals the $p$-torsion subgroup $G[p]$. -/
@[simp]
theorem ulmSubgroup_zero_right {G : Type*} [AddCommGroup G] (p : ℕ) :
    ulmSubgroup G p 0 = AddSubgroup.torsionBy G (p : ℤ) := by
  rw [ulmSubgroup_def, pow_zero, nsmulSubgroup_one, top_inf_eq]

/-- The Ulm filtration $k \mapsto S_p(k, G)$ is antitone in $k$. -/
theorem ulmSubgroup_antitone (G : Type*) [AddCommGroup G] (p : ℕ) :
    Antitone (ulmSubgroup G p) := fun _ _ hkl ↦
  inf_le_inf_right _ (nsmulSubgroup_le_of_dvd (pow_dvd_pow p hkl))

/-- Step inclusion of the Ulm filtration: $S_p(k + 1, G) \le S_p(k, G)$ for all
$p, k \in \mathbb{N}$. -/
theorem ulmSubgroup_succ_le {G : Type*} [AddCommGroup G] (p k : ℕ) :
    ulmSubgroup G p (k + 1) ≤ ulmSubgroup G p k := ulmSubgroup_antitone G p (Nat.le_succ k)

end AddCommGroup

namespace AddEquiv

open AddCommGroup

/-- An additive equivalence $G \simeq_+ H$ restricts to $S_p(k, G) \simeq_+ S_p(k, H)$. -/
def ulmSubgroupCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (p k : ℕ) : ulmSubgroup G p k ≃+ ulmSubgroup H p k where
  toFun x := ⟨e x.val, mem_ulmSubgroup_iff.mpr <| by
    rcases mem_ulmSubgroup_iff.mp x.property with ⟨⟨y, hy⟩, hpx⟩
    exact ⟨⟨e y, by rw [← map_nsmul, hy]⟩, by rw [← map_nsmul, hpx, map_zero]⟩⟩
  invFun x := ⟨e.symm x.val, mem_ulmSubgroup_iff.mpr <| by
    rcases mem_ulmSubgroup_iff.mp x.property with ⟨⟨y, hy⟩, hpx⟩
    exact ⟨⟨e.symm y, by rw [← map_nsmul, hy]⟩, by rw [← map_nsmul, hpx, map_zero]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

/-- Evaluation of `AddEquiv.ulmSubgroupCongr` on the underlying element. -/
@[simp]
theorem ulmSubgroupCongr_apply_coe {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (p k : ℕ) (x : ulmSubgroup G p k) :
    (e.ulmSubgroupCongr p k x : H) = e x.val := (rfl)

/-- Inverse evaluation of `AddEquiv.ulmSubgroupCongr` on the underlying element. -/
@[simp]
theorem ulmSubgroupCongr_symm_apply_coe {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (p k : ℕ) (x : ulmSubgroup H p k) :
    ((e.ulmSubgroupCongr p k).symm x : G) = e.symm x.val := (rfl)

end AddEquiv

namespace AddCommGroup

/-- The *$k$-th Ulm quotient* $U_p(k, G) = S_p(k, G) / S_p(k+1, G)$ of $G$ at $p$. -/
def UlmQuotient (G : Type*) [AddCommGroup G] (p k : ℕ) : Type _ :=
  ulmSubgroup G p k ⧸ (ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k)

/-- Additive commutative group structure on `AddCommGroup.UlmQuotient G p k`. -/
instance instAddCommGroupUlmQuotient (G : Type*) [AddCommGroup G] (p k : ℕ) :
    AddCommGroup (UlmQuotient G p k) :=
  inferInstanceAs
    (AddCommGroup (ulmSubgroup G p k ⧸ (ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k)))

/-- Finiteness of `AddCommGroup.UlmQuotient G p k` for finite $G$. -/
instance instFiniteUlmQuotient (G : Type*) [AddCommGroup G] [Finite G] (p k : ℕ) :
    Finite (UlmQuotient G p k) :=
  inferInstanceAs
    (Finite (ulmSubgroup G p k ⧸ (ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k)))

/-- Canonical quotient homomorphism $S_p(k, G) \to_+ U_p(k, G)$. -/
def ulmQuotientMk (G : Type*) [AddCommGroup G] (p k : ℕ) :
    ulmSubgroup G p k →+ UlmQuotient G p k :=
  QuotientAddGroup.mk' ((ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k))

/-- The canonical quotient projection $S_p(k, G) \to_+ U_p(k, G)$ is surjective. -/
theorem ulmQuotientMk_surjective (G : Type*) [AddCommGroup G] (p k : ℕ) :
    Function.Surjective (ulmQuotientMk G p k) := QuotientAddGroup.mk'_surjective _

/-- An element of $S_p(k, G)$ vanishes in $U_p(k, G)$ if and only if it lies in $S_p(k + 1, G)$. -/
@[simp, grind =]
theorem ulmQuotientMk_eq_zero_iff {G : Type*} [AddCommGroup G] {p k : ℕ}
    (x : ulmSubgroup G p k) : ulmQuotientMk G p k x = 0 ↔ x.val ∈ ulmSubgroup G p (k + 1) :=
  QuotientAddGroup.eq_zero_iff x

/-- Every element of the $k$-th Ulm quotient $U_p(k, G)$ is annihilated by scalar multiplication by
$p$. -/
theorem nsmul_ulmQuotient_eq_zero {G : Type*} [AddCommGroup G] (p k : ℕ)
    (q : UlmQuotient G p k) : p • q = 0 := by
  obtain ⟨x, rfl⟩ := ulmQuotientMk_surjective G p k q
  have hx : p • x = 0 := Subtype.ext (mem_ulmSubgroup_iff.mp x.property).2
  rw [← map_nsmul, hx, map_zero]

end AddCommGroup

namespace AddEquiv

open AddCommGroup

/-- An additive equivalence $G \simeq_+ H$ induces $U_p(k, G) \simeq_+ U_p(k, H)$. -/
def ulmQuotientCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (p k : ℕ) : UlmQuotient G p k ≃+ UlmQuotient H p k :=
  QuotientAddGroup.congr
    ((ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k))
    ((ulmSubgroup H p (k + 1)).addSubgroupOf (ulmSubgroup H p k))
    (e.ulmSubgroupCongr p k)
    (by
      ext y
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, mem_ulmSubgroup_iff]
      refine ⟨?_, fun ⟨⟨z, hz⟩, hpz⟩ ↦
        ⟨(e.ulmSubgroupCongr p k).symm y, ⟨⟨e.symm z, by rw [← map_nsmul, hz]; rfl⟩,
          by change p • e.symm y.val = 0; rw [← map_nsmul, hpz, map_zero]⟩,
          (e.ulmSubgroupCongr p k).apply_symm_apply y⟩⟩
      rintro ⟨x, ⟨⟨z, hz⟩, hpz⟩, rfl⟩
      exact ⟨⟨e z, by rw [← map_nsmul, hz]; rfl⟩,
        by change p • e x.val = 0; rw [← map_nsmul, hpz, map_zero]⟩)

/-- Forward evaluation of `AddEquiv.ulmQuotientCongr` on coset representatives. -/
@[simp]
theorem ulmQuotientCongr_mk {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (p k : ℕ) (x : ulmSubgroup G p k) :
    e.ulmQuotientCongr p k (ulmQuotientMk G p k x) =
      ulmQuotientMk H p k (e.ulmSubgroupCongr p k x) := (rfl)

/-- Inverse evaluation of `AddEquiv.ulmQuotientCongr` on coset representatives. -/
@[simp]
theorem ulmQuotientCongr_symm_mk {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (p k : ℕ) (y : ulmSubgroup H p k) :
    (e.ulmQuotientCongr p k).symm (ulmQuotientMk H p k y) =
      ulmQuotientMk G p k ((e.ulmSubgroupCongr p k).symm y) := (rfl)

end AddEquiv

namespace AddCommGroup

/-- Canonical additive equivalence $S_p(k, G \times H) \simeq_+ S_p(k, G) \times S_p(k, H)$. -/
def ulmSubgroupProdEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (p k : ℕ) :
    ulmSubgroup (G × H) p k ≃+ ulmSubgroup G p k × ulmSubgroup H p k :=
  (AddEquiv.addSubgroupCongr <| by
    ext x; simp only [mem_ulmSubgroup_iff, AddSubgroup.mem_prod, Prod.ext_iff, Prod.exists,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero]; tauto).trans
    (AddSubgroup.prodEquiv _ _)

/-- First coordinate of `ulmSubgroupProdEquiv G H p k x`. -/
@[simp]
theorem ulmSubgroupProdEquiv_apply_fst_coe {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (x : ulmSubgroup (G × H) p k) :
    ((ulmSubgroupProdEquiv G H p k x).1 : G) = x.val.1 := (rfl)

/-- Second coordinate of `ulmSubgroupProdEquiv G H p k x`. -/
@[simp]
theorem ulmSubgroupProdEquiv_apply_snd_coe {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (x : ulmSubgroup (G × H) p k) :
    ((ulmSubgroupProdEquiv G H p k x).2 : H) = x.val.2 := (rfl)

/-- Underlying pair of `(ulmSubgroupProdEquiv G H p k).symm x`. -/
@[simp]
theorem ulmSubgroupProdEquiv_symm_apply_coe {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p k : ℕ) (x : ulmSubgroup G p k × ulmSubgroup H p k) :
    ((ulmSubgroupProdEquiv G H p k).symm x : G × H) = (x.1.val, x.2.val) := (rfl)

/-- Canonical additive equivalence $S_p(k, \prod_i A_i) \simeq_+ \prod_i S_p(k, A_i)$. -/
def ulmSubgroupPiEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)] (p k : ℕ) :
    ulmSubgroup (∀ i, A i) p k ≃+ ∀ i, ulmSubgroup (A i) p k where
  toFun x i := ⟨x.val i, mem_ulmSubgroup_iff.mpr <| by
    rcases mem_ulmSubgroup_iff.mp x.property with ⟨⟨y, hy⟩, hpx⟩
    exact ⟨⟨y i, congrFun hy i⟩, congrFun hpx i⟩⟩
  invFun x := ⟨fun i ↦ (x i).val, mem_ulmSubgroup_iff.mpr <| by
    choose y hy using fun i ↦ (mem_ulmSubgroup_iff.mp (x i).property).1
    exact ⟨⟨y, funext hy⟩, funext fun i ↦ (mem_ulmSubgroup_iff.mp (x i).property).2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- Coordinatewise evaluation of `ulmSubgroupPiEquiv A p k x`. -/
@[simp]
theorem ulmSubgroupPiEquiv_apply_coe {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (p k : ℕ) (x : ulmSubgroup (∀ i, A i) p k) (i : ι) :
    (ulmSubgroupPiEquiv A p k x i : A i) = x.val i := (rfl)

/-- Coordinatewise evaluation of `(ulmSubgroupPiEquiv A p k).symm x`. -/
@[simp]
theorem ulmSubgroupPiEquiv_symm_apply_coe {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (p k : ℕ) (x : ∀ i, ulmSubgroup (A i) p k) (i : ι) :
    ((ulmSubgroupPiEquiv A p k).symm x : ∀ i, A i) i = (x i).val := (rfl)

/-- Canonical additive equivalence $U_p(k, G \times H) \simeq_+ U_p(k, G) \times U_p(k, H)$. -/
def ulmQuotientProdEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (p k : ℕ) :
    UlmQuotient (G × H) p k ≃+ UlmQuotient G p k × UlmQuotient H p k := by
  let NG := (ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k)
  let NH := (ulmSubgroup H p (k + 1)).addSubgroupOf (ulmSubgroup H p k)
  let NGH := (ulmSubgroup (G × H) p (k + 1)).addSubgroupOf (ulmSubgroup (G × H) p k)
  refine (QuotientAddGroup.congr NGH (NG.prod NH) (ulmSubgroupProdEquiv G H p k) ?_).trans
    (QuotientAddGroup.prodAddEquiv NG NH)
  ext x
  simp only [NGH, NG, NH, AddSubgroup.mem_map, AddSubgroup.mem_prod, AddSubgroup.mem_addSubgroupOf,
    mem_ulmSubgroup_iff]
  refine ⟨?_, fun ⟨⟨⟨y₁, hy₁⟩, hpx₁⟩, ⟨⟨y₂, hy₂⟩, hpx₂⟩⟩ ↦
    ⟨(ulmSubgroupProdEquiv G H p k).symm x,
      ⟨⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩, Prod.ext hpx₁ hpx₂⟩,
      (ulmSubgroupProdEquiv G H p k).apply_symm_apply x⟩⟩
  rintro ⟨w, ⟨⟨y, hy⟩, hpx⟩, rfl⟩
  exact ⟨⟨⟨y.1, congrArg Prod.fst hy⟩, congrArg Prod.fst hpx⟩,
    ⟨⟨y.2, congrArg Prod.snd hy⟩, congrArg Prod.snd hpx⟩⟩

/-- Forward evaluation of `ulmQuotientProdEquiv` on coset representatives. -/
@[simp]
theorem ulmQuotientProdEquiv_mk {G H : Type*} [AddCommGroup G] [AddCommGroup H] (p k : ℕ)
    (x : ulmSubgroup (G × H) p k) :
    ulmQuotientProdEquiv G H p k (ulmQuotientMk (G × H) p k x) =
      (ulmQuotientMk G p k (ulmSubgroupProdEquiv G H p k x).1,
       ulmQuotientMk H p k (ulmSubgroupProdEquiv G H p k x).2) := (rfl)

/-- Inverse evaluation of `ulmQuotientProdEquiv` on pairs of coset representatives. -/
@[simp]
theorem ulmQuotientProdEquiv_symm_mk {G H : Type*} [AddCommGroup G] [AddCommGroup H] (p k : ℕ)
    (x : ulmSubgroup G p k) (y : ulmSubgroup H p k) :
    (ulmQuotientProdEquiv G H p k).symm (ulmQuotientMk G p k x, ulmQuotientMk H p k y) =
      ulmQuotientMk (G × H) p k ((ulmSubgroupProdEquiv G H p k).symm (x, y)) :=
  (ulmQuotientProdEquiv G H p k).symm_apply_eq.mpr <| by simp

/-- Canonical additive equivalence $U_p(k, \prod_i A_i) \simeq_+ \prod_i U_p(k, A_i)$. -/
noncomputable def ulmQuotientPiEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (p k : ℕ) : UlmQuotient (∀ i, A i) p k ≃+ ∀ i, UlmQuotient (A i) p k :=
  let φ : ulmSubgroup (∀ i, A i) p k →+ ∀ i, UlmQuotient (A i) p k :=
    AddMonoidHom.pi fun i ↦ (ulmQuotientMk (A i) p k).comp
      ((Pi.evalAddMonoidHom (fun j ↦ ulmSubgroup (A j) p k) i).comp
        (ulmSubgroupPiEquiv A p k).toAddMonoidHom)
  QuotientAddGroup.liftEquiv
    ((ulmSubgroup (∀ i, A i) p (k + 1)).addSubgroupOf (ulmSubgroup (∀ i, A i) p k)) (φ := φ)
    (fun y ↦ ⟨(ulmSubgroupPiEquiv A p k).symm fun i ↦ Quotient.out (y i), funext fun i ↦ by
      change ulmQuotientMk (A i) p k (Quotient.out (y i)) = y i
      exact Quotient.out_eq (y i)⟩)
    (by
      ext x
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      have hφ : φ x = 0 ↔ ∀ i, x.val i ∈ ulmSubgroup (A i) p (k + 1) :=
        funext_iff.trans <| forall_congr' fun i ↦ by
          change ulmQuotientMk (A i) p k (ulmSubgroupPiEquiv A p k x i) = 0 ↔
            (ulmSubgroupPiEquiv A p k x i).val ∈ ulmSubgroup (A i) p (k + 1)
          exact ulmQuotientMk_eq_zero_iff (ulmSubgroupPiEquiv A p k x i)
      rw [hφ]
      simp only [mem_ulmSubgroup_iff, funext_iff, Pi.smul_apply, Pi.zero_apply]
      exact ⟨fun ⟨⟨z, hz⟩, hpx⟩ i ↦ ⟨⟨z i, hz i⟩, hpx i⟩, fun h ↦ by
        choose z hz using fun i ↦ (h i).1
        exact ⟨⟨z, hz⟩, fun i ↦ (h i).2⟩⟩)

/-- Coordinatewise evaluation of `ulmQuotientPiEquiv` on coset representatives. -/
@[simp]
theorem ulmQuotientPiEquiv_mk {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)] (p k : ℕ)
    (x : ulmSubgroup (∀ i, A i) p k) (i : ι) :
    ulmQuotientPiEquiv A p k (ulmQuotientMk (∀ i, A i) p k x) i =
      ulmQuotientMk (A i) p k (ulmSubgroupPiEquiv A p k x i) := (rfl)

/-- Inverse evaluation of `ulmQuotientPiEquiv` on tuples of coset representatives. -/
@[simp]
theorem ulmQuotientPiEquiv_symm_mk {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)] (p k : ℕ)
    (x : ∀ i, ulmSubgroup (A i) p k) :
    (ulmQuotientPiEquiv A p k).symm (fun i ↦ ulmQuotientMk (A i) p k (x i)) =
      ulmQuotientMk (∀ i, A i) p k ((ulmSubgroupPiEquiv A p k).symm x) :=
  (ulmQuotientPiEquiv A p k).symm_apply_eq.mpr <| funext fun i ↦ by simp

/-- The *$k$-th finite Ulm–Kaplansky invariant* $u_p(k, G) = v_p(|U_p(k, G)|)$ of $G$ at $p$. -/
noncomputable def ulmInvariant (G : Type*) [AddCommGroup G] (p k : ℕ) : ℕ :=
  (Nat.card (UlmQuotient G p k)).factorization p

/-- Definitional unfolding of `AddCommGroup.ulmInvariant`. -/
theorem ulmInvariant_def (G : Type*) [AddCommGroup G] (p k : ℕ) :
    ulmInvariant G p k = (Nat.card (UlmQuotient G p k)).factorization p := (rfl)

/-- For a finite additive abelian group $G$ and prime $p$, $|U_p(k, G)| = p^{u_p(k, G)}$. -/
theorem card_ulmQuotient_eq_pow_ulmInvariant {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (k : ℕ) : Nat.card (UlmQuotient G p k) = p ^ ulmInvariant G p k :=
  card_eq_prime_pow_factorization hp (nsmul_ulmQuotient_eq_zero p k)

/-- Additive equivalences preserve all Ulm–Kaplansky invariants. -/
theorem ulmInvariant_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)
    (p k : ℕ) : ulmInvariant G p k = ulmInvariant H p k := by
  rw [ulmInvariant_def, ulmInvariant_def, Nat.card_congr (e.ulmQuotientCongr p k).toEquiv]

private lemma card_ulmSubgroup_eq_card_ulmQuotient_mul {G : Type*} [AddCommGroup G]
    (p k : ℕ) :
    Nat.card (ulmSubgroup G p k) =
      Nat.card (UlmQuotient G p k) * Nat.card (ulmSubgroup G p (k + 1)) := by
  let N := (ulmSubgroup G p (k + 1)).addSubgroupOf (ulmSubgroup G p k)
  have hsub : Nat.card N = Nat.card (ulmSubgroup G p (k + 1)) :=
    Nat.card_congr ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val,
      ulmSubgroup_succ_le p k y.property⟩, y.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← hsub]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N

private lemma ulmSubgroup_eq_bot_of_le_factorization {G : Type*} [AddCommGroup G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hk : (Nat.card G).factorization p ≤ k) :
    ulmSubgroup G p k = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  rcases mem_ulmSubgroup_iff.mp hx with ⟨⟨y, rfl⟩, hpx⟩
  have hy : y ∈ primaryComponent G p :=
    mem_primaryComponent.mpr ⟨k + 1, by rw [pow_succ', mul_nsmul', hpx]⟩
  rw [primaryComponent_eq_torsionBy_pow_factorization hp, AddSubgroup.torsionBy.nsmul_iff] at hy
  rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
  rw [pow_add, mul_comm, mul_nsmul', hy, nsmul_zero]

/-- Cyclic evaluation of the Ulm filtration order: for $n \ge 1$, prime $p$, and $k \in \mathbb{N}$,
$|S_p(k, \mathbb{Z}/n\mathbb{Z})| = p$ when $k < v_p(n)$ and $1$ when $k \ge v_p(n)$. -/
theorem card_ulmSubgroup_zmod {p n : ℕ} (hp : p.Prime) [NeZero n] (k : ℕ) :
    Nat.card (ulmSubgroup (ZMod n) p k) = if k < n.factorization p then p else 1 := by
  set a := n.factorization p
  set m := n / p ^ a
  have hn_ne : n ≠ 0 := NeZero.ne n
  have : NeZero m := ⟨(Nat.ordCompl_pos p hn_ne).ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hcop_pm : p.Coprime m := Nat.coprime_ordCompl hp hn_ne
  let crt : ZMod n ≃+ ZMod (p ^ a) × ZMod m :=
    (ZMod.ringEquivCongr (Nat.ordProj_mul_ordCompl_eq_self n p).symm).toAddEquiv.trans
      (ZMod.chineseRemainder (hcop_pm.pow_left a)).toAddEquiv
  have hm_bot : ulmSubgroup (ZMod m) p k = ⊥ :=
    ulmSubgroup_eq_bot_of_le_factorization hp <| by
      rw [Nat.card_zmod, Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop_pm)]
      exact Nat.zero_le k
  rw [Nat.card_congr (crt.ulmSubgroupCongr p k).toEquiv,
    Nat.card_congr (ulmSubgroupProdEquiv (ZMod (p ^ a)) (ZMod m) p k).toEquiv, Nat.card_prod,
    hm_bot, AddSubgroup.card_bot, mul_one]
  split_ifs with hka
  · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hka).ne'
    have hsub_eq : ulmSubgroup (ZMod (p ^ a)) p k =
        AddSubgroup.torsionBy (ZMod (p ^ a)) (p : ℤ) := by
      refine le_antisymm inf_le_right (le_inf (fun x hx ↦ mem_nsmulSubgroup_iff.mpr ?_) le_rfl)
      have hx' : (p : ZMod (p ^ a)) * x = 0 := by
        simpa [nsmul_eq_mul] using AddSubgroup.torsionBy.nsmul_iff.mp hx
      obtain ⟨t, rfl⟩ :=
        (ZMod.natCast_mul_eq_zero_iff_exists_eq_mul (by rw [hb, pow_succ']) hp.ne_zero).mp hx'
      refine ⟨((p ^ (b - k) : ℕ) : ZMod (p ^ a)) * (t : ZMod (p ^ a)), ?_⟩
      rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
      push_cast; ring
    rw [hsub_eq, hb, pow_succ']
    have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
    simpa using Nat.card_congr (TauCeti.zmodTorsionByEquiv p (p ^ b)).symm.toEquiv
  · rw [ulmSubgroup_eq_bot_of_le_factorization hp (by
      rw [Nat.card_zmod, hp.factorization_pow, Finsupp.single_eq_same]; omega),
      AddSubgroup.card_bot]

/-- Cyclic evaluation of finite Ulm–Kaplansky invariants: for $n \ge 1$, prime $p$, and
$k \in \mathbb{N}$, $u_p(k, \mathbb{Z}/n\mathbb{Z}) = 1$ if $v_p(n) = k + 1$ and $0$ otherwise. -/
theorem ulmInvariant_zmod {p n : ℕ} (hp : p.Prime) [NeZero n] (k : ℕ) :
    ulmInvariant (ZMod n) p k = if n.factorization p = k + 1 then 1 else 0 := by
  have : Finite (ZMod n) := inferInstance
  have hrel := card_ulmSubgroup_eq_card_ulmQuotient_mul (G := ZMod n) p k
  rw [card_ulmSubgroup_zmod hp k, card_ulmSubgroup_zmod hp (k + 1),
    card_ulmQuotient_eq_pow_ulmInvariant hp k] at hrel
  set a := n.factorization p
  by_cases ha : a = k + 1
  · simp only [ha, Nat.lt_succ_self, lt_irrefl, ↓reduceIte, mul_one] at hrel ⊢
    exact (Nat.pow_right_injective hp.two_le (by simpa using hrel : p ^ 1 = _)).symm
  · simp only [ha, ↓reduceIte]
    by_cases hlt : k < a
    · have hlt' : k + 1 < a := by omega
      simp only [hlt, hlt', ↓reduceIte] at hrel
      have := Nat.pow_right_injective hp.two_le
        (by simpa [pow_succ] using hrel : p ^ (0 + 1) = p ^ (ulmInvariant (ZMod n) p k + 1))
      omega
    · have hlt' : ¬ k + 1 < a := by omega
      simp only [hlt, hlt', ↓reduceIte, mul_one] at hrel
      exact (Nat.pow_right_injective hp.two_le (by simpa using hrel : p ^ 0 = _)).symm

/-- Prime-power cyclic evaluation of finite Ulm–Kaplansky invariants: for primes $p, q$ and all
$e, k \in \mathbb{N}$ (including $e = 0$), $u_p(k, \mathbb{Z}/q^e\mathbb{Z}) = 1$ when $p = q$ and
$e = k + 1$, and $0$ otherwise. -/
theorem ulmInvariant_zmod_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (e k : ℕ) :
    ulmInvariant (ZMod (q ^ e)) p k = if p = q ∧ e = k + 1 then 1 else 0 := by
  have : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  rw [ulmInvariant_zmod hp k, hq.factorization_pow]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

/-- Binary product additivity of finite Ulm–Kaplansky invariants. -/
theorem ulmInvariant_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ulmInvariant (G × H) p k = ulmInvariant G p k + ulmInvariant H p k := by
  apply Nat.pow_right_injective hp.two_le
  dsimp only
  rw [pow_add, ← card_ulmQuotient_eq_pow_ulmInvariant hp k,
    ← card_ulmQuotient_eq_pow_ulmInvariant hp k, ← card_ulmQuotient_eq_pow_ulmInvariant hp k,
    Nat.card_congr (ulmQuotientProdEquiv G H p k).toEquiv, Nat.card_prod]

/-- Finite indexed-product additivity of finite Ulm–Kaplansky invariants. -/
theorem ulmInvariant_pi {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (A i)] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ulmInvariant (∀ i, A i) p k = ∑ i, ulmInvariant (A i) p k := by
  apply Nat.pow_right_injective hp.two_le
  dsimp only
  rw [← Finset.prod_pow_eq_pow_sum, ← card_ulmQuotient_eq_pow_ulmInvariant hp k,
    Nat.card_congr (ulmQuotientPiEquiv A p k).toEquiv, Nat.card_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ card_ulmQuotient_eq_pow_ulmInvariant hp k

/-- Vanishing above $v_p(|G|)$: for every finite additive abelian group $G$, prime $p$, and
$k \ge v_p(|G|)$, $u_p(k, G) = 0$. -/
theorem ulmInvariant_eq_zero_of_le_factorization {G : Type*} [AddCommGroup G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hk : (Nat.card G).factorization p ≤ k) :
    ulmInvariant G p k = 0 := by
  have hrel := card_ulmSubgroup_eq_card_ulmQuotient_mul (G := G) p k
  rw [ulmSubgroup_eq_bot_of_le_factorization hp hk, AddSubgroup.card_bot,
    card_ulmQuotient_eq_pow_ulmInvariant hp k] at hrel
  have hp1 : p ^ ulmInvariant G p k = p ^ 0 := by
    simpa using Nat.eq_one_of_mul_eq_one_right hrel.symm
  exact Nat.pow_right_injective hp.two_le hp1

/-- **Ulm rank summation identity**: for any finite additive abelian group $G$, prime $p$, and
bound $N \ge v_p(|G|)$, $\sum_{j=0}^{N-1} u_p(j, G) = r_p(G)$. -/
theorem sum_ulmInvariant_eq_pRank {G : Type*} [AddCommGroup G] [Finite G] {p N : ℕ}
    (hp : p.Prime) (hN : (Nat.card G).factorization p ≤ N) :
    ∑ j ∈ Finset.range N, ulmInvariant G p j = pRank G p := by
  have htelescope (M : ℕ) : Nat.card (ulmSubgroup G p 0) =
      (∏ j ∈ Finset.range M, p ^ ulmInvariant G p j) * Nat.card (ulmSubgroup G p M) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [ih, card_ulmSubgroup_eq_card_ulmQuotient_mul p M,
        card_ulmQuotient_eq_pow_ulmInvariant hp M, Finset.prod_range_succ, mul_assoc]
  have hM := htelescope N
  rw [ulmSubgroup_zero_right, card_torsionBy_prime_eq_pow_pRank hp,
    ulmSubgroup_eq_bot_of_le_factorization hp hN, AddSubgroup.card_bot, mul_one,
    Finset.prod_pow_eq_pow_sum] at hM
  exact (Nat.pow_right_injective hp.two_le hM).symm

/-- Every finite additive abelian group $G$ is additively isomorphic to an indexed product
$\prod_{i \in \iota} \mathbb{Z}/p_i^{e_i}\mathbb{Z}$ over a finite type $\iota$ with prime bases
$p_i$ and positive exponents $e_i > 0$. -/
theorem exists_pi_zmod_prime_pow_pos_addEquiv (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (p e : ι → ℕ),
      Finite ι ∧ (∀ i, (p i).Prime) ∧ (∀ i, 0 < e i) ∧
        Nonempty (G ≃+ ∀ i, ZMod (p i ^ e i)) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨iso⟩⟩ := equiv_directSum_zmod_of_finite G
  let ι' : Type := {i : ι // 0 < e i}
  let drop : (∀ i : ι, ZMod (p i ^ e i)) ≃+ ∀ j : ι', ZMod (p j.val ^ e j.val) :=
    { toFun := fun x j ↦ x j.val
      invFun := fun y i ↦ if hi : 0 < e i then y ⟨i, hi⟩ else 0
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · rfl
        · exact (ZMod.subsingleton_iff.mpr (by rw [Nat.eq_zero_of_not_pos hi, pow_zero])).elim _ _
      right_inv := fun y ↦ funext fun j ↦ by
        dsimp only; split_ifs with hj
        · rfl
        · exact absurd j.property hj
      map_add' := fun _ _ ↦ rfl }
  exact ⟨ι', fun j ↦ p j.val, fun j ↦ e j.val, inferInstance, fun j ↦ hp j.val, fun j ↦ j.property,
    ⟨(iso.trans (DirectSum.addEquivProd _)).trans drop⟩⟩

/-- **Ulm valuation summation identity**: for any finite additive abelian group $G$, prime $p$,
and bound $N \ge v_p(|G|)$, $\sum_{j=0}^{N-1} (j + 1)\, u_p(j, G) = v_p(|G|)$. -/
theorem sum_succ_mul_ulmInvariant_eq_factorization {G : Type*} [AddCommGroup G] [Finite G]
    {p N : ℕ} (hp : p.Prime) (hN : (Nat.card G).factorization p ≤ N) :
    ∑ j ∈ Finset.range N, (j + 1) * ulmInvariant G p j = (Nat.card G).factorization p := by
  classical
  obtain ⟨ι, q, e, _, hq, he, ⟨E⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv G
  let _ := Fintype.ofFinite ι
  have : ∀ i, NeZero (q i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
  have hval : (Nat.card G).factorization p = ∑ i : ι, if p = q i then e i else 0 := by
    have hcard : Nat.card G = ∏ i : ι, q i ^ e i := by
      rw [Nat.card_congr E.toEquiv, Nat.card_pi]; simp
    rw [hcard, Nat.factorization_prod fun i _ ↦ NeZero.ne _, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hq i).factorization_pow]
    by_cases hpq : p = q i; · subst hpq; simp
    · simp [hpq]
  have hulm (j : ℕ) : ulmInvariant G p j = ∑ i : ι, if p = q i ∧ e i = j + 1 then 1 else 0 := by
    rw [ulmInvariant_congr E p j, ulmInvariant_pi _ hp j]
    exact Finset.sum_congr rfl fun i _ ↦ ulmInvariant_zmod_prime_pow hp (hq i) (e i) j
  simp_rw [hulm, Finset.mul_sum]
  rw [Finset.sum_comm, hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpq : p = q i
  · have hei_le : e i ≤ N := by
      have hle : e i ≤ ∑ i' : ι, if p = q i' then e i' else 0 := by
        simpa [hpq] using Finset.single_le_sum (f := fun i' : ι ↦ if p = q i' then e i' else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp only [hpq, true_and]
    obtain ⟨j₀, hj₀⟩ := Nat.exists_eq_succ_of_ne_zero (he i).ne'
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hne; simp [show e i ≠ j + 1 by omega]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  · simp [hpq]

/-! ### 4. Ulm–Kaplansky isomorphism theorem, elementary divisors, and order-$4$ separation -/

private lemma sum_ulmInvariant_zmod_prime_pow_eq_card_fiber {ι : Type*} [Fintype ι]
    {p e : ι → ℕ} (hp : ∀ i, (p i).Prime) {r : ℕ} (hr : r.Prime) (k : ℕ) :
    (∑ i : ι, ulmInvariant (ZMod (p i ^ e i)) r k) =
      Fintype.card {i : ι // (p i, e i) = (r, k + 1)} := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ulmInvariant_zmod_prime_pow hr (hp i) (e i) k]
  by_cases h1 : r = p i ∧ e i = k + 1
  · have h2 : (p i, e i) = (r, k + 1) := Prod.ext h1.1.symm h1.2
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
  · have h2 : (p i, e i) ≠ (r, k + 1) := fun h ↦ h1 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

private lemma exists_equiv_of_ulmInvariant_pi_eq {ι κ : Type*} [Finite ι] [Finite κ]
    {p : ι → ℕ} {q : κ → ℕ} {e : ι → ℕ} {f : κ → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime) (he : ∀ i, 0 < e i) (hf : ∀ j, 0 < f j)
    (hulm : ∀ r k : ℕ, r.Prime →
      ulmInvariant (∀ i, ZMod (p i ^ e i)) r k = ulmInvariant (∀ j, ZMod (q j ^ f j)) r k) :
    ∃ σ : ι ≃ κ, ∀ i, p i = q (σ i) ∧ e i = f (σ i) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have : ∀ j, NeZero (q j ^ f j) := fun j ↦ ⟨pow_ne_zero (f j) (hq j).ne_zero⟩
  have hfiber (pair : ℕ × ℕ) :
      Fintype.card {i : ι // (p i, e i) = pair} = Fintype.card {j : κ // (q j, f j) = pair} := by
    rcases pair with ⟨r, m⟩
    by_cases hrm : r.Prime ∧ 0 < m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrm.2.ne'
      have hu := hulm r k hrm.1
      rwa [ulmInvariant_pi _ hrm.1 k, ulmInvariant_pi _ hrm.1 k,
        sum_ulmInvariant_zmod_prime_pow_eq_card_fiber hp hrm.1 k,
        sum_ulmInvariant_zmod_prime_pow_eq_card_fiber hq hrm.1 k] at hu
    · have : IsEmpty {i : ι // (p i, e i) = (r, m)} :=
        ⟨fun ⟨i, hi⟩ ↦ hrm ⟨(Prod.mk.inj hi).1 ▸ hp i, (Prod.mk.inj hi).2 ▸ he i⟩⟩
      have : IsEmpty {j : κ // (q j, f j) = (r, m)} :=
        ⟨fun ⟨j, hj⟩ ↦ hrm ⟨(Prod.mk.inj hj).1 ▸ hq j, (Prod.mk.inj hj).2 ▸ hf j⟩⟩
      exact Fintype.card_eq_zero.trans Fintype.card_eq_zero.symm
  let σ : ι ≃ κ := Equiv.ofFiberEquiv fun pair ↦ Fintype.equivOfCardEq (hfiber pair)
  refine ⟨σ, fun i ↦ Prod.mk.inj ?_⟩
  exact (Equiv.ofFiberEquiv_map (f := fun i : ι ↦ (p i, e i))
    (g := fun j : κ ↦ (q j, f j)) (fun pair ↦ Fintype.equivOfCardEq (hfiber pair)) i).symm

/-- **Uniqueness of multi-prime elementary divisors**: if two finite products of nontrivial
prime-power cyclic groups $\prod_{i \in \iota} \mathbb{Z}/p_i^{e_i}\mathbb{Z}$ and
$\prod_{j \in \kappa} \mathbb{Z}/q_j^{f_j}\mathbb{Z}$ ($p_i, q_j$ prime, $e_i, f_j > 0$) are
additively isomorphic, then there exists a bijection $\sigma : \iota \simeq \kappa$ preserving both
the primes and the exponents. -/
theorem exists_equiv_prime_pow_of_addEquiv {ι κ : Type*} [Finite ι] [Finite κ]
    {p : ι → ℕ} {q : κ → ℕ} {e : ι → ℕ} {f : κ → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime) (he : ∀ i, 0 < e i) (hf : ∀ j, 0 < f j)
    (iso : (∀ i, ZMod (p i ^ e i)) ≃+ (∀ j, ZMod (q j ^ f j))) :
    ∃ σ : ι ≃ κ, ∀ i, p i = q (σ i) ∧ e i = f (σ i) :=
  exists_equiv_of_ulmInvariant_pi_eq hp hq he hf fun r k _ ↦ ulmInvariant_congr iso r k

/-- **Ulm–Kaplansky isomorphism theorem for finite abelian groups**: two finite additive abelian
groups $G$ and $H$ are additively isomorphic if and only if $u_p(k, G) = u_p(k, H)$ for every prime
$p$ and every $k \in \mathbb{N}$. -/
theorem nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] [Finite H] :
    Nonempty (G ≃+ H) ↔ ∀ p k : ℕ, p.Prime → ulmInvariant G p k = ulmInvariant H p k := by
  refine ⟨fun ⟨e⟩ p k _ ↦ ulmInvariant_congr e p k, fun hulm ↦ ?_⟩
  obtain ⟨ι, p, e, _, hp, he, ⟨isoG⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv G
  obtain ⟨κ, q, f, _, hq, hf, ⟨isoH⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv H
  obtain ⟨σ, hσ⟩ := exists_equiv_of_ulmInvariant_pi_eq hp hq he hf fun r k hr ↦ by
    rw [← ulmInvariant_congr isoG r k, ← ulmInvariant_congr isoH r k]
    exact hulm r k hr
  let piEqv : (∀ i : ι, ZMod (p i ^ e i)) ≃+ ∀ j : κ, ZMod (q j ^ f j) :=
    (AddEquiv.piCongrRight fun i ↦
        (ZMod.ringEquivCongr (by rw [(hσ i).1, (hσ i).2])).toAddEquiv).trans
      (RingEquiv.piCongrLeft (fun j : κ ↦ ZMod (q j ^ f j)) σ).toAddEquiv
  exact ⟨isoG.trans (piEqv.trans isoH.symm)⟩

/-- On the cyclic group $\mathbb{Z}/4\mathbb{Z}$, $u_2(0, \mathbb{Z}/4\mathbb{Z}) = 0$. -/
theorem ulmInvariant_zmod_four_two_zero : ulmInvariant (ZMod 4) 2 0 = 0 := by
  have heqv : ZMod 4 ≃+ ZMod (2 ^ 2) := (ZMod.ringEquivCongr (by norm_num)).toAddEquiv
  rw [ulmInvariant_congr heqv 2 0, ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 2 0]
  simp

/-- On the cyclic group $\mathbb{Z}/4\mathbb{Z}$, $u_2(1, \mathbb{Z}/4\mathbb{Z}) = 1$. -/
theorem ulmInvariant_zmod_four_two_one : ulmInvariant (ZMod 4) 2 1 = 1 := by
  have heqv : ZMod 4 ≃+ ZMod (2 ^ 2) := (ZMod.ringEquivCongr (by norm_num)).toAddEquiv
  rw [ulmInvariant_congr heqv 2 1, ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 2 1]
  simp

/-- On $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, $u_2(0) = 2$. -/
theorem ulmInvariant_klein_two_zero : ulmInvariant (ZMod 2 × ZMod 2) 2 0 = 2 := by
  rw [ulmInvariant_prod Nat.prime_two 0]
  have h1 : ulmInvariant (ZMod 2) 2 0 = 1 := by
    simpa using ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 1 0
  rw [h1]

/-- On $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, $u_2(1) = 0$. -/
theorem ulmInvariant_klein_two_one : ulmInvariant (ZMod 2 × ZMod 2) 2 1 = 0 := by
  rw [ulmInvariant_prod Nat.prime_two 1]
  have h0 : ulmInvariant (ZMod 2) 2 1 = 0 := by
    simpa using ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 1 1
  rw [h0]

/-- Explicit `[Nontrivial]` witness that both $\mathbb{Z}/4\mathbb{Z}$ and
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ are nontrivial groups of order $4$. -/
theorem nontrivial_and_card_zmod_four_and_klein :
    Nontrivial (ZMod 4) ∧ Nontrivial (ZMod 2 × ZMod 2) ∧
      Nat.card (ZMod 4) = 4 ∧ Nat.card (ZMod 2 × ZMod 2) = 4 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨inferInstance, inferInstance, Nat.card_zmod 4, by simp⟩

/-- Explicit `[Nontrivial]` separation witness: $\mathbb{Z}/4\mathbb{Z}$ and
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ are both nontrivial groups of order $4$ with
distinct Ulm–Kaplansky invariants, so `ZMod 4 ≃+ ZMod 2 × ZMod 2` is empty. -/
theorem isEmpty_addEquiv_zmod_four_prod_zmod_two : IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
  refine ⟨fun e ↦ ?_⟩
  have h := ulmInvariant_congr e 2 0
  rw [ulmInvariant_zmod_four_two_zero, ulmInvariant_klein_two_zero] at h
  omega

end AddCommGroup

end
