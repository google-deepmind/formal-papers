module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup

/-!
# Truncated Valuations and Finite Tate Kernels on DVR Quotients

For an extension $F / K$ of nonarchimedean local fields with compatible valuations, residue degree
$f = [\kappa_F : \kappa_K]$, residue cardinalities $q = |\kappa_K|$ and $Q = |\kappa_F| = q^f$, and
congruence depth $D \in \mathbb{N}$, this module develops the Artinian valuation-shell and
polynomial Tate-kernel structure on $\mathcal{O}_F / \mathfrak{m}_F^D$:

- Finite ideal-image and unit-group cardinalities for $\mathcal{O}_F / \mathfrak{m}_F^D$
  (`IsNonarchimedeanLocalField.natCard_map_maximalIdeal_pow_quotient`,
  `IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_units`) together with scoped
  `Fintype` instances, complementing `TauCeti.IsDiscreteValuationRing` and
  `Ideal.principalUnitGroup`.
- The representative-independent truncated valuation
  `IsNonarchimedeanLocalField.quotientTruncVal`
  ($\bar{v}_{F, D} : \mathcal{O}_F / \mathfrak{m}_F^D \to \{0, \dots, D\}$), filtration
  membership criteria, and valuation-shell cardinalities.
- The polynomial-valued finite Tate kernel `EtaleOrder.finiteTateKernel`
  ($K_{F/K, D} : \mathcal{O}_F / \mathfrak{m}_F^D \to \mathbb{Z}[X]$), degree bound,
  telescoping sum over $\mathfrak{m}_F^t / \mathfrak{m}_F^D$
  (`EtaleOrder.sum_finiteTateKernel_map_maximalIdeal_pow`), and concrete triadic benchmarks on
  $\mathbb{Q}_3$.

## Main declarations

- `IsNonarchimedeanLocalField.natCard_map_maximalIdeal_pow_quotient`,
  `IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_units`: cardinalities of
  $\mathfrak{m}_F^m / \mathfrak{m}_F^D$ and $(\mathcal{O}_F / \mathfrak{m}_F^D)^\times$.
- `IsNonarchimedeanLocalField.quotientTruncVal`,
  `IsNonarchimedeanLocalField.mem_map_maximalIdeal_pow_iff_le_quotientTruncVal`,
  `IsNonarchimedeanLocalField.natCard_quotientTruncVal_eq`: truncated valuation, filtration
  characterization, and shell cardinality.
- `EtaleOrder.finiteTateKernel`, `EtaleOrder.natDegree_finiteTateKernel_le`,
  `EtaleOrder.sum_finiteTateKernel_map_maximalIdeal_pow`: polynomial finite Tate kernel, degree
  bound, and telescoping sum.

## Source correspondence

- `sec:ftk-finite-tate-kernels`: module overview of DVR quotients, truncated valuations, and finite
  Tate kernels.
- `def:ftk-truncated-val-and-kernel`: `IsNonarchimedeanLocalField.quotientTruncVal`,
  `IsNonarchimedeanLocalField.quotientTruncVal_def`, `EtaleOrder.finiteTateKernel`,
  `EtaleOrder.finiteTateKernel_def`, `EtaleOrder.finiteTateKernel_zero`,
  `EtaleOrder.finiteTateKernel_of_ne_zero`.
- `lem:ftk-quotient-card-and-shells`:
  `IsNonarchimedeanLocalField.nontrivial_quotient_maximalIdeal_pow`,
  `IsNonarchimedeanLocalField.natCard_map_maximalIdeal_pow_quotient`,
  `IsNonarchimedeanLocalField.isUnit_quotient_maximalIdeal_pow_iff`,
  `IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_units`,
  `IsNonarchimedeanLocalField.quotientTruncVal_mk`,
  `IsNonarchimedeanLocalField.quotientTruncVal_zero`,
  `IsNonarchimedeanLocalField.quotientTruncVal_le`,
  `IsNonarchimedeanLocalField.quotientTruncVal_lt_iff_ne_zero`,
  `IsNonarchimedeanLocalField.quotientTruncVal_eq_self_iff`,
  `IsNonarchimedeanLocalField.quotientTruncVal_mk_of_lt`,
  `IsNonarchimedeanLocalField.mem_map_maximalIdeal_pow_iff_le_quotientTruncVal`,
  `IsNonarchimedeanLocalField.natCard_quotientTruncVal_eq`,
  `IsNonarchimedeanLocalField.card_filter_quotientTruncVal_eq`,
  `IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_padic_three_two`,
  `IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_units_padic_three_two`.
- `thm:ftk-telescoping-sum`: `EtaleOrder.natDegree_finiteTateKernel_le`,
  `EtaleOrder.sum_finiteTateKernel_map_maximalIdeal_pow`,
  `EtaleOrder.finiteTateKernel_padic_three_one_zero`,
  `EtaleOrder.finiteTateKernel_padic_three_one_one`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open ValuativeRel IsLocalRing Polynomial
open scoped BigOperators

local instance instValuativeExtensionSelfFTK (A : Type*) [CommSemiring A] [ValuativeRel A] :
    ValuativeExtension A A where
  vle_iff_vle := Iff.rfl

/-- Every power $\mathfrak{m}_F^D$ of the maximal ideal of $\mathcal{O}_F$ is nonzero. -/
local instance instNeZeroMaximalIdealPowFTK {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (D : ℕ) : NeZero (𝓂[F] ^ D) :=
  ⟨pow_ne_zero D (IsDiscreteValuationRing.not_a_field 𝒪[F])⟩

namespace IsNonarchimedeanLocalField

/-! ### 1. DVR quotient and ideal-power cardinalities -/

section QuotientCard

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Canonical `Fintype` structure on $\mathcal{O}_F / \mathfrak{m}_F^D$. -/
noncomputable scoped instance instFintypeQuotientMaximalIdealPow (D : ℕ) :
    Fintype (𝒪[F] ⧸ 𝓂[F] ^ D) :=
  Fintype.ofFinite _

/-- Canonical `Fintype` structure on the image $\mathfrak{m}_F^t / \mathfrak{m}_F^D$ inside
$\mathcal{O}_F / \mathfrak{m}_F^D$. -/
noncomputable scoped instance instFintypeMapMaximalIdealPowQuotient (t D : ℕ) :
    Fintype ↥((𝓂[F] ^ t).map (Ideal.Quotient.mk (𝓂[F] ^ D))) :=
  Fintype.ofFinite _

/-- For $m \le D$, the image $\mathfrak{m}_F^m / \mathfrak{m}_F^D$ inside
$\mathcal{O}_F / \mathfrak{m}_F^D$ has cardinality $|\kappa_F|^{D - m}$. -/
theorem natCard_map_maximalIdeal_pow_quotient {m D : ℕ} (hm : m ≤ D) :
    Nat.card ↥((𝓂[F] ^ m).map (Ideal.Quotient.mk (𝓂[F] ^ D))) =
      (Nat.card 𝓀[F]) ^ (D - m) := by
  have hmul := Submodule.card_quotient_mul_card_quotient
    (𝓂[F] ^ m) (𝓂[F] ^ D) (Ideal.pow_le_pow_right hm)
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow] at hmul
  have hset : ((𝓂[F] ^ m).map (Ideal.Quotient.mk (𝓂[F] ^ D)) : Set (𝒪[F] ⧸ 𝓂[F] ^ D)) =
      (Submodule.map (𝓂[F] ^ D).mkQ (𝓂[F] ^ m) : Set (𝒪[F] ⧸ 𝓂[F] ^ D)) := by
    rw [Ideal.map_eq_image_of_surjective _ Ideal.Quotient.mk_surjective, Submodule.map_coe]
    rfl
  have hcard : Nat.card ↥((𝓂[F] ^ m).map (Ideal.Quotient.mk (𝓂[F] ^ D))) =
      Nat.card ↥(Submodule.map (𝓂[F] ^ D).mkQ (𝓂[F] ^ m)) :=
    Nat.card_congr (Set.equivOfEq hset)
  rw [← hcard] at hmul
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.card_pos (α := 𝓀[F])) m)
  rw [hmul, ← pow_add, Nat.sub_add_cancel hm]

/-- When $1 \le D$, the quotient ring $\mathcal{O}_F / \mathfrak{m}_F^D$ is nontrivial. -/
theorem nontrivial_quotient_maximalIdeal_pow {D : ℕ} (hD : 1 ≤ D) :
    Nontrivial (𝒪[F] ⧸ 𝓂[F] ^ D) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  exact (maximalIdeal.isMaximal 𝒪[F]).ne_top
    (top_unique (htop ▸ Ideal.pow_le_self (by omega)))

/-- For $1 \le D$, a class $z \in \mathcal{O}_F / \mathfrak{m}_F^D$ is a unit if and only if it
does not lie in $\mathfrak{m}_F / \mathfrak{m}_F^D$. -/
theorem isUnit_quotient_maximalIdeal_pow_iff {D : ℕ} (hD : 1 ≤ D) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    IsUnit z ↔ z ∉ (𝓂[F] ^ 1).map (Ideal.Quotient.mk (𝓂[F] ^ D)) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem : Ideal.Quotient.mk (𝓂[F] ^ D) a ∈
      (𝓂[F] ^ 1).map (Ideal.Quotient.mk (𝓂[F] ^ D)) ↔ a ∈ 𝓂[F] := by
    rw [pow_one, Ideal.mem_quotient_iff_mem_sup,
      sup_eq_left.mpr (Ideal.pow_le_self (by omega))]
  rw [hmem]
  constructor
  · intro hu ha
    have : Nontrivial (𝒪[F] ⧸ 𝓂[F] ^ D) := nontrivial_quotient_maximalIdeal_pow hD
    have hpow : (Ideal.Quotient.mk (𝓂[F] ^ D) a) ^ D = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow ha D
    exact not_isUnit_zero (hpow ▸ hu.pow D)
  · intro ha
    exact ((notMem_maximalIdeal.mp ha).map (Ideal.Quotient.mk (𝓂[F] ^ D)))

/-- For $1 \le D$, the unit group $(\mathcal{O}_F / \mathfrak{m}_F^D)^\times$ has cardinality
$(|\kappa_F| - 1) |\kappa_F|^{D - 1}$. -/
theorem natCard_quotient_maximalIdeal_pow_units {D : ℕ} (hD : 1 ≤ D) :
    Nat.card (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ =
      (Nat.card 𝓀[F] - 1) * (Nat.card 𝓀[F]) ^ (D - 1) := by
  classical
  set R := 𝒪[F] ⧸ 𝓂[F] ^ D
  set M₁ := (𝓂[F] ^ 1).map (Ideal.Quotient.mk (𝓂[F] ^ D))
  have e_units : Rˣ ≃ {z : R // z ∉ M₁} :=
    (Equiv.ofBijective (fun u : Rˣ ↦ (⟨(u : R), u.isUnit⟩ : {z : R // IsUnit z}))
      ⟨fun u₁ u₂ h ↦ Units.ext (congrArg Subtype.val h),
       fun ⟨z, hz⟩ ↦ ⟨hz.unit, Subtype.ext hz.unit_spec⟩⟩).trans
      (Equiv.subtypeEquivRight fun z ↦ isUnit_quotient_maximalIdeal_pow_iff hD z)
  have hsum : Nat.card ↥M₁ + Nat.card {z : R // z ∉ M₁} = Nat.card R := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (· ∈ M₁))
  rw [Nat.card_congr e_units]
  have hM₁ : Nat.card ↥M₁ = (Nat.card 𝓀[F]) ^ (D - 1) :=
    natCard_map_maximalIdeal_pow_quotient hD
  have hR : Nat.card R = (Nat.card 𝓀[F]) * (Nat.card 𝓀[F]) ^ (D - 1) := by
    rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
      ← pow_succ', Nat.sub_add_cancel hD]
  rw [hM₁, hR] at hsum
  rw [Nat.sub_mul, one_mul]
  omega

end QuotientCard

/-! ### 2. Truncated valuation on $\mathcal{O}_F / \mathfrak{m}_F^D$ -/

section QuotientTruncVal

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The truncated valuation $\bar{v}_{F, D} : \mathcal{O}_F / \mathfrak{m}_F^D \to \{0, \dots, D\}$,
sending a residue class $z$ to $\min(v_F(a), D)$ for any lift $a \in \mathcal{O}_F$. -/
noncomputable def quotientTruncVal (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) : ℕ :=
  (IsDiscreteValuationRing.addVal 𝒪[F] (Quotient.out z) ⊓ (D : ℕ∞)).toNat

variable {F}

/-- Explicit formula for `IsNonarchimedeanLocalField.quotientTruncVal`. -/
theorem quotientTruncVal_def (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    quotientTruncVal F D z =
      (IsDiscreteValuationRing.addVal 𝒪[F] (Quotient.out z) ⊓ (D : ℕ∞)).toNat :=
  rfl

private lemma addVal_inf_eq_of_sub_mem {D : ℕ} {a b : 𝒪[F]} (h : a - b ∈ 𝓂[F] ^ D) :
    IsDiscreteValuationRing.addVal 𝒪[F] a ⊓ (D : ℕ∞) =
      IsDiscreteValuationRing.addVal 𝒪[F] b ⊓ (D : ℕ∞) := by
  have hle : ∀ {x y : 𝒪[F]}, y - x ∈ 𝓂[F] ^ D →
      IsDiscreteValuationRing.addVal 𝒪[F] x ⊓ (D : ℕ∞) ≤
        IsDiscreteValuationRing.addVal 𝒪[F] y ⊓ (D : ℕ∞) := by
    intro x y hxy
    have hd : (D : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[F] (y - x) :=
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp hxy
    refine le_inf ?_ inf_le_right
    calc IsDiscreteValuationRing.addVal 𝒪[F] x ⊓ (D : ℕ∞)
        ≤ IsDiscreteValuationRing.addVal 𝒪[F] x ⊓
            IsDiscreteValuationRing.addVal 𝒪[F] (y - x) := inf_le_inf_left _ hd
      _ ≤ IsDiscreteValuationRing.addVal 𝒪[F] (x + (y - x)) :=
            IsDiscreteValuationRing.addVal_add
      _ = IsDiscreteValuationRing.addVal 𝒪[F] y := by rw [add_sub_cancel]
  exact le_antisymm (hle (by simpa using Submodule.neg_mem _ h)) (hle h)

/-- Evaluating `quotientTruncVal` on `Ideal.Quotient.mk (𝓂[F] ^ D) a` computes
$\min(v_F(a), D)$ independently of the representative $a \in \mathcal{O}_F$. -/
theorem quotientTruncVal_mk (D : ℕ) (a : 𝒪[F]) :
    quotientTruncVal F D (Ideal.Quotient.mk (𝓂[F] ^ D) a) =
      (IsDiscreteValuationRing.addVal 𝒪[F] a ⊓ (D : ℕ∞)).toNat := by
  rw [quotientTruncVal_def]
  have hout : Ideal.Quotient.mk (𝓂[F] ^ D)
      (Quotient.out (Ideal.Quotient.mk (𝓂[F] ^ D) a)) =
      Ideal.Quotient.mk (𝓂[F] ^ D) a :=
    Ideal.Quotient.mk_out _
  rw [addVal_inf_eq_of_sub_mem (Ideal.Quotient.eq.mp hout)]

@[simp, grind =]
theorem quotientTruncVal_zero (D : ℕ) : quotientTruncVal F D 0 = D := by
  change quotientTruncVal F D (Ideal.Quotient.mk (𝓂[F] ^ D) 0) = D
  rw [quotientTruncVal_mk]
  simp

/-- The truncated valuation on $\mathcal{O}_F / \mathfrak{m}_F^D$ is bounded above by $D$. -/
theorem quotientTruncVal_le (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    quotientTruncVal F D z ≤ D := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [quotientTruncVal_mk]
  exact ENat.toNat_le_of_le_natCast inf_le_right

/-- When $v_F(a) < D$, the truncated valuation of $a + \mathfrak{m}_F^D$ equals $v_F(a)$. -/
theorem quotientTruncVal_mk_of_lt {D : ℕ} {a : 𝒪[F]}
    (ha : IsDiscreteValuationRing.addVal 𝒪[F] a < (D : ℕ∞)) :
    quotientTruncVal F D (Ideal.Quotient.mk (𝓂[F] ^ D) a) =
      (IsDiscreteValuationRing.addVal 𝒪[F] a).toNat := by
  rw [quotientTruncVal_mk, inf_eq_left.mpr ha.le]

/-- For $m \le D$, a residue class $z \in \mathcal{O}_F / \mathfrak{m}_F^D$ belongs to the image
$\mathfrak{m}_F^m / \mathfrak{m}_F^D$ if and only if $m \le \bar{v}_{F, D}(z)$. -/
theorem mem_map_maximalIdeal_pow_iff_le_quotientTruncVal {m D : ℕ} (hm : m ≤ D)
    (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    z ∈ (𝓂[F] ^ m).map (Ideal.Quotient.mk (𝓂[F] ^ D)) ↔ m ≤ quotientTruncVal F D z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right hm),
    TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, quotientTruncVal_mk]
  have hne : IsDiscreteValuationRing.addVal 𝒪[F] a ⊓ (D : ℕ∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top D) inf_le_right
  have hmD : (m : ℕ∞) ≤ (D : ℕ∞) := by exact_mod_cast hm
  rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne, le_inf_iff, and_iff_left hmD]

/-- The truncated valuation of $z \in \mathcal{O}_F / \mathfrak{m}_F^D$ is strictly less than $D$
if and only if $z \ne 0$. -/
theorem quotientTruncVal_lt_iff_ne_zero {D : ℕ} {z : 𝒪[F] ⧸ 𝓂[F] ^ D} :
    quotientTruncVal F D z < D ↔ z ≠ 0 := by
  have hz0 : z = 0 ↔ D ≤ quotientTruncVal F D z := by
    rw [← mem_map_maximalIdeal_pow_iff_le_quotientTruncVal le_rfl z]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.mem_quotient_iff_mem le_rfl, Ideal.Quotient.eq_zero_iff_mem]
  rw [Ne, hz0, not_le]

/-- The truncated valuation of $z \in \mathcal{O}_F / \mathfrak{m}_F^D$ equals $D$ if and only if
$z = 0$. -/
theorem quotientTruncVal_eq_self_iff {D : ℕ} {z : 𝒪[F] ⧸ 𝓂[F] ^ D} :
    quotientTruncVal F D z = D ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quotientTruncVal_zero D⟩
  by_contra hne
  exact (quotientTruncVal_lt_iff_ne_zero.mpr hne).ne h

/-- For $m < D$, the valuation shell $\{z \in \mathcal{O}_F / \mathfrak{m}_F^D \mid
\bar{v}_{F, D}(z) = m\}$ has cardinality $(|\kappa_F| - 1) |\kappa_F|^{D - 1 - m}$. -/
theorem natCard_quotientTruncVal_eq {m D : ℕ} (hm : m < D) :
    Nat.card {z : 𝒪[F] ⧸ 𝓂[F] ^ D | quotientTruncVal F D z = m} =
      (Nat.card 𝓀[F] - 1) * (Nat.card 𝓀[F]) ^ (D - 1 - m) := by
  set M₀ : Set (𝒪[F] ⧸ 𝓂[F] ^ D) := ↑((𝓂[F] ^ m).map (Ideal.Quotient.mk (𝓂[F] ^ D)))
  set M₁ : Set (𝒪[F] ⧸ 𝓂[F] ^ D) := ↑((𝓂[F] ^ (m + 1)).map (Ideal.Quotient.mk (𝓂[F] ^ D)))
  have hset : {z : 𝒪[F] ⧸ 𝓂[F] ^ D | quotientTruncVal F D z = m} = M₀ \ M₁ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, M₀, M₁,
      mem_map_maximalIdeal_pow_iff_le_quotientTruncVal hm.le,
      mem_map_maximalIdeal_pow_iff_le_quotientTruncVal hm]
    omega
  have hsub : M₁ ⊆ M₀ :=
    Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ m))
  rw [Nat.card_coe_set_eq, hset, Set.ncard_sdiff hsub, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  have h₀ : Nat.card ↥M₀ = (Nat.card 𝓀[F]) ^ (D - m) :=
    natCard_map_maximalIdeal_pow_quotient hm.le
  have h₁ : Nat.card ↥M₁ = (Nat.card 𝓀[F]) ^ (D - (m + 1)) :=
    natCard_map_maximalIdeal_pow_quotient hm
  rw [h₀, h₁, show D - m = (D - 1 - m) + 1 by omega,
    show D - (m + 1) = D - 1 - m by omega, pow_succ', Nat.sub_mul, one_mul]

/-- Finset cardinality form of `IsNonarchimedeanLocalField.natCard_quotientTruncVal_eq`
for $m < D$. -/
theorem card_filter_quotientTruncVal_eq {m D : ℕ} (hm : m < D) :
    (Finset.univ.filter fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ quotientTruncVal F D z = m).card =
      (Nat.card 𝓀[F] - 1) * (Nat.card 𝓀[F]) ^ (D - 1 - m) := by
  rw [← natCard_quotientTruncVal_eq hm]
  have e : {z : 𝒪[F] ⧸ 𝓂[F] ^ D | quotientTruncVal F D z = m} ≃
      ↥(Finset.univ.filter fun z : 𝒪[F] ⧸ 𝓂[F] ^ D ↦ quotientTruncVal F D z = m) :=
    Equiv.subtypeEquivRight fun z ↦ by simp
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end QuotientTruncVal

section QuotientBenchmarks

/-- At depth $D = 2$, the quotient $\mathcal{O}_{\mathbb{Q}_3} / \mathfrak{m}_{\mathbb{Q}_3}^2$ has
cardinality $9$. -/
theorem natCard_quotient_maximalIdeal_pow_padic_three_two :
    Nat.card (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]] ^ 2) = 9 := by
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
    Padic.natCard_residueField 3]
  norm_num

/-- At depth $D = 2$, the unit group
$(\mathcal{O}_{\mathbb{Q}_3} / \mathfrak{m}_{\mathbb{Q}_3}^2)^\times$ has cardinality $6$. -/
theorem natCard_quotient_maximalIdeal_pow_units_padic_three_two :
    Nat.card (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]] ^ 2)ˣ = 6 := by
  rw [natCard_quotient_maximalIdeal_pow_units (by decide : 1 ≤ 2), Padic.natCard_residueField 3]
  norm_num

end QuotientBenchmarks

end IsNonarchimedeanLocalField

/-! ### 3. Finite Tate kernel polynomial -/

namespace EtaleOrder

open IsNonarchimedeanLocalField

section FiniteTateKernel

variable (K F : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F]

/-- The polynomial-valued finite Tate kernel $K_{F/K, D} : \mathcal{O}_F / \mathfrak{m}_F^D \to
\mathbb{Z}[X]$ attached to an extension $F / K$ of nonarchimedean local fields at depth $D$:
equal to $(Q - 1) Q^{D - 1} X^{f D}$ at $z = 0$ and $(1 - X^f) Q^m X^{f m}$ when $z \ne 0$ has
truncated valuation $m = \bar{v}_{F, D}(z)$. -/
noncomputable def finiteTateKernel (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) : Polynomial ℤ :=
  have := Classical.propDecidable (z = 0)
  if z = 0 then
    Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) * (Nat.card 𝓀[F] : ℤ) ^ (D - 1)) *
      Polynomial.X ^ (TauCeti.inertiaDegree K F * D)
  else
    (1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
      Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ quotientTruncVal F D z) *
      Polynomial.X ^ (TauCeti.inertiaDegree K F * quotientTruncVal F D z)

variable {K F}

/-- Explicit piecewise formula for `EtaleOrder.finiteTateKernel`. -/
theorem finiteTateKernel_def (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    finiteTateKernel K F D z =
      (have := Classical.propDecidable (z = 0)
      if z = 0 then
        Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) * (Nat.card 𝓀[F] : ℤ) ^ (D - 1)) *
          Polynomial.X ^ (TauCeti.inertiaDegree K F * D)
      else
        (1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
          Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ quotientTruncVal F D z) *
          Polynomial.X ^ (TauCeti.inertiaDegree K F * quotientTruncVal F D z)) :=
  rfl

@[simp, grind =]
theorem finiteTateKernel_zero (D : ℕ) :
    finiteTateKernel K F D 0 =
      Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) * (Nat.card 𝓀[F] : ℤ) ^ (D - 1)) *
        Polynomial.X ^ (TauCeti.inertiaDegree K F * D) := by
  simp [finiteTateKernel]

/-- Evaluation of `EtaleOrder.finiteTateKernel` at a nonzero residue class $z \ne 0$. -/
theorem finiteTateKernel_of_ne_zero {D : ℕ} {z : 𝒪[F] ⧸ 𝓂[F] ^ D} (hz : z ≠ 0) :
    finiteTateKernel K F D z =
      (1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
        Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ quotientTruncVal F D z) *
        Polynomial.X ^ (TauCeti.inertiaDegree K F * quotientTruncVal F D z) := by
  simp [finiteTateKernel, hz]

/-- For $1 \le D$, the finite Tate kernel polynomial $K_{F/K, D}(z)$ has degree at most $f D$. -/
theorem natDegree_finiteTateKernel_le {D : ℕ} (hD : 1 ≤ D) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    (finiteTateKernel K F D z).natDegree ≤ TauCeti.inertiaDegree K F * D := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
  by_cases hz : z = 0
  · subst hz
    rw [finiteTateKernel_zero, Nat.add_sub_cancel_left]
    exact (Polynomial.natDegree_mul_le ..).trans
      (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le _)
  · rw [finiteTateKernel_of_ne_zero hz]
    have hm : quotientTruncVal F (1 + d) z + 1 ≤ 1 + d :=
      quotientTruncVal_lt_iff_ne_zero.mpr hz
    have hdeg1 : (1 - (Polynomial.X : ℤ[X]) ^ TauCeti.inertiaDegree K F).natDegree ≤
        TauCeti.inertiaDegree K F := by
      refine (Polynomial.natDegree_sub_le ..).trans ?_
      simp
    calc ((1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
            Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ quotientTruncVal F (1 + d) z) *
            Polynomial.X ^ (TauCeti.inertiaDegree K F *
              quotientTruncVal F (1 + d) z)).natDegree
        ≤ ((1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
            Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ quotientTruncVal F (1 + d) z)).natDegree +
            (Polynomial.X ^ (TauCeti.inertiaDegree K F *
              quotientTruncVal F (1 + d) z) : ℤ[X]).natDegree :=
          Polynomial.natDegree_mul_le ..
      _ ≤ (1 - (Polynomial.X : ℤ[X]) ^ TauCeti.inertiaDegree K F).natDegree +
            (Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^
              quotientTruncVal F (1 + d) z)).natDegree +
            TauCeti.inertiaDegree K F * quotientTruncVal F (1 + d) z := by
          gcongr
          · exact Polynomial.natDegree_mul_le ..
          · exact Polynomial.natDegree_X_pow_le _
      _ ≤ TauCeti.inertiaDegree K F + 0 +
            TauCeti.inertiaDegree K F * quotientTruncVal F (1 + d) z := by
          rw [Polynomial.natDegree_C]
          gcongr
      _ = TauCeti.inertiaDegree K F * (quotientTruncVal F (1 + d) z + 1) := by ring
      _ ≤ TauCeti.inertiaDegree K F * (1 + d) := Nat.mul_le_mul_left _ hm

/-- Telescoping sum of `EtaleOrder.finiteTateKernel` over $\mathfrak{m}_F^t / \mathfrak{m}_F^D$
for $1 \le D$ and $t \le D$:
$\sum_{z \in \mathfrak{m}_F^t / \mathfrak{m}_F^D} K_{F/K, D}(z)(X) =
(Q - 1) Q^{D - 1} X^{f t}$. -/
theorem sum_finiteTateKernel_map_maximalIdeal_pow {t D : ℕ} (hD : 1 ≤ D) (ht : t ≤ D) :
    ∑ z : ↥((𝓂[F] ^ t).map (Ideal.Quotient.mk (𝓂[F] ^ D))),
        finiteTateKernel K F D z.val =
      Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) * (Nat.card 𝓀[F] : ℤ) ^ (D - 1)) *
        Polynomial.X ^ (TauCeti.inertiaDegree K F * t) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
  rw [Nat.add_sub_cancel_left]
  have hsub_sum : ∀ s ≤ 1 + d,
      ∑ z : ↥((𝓂[F] ^ s).map (Ideal.Quotient.mk (𝓂[F] ^ (1 + d)))),
        finiteTateKernel K F (1 + d) z.val =
      ∑ z ∈ Finset.univ.filter
          (fun z : 𝒪[F] ⧸ 𝓂[F] ^ (1 + d) ↦ s ≤ quotientTruncVal F (1 + d) z),
        finiteTateKernel K F (1 + d) z := by
    intro s hs
    symm
    refine Finset.sum_subtype _ (fun z ↦ ?_) _
    simp [mem_map_maximalIdeal_pow_iff_le_quotientTruncVal hs]
  rw [hsub_sum t ht]
  suffices hfilter : ∀ k : ℕ, ∀ s : ℕ, s ≤ 1 + d → (1 + d) - s = k →
      ∑ z ∈ Finset.univ.filter
          (fun z : 𝒪[F] ⧸ 𝓂[F] ^ (1 + d) ↦ s ≤ quotientTruncVal F (1 + d) z),
        finiteTateKernel K F (1 + d) z =
      Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) * (Nat.card 𝓀[F] : ℤ) ^ d) *
        Polynomial.X ^ (TauCeti.inertiaDegree K F * s) from
    hfilter ((1 + d) - t) t ht rfl
  intro k
  induction k with
  | zero =>
    intro s hs hk
    have hsD : s = 1 + d := by omega
    subst hsD
    have hsingleton : Finset.univ.filter
        (fun z : 𝒪[F] ⧸ 𝓂[F] ^ (1 + d) ↦ 1 + d ≤ quotientTruncVal F (1 + d) z) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ quotientTruncVal_eq_self_iff.mp
        (le_antisymm (quotientTruncVal_le (1 + d) z) h), fun h ↦ by subst h; simp⟩
    rw [hsingleton, Finset.sum_singleton, finiteTateKernel_zero, Nat.add_sub_cancel_left]
  | succ k ih =>
    intro s hs hk
    have hs_lt : s < 1 + d := by omega
    set S_eq := Finset.univ.filter
      (fun z : 𝒪[F] ⧸ 𝓂[F] ^ (1 + d) ↦ quotientTruncVal F (1 + d) z = s)
    set S_gt := Finset.univ.filter
      (fun z : 𝒪[F] ⧸ 𝓂[F] ^ (1 + d) ↦ s + 1 ≤ quotientTruncVal F (1 + d) z)
    have hunion : Finset.univ.filter
        (fun z : 𝒪[F] ⧸ 𝓂[F] ^ (1 + d) ↦ s ≤ quotientTruncVal F (1 + d) z) =
        S_eq ∪ S_gt := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_eq, S_gt]
      omega
    have hdisj : Disjoint S_eq S_gt := by
      rw [Finset.disjoint_filter]
      intro z _ h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj, ih (s + 1) hs_lt (by omega)]
    have hshell : ∑ z ∈ S_eq, finiteTateKernel K F (1 + d) z =
        Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) * (Nat.card 𝓀[F] : ℤ) ^ d) *
          ((1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
            Polynomial.X ^ (TauCeti.inertiaDegree K F * s)) := by
      have hcongr : ∑ z ∈ S_eq, finiteTateKernel K F (1 + d) z =
          ∑ _z ∈ S_eq, (1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
            Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ s) *
            Polynomial.X ^ (TauCeti.inertiaDegree K F * s) := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzs : quotientTruncVal F (1 + d) z = s := (Finset.mem_filter.mp hz).2
        have hz0 : z ≠ 0 := quotientTruncVal_lt_iff_ne_zero.mp (hzs ▸ hs_lt)
        rw [finiteTateKernel_of_ne_zero hz0, hzs]
      rw [hcongr, Finset.sum_const, card_filter_quotientTruncVal_eq hs_lt,
        Nat.add_sub_cancel_left, nsmul_eq_mul]
      have hQ1 : 1 ≤ Nat.card 𝓀[F] := Nat.card_pos
      have hcast : (((Nat.card 𝓀[F] - 1) * (Nat.card 𝓀[F]) ^ (d - s) : ℕ) : ℤ[X]) =
          Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) *
            (Nat.card 𝓀[F] : ℤ) ^ (d - s)) := by
        rw [← Polynomial.C_eq_natCast]
        congr 1
        push_cast [hQ1]
        rfl
      rw [hcast]
      have hexp : (Nat.card 𝓀[F] : ℤ) ^ (d - s) * (Nat.card 𝓀[F] : ℤ) ^ s =
          (Nat.card 𝓀[F] : ℤ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) * (Nat.card 𝓀[F] : ℤ) ^ (d - s)) *
              ((1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
                Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ s) *
                Polynomial.X ^ (TauCeti.inertiaDegree K F * s))
          = (Polynomial.C ((Nat.card 𝓀[F] : ℤ) - 1) *
              (Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ (d - s)) *
                Polynomial.C ((Nat.card 𝓀[F] : ℤ) ^ s))) *
              ((1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
                Polynomial.X ^ (TauCeti.inertiaDegree K F * s)) := by
            rw [map_mul]
            ring
        _ = Polynomial.C (((Nat.card 𝓀[F] : ℤ) - 1) * (Nat.card 𝓀[F] : ℤ) ^ d) *
              ((1 - Polynomial.X ^ TauCeti.inertiaDegree K F) *
                Polynomial.X ^ (TauCeti.inertiaDegree K F * s)) := by
            rw [← map_mul, hexp, ← map_mul]
    rw [hshell, show TauCeti.inertiaDegree K F * (s + 1) =
      TauCeti.inertiaDegree K F + TauCeti.inertiaDegree K F * s by ring, pow_add]
    ring

end FiniteTateKernel

section KernelBenchmarks

/-! ### 4. Concrete triadic kernel benchmarks on $\mathbb{Q}_3$ -/

/-- Evaluation of the finite Tate kernel on $\mathbb{Q}_3 / \mathbb{Q}_3$ at depth $D = 1$ and
$z = 0$: $K_{\mathbb{Q}_3 / \mathbb{Q}_3, 1}(0)(X) = 2 X$. -/
theorem finiteTateKernel_padic_three_one_zero :
    finiteTateKernel ℚ_[3] ℚ_[3] 1 0 = 2 * Polynomial.X := by
  have hf : TauCeti.inertiaDegree ℚ_[3] ℚ_[3] = 1 := by
    rw [TauCeti.inertiaDegree_def]
    exact Module.finrank_self _
  rw [finiteTateKernel_zero, Padic.natCard_residueField 3, hf]
  norm_num

/-- Evaluation of the finite Tate kernel on $\mathbb{Q}_3 / \mathbb{Q}_3$ at depth $D = 1$ and
$z = 1$: $K_{\mathbb{Q}_3 / \mathbb{Q}_3, 1}(1)(X) = 1 - X$. -/
theorem finiteTateKernel_padic_three_one_one :
    finiteTateKernel ℚ_[3] ℚ_[3] 1 1 = 1 - Polynomial.X := by
  have _ : Nontrivial (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]] ^ 1) :=
    nontrivial_quotient_maximalIdeal_pow (by decide : 1 ≤ 1)
  have hf : TauCeti.inertiaDegree ℚ_[3] ℚ_[3] = 1 := by
    rw [TauCeti.inertiaDegree_def]
    exact Module.finrank_self _
  have hv1 : quotientTruncVal ℚ_[3] 1 1 = 0 := by
    change quotientTruncVal ℚ_[3] 1 (Ideal.Quotient.mk (𝓂[ℚ_[3]] ^ 1) 1) = 0
    rw [quotientTruncVal_mk_of_lt]
    · simp
    · simp
  rw [finiteTateKernel_of_ne_zero one_ne_zero, hv1, hf, Padic.natCard_residueField 3]
  simp

end KernelBenchmarks

end EtaleOrder
