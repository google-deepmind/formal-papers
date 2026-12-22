module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Duality
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Ribbon
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic

/-!
# The Eulerian Flag Algebra and Peak Quasisymmetric Duality

Billera–Liu's Eulerian flag algebra `EulerianAlg R = NSym R / ⟨χ₂, χ₄, …⟩` over any commutative
ring $R$, associative and commutative universal properties, the odd-generator presentation and
vanishing of all positive Euler forms when $2 \in R^\times$, Gessel's fundamental basis, and graded
duality with Stembridge's peak submodule `peakSubmodule R n`.

## Main declarations

- **Euler forms**: `length_le_of_coarsens`, `compWeight_eq_of_coarsens`,
  `RBasis_eq_neg_one_pow_smul_sum_coarsenings`, `ncEulerForm`, `ncEulerForm_two`,
  `ncEulerForm_three`.
- **Eulerian algebra**: `EulerianRel`, `EulerianAlg`, `mkEulerianAlgHom`, `liftEulerianAlgHom`,
  `eulerianGen`, `eulerianFlagF`, `eulerianFlagH`, `sum_antidiagonal_odd_eq_zero_of_comm`,
  `liftEulerianComm`.
- **Odd-generator presentation**: `sum_antidiagonal_eq_zero_of_even_of_isUnit_two`,
  `mkEulerianAlgHom_ncEulerForm_eq_zero`, `eulerianGen_mem_adjoin_odd`,
  `adjoin_eulerianGen_odd_eq_top`, `eulerianOddFreeEquiv`.
- **Fundamental basis & peak duality**: `weightSubmodule`, `weightProj`, `qsymWeightSubmodule`,
  `fundamentalQSym`, `basisFundamental`, `nsymWeightDualEquiv`, `IsOddComp`, `oddCompsOfWeight`,
  `card_oddCompsOfWeight_pos`, `eulerianWeightSubmodule`, `eulerianOddCoord`, `eulerianWeightBasis`,
  `peakSubmodule`, `eulerianPeakPairing`, `oddPeakQSym`, `peakBasis`, `eulerianPeakDualEquiv`.
-/

@[expose] public section

namespace NSym
open Finset

private theorem finite_pair_duality {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] N →ₗ[R] R) (e : ι → M) (f : ι → N)
    (hef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0) (hM : ∀ x : M, x = ∑ i, B x (f i) • e i)
    (hN : ∀ y : N, (∀ i, B (e i) y = 0) → y = 0) :
    (LinearIndependent R e ∧ ⊤ ≤ Submodule.span R (Set.range e)) ∧
    (LinearIndependent R f ∧ ⊤ ≤ Submodule.span R (Set.range f)) ∧ Function.Bijective B := by
  have he_li : LinearIndependent R e := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h := congrArg (fun x ↦ B x (f i)) hc
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply, smul_eq_mul, hef, mul_ite, mul_one, mul_zero] at h
    rwa [sum_eq_single i (fun _ _ hne ↦ ite_eq_right hne) (fun h' ↦ absurd (mem_univ i) h'),
      ite_eq_left rfl] at h
  have hf_li : LinearIndependent R f := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have h := congrArg (B (e j)) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, hef, mul_ite, mul_one, mul_zero] at h
    rwa [sum_eq_single j (fun _ _ hne ↦ ite_eq_right hne.symm) (fun h' ↦ absurd (mem_univ j) h'),
      ite_eq_left rfl] at h
  have hf_eq : ∀ y : N, y = ∑ j, B (e j) y • f j := fun y ↦ sub_eq_zero.mp <| hN _ fun i ↦ by
    simp only [map_sub, map_sum, map_smul, hef, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single i (fun _ _ hne ↦ ite_eq_right hne.symm) (fun h' ↦ absurd (mem_univ i) h'),
      ite_eq_left rfl, sub_self]
  refine ⟨⟨he_li, fun x _ ↦ hM x ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, rfl⟩)⟩, ⟨hf_li, fun y _ ↦ hf_eq y ▸ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩, fun x₁ x₂ hx ↦ ?_,
    fun φ ↦ ⟨∑ i, φ (f i) • e i, ?_⟩⟩
  · rw [hM x₁, hM x₂]; exact sum_congr rfl fun i _ ↦ by rw [DFunLike.congr_fun hx (f i)]
  · ext y; conv_rhs => rw [hf_eq y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _

section EulerForms
variable {R : Type*} [CommRing R]

/-- Any coarsening of a strong composition has at most as many parts. -/
theorem length_le_of_coarsens {α β : List ℕ+} (h : Coarsens α β) : β.length ≤ α.length := by
  rcases h with ⟨S, rfl⟩; rw [length_coarsenComp]; exact Nat.sub_le _ _

/-- Coarsening preserves composition weight. -/
theorem compWeight_eq_of_coarsens {α β : List ℕ+} (h : Coarsens α β) :
    compWeight β = compWeight α := by rcases h with ⟨S, rfl⟩; exact compWeight_coarsenComp α S

/-- Factored signed-length expansion $R_\alpha = (-1)^{\ell(\alpha)} \sum_\beta
(-1)^{\ell(\beta)} H_\beta$ (matching Billera–Liu's $\mathfrak{h}_\alpha$). -/
theorem RBasis_eq_neg_one_pow_smul_sum_coarsenings (α : List ℕ+) : (RBasis α : NSym R) =
    (-1 : R) ^ α.length • ∑ β ∈ coarsenings α, (-1 : R) ^ β.length • HBasis β := by
  rw [RBasis_eq_sum_coarsenings, smul_sum]; refine sum_congr rfl fun β hβ ↦ ?_
  rw [smul_smul]; congr 1; symm
  conv_lhs => rw [← Nat.sub_add_cancel (length_le_of_coarsens (mem_coarsenings_iff.mp hβ))]
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

variable (R) in /-- The $n$-th noncommutative Euler form $\chi_n = \sum_{r+s=n} (-1)^r H_r H_s$. -/
noncomputable def ncEulerForm (n : ℕ) : NSym R :=
  ∑ p ∈ Finset.antidiagonal n, (-1 : R) ^ p.1 • (HGen (p.1 : ℤ) * HGen (p.2 : ℤ))

variable (R) in theorem ncEulerForm_def (n : ℕ) : ncEulerForm R n =
    ∑ p ∈ Finset.antidiagonal n, (-1 : R) ^ p.1 • (HGen (p.1 : ℤ) * HGen (p.2 : ℤ)) := rfl

variable (R) in @[simp] theorem ncEulerForm_zero : ncEulerForm R 0 = 1 := by simp [ncEulerForm_def]

variable (R) in @[simp] theorem ncEulerForm_one : ncEulerForm R 1 = 0 := by
  rw [ncEulerForm_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one]; simp

variable (R) in /-- Explicit weight-$2$ Euler form: $\chi_2 = 2 H_{[2]} - H_{[1, 1]}$. -/
theorem ncEulerForm_two : ncEulerForm R 2 = (2 : R) • HBasis [(2 : ℕ+)] - HBasis [(1 : ℕ+), 1] := by
  rw [ncEulerForm_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : (HGen (1 : ℤ) : NSym R) = HBasis [(1 : ℕ+)] := HGen_pnat 1
  have h2 : (HGen (2 : ℤ) : NSym R) = HBasis [(2 : ℕ+)] := HGen_pnat 2
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, HGen_zero,
    h1, h2, one_mul, mul_one, HBasis_mul, List.singleton_append, pow_zero, pow_one,
    show (-1 : R) ^ 2 = 1 by norm_num, one_smul, neg_one_smul, two_smul, sub_eq_add_neg]; abel

variable (R) in /-- Explicit weight-$3$ Euler form: $\chi_3 = H_{[2, 1]} - H_{[1, 2]}$. -/
theorem ncEulerForm_three : ncEulerForm R 3 = HBasis [(2 : ℕ+), 1] - HBasis [(1 : ℕ+), 2] := by
  rw [ncEulerForm_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : (HGen (1 : ℤ) : NSym R) = HBasis [(1 : ℕ+)] := HGen_pnat 1
  have h2 : (HGen (2 : ℤ) : NSym R) = HBasis [(2 : ℕ+)] := HGen_pnat 2
  have h3 : (HGen (3 : ℤ) : NSym R) = HBasis [(3 : ℕ+)] := HGen_pnat 3
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, HGen_zero,
    h1, h2, h3, one_mul, mul_one, HBasis_mul, List.singleton_append, pow_zero, pow_one,
    show (-1 : R) ^ 2 = 1 by norm_num, show (-1 : R) ^ 3 = -1 by norm_num, one_smul,
    neg_one_smul]; abel

/-- Weight-homogeneity of `NSym.ncEulerForm`: every term of $\chi_n$ has composition weight $n$. -/
theorem coeffH_ncEulerForm_eq_zero_of_weight_ne {n : ℕ} {α : List ℕ+} (hne : compWeight α ≠ n) :
    coeffH α (ncEulerForm R n) = 0 := by
  rw [ncEulerForm_def, map_sum]; refine sum_eq_zero fun p hp ↦ ?_
  have hp_sum := mem_antidiagonal.mp hp
  have hpair : HGen (p.1 : ℤ) * HGen (p.2 : ℤ) = (HList [p.1, p.2] : NSym R) := by simp [HList_def]
  have hnn : ∀ m ∈ ([(p.1 : ℤ), (p.2 : ℤ)] : List ℤ), 0 ≤ m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> positivity
  rw [map_smul, hpair, HList_eq_HBasis_flattenIntList hnn, coeffH_HBasis, ite_eq_right, smul_zero]
  rintro rfl; have hw := compWeight_flattenIntList hnn
  simp only [List.sum_cons, List.sum_nil, add_zero, ← Nat.cast_add, hp_sum] at hw
  exact hne (Nat.cast_inj.mp hw)

private lemma lift_HGen_nat {B : Type*} [Semiring B] [Algebra R B] (a : ℕ → B) (ha0 : a 0 = 1) :
    ∀ m : ℕ, lift (R := R) (fun k : ℕ+ ↦ a k.val) (HGen (m : ℤ)) = a m
  | 0 => by simp [ha0]
  | k + 1 => by simpa using lift_HGen_pnat (R := R) (fun j : ℕ+ ↦ a j.val) ⟨k + 1, Nat.succ_pos k⟩

private lemma lift_ncEulerForm_of_seq {B : Type*} [Ring B] [Algebra R B] (a : ℕ → B)
    (ha0 : a 0 = 1) (n : ℕ) : lift (R := R) (fun k : ℕ+ ↦ a k.val) (ncEulerForm R n) =
      ∑ p ∈ Finset.antidiagonal n, (-1 : R) ^ p.1 • (a p.1 * a p.2) := by
  rw [ncEulerForm_def, map_sum]
  exact sum_congr rfl fun p _ ↦ by rw [map_smul, map_mul, lift_HGen_nat a ha0, lift_HGen_nat a ha0]

end EulerForms

section EulerianAlgebra
variable {R : Type*} [CommRing R]

variable (R) in /-- Defining relation for Billera–Liu's Eulerian algebra ($\chi_{2(m+1)} = 0$). -/
inductive EulerianRel : NSym R → NSym R → Prop
  | even (m : ℕ) : EulerianRel (ncEulerForm R (2 * (m + 1))) 0

variable (R) in /-- Billera and Liu's Eulerian flag algebra `RingQuot (EulerianRel R)`. -/
abbrev EulerianAlg := RingQuot (EulerianRel R)

variable (R) in /-- Canonical surjective $R$-algebra quotient map $\pi_{\mathcal{E}}$. -/
noncomputable def mkEulerianAlgHom : NSym R →ₐ[R] EulerianAlg R :=
  RingQuot.mkAlgHom R (EulerianRel R)

variable (R) in theorem mkEulerianAlgHom_def :
    mkEulerianAlgHom R = RingQuot.mkAlgHom R (EulerianRel R) := rfl

variable (R) in /-- Surjectivity of `NSym.mkEulerianAlgHom`. -/
theorem mkEulerianAlgHom_surjective : Function.Surjective (mkEulerianAlgHom R) :=
  RingQuot.mkAlgHom_surjective R (EulerianRel R)

@[simp] theorem mkEulerianAlgHom_ncEulerForm_even (m : ℕ) :
    mkEulerianAlgHom R (ncEulerForm R (2 * (m + 1))) = 0 := by
  rw [mkEulerianAlgHom_def]; simpa using RingQuot.mkAlgHom_rel R (EulerianRel.even (R := R) m)

/-- Universal property of `EulerianAlg R` into any associative unital $R$-algebra `B`. -/
noncomputable def liftEulerianAlgHom {B : Type*} [Ring B] [Algebra R B] (φ : NSym R →ₐ[R] B)
    (hφ : ∀ m : ℕ, φ (ncEulerForm R (2 * (m + 1))) = 0) : EulerianAlg R →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨φ, by rintro _ _ ⟨m⟩; rw [hφ m, map_zero]⟩

@[simp] theorem liftEulerianAlgHom_mkEulerianAlgHom_apply {B : Type*} [Ring B] [Algebra R B]
    (φ : NSym R →ₐ[R] B) (hφ : ∀ m : ℕ, φ (ncEulerForm R (2 * (m + 1))) = 0) (f : NSym R) :
    liftEulerianAlgHom φ hφ (mkEulerianAlgHom R f) = φ f :=
  RingQuot.liftAlgHom_mkAlgHom_apply R φ _ f

@[simp] theorem liftEulerianAlgHom_comp_mkEulerianAlgHom {B : Type*} [Ring B] [Algebra R B]
    (φ : NSym R →ₐ[R] B) (hφ : ∀ m : ℕ, φ (ncEulerForm R (2 * (m + 1))) = 0) :
    (liftEulerianAlgHom φ hφ).comp (mkEulerianAlgHom R) = φ := by ext f; simp

/-- Uniqueness of `NSym.liftEulerianAlgHom`. -/
theorem liftEulerianAlgHom_unique {B : Type*} [Ring B] [Algebra R B] (φ : NSym R →ₐ[R] B)
    (hφ : ∀ m : ℕ, φ (ncEulerForm R (2 * (m + 1))) = 0) (ψ : EulerianAlg R →ₐ[R] B)
    (hψ : ψ.comp (mkEulerianAlgHom R) = φ) : ψ = liftEulerianAlgHom φ hφ :=
  RingQuot.liftAlgHom_unique R φ _ ψ hψ

variable (R) in /-- The $n$-th generator $y_n = \pi_{\mathcal{E}}(H_n)$ of `EulerianAlg R`. -/
noncomputable def eulerianGen (n : ℕ) : EulerianAlg R := mkEulerianAlgHom R (HGen (n : ℤ))

variable (R) in theorem eulerianGen_def (n : ℕ) :
    eulerianGen R n = mkEulerianAlgHom R (HGen (n : ℤ)) := rfl

variable (R) in @[simp] theorem eulerianGen_zero : eulerianGen R 0 = 1 := by simp [eulerianGen_def]

variable (R) in /-- Flag-$f$ element $y_\alpha = \pi_{\mathcal{E}}(H_\alpha)$ in `EulerianAlg R`. -/
noncomputable def eulerianFlagF (α : List ℕ+) : EulerianAlg R := mkEulerianAlgHom R (HBasis α)

variable (R) in theorem eulerianFlagF_def (α : List ℕ+) :
    eulerianFlagF R α = mkEulerianAlgHom R (HBasis α) := rfl

variable (R) in @[simp] theorem eulerianFlagF_nil : eulerianFlagF R [] = 1 := by
  simp [eulerianFlagF_def]

@[simp] theorem eulerianFlagF_mul (α β : List ℕ+) :
    eulerianFlagF R α * eulerianFlagF R β = eulerianFlagF R (α ++ β) := by
  rw [eulerianFlagF_def, eulerianFlagF_def, ← map_mul, HBasis_mul, eulerianFlagF_def]

theorem eulerianGen_pnat (a : ℕ+) : eulerianGen R a.val = eulerianFlagF R [a] := by
  rw [eulerianGen_def, HGen_pnat, eulerianFlagF_def]

/-- Multiplicative expansion $y_\alpha = y_{\alpha_1} \cdots y_{\alpha_r}$ in `EulerianAlg R`. -/
theorem eulerianFlagF_eq_prod_eulerianGen : ∀ α : List ℕ+,
    eulerianFlagF R α = (α.map fun a ↦ eulerianGen R a.val).prod
  | [] => by simp
  | a :: α => by rw [List.map_cons, List.prod_cons, eulerianGen_pnat,
      ← eulerianFlagF_eq_prod_eulerianGen α, eulerianFlagF_mul, List.singleton_append]

/-- Two $R$-algebra homomorphisms out of `EulerianAlg R` agree iff they agree on `eulerianGen`. -/
theorem eulerianAlg_algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {ψ₁ ψ₂ : EulerianAlg R →ₐ[R] B}
    (h : ∀ a : ℕ+, ψ₁ (eulerianGen R a.val) = ψ₂ (eulerianGen R a.val)) : ψ₁ = ψ₂ := by
  apply RingQuot.ringQuot_ext'; apply algHom_ext; intro a
  simpa only [AlgHom.comp_apply, ← mkEulerianAlgHom_def, ← eulerianFlagF_def,
    ← eulerianGen_pnat] using h a

variable (R) in /-- The flag-$h$ element $\mathfrak{h}_\alpha = \pi_{\mathcal{E}}(R_\alpha)$. -/
noncomputable def eulerianFlagH (α : List ℕ+) : EulerianAlg R := mkEulerianAlgHom R (RBasis α)

variable (R) in theorem eulerianFlagH_def (α : List ℕ+) :
    eulerianFlagH R α = mkEulerianAlgHom R (RBasis α) := rfl

variable (R) in @[simp] theorem eulerianFlagH_nil : eulerianFlagH R [] = 1 := by
  simp [eulerianFlagH_def]

@[simp] theorem eulerianFlagH_singleton (a : ℕ+) :
    eulerianFlagH R [a] = eulerianFlagF R [a] := by simp [eulerianFlagH_def, eulerianFlagF_def]

/-- Coarsening expansion of $\mathfrak{h}_\alpha$ in the flag-$f$ family `eulerianFlagF`. -/
theorem eulerianFlagH_eq_sum_coarsenings (α : List ℕ+) : eulerianFlagH R α =
    ∑ β ∈ coarsenings α, (-1 : R) ^ (α.length - β.length) • eulerianFlagF R β := by
  rw [eulerianFlagH_def, RBasis_eq_sum_coarsenings, map_sum]
  exact sum_congr rfl fun β _ ↦ by rw [map_smul, eulerianFlagF_def]

/-- Factored signed-length expansion $\mathfrak{h}_\alpha = (-1)^{\ell(\alpha)} \sum_\beta
(-1)^{\ell(\beta)} y_\beta$ in `EulerianAlg R`. -/
theorem eulerianFlagH_eq_neg_one_pow_smul_sum_coarsenings (α : List ℕ+) : eulerianFlagH R α =
    (-1 : R) ^ α.length • ∑ β ∈ coarsenings α, (-1 : R) ^ β.length • eulerianFlagF R β := by
  rw [eulerianFlagH_def, RBasis_eq_neg_one_pow_smul_sum_coarsenings, map_smul, map_sum]
  congr 1; exact sum_congr rfl fun β _ ↦ by rw [map_smul, eulerianFlagF_def]

/-- Inverse coarsening expansion $y_\alpha = \sum_\beta \mathfrak{h}_\beta$ in `EulerianAlg R`. -/
theorem eulerianFlagF_eq_sum_coarsenings_eulerianFlagH (α : List ℕ+) :
    eulerianFlagF R α = ∑ β ∈ coarsenings α, eulerianFlagH R β := by
  rw [eulerianFlagF_def, HBasis_eq_sum_coarsenings_RBasis, map_sum]; rfl

/-- Multiplication rule $\mathfrak{h}_\alpha \mathfrak{h}_\beta = \mathfrak{h}_{\alpha \cdot \beta}
+ \mathfrak{h}_{\alpha \odot \beta}$ for nonempty compositions. -/
theorem eulerianFlagH_mul {α β : List ℕ+} (hα : α ≠ []) (hβ : β ≠ []) :
    eulerianFlagH R α * eulerianFlagH R β =
      eulerianFlagH R (α ++ β) + eulerianFlagH R (nearConcat α β) := by
  rw [eulerianFlagH_def, eulerianFlagH_def, ← map_mul, RBasis_mul hα hβ, map_add,
    eulerianFlagH_def, eulerianFlagH_def]

theorem mkEulerianAlgHom_ncEulerForm_eq_sum (n : ℕ) : mkEulerianAlgHom R (ncEulerForm R n) =
    ∑ p ∈ Finset.antidiagonal n, (-1 : R) ^ p.1 • (eulerianGen R p.1 * eulerianGen R p.2) := by
  rw [ncEulerForm_def, map_sum]
  exact sum_congr rfl fun p _ ↦ by rw [map_smul, map_mul, eulerianGen_def, eulerianGen_def]

/-- Positive even Euler relations among `eulerianGen R` over every commutative ring `R`. -/
theorem sum_antidiagonal_eulerianGen_even (m : ℕ) : ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
    (-1 : R) ^ p.1 • (eulerianGen R p.1 * eulerianGen R p.2) = 0 := by
  rw [← mkEulerianAlgHom_ncEulerForm_eq_sum, mkEulerianAlgHom_ncEulerForm_even]

end EulerianAlgebra

section CommutativeSpecialization
variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- In any commutative $R$-algebra $A$ over an arbitrary commutative ring $R$, all odd Euler forms
$\sum_{r + s = 2m + 1} (-1)^r a_r a_s$ vanish identically. -/
theorem sum_antidiagonal_odd_eq_zero_of_comm (a : ℕ → A) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal (2 * m + 1), (-1 : R) ^ p.1 • (a p.1 * a p.2) = 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; dsimp only
  rw [show (2 * m + 1).succ = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have hrev : ∑ x ∈ Finset.range (m + 1),
        (-1 : R) ^ (m + 1 + x) • (a (m + 1 + x) * a (2 * m + 1 - (m + 1 + x))) =
      ∑ r ∈ Finset.range (m + 1), (-1 : R) ^ (2 * m + 1 - r) • (a (2 * m + 1 - r) * a r) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine sum_congr rfl fun r hr ↦ ?_; have := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [show m + 1 + (m + 1 - 1 - r) = 2 * m + 1 - r by omega,
      show 2 * m + 1 - (2 * m + 1 - r) = r by omega]
  rw [hrev, ← Finset.sum_add_distrib]; refine sum_eq_zero fun r hr ↦ ?_
  have := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [show (-1 : R) ^ (2 * m + 1 - r) = -((-1 : R) ^ r) by
    rw [show 2 * m + 1 - r = 2 * (m - r) + 1 + r by omega, pow_add, pow_add, pow_mul]; norm_num,
    mul_comm (a (2 * m + 1 - r)) (a r), neg_smul, add_neg_cancel]

/-- Universal commutative specialization of `EulerianAlg R` over every commutative ring $R$. -/
noncomputable def liftEulerianComm (a : ℕ → A) (ha0 : a 0 = 1)
    (heven : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (-1 : R) ^ p.1 • (a p.1 * a p.2) = 0) : EulerianAlg R →ₐ[R] A :=
  liftEulerianAlgHom (lift (R := R) fun k : ℕ+ ↦ a k.val) fun m ↦ by
    rw [lift_ncEulerForm_of_seq a ha0, heven m]

@[simp] theorem liftEulerianComm_eulerianGen (a : ℕ → A) (ha0 : a 0 = 1)
    (heven : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (-1 : R) ^ p.1 • (a p.1 * a p.2) = 0) (n : ℕ) :
    liftEulerianComm a ha0 heven (eulerianGen R n) = a n := by
  rw [eulerianGen_def, liftEulerianComm, liftEulerianAlgHom_mkEulerianAlgHom_apply,
    lift_HGen_nat a ha0]

@[simp] theorem liftEulerianComm_eulerianFlagF (a : ℕ → A) (ha0 : a 0 = 1)
    (heven : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (-1 : R) ^ p.1 • (a p.1 * a p.2) = 0) (α : List ℕ+) :
    liftEulerianComm a ha0 heven (eulerianFlagF R α) = (α.map fun k : ℕ+ ↦ a k.val).prod := by
  rw [eulerianFlagF_def, liftEulerianComm, liftEulerianAlgHom_mkEulerianAlgHom_apply, lift_HBasis]

/-- Image of the Eulerian flag-$h$ element $\mathfrak{h}_\alpha$ under `NSym.liftEulerianComm`. -/
theorem liftEulerianComm_eulerianFlagH (a : ℕ → A) (ha0 : a 0 = 1)
    (heven : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (-1 : R) ^ p.1 • (a p.1 * a p.2) = 0) (α : List ℕ+) :
    liftEulerianComm a ha0 heven (eulerianFlagH R α) = (-1 : R) ^ α.length •
      ∑ β ∈ coarsenings α, (-1 : R) ^ β.length • (β.map fun k : ℕ+ ↦ a k.val).prod := by
  rw [eulerianFlagH_eq_neg_one_pow_smul_sum_coarsenings, map_smul, map_sum]
  congr 1; exact sum_congr rfl fun β _ ↦ by rw [map_smul, liftEulerianComm_eulerianFlagF]

/-- Uniqueness of `NSym.liftEulerianComm`. -/
theorem liftEulerianComm_unique (a : ℕ → A) (ha0 : a 0 = 1)
    (heven : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (-1 : R) ^ p.1 • (a p.1 * a p.2) = 0) {ψ : EulerianAlg R →ₐ[R] A}
    (hψ : ∀ k : ℕ+, ψ (eulerianGen R k.val) = a k.val) : ψ = liftEulerianComm a ha0 heven :=
  eulerianAlg_algHom_ext fun k ↦ by rw [hψ k, liftEulerianComm_eulerianGen]

end CommutativeSpecialization

section OddFreePresentation
variable {R : Type*} [CommRing R]

private lemma sum_antidiagonal_conv_assoc {B : Type*} [Ring B] [Algebra R B] (b : ℕ → B) (N : ℕ) :
    let c := fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, (-1 : R) ^ p.1 • (b p.1 * b p.2)
    ∑ p ∈ Finset.antidiagonal N, (-1 : R) ^ p.1 • (c p.1 * b p.2) =
      ∑ q ∈ Finset.antidiagonal N, b q.1 * c q.2 := by
  intro c
  have hL : ∑ p ∈ Finset.antidiagonal N, (-1 : R) ^ p.1 • (c p.1 * b p.2) =
      ∑ x ∈ (Finset.antidiagonal N).sigma (fun p ↦ Finset.antidiagonal p.1),
        (-1 : R) ^ (x.1.1 + x.2.1) • ((b x.2.1 * b x.2.2) * b x.1.2) := by
    rw [Finset.sum_sigma]; refine sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul, Finset.smul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [smul_mul_assoc, smul_smul, ← pow_add]
  have hR : ∑ q ∈ Finset.antidiagonal N, b q.1 * c q.2 =
      ∑ y ∈ (Finset.antidiagonal N).sigma (fun q ↦ Finset.antidiagonal q.2),
        (-1 : R) ^ y.2.1 • (b y.1.1 * (b y.2.1 * b y.2.2)) := by
    rw [Finset.sum_sigma]; refine sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_smul_comm _ _ _
  rw [hL, hR]; refine sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
  · intro ⟨⟨a, d⟩, ⟨r, s⟩⟩ hx; rcases mem_sigma.mp hx with ⟨had, hrs⟩
    have h1 : a + d = N := mem_antidiagonal.mp had; have h2 : r + s = a := mem_antidiagonal.mp hrs
    exact mem_sigma.mpr ⟨mem_antidiagonal.mpr (by dsimp only; omega), mem_antidiagonal.mpr rfl⟩
  · intro ⟨⟨a₁, d₁⟩, ⟨r₁, s₁⟩⟩ hx₁ ⟨⟨a₂, d₂⟩, ⟨r₂, s₂⟩⟩ hx₂ hEq
    have h1 : r₁ + s₁ = a₁ := mem_antidiagonal.mp (mem_sigma.mp hx₁).2
    have h2 : r₂ + s₂ = a₂ := mem_antidiagonal.mp (mem_sigma.mp hx₂).2
    injection hEq with hfst hsnd; dsimp only at hfst hsnd
    rcases Prod.mk.inj hfst with ⟨rfl, _⟩; rcases Prod.mk.inj hsnd with ⟨rfl, rfl⟩
    have ha : a₁ = a₂ := by omega
    subst ha; rfl
  · intro ⟨⟨r, e⟩, ⟨s, d⟩⟩ hy; rcases mem_sigma.mp hy with ⟨hre, hsd⟩
    have h1 : r + e = N := mem_antidiagonal.mp hre; have h2 : s + d = e := mem_antidiagonal.mp hsd
    exact ⟨⟨(r + s, d), (r, s)⟩,
      mem_sigma.mpr ⟨mem_antidiagonal.mpr (by dsimp only; omega), mem_antidiagonal.mpr rfl⟩,
      by simp [h2]⟩
  · intro ⟨⟨a, d⟩, ⟨r, s⟩⟩ hx; have hrs : r + s = a := mem_antidiagonal.mp (mem_sigma.mp hx).2
    dsimp only; rw [show (-1 : R) ^ (a + r) = (-1 : R) ^ s by
      rw [show a + r = 2 * r + s by omega, pow_add, pow_mul]; norm_num, mul_assoc]

/-- **Billera–Liu Proposition 3.2 (associative algebra form)**: in any associative unital
$R$-algebra $B$ with $2 \in R^\times$, if $b_0 = 1$ and all positive even Euler forms vanish, then
all positive Euler forms (even and odd) vanish in $B$. -/
theorem sum_antidiagonal_eq_zero_of_even_of_isUnit_two (h2 : IsUnit (2 : R)) {B : Type*} [Ring B]
    [Algebra R B] {b : ℕ → B} (hb0 : b 0 = 1)
    (heven : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (-1 : R) ^ p.1 • (b p.1 * b p.2) = 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.antidiagonal n, (-1 : R) ^ p.1 • (b p.1 * b p.2) = 0 := by
  let c : ℕ → B := fun k ↦ ∑ p ∈ Finset.antidiagonal k, (-1 : R) ^ p.1 • (b p.1 * b p.2)
  change c n = 0; have hc0 : c 0 = 1 := by simp [c, hb0]
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · cases k with | zero => omega | succ m => exact heven m
    · have hconv := sum_antidiagonal_conv_assoc (R := R) b (2 * k + 1)
      change ∑ p ∈ Finset.antidiagonal (2 * k + 1), (-1 : R) ^ p.1 • (c p.1 * b p.2) =
        ∑ q ∈ Finset.antidiagonal (2 * k + 1), b q.1 * c q.2 at hconv
      let p₀ : ℕ × ℕ := (0, 2 * k + 1); let p₁ : ℕ × ℕ := (2 * k + 1, 0)
      have hp₀ : p₀ ∈ Finset.antidiagonal (2 * k + 1) := mem_antidiagonal.mpr (by simp [p₀])
      have hp₁ : p₁ ∈ (Finset.antidiagonal (2 * k + 1)).erase p₀ :=
        mem_erase.mpr ⟨by simp [p₀, p₁], mem_antidiagonal.mpr (by simp [p₁])⟩
      have hL : ∑ p ∈ Finset.antidiagonal (2 * k + 1), (-1 : R) ^ p.1 • (c p.1 * b p.2) =
          b (2 * k + 1) - c (2 * k + 1) := by
        rw [← Finset.add_sum_erase _ _ hp₀, ← Finset.add_sum_erase _ _ hp₁,
          sum_eq_zero fun p hp ↦ by
            rcases mem_erase.mp hp with ⟨h1, hp'⟩; rcases mem_erase.mp hp' with ⟨h0, ha⟩
            have := mem_antidiagonal.mp ha
            rw [ih p.1 (by by_contra hc; exact h1 (Prod.ext (by dsimp [p₁]; omega)
              (by dsimp [p₁]; omega))) (by by_contra hc; exact h0 (Prod.ext (by dsimp [p₀]; omega)
              (by dsimp [p₀]; omega))), zero_mul, smul_zero]]
        simp only [p₀, p₁, add_zero, pow_zero, show (-1 : R) ^ (2 * k + 1) = -1 by
          rw [pow_add, pow_mul]; norm_num, hc0, hb0, one_mul, mul_one, one_smul, neg_one_smul,
          sub_eq_add_neg]
      have hR : ∑ q ∈ Finset.antidiagonal (2 * k + 1), b q.1 * c q.2 =
          b (2 * k + 1) + c (2 * k + 1) := by
        rw [← Finset.add_sum_erase _ _ hp₀, ← Finset.add_sum_erase _ _ hp₁,
          sum_eq_zero fun q hq ↦ by
            rcases mem_erase.mp hq with ⟨h1, hq'⟩; rcases mem_erase.mp hq' with ⟨h0, ha⟩
            have := mem_antidiagonal.mp ha
            rw [ih q.2 (by by_contra hc; exact h0 (Prod.ext (by dsimp [p₀]; omega)
              (by dsimp [p₀]; omega))) (by by_contra hc; exact h1 (Prod.ext (by dsimp [p₁]; omega)
              (by dsimp [p₁]; omega))), mul_zero]]
        simp only [p₀, p₁, add_zero, hc0, hb0, one_mul, mul_one]; abel
      rw [hL, hR, sub_eq_add_neg] at hconv
      have htwo : (2 : R) • c (2 * k + 1) = 0 := by
        rw [two_smul]; nth_rw 1 [← add_left_cancel hconv]; exact neg_add_cancel _
      rw [← one_smul R (c (2 * k + 1)), ← h2.val_inv_mul, mul_smul, htwo, smul_zero]

/-- **Billera–Liu Proposition 3.2**: when $2 \in R^\times$, all positive noncommutative Euler forms
$\chi_n$ ($n \ge 1$) vanish in `EulerianAlg R`. -/
theorem mkEulerianAlgHom_ncEulerForm_eq_zero (h2 : IsUnit (2 : R)) {n : ℕ} (hn : 1 ≤ n) :
    mkEulerianAlgHom R (ncEulerForm R n) = 0 := by
  rw [mkEulerianAlgHom_ncEulerForm_eq_sum]
  exact sum_antidiagonal_eq_zero_of_even_of_isUnit_two h2 (eulerianGen_zero R)
    sum_antidiagonal_eulerianGen_even hn

private lemma sum_antidiagonal_even_split {B : Type*} [Ring B] [Algebra R B] {g : ℕ → B}
    (hg0 : g 0 = 1) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal (2 * (m + 1)), (-1 : R) ^ p.1 • (g p.1 * g p.2) =
      (2 : R) • g (2 * (m + 1)) +
        ∑ k ∈ Finset.range (2 * m + 1), (-1 : R) ^ (k + 1) • (g (k + 1) * g (2 * m + 1 - k)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; dsimp only
  rw [show (2 * (m + 1)).succ = (2 * m + 1 + 1) + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    show (-1 : R) ^ (2 * (m + 1)) = 1 by rw [pow_mul]; norm_num, hg0, one_mul, mul_one, one_smul]
  rw [sum_congr rfl fun k (_ : k ∈ range (2 * m + 1)) ↦ by
    rw [show 2 * (m + 1) - (k + 1) = 2 * m + 1 - k by omega], two_smul]; abel

/-- When $2 \in R^\times$, every generator `eulerianGen R n` lies in the $R$-subalgebra generated
by the odd generators `eulerianGen R (2 * k + 1)`. -/
theorem eulerianGen_mem_adjoin_odd (h2 : IsUnit (2 : R)) (n : ℕ) :
    eulerianGen R n ∈ Algebra.adjoin R (Set.range fun k : ℕ ↦ eulerianGen R (2 * k + 1)) := by
  let S := Algebra.adjoin R (Set.range fun k : ℕ ↦ eulerianGen R (2 * k + 1))
  change eulerianGen R n ∈ S; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp [S]
      | succ m =>
        have hrel := sum_antidiagonal_eulerianGen_even (R := R) m
        rw [sum_antidiagonal_even_split (eulerianGen_zero R) m] at hrel
        rw [← one_smul R (eulerianGen R (2 * (m + 1))), ← h2.val_inv_mul, mul_smul,
          eq_neg_of_add_eq_zero_left hrel, smul_neg]
        exact S.neg_mem (S.smul_mem (S.sum_mem fun r hr ↦ S.smul_mem
          (S.mul_mem (ih _ (by have := mem_range.mp hr; omega)) (ih _ (by omega))) _) _)
    · exact Algebra.subset_adjoin ⟨k, rfl⟩

/-- When $2 \in R^\times$, the odd generators generate all of `EulerianAlg R`. -/
theorem adjoin_eulerianGen_odd_eq_top (h2 : IsUnit (2 : R)) :
    Algebra.adjoin R (Set.range fun k : ℕ ↦ eulerianGen R (2 * k + 1)) = ⊤ := by
  rw [eq_top_iff]; intro x _; rcases mkEulerianAlgHom_surjective R x with ⟨f, rfl⟩
  rw [eq_sum_coeffH_smul_HBasis f, map_sum]; refine Subalgebra.sum_mem _ fun α _ ↦ ?_
  rw [map_smul, ← eulerianFlagF_def, eulerianFlagF_eq_prod_eulerianGen]
  refine Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun y hy ↦ ?_) _
  rcases List.mem_map.mp hy with ⟨a, _, rfl⟩; exact eulerianGen_mem_adjoin_odd h2 a.val

private noncomputable def oddFreeSeq (h2 : IsUnit (2 : R)) : ℕ → MonoidAlgebra R (FreeMonoid ℕ)
  | 0 => 1
  | n + 1 =>
    if Odd (n + 1) then MonoidAlgebra.single (FreeMonoid.of (n / 2)) 1
    else -(↑h2.unit⁻¹ : R) • ∑ k ∈ (Finset.range n).attach,
      (-1 : R) ^ (k.val + 1) • (oddFreeSeq h2 (k.val + 1) * oddFreeSeq h2 (n - k.val))
termination_by m => m
decreasing_by
  · exact Nat.succ_lt_succ (mem_range.mp k.property)
  · have := mem_range.mp k.property; omega

private lemma oddFreeSeq_zero (h2 : IsUnit (2 : R)) : oddFreeSeq h2 0 = 1 := by rw [oddFreeSeq]

private lemma oddFreeSeq_odd (h2 : IsUnit (2 : R)) (k : ℕ) :
    oddFreeSeq h2 (2 * k + 1) = MonoidAlgebra.single (FreeMonoid.of k) 1 := by
  rw [oddFreeSeq, ite_eq_left ⟨k, rfl⟩, show 2 * k / 2 = k by omega]

private lemma oddFreeSeq_even (h2 : IsUnit (2 : R)) (m : ℕ) : oddFreeSeq h2 (2 * (m + 1)) =
    -(↑h2.unit⁻¹ : R) • ∑ k ∈ Finset.range (2 * m + 1),
      (-1 : R) ^ (k + 1) • (oddFreeSeq h2 (k + 1) * oddFreeSeq h2 (2 * m + 1 - k)) := by
  have hn : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hnot : ¬ Odd ((2 * m + 1) + 1) := by rw [← hn, Nat.not_odd_iff_even]; exact ⟨m + 1, by ring⟩
  conv_lhs => rw [hn, oddFreeSeq]
  rw [ite_eq_right hnot]; congr 1
  exact Finset.sum_attach (Finset.range (2 * m + 1))
    (fun k ↦ (-1 : R) ^ (k + 1) • (oddFreeSeq h2 (k + 1) * oddFreeSeq h2 (2 * m + 1 - k)))

private lemma oddFreeSeq_even_rel (h2 : IsUnit (2 : R)) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (-1 : R) ^ p.1 • (oddFreeSeq h2 p.1 * oddFreeSeq h2 p.2) = 0 := by
  rw [sum_antidiagonal_even_split (oddFreeSeq_zero h2) m, oddFreeSeq_even h2 m,
    neg_smul, smul_neg, ← mul_smul, h2.mul_val_inv, one_smul, neg_add_cancel]

/-- **Free odd-generator presentation of `EulerianAlg R`** (Billera–Liu): when $2 \in R^\times$,
sending generator `k : ℕ` to `eulerianGen R (2 * k + 1)` defines an $R$-algebra isomorphism. -/
@[no_expose] noncomputable def eulerianOddFreeEquiv (h2 : IsUnit (2 : R)) :
    MonoidAlgebra R (FreeMonoid ℕ) ≃ₐ[R] EulerianAlg R := by
  let fwd : MonoidAlgebra R (FreeMonoid ℕ) →ₐ[R] EulerianAlg R :=
    MonoidAlgebra.lift R (EulerianAlg R) (FreeMonoid ℕ)
      (FreeMonoid.lift fun k : ℕ ↦ eulerianGen R (2 * k + 1))
  let inv : EulerianAlg R →ₐ[R] MonoidAlgebra R (FreeMonoid ℕ) :=
    liftEulerianAlgHom (lift (R := R) fun a : ℕ+ ↦ oddFreeSeq h2 a.val) fun m ↦ by
      rw [lift_ncEulerForm_of_seq (oddFreeSeq h2) (oddFreeSeq_zero h2), oddFreeSeq_even_rel h2 m]
  have hinv_gen (n : ℕ) : inv (eulerianGen R n) = oddFreeSeq h2 n := by
    rw [eulerianGen_def, liftEulerianAlgHom_mkEulerianAlgHom_apply,
      lift_HGen_nat (oddFreeSeq h2) (oddFreeSeq_zero h2)]
  have hfwd_seq : ∀ n : ℕ, fwd (oddFreeSeq h2 n) = eulerianGen R n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · cases k with
        | zero => rw [oddFreeSeq_zero, map_one, eulerianGen_zero]
        | succ m =>
          rw [oddFreeSeq_even h2 m, neg_smul, map_neg, map_smul, map_sum,
            sum_congr rfl fun r hr ↦ by
              rw [map_smul, map_mul, ih _ (by have := mem_range.mp hr; omega), ih _ (by omega)]]
          have hrel := sum_antidiagonal_eulerianGen_even (R := R) m
          rw [sum_antidiagonal_even_split (eulerianGen_zero R) m] at hrel
          rw [eq_neg_of_add_eq_zero_right hrel, smul_neg, neg_neg, ← mul_smul,
            mul_comm, h2.mul_val_inv, one_smul]
      · rw [oddFreeSeq_odd, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of]
  refine AlgEquiv.ofAlgHom fwd inv
    (eulerianAlg_algHom_ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, hinv_gen, hfwd_seq])
    (MonoidAlgebra.algHom_ext (fun w ↦ ?_) (by ext))
  induction w using FreeMonoid.inductionOn' with
  | one => change inv (fwd (1 : MonoidAlgebra R (FreeMonoid ℕ))) = 1; simp
  | of_mul k w ih =>
    rw [show (MonoidAlgebra.single (FreeMonoid.of k * w) (1 : R) :
          MonoidAlgebra R (FreeMonoid ℕ)) =
          MonoidAlgebra.single (FreeMonoid.of k) 1 * MonoidAlgebra.single w 1 by
        rw [MonoidAlgebra.single_mul_single, one_mul], AlgHom.comp_apply, map_mul, map_mul,
      show inv (fwd (MonoidAlgebra.single (FreeMonoid.of k) 1)) =
          MonoidAlgebra.single (FreeMonoid.of k) 1 by
        rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of, hinv_gen, oddFreeSeq_odd]]
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using
      congrArg (MonoidAlgebra.single (FreeMonoid.of k) 1 * ·) ih

@[simp] theorem eulerianOddFreeEquiv_single_of (h2 : IsUnit (2 : R)) (k : ℕ) :
    eulerianOddFreeEquiv h2 (MonoidAlgebra.single (FreeMonoid.of k) 1) =
      eulerianGen R (2 * k + 1) := by
  change MonoidAlgebra.lift R (EulerianAlg R) (FreeMonoid ℕ)
    (FreeMonoid.lift fun j : ℕ ↦ eulerianGen R (2 * j + 1)) _ = _
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of]

@[simp] theorem eulerianOddFreeEquiv_single_ofList (h2 : IsUnit (2 : R)) (w : List ℕ) :
    eulerianOddFreeEquiv h2 (MonoidAlgebra.single (FreeMonoid.ofList w) 1) =
      (w.map fun k ↦ eulerianGen R (2 * k + 1)).prod := by
  change MonoidAlgebra.lift R (EulerianAlg R) (FreeMonoid ℕ)
    (FreeMonoid.lift fun j : ℕ ↦ eulerianGen R (2 * j + 1)) _ = _
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_ofList]

@[simp] theorem eulerianOddFreeEquiv_symm_eulerianGen_odd (h2 : IsUnit (2 : R)) (k : ℕ) :
    (eulerianOddFreeEquiv h2).symm (eulerianGen R (2 * k + 1)) =
      MonoidAlgebra.single (FreeMonoid.of k) 1 :=
  (eulerianOddFreeEquiv h2).injective (by simp)

private lemma eulerianOddFreeEquiv_symm_eulerianGen (h2 : IsUnit (2 : R)) (n : ℕ) :
    (eulerianOddFreeEquiv h2).symm (eulerianGen R n) = oddFreeSeq h2 n := by
  unfold eulerianOddFreeEquiv
  simp only [AlgEquiv.ofAlgHom_symm_apply, eulerianGen_def,
    liftEulerianAlgHom_mkEulerianAlgHom_apply, lift_HGen_nat (oddFreeSeq h2) (oddFreeSeq_zero h2)]

end OddFreePresentation

section WeightDualityAndPeak
variable {R : Type*} [CommRing R]

variable (R) in /-- The weight-$n$ homogeneous $R$-submodule of `NSym R`. -/
noncomputable def weightSubmodule (n : ℕ) : Submodule R (NSym R) where
  carrier := {f : NSym R | ∀ α : List ℕ+, compWeight α ≠ n → coeffH α f = 0}
  add_mem' hf hg α hne := by rw [map_add, hf α hne, hg α hne, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' _ _ hf α hne := by rw [map_smul, hf α hne, smul_zero]

@[simp] theorem mem_weightSubmodule_iff {n : ℕ} {f : NSym R} :
    f ∈ weightSubmodule R n ↔ ∀ α : List ℕ+, compWeight α ≠ n → coeffH α f = 0 := Iff.rfl

theorem HBasis_mem_weightSubmodule {n : ℕ} {α : List ℕ+} (h : compWeight α = n) :
    (HBasis α : NSym R) ∈ weightSubmodule R n := fun _ hne ↦ by
  rw [coeffH_HBasis, ite_eq_right]; rintro rfl; exact hne h

theorem RBasis_mem_weightSubmodule {n : ℕ} {α : List ℕ+} (h : compWeight α = n) :
    (RBasis α : NSym R) ∈ weightSubmodule R n := by
  rw [RBasis_eq_sum_coarsenings]
  exact Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _
    (HBasis_mem_weightSubmodule ((compWeight_eq_of_coarsens (mem_coarsenings_iff.mp hβ)).trans h))

theorem ncEulerForm_mem_weightSubmodule (n : ℕ) : ncEulerForm R n ∈ weightSubmodule R n :=
  fun _ hne ↦ coeffH_ncEulerForm_eq_zero_of_weight_ne hne

theorem eq_sum_compsOfWeight_coeffH_smul_HBasis {n : ℕ} {f : NSym R}
    (hf : f ∈ weightSubmodule R n) : f = ∑ α ∈ compsOfWeight n, coeffH α f • HBasis α := by
  apply ext_coeffH; intro β; rw [map_sum]
  simp only [map_smul, smul_eq_mul, coeffH_HBasis, mul_ite, mul_one, mul_zero]
  by_cases hw : compWeight β = n
  · rw [sum_eq_single β (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd (mem_compsOfWeight_iff.mpr hw) h), ite_eq_left rfl]
  · rw [hf β hw]; symm; refine sum_eq_zero fun α hα ↦ ?_
    split_ifs with hEq; · subst hEq; exact absurd (mem_compsOfWeight_iff.mp hα) hw
    · rfl

variable (R) in /-- Linear projection `NSym R →ₗ[R] weightSubmodule R n` onto weight $n$. -/
noncomputable def weightProj (n : ℕ) : NSym R →ₗ[R] weightSubmodule R n :=
  (basisH R).constr R fun α ↦
    if h : compWeight α = n then ⟨HBasis α, HBasis_mem_weightSubmodule h⟩ else 0

@[simp] theorem weightProj_HBasis (n : ℕ) (α : List ℕ+) :
    (weightProj R n (HBasis α)).val = if compWeight α = n then HBasis α else 0 := by
  rw [← basisH_apply (R := R) α, weightProj, Module.Basis.constr_basis, basisH_apply]
  split_ifs <;> rfl

/-- On elements of `weightSubmodule R n`, `weightProj R n` acts as the identity. -/
theorem weightProj_of_mem {n : ℕ} {f : NSym R} (hf : f ∈ weightSubmodule R n) :
    (weightProj R n f).val = f := by
  conv_lhs => rw [eq_sum_compsOfWeight_coeffH_smul_HBasis hf]
  rw [map_sum, Submodule.coe_sum]; conv_rhs => rw [eq_sum_compsOfWeight_coeffH_smul_HBasis hf]
  exact sum_congr rfl fun α hα ↦ by
    rw [map_smul, Submodule.coe_smul, weightProj_HBasis, ite_eq_left (mem_compsOfWeight_iff.mp hα)]

variable (R) in /-- The weight-$n$ homogeneous $R$-submodule of `QSym R`. -/
noncomputable def qsymWeightSubmodule (n : ℕ) : Submodule R (QSym R) where
  carrier := {g : QSym R | ∀ α : List ℕ+, compWeight α ≠ n → coeffM α g = 0}
  add_mem' hf hg α hne := by rw [map_add, hf α hne, hg α hne, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' _ _ hf α hne := by rw [map_smul, hf α hne, smul_zero]

@[simp] theorem mem_qsymWeightSubmodule_iff {n : ℕ} {g : QSym R} :
    g ∈ qsymWeightSubmodule R n ↔ ∀ α : List ℕ+, compWeight α ≠ n → coeffM α g = 0 := Iff.rfl

theorem monomialQSym_mem_qsymWeightSubmodule {n : ℕ} {α : List ℕ+} (h : compWeight α = n) :
    (monomialQSym α : QSym R) ∈ qsymWeightSubmodule R n := fun _ hne ↦ by
  rw [coeffM_monomialQSym, ite_eq_right]; rintro rfl; exact hne h

theorem eq_sum_compsOfWeight_coeffM_smul_monomialQSym {n : ℕ} {g : QSym R}
    (hg : g ∈ qsymWeightSubmodule R n) :
    g = ∑ α ∈ compsOfWeight n, coeffM α g • monomialQSym α := by
  apply ext_coeffM; intro β; rw [map_sum]
  simp only [map_smul, smul_eq_mul, coeffM_monomialQSym, mul_ite, mul_one, mul_zero]
  by_cases hw : compWeight β = n
  · rw [sum_eq_single β (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd (mem_compsOfWeight_iff.mpr hw) h), ite_eq_left rfl]
  · rw [hg β hw]; symm; refine sum_eq_zero fun α hα ↦ ?_
    split_ifs with hEq; · subst hEq; exact absurd (mem_compsOfWeight_iff.mp hα) hw
    · rfl

/-- Gessel's fundamental quasisymmetric function $F_\beta \in \mathrm{QSym}_{|\beta|}(R)$. -/
noncomputable def fundamentalQSym (β : List ℕ+) : QSym R := by
  classical exact ∑ γ ∈ (compsOfWeight (compWeight β)).filter (fun γ ↦ Coarsens γ β), monomialQSym γ

theorem fundamentalQSym_def (β : List ℕ+) [DecidablePred fun γ ↦ Coarsens γ β] :
    (fundamentalQSym β : QSym R) =
      ∑ γ ∈ (compsOfWeight (compWeight β)).filter (fun γ ↦ Coarsens γ β), monomialQSym γ := by
  rw [fundamentalQSym]; congr 1; ext γ; simp

@[simp] theorem coeffM_fundamentalQSym (α β : List ℕ+) [Decidable (Coarsens α β)] :
    coeffM α (fundamentalQSym β : QSym R) = if Coarsens α β then 1 else 0 := by
  rw [fundamentalQSym, map_sum]; simp only [coeffM_monomialQSym]
  by_cases hc : Coarsens α β
  · rw [ite_eq_left hc, sum_eq_single α (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd (by simp [mem_compsOfWeight_iff, (compWeight_eq_of_coarsens hc).symm, hc]) h),
      ite_eq_left rfl]
  · rw [ite_eq_right hc]; refine sum_eq_zero fun γ hγ ↦ ?_
    split_ifs with hEq; · subst hEq; simp [hc] at hγ
    · rfl

/-- **Ribbon–fundamental duality**: $\langle R_\alpha, F_\beta \rangle = \delta_{\alpha, \beta}$. -/
@[simp] theorem nsymQSymPairing_RBasis_fundamentalQSym (α β : List ℕ+) :
    nsymQSymPairing (RBasis α : NSym R) (fundamentalQSym β : QSym R) =
      if α = β then 1 else 0 := by
  classical
  have hlin : (nsymQSymPairing.flip (fundamentalQSym β : QSym R)) = (basisR R).coord β := by
    apply (basisH R).ext; intro γ
    simp only [LinearMap.flip_apply, basisH_apply, nsymQSymPairing_HBasis_apply,
      coeffM_fundamentalQSym]
    conv_rhs => rw [HBasis_eq_sum_coarsenings_RBasis, map_sum]
    by_cases hc : Coarsens γ β
    · rw [ite_eq_left hc, sum_eq_single β
        (fun δ _ hne ↦ by rw [← basisR_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hne)])
        (fun h ↦ absurd (mem_coarsenings_iff.mpr hc) h), ← basisR_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same]
    · rw [ite_eq_right hc]; symm; refine sum_eq_zero fun δ hδ ↦ ?_
      rw [← basisR_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right]; rintro rfl; exact hc (mem_coarsenings_iff.mp hδ)
  have hev := DFunLike.congr_fun hlin (RBasis α : NSym R)
  simp only [LinearMap.flip_apply, Module.Basis.coord_apply] at hev
  rw [hev, ← basisR_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The ribbon Schur basis $\{R_\alpha\}$ and Gessel's fundamental basis $\{F_\beta\}$ form a dual
pair. -/
theorem isDualQSymFamily_RBasis_fundamentalQSym :
    IsDualQSymFamily (RBasis (R := R)) (fundamentalQSym (R := R)) :=
  fun α β ↦ nsymQSymPairing_RBasis_fundamentalQSym α β

/-- Monomial-to-fundamental expansion of $M_\gamma$ in `QSym R`. -/
theorem monomialQSym_eq_sum_compsOfWeight_fundamentalQSym (γ : List ℕ+) :
    (monomialQSym γ : QSym R) =
      ∑ β ∈ compsOfWeight (compWeight γ), coeffH γ (RBasis (R := R) β) • fundamentalQSym β := by
  apply ext_pairing_right; intro f
  let rhs : QSym R :=
    ∑ β ∈ compsOfWeight (compWeight γ), coeffH γ (RBasis (R := R) β) • fundamentalQSym β
  have hlin : nsymQSymPairing.flip (monomialQSym γ : QSym R) = nsymQSymPairing.flip rhs := by
    apply (basisR R).ext; intro α; rw [LinearMap.flip_apply, LinearMap.flip_apply, basisR_apply]
    simp only [rhs, nsymQSymPairing_apply_monomialQSym, map_sum, map_smul, smul_eq_mul,
      nsymQSymPairing_RBasis_fundamentalQSym, mul_ite, mul_one, mul_zero]
    by_cases hw : compWeight α = compWeight γ
    · rw [sum_eq_single α (fun _ _ hne ↦ ite_eq_right (Ne.symm hne))
        (fun h ↦ absurd (mem_compsOfWeight_iff.mpr hw) h), ite_eq_left rfl]
    · rw [RBasis_mem_weightSubmodule (rfl : compWeight α = compWeight α) γ (Ne.symm hw)]; symm
      refine sum_eq_zero fun β hβ ↦ ?_
      split_ifs with hEq; · subst hEq; exact absurd (mem_compsOfWeight_iff.mp hβ) hw
      · rfl
  exact DFunLike.congr_fun hlin f

variable (R) in /-- Gessel's fundamental $R$-module basis $\{F_\alpha\}$ of `QSym R`. -/
noncomputable def basisFundamental : Module.Basis (List ℕ+) R (QSym R) :=
  Module.Basis.mk
    (linearIndependent_right_of_isDualQSymFamily isDualQSymFamily_RBasis_fundamentalQSym)
    (by rw [← span_monomialQSym (R := R), Submodule.span_le]; rintro _ ⟨γ, rfl⟩
        rw [SetLike.mem_coe, monomialQSym_eq_sum_compsOfWeight_fundamentalQSym]
        exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩))

@[simp] theorem basisFundamental_apply (α : List ℕ+) :
    basisFundamental R α = fundamentalQSym α := by rw [basisFundamental, Module.Basis.coe_mk]

variable (R) in /-- Weight-$n$ pairing map into `Module.Dual R (qsymWeightSubmodule R n)`. -/
noncomputable def nsymWeightPairing (n : ℕ) :
    weightSubmodule R n →ₗ[R] Module.Dual R (qsymWeightSubmodule R n) :=
  LinearMap.compl₂ (nsymQSymPairing.comp (weightSubmodule R n).subtype)
    (qsymWeightSubmodule R n).subtype

variable (R) in
/-- Canonical weight-$n$ linear duality between `weightSubmodule` and `qsymWeightSubmodule`. -/
@[no_expose] noncomputable def nsymWeightDualEquiv (n : ℕ) :
    weightSubmodule R n ≃ₗ[R] Module.Dual R (qsymWeightSubmodule R n) := by
  let bH (α : {γ : List ℕ+ // γ ∈ compsOfWeight n}) : weightSubmodule R n :=
    ⟨HBasis α.val, HBasis_mem_weightSubmodule (mem_compsOfWeight_iff.mp α.property)⟩
  let bM (α : {γ : List ℕ+ // γ ∈ compsOfWeight n}) : qsymWeightSubmodule R n :=
    ⟨monomialQSym α.val, monomialQSym_mem_qsymWeightSubmodule (mem_compsOfWeight_iff.mp α.property)⟩
  exact LinearEquiv.ofBijective (nsymWeightPairing R n)
    (finite_pair_duality (nsymWeightPairing R n) bH bM
      (fun α β ↦ by
        simp only [nsymWeightPairing, LinearMap.compl₂_apply, LinearMap.comp_apply,
          Submodule.coe_subtype, bH, bM, nsymQSymPairing_HBasis_apply, coeffM_monomialQSym]
        exact if_congr (eq_comm.trans Subtype.ext_iff.symm) rfl rfl)
      (fun f ↦ Subtype.ext <| by
        simp only [Submodule.coe_sum, Submodule.coe_smul, nsymWeightPairing, LinearMap.compl₂_apply,
          LinearMap.comp_apply, Submodule.coe_subtype, bH, bM, nsymQSymPairing_apply_monomialQSym]
        rw [← Finset.attach_eq_univ, Finset.sum_attach (compsOfWeight n)
          (fun γ ↦ coeffH γ f.val • (HBasis γ : NSym R))]
        exact eq_sum_compsOfWeight_coeffH_smul_HBasis f.property)
      (fun g hg ↦ Subtype.ext <| ext_coeffM fun α ↦ by
        rw [Submodule.coe_zero, map_zero]
        by_cases hw : compWeight α = n
        · simpa [nsymWeightPairing, bH, nsymQSymPairing_HBasis_apply] using
            hg ⟨α, mem_compsOfWeight_iff.mpr hw⟩
        · exact g.property α hw)).2.2

@[simp] theorem nsymWeightDualEquiv_apply (n : ℕ) (f : weightSubmodule R n)
    (g : qsymWeightSubmodule R n) : nsymWeightDualEquiv R n f g = nsymQSymPairing f.val g.val := by
  unfold nsymWeightDualEquiv; rfl

/-- Predicate for a strong composition whose parts are all odd positive integers. -/
def IsOddComp (α : List ℕ+) : Prop := ∀ a ∈ α, Odd (a : ℕ)

/-- Decidability of `NSym.IsOddComp`. -/
instance instDecidableIsOddComp (α : List ℕ+) : Decidable (IsOddComp α) :=
  List.decidableBAll (fun a : ℕ+ ↦ Odd (a : ℕ)) α

@[simp] theorem isOddComp_iff {α : List ℕ+} : IsOddComp α ↔ ∀ a ∈ α, Odd (a : ℕ) := Iff.rfl

/-- The finite set of odd strong compositions of weight $n$. -/
def oddCompsOfWeight (n : ℕ) : Finset (List ℕ+) := (compsOfWeight n).filter IsOddComp

@[simp] theorem mem_oddCompsOfWeight_iff {n : ℕ} {α : List ℕ+} :
    α ∈ oddCompsOfWeight n ↔ compWeight α = n ∧ IsOddComp α := by simp [oddCompsOfWeight]

@[simp] theorem card_oddCompsOfWeight_zero : (oddCompsOfWeight 0).card = 1 := by
  rw [show oddCompsOfWeight 0 = {[]} by
    ext α; simp only [mem_oddCompsOfWeight_iff, compWeight_eq_zero_iff, isOddComp_iff,
      mem_singleton, and_iff_left_iff_imp]; rintro rfl _ ⟨⟩]; rfl

private lemma compsOfWeight_one : compsOfWeight 1 = {[(1 : ℕ+)]} := by
  ext α; simp only [mem_compsOfWeight_iff, mem_singleton]
  refine ⟨fun hw ↦ ?_, fun h ↦ by subst h; simp⟩
  cases α with
  | nil => simp at hw
  | cons a β =>
    rw [compWeight_cons] at hw; have := a.pos
    have hβ : β = [] := compWeight_eq_zero_iff.mp (by omega); subst hβ
    rw [compWeight_nil, add_zero] at hw; exact congrArg (· :: []) (PNat.eq hw)

private lemma compsOfWeight_two : compsOfWeight 2 = {[(1 : ℕ+), 1], [(2 : ℕ+)]} := by
  ext α; simp only [mem_compsOfWeight_iff, mem_insert, mem_singleton]
  refine ⟨fun hw ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  cases α with
  | nil => simp at hw
  | cons a t =>
    rw [compWeight_cons] at hw; have := a.pos
    cases t with
    | nil => rw [compWeight_nil, add_zero] at hw; exact Or.inr (congrArg (· :: []) (PNat.eq hw))
    | cons b u =>
      rw [compWeight_cons] at hw; have := b.pos
      have hu : u = [] := compWeight_eq_zero_iff.mp (by omega); subst hu
      rw [compWeight_nil, add_zero] at hw
      have ha1 : a = 1 := PNat.eq (show (a : ℕ) = 1 by omega)
      have hb1 : b = 1 := PNat.eq (show (b : ℕ) = 1 by omega)
      subst ha1 hb1; exact Or.inl rfl

/-- Enumeration of odd compositions: for every $n \ge 1$, `#(oddCompsOfWeight n) = Nat.fib n`. -/
theorem card_oddCompsOfWeight_pos {n : ℕ} (hn : 1 ≤ n) :
    (oddCompsOfWeight n).card = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [show oddCompsOfWeight 1 = {[(1 : ℕ+)]} by
        ext α; simp only [oddCompsOfWeight, compsOfWeight_one, mem_filter, mem_singleton,
          and_iff_left_iff_imp]; rintro rfl a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact ⟨0, rfl⟩]; rfl
    | 2 =>
      rw [show oddCompsOfWeight 2 = {[(1 : ℕ+), 1]} by
        ext α; simp only [oddCompsOfWeight, compsOfWeight_two, mem_filter, mem_insert,
          mem_singleton]
        refine ⟨fun ⟨h, ho⟩ ↦ h.elim id fun h2 ↦ by
            subst h2; rcases ho 2 List.mem_cons_self with ⟨k, hk⟩
            change 2 = 2 * k + 1 at hk; omega,
          fun h ↦ by
            subst h; refine ⟨Or.inl rfl, fun x hx ↦ ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact ⟨0, rfl⟩⟩, card_singleton]; rfl
    | k + 3 =>
      let bump : List ℕ+ → List ℕ+ | [] => [] | a :: t => (a + 2) :: t
      let S₁ := (oddCompsOfWeight (k + 2)).image ((1 : ℕ+) :: ·)
      let S₂ := (oddCompsOfWeight (k + 1)).image bump
      have hU : oddCompsOfWeight (k + 3) = S₁ ∪ S₂ := by
        ext α; simp only [mem_oddCompsOfWeight_iff, mem_union, mem_image, S₁, S₂]
        refine ⟨fun ⟨hw, hodd⟩ ↦ ?_, ?_⟩
        · cases α with
          | nil => simp at hw
          | cons a t =>
            have ht : IsOddComp t := fun x hx ↦ hodd x (List.mem_cons_of_mem a hx)
            rw [compWeight_cons] at hw; by_cases ha1 : (a : ℕ) = 1
            · exact Or.inl ⟨t, ⟨by omega, ht⟩, by congr 1; exact PNat.eq ha1.symm⟩
            · rcases hodd a List.mem_cons_self with ⟨j, hj⟩
              refine Or.inr ⟨Nat.toPNat ((a : ℕ) - 2) (by have := a.pos; omega) :: t,
                ⟨by rw [compWeight_cons]; change (a : ℕ) - 2 + _ = _; omega, fun x hx ↦ ?_⟩, ?_⟩
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨j - 1, by change (a : ℕ) - 2 = _; omega⟩
                · exact ht x hx'
              · dsimp only [bump]; congr 1; exact PNat.eq (by change (a : ℕ) - 2 + 2 = a; omega)
        · rintro (⟨t, ⟨hw, ht⟩, rfl⟩ | ⟨β, ⟨hw, hβ⟩, rfl⟩)
          · refine ⟨by rw [compWeight_cons, hw, PNat.one_coe]; omega, fun x hx ↦ ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx' <;> [exact ⟨0, rfl⟩; exact ht x hx']
          · cases β with
            | nil => simp at hw
            | cons a t =>
              rw [compWeight_cons] at hw; dsimp only [bump]
              refine ⟨by rw [compWeight_cons]; change (a : ℕ) + 2 + _ = _; omega, fun x hx ↦ ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · rcases hβ a List.mem_cons_self with ⟨j, hj⟩
                exact ⟨j + 1, by change (a : ℕ) + 2 = _; omega⟩
              · exact hβ x (List.mem_cons_of_mem a hx')
      have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun α h1 h2 ↦ by
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨β, hβ, hEq⟩
        cases β with
        | nil => simp at hβ
        | cons a _ => have hv : (a : ℕ) + 2 = 1 := congrArg PNat.val (List.cons.inj hEq).1; omega
      have hc2 : S₂.card = (oddCompsOfWeight (k + 1)).card :=
        card_image_of_injOn fun α hα β hβ hEq ↦ by
          cases α with
          | nil => simp at hα
          | cons a t => cases β with
            | nil => simp at hβ
            | cons b _ =>
              rcases List.cons.inj hEq with ⟨hab, rfl⟩
              have hv : (a : ℕ) + 2 = (b : ℕ) + 2 := congrArg PNat.val hab
              exact congrArg (· :: t) (PNat.eq (by omega))
      rw [hU, card_union_of_disjoint hdisj,
        card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2, hc2,
        ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega),
        show k + 3 = (k + 1) + 2 from rfl, Nat.fib_add_two (n := k + 1), add_comm]

variable (R) in /-- The weight-$n$ homogeneous $R$-submodule of `EulerianAlg R`. -/
noncomputable def eulerianWeightSubmodule (n : ℕ) : Submodule R (EulerianAlg R) :=
  (weightSubmodule R n).map (mkEulerianAlgHom R).toLinearMap

theorem eulerianFlagF_mem_eulerianWeightSubmodule {n : ℕ} {α : List ℕ+} (h : compWeight α = n) :
    eulerianFlagF R α ∈ eulerianWeightSubmodule R n := ⟨HBasis α, HBasis_mem_weightSubmodule h, rfl⟩

theorem eulerianFlagH_mem_eulerianWeightSubmodule {n : ℕ} {α : List ℕ+} (h : compWeight α = n) :
    eulerianFlagH R α ∈ eulerianWeightSubmodule R n := ⟨RBasis α, RBasis_mem_weightSubmodule h, rfl⟩

variable (R) in
/-- Stembridge's weight-$n$ peak submodule $\Pi_n(R) \subseteq \mathrm{QSym}_n(R)$. -/
noncomputable def peakSubmodule (n : ℕ) : Submodule R (QSym R) where
  carrier := {g : QSym R | g ∈ qsymWeightSubmodule R n ∧
    ∀ f ∈ weightSubmodule R n, mkEulerianAlgHom R f = 0 → nsymQSymPairing f g = 0}
  add_mem' h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, fun f hf hk ↦ by
    rw [map_add, h₁.2 f hf hk, h₂.2 f hf hk, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ ↦ map_zero _⟩
  smul_mem' r _ hg := ⟨Submodule.smul_mem _ r hg.1, fun f hf hk ↦ by
    rw [map_smul, hg.2 f hf hk, smul_zero]⟩

@[simp] theorem mem_peakSubmodule_iff {n : ℕ} {g : QSym R} :
    g ∈ peakSubmodule R n ↔ g ∈ qsymWeightSubmodule R n ∧
      ∀ f ∈ weightSubmodule R n, mkEulerianAlgHom R f = 0 → nsymQSymPairing f g = 0 := Iff.rfl

/-- Inclusion $\Pi_n(R) \le \mathrm{QSym}_n(R)$. -/
theorem peakSubmodule_le_qsymWeightSubmodule (n : ℕ) :
    peakSubmodule R n ≤ qsymWeightSubmodule R n := fun _ hg ↦ hg.1

variable (R) in
/-- Canonical weight-$n$ Eulerian–peak pairing $A_{\mathcal{E}, n}(R) \times \Pi_n(R) \to R$. -/
@[no_expose] noncomputable def eulerianPeakPairing (n : ℕ) :
    eulerianWeightSubmodule R n →ₗ[R] peakSubmodule R n →ₗ[R] R where
  toFun x :=
    { toFun := fun g ↦ nsymQSymPairing (Classical.choose ((Submodule.mem_map).mp x.property)) g.val
      map_add' := fun g₁ g₂ ↦ map_add _ g₁.val g₂.val
      map_smul' := fun r g ↦ map_smul _ r g.val }
  map_add' x y := by
    ext g; have hx := Classical.choose_spec ((Submodule.mem_map).mp x.property)
    have hy := Classical.choose_spec ((Submodule.mem_map).mp y.property)
    have hxy := Classical.choose_spec ((Submodule.mem_map).mp (x + y).property)
    have h0 := g.property.2 _ (Submodule.sub_mem _ hxy.1 (Submodule.add_mem _ hx.1 hy.1))
      (by change (mkEulerianAlgHom R).toLinearMap _ = 0
          rw [map_sub, map_add, hxy.2, hx.2, hy.2]; exact sub_self _)
    rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h0; exact sub_eq_zero.mp h0
  map_smul' r x := by
    ext g; have hx := Classical.choose_spec ((Submodule.mem_map).mp x.property)
    have hrx := Classical.choose_spec ((Submodule.mem_map).mp (r • x).property)
    have h0 := g.property.2 _ (Submodule.sub_mem _ hrx.1 (Submodule.smul_mem _ r hx.1))
      (by change (mkEulerianAlgHom R).toLinearMap _ = 0
          rw [map_sub, map_smul, hrx.2, hx.2]; exact sub_self _)
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at h0; exact sub_eq_zero.mp h0

@[simp] theorem eulerianPeakPairing_mkEulerianAlgHom (n : ℕ) {f : NSym R}
    (hf : f ∈ weightSubmodule R n) (g : peakSubmodule R n) :
    eulerianPeakPairing R n ⟨mkEulerianAlgHom R f, ⟨f, hf, rfl⟩⟩ g = nsymQSymPairing f g.val := by
  unfold eulerianPeakPairing
  let x : eulerianWeightSubmodule R n := ⟨mkEulerianAlgHom R f, ⟨f, hf, rfl⟩⟩
  have hx := Classical.choose_spec ((Submodule.mem_map).mp x.property)
  have h0 := g.property.2 _ (Submodule.sub_mem _ hx.1 hf)
    (by change (mkEulerianAlgHom R).toLinearMap _ = 0; rw [map_sub, hx.2]; exact sub_self _)
  rw [map_sub, LinearMap.sub_apply] at h0; exact sub_eq_zero.mp h0

private def compOfOddWord (w : List ℕ) : List ℕ+ := w.map fun k ↦ Nat.toPNat (2 * k + 1) (by omega)

private def oddWordOfComp (α : List ℕ+) : List ℕ := α.map fun a ↦ (a.val - 1) / 2

private lemma compOfOddWord_isOddComp (w : List ℕ) : IsOddComp (compOfOddWord w) := by
  intro a ha; rcases List.mem_map.mp ha with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩

private lemma oddWordOfComp_compOfOddWord : ∀ w : List ℕ, oddWordOfComp (compOfOddWord w) = w
  | [] => rfl
  | k :: t => by
    change ((2 * k + 1 - 1) / 2) :: oddWordOfComp (compOfOddWord t) = k :: t
    rw [show (2 * k + 1 - 1) / 2 = k by omega, oddWordOfComp_compOfOddWord t]

private lemma compOfOddWord_oddWordOfComp : ∀ {α : List ℕ+}, IsOddComp α →
    compOfOddWord (oddWordOfComp α) = α
  | [], _ => rfl
  | a :: t, h => by
    rcases h a List.mem_cons_self with ⟨k, hk⟩
    change Nat.toPNat (2 * ((a.val - 1) / 2) + 1) _ :: compOfOddWord (oddWordOfComp t) = a :: t
    rw [compOfOddWord_oddWordOfComp fun x hx ↦ h x (List.mem_cons_of_mem a hx)]
    exact congrArg (· :: t) (PNat.eq (by change 2 * ((a.val - 1) / 2) + 1 = a.val; omega))

private lemma coeff_mul_eq_zero_of_weight {x y : MonoidAlgebra R (FreeMonoid ℕ)} {m₁ m₂ : ℕ}
    (hx : ∀ u : FreeMonoid ℕ, compWeight (compOfOddWord u.toList) ≠ m₁ → x.coeff u = 0)
    (hy : ∀ v : FreeMonoid ℕ, compWeight (compOfOddWord v.toList) ≠ m₂ → y.coeff v = 0)
    (w : FreeMonoid ℕ) (hne : compWeight (compOfOddWord w.toList) ≠ m₁ + m₂) :
    (x * y).coeff w = 0 := by
  classical rw [MonoidAlgebra.coeff_mul, Finsupp.sum]; refine sum_eq_zero fun u hu ↦ ?_
  have hu_w : compWeight (compOfOddWord u.toList) = m₁ :=
    by_contra fun hc ↦ (Finsupp.mem_support_iff.mp hu) (hx u hc)
  rw [Finsupp.sum]; refine sum_eq_zero fun v hv ↦ ?_
  have hv_w : compWeight (compOfOddWord v.toList) = m₂ :=
    by_contra fun hc ↦ (Finsupp.mem_support_iff.mp hv) (hy v hc)
  split_ifs with hmul
  · exact absurd (by rw [← hmul, FreeMonoid.toList_mul, compOfOddWord, List.map_append,
      compWeight_append, ← compOfOddWord, ← compOfOddWord, hu_w, hv_w]) hne
  · rfl

private lemma oddFreeSeq_coeff_eq_zero_of_weight_ne (h2 : IsUnit (2 : R)) :
    ∀ (m : ℕ) (w : FreeMonoid ℕ), compWeight (compOfOddWord w.toList) ≠ m →
      (oddFreeSeq h2 m).coeff w = 0 := by
  classical intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro w hne; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · cases k with
      | zero =>
        rw [oddFreeSeq_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, ite_eq_right]; rintro rfl; exact hne rfl
      | succ j =>
        change FunLike.evalLinearMap R (FreeMonoid ℕ →₀ R) w
          (oddFreeSeq h2 (2 * (j + 1))).coeff = 0
        rw [oddFreeSeq_even h2 j, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, map_smul,
          map_sum, sum_eq_zero fun r hr ↦ by
            rw [MonoidAlgebra.coeff_smul, map_smul, FunLike.evalLinearMap_apply,
              coeff_mul_eq_zero_of_weight (ih (r + 1) (by have := mem_range.mp hr; omega))
                (ih (2 * j + 1 - r) (by omega)) w
                (by rw [show r + 1 + (2 * j + 1 - r) = 2 * (j + 1) by
                      have := mem_range.mp hr; omega]; exact hne), smul_zero], smul_zero]
    · rw [oddFreeSeq_odd, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      rintro rfl; exact hne rfl

private lemma eulerianOddFreeEquiv_symm_flagF_homog (h2 : IsUnit (2 : R)) (α : List ℕ+)
    (w : FreeMonoid ℕ) (hne : compWeight (compOfOddWord w.toList) ≠ compWeight α) :
    ((eulerianOddFreeEquiv h2).symm (eulerianFlagF R α)).coeff w = 0 := by
  classical induction α generalizing w with
  | nil =>
    rw [eulerianFlagF_nil, map_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ite_eq_right]; rintro rfl; exact hne rfl
  | cons a t ih =>
    rw [← List.singleton_append, ← eulerianFlagF_mul, ← eulerianGen_pnat, map_mul,
      eulerianOddFreeEquiv_symm_eulerianGen]
    exact coeff_mul_eq_zero_of_weight (oddFreeSeq_coeff_eq_zero_of_weight_ne h2 a.val) ih w hne

private lemma eulerianOddFreeEquiv_symm_flagF_odd (h2 : IsUnit (2 : R)) {α : List ℕ+}
    (hα : IsOddComp α) : (eulerianOddFreeEquiv h2).symm (eulerianFlagF R α) =
      MonoidAlgebra.single (FreeMonoid.ofList (oddWordOfComp α)) 1 := by
  apply (eulerianOddFreeEquiv h2).injective
  rw [AlgEquiv.apply_symm_apply, eulerianOddFreeEquiv_single_ofList,
    eulerianFlagF_eq_prod_eulerianGen]
  have hmap : (oddWordOfComp α).map (fun k ↦ eulerianGen R (2 * k + 1)) =
      α.map (fun a ↦ eulerianGen R a.val) := by
    conv_rhs => rw [← compOfOddWord_oddWordOfComp hα]
    rw [compOfOddWord, List.map_map]; rfl
  rw [hmap]

/-- Coordinate functional extracting the odd-composition coefficient in `EulerianAlg R`. -/
@[no_expose] noncomputable def eulerianOddCoord (h2 : IsUnit (2 : R)) (β : List ℕ+) :
    EulerianAlg R →ₗ[R] R where
  toFun x := ((eulerianOddFreeEquiv h2).symm x).coeff (FreeMonoid.ofList (oddWordOfComp β))
  map_add' x y := by rw [map_add, MonoidAlgebra.coeff_add, add_apply]
  map_smul' r x := by rw [map_smul, MonoidAlgebra.coeff_smul, smul_apply, RingHom.id_apply]

/-- Coordinate evaluation of `eulerianOddCoord` on `eulerianFlagF` for odd compositions. -/
theorem eulerianOddCoord_eulerianFlagF_odd (h2 : IsUnit (2 : R)) {α β : List ℕ+}
    (hα : IsOddComp α) (hβ : IsOddComp β) :
    eulerianOddCoord h2 β (eulerianFlagF R α) = if α = β then 1 else 0 := by
  classical
  change ((eulerianOddFreeEquiv h2).symm (eulerianFlagF R α)).coeff
    (FreeMonoid.ofList (oddWordOfComp β)) = _
  rw [eulerianOddFreeEquiv_symm_flagF_odd h2 hα, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩ rfl rfl
  have hl : oddWordOfComp α = oddWordOfComp β := congrArg FreeMonoid.toList h.symm
  rw [← compOfOddWord_oddWordOfComp hα, ← compOfOddWord_oddWordOfComp hβ, hl]

private lemma eulerianWeightSubmodule_eq_sum_odd (h2 : IsUnit (2 : R)) {n : ℕ}
    {x : EulerianAlg R} (hx : x ∈ eulerianWeightSubmodule R n) :
    x = ∑ β ∈ oddCompsOfWeight n, eulerianOddCoord h2 β x • eulerianFlagF R β := by
  classical
  rcases hx with ⟨f, hf, rfl⟩
  change mkEulerianAlgHom R f =
    ∑ β ∈ oddCompsOfWeight n, eulerianOddCoord h2 β (mkEulerianAlgHom R f) • eulerianFlagF R β
  apply (eulerianOddFreeEquiv h2).symm.injective; rw [map_sum]; ext w
  change FunLike.evalLinearMap R (FreeMonoid ℕ →₀ R) w
    ((eulerianOddFreeEquiv h2).symm (mkEulerianAlgHom R f)).coeff =
    FunLike.evalLinearMap R (FreeMonoid ℕ →₀ R) w (∑ β ∈ oddCompsOfWeight n,
      (eulerianOddFreeEquiv h2).symm
        (eulerianOddCoord h2 β (mkEulerianAlgHom R f) • eulerianFlagF R β)).coeff
  rw [MonoidAlgebra.coeff_sum, map_sum, FunLike.evalLinearMap_apply]
  have hterm : ∀ β ∈ oddCompsOfWeight n,
      FunLike.evalLinearMap R (FreeMonoid ℕ →₀ R) w ((eulerianOddFreeEquiv h2).symm
        (eulerianOddCoord h2 β (mkEulerianAlgHom R f) • eulerianFlagF R β)).coeff =
      if w = FreeMonoid.ofList (oddWordOfComp β) then
        eulerianOddCoord h2 β (mkEulerianAlgHom R f) else 0 := fun β hβ ↦ by
    rw [FunLike.evalLinearMap_apply, map_smul,
      eulerianOddFreeEquiv_symm_flagF_odd h2 (mem_oddCompsOfWeight_iff.mp hβ).2,
      MonoidAlgebra.coeff_smul, smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl hterm]
  by_cases hw : compWeight (compOfOddWord w.toList) = n
  · let β₀ : List ℕ+ := compOfOddWord w.toList
    have hof : FreeMonoid.ofList (oddWordOfComp β₀) = w := by
      rw [oddWordOfComp_compOfOddWord, FreeMonoid.ofList_toList]
    rw [sum_eq_single β₀]
    · rw [ite_eq_left hof.symm]
      change _ = ((eulerianOddFreeEquiv h2).symm (mkEulerianAlgHom R f)).coeff
        (FreeMonoid.ofList (oddWordOfComp β₀)); rw [hof]
    · intro β hβ hne; rw [ite_eq_right]; intro heq; apply hne
      have hl : oddWordOfComp β = w.toList := congrArg FreeMonoid.toList heq.symm
      rw [← compOfOddWord_oddWordOfComp (mem_oddCompsOfWeight_iff.mp hβ).2, hl]
    · exact fun h ↦ absurd (mem_oddCompsOfWeight_iff.mpr ⟨hw, compOfOddWord_isOddComp _⟩) h
  · have hz : ((eulerianOddFreeEquiv h2).symm (mkEulerianAlgHom R f)).coeff w = 0 := by
      change FunLike.evalLinearMap R (FreeMonoid ℕ →₀ R) w
        ((eulerianOddFreeEquiv h2).symm (mkEulerianAlgHom R f)).coeff = 0
      rw [eq_sum_compsOfWeight_coeffH_smul_HBasis hf, map_sum, map_sum, MonoidAlgebra.coeff_sum,
        map_sum]; refine sum_eq_zero fun α hα ↦ ?_
      rw [FunLike.evalLinearMap_apply, map_smul, map_smul, ← eulerianFlagF_def,
        MonoidAlgebra.coeff_smul, smul_apply, eulerianOddFreeEquiv_symm_flagF_homog h2 α w
          (by rw [mem_compsOfWeight_iff.mp hα]; exact hw), smul_zero]
    rw [hz]; symm; refine sum_eq_zero fun β hβ ↦ ?_
    rw [ite_eq_right]; intro heq; apply hw
    have hl : oddWordOfComp β = w.toList := congrArg FreeMonoid.toList heq.symm
    rw [← hl, compOfOddWord_oddWordOfComp (mem_oddCompsOfWeight_iff.mp hβ).2]
    exact (mem_oddCompsOfWeight_iff.mp hβ).1

/-- The dual odd-composition peak element $P_\beta \in \Pi_{|\beta|}(R)$ when $2 \in R^\times$. -/
noncomputable def oddPeakQSym (h2 : IsUnit (2 : R)) (β : List ℕ+) : QSym R :=
  ∑ α ∈ compsOfWeight (compWeight β), eulerianOddCoord h2 β (eulerianFlagF R α) • monomialQSym α

theorem oddPeakQSym_def (h2 : IsUnit (2 : R)) (β : List ℕ+) : oddPeakQSym h2 β =
    ∑ α ∈ compsOfWeight (compWeight β),
      eulerianOddCoord h2 β (eulerianFlagF R α) • monomialQSym α := rfl

theorem nsymQSymPairing_oddPeakQSym (h2 : IsUnit (2 : R)) {n : ℕ} {f : NSym R}
    (hf : f ∈ weightSubmodule R n) {β : List ℕ+} (hβ : compWeight β = n) :
    nsymQSymPairing f (oddPeakQSym h2 β) = eulerianOddCoord h2 β (mkEulerianAlgHom R f) := by
  rw [oddPeakQSym_def, hβ, map_sum]
  simp only [map_smul, smul_eq_mul, nsymQSymPairing_apply_monomialQSym]
  conv_rhs => rw [eq_sum_compsOfWeight_coeffH_smul_HBasis hf, map_sum, map_sum]
  exact sum_congr rfl fun α _ ↦ by
    rw [map_smul, map_smul, smul_eq_mul, ← eulerianFlagF_def, mul_comm]

theorem oddPeakQSym_mem_peakSubmodule (h2 : IsUnit (2 : R)) {n : ℕ} {β : List ℕ+}
    (hβ : compWeight β = n) : oddPeakQSym h2 β ∈ peakSubmodule R n := by
  refine ⟨?_, fun f hf hk ↦ by rw [nsymQSymPairing_oddPeakQSym h2 hf hβ, hk, map_zero]⟩
  rw [oddPeakQSym_def, hβ]
  exact Submodule.sum_mem _ fun α hα ↦
    Submodule.smul_mem _ _ (monomialQSym_mem_qsymWeightSubmodule (mem_compsOfWeight_iff.mp hα))

@[simp] theorem eulerianPeakPairing_flagF_oddPeakQSym (h2 : IsUnit (2 : R)) {n : ℕ} {α β : List ℕ+}
    (hα : α ∈ oddCompsOfWeight n) (hβ : β ∈ oddCompsOfWeight n) :
    eulerianPeakPairing R n
      ⟨eulerianFlagF R α,
        eulerianFlagF_mem_eulerianWeightSubmodule (mem_oddCompsOfWeight_iff.mp hα).1⟩
      ⟨oddPeakQSym h2 β, oddPeakQSym_mem_peakSubmodule h2 (mem_oddCompsOfWeight_iff.mp hβ).1⟩ =
      if α = β then 1 else 0 := by
  have hwα := (mem_oddCompsOfWeight_iff.mp hα).1; have hwβ := (mem_oddCompsOfWeight_iff.mp hβ).1
  change eulerianPeakPairing R n ⟨mkEulerianAlgHom R (HBasis α),
    ⟨HBasis α, HBasis_mem_weightSubmodule hwα, rfl⟩⟩ _ = _
  rw [eulerianPeakPairing_mkEulerianAlgHom n (HBasis_mem_weightSubmodule hwα),
    nsymQSymPairing_oddPeakQSym h2 (HBasis_mem_weightSubmodule hwα) hwβ, ← eulerianFlagF_def,
    eulerianOddCoord_eulerianFlagF_odd h2
      (mem_oddCompsOfWeight_iff.mp hα).2 (mem_oddCompsOfWeight_iff.mp hβ).2]

private lemma eulerianPeak_duality_data (h2 : IsUnit (2 : R)) (n : ℕ) :
    let e := fun α : {γ : List ℕ+ // γ ∈ oddCompsOfWeight n} ↦
      (⟨eulerianFlagF R α.val,
        eulerianFlagF_mem_eulerianWeightSubmodule (mem_oddCompsOfWeight_iff.mp α.property).1⟩ :
        eulerianWeightSubmodule R n)
    let f := fun β : {γ : List ℕ+ // γ ∈ oddCompsOfWeight n} ↦
      (⟨oddPeakQSym h2 β.val,
        oddPeakQSym_mem_peakSubmodule h2 (mem_oddCompsOfWeight_iff.mp β.property).1⟩ :
        peakSubmodule R n)
    (LinearIndependent R e ∧ ⊤ ≤ Submodule.span R (Set.range e)) ∧
    (LinearIndependent R f ∧ ⊤ ≤ Submodule.span R (Set.range f)) ∧
    Function.Bijective (eulerianPeakPairing R n) := by
  intro e f; refine finite_pair_duality (eulerianPeakPairing R n) e f
    (fun α β ↦ (eulerianPeakPairing_flagF_oddPeakQSym h2 α.property β.property).trans
      (if_congr Subtype.ext_iff.symm rfl rfl))
    (fun x ↦ Subtype.ext <| by
      rcases x with ⟨_, ⟨u, hu, rfl⟩⟩
      let x₀ : eulerianWeightSubmodule R n := ⟨mkEulerianAlgHom R u, ⟨u, hu, rfl⟩⟩
      change x₀.val = (∑ i, eulerianPeakPairing R n x₀ (f i) • e i).val
      rw [Submodule.coe_sum]
      have hsum : ∑ i, (eulerianPeakPairing R n x₀ (f i) • e i).val =
          ∑ i : {γ : List ℕ+ // γ ∈ oddCompsOfWeight n},
            eulerianOddCoord h2 i.val (mkEulerianAlgHom R u) • eulerianFlagF R i.val :=
        sum_congr rfl fun i _ ↦ by
          rw [Submodule.coe_smul, eulerianPeakPairing_mkEulerianAlgHom n hu (f i),
            nsymQSymPairing_oddPeakQSym h2 hu (mem_oddCompsOfWeight_iff.mp i.property).1]
      rw [hsum, ← Finset.attach_eq_univ, Finset.sum_attach (oddCompsOfWeight n)
        (fun γ ↦ eulerianOddCoord h2 γ (mkEulerianAlgHom R u) • eulerianFlagF R γ)]
      exact eulerianWeightSubmodule_eq_sum_odd h2 x₀.property)
    (fun g hg ↦ Subtype.ext <| ext_coeffM fun α ↦ by
      rw [Submodule.coe_zero, map_zero]
      by_cases hw : compWeight α = n
      · rw [← nsymQSymPairing_HBasis_apply,
          ← eulerianPeakPairing_mkEulerianAlgHom n (HBasis_mem_weightSubmodule hw) g]
        have hx : (⟨mkEulerianAlgHom R (HBasis α),
            ⟨HBasis α, HBasis_mem_weightSubmodule hw, rfl⟩⟩ : eulerianWeightSubmodule R n) =
          ∑ β : {γ : List ℕ+ // γ ∈ oddCompsOfWeight n},
            eulerianOddCoord h2 β.val (eulerianFlagF R α) • e β := Subtype.ext <| by
          simp only [Submodule.coe_sum, Submodule.coe_smul, e]
          rw [← Finset.attach_eq_univ, Finset.sum_attach (oddCompsOfWeight n)
            (fun γ ↦ eulerianOddCoord h2 γ (eulerianFlagF R α) • eulerianFlagF R γ)]
          exact eulerianWeightSubmodule_eq_sum_odd h2
            (eulerianFlagF_mem_eulerianWeightSubmodule (R := R) hw)
        rw [hx, map_sum, LinearMap.sum_apply]
        exact sum_eq_zero fun β _ ↦ by rw [map_smul, LinearMap.smul_apply, hg β, smul_zero]
      · exact g.property.1 α hw)

/-- When $2 \in R^\times$, the odd-composition flag-$f$ elements form an $R$-basis of
`eulerianWeightSubmodule R n`. -/
@[no_expose] noncomputable def eulerianWeightBasis (h2 : IsUnit (2 : R)) (n : ℕ) :
    Module.Basis {α : List ℕ+ // α ∈ oddCompsOfWeight n} R (eulerianWeightSubmodule R n) :=
  Module.Basis.mk (eulerianPeak_duality_data h2 n).1.1 (eulerianPeak_duality_data h2 n).1.2

@[simp] theorem eulerianWeightBasis_apply (h2 : IsUnit (2 : R)) (n : ℕ)
    (α : {γ : List ℕ+ // γ ∈ oddCompsOfWeight n}) :
    (eulerianWeightBasis h2 n α).val = eulerianFlagF R α.val := by
  unfold eulerianWeightBasis; rw [Module.Basis.coe_mk]

/-- When $2 \in R^\times$, the dual odd-composition peak elements $\{P_\beta\}$ form an $R$-basis
of `peakSubmodule R n`. -/
@[no_expose] noncomputable def peakBasis (h2 : IsUnit (2 : R)) (n : ℕ) :
    Module.Basis {β : List ℕ+ // β ∈ oddCompsOfWeight n} R (peakSubmodule R n) :=
  Module.Basis.mk (eulerianPeak_duality_data h2 n).2.1.1 (eulerianPeak_duality_data h2 n).2.1.2

@[simp] theorem peakBasis_apply (h2 : IsUnit (2 : R)) (n : ℕ)
    (β : {γ : List ℕ+ // γ ∈ oddCompsOfWeight n}) :
    (peakBasis h2 n β).val = oddPeakQSym h2 β.val := by unfold peakBasis; rw [Module.Basis.coe_mk]

/-- **Eulerian–peak graded duality**: when $2 \in R^\times$, `eulerianPeakPairing R n` induces an
$R$-linear isomorphism `eulerianWeightSubmodule R n ≃ₗ[R] Module.Dual R (peakSubmodule R n)`. -/
@[no_expose] noncomputable def eulerianPeakDualEquiv (h2 : IsUnit (2 : R)) (n : ℕ) :
    eulerianWeightSubmodule R n ≃ₗ[R] Module.Dual R (peakSubmodule R n) :=
  LinearEquiv.ofBijective (eulerianPeakPairing R n) (eulerianPeak_duality_data h2 n).2.2

@[simp] theorem eulerianPeakDualEquiv_apply (h2 : IsUnit (2 : R)) (n : ℕ)
    (x : eulerianWeightSubmodule R n) (g : peakSubmodule R n) :
    eulerianPeakDualEquiv h2 n x g = eulerianPeakPairing R n x g := by
  unfold eulerianPeakDualEquiv; rfl

end WeightDualityAndPeak

section Witnesses
variable {R : Type*} [CommRing R]

/-- Over any nontrivial commutative ring $R$, $\chi_3 \ne 0$ in `NSym R`. -/
theorem ncEulerForm_three_ne_zero [Nontrivial R] : ncEulerForm R 3 ≠ 0 := fun h ↦ by
  have hc := congrArg (coeffH [(1 : ℕ+), 2]) h
  rw [ncEulerForm_three, map_sub, map_zero, coeffH_HBasis, coeffH_HBasis,
    ite_eq_right (by decide), ite_eq_left rfl, zero_sub] at hc
  exact neg_ne_zero.mpr one_ne_zero hc

/-- Sharpness witness for $2 \in R^\times$: over $\mathbb{Z}$, $\pi_{\mathcal{E}}(\chi_3) \ne 0$. -/
theorem mkEulerianAlgHom_ncEulerForm_three_int_ne_zero :
    mkEulerianAlgHom ℤ (ncEulerForm ℤ 3) ≠ 0 := by
  let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let b : ℕ → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun n ↦
    match n with | 0 => 1 | 1 => e01 | 2 => e10 | _ => 0
  have he01_sq : e01 * e01 = 0 := by decide
  have he10_sq : e10 * e10 = 0 := by decide
  have h2e10 : (2 : ℤ) • e10 = 0 := by decide
  let φ : EulerianAlg ℤ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    liftEulerianAlgHom (lift (R := ℤ) fun k : ℕ+ ↦ b k.val) fun m ↦ by
      rw [lift_ncEulerForm_of_seq b rfl]; cases m with
      | zero =>
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, pow_zero, pow_one, one_smul, neg_one_smul, b,
          one_mul, mul_one, he01_sq, neg_zero, add_zero]
        rw [show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, ← two_zsmul]; exact h2e10
      | succ k =>
        refine sum_eq_zero fun ⟨r, s⟩ hp ↦ ?_
        have hsum := mem_antidiagonal.mp hp; dsimp only at hsum ⊢
        match r, s with
        | 0, s => simp [b, show s = 2 * (k + 2) by omega]
        | 1, s => simp [b, show s = 2 * k + 3 by omega]
        | 2, 2 => simp [b, he10_sq] | 2, _ + 3 => simp [b] | _ + 3, _ => simp [b]
  intro hzero; have hmap := congrArg φ hzero
  rw [map_zero, liftEulerianAlgHom_mkEulerianAlgHom_apply, ncEulerForm_three, map_sub,
    lift_HBasis, lift_HBasis] at hmap
  exact (by decide : e10 * e01 - e01 * e10 ≠ 0) (by simpa [b] using hmap)

/-- Over any nontrivial ring $R$ with $2 \in R^\times$, $y_1$ and $y_3$ do not commute. -/
theorem not_commute_eulerianGen_one_three [Nontrivial R] (h2 : IsUnit (2 : R)) :
    ¬ Commute (eulerianGen R 1) (eulerianGen R 3) := fun hcomm ↦ by
  have h := congrArg (eulerianOddFreeEquiv h2).symm hcomm.eq
  rw [map_mul, map_mul, eulerianOddFreeEquiv_symm_eulerianGen_odd h2 0,
    eulerianOddFreeEquiv_symm_eulerianGen_odd h2 1, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul] at h
  exact absurd (congrArg FreeMonoid.toList
    ((MonoidAlgebra.single_left_inj (one_ne_zero (α := R))).mp h)) (by decide)

/-- Over $\mathbb{Q}$, $y_1$ and $y_3$ do not commute in `EulerianAlg ℚ`. -/
theorem not_commute_eulerianGen_rat_one_three : ¬ Commute (eulerianGen ℚ 1) (eulerianGen ℚ 3) :=
  not_commute_eulerianGen_one_three (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- Positive odd-composition witness: $[1, 3]$ is an odd composition. -/
theorem isOddComp_one_three : IsOddComp [(1 : ℕ+), 3] := fun a ha ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]

/-- Negative odd-composition witness: $[1, 2]$ is not an odd composition. -/
theorem not_isOddComp_one_two : ¬ IsOddComp [(1 : ℕ+), 2] := fun h ↦ by
  rcases h 2 (by simp) with ⟨k, hk⟩; change (2 : ℕ) = 2 * k + 1 at hk; omega

/-- Positive peak-space witness: over every commutative ring $R$, $M_{[1]} \in \Pi_1(R)$. -/
theorem monomialQSym_one_mem_peakSubmodule :
    (monomialQSym [(1 : ℕ+)] : QSym R) ∈ peakSubmodule R 1 := by
  refine ⟨monomialQSym_mem_qsymWeightSubmodule (by simp), fun f hf hk ↦ ?_⟩
  let a : ℕ → DualNumber R := fun n ↦ match n with | 0 => 1 | 1 => DualNumber.eps | _ => 0
  have heven : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (-1 : R) ^ p.1 • (a p.1 * a p.2) = 0 := fun m ↦ sum_eq_zero fun ⟨r, s⟩ hp ↦ by
    have hsum := mem_antidiagonal.mp hp; dsimp only at hsum ⊢
    match r, s with
    | 0, s => simp [a, show s = 2 * (m + 1) by omega] | 1, 1 => simp [a, DualNumber.eps_mul_eps]
    | 1, _ + 2 => simp [a] | _ + 2, _ => simp [a]
  have hφ := congrArg (liftEulerianComm a rfl heven) hk
  rw [map_zero, eq_sum_compsOfWeight_coeffH_smul_HBasis hf, compsOfWeight_one, sum_singleton,
    map_smul, map_smul, ← eulerianFlagF_def, liftEulerianComm_eulerianFlagF,
    show ([(1 : ℕ+)].map fun k : ℕ+ ↦ a k.val).prod = DualNumber.eps by simp [a]] at hφ
  have hsnd := congrArg TrivSqZeroExt.snd hφ
  simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_zero, DualNumber.snd_eps,
    smul_eq_mul, mul_one] at hsnd
  rw [nsymQSymPairing_apply_monomialQSym, hsnd]

/-- Negative peak-space witness: over any nontrivial $R$, $M_{[1, 1]} \notin \Pi_2(R)$. -/
theorem not_monomialQSym_one_one_mem_peakSubmodule [Nontrivial R] :
    (monomialQSym [(1 : ℕ+), 1] : QSym R) ∉ peakSubmodule R 2 := fun h ↦ by
  have h0 := h.2 (ncEulerForm R 2) (ncEulerForm_mem_weightSubmodule 2)
    (mkEulerianAlgHom_ncEulerForm_even 0)
  rw [nsymQSymPairing_apply_monomialQSym, ncEulerForm_two, map_sub, map_smul, coeffH_HBasis,
    coeffH_HBasis, ite_eq_right (by decide), ite_eq_left rfl, smul_zero, zero_sub] at h0
  exact neg_ne_zero.mpr one_ne_zero h0

/-- Concrete weight-$2$ peak element witness when $2 \in R^\times$:
$M_{[1, 1]} + 2^{-1} M_{[2]} \in \Pi_2(R)$. -/
theorem oddPeakQSym_one_one_mem_peakSubmodule (h2 : IsUnit (2 : R)) :
    (monomialQSym [(1 : ℕ+), 1] + (↑h2.unit⁻¹ : R) • monomialQSym [(2 : ℕ+)] : QSym R) ∈
      peakSubmodule R 2 := by
  classical
  have hodd : IsOddComp [(1 : ℕ+), 1] := fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨0, rfl⟩
  have h2e : eulerianOddCoord h2 [(1 : ℕ+), 1] (eulerianFlagF R [(2 : ℕ+)]) = ↑h2.unit⁻¹ := by
    change ((eulerianOddFreeEquiv h2).symm (eulerianFlagF R [(2 : ℕ+)])).coeff
      (FreeMonoid.ofList (oddWordOfComp [(1 : ℕ+), 1])) = _
    have hw_eq : FreeMonoid.ofList (oddWordOfComp [(1 : ℕ+), 1]) =
        FreeMonoid.of 0 * FreeMonoid.of 0 := rfl
    rw [← eulerianGen_pnat (2 : ℕ+), eulerianOddFreeEquiv_symm_eulerianGen,
      show (2 : ℕ+).val = 2 * (0 + 1) from rfl, oddFreeSeq_even h2 0, Finset.sum_range_one,
      pow_one, neg_one_smul, smul_neg, neg_smul, neg_neg, oddFreeSeq_odd h2 0,
      MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_smul, smul_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left hw_eq, smul_eq_mul, mul_one]
  have heq : oddPeakQSym h2 [(1 : ℕ+), 1] =
      monomialQSym [(1 : ℕ+), 1] + (↑h2.unit⁻¹ : R) • monomialQSym [(2 : ℕ+)] := by
    rw [oddPeakQSym_def, show compWeight [(1 : ℕ+), 1] = 2 by simp, compsOfWeight_two,
      sum_pair (by decide), eulerianOddCoord_eulerianFlagF_odd h2 hodd hodd, ite_eq_left rfl,
      one_smul, h2e]
  exact heq ▸ oddPeakQSym_mem_peakSubmodule h2 (n := 2) (β := [(1 : ℕ+), 1]) (by simp)

end Witnesses

end NSym
