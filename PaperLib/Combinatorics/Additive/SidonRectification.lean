module

public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Combinatorics.Additive.SidonExtraction
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Freiman Rectification over `ℝ`, Sidon Transfer, and Komlós–Sulyok–Szemerédi Bounds

This module proves Freiman $2$-isomorphism invariance of the maximum Sidon subset cardinality
`Finset.maxMulSidonCard` and `Finset.maxAddSidonCard`, establishes additive Freiman
$2$-rectification of arbitrary finite subsets `A : Finset ℝ` into `Finset ℤ` and `Finset ℕ` via
rational-span coordinates, denominator clearing, and carry-free base-$B$ integer encoding, deduces
the Komlós–Sulyok–Szemerédi–Raz lower bound over `ℝ` under standard Lean axioms, and derives the
deterministic supercritical Sidon lower bound `(#B : ℝ) ^ (1 / 2 - ε) ≤ B.maxAddSidonCard` for all
sufficiently large finite sets `B : Finset ℕ`.

## Main declarations

* `IsMulFreimanIso.maxMulSidonCard_eq`, `IsAddFreimanIso.maxAddSidonCard_eq`: invariance of
  maximum multiplicative and additive Sidon subset cardinality under Freiman $2$-isomorphisms.
* `Real.exists_isAddFreimanIso_int`, `Real.exists_isAddFreimanIso_nat`: every finite subset
  `A : Finset ℝ` is Freiman $2$-isomorphic to a finite subset of `ℤ` and of `ℕ`.
* `Real.komlos_sulyok_szemeredi_addSidon_bound`: unconditional proof under standard Lean axioms
  that there exists `c > 0` with `c * (#A : ℝ) ^ (1 / 2 : ℝ) ≤ (A.maxAddSidonCard : ℝ)` for
  every `A : Finset ℝ`.
* `Nat.eventually_rpow_half_sub_le_maxAddSidonCard`: for every `ε > 0`, every sufficiently large
  finite subset `B : Finset ℕ` satisfies `(#B : ℝ) ^ (1 / 2 - ε) ≤ (B.maxAddSidonCard : ℝ)`.
* `Real.exists_isAddFreimanIso_nat_irrational_witness`, `Real.not_isAddSidon_irrational_witness`,
  `Real.maxAddSidonCard_irrational_witness`: concrete non-vacuity and non-Sidon witnesses on the
  irrational configuration `{0, 1, Real.sqrt 2, 1 + Real.sqrt 2}`.

## References

* Oliver Roche-Newton, Audie Warren, *Additive and multiplicative Sidon sets*, arXiv:2103.13066
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset

/-! ### 1. Freiman 2-Isomorphism Invariance of Maximum Sidon Cardinality -/

section FreimanTransfer

@[to_additive]
private lemma maxMulSidonCard_le_of_isMulFreimanIso {α β : Type*} [CommMonoid α] [CommMonoid β]
    {A : Finset α} {B : Finset β} {φ : α → β}
    (hφ : IsMulFreimanIso 2 (A : Set α) (B : Set β) φ) :
    A.maxMulSidonCard ≤ B.maxMulSidonCard := by
  classical
  obtain ⟨S, hSA, hSSid, hScard⟩ := Finset.exists_subset_isMulSidon_card_eq A
  have hS_inj : Set.InjOn φ (S : Set α) := hφ.bijOn.injOn.mono hSA
  have hS_bij : Set.BijOn φ (S : Set α) ((S.image φ : Finset β) : Set β) := by
    rw [Finset.coe_image]
    exact hS_inj.bijOn_image
  have hφS : IsMulFreimanIso 2 (S : Set α) ((S.image φ : Finset β) : Set β) φ :=
    hφ.subset hSA hS_bij
  have himg_sid : Set.IsMulSidon ((S.image φ : Finset β) : Set β) :=
    hφS.isMulSidon_congr.mp hSSid
  have himg_sub : S.image φ ⊆ B := by
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
    exact hφ.bijOn.mapsTo (hSA hxS)
  have himg_card : #(S.image φ) = #S := Finset.card_image_of_injOn hS_inj
  rw [← hScard, ← himg_card]
  exact Finset.card_le_maxMulSidonCard himg_sub himg_sid

/-- If `φ` is a multiplicative Freiman `2`-isomorphism between finite subsets `A` and `B` of
commutative monoids, then `A` and `B` have the same maximum multiplicative Sidon subset
cardinality. -/
@[to_additive
/-- If `φ` is an additive Freiman `2`-isomorphism between finite subsets `A` and `B` of additive
commutative monoids, then `A` and `B` have the same maximum additive Sidon subset
cardinality. -/]
theorem IsMulFreimanIso.maxMulSidonCard_eq {α β : Type*} [CommMonoid α] [CommMonoid β]
    {A : Finset α} {B : Finset β} {φ : α → β}
    (hφ : IsMulFreimanIso 2 (A : Set α) (B : Set β) φ) :
    A.maxMulSidonCard = B.maxMulSidonCard :=
  le_antisymm (maxMulSidonCard_le_of_isMulFreimanIso hφ)
    (maxMulSidonCard_le_of_isMulFreimanIso hφ.invFunOn)

end FreimanTransfer

/-! ### 2. Additive Freiman 2-Rectification from `ℝ` to `ℤ` and `ℕ` -/

section RealRectification

private lemma eq_zero_of_sum_mul_pow_eq_zero :
    ∀ {d : ℕ} {B : ℤ}, 1 ≤ B → {c : Fin d → ℤ} →
      (∀ i : Fin d, |c i| < B) →
      (∑ i : Fin d, c i * B ^ (i : ℕ) = 0) →
      ∀ i : Fin d, c i = 0
  | 0, _, _, _, _, _ => fun i ↦ i.elim0
  | d + 1, B, hB, c, hc, hsum => by
    let S : ℤ := ∑ i : Fin d, c i.succ * B ^ (i : ℕ)
    have hsplit : ∑ i : Fin (d + 1), c i * B ^ (i : ℕ) = c 0 + S * B := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [Finset.sum_mul]
      refine congrArg (c 0 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    have hc0_eq : c 0 = (-S) * B := by linarith
    have hS0 : S = 0 := by
      by_contra hS
      have h1S : (1 : ℤ) ≤ |S| := Int.one_le_abs hS
      have hB_pos : (0 : ℤ) < B := by omega
      have hle : B ≤ |c 0| := by
        calc
          B = 1 * B := (one_mul B).symm
          _ ≤ |S| * B := mul_le_mul_of_nonneg_right h1S hB_pos.le
          _ = |-S| * |B| := by rw [abs_neg, abs_of_pos hB_pos]
          _ = |(-S) * B| := (abs_mul (-S) B).symm
          _ = |c 0| := by rw [hc0_eq]
      exact absurd (hc 0) (not_lt.mpr hle)
    have hc0 : c 0 = 0 := by rw [hc0_eq, hS0, neg_zero, zero_mul]
    have hsucc : ∀ i : Fin d, c i.succ = 0 :=
      eq_zero_of_sum_mul_pow_eq_zero hB (fun i ↦ hc i.succ) (by simpa [S] using hS0)
    intro i
    exact Fin.cases hc0 hsucc i

/-- Every finite subset `A : Finset ℝ` is Freiman `2`-isomorphic to a finite subset of `ℤ`, via
expressing `A` in a finite `ℚ`-basis of its `ℚ`-span, clearing denominators, and packing the
resulting integer coordinates in a sufficiently large carry-free base `B`. -/
theorem Real.exists_isAddFreimanIso_int (A : Finset ℝ) :
    ∃ (A' : Finset ℤ) (φ : ℝ → ℤ), IsAddFreimanIso 2 (A : Set ℝ) (A' : Set ℤ) φ := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (A : Set ℝ)
  let d : ℕ := Module.finrank ℚ V
  let b : Module.Basis (Fin d) ℚ V := Module.finBasis ℚ V
  let q : ℝ → Fin d → ℚ := fun x i ↦
    if hx : x ∈ V then b.equivFun ⟨x, hx⟩ i else 0
  have hq_val : ∀ (x : ℝ) (hx : x ∈ V) (i : Fin d), q x i = b.equivFun ⟨x, hx⟩ i :=
    fun x hx i ↦ by simp only [q, hx, ↓reduceDIte]
  have hq_sum_iff : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ x₃ ∈ A, ∀ x₄ ∈ A,
      (∀ i : Fin d, q x₁ i + q x₂ i = q x₃ i + q x₄ i) ↔ x₁ + x₂ = x₃ + x₄ := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
    have hv₁ : x₁ ∈ V := Submodule.subset_span hx₁
    have hv₂ : x₂ ∈ V := Submodule.subset_span hx₂
    have hv₃ : x₃ ∈ V := Submodule.subset_span hx₃
    have hv₄ : x₄ ∈ V := Submodule.subset_span hx₄
    have hcoord :
        (∀ i : Fin d, q x₁ i + q x₂ i = q x₃ i + q x₄ i) ↔
          b.equivFun (⟨x₁, hv₁⟩ + ⟨x₂, hv₂⟩) = b.equivFun (⟨x₃, hv₃⟩ + ⟨x₄, hv₄⟩) := by
      rw [map_add, map_add, funext_iff]
      refine forall_congr' fun i ↦ ?_
      simp only [Pi.add_apply, hq_val x₁ hv₁ i, hq_val x₂ hv₂ i, hq_val x₃ hv₃ i, hq_val x₄ hv₄ i]
    rw [hcoord, b.equivFun.injective.eq_iff, Subtype.ext_iff]
    rfl
  let D : ℕ := ∏ a ∈ A, ∏ i : Fin d, (q a i).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun a _ ↦ Finset.prod_pos fun i _ ↦ (q a i).den_pos
  let z : ℝ → Fin d → ℤ := fun a i ↦ ((D / (q a i).den : ℕ) : ℤ) * (q a i).num
  have hz_eq : ∀ a ∈ A, ∀ i : Fin d, (z a i : ℚ) = (D : ℚ) * q a i := by
    intro a ha i
    have hdvd_row : (q a i).den ∣ ∏ j : Fin d, (q a j).den :=
      Finset.dvd_prod_of_mem (fun j ↦ (q a j).den) (Finset.mem_univ i)
    have hdvd : (q a i).den ∣ D :=
      hdvd_row.trans (Finset.dvd_prod_of_mem (fun x ↦ ∏ j : Fin d, (q x j).den) ha)
    have hD_mul : (D : ℚ) = ((D / (q a i).den : ℕ) : ℚ) * ((q a i).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    calc
      (z a i : ℚ) = ((D / (q a i).den : ℕ) : ℚ) * ((q a i).num : ℚ) := by
        simp only [z, Int.cast_mul, Int.cast_natCast]
      _ = ((D / (q a i).den : ℕ) : ℚ) * (((q a i).den : ℚ) * q a i) := by
        rw [Rat.den_mul_eq_num]
      _ = (D : ℚ) * q a i := by rw [← mul_assoc, ← hD_mul]
  have hz_sum_iff : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ x₃ ∈ A, ∀ x₄ ∈ A,
      (∀ i : Fin d, z x₁ i + z x₂ i = z x₃ i + z x₄ i) ↔ x₁ + x₂ = x₃ + x₄ := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
    rw [← hq_sum_iff x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄]
    refine forall_congr' fun i ↦ ?_
    have hrat :
        (z x₁ i + z x₂ i = z x₃ i + z x₄ i) ↔
          ((z x₁ i : ℚ) + (z x₂ i : ℚ) = (z x₃ i : ℚ) + (z x₄ i : ℚ)) := by
      exact_mod_cast Iff.rfl
    rw [hrat, hz_eq x₁ hx₁ i, hz_eq x₂ hx₂ i, hz_eq x₃ hx₃ i, hz_eq x₄ hx₄ i,
      ← mul_add, ← mul_add]
    exact mul_left_cancel_iff_of_pos (Nat.cast_pos.mpr hD_pos)
  let M : ℕ := ∑ a ∈ A, ∑ i : Fin d, (z a i).natAbs
  let B : ℤ := ((4 * M + 1 : ℕ) : ℤ)
  have hB_one : 1 ≤ B := by omega
  have hz_bound : ∀ a ∈ A, ∀ i : Fin d, -(M : ℤ) ≤ z a i ∧ z a i ≤ (M : ℤ) := by
    intro a ha i
    have hi_le : (z a i).natAbs ≤ ∑ j : Fin d, (z a j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin d ↦ (z a j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have ha_le : (∑ j : Fin d, (z a j).natAbs) ≤ M :=
      Finset.single_le_sum (f := fun x : ℝ ↦ ∑ j : Fin d, (z x j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) ha
    have habs : |z a i| ≤ (M : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hi_le.trans ha_le
    exact abs_le.mp habs
  let φ : ℝ → ℤ := fun x ↦ ∑ i : Fin d, z x i * B ^ (i : ℕ)
  have hφ_sum_iff : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ x₃ ∈ A, ∀ x₄ ∈ A,
      φ x₁ + φ x₂ = φ x₃ + φ x₄ ↔ x₁ + x₂ = x₃ + x₄ := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
    rw [← hz_sum_iff x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄]
    let c : Fin d → ℤ := fun i ↦ z x₁ i + z x₂ i - z x₃ i - z x₄ i
    have hdiff :
        φ x₁ + φ x₂ - (φ x₃ + φ x₄) = ∑ i : Fin d, c i * B ^ (i : ℕ) := by
      simp only [φ, c, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hc_lt : ∀ i : Fin d, |c i| < B := by
      intro i
      obtain ⟨h1l, h1u⟩ := hz_bound x₁ hx₁ i
      obtain ⟨h2l, h2u⟩ := hz_bound x₂ hx₂ i
      obtain ⟨h3l, h3u⟩ := hz_bound x₃ hx₃ i
      obtain ⟨h4l, h4u⟩ := hz_bound x₄ hx₄ i
      exact abs_lt.mpr ⟨by dsimp only [c]; omega, by dsimp only [c]; omega⟩
    rw [← sub_eq_zero, hdiff]
    constructor
    · intro hsum i
      have hci : c i = 0 := eq_zero_of_sum_mul_pow_eq_zero hB_one hc_lt hsum i
      dsimp only [c] at hci
      omega
    · intro hzi
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hci : c i = 0 := by
        have := hzi i
        dsimp only [c]
        omega
      rw [hci, zero_mul]
  refine ⟨A.image φ, φ, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, hφ_sum_iff⟩⟩
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (Finset.mem_coe.mp hx))
  · intro x₁ hx₁ x₂ hx₂ hxeq
    have hdouble : x₁ + x₁ = x₂ + x₂ :=
      (hφ_sum_iff x₁ hx₁ x₁ hx₁ x₂ hx₂ x₂ hx₂).mp (by rw [hxeq])
    linarith
  · intro y hy
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨x, Finset.mem_coe.mpr hxA, rfl⟩

/-- **Additive Freiman `2`-rectification of finite subsets of `ℝ` into `ℕ`**: every finite subset
`A : Finset ℝ` is Freiman `2`-isomorphic to a finite subset `A' : Finset ℕ`. -/
theorem Real.exists_isAddFreimanIso_nat (A : Finset ℝ) :
    ∃ (A' : Finset ℕ) (φ : ℝ → ℕ), IsAddFreimanIso 2 (A : Set ℝ) (A' : Set ℕ) φ := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, fun _ ↦ 0, by simp⟩
  · obtain ⟨Z, ψ, hψ⟩ := Real.exists_isAddFreimanIso_int A
    have hZne : Z.Nonempty := by
      obtain ⟨a, ha⟩ := hAne
      exact ⟨ψ a, hψ.bijOn.mapsTo ha⟩
    set m : ℤ := Z.min' hZne
    let φ : ℝ → ℕ := fun x ↦ (ψ x - m).toNat
    let A' : Finset ℕ := Z.image fun n ↦ (n - m).toNat
    have hm_le : ∀ x ∈ A, m ≤ ψ x := fun x hx ↦ Finset.min'_le Z (ψ x) (hψ.bijOn.mapsTo hx)
    have hφ_cast : ∀ x ∈ A, (φ x : ℤ) = ψ x - m := fun x hx ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm_le x hx))
    refine ⟨A', φ, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp (hψ.bijOn.mapsTo hx)))
    · intro x₁ hx₁ x₂ hx₂ hxeq
      have hcast : (φ x₁ : ℤ) = (φ x₂ : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hxeq
      rw [hφ_cast x₁ hx₁, hφ_cast x₂ hx₂] at hcast
      exact hψ.bijOn.injOn hx₁ hx₂ (sub_left_inj.mp hcast)
    · intro y hy
      obtain ⟨n, hnZ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨x, hxA, rfl⟩ := hψ.bijOn.surjOn hnZ
      exact ⟨x, hxA, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
      have hcast_iff :
          (φ x₁ + φ x₂ = φ x₃ + φ x₄) ↔
            ((φ x₁ : ℤ) + (φ x₂ : ℤ) = (φ x₃ : ℤ) + (φ x₄ : ℤ)) := by
        exact_mod_cast Iff.rfl
      rw [hcast_iff, hφ_cast x₁ hx₁, hφ_cast x₂ hx₂, hφ_cast x₃ hx₃, hφ_cast x₄ hx₄]
      have htrans :
          (ψ x₁ - m) + (ψ x₂ - m) = (ψ x₃ - m) + (ψ x₄ - m) ↔ ψ x₁ + ψ x₂ = ψ x₃ + ψ x₄ := by
        omega
      rw [htrans]
      exact hψ.add_eq_add hx₁ hx₂ hx₃ hx₄

end RealRectification

/-! ### 3. Komlós–Sulyok–Szemerédi–Raz Bound over `ℝ` and Supercritical Bound on `ℕ` -/

section AsymptoticBounds

/-- **Komlós–Sulyok–Szemerédi–Raz lower bound over `ℝ`** (proved unconditionally under standard
Lean axioms): there exists an absolute constant `c > 0` such that every finite subset `A : Finset ℝ`
satisfies `c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxAddSidonCard : ℝ)`. -/
theorem Real.komlos_sulyok_szemeredi_addSidon_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxAddSidonCard : ℝ) := by
  obtain ⟨c, hc, hKSS⟩ := Finset.komlos_sulyok_szemeredi_sidon
  refine ⟨c, hc, fun A ↦ ?_⟩
  obtain ⟨A', φ, hφ⟩ := Real.exists_isAddFreimanIso_nat A
  obtain ⟨B, hBA', hBSid, hBcard⟩ := hKSS A'
  have hle : (#B : ℝ) ≤ (A.maxAddSidonCard : ℝ) := by
    exact_mod_cast (Finset.card_le_maxAddSidonCard hBA' hBSid).trans_eq hφ.maxAddSidonCard_eq.symm
  have hcard_eq : #A' = #A :=
    (Finset.card_bij (fun a _ ↦ φ a) (fun a ha ↦ hφ.bijOn.mapsTo ha)
      (fun _ ha₁ _ ha₂ h ↦ hφ.bijOn.injOn ha₁ ha₂ h)
      (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := hφ.bijOn.surjOn hb; exact ⟨a, ha, rfl⟩)).symm
  rw [← Real.sqrt_eq_rpow, ← hcard_eq]
  exact hBcard.trans hle

/-- **Deterministic supercritical Sidon lower bound on `Finset ℕ`**: for every `ε > 0`, every
sufficiently large finite subset `B : Finset ℕ` satisfies
`(#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ)`. -/
theorem Nat.eventually_rpow_half_sub_le_maxAddSidonCard {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ B : Finset ℕ, #B = m → (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) := by
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually_ge_atTop 40] with m hm1 hm40
  intro B hB
  rw [hB]
  obtain ⟨S, hSB, hSSid, hScard⟩ := Finset.exists_subset_isAddSidon_card_ge B
  rw [hB] at hScard
  have hS_le : (#S : ℝ) ≤ (B.maxAddSidonCard : ℝ) := by
    exact_mod_cast Finset.card_le_maxAddSidonCard hSB hSSid
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrpow_le : (m : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (1 / 40 : ℝ) * Real.sqrt m := by
    rw [Real.rpow_sub hm_pos, ← Real.sqrt_eq_rpow]
    calc
      Real.sqrt m / (m : ℝ) ^ ε ≤ Real.sqrt m / 40 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hm40
      _ = (1 / 40 : ℝ) * Real.sqrt m := by ring
  exact hrpow_le.trans (hScard.trans hS_le)

end AsymptoticBounds

/-! ### 4. Concrete Non-Vacuity and Non-Sidon Witnesses over `ℝ` -/

section Witnesses

private lemma rat_add_mul_sqrt_two_inj {a₁ b₁ a₂ b₂ : ℚ}
    (h : (a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt 2 = (a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt 2) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    have hsub : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsqrt : Real.sqrt 2 = ((a₂ - a₁) / (b₁ - b₂) : ℚ) := by
      push_cast
      have hsubR : (b₁ : ℝ) - (b₂ : ℝ) ≠ 0 := by exact_mod_cast hsub
      field_simp [hsubR]
      linarith
    exact irrational_sqrt_two.ne_rat _ hsqrt
  subst hb
  have ha : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
  exact ⟨Rat.cast_injective ha, rfl⟩

private lemma exists_isAddFreimanIso_nat_irrational_explicit :
    ∃ φ : ℝ → ℕ,
      IsAddFreimanIso 2 (({0, 1, Real.sqrt 2, 1 + Real.sqrt 2} : Finset ℝ) : Set ℝ)
        (({0, 1, 3, 4} : Finset ℕ) : Set ℕ) φ := by
  classical
  let S : Finset ℝ := {0, 1, Real.sqrt 2, 1 + Real.sqrt 2}
  let T : Finset ℕ := {0, 1, 3, 4}
  let φ : ℝ → ℕ := fun x ↦
    if x = 0 then 0 else if x = 1 then 1 else if x = Real.sqrt 2 then 3 else 4
  have h0s : (0 : ℝ) ≠ Real.sqrt 2 := irrational_sqrt_two.ne_zero.symm
  have h1s : (1 : ℝ) ≠ Real.sqrt 2 := irrational_sqrt_two.ne_one.symm
  have h0_1s : (0 : ℝ) ≠ 1 + Real.sqrt 2 :=
    fun h ↦ irrational_sqrt_two.ne_rat (-1) (by push_cast; linarith)
  have h1_1s : (1 : ℝ) ≠ 1 + Real.sqrt 2 :=
    fun h ↦ irrational_sqrt_two.ne_zero (by linarith)
  have hs_1s : Real.sqrt 2 ≠ 1 + Real.sqrt 2 := by linarith
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ]
  have hφs : φ (Real.sqrt 2) = 3 := by simp [φ, h0s.symm, h1s.symm]
  have hφ1s : φ (1 + Real.sqrt 2) = 4 := by
    simp [φ, h0_1s.symm, h1_1s.symm, hs_1s.symm]
  have hdecomp : ∀ x ∈ (S : Set ℝ),
      ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ x = (a : ℝ) + (b : ℝ) * Real.sqrt 2 ∧ φ x = a + 3 * b := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by omega, by omega, by simp, by simp [hφ0]⟩
    · exact ⟨1, 0, by omega, by omega, by simp, by simp [hφ1]⟩
    · exact ⟨0, 1, by omega, by omega, by simp, by simp [hφs]⟩
    · exact ⟨1, 1, by omega, by omega, by simp, by simp [hφ1s]⟩
  refine ⟨φ, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro x hx
    obtain ⟨a, b, ha, hb, _, hφx⟩ := hdecomp x hx
    rw [Finset.mem_coe, hφx]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro x₁ hx₁ x₂ hx₂ hxeq
    obtain ⟨a₁, b₁, ha₁, hb₁, hx₁_eq, hφx₁⟩ := hdecomp x₁ hx₁
    obtain ⟨a₂, b₂, ha₂, hb₂, hx₂_eq, hφx₂⟩ := hdecomp x₂ hx₂
    rw [hφx₁, hφx₂] at hxeq
    obtain ⟨rfl, rfl⟩ : a₁ = a₂ ∧ b₁ = b₂ := by omega
    rw [hx₁_eq, hx₂_eq]
  · intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, hφ0⟩
    · exact ⟨1, by simp, hφ1⟩
    · exact ⟨Real.sqrt 2, by simp, hφs⟩
    · exact ⟨1 + Real.sqrt 2, by simp, hφ1s⟩
  · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
    obtain ⟨a₁, b₁, ha₁, hb₁, hx₁_eq, hφx₁⟩ := hdecomp x₁ hx₁
    obtain ⟨a₂, b₂, ha₂, hb₂, hx₂_eq, hφx₂⟩ := hdecomp x₂ hx₂
    obtain ⟨a₃, b₃, ha₃, hb₃, hx₃_eq, hφx₃⟩ := hdecomp x₃ hx₃
    obtain ⟨a₄, b₄, ha₄, hb₄, hx₄_eq, hφx₄⟩ := hdecomp x₄ hx₄
    have hnat :
        φ x₁ + φ x₂ = φ x₃ + φ x₄ ↔ a₁ + a₂ = a₃ + a₄ ∧ b₁ + b₂ = b₃ + b₄ := by
      rw [hφx₁, hφx₂, hφx₃, hφx₄]
      omega
    have hreal :
        x₁ + x₂ = x₃ + x₄ ↔ a₁ + a₂ = a₃ + a₄ ∧ b₁ + b₂ = b₃ + b₄ := by
      rw [hx₁_eq, hx₂_eq, hx₃_eq, hx₄_eq]
      have hlin :
          ((a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt 2) + ((a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt 2) =
            ((a₃ : ℝ) + (b₃ : ℝ) * Real.sqrt 2) + ((a₄ : ℝ) + (b₄ : ℝ) * Real.sqrt 2) ↔
          (((a₁ + a₂ : ℕ) : ℚ) : ℝ) + (((b₁ + b₂ : ℕ) : ℚ) : ℝ) * Real.sqrt 2 =
            (((a₃ + a₄ : ℕ) : ℚ) : ℝ) + (((b₃ + b₄ : ℕ) : ℚ) : ℝ) * Real.sqrt 2 := by
        push_cast
        ring_nf
      rw [hlin]
      constructor
      · intro h
        obtain ⟨ha_eq, hb_eq⟩ := rat_add_mul_sqrt_two_inj h
        exact ⟨by exact_mod_cast ha_eq, by exact_mod_cast hb_eq⟩
      · rintro ⟨ha_eq, hb_eq⟩
        rw [ha_eq, hb_eq]
    exact hnat.trans hreal.symm

/-- Non-vacuity witness for Freiman `2`-rectification over `ℝ`: the irrational configuration
`{0, 1, Real.sqrt 2, 1 + Real.sqrt 2}` is Freiman `2`-isomorphic to `{0, 1, 3, 4} ⊆ ℕ`. -/
theorem Real.exists_isAddFreimanIso_nat_irrational_witness :
    ∃ (A' : Finset ℕ) (φ : ℝ → ℕ),
      IsAddFreimanIso 2 (({0, 1, Real.sqrt 2, 1 + Real.sqrt 2} : Finset ℝ) : Set ℝ)
        (A' : Set ℕ) φ := by
  obtain ⟨φ, hφ⟩ := exists_isAddFreimanIso_nat_irrational_explicit
  exact ⟨{0, 1, 3, 4}, φ, hφ⟩

/-- Non-Sidon witness over `ℝ`: `{0, 1, Real.sqrt 2, 1 + Real.sqrt 2}` is not an additive Sidon
set because `0 + (1 + Real.sqrt 2) = 1 + Real.sqrt 2`. -/
theorem Real.not_isAddSidon_irrational_witness :
    ¬ Set.IsAddSidon (({0, 1, Real.sqrt 2, 1 + Real.sqrt 2} : Finset ℝ) : Set ℝ) := by
  intro hSid
  let S : Finset ℝ := {0, 1, Real.sqrt 2, 1 + Real.sqrt 2}
  have h0 : (0 : ℝ) ∈ (S : Set ℝ) := by simp [S]
  have h1 : (1 : ℝ) ∈ (S : Set ℝ) := by simp [S]
  have hs : Real.sqrt 2 ∈ (S : Set ℝ) := by simp [S]
  have h1s : 1 + Real.sqrt 2 ∈ (S : Set ℝ) := by simp [S]
  rcases hSid h0 h1s h1 hs (by ring) with ⟨h01, _⟩ | ⟨h0s, _⟩
  · norm_num at h01
  · exact irrational_sqrt_two.ne_zero h0s.symm

/-- Exact maximum additive Sidon cardinality of the irrational configuration
`{0, 1, Real.sqrt 2, 1 + Real.sqrt 2}`, computed via Freiman `2`-isomorphism transfer to
`{0, 1, 3, 4} ⊆ ℕ`. -/
theorem Real.maxAddSidonCard_irrational_witness :
    ({0, 1, Real.sqrt 2, 1 + Real.sqrt 2} : Finset ℝ).maxAddSidonCard = 3 := by
  obtain ⟨φ, hφ⟩ := exists_isAddFreimanIso_nat_irrational_explicit
  rw [hφ.maxAddSidonCard_eq]
  have hge : 3 ≤ ({0, 1, 3, 4} : Finset ℕ).maxAddSidonCard := by
    have hcard : #({0, 1, 3} : Finset ℕ) ≤ ({0, 1, 3, 4} : Finset ℕ).maxAddSidonCard :=
      Finset.card_le_maxAddSidonCard (by decide) (by decide)
    exact (by decide : 3 ≤ #({0, 1, 3} : Finset ℕ)).trans hcard
  have hle : ({0, 1, 3, 4} : Finset ℕ).maxAddSidonCard ≤ 3 := by
    by_contra hgt
    have h4 : ({0, 1, 3, 4} : Finset ℕ).maxAddSidonCard = 4 := by
      have hcard : ({0, 1, 3, 4} : Finset ℕ).maxAddSidonCard ≤ 4 :=
        (Finset.maxAddSidonCard_le_card _).trans_eq (by decide)
      omega
    have hSid : Set.IsAddSidon (({0, 1, 3, 4} : Finset ℕ) : Set ℕ) :=
      Finset.maxAddSidonCard_eq_card_iff.mp (h4.trans (by decide))
    exact absurd hSid (by decide)
  omega

end Witnesses
