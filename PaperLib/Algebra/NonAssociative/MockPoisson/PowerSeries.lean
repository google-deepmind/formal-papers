module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Bilinear Derivations, Ideals, Power Series, and Two-Operator Annihilators

Module-theoretic infrastructure for general `R`-bilinear products `M, B : A →ₗ[R] A →ₗ[R] A` over
a commutative ring `R`, without associativity, commutativity, or a Lie identity:

1. Bilinear derivations (`PaperLib.LinearMap.IsBilDeriv`), bilinear subalgebras
   (`PaperLib.LinearMap.IsBilSubalg`, `PaperLib.LinearMap.restrictBil`), bilinear ideals
   (`PaperLib.LinearMap.IsBilIdeal`), quotient bilinear maps (`PaperLib.LinearMap.quotientBil`),
   and quotient derivations (`PaperLib.LinearMap.IsBilDeriv.quotient`).
2. Power series (`PaperLib.LinearMap.powerSeries M`), index-additivity, antitonicity, ideal
   closure, derivation invariance, and degree-`2`/`3` characterizations.
3. Two-operator subalgebras (`PaperLib.LinearMap.IsTwoOpSubalgebra`), two-operator ideals
   (`PaperLib.LinearMap.IsTwoOpIdeal`), mixed series (`PaperLib.LinearMap.mixedSeries M B`), and
   two-operator annihilators (`PaperLib.LinearMap.twoOpAnnihilator M B`).
4. Nontrivial separation witnesses over `[CommRing R] [Nontrivial R]`.

## Main definitions

- `PaperLib.LinearMap.IsBilDeriv`, `PaperLib.LinearMap.IsBilSubalg`,
  `PaperLib.LinearMap.restrictBil`, `PaperLib.LinearMap.IsBilIdeal`,
  `PaperLib.LinearMap.quotientBil`, `PaperLib.LinearMap.powerSeries`,
  `PaperLib.LinearMap.IsTwoOpSubalgebra`, `PaperLib.LinearMap.IsTwoOpIdeal`,
  `PaperLib.LinearMap.mixedSeries`, `PaperLib.LinearMap.twoOpAnnihilator`

## Main results

- `PaperLib.LinearMap.IsBilDeriv.quotient`, `PaperLib.LinearMap.powerSeries_eq_iSup`,
  `PaperLib.LinearMap.apply_mem_powerSeries_add`, `PaperLib.LinearMap.powerSeries_antitone`,
  `PaperLib.LinearMap.powerSeries_isBilIdeal`, `PaperLib.LinearMap.IsBilDeriv.map_powerSeries_le`
- `PaperLib.LinearMap.mixedSeries_antitone`, `PaperLib.LinearMap.mixedSeries_isTwoOpIdeal`,
  `PaperLib.LinearMap.IsBilDeriv.map_mixedSeries_le_of_both`
- `PaperLib.LinearMap.twoOpAnnihilator_isTwoOpIdeal`,
  `PaperLib.LinearMap.map_twoOpAnnihilator_le_of_isBilDeriv`,
  `PaperLib.LinearMap.mixedSeries_le_twoOpAnnihilator_of_succ_eq_bot`

## References

- D. Burde and A. Fialowski, *Jacobi–Jordan algebras*, Linear Algebra Appl. 459 (2014), 586–594,
  DOI `10.1016/j.laa.2014.07.034`.
- P. Zusmanovich, *Special and exceptional mock-Lie algebras*, Linear Algebra Appl. 518 (2017),
  79–96, DOI `10.1016/j.laa.2016.12.029`.
* Zafar Normatov, *Generalized Mock-Poisson Algebras: Constructions and Structural Properties*,
  arXiv:2610.23143 (2026) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.LinearMap

section BilinearSeries

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-! ### 1. Bilinear derivations, subalgebras, ideals, and quotients -/

/-- An `R`-linear map `D : A →ₗ[R] A` is a *bilinear derivation* for `M` if
`D (M x y) = M (D x) y + M x (D y)` for all `x, y : A`. -/
def IsBilDeriv (M : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : Prop :=
  ∀ x y : A, D (M x y) = M (D x) y + M x (D y)

/-- Definitional unfolding of `PaperLib.LinearMap.IsBilDeriv`. -/
theorem isBilDeriv_def (M : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    IsBilDeriv M D = ∀ x y : A, D (M x y) = M (D x) y + M x (D y) := by rfl

/-- Characterization of `PaperLib.LinearMap.IsBilDeriv`. -/
@[grind =] theorem isBilDeriv_iff {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A} :
    IsBilDeriv M D ↔ ∀ x y : A, D (M x y) = M (D x) y + M x (D y) := by rfl

/-- Leibniz rule `D (M x y) = M (D x) y + M x (D y)` for a bilinear derivation `D`. -/
theorem IsBilDeriv.map_mul {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsBilDeriv M D) (x y : A) : D (M x y) = M (D x) y + M x (D y) := hD x y

/-- The zero endomorphism is a bilinear derivation for any `M`. -/
theorem isBilDeriv_zero (M : A →ₗ[R] A →ₗ[R] A) : IsBilDeriv M (0 : A →ₗ[R] A) :=
  fun _ _ ↦ by simp

/-- Closure of `PaperLib.LinearMap.IsBilDeriv` under addition. -/
theorem IsBilDeriv.add {M : A →ₗ[R] A →ₗ[R] A} {D₁ D₂ : A →ₗ[R] A}
    (h₁ : IsBilDeriv M D₁) (h₂ : IsBilDeriv M D₂) : IsBilDeriv M (D₁ + D₂) :=
  fun x y ↦ by simp only [LinearMap.add_apply, h₁ x y, h₂ x y, map_add]; abel

/-- Closure of `PaperLib.LinearMap.IsBilDeriv` under negation. -/
theorem IsBilDeriv.neg {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsBilDeriv M D) : IsBilDeriv M (-D) :=
  fun x y ↦ by simp only [LinearMap.neg_apply, hD x y, map_neg]; abel

/-- Closure of `PaperLib.LinearMap.IsBilDeriv` under subtraction. -/
theorem IsBilDeriv.sub {M : A →ₗ[R] A →ₗ[R] A} {D₁ D₂ : A →ₗ[R] A}
    (h₁ : IsBilDeriv M D₁) (h₂ : IsBilDeriv M D₂) : IsBilDeriv M (D₁ - D₂) :=
  fun x y ↦ by simp only [LinearMap.sub_apply, h₁ x y, h₂ x y, map_sub]; abel

/-- Closure of `PaperLib.LinearMap.IsBilDeriv` under scalar multiplication. -/
theorem IsBilDeriv.smul {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsBilDeriv M D) (r : R) : IsBilDeriv M (r • D) :=
  fun x y ↦ by simp only [LinearMap.smul_apply, hD x y, map_smul, smul_add]

/-- A submodule `S : Submodule R A` is a *bilinear subalgebra* for `M` if `M x y ∈ S` whenever
`x ∈ S` and `y ∈ S`. -/
def IsBilSubalg (M : A →ₗ[R] A →ₗ[R] A) (S : Submodule R A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, M x y ∈ S

/-- Definitional unfolding of `PaperLib.LinearMap.IsBilSubalg`. -/
theorem isBilSubalg_def (M : A →ₗ[R] A →ₗ[R] A) (S : Submodule R A) :
    IsBilSubalg M S = ∀ x ∈ S, ∀ y ∈ S, M x y ∈ S := by rfl

/-- Characterization of `PaperLib.LinearMap.IsBilSubalg`. -/
@[grind =] theorem isBilSubalg_iff {M : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A} :
    IsBilSubalg M S ↔ ∀ x ∈ S, ∀ y ∈ S, M x y ∈ S := by rfl

/-- Restriction of a bilinear map `M : A →ₗ[R] A →ₗ[R] A` to a bilinear subalgebra `S`. -/
def restrictBil (M : A →ₗ[R] A →ₗ[R] A) {S : Submodule R A} (hS : IsBilSubalg M S) :
    S →ₗ[R] S →ₗ[R] S :=
  LinearMap.mk₂ R (fun x y ↦ ⟨M x.val y.val, hS x.val x.property y.val y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

/-- Definitional subtype formula for `PaperLib.LinearMap.restrictBil`. -/
theorem restrictBil_def (M : A →ₗ[R] A →ₗ[R] A) {S : Submodule R A} (hS : IsBilSubalg M S)
    (x y : S) : restrictBil M hS x y =
      ⟨M x.val y.val, isBilSubalg_iff.mp hS x.val x.property y.val y.property⟩ := by
  rfl

/-- Coercion to `A` of `PaperLib.LinearMap.restrictBil M hS x y` recovers `M x y`. -/
@[simp, grind =] theorem restrictBil_apply (M : A →ₗ[R] A →ₗ[R] A) {S : Submodule R A}
    (hS : IsBilSubalg M S) (x y : S) : ((restrictBil M hS x y : S) : A) = M x y := by rfl

/-- A submodule `I : Submodule R A` is a two-sided *bilinear ideal* for `M` if `M x y ∈ I` and
`M y x ∈ I` for all `x : A` and `y ∈ I`. -/
def IsBilIdeal (M : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  ∀ x : A, ∀ y ∈ I, M x y ∈ I ∧ M y x ∈ I

/-- Definitional unfolding of `PaperLib.LinearMap.IsBilIdeal`. -/
theorem isBilIdeal_def (M : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsBilIdeal M I = ∀ x : A, ∀ y ∈ I, M x y ∈ I ∧ M y x ∈ I := by rfl

/-- Characterization of `PaperLib.LinearMap.IsBilIdeal`. -/
@[grind =] theorem isBilIdeal_iff {M : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} :
    IsBilIdeal M I ↔ ∀ x : A, ∀ y ∈ I, M x y ∈ I ∧ M y x ∈ I := by rfl

/-- Left ideal absorption `M x y ∈ I` for `y ∈ I`. -/
theorem IsBilIdeal.mul_mem_left {M : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hI : IsBilIdeal M I) (x : A) {y : A} (hy : y ∈ I) : M x y ∈ I := (hI x y hy).1

/-- Right ideal absorption `M x y ∈ I` for `x ∈ I`. -/
theorem IsBilIdeal.mul_mem_right {M : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hI : IsBilIdeal M I) {x : A} (y : A) (hx : x ∈ I) : M x y ∈ I := (hI y x hx).2

/-- Every bilinear ideal for `M` is a bilinear subalgebra for `M`. -/
theorem IsBilIdeal.isBilSubalg {M : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hI : IsBilIdeal M I) : IsBilSubalg M I := fun x _ _ hy ↦ hI.mul_mem_left x hy

/-- The zero submodule `⊥` is a bilinear ideal for any `M`. -/
theorem isBilIdeal_bot (M : A →ₗ[R] A →ₗ[R] A) : IsBilIdeal M ⊥ := fun _ y hy ↦ by
  rw [Submodule.mem_bot] at hy; subst hy; simp

/-- The whole module `⊤` is a bilinear ideal for any `M`. -/
theorem isBilIdeal_top (M : A →ₗ[R] A →ₗ[R] A) : IsBilIdeal M ⊤ :=
  fun _ _ _ ↦ ⟨Submodule.mem_top, Submodule.mem_top⟩

/-- Quotient bilinear map on `A ⧸ I` induced by a bilinear ideal `I` via `Submodule.liftQ`. -/
def quotientBil (M : A →ₗ[R] A →ₗ[R] A) {I : Submodule R A} (hI : IsBilIdeal M I) :
    (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  I.liftQ (I.liftQ (M.compr₂ I.mkQ).flip fun y hy ↦ by
    ext x; change I.mkQ (M x y) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hI.mul_mem_left x hy).flip
    fun x hx ↦ by
      ext y; change I.mkQ (M x y) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hI.mul_mem_right y hx

/-- Definitional `Submodule.liftQ` decomposition of `PaperLib.LinearMap.quotientBil`. -/
theorem quotientBil_def (M : A →ₗ[R] A →ₗ[R] A) {I : Submodule R A} (hI : IsBilIdeal M I) :
    quotientBil M hI =
      I.liftQ (I.liftQ (M.compr₂ I.mkQ).flip fun y hy ↦ by
        ext x; change I.mkQ (M x y) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hI.mul_mem_left x hy).flip
        fun x hx ↦ by
          ext y; change I.mkQ (M x y) = 0; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hI.mul_mem_right y hx := by rfl

/-- Evaluation of `PaperLib.LinearMap.quotientBil` on `Submodule.Quotient.mk` cosets. -/
@[simp, grind =] theorem quotientBil_mk (M : A →ₗ[R] A →ₗ[R] A) {I : Submodule R A}
    (hI : IsBilIdeal M I) (x y : A) :
    quotientBil M hI (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (M x y) := by rfl

/-- Evaluation of `PaperLib.LinearMap.quotientBil` on `I.mkQ` quotient cosets. -/
@[grind =] theorem quotientBil_mk_mk (M : A →ₗ[R] A →ₗ[R] A)
    {I : Submodule R A} (hI : IsBilIdeal M I) (x y : A) :
    quotientBil M hI (I.mkQ x) (I.mkQ y) = I.mkQ (M x y) := by rfl

/-- Any bilinear derivation `D` leaving a bilinear ideal `I` invariant descends to a bilinear
derivation `I.mapQ I D _` for `quotientBil M hI`. -/
theorem IsBilDeriv.quotient {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A} (hD : IsBilDeriv M D)
    {I : Submodule R A} (hI : IsBilIdeal M I) (hDI : Submodule.map D I ≤ I) :
    IsBilDeriv (quotientBil M hI) (I.mapQ I D (Submodule.map_le_iff_le_comap.mp hDI)) := by
  intro q₁ q₂; obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
  change I.mkQ (D (M x y)) = I.mkQ (M (D x) y) + I.mkQ (M x (D y))
  rw [hD.map_mul, map_add]

/-! ### 2. General series helpers -/

private lemma series_eq_iSup (S : ℕ → Submodule R A)
    (G : Submodule R A → Submodule R A → Submodule R A)
    (h2 : ∀ n, S (n + 2) = ⨆ i : Fin (n + 1), G (S (i.val + 1)) (S (n + 1 - i.val)))
    {n : ℕ} (hn : 2 ≤ n) : S n = ⨆ i ∈ Finset.Ico 1 n, G (S i) (S (n - i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [h2 m]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · have hi' : i.val + 1 ∈ Finset.Ico 1 (m + 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact (show m + 2 - (i.val + 1) = m + 1 - i.val by omega) ▸
      le_iSup₂ (f := fun k _ ↦ G (S k) (S (m + 2 - k))) (i.val + 1) hi'
  · rw [Finset.mem_Ico] at hi; let j : Fin (m + 1) := ⟨i - 1, by omega⟩
    have hj1 : j.val + 1 = i := by simp [j]; omega
    have hj2 : m + 1 - j.val = m + 2 - i := by simp [j]; omega
    exact le_of_eq_of_le (by rw [hj1, hj2])
      (le_iSup (fun k : Fin (m + 1) ↦ G (S (k.val + 1)) (S (m + 1 - k.val))) j)

private lemma series_succ_le (S : ℕ → Submodule R A)
    (G : Submodule R A → Submodule R A → Submodule R A)
    (hG : ∀ {P₁ P₂ Q₁ Q₂}, P₁ ≤ P₂ → Q₁ ≤ Q₂ → G P₁ Q₁ ≤ G P₂ Q₂)
    (h0 : S 0 = ⊤) (h1 : S 1 = ⊤)
    (h2 : ∀ n, 2 ≤ n → S n = ⨆ i ∈ Finset.Ico 1 n, G (S i) (S (n - i)))
    (n : ℕ) : S (n + 1) ≤ S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · rw [h0]; exact le_top
    · rw [h1]; exact le_top
    · rw [h2 (m + 3) (by omega), h2 (m + 2) (by omega)]
      refine iSup₂_le fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi.2) with him | rfl
      · exact (hG le_rfl ((show m + 3 - i = (m + 2 - i) + 1 by omega) ▸
          ih (m + 2 - i) (by omega))).trans (le_iSup₂ (f := fun k _ ↦ G (S k) (S (m + 2 - k)))
          i (Finset.mem_Ico.mpr ⟨hi.1, him⟩))
      · exact (hG (ih (m + 1) (by omega)) (by
          rw [show m + 3 - (m + 2) = 1 by omega, show m + 2 - (m + 1) = 1 by omega])).trans
          (le_iSup₂ (f := fun k _ ↦ G (S k) (S (m + 2 - k))) (m + 1)
            (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))

private lemma IsBilDeriv.map_map₂_le {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsBilDeriv M D) {P Q : Submodule R A}
    (hP : Submodule.map D P ≤ P) (hQ : Submodule.map D Q ≤ Q) :
    Submodule.map D (Submodule.map₂ M P Q) ≤ Submodule.map₂ M P Q := by
  rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
  intro x hx y hy; change D (M x y) ∈ Submodule.map₂ M P Q; rw [hD.map_mul]
  exact Submodule.add_mem _ (Submodule.apply_mem_map₂ M (hP (Submodule.mem_map_of_mem hx)) hy)
    (Submodule.apply_mem_map₂ M hx (hQ (Submodule.mem_map_of_mem hy)))

private lemma series_map_le (S : ℕ → Submodule R A)
    (G : Submodule R A → Submodule R A → Submodule R A) (D : A →ₗ[R] A)
    (hG : ∀ {P Q}, Submodule.map D P ≤ P → Submodule.map D Q ≤ Q →
      Submodule.map D (G P Q) ≤ G P Q)
    (h0 : S 0 = ⊤) (h1 : S 1 = ⊤)
    (h2 : ∀ n, S (n + 2) = ⨆ i : Fin (n + 1), G (S (i.val + 1)) (S (n + 1 - i.val)))
    (n : ℕ) : Submodule.map D (S n) ≤ S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · rw [h0]; exact le_top
    · rw [h1]; exact le_top
    · rw [h2 m, Submodule.map_iSup]
      exact iSup_le fun i ↦ (hG (ih (i.val + 1) (by omega)) (ih (m + 1 - i.val) (by omega))).trans
        (le_iSup (fun j : Fin (m + 1) ↦ G (S (j.val + 1)) (S (m + 1 - j.val))) i)

/-! ### 3. Power series of a single bilinear map -/

/-- The power series of a bilinear map `M : A →ₗ[R] A →ₗ[R] A`: `powerSeries M 0 = ⊤`,
`powerSeries M 1 = ⊤`, and for `n ≥ 2`, the supremum of `Submodule.map₂ M` over all positive
partitions `i + j = n`. -/
def powerSeries (M : A →ₗ[R] A →ₗ[R] A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 =>
    ⨆ i : Fin (n + 1), Submodule.map₂ M (powerSeries M (i.val + 1)) (powerSeries M (n + 1 - i.val))

/-- Zeroth term `powerSeries M 0 = ⊤`. -/
@[simp, grind =] theorem powerSeries_zero (M : A →ₗ[R] A →ₗ[R] A) : powerSeries M 0 = ⊤ := by
  rw [powerSeries]

/-- First term `powerSeries M 1 = ⊤`. -/
@[simp, grind =] theorem powerSeries_one (M : A →ₗ[R] A →ₗ[R] A) : powerSeries M 1 = ⊤ := by
  rw [powerSeries]

/-- Recursive formula for `powerSeries M (n + 2)`. -/
theorem powerSeries_add_two (M : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    powerSeries M (n + 2) = ⨆ i : Fin (n + 1),
      Submodule.map₂ M (powerSeries M (i.val + 1)) (powerSeries M (n + 1 - i.val)) := by
  rw [powerSeries]

/-- Characterization of `powerSeries M n` for `2 ≤ n` as a supremum over `Finset.Ico 1 n`. -/
theorem powerSeries_eq_iSup (M : A →ₗ[R] A →ₗ[R] A) {n : ℕ} (hn : 2 ≤ n) :
    powerSeries M n =
      ⨆ i ∈ Finset.Ico 1 n, Submodule.map₂ M (powerSeries M i) (powerSeries M (n - i)) :=
  series_eq_iSup (powerSeries M) (Submodule.map₂ M) (powerSeries_add_two M) hn

/-- Second term `powerSeries M 2 = Submodule.map₂ M ⊤ ⊤`. -/
@[simp, grind =] theorem powerSeries_two (M : A →ₗ[R] A →ₗ[R] A) :
    powerSeries M 2 = Submodule.map₂ M ⊤ ⊤ := by
  rw [powerSeries_eq_iSup M le_rfl]; simp [Nat.Ico_succ_singleton]

/-- Products add indices in `PaperLib.LinearMap.powerSeries`: if `1 ≤ i`, `1 ≤ j`,
`x ∈ powerSeries M i`, and `y ∈ powerSeries M j`, then `M x y ∈ powerSeries M (i + j)`. -/
theorem apply_mem_powerSeries_add {M : A →ₗ[R] A →ₗ[R] A} {i j : ℕ} {x y : A}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hx : x ∈ powerSeries M i) (hy : y ∈ powerSeries M j) :
    M x y ∈ powerSeries M (i + j) := by
  rw [powerSeries_eq_iSup M (by omega)]
  exact le_iSup₂ (f := fun k _ ↦ Submodule.map₂ M (powerSeries M k)
    (powerSeries M (i + j - k))) i (Finset.mem_Ico.mpr ⟨hi, by omega⟩)
    ((Nat.add_sub_cancel_left i j).symm ▸ Submodule.apply_mem_map₂ M hx hy)

/-- Step monotonicity `powerSeries M (n + 1) ≤ powerSeries M n`. -/
theorem powerSeries_succ_le (M : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    powerSeries M (n + 1) ≤ powerSeries M n :=
  series_succ_le (powerSeries M) (Submodule.map₂ M) (fun hp hq ↦ Submodule.map₂_le_map₂ hp hq)
    (powerSeries_zero M) (powerSeries_one M) (fun _ ↦ powerSeries_eq_iSup M) n

/-- The power series `powerSeries M` is antitone on `ℕ`. -/
theorem powerSeries_antitone (M : A →ₗ[R] A →ₗ[R] A) : Antitone (powerSeries M) :=
  antitone_nat_of_succ_le (powerSeries_succ_le M)

/-- Once `powerSeries M m = ⊥`, every higher term `powerSeries M n` (`m ≤ n`) also vanishes. -/
theorem powerSeries_eq_bot_of_le {M : A →ₗ[R] A →ₗ[R] A} {m n : ℕ} (h : m ≤ n)
    (hm : powerSeries M m = ⊥) : powerSeries M n = ⊥ :=
  eq_bot_iff.mpr (hm ▸ powerSeries_antitone M h)

/-- Every term `powerSeries M n` is a two-sided bilinear ideal for `M`. -/
theorem powerSeries_isBilIdeal (M : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    IsBilIdeal M (powerSeries M n) := by
  rcases n with _ | k
  · rw [powerSeries_zero]; exact isBilIdeal_top M
  · intro x y hy
    have h1 : x ∈ powerSeries M 1 := by rw [powerSeries_one]; exact Submodule.mem_top
    exact ⟨powerSeries_succ_le M (k + 1) (by
        rw [Nat.add_comm (k + 1) 1]; exact apply_mem_powerSeries_add le_rfl (by omega) h1 hy),
      powerSeries_succ_le M (k + 1) (apply_mem_powerSeries_add (by omega) le_rfl hy h1)⟩

/-- Every bilinear derivation `D` of `M` preserves every term `powerSeries M n`. -/
theorem IsBilDeriv.map_powerSeries_le {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsBilDeriv M D) (n : ℕ) : Submodule.map D (powerSeries M n) ≤ powerSeries M n :=
  series_map_le (powerSeries M) (Submodule.map₂ M) D (fun hP hQ ↦ hD.map_map₂_le hP hQ)
    (powerSeries_zero M) (powerSeries_one M) (powerSeries_add_two M) n

/-- Span characterization of `powerSeries M 2`. -/
theorem powerSeries_two_eq_span_image2 (M : A →ₗ[R] A →ₗ[R] A) :
    powerSeries M 2 = Submodule.span R (Set.image2 (fun x y ↦ M x y) Set.univ Set.univ) := by
  rw [powerSeries_two, Submodule.map₂_eq_span_image2, Submodule.top_coe]

/-- Explicit supremum decomposition of `powerSeries M 3`. -/
theorem powerSeries_three_eq_sup (M : A →ₗ[R] A →ₗ[R] A) :
    powerSeries M 3 =
      Submodule.map₂ M ⊤ (powerSeries M 2) ⊔ Submodule.map₂ M (powerSeries M 2) ⊤ := by
  rw [powerSeries_eq_iSup M (by omega), show Finset.Ico 1 3 = {1, 2} from by decide]
  simp [iSup_or, iSup_sup_eq]

/-! ### 4. Two-operator subalgebras, ideals, mixed series, and annihilators -/

/-- A submodule `S : Submodule R A` is a *two-operator subalgebra* for `(M, B)` if it is a
bilinear subalgebra for both `M` and `B`. -/
def IsTwoOpSubalgebra (M B : A →ₗ[R] A →ₗ[R] A) (S : Submodule R A) : Prop :=
  IsBilSubalg M S ∧ IsBilSubalg B S

/-- Definitional unfolding of `PaperLib.LinearMap.IsTwoOpSubalgebra`. -/
theorem isTwoOpSubalgebra_def (M B : A →ₗ[R] A →ₗ[R] A) (S : Submodule R A) :
    IsTwoOpSubalgebra M B S = (IsBilSubalg M S ∧ IsBilSubalg B S) := by rfl

/-- Characterization of `PaperLib.LinearMap.IsTwoOpSubalgebra`. -/
@[simp, grind =] theorem isTwoOpSubalgebra_iff {M B : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A} :
    IsTwoOpSubalgebra M B S ↔ IsBilSubalg M S ∧ IsBilSubalg B S := by rfl

/-- First-operator subalgebra property of a two-operator subalgebra. -/
theorem IsTwoOpSubalgebra.isBilSubalg_left {M B : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A}
    (hS : IsTwoOpSubalgebra M B S) : IsBilSubalg M S := hS.1

/-- Second-operator subalgebra property of a two-operator subalgebra. -/
theorem IsTwoOpSubalgebra.isBilSubalg_right {M B : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A}
    (hS : IsTwoOpSubalgebra M B S) : IsBilSubalg B S := hS.2

/-- Closure under `M` in a two-operator subalgebra. -/
theorem IsTwoOpSubalgebra.mul_mem {M B : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A}
    (hS : IsTwoOpSubalgebra M B S) {x y : A} (hx : x ∈ S) (hy : y ∈ S) : M x y ∈ S :=
  hS.1 x hx y hy

/-- Closure under `B` in a two-operator subalgebra. -/
theorem IsTwoOpSubalgebra.bracket_mem {M B : A →ₗ[R] A →ₗ[R] A} {S : Submodule R A}
    (hS : IsTwoOpSubalgebra M B S) {x y : A} (hx : x ∈ S) (hy : y ∈ S) : B x y ∈ S :=
  hS.2 x hx y hy

/-- A submodule `I : Submodule R A` is a *two-operator ideal* for `(M, B)` if it is a bilinear
ideal for both `M` and `B`. -/
def IsTwoOpIdeal (M B : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  IsBilIdeal M I ∧ IsBilIdeal B I

/-- Definitional unfolding of `PaperLib.LinearMap.IsTwoOpIdeal`. -/
theorem isTwoOpIdeal_def (M B : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsTwoOpIdeal M B I = (IsBilIdeal M I ∧ IsBilIdeal B I) := by rfl

/-- Characterization of `PaperLib.LinearMap.IsTwoOpIdeal`. -/
@[simp, grind =] theorem isTwoOpIdeal_iff {M B : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} :
    IsTwoOpIdeal M B I ↔ IsBilIdeal M I ∧ IsBilIdeal B I := by rfl

/-- First-operator ideal property of a two-operator ideal. -/
theorem IsTwoOpIdeal.isBilIdeal_left {M B : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hI : IsTwoOpIdeal M B I) : IsBilIdeal M I := hI.1

/-- Second-operator ideal property of a two-operator ideal. -/
theorem IsTwoOpIdeal.isBilIdeal_right {M B : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hI : IsTwoOpIdeal M B I) : IsBilIdeal B I := hI.2

/-- Every two-operator ideal is a two-operator subalgebra. -/
theorem IsTwoOpIdeal.isTwoOpSubalgebra {M B : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hI : IsTwoOpIdeal M B I) : IsTwoOpSubalgebra M B I := ⟨hI.1.isBilSubalg, hI.2.isBilSubalg⟩

/-- The zero submodule `⊥` is a two-operator ideal for any `(M, B)`. -/
theorem isTwoOpIdeal_bot (M B : A →ₗ[R] A →ₗ[R] A) : IsTwoOpIdeal M B ⊥ :=
  ⟨isBilIdeal_bot M, isBilIdeal_bot B⟩

/-- The whole module `⊤` is a two-operator ideal for any `(M, B)`. -/
theorem isTwoOpIdeal_top (M B : A →ₗ[R] A →ₗ[R] A) : IsTwoOpIdeal M B ⊤ :=
  ⟨isBilIdeal_top M, isBilIdeal_top B⟩

/-- The mixed power series of two bilinear maps `M, B : A →ₗ[R] A →ₗ[R] A`: `mixedSeries M B 0 = ⊤`,
`mixedSeries M B 1 = ⊤`, and for `n ≥ 2`, the supremum of both `Submodule.map₂ M` and
`Submodule.map₂ B` over all positive partitions `i + j = n`. -/
def mixedSeries (M B : A →ₗ[R] A →ₗ[R] A) : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 =>
    ⨆ i : Fin (n + 1),
      Submodule.map₂ M (mixedSeries M B (i.val + 1)) (mixedSeries M B (n + 1 - i.val)) ⊔
        Submodule.map₂ B (mixedSeries M B (i.val + 1)) (mixedSeries M B (n + 1 - i.val))

/-- Zeroth term `mixedSeries M B 0 = ⊤`. -/
@[simp, grind =] theorem mixedSeries_zero (M B : A →ₗ[R] A →ₗ[R] A) :
    mixedSeries M B 0 = ⊤ := by rw [mixedSeries]

/-- First term `mixedSeries M B 1 = ⊤`. -/
@[simp, grind =] theorem mixedSeries_one (M B : A →ₗ[R] A →ₗ[R] A) :
    mixedSeries M B 1 = ⊤ := by rw [mixedSeries]

/-- Recursive formula for `mixedSeries M B (n + 2)`. -/
theorem mixedSeries_add_two (M B : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    mixedSeries M B (n + 2) =
      ⨆ i : Fin (n + 1),
        Submodule.map₂ M (mixedSeries M B (i.val + 1)) (mixedSeries M B (n + 1 - i.val)) ⊔
          Submodule.map₂ B (mixedSeries M B (i.val + 1)) (mixedSeries M B (n + 1 - i.val)) := by
  rw [mixedSeries]

/-- Characterization of `mixedSeries M B n` for `2 ≤ n` as a supremum over `Finset.Ico 1 n`. -/
theorem mixedSeries_eq_iSup (M B : A →ₗ[R] A →ₗ[R] A) {n : ℕ} (hn : 2 ≤ n) :
    mixedSeries M B n =
      ⨆ i ∈ Finset.Ico 1 n,
        Submodule.map₂ M (mixedSeries M B i) (mixedSeries M B (n - i)) ⊔
          Submodule.map₂ B (mixedSeries M B i) (mixedSeries M B (n - i)) :=
  series_eq_iSup (mixedSeries M B) (fun P Q ↦ Submodule.map₂ M P Q ⊔ Submodule.map₂ B P Q)
    (mixedSeries_add_two M B) hn

private lemma mem_mixedSeries_add_of_mem {M B : A →ₗ[R] A →ₗ[R] A} {i j : ℕ} {z : A}
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hz : z ∈ Submodule.map₂ M (mixedSeries M B i) (mixedSeries M B j) ⊔
      Submodule.map₂ B (mixedSeries M B i) (mixedSeries M B j)) :
    z ∈ mixedSeries M B (i + j) := by
  rw [mixedSeries_eq_iSup M B (by omega)]
  exact le_iSup₂ (f := fun k _ ↦
    Submodule.map₂ M (mixedSeries M B k) (mixedSeries M B (i + j - k)) ⊔
      Submodule.map₂ B (mixedSeries M B k) (mixedSeries M B (i + j - k))) i
    (Finset.mem_Ico.mpr ⟨hi, by omega⟩) ((Nat.add_sub_cancel_left i j).symm ▸ hz)

/-- First-operator products add indices in `PaperLib.LinearMap.mixedSeries`. -/
theorem mul_mem_mixedSeries_add {M B : A →ₗ[R] A →ₗ[R] A} {i j : ℕ} {x y : A}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hx : x ∈ mixedSeries M B i) (hy : y ∈ mixedSeries M B j) :
    M x y ∈ mixedSeries M B (i + j) :=
  mem_mixedSeries_add_of_mem hi hj (Submodule.mem_sup_left (Submodule.apply_mem_map₂ M hx hy))

/-- Second-operator brackets add indices in `PaperLib.LinearMap.mixedSeries`. -/
theorem bracket_mem_mixedSeries_add {M B : A →ₗ[R] A →ₗ[R] A} {i j : ℕ} {x y : A}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hx : x ∈ mixedSeries M B i) (hy : y ∈ mixedSeries M B j) :
    B x y ∈ mixedSeries M B (i + j) :=
  mem_mixedSeries_add_of_mem hi hj (Submodule.mem_sup_right (Submodule.apply_mem_map₂ B hx hy))

/-- Step monotonicity `mixedSeries M B (n + 1) ≤ mixedSeries M B n`. -/
theorem mixedSeries_succ_le (M B : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    mixedSeries M B (n + 1) ≤ mixedSeries M B n :=
  series_succ_le (mixedSeries M B) (fun P Q ↦ Submodule.map₂ M P Q ⊔ Submodule.map₂ B P Q)
    (fun hp hq ↦ sup_le_sup (Submodule.map₂_le_map₂ hp hq) (Submodule.map₂_le_map₂ hp hq))
    (mixedSeries_zero M B) (mixedSeries_one M B) (fun _ ↦ mixedSeries_eq_iSup M B) n

/-- The mixed power series `mixedSeries M B` is antitone on `ℕ`. -/
theorem mixedSeries_antitone (M B : A →ₗ[R] A →ₗ[R] A) : Antitone (mixedSeries M B) :=
  antitone_nat_of_succ_le (mixedSeries_succ_le M B)

/-- Once `mixedSeries M B m = ⊥`, every higher term `mixedSeries M B n` (`m ≤ n`) also vanishes. -/
theorem mixedSeries_eq_bot_of_le {M B : A →ₗ[R] A →ₗ[R] A} {m n : ℕ} (h : m ≤ n)
    (hm : mixedSeries M B m = ⊥) : mixedSeries M B n = ⊥ :=
  eq_bot_iff.mpr (hm ▸ mixedSeries_antitone M B h)

/-- Every term `mixedSeries M B n` is a two-operator ideal for `(M, B)`. -/
theorem mixedSeries_isTwoOpIdeal (M B : A →ₗ[R] A →ₗ[R] A) (n : ℕ) :
    IsTwoOpIdeal M B (mixedSeries M B n) := by
  rcases n with _ | k
  · rw [mixedSeries_zero]; exact isTwoOpIdeal_top M B
  · have h1 : ∀ x : A, x ∈ mixedSeries M B 1 := fun _ ↦ by
      rw [mixedSeries_one]; exact Submodule.mem_top
    refine ⟨fun x y hy ↦ ⟨mixedSeries_succ_le M B (k + 1) (by
        rw [Nat.add_comm (k + 1) 1]; exact mul_mem_mixedSeries_add le_rfl (by omega) (h1 x) hy),
        mixedSeries_succ_le M B (k + 1) (mul_mem_mixedSeries_add (by omega) le_rfl hy (h1 x))⟩,
      fun x y hy ↦ ⟨mixedSeries_succ_le M B (k + 1) (by
        rw [Nat.add_comm (k + 1) 1]; exact bracket_mem_mixedSeries_add le_rfl (by omega) (h1 x) hy),
        mixedSeries_succ_le M B (k + 1) (bracket_mem_mixedSeries_add (by omega) le_rfl hy (h1 x))⟩⟩

/-- Every joint bilinear derivation `D` for `(M, B)` preserves every term `mixedSeries M B n`. -/
theorem IsBilDeriv.map_mixedSeries_le_of_both {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hDM : IsBilDeriv M D) (hDB : IsBilDeriv B D) (n : ℕ) :
    Submodule.map D (mixedSeries M B n) ≤ mixedSeries M B n :=
  series_map_le (mixedSeries M B) (fun P Q ↦ Submodule.map₂ M P Q ⊔ Submodule.map₂ B P Q) D
    (fun hP hQ ↦ by
      rw [Submodule.map_sup]
      exact sup_le_sup (hDM.map_map₂_le hP hQ) (hDB.map_map₂_le hP hQ))
    (mixedSeries_zero M B) (mixedSeries_one M B) (mixedSeries_add_two M B) n

/-- The two-operator annihilator `{z : A | ∀ x, M x z = 0 ∧ M z x = 0 ∧ B x z = 0 ∧ B z x = 0}` of
`(M, B)`, as an `R`-submodule of `A`. -/
def twoOpAnnihilator (M B : A →ₗ[R] A →ₗ[R] A) : Submodule R A where
  carrier := {z : A | ∀ x : A, M x z = 0 ∧ M z x = 0 ∧ B x z = 0 ∧ B z x = 0}
  zero_mem' x := by simp
  add_mem' {a b} ha hb x := by
    obtain ⟨ha1, ha2, ha3, ha4⟩ := ha x; obtain ⟨hb1, hb2, hb3, hb4⟩ := hb x
    simp [ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4]
  smul_mem' r a ha x := by obtain ⟨ha1, ha2, ha3, ha4⟩ := ha x; simp [ha1, ha2, ha3, ha4]

/-- Definitional carrier equality for `PaperLib.LinearMap.twoOpAnnihilator`. -/
theorem twoOpAnnihilator_def (M B : A →ₗ[R] A →ₗ[R] A) :
    (twoOpAnnihilator M B : Set A) =
      {z : A | ∀ x : A, M x z = 0 ∧ M z x = 0 ∧ B x z = 0 ∧ B z x = 0} := by rfl

/-- Membership characterization for `PaperLib.LinearMap.twoOpAnnihilator`. -/
@[grind =] theorem mem_twoOpAnnihilator_iff {M B : A →ₗ[R] A →ₗ[R] A} {z : A} :
    z ∈ twoOpAnnihilator M B ↔ ∀ x : A, M x z = 0 ∧ M z x = 0 ∧ B x z = 0 ∧ B z x = 0 := by
  rfl

/-- The two-operator annihilator `twoOpAnnihilator M B` is a two-operator ideal for `(M, B)`. -/
theorem twoOpAnnihilator_isTwoOpIdeal (M B : A →ₗ[R] A →ₗ[R] A) :
    IsTwoOpIdeal M B (twoOpAnnihilator M B) := by
  refine ⟨fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
  · obtain ⟨h1, h2, _, _⟩ := mem_twoOpAnnihilator_iff.mp hy x
    rw [h1, h2]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · obtain ⟨_, _, h3, h4⟩ := mem_twoOpAnnihilator_iff.mp hy x
    rw [h3, h4]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- Every joint bilinear derivation `D` for `(M, B)` leaves `twoOpAnnihilator M B` invariant. -/
theorem map_twoOpAnnihilator_le_of_isBilDeriv {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hDM : IsBilDeriv M D) (hDB : IsBilDeriv B D) :
    Submodule.map D (twoOpAnnihilator M B) ≤ twoOpAnnihilator M B := by
  rintro _ ⟨z, hz, rfl⟩ x
  obtain ⟨h1, h2, h3, h4⟩ := mem_twoOpAnnihilator_iff.mp hz x
  obtain ⟨h1d, h2d, h3d, h4d⟩ := mem_twoOpAnnihilator_iff.mp hz (D x)
  have hMx := hDM.map_mul x z; rw [h1, map_zero, h1d, zero_add] at hMx
  have hMz := hDM.map_mul z x; rw [h2, map_zero, h2d, add_zero] at hMz
  have hBx := hDB.map_mul x z; rw [h3, map_zero, h3d, zero_add] at hBx
  have hBz := hDB.map_mul z x; rw [h4, map_zero, h4d, add_zero] at hBz
  exact ⟨hMx.symm, hMz.symm, hBx.symm, hBz.symm⟩

/-- If `mixedSeries M B (k + 1) = ⊥` for `1 ≤ k`, then `mixedSeries M B k` is contained in
`twoOpAnnihilator M B`. -/
theorem mixedSeries_le_twoOpAnnihilator_of_succ_eq_bot {M B : A →ₗ[R] A →ₗ[R] A} {k : ℕ}
    (hk : 1 ≤ k) (hbot : mixedSeries M B (k + 1) = ⊥) :
    mixedSeries M B k ≤ twoOpAnnihilator M B := by
  intro z hz x
  have h1 : x ∈ mixedSeries M B 1 := by rw [mixedSeries_one]; exact Submodule.mem_top
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hbot, Nat.add_comm] using mul_mem_mixedSeries_add le_rfl hk h1 hz
  · simpa [hbot] using mul_mem_mixedSeries_add hk le_rfl hz h1
  · simpa [hbot, Nat.add_comm] using bracket_mem_mixedSeries_add le_rfl hk h1 hz
  · simpa [hbot] using bracket_mem_mixedSeries_add hk le_rfl hz h1

end BilinearSeries

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

private def nilProdBil : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y i ↦ if i = 1 then x 0 * y 0 else 0)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun r x y ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun r x y ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

private def nilProdDeriv : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x i := if i = 1 then 2 * x 1 else x 0
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_left_comm]

/-- Non-nilpotency witness: over any nontrivial commutative ring `R`,
`powerSeries (LinearMap.mul R R) n` is nontrivial for every `n : ℕ`. -/
theorem powerSeries_mul_ne_bot (n : ℕ) : powerSeries (LinearMap.mul R R) n ≠ ⊥ := by
  have h1 : ∀ k : ℕ, (1 : R) ∈ powerSeries (LinearMap.mul R R) k := by
    intro k; induction k with
    | zero => rw [powerSeries_zero]; exact Submodule.mem_top
    | succ k ih =>
      rcases k with _ | k
      · rw [powerSeries_one]; exact Submodule.mem_top
      · have hone : (1 : R) ∈ powerSeries (LinearMap.mul R R) 1 := by
          rw [powerSeries_one]; exact Submodule.mem_top
        simpa using apply_mem_powerSeries_add (M := LinearMap.mul R R)
          (by omega : 1 ≤ k + 1) le_rfl ih hone
  intro hbot; exact one_ne_zero (α := R) (by simpa [hbot] using h1 n)

/-- Nilpotency witness: over any nontrivial commutative ring `R`, there exists a bilinear product on
`Fin 2 → R` whose second power-series term is nonzero while its third term vanishes. -/
theorem exists_powerSeries_two_ne_bot_and_three_eq_bot :
    ∃ M : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R),
      powerSeries M 2 ≠ ⊥ ∧ powerSeries M 3 = ⊥ := by
  refine ⟨nilProdBil R, ?_, ?_⟩
  · intro hbot
    let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
    have he : nilProdBil R e₀ e₀ ∈ powerSeries (nilProdBil R) 2 := by
      rw [powerSeries_two]; exact Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at he
    have h1 : (nilProdBil R e₀ e₀) 1 = 0 := congrFun he 1; simp [nilProdBil, e₀] at h1
  · have h2le : powerSeries (nilProdBil R) 2 ≤ LinearMap.ker (LinearMap.proj (0 : Fin 2)) := by
      rw [powerSeries_two, Submodule.map₂_le]; intro x _ y _; simp [nilProdBil, LinearMap.mem_ker]
    rw [powerSeries_three_eq_sup, eq_bot_iff]
    refine sup_le ?_ ?_
    · rw [Submodule.map₂_le]; intro x _ y hy
      have hy0 : y 0 = 0 := by simpa [LinearMap.mem_ker] using h2le hy
      rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [nilProdBil, hy0]
    · rw [Submodule.map₂_le]; intro x hx y _
      have hx0 : x 0 = 0 := by simpa [LinearMap.mem_ker] using h2le hx
      rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [nilProdBil, hx0]

/-- Positive and negative `IsBilDeriv` witnesses over any nontrivial commutative ring `R`:
`nilProdBil R` admits a nonzero bilinear derivation, whereas `LinearMap.id` is not a bilinear
derivation for `LinearMap.mul R R`. -/
theorem exists_isBilDeriv_ne_zero_and_not_isBilDeriv_id :
    (∃ (M : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R))
        (D : (Fin 2 → R) →ₗ[R] (Fin 2 → R)), D ≠ 0 ∧ IsBilDeriv M D) ∧
      ¬ IsBilDeriv (LinearMap.mul R R) (LinearMap.id : R →ₗ[R] R) := by
  refine ⟨⟨nilProdBil R, nilProdDeriv R, ?_, ?_⟩, ?_⟩
  · intro h0
    let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
    have h1 : nilProdDeriv R e₀ 0 = 0 := by rw [h0]; rfl
    simp [nilProdDeriv, e₀] at h1
  · intro x y; ext i; fin_cases i <;> simp [nilProdBil, nilProdDeriv, two_mul]
  · intro h
    have h1 := h.map_mul 1 1; simp only [LinearMap.mul_apply', LinearMap.id_apply, mul_one] at h1
    exact one_ne_zero (α := R) (by calc (1 : R) = (1 + 1) - 1 := by abel
      _ = 1 - 1 := by rw [← h1]
      _ = 0 := sub_self 1)

end Witnesses

end PaperLib.LinearMap
