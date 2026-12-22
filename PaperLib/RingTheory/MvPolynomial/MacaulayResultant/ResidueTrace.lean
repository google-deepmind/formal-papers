module

public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.FormalQuotient
public import PaperLib.RingTheory.MvPowerSeries.AffineLagrangeInversion
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.RingTheory.MvPowerSeries.RowDifferentialLagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Algebraic Residue-Trace Formula for Formal Power-Series Quotients

Establishes the algebraic residue-trace formula connecting the trace of multiplication on the
deformed formal power-series quotient
$K[[t]][z_0, \dots, z_{m-1}] / (z_0^k - t G_0(z), \dots, z_{m-1}^k - t G_{m-1}(z))$
over a characteristic-zero field $K$ to the constant Laurent coefficient of the normalized
Jacobian determinant times the deformed denominator product.

The proof embeds $K[[t]][z]$ into $K[z^{\pm 1}][[t]]$, defines the $K[[t]]$-linear residue
functional extracting $[z^{-\mathbf{1}}]$ against $\prod_i (z_i^k - t G_i(z))^{-1}$, builds the
$m \times m$ Bézoutian matrix whose determinant restricts on the diagonal to the Jacobian
determinant and reproduces multiplication modulo `formalQuotIdeal k G` up to a scalar power
series $c(t) \in K[[t]]$, scales the Jacobian determinant, and evaluates
`MvPowerSeries.rowDiffOp_affineLagrange` at $a = 0$ to conclude $c(t) = 1$.

All proofs use only standard Lean axioms.

## Main declarations

* `MvPolynomial.normalizedJacobianDet`, `MvPolynomial.normalizedJacobianDet_def`.
* `MvPolynomial.deformDenomProd`, `MvPolynomial.deformDenomProd_def`.
* `MvPolynomial.trace_formalQuotMulMatrix_eq_laurentConstCoeff`.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

namespace MvPolynomial

public section

/-! ### 1. Public definitions -/

/-- Normalized deformed Jacobian determinant
$\det\!\bigl(\delta_{ij} - t k^{-1} z_j z_i^{-k} \partial_{z_j} G_i(z)\bigr)$
in `PowerSeries (AddMonoidAlgebra K (Fin m → ℤ))`. -/
noncomputable def normalizedJacobianDet {K : Type*} [Field K] {m : ℕ} (k : ℕ)
    (G : Fin m → MvPolynomial (Fin m) K) :
    PowerSeries (AddMonoidAlgebra K (Fin m → ℤ)) :=
  (Matrix.of fun i j : Fin m ↦
    (if i = j then (1 : PowerSeries (AddMonoidAlgebra K (Fin m → ℤ))) else 0) -
      PowerSeries.X * PowerSeries.C ((k : K)⁻¹ •
        (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
          MvPowerSeries.mvPolyToLaurent (MvPolynomial.pderiv j (G i))))).det

theorem normalizedJacobianDet_def {K : Type*} [Field K] {m : ℕ} (k : ℕ)
    (G : Fin m → MvPolynomial (Fin m) K) :
    normalizedJacobianDet k G =
      (Matrix.of fun i j : Fin m ↦
        (if i = j then (1 : PowerSeries (AddMonoidAlgebra K (Fin m → ℤ))) else 0) -
          PowerSeries.X * PowerSeries.C ((k : K)⁻¹ •
            (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
              MvPowerSeries.mvPolyToLaurent (MvPolynomial.pderiv j (G i))))).det := by
  unfold normalizedJacobianDet; rfl

/-- Deformed formal denominator product
$\prod_{i=0}^{m-1} (1 - t G_i(z) z_i^{-k})^{-1}$
in `PowerSeries (AddMonoidAlgebra K (Fin m → ℤ))`. -/
noncomputable def deformDenomProd {K : Type*} [Field K] {m : ℕ} (k : ℕ)
    (G : Fin m → MvPolynomial (Fin m) K) :
    PowerSeries (AddMonoidAlgebra K (Fin m → ℤ)) :=
  ∏ i : Fin m, Ring.inverse (1 - PowerSeries.X * PowerSeries.C
    (MvPowerSeries.mvPolyToLaurent (G i) *
      AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1))

theorem deformDenomProd_def {K : Type*} [Field K] {m : ℕ} (k : ℕ)
    (G : Fin m → MvPolynomial (Fin m) K) :
    deformDenomProd k G =
      ∏ i : Fin m, Ring.inverse (1 - PowerSeries.X * PowerSeries.C
        (MvPowerSeries.mvPolyToLaurent (G i) *
          AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1)) := by
  unfold deformDenomProd; rfl

private abbrev LaurentAlg (K : Type*) [Semiring K] (m : ℕ) := AddMonoidAlgebra K (Fin m → ℤ)

private abbrev LaurentPS (K : Type*) [Semiring K] (m : ℕ) := PowerSeries (LaurentAlg K m)

private abbrev PolyPS (K : Type*) [CommSemiring K] (m : ℕ) := MvPolynomial (Fin m) (PowerSeries K)

private abbrev BiPoly (R : Type*) [CommSemiring R] (m : ℕ) :=
  MvPolynomial (Fin m) (MvPolynomial (Fin m) R)

/-! ### 2. Laurent embedding, formal inverses, and residue functional -/

section LaurentResidue

variable {K : Type*} [CommRing K] {m : ℕ}

private noncomputable def defPoly (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) (i : Fin m) :
    PolyPS K m :=
  (X i : PolyPS K m) ^ k - C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i)

private noncomputable def toLaurentPS : PolyPS K m →+* LaurentPS K m :=
  MvPolynomial.eval₂Hom
    (PowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := Fin m → ℤ) (R := K)))
    (fun i ↦ PowerSeries.C (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1))

private lemma toLaurentPS_C (s : PowerSeries K) : toLaurentPS (m := m) (C s) =
    PowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := Fin m → ℤ) (R := K)) s := by
  simp [toLaurentPS]

private lemma toLaurentPS_X (i : Fin m) : toLaurentPS (m := m) (X i : PolyPS K m) =
    PowerSeries.C (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1) := by simp [toLaurentPS]

private lemma toLaurentPS_map_C (p : MvPolynomial (Fin m) K) :
    toLaurentPS (MvPolynomial.map PowerSeries.C p) =
      PowerSeries.C (MvPowerSeries.mvPolyToLaurent p) :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext
    (f := toLaurentPS.comp (MvPolynomial.map PowerSeries.C))
    (g := PowerSeries.C.comp MvPowerSeries.mvPolyToLaurent.toRingHom)
    (fun _ ↦ by simp [toLaurentPS_C])
    (fun _ ↦ by simp [toLaurentPS_X, MvPowerSeries.mvPolyToLaurent_X])) p

private lemma ama_coeff_finset_sum {R M ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → AddMonoidAlgebra R M) (e : M) : (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

private lemma single_pow_eq (e : Fin m → ℤ) (n : ℕ) :
    (AddMonoidAlgebra.single e (1 : K)) ^ n = AddMonoidAlgebra.single (n • e) (1 : K) := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]

private lemma prod_C_single_eq {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℤ) :
    ∏ i ∈ s, PowerSeries.C (AddMonoidAlgebra.single (f i) (1 : K)) =
      PowerSeries.C (AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : K)) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← AddMonoidAlgebra.one_def, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← map_mul,
      AddMonoidAlgebra.single_mul_single, one_mul]

private noncomputable def denomFactor (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) (i : Fin m) :
    LaurentPS K m :=
  1 - PowerSeries.X * PowerSeries.C
    (MvPowerSeries.mvPolyToLaurent (G i) * AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1)

private noncomputable def hInv (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) (i : Fin m) :
    LaurentPS K m :=
  PowerSeries.C (AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1) *
    Ring.inverse (denomFactor k G i)

private lemma toLaurentPS_defPoly_mul_hInv (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K)
    (i : Fin m) : toLaurentPS (defPoly k G i) * hInv k G i = 1 := by
  have hu : IsUnit (denomFactor k G i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [denomFactor]
  have hfac : toLaurentPS (defPoly k G i) *
      PowerSeries.C (AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1) =
      denomFactor k G i := by
    simp only [defPoly, denomFactor, map_sub, map_pow, map_mul, toLaurentPS_X, toLaurentPS_C,
      toLaurentPS_map_C, PowerSeries.map_X]
    rw [← map_pow, single_pow_eq, sub_mul, ← map_mul, AddMonoidAlgebra.single_mul_single,
      add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def, map_one, mul_assoc, ← map_mul]
  rw [hInv, ← mul_assoc, hfac, Ring.mul_inverse_cancel _ hu]

private noncomputable def laurentCoeff (e : Fin m → ℤ) (f : LaurentPS K m) : PowerSeries K :=
  PowerSeries.mk fun d ↦ (PowerSeries.coeff d f).coeff e

private lemma coeff_laurentCoeff (e : Fin m → ℤ) (f : LaurentPS K m) (d : ℕ) :
    PowerSeries.coeff d (laurentCoeff e f) = (PowerSeries.coeff d f).coeff e := by
  simp [laurentCoeff]

private lemma laurentCoeff_singleZero_mul (e : Fin m → ℤ) (c : PowerSeries K) (f : LaurentPS K m) :
    laurentCoeff e
      (PowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := Fin m → ℤ) (R := K)) c * f) =
      c * laurentCoeff e f := by
  ext d
  rw [coeff_laurentCoeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ama_coeff_finset_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_map, coeff_laurentCoeff]
  change (AddMonoidAlgebra.single (0 : Fin m → ℤ) (PowerSeries.coeff p.1 c) *
    PowerSeries.coeff p.2 f).coeff e = PowerSeries.coeff p.1 c * (PowerSeries.coeff p.2 f).coeff e
  conv_lhs => rw [← zero_add e]
  rw [AddMonoidAlgebra.coeff_single_mul_add]

private lemma laurentCoeff_C_single_mul (e₁ e₂ : Fin m → ℤ) (f : LaurentPS K m) :
    laurentCoeff (e₁ + e₂) (PowerSeries.C (AddMonoidAlgebra.single e₁ 1) * f) =
      laurentCoeff e₂ f := by
  ext d; rw [coeff_laurentCoeff, coeff_laurentCoeff, PowerSeries.coeff_C_mul]
  change (AddMonoidAlgebra.single e₁ (1 : K) * PowerSeries.coeff d f).coeff (e₁ + e₂) = _
  rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul]

private def negOnes (m : ℕ) : Fin m → ℤ := fun _ ↦ -1

private noncomputable def resForm (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) :
    PolyPS K m →ₗ[PowerSeries K] PowerSeries K where
  toFun p := laurentCoeff (negOnes m) (toLaurentPS p * ∏ i : Fin m, hInv k G i)
  map_add' p q := by rw [map_add, add_mul]; ext d; simp [coeff_laurentCoeff]
  map_smul' c p := by
    simp only [smul_eq_C_mul, map_mul, toLaurentPS_C, mul_assoc,
      laurentCoeff_singleZero_mul, RingHom.id_apply, smul_eq_mul]

/-! ### 3. Support-predicate machinery and vanishing lemmas -/

private def CoeffSuppIn (S : Set (Fin m → ℤ)) (a : LaurentAlg K m) : Prop :=
  ∀ e, e ∉ S → a.coeff e = 0

private def PSSuppIn (S : Set (Fin m → ℤ)) (f : LaurentPS K m) : Prop :=
  ∀ d, CoeffSuppIn S (PowerSeries.coeff d f)

private lemma coeffSuppIn_single {S : Set (Fin m → ℤ)} {e : Fin m → ℤ} (he : e ∈ S) (r : K) :
    CoeffSuppIn S (AddMonoidAlgebra.single e r) :=
  fun e' he' ↦ by simp [show e ≠ e' from fun h ↦ he' (h ▸ he)]

private lemma coeffSuppIn_mul {S₁ S₂ S₃ : Set (Fin m → ℤ)} (hadd : ∀ x ∈ S₁, ∀ y ∈ S₂, x + y ∈ S₃)
    {a b : LaurentAlg K m} (ha : CoeffSuppIn S₁ a) (hb : CoeffSuppIn S₂ b) :
    CoeffSuppIn S₃ (a * b) := fun e he ↦ by
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
  have hxS : x ∈ S₁ := by by_contra h; exact (Finsupp.mem_support_iff.mp hx) (ha x h)
  have hyS : y ∈ S₂ := by by_contra h; exact (Finsupp.mem_support_iff.mp hy) (hb y h)
  simp [show x + y ≠ e from fun h ↦ he (h ▸ hadd x hxS y hyS)]

private lemma psSuppIn_C {S : Set (Fin m → ℤ)} {a : LaurentAlg K m} (ha : CoeffSuppIn S a) :
    PSSuppIn S (PowerSeries.C a) := fun d ↦ by
  cases d with
  | zero => simpa using ha
  | succ _ => intro _ _; simp

private lemma psSuppIn_mul {S₁ S₂ S₃ : Set (Fin m → ℤ)} (hadd : ∀ x ∈ S₁, ∀ y ∈ S₂, x + y ∈ S₃)
    {f g : LaurentPS K m} (hf : PSSuppIn S₁ f) (hg : PSSuppIn S₂ g) : PSSuppIn S₃ (f * g) :=
  fun d e he ↦ by
    rw [PowerSeries.coeff_mul, ama_coeff_finset_sum]
    exact Finset.sum_eq_zero fun p _ ↦ coeffSuppIn_mul hadd (hf p.1) (hg p.2) e he

private lemma psSuppIn_prod {ι : Type*} (M : AddSubmonoid (Fin m → ℤ)) (s : Finset ι)
    (f : ι → LaurentPS K m) (hf : ∀ i ∈ s, PSSuppIn (M : Set (Fin m → ℤ)) (f i)) :
    PSSuppIn (M : Set (Fin m → ℤ)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, ← map_one PowerSeries.C, AddMonoidAlgebra.one_def]
    exact psSuppIn_C (coeffSuppIn_single M.zero_mem 1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact psSuppIn_mul (fun _ hx _ hy ↦ M.add_mem hx hy) (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma psSuppIn_inverse_one_sub_X_mul (M : AddSubmonoid (Fin m → ℤ)) {g : LaurentPS K m}
    (hg : PSSuppIn (M : Set (Fin m → ℤ)) g) :
    PSSuppIn (M : Set (Fin m → ℤ)) (Ring.inverse (1 - PowerSeries.X * g)) := by
  set u := Ring.inverse (1 - PowerSeries.X * g)
  have hu_eq : u = 1 + PowerSeries.X * (g * u) := by
    have hmul : (1 - PowerSeries.X * g) * u = 1 :=
      Ring.mul_inverse_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp)
    calc u = (1 - PowerSeries.X * g) * u + PowerSeries.X * (g * u) := by ring
      _ = 1 + PowerSeries.X * (g * u) := by rw [hmul]
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      rw [hu_eq, map_add, PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_zero_one,
        AddMonoidAlgebra.one_def]; exact coeffSuppIn_single M.zero_mem 1
    | succ d =>
      intro e he
      rw [hu_eq, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero d)), zero_add,
        PowerSeries.coeff_mul, ama_coeff_finset_sum]
      exact Finset.sum_eq_zero fun p hp ↦ coeffSuppIn_mul (fun _ hx _ hy ↦ M.add_mem hx hy)
        (hg p.1) (ih p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)) e he

private def nonnegCoordSubmonoid (m : ℕ) (i : Fin m) : AddSubmonoid (Fin m → ℤ) where
  carrier := {e | 0 ≤ e i}
  add_mem' {a b} ha hb := add_nonneg (show 0 ≤ a i from ha) (show 0 ≤ b i from hb)
  zero_mem' := by change (0 : ℤ) ≤ (0 : Fin m → ℤ) i; simp

private lemma psSuppIn_toLaurentPS_nonneg (i : Fin m) (p : PolyPS K m) :
    PSSuppIn (nonnegCoordSubmonoid m i : Set (Fin m → ℤ)) (toLaurentPS p) := by
  induction p using MvPolynomial.induction_on with
  | C s =>
    rw [toLaurentPS_C]; intro d; rw [PowerSeries.coeff_map]
    exact coeffSuppIn_single (nonnegCoordSubmonoid m i).zero_mem (PowerSeries.coeff d s)
  | add _ _ hp hq => intro d e he; rw [map_add, map_add]; simp [hp d e he, hq d e he]
  | mul_X _ j hp =>
    rw [map_mul, toLaurentPS_X]
    refine psSuppIn_mul (fun _ hx _ hy ↦ (nonnegCoordSubmonoid m i).add_mem hx hy) hp
      (psSuppIn_C (coeffSuppIn_single ?_ 1))
    change (0 : ℤ) ≤ (Pi.single j (1 : ℤ) : Fin m → ℤ) i
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne (Ne.symm hji)]

private lemma resForm_eq_zero_of_mem_formalQuotIdeal (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K)
    {p : PolyPS K m} (hp : p ∈ formalQuotIdeal k G) : resForm k G p = 0 := by
  have hgen : ∀ (q : PolyPS K m) (i : Fin m), resForm k G (q * defPoly k G i) = 0 := fun q i ↦ by
    change laurentCoeff (negOnes m) (toLaurentPS (q * defPoly k G i) * ∏ r : Fin m, hInv k G r) = 0
    rw [map_mul, ← Finset.mul_prod_erase Finset.univ (fun r ↦ hInv k G r) (Finset.mem_univ i),
      show toLaurentPS q * toLaurentPS (defPoly k G i) *
        (hInv k G i * ∏ r ∈ Finset.univ.erase i, hInv k G r) =
        toLaurentPS q * (toLaurentPS (defPoly k G i) * hInv k G i) *
          ∏ r ∈ Finset.univ.erase i, hInv k G r by ring, toLaurentPS_defPoly_mul_hInv, mul_one]
    set M := nonnegCoordSubmonoid m i
    have hsupp : PSSuppIn (M : Set (Fin m → ℤ))
        (toLaurentPS q * ∏ r ∈ Finset.univ.erase i, hInv k G r) := by
      refine psSuppIn_mul (fun _ hx _ hy ↦ M.add_mem hx hy) (psSuppIn_toLaurentPS_nonneg i q)
        (psSuppIn_prod M _ _ fun r hr ↦ ?_)
      have hshift : CoeffSuppIn (M : Set (Fin m → ℤ))
          (AddMonoidAlgebra.single (-(k • Pi.single r (1 : ℤ))) (1 : K)) :=
        coeffSuppIn_single (by
          change (0 : ℤ) ≤ (-(k • Pi.single r (1 : ℤ)) : Fin m → ℤ) i
          simp [Pi.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hr))]) 1
      have hGr : CoeffSuppIn (M : Set (Fin m → ℤ)) (MvPowerSeries.mvPolyToLaurent (G r)) := by
        simpa [toLaurentPS_map_C] using
          psSuppIn_toLaurentPS_nonneg i (MvPolynomial.map PowerSeries.C (G r)) 0
      exact psSuppIn_mul (fun _ hx _ hy ↦ M.add_mem hx hy) (psSuppIn_C hshift)
        (psSuppIn_inverse_one_sub_X_mul M (psSuppIn_C
          (coeffSuppIn_mul (fun _ hx _ hy ↦ M.add_mem hx hy) hGr hshift)))
    ext d; rw [coeff_laurentCoeff, map_zero]
    exact hsupp d (negOnes m) (by change ¬ ((0 : ℤ) ≤ (negOnes m) i); simp [negOnes])
  have hall : ∀ q : PolyPS K m, resForm k G (q * p) = 0 := by
    rw [formalQuotIdeal_def] at hp
    refine Submodule.span_induction (p := fun x _ ↦ ∀ q, resForm k G (q * x) = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩ q; exact hgen q i
    · intro q; simp
    · intro _ _ _ _ hx hy q; rw [mul_add, map_add, hx, hy, add_zero]
    · intro r _ _ hx q; change resForm k G (q * (r * _)) = 0; rw [← mul_assoc]; exact hx (q * r)
  simpa using hall 1

/-! ### 4. Degree vanishing of `resForm` -/

private def sumLeSet (m : ℕ) (B : ℤ) : Set (Fin m → ℤ) := {e | ∑ i : Fin m, e i ≤ B}

private lemma sumLeSet_add {B₁ B₂ B₃ : ℤ} (hB : B₁ + B₂ ≤ B₃) {x y : Fin m → ℤ}
    (hx : x ∈ sumLeSet m B₁) (hy : y ∈ sumLeSet m B₂) : x + y ∈ sumLeSet m B₃ := by
  change ∑ i : Fin m, (x + y) i ≤ B₃; simp only [Pi.add_apply, Finset.sum_add_distrib]
  linarith [show ∑ i : Fin m, x i ≤ B₁ from hx, show ∑ i : Fin m, y i ≤ B₂ from hy]

private def nonposSumSubmonoid (m : ℕ) : AddSubmonoid (Fin m → ℤ) where
  carrier := sumLeSet m 0
  add_mem' ha hb := sumLeSet_add (by norm_num) ha hb
  zero_mem' := by simp [sumLeSet]

private lemma totalDegree_map_C_le (p : MvPolynomial (Fin m) K) :
    (MvPolynomial.map PowerSeries.C p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun α hα ↦ Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) ?_
  rw [mem_support_iff, coeff_map] at hα
  exact mem_support_iff.mpr fun h0 ↦ hα (by rw [h0, map_zero])

private lemma psSuppIn_toLaurentPS_deg (p : PolyPS K m) :
    PSSuppIn (sumLeSet m (p.totalDegree : ℤ)) (toLaurentPS p) := by
  intro d e he; conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, ama_coeff_finset_sum]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hmon : toLaurentPS (monomial α (p.coeff α)) =
      PowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := Fin m → ℤ) (R := K)) (p.coeff α) *
        PowerSeries.C (AddMonoidAlgebra.single (fun i ↦ (α i : ℤ)) 1) := by
    rw [monomial_eq, map_mul, toLaurentPS_C, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      map_prod]; congr 1
    simp_rw [map_pow, toLaurentPS_X, ← map_pow, single_pow_eq]
    rw [prod_C_single_eq]; congr 2; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hmon, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
  change (AddMonoidAlgebra.single (0 : Fin m → ℤ) (PowerSeries.coeff d (p.coeff α)) *
    AddMonoidAlgebra.single (fun i ↦ (α i : ℤ)) 1).coeff e = 0
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  refine coeffSuppIn_single ?_ _ e he
  change ∑ i : Fin m, (α i : ℤ) ≤ (p.totalDegree : ℤ)
  have hle : ∑ i : Fin m, α i ≤ p.totalDegree := by
    simpa [MvPolynomial.totalDegree, Finsupp.sum_fintype] using
      Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) hα
  exact_mod_cast hle

private lemma resForm_eq_zero_of_totalDegree_add_lt {k : ℕ}
    {G : Fin m → MvPolynomial (Fin m) K} (hG : ∀ i, (G i).totalDegree ≤ k)
    {p : PolyPS K m} (hp : p.totalDegree + m < m * k) : resForm k G p = 0 := by
  change laurentCoeff (negOnes m) (toLaurentPS p * ∏ i : Fin m, hInv k G i) = 0
  have hprod : ∏ i : Fin m, hInv k G i =
      PowerSeries.C (AddMonoidAlgebra.single (fun _ ↦ -(k : ℤ)) (1 : K)) *
        ∏ i : Fin m, Ring.inverse (denomFactor k G i) := by
    simp only [hInv, Finset.prod_mul_distrib]; congr 1
    rw [prod_C_single_eq]; congr 2; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hprod, ← mul_assoc]
  have hinv_supp : PSSuppIn (nonposSumSubmonoid m : Set (Fin m → ℤ))
      (∏ i : Fin m, Ring.inverse (denomFactor k G i)) := by
    refine psSuppIn_prod (nonposSumSubmonoid m) Finset.univ _ fun i _ ↦
      psSuppIn_inverse_one_sub_X_mul (nonposSumSubmonoid m) (psSuppIn_C ?_)
    have hG_deg : CoeffSuppIn (sumLeSet m (k : ℤ)) (MvPowerSeries.mvPolyToLaurent (G i)) := by
      have h0 := psSuppIn_toLaurentPS_deg (MvPolynomial.map PowerSeries.C (G i)) 0
      rw [toLaurentPS_map_C, PowerSeries.coeff_zero_C] at h0
      refine fun e he ↦ h0 e fun hle ↦ he ((show ∑ j : Fin m, e j ≤ _ from hle).trans ?_)
      exact_mod_cast (totalDegree_map_C_le (G i)).trans (hG i)
    refine coeffSuppIn_mul (fun _ hx _ hy ↦ sumLeSet_add (B₂ := -(k : ℤ)) (by linarith) hx hy)
      hG_deg (coeffSuppIn_single (by
        change ∑ j : Fin m, (-(k • Pi.single i (1 : ℤ)) : Fin m → ℤ) j ≤ -(k : ℤ)
        simp [Pi.single_apply]) 1)
  have hleft : PSSuppIn (sumLeSet m ((p.totalDegree : ℤ) - (m * k : ℤ)))
      (toLaurentPS p * PowerSeries.C (AddMonoidAlgebra.single (fun _ ↦ -(k : ℤ)) (1 : K))) :=
    psSuppIn_mul (fun _ hx _ hy ↦ sumLeSet_add (B₂ := -(m * k : ℤ)) (by linarith) hx hy)
      (psSuppIn_toLaurentPS_deg p)
      (psSuppIn_C (coeffSuppIn_single (by change ∑ _ : Fin m, -(k : ℤ) ≤ -(m * k : ℤ); simp) 1))
  have htot := psSuppIn_mul (fun _ hx _ hy ↦ sumLeSet_add (B₃ := (p.totalDegree : ℤ) - (m * k : ℤ))
    (by linarith) hx hy) hleft hinv_supp
  ext d; rw [coeff_laurentCoeff, map_zero]
  refine htot d (negOnes m) ?_
  change ¬ (∑ _ : Fin m, (-1 : ℤ) ≤ (p.totalDegree : ℤ) - (m * k : ℤ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]; omega

end LaurentResidue

/-! ### 5. Bézoutian difference quotients and bi-degree bounds -/

section Bezoutian

variable {R : Type*} [CommRing R] {m : ℕ}

private lemma sub_mul_geom_sum₂ (u v : R) (n : ℕ) :
    (u - v) * ∑ a ∈ Finset.range n, u ^ a * v ^ (n - 1 - a) = u ^ n - v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have htail : ∑ a ∈ Finset.range n, u ^ a * v ^ (n - a) =
        v * ∑ a ∈ Finset.range n, u ^ a * v ^ (n - 1 - a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have := Finset.mem_range.mp ha; rw [show n - a = (n - 1 - a) + 1 by omega, pow_succ]; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [htail, show (u - v) * (v * ∑ a ∈ Finset.range n, u ^ a * v ^ (n - 1 - a)) =
        v * ((u - v) * ∑ a ∈ Finset.range n, u ^ a * v ^ (n - 1 - a)) by ring, ih]; ring

private lemma fin_sum_telescope {A : Type*} [AddCommGroup A] {n : ℕ} (T : Fin (n + 1) → A) :
    ∑ j : Fin n, (T j.castSucc - T j.succ) = T 0 - T (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun r ↦ T r.castSucc), Fin.castSucc_zero]
    change T 0 - T (Fin.last n).castSucc + (T (Fin.last n).castSucc - T (Fin.last (n + 1))) = _
    abel

private noncomputable def diffQuotMonomial (j : Fin m) (α : Fin m →₀ ℕ) : BiPoly R m :=
  (∏ l ∈ Finset.univ.filter (· < j), (X l : BiPoly R m) ^ α l) *
    (∑ a ∈ Finset.range (α j), C (X j ^ a) * (X j : BiPoly R m) ^ (α j - 1 - a)) *
    (∏ l ∈ Finset.univ.filter (j < ·), C ((X l : MvPolynomial (Fin m) R) ^ α l))

private noncomputable def diffQuot (j : Fin m) (f : MvPolynomial (Fin m) R) : BiPoly R m :=
  ∑ α ∈ f.support, C (C (f.coeff α)) * diffQuotMonomial j α

private lemma sum_sub_mul_diffQuotMonomial (α : Fin m →₀ ℕ) :
    ∑ j : Fin m, (C (X j : MvPolynomial (Fin m) R) - X j) * diffQuotMonomial j α =
      C (monomial α (1 : R)) - MvPolynomial.map C (monomial α (1 : R)) := by
  let A : Fin m → BiPoly R m := fun l ↦ C (X l ^ α l)
  let B : Fin m → BiPoly R m := fun l ↦ X l ^ α l
  let T : Fin (m + 1) → BiPoly R m := fun r ↦
    (∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.val < r.val), B l) *
      (∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ r.val ≤ l.val), A l)
  have hterm : ∀ j : Fin m, (C (X j : MvPolynomial (Fin m) R) - X j) * diffQuotMonomial j α =
      T j.castSucc - T j.succ := fun j ↦ by
    rw [diffQuotMonomial]
    have hgeom : (C (X j : MvPolynomial (Fin m) R) - X j) *
        ∑ a ∈ Finset.range (α j), C (X j ^ a) * (X j : BiPoly R m) ^ (α j - 1 - a) =
        A j - B j := by
      simp_rw [map_pow]
      simpa [A, B, map_pow] using sub_mul_geom_sum₂ (C (X j : MvPolynomial (Fin m) R)) (X j) (α j)
    rw [show (C (X j : MvPolynomial (Fin m) R) - X j) *
        ((∏ l ∈ Finset.univ.filter (· < j), B l) *
          (∑ a ∈ Finset.range (α j), C (X j ^ a) * (X j : BiPoly R m) ^ (α j - 1 - a)) *
          (∏ l ∈ Finset.univ.filter (j < ·), A l)) =
        (∏ l ∈ Finset.univ.filter (· < j), B l) * (A j - B j) *
          (∏ l ∈ Finset.univ.filter (j < ·), A l) by rw [← hgeom]; ring, mul_sub, sub_mul]
    congr 1
    · rw [mul_assoc, ← Finset.prod_insert (by simp)]
      refine congrArg₂ (· * ·) (Finset.prod_congr (by ext l; simp only [Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]) fun _ _ ↦ rfl)
        (Finset.prod_congr (by ext l; simp only [Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.val_castSucc, Fin.lt_def, Fin.ext_iff]; omega)
          fun _ _ ↦ rfl)
    · rw [← mul_comm (B j), ← Finset.prod_insert (by simp)]
      refine congrArg₂ (· * ·) (Finset.prod_congr (by
        ext l; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ, Fin.lt_def, Fin.ext_iff]; omega) fun _ _ ↦ rfl)
        (Finset.prod_congr (by ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ, Fin.lt_def]; omega) fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), fin_sum_telescope]
  congr 1
  · simp only [T, Fin.val_zero, Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, one_mul,
      Nat.zero_le, Finset.filter_true, A]
    rw [← map_prod, monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  · have hlt : Finset.univ.filter (fun l : Fin m ↦ l.val < (Fin.last m).val) = Finset.univ := by
      ext l; simp
    have hge : Finset.univ.filter (fun l : Fin m ↦ (Fin.last m).val ≤ l.val) = ∅ := by
      ext l; simp [Nat.not_le.mpr l.isLt]
    simp only [T, hlt, hge, Finset.prod_empty, mul_one, B]
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    simp

private lemma sum_sub_mul_diffQuot (f : MvPolynomial (Fin m) R) :
    ∑ j : Fin m, (C (X j : MvPolynomial (Fin m) R) - X j) * diffQuot j f =
      C f - MvPolynomial.map C f := by
  simp only [diffQuot, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ α ∈ f.support,
      ∑ j : Fin m, (C (X j : MvPolynomial (Fin m) R) - X j) *
          (C (C (f.coeff α)) * diffQuotMonomial j α) =
        C (monomial α (f.coeff α)) - MvPolynomial.map C (monomial α (f.coeff α)) := fun α _ ↦ by
    rw [show ∑ j : Fin m, (C (X j : MvPolynomial (Fin m) R) - X j) *
          (C (C (f.coeff α)) * diffQuotMonomial j α) =
        C (C (f.coeff α)) * ∑ j : Fin m,
          (C (X j : MvPolynomial (Fin m) R) - X j) * diffQuotMonomial j α by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_sub_mul_diffQuotMonomial, mul_sub]
    congr 1
    · rw [← map_mul, C_mul_monomial, mul_one]
    · rw [map_monomial, map_monomial, map_one, C_mul_monomial, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum, ← map_sum, ← f.as_sum]

private noncomputable def diagEval : BiPoly R m →+* MvPolynomial (Fin m) R :=
  MvPolynomial.eval₂Hom (RingHom.id _) MvPolynomial.X

private lemma diagEval_C (f : MvPolynomial (Fin m) R) : diagEval (C f) = f := by simp [diagEval]

private lemma diagEval_X (j : Fin m) : diagEval (X j : BiPoly R m) = X j := by simp [diagEval]

private lemma diagEval_map_C (f : MvPolynomial (Fin m) R) : diagEval (MvPolynomial.map C f) = f :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext
    (f := diagEval.comp (MvPolynomial.map C)) (g := RingHom.id _)
    (fun _ ↦ by simp [diagEval]) (fun _ ↦ by simp [diagEval])) f

private lemma filter_lt_union_gt_eq_erase (j : Fin m) :
    Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) = Finset.univ.erase j := by
  ext l
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    and_true]
  exact (ne_iff_lt_or_gt (a := l) (b := j)).symm

private lemma diagEval_diffQuot (j : Fin m) (f : MvPolynomial (Fin m) R) :
    diagEval (diffQuot j f) = MvPolynomial.pderiv j f := by
  conv_rhs => rw [f.as_sum]
  rw [diffQuot, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, diagEval_C, diffQuotMonomial, map_mul, map_mul, map_prod, map_prod, map_sum]
  simp_rw [map_mul, map_pow, diagEval_C, diagEval_X]
  have hmid : ∑ a ∈ Finset.range (α j), (X j : MvPolynomial (Fin m) R) ^ a * X j ^ (α j - 1 - a) =
      C (α j : R) * (X j : MvPolynomial (Fin m) R) ^ (α j - 1) := by
    cases h : α j with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl fun a ha ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_natCast]
  have hprod_ne :
      (∏ l ∈ Finset.univ.filter (· < j), (X l : MvPolynomial (Fin m) R) ^ α l) *
        (∏ l ∈ Finset.univ.filter (j < ·), (X l : MvPolynomial (Fin m) R) ^ α l) =
      ∏ l ∈ Finset.univ.erase j, (X l : MvPolynomial (Fin m) R) ^ α l := by
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2),
      filter_lt_union_gt_eq_erase]
  rw [hmid, show C (f.coeff α) *
      ((∏ l ∈ Finset.univ.filter (· < j), (X l : MvPolynomial (Fin m) R) ^ α l) *
        (C (α j : R) * X j ^ (α j - 1)) *
        ∏ l ∈ Finset.univ.filter (j < ·), (X l : MvPolynomial (Fin m) R) ^ α l) =
      C (f.coeff α * (α j : R)) * (X j ^ (α j - 1) *
        ∏ l ∈ Finset.univ.erase j, (X l : MvPolynomial (Fin m) R) ^ α l) by
    rw [← hprod_ne, map_mul]; ring, pderiv_monomial]
  cases h : α j with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [Finsupp.tsub_apply, h]
    · exact Finset.prod_congr rfl fun l hl ↦ by
        simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hl)]

private def HasBiDegLe (D : ℕ) (F : BiPoly R m) : Prop :=
  ∀ β α, (F.coeff β).coeff α ≠ 0 → (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) ≤ D

private lemma hasBiDegLe_sum {ι : Type*} {D : ℕ} (s : Finset ι) (F : ι → BiPoly R m)
    (hF : ∀ i ∈ s, HasBiDegLe D (F i)) : HasBiDegLe D (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => intro _ _ h; simp at h
  | insert a s ha ih =>
    intro β α h
    rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply] at h
    by_cases h1 : ((F a).coeff β).coeff α = 0
    · rw [h1, zero_add] at h; exact ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) β α h
    · exact hF a (Finset.mem_insert_self a s) β α h1

private lemma hasBiDegLe_mul {D₁ D₂ : ℕ} {F G : BiPoly R m}
    (hF : HasBiDegLe D₁ F) (hG : HasBiDegLe D₂ G) : HasBiDegLe (D₁ + D₂) (F * G) := fun β α h ↦ by
  rw [coeff_mul, coeff_sum] at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at hne
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 := hF p.1 q.1 (left_ne_zero_of_mul hqne)
  have h2 := hG p.2 q.2 (right_ne_zero_of_mul hqne)
  have hsum_α : (α.sum fun _ n ↦ n) = (q.1.sum fun _ n ↦ n) + (q.2.sum fun _ n ↦ n) := by
    rw [← Finset.mem_antidiagonal.mp hq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  have hsum_β : (β.sum fun _ n ↦ n) = (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) := by
    rw [← Finset.mem_antidiagonal.mp hp, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  omega

private lemma hasBiDegLe_C_monomial (α : Fin m →₀ ℕ) (r : R) :
    HasBiDegLe (α.sum fun _ n ↦ n) (C (monomial α r) : BiPoly R m) := fun β γ h ↦ by
  by_cases hβ : β = 0
  · subst hβ; simp only [coeff_C, ite_true, coeff_monomial] at h
    have hγ : γ = α := by by_contra hne; exact h (ite_eq_right_iff.mpr fun heq ↦ absurd heq hne)
    subst hγ; simp
  · exact absurd (by simp [hβ]) h

private lemma hasBiDegLe_monomial_C (β₀ : Fin m →₀ ℕ) (r : R) :
    HasBiDegLe (β₀.sum fun _ n ↦ n) (monomial β₀ (C r) : BiPoly R m) := fun β γ h ↦ by
  rw [coeff_monomial] at h
  by_cases hβ : β = β₀
  · subst hβ; simp only [ite_true] at h
    by_cases hγ : γ = 0
    · subst hγ; simp
    · exact absurd (by simp [hγ]) h
  · exact absurd (by simp [hβ]) h

private lemma hasBiDegLe_prod {ι : Type*} (s : Finset ι) (D : ι → ℕ) (F : ι → BiPoly R m)
    (hF : ∀ i ∈ s, HasBiDegLe (D i) (F i)) : HasBiDegLe (∑ i ∈ s, D i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa [monomial_zero'] using hasBiDegLe_C_monomial (R := R) (m := m) 0 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasBiDegLe_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma hasBiDegLe_C_X_pow (l : Fin m) (n : ℕ) :
    HasBiDegLe (R := R) (m := m) n (C (X l ^ n)) := by
  rw [X_pow_eq_monomial]; simpa using hasBiDegLe_C_monomial (R := R) (Finsupp.single l n) 1

private lemma hasBiDegLe_X_pow (l : Fin m) (n : ℕ) :
    HasBiDegLe (R := R) (m := m) n ((X l : BiPoly R m) ^ n) := by
  rw [X_pow_eq_monomial, ← map_one C]
  simpa using hasBiDegLe_monomial_C (R := R) (Finsupp.single l n) 1

private lemma hasBiDegLe_diffQuot {k : ℕ} (j : Fin m) {f : MvPolynomial (Fin m) R}
    (hf : f.totalDegree ≤ k) : HasBiDegLe (k - 1) (diffQuot j f) :=
  hasBiDegLe_sum _ _ fun α hα ↦ by
    have hle : (α.sum fun _ n ↦ n) ≤ k :=
      le_trans (by simpa [MvPolynomial.totalDegree] using
        Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) hα) hf
    have hC : HasBiDegLe (m := m) 0 (C (C (f.coeff α))) := by
      simpa [monomial_zero'] using hasBiDegLe_C_monomial (m := m) 0 (f.coeff α)
    have hmon : HasBiDegLe ((α.sum fun _ n ↦ n) - 1) (diffQuotMonomial (R := R) j α) := by
      rw [diffQuotMonomial]
      cases hj : α j with
      | zero => intro _ _ h; simp at h
      | succ n =>
        have h1 := hasBiDegLe_prod (Finset.univ.filter (· < j)) (fun l ↦ α l)
          (fun l ↦ (X l : BiPoly R m) ^ α l) fun l _ ↦ hasBiDegLe_X_pow l (α l)
        have h2 : HasBiDegLe n (∑ a ∈ Finset.range (n + 1), C ((X j : MvPolynomial (Fin m) R) ^ a) *
            (X j : BiPoly R m) ^ (n + 1 - 1 - a)) :=
          hasBiDegLe_sum _ _ fun a ha β γ h ↦ by
            have := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
            exact (hasBiDegLe_mul (hasBiDegLe_C_X_pow j a)
              (hasBiDegLe_X_pow j (n + 1 - 1 - a)) β γ h).trans (by omega)
        have h3 := hasBiDegLe_prod (Finset.univ.filter (j < ·)) (fun l ↦ α l)
          (fun l ↦ C ((X l : MvPolynomial (Fin m) R) ^ α l)) fun l _ ↦ hasBiDegLe_C_X_pow l (α l)
        have hsum_all : (α.sum fun _ e ↦ e) = (∑ l ∈ Finset.univ.filter (· < j), α l) + (n + 1) +
            (∑ l ∈ Finset.univ.filter (j < ·), α l) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          have hadd := Finset.add_sum_erase Finset.univ (fun l ↦ α l) (Finset.mem_univ j)
          rw [← filter_lt_union_gt_eq_erase,
            Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2),
            hj] at hadd; omega
        exact fun β γ h ↦ (hasBiDegLe_mul (hasBiDegLe_mul h1 h2) h3 β γ h).trans (by omega)
    exact fun β γ h ↦ (hasBiDegLe_mul hC hmon β γ h).trans (by omega)

private lemma hasBiDegLe_det {d : ℕ} (M : Matrix (Fin m) (Fin m) (BiPoly R m))
    (hM : ∀ i j, HasBiDegLe d (M i j)) : HasBiDegLe (m * d) M.det := by
  rw [Matrix.det_apply]
  refine hasBiDegLe_sum _ _ fun σ _ ↦ ?_
  have hprod : HasBiDegLe (m * d) (∏ i : Fin m, M (σ i) i) := by
    simpa using hasBiDegLe_prod Finset.univ (fun _ ↦ d) (fun i ↦ M (σ i) i) fun i _ ↦ hM (σ i) i
  intro β α h
  cases hsign : Int.units_eq_one_or (Equiv.Perm.sign σ) with
  | inl h1 => rw [h1, one_smul] at h; exact hprod β α h
  | inr h1 =>
    rw [h1, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at h
    exact hprod β α (by simpa using h)

end Bezoutian

/-! ### 6. Coefficient-wise residue map and Bézoutian trace identity -/

section TraceIdentity

variable {K : Type*} [CommRing K] {m : ℕ}

private noncomputable def resFormW (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) :
    BiPoly (PowerSeries K) m →ₗ[PowerSeries K] PolyPS K m where
  toFun F := ∑ β ∈ F.support, monomial β (resForm k G (F.coeff β))
  map_add' F₁ F₂ := by
    classical
    have hsub : ∀ (U : BiPoly (PowerSeries K) m) {s : Finset (Fin m →₀ ℕ)}, U.support ⊆ s →
        ∑ β ∈ U.support, monomial β (resForm k G (U.coeff β)) =
          ∑ β ∈ s, monomial β (resForm k G (U.coeff β)) := fun U {s} hs ↦
      Finset.sum_subset hs fun β _ hβ ↦ by rw [notMem_support_iff.mp hβ, map_zero, map_zero]
    rw [hsub (F₁ + F₂) support_add, hsub F₁ Finset.subset_union_left,
      hsub F₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, add_apply, map_add, map_add]
  map_smul' c F := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • F).support ⊆ F.support := fun β hβ ↦ by
      rw [mem_support_iff] at hβ ⊢; exact fun h0 ↦ hβ <| by
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, h0, smul_zero]
    rw [Finset.sum_subset hsub fun β _ hβ ↦ by rw [notMem_support_iff.mp hβ, map_zero, map_zero]]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, map_smul, smul_monomial]

private lemma coeff_resFormW (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K)
    (F : BiPoly (PowerSeries K) m) (β : Fin m →₀ ℕ) :
    (resFormW k G F).coeff β = resForm k G (F.coeff β) := by
  change (∑ γ ∈ F.support, monomial γ (resForm k G (F.coeff γ))).coeff β = _
  rw [coeff_sum]
  by_cases hβ : β ∈ F.support
  · rw [Finset.sum_eq_single β (fun γ _ hne ↦ by simp [coeff_monomial, hne.symm])
      (fun h ↦ absurd hβ h), coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [notMem_support_iff.mp hβ, map_zero]
    exact Finset.sum_eq_zero fun γ hγ ↦ by
      simp [coeff_monomial, show β ≠ γ from fun h ↦ hβ (h ▸ hγ)]

private lemma resFormW_C (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) (p : PolyPS K m) :
    resFormW k G (C p) = C (resForm k G p) :=
  MvPolynomial.ext _ _ fun β ↦ by rw [coeff_resFormW, coeff_C, coeff_C]; split_ifs <;> simp

private lemma resFormW_map_C_mul (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K)
    (g : PolyPS K m) (F : BiPoly (PowerSeries K) m) :
    resFormW k G (MvPolynomial.map C g * F) = g * resFormW k G F :=
  MvPolynomial.ext _ _ fun β ↦ by
    rw [coeff_resFormW, coeff_mul, coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [coeff_map, ← smul_eq_C_mul, map_smul, coeff_resFormW, smul_eq_mul]

private lemma resFormW_C_mul_eq_zero_of_mem_formalQuotIdeal (k : ℕ)
    (G : Fin m → MvPolynomial (Fin m) K) {h : PolyPS K m} (hh : h ∈ formalQuotIdeal k G)
    (F : BiPoly (PowerSeries K) m) : resFormW k G (C h * F) = 0 :=
  MvPolynomial.ext _ _ fun β ↦ by
    rw [coeff_resFormW, coeff_C_mul, AddMonoidAlgebra.coeff_zero, zero_apply]
    exact resForm_eq_zero_of_mem_formalQuotIdeal k G (Ideal.mul_mem_right _ _ hh)

private lemma totalDegree_defPoly_le {k : ℕ} {G : Fin m → MvPolynomial (Fin m) K}
    (hG : ∀ i, (G i).totalDegree ≤ k) (i : Fin m) : (defPoly k G i).totalDegree ≤ k := by
  rw [defPoly, sub_eq_add_neg]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [X_pow_eq_monomial]; exact (totalDegree_monomial_le _ _).trans (by simp)
  · have hneg : (-(C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i))).totalDegree ≤
        (C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i)).totalDegree := by
      rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
      refine Finset.sup_mono fun α hα ↦ ?_
      rw [mem_support_iff, AddMonoidAlgebra.coeff_neg, neg_apply, neg_ne_zero] at hα
      exact mem_support_iff.mpr hα
    refine hneg.trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]; exact (totalDegree_map_C_le (G i)).trans (hG i)

private noncomputable def bezoutMatrix (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) :
    Matrix (Fin m) (Fin m) (BiPoly (PowerSeries K) m) :=
  Matrix.of fun i j ↦ diffQuot j (defPoly k G i)

private noncomputable def jacMatrix (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) :
    Matrix (Fin m) (Fin m) (PolyPS K m) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv j (defPoly k G i)

private lemma diagEval_bezoutDet (k : ℕ) (G : Fin m → MvPolynomial (Fin m) K) :
    diagEval (bezoutMatrix k G).det = (jacMatrix k G).det := by
  rw [RingHom.map_det]; congr 1; ext i j; simp [bezoutMatrix, jacMatrix, diagEval_diffQuot]

private lemma resFormW_bezoutDet {k : ℕ} (hk : 1 ≤ k) {G : Fin m → MvPolynomial (Fin m) K}
    (hG : ∀ i, (G i).totalDegree ≤ k) :
    resFormW k G (bezoutMatrix k G).det = C (resForm k G ((bezoutMatrix k G).det.coeff 0)) := by
  have hbi : HasBiDegLe (m * (k - 1)) (bezoutMatrix k G).det :=
    hasBiDegLe_det (bezoutMatrix k G) fun i j ↦ hasBiDegLe_diffQuot j (totalDegree_defPoly_le hG i)
  refine MvPolynomial.ext _ _ fun β ↦ ?_
  rw [coeff_resFormW, coeff_C]
  by_cases hβ : β = 0
  · subst hβ; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ]
    by_cases hc0 : (bezoutMatrix k G).det.coeff β = 0
    · rw [hc0, map_zero]
    · refine resForm_eq_zero_of_totalDegree_add_lt hG ?_
      have hβpos : 1 ≤ β.sum (fun _ n ↦ n) := by
        obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
          by_contra hall; push Not at hall; exact hβ (Finsupp.ext hall)
        have hle : β j ≤ β.sum (fun _ n ↦ n) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hc0
      have hpos_mk : 1 ≤ m * (k - 1) := by have := hbi β α₀ (mem_support_iff.mp hα₀); omega
      have hdeg_le : ((bezoutMatrix k G).det.coeff β).totalDegree ≤ m * (k - 1) - 1 := by
        rw [MvPolynomial.totalDegree]
        exact Finset.sup_le fun α hα ↦ by have := hbi β α (mem_support_iff.mp hα); omega
      have hmk : m * (k - 1) + m = m * k := by rw [← mul_add_one, Nat.sub_add_cancel hk]
      omega

private lemma resFormW_C_mul_bezoutDet_sub_mem {k : ℕ} (hk : 1 ≤ k)
    {G : Fin m → MvPolynomial (Fin m) K} (hG : ∀ i, (G i).totalDegree ≤ k) (P : PolyPS K m) :
    resFormW k G (C P * (bezoutMatrix k G).det) -
      C (resForm k G ((bezoutMatrix k G).det.coeff 0)) * P ∈ formalQuotIdeal k G := by
  have hsub_det : ∀ j : Fin m, (C (X j : PolyPS K m) - X j) * (bezoutMatrix k G).det =
      ∑ i : Fin m, (bezoutMatrix k G).adjugate j i *
        (C (defPoly k G i) - MvPolynomial.map C (defPoly k G i)) := fun j ↦ by
    have hrow : ∀ l : Fin m, ∑ i : Fin m, (bezoutMatrix k G).adjugate j i * bezoutMatrix k G i l =
        if j = l then (bezoutMatrix k G).det else 0 := fun l ↦ by
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
        congrFun (congrFun (Matrix.adjugate_mul (bezoutMatrix k G)) j) l
    calc (C (X j : PolyPS K m) - X j) * (bezoutMatrix k G).det
        = ∑ l : Fin m, (if j = l then (bezoutMatrix k G).det else 0) *
            (C (X l : PolyPS K m) - X l) := by
          rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Ne.symm hlj])
            (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [mul_comm]
      _ = ∑ l : Fin m, (∑ i : Fin m, (bezoutMatrix k G).adjugate j i * bezoutMatrix k G i l) *
            (C (X l : PolyPS K m) - X l) := Finset.sum_congr rfl fun l _ ↦ by rw [hrow l]
      _ = ∑ i : Fin m, (bezoutMatrix k G).adjugate j i *
            ∑ l : Fin m, (C (X l : PolyPS K m) - X l) * bezoutMatrix k G i l := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin m, (bezoutMatrix k G).adjugate j i *
            (C (defPoly k G i) - MvPolynomial.map C (defPoly k G i)) :=
          Finset.sum_congr rfl fun i _ ↦ by congr 1; exact sum_sub_mul_diffQuot (defPoly k G i)
  rw [show resFormW k G (C P * (bezoutMatrix k G).det) -
      C (resForm k G ((bezoutMatrix k G).det.coeff 0)) * P =
      resFormW k G
        (C P * (bezoutMatrix k G).det - MvPolynomial.map C P * (bezoutMatrix k G).det) by
    rw [map_sub, resFormW_map_C_mul, resFormW_bezoutDet hk hG, mul_comm P],
    show C P * (bezoutMatrix k G).det - MvPolynomial.map C P * (bezoutMatrix k G).det =
      ∑ j : Fin m, diffQuot j P * ((C (X j : PolyPS K m) - X j) * (bezoutMatrix k G).det) by
    rw [← sub_mul, ← sum_sub_mul_diffQuot P, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring, map_sum]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  rw [hsub_det j, Finset.mul_sum, map_sum]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  have hmem_i : defPoly k G i ∈ formalQuotIdeal k G := by
    rw [formalQuotIdeal_def]; exact Ideal.subset_span ⟨i, rfl⟩
  rw [show diffQuot j P * ((bezoutMatrix k G).adjugate j i *
      (C (defPoly k G i) - MvPolynomial.map C (defPoly k G i))) =
      C (defPoly k G i) * (diffQuot j P * (bezoutMatrix k G).adjugate j i) -
      MvPolynomial.map C (defPoly k G i) * (diffQuot j P * (bezoutMatrix k G).adjugate j i) by
    ring, map_sub, resFormW_C_mul_eq_zero_of_mem_formalQuotIdeal k G hmem_i, zero_sub,
    resFormW_map_C_mul]
  exact neg_mem (Ideal.mul_mem_right _ _ hmem_i)

private lemma exists_bezout_dual_basis {k : ℕ} (hk : 1 ≤ k) {G : Fin m → MvPolynomial (Fin m) K}
    (hG : ∀ i, (G i).totalDegree ≤ k) :
    ∃ u : ReducedExp m k → PolyPS K m,
      ((jacMatrix k G).det - ∑ e : ReducedExp m k, u e * reducedMonomial e ∈ formalQuotIdeal k G) ∧
      (∀ P : PolyPS K m, ∀ e : ReducedExp m k, resForm k G (P * u e) =
        resForm k G ((bezoutMatrix k G).det.coeff 0) * formalQuotRedPS k G P e) := by
  classical
  set Δ := (bezoutMatrix k G).det
  set s : Finset (Fin m →₀ ℕ) := Δ.support.biUnion fun β ↦ (Δ.coeff β).support
  let F : (Fin m →₀ ℕ) → PolyPS K m := fun α ↦ ∑ β ∈ Δ.support, monomial β ((Δ.coeff β).coeff α)
  have hΔ_eq : Δ = ∑ α ∈ s, C (monomial α (1 : PowerSeries K)) * MvPolynomial.map C (F α) := by
    refine MvPolynomial.ext _ _ fun β ↦ MvPolynomial.ext _ _ fun α ↦ ?_
    rw [coeff_sum, coeff_sum, Finset.sum_congr rfl fun α' _ ↦ by
      rw [coeff_C_mul, coeff_map, mul_comm (monomial α' _), C_mul_monomial, mul_one]]
    have hFcoeff : ∀ α', (F α').coeff β = (Δ.coeff β).coeff α' := fun α' ↦ by
      simp only [F, coeff_sum, coeff_monomial]
      by_cases hβ : β ∈ Δ.support
      · rw [Finset.sum_eq_single β (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
          (fun h ↦ absurd hβ h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [notMem_support_iff.mp hβ, AddMonoidAlgebra.coeff_zero, zero_apply]
        exact Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hγ) hβ
    by_cases hα : α ∈ s
    · rw [Finset.sum_eq_single α
        (fun _ _ hne ↦ by rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne])
        (fun h ↦ absurd hα h), coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hFcoeff]
    · have h0 : (Δ.coeff β).coeff α = 0 := by
        by_contra hne
        exact hα (Finset.mem_biUnion.mpr ⟨β, mem_support_iff.mpr fun h ↦ hne (by rw [h]; simp),
          mem_support_iff.mpr hne⟩)
      rw [h0]
      exact (Finset.sum_eq_zero fun α' hα' ↦ by
        rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun (h : α = α') ↦ absurd (h ▸ hα') hα).symm
  let u : ReducedExp m k → PolyPS K m := fun e ↦ ∑ α ∈ s, monomial α (formalQuotRedPS k G (F α) e)
  let E : (Fin m →₀ ℕ) → PolyPS K m := fun α ↦
    F α - ∑ e : ReducedExp m k, C (formalQuotRedPS k G (F α) e) * reducedMonomial e
  have hE_mem : ∀ α, E α ∈ formalQuotIdeal k G := fun α ↦
    sub_sum_formalQuotRedPS_mem_formalQuotIdeal k hG (F α)
  have hΔ_sub : Δ - ∑ e : ReducedExp m k, C (u e) * MvPolynomial.map C (reducedMonomial e) =
      ∑ α ∈ s, C (monomial α (1 : PowerSeries K)) * MvPolynomial.map C (E α) := by
    have hsum_u : ∑ e : ReducedExp m k, C (u e) * MvPolynomial.map C (reducedMonomial e) =
        ∑ α ∈ s, C (monomial α (1 : PowerSeries K)) * MvPolynomial.map C
          (∑ e : ReducedExp m k, C (formalQuotRedPS k G (F α) e) * reducedMonomial e) := by
      simp_rw [u, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_mul, map_C, ← mul_assoc, ← map_mul, mul_comm (monomial α _), C_mul_monomial,
          mul_one]
    rw [hΔ_eq, hsum_u, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub, ← map_sub]
  refine ⟨u, ?_, ?_⟩
  · have hdiag := congrArg diagEval hΔ_sub
    rw [map_sub, diagEval_bezoutDet, map_sum, map_sum] at hdiag
    simp_rw [map_mul, diagEval_C, diagEval_map_C] at hdiag
    rw [hdiag]; exact Ideal.sum_mem _ fun α _ ↦ Ideal.mul_mem_left _ _ (hE_mem α)
  · intro P
    have hmem1 : resFormW k G (C P * Δ) -
        ∑ e : ReducedExp m k, C (resForm k G (P * u e)) * reducedMonomial e ∈
        formalQuotIdeal k G := by
      rw [show resFormW k G (C P * Δ) -
          ∑ e : ReducedExp m k, C (resForm k G (P * u e)) * reducedMonomial e =
          resFormW k G (C P * (Δ - ∑ e : ReducedExp m k,
            C (u e) * MvPolynomial.map C (reducedMonomial e))) by
        rw [mul_sub, map_sub, Finset.mul_sum, map_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← mul_assoc, ← map_mul, mul_comm (C (P * u _)), resFormW_map_C_mul, resFormW_C,
            mul_comm],
        hΔ_sub, Finset.mul_sum, map_sum]
      refine Ideal.sum_mem _ fun α _ ↦ ?_
      rw [← mul_assoc, ← map_mul, mul_comm (C (P * monomial α 1)), resFormW_map_C_mul, resFormW_C]
      exact Ideal.mul_mem_right _ _ (hE_mem α)
    have hmem2 : ∑ e : ReducedExp m k, C (resForm k G (P * u e)) * reducedMonomial e -
        C (resForm k G (Δ.coeff 0)) * P ∈ formalQuotIdeal k G := by
      convert Ideal.sub_mem _ (resFormW_C_mul_bezoutDet_sub_mem hk hG P) hmem1 using 1; ring
    have hred := formalQuotRedPS_eq_zero_of_mem_formalQuotIdeal k hmem2
    intro e; have hred_e := congrFun hred e
    simp only [map_sub, map_sum, ← smul_eq_C_mul, map_smul, formalQuotRedPS_reducedMonomial,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hred_e
    rw [Finset.sum_eq_single e (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne (Ne.symm hne)])
      (fun h ↦ absurd (Finset.mem_univ e) h), Pi.single_eq_same, mul_one, sub_eq_zero] at hred_e
    exact hred_e

private lemma scalar_mul_trace_eq_resForm_jacDet {k : ℕ} (hk : 1 ≤ k)
    {G : Fin m → MvPolynomial (Fin m) K} (hG : ∀ i, (G i).totalDegree ≤ k) (Q : PolyPS K m) :
    resForm k G ((bezoutMatrix k G).det.coeff 0) * (formalQuotMulMatrix k G Q).trace =
      resForm k G (Q * (jacMatrix k G).det) := by
  obtain ⟨u, hjac_sub, hrepro⟩ := exists_bezout_dual_basis hk hG
  calc resForm k G ((bezoutMatrix k G).det.coeff 0) * (formalQuotMulMatrix k G Q).trace
      = ∑ e : ReducedExp m k, resForm k G ((bezoutMatrix k G).det.coeff 0) *
          formalQuotRedPS k G (Q * reducedMonomial e) e := by
        simp only [Matrix.trace, Matrix.diag, formalQuotMulMatrix_apply, Finset.mul_sum]
    _ = ∑ e : ReducedExp m k, resForm k G (Q * reducedMonomial e * u e) :=
        Finset.sum_congr rfl fun e _ ↦ (hrepro (Q * reducedMonomial e) e).symm
    _ = resForm k G (Q * ∑ e : ReducedExp m k, u e * reducedMonomial e) := by
        rw [Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    _ = resForm k G (Q * (jacMatrix k G).det) := by
        have h0 := resForm_eq_zero_of_mem_formalQuotIdeal k G (Ideal.mul_mem_left _ Q hjac_sub)
        rw [mul_sub, map_sub, sub_eq_zero] at h0; exact h0.symm

end TraceIdentity

/-! ### 7. Normalized Jacobian scaling and homogenization -/

section ScalingHomog

private lemma pderiv_map_ringHom {R S : Type*} [CommSemiring R] [CommSemiring S] {m : ℕ}
    (φ : R →+* S) (j : Fin m) (p : MvPolynomial (Fin m) R) :
    MvPolynomial.pderiv j (MvPolynomial.map φ p) =
      MvPolynomial.map φ (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ l hp =>
    simp only [map_mul, map_X, Derivation.leibniz, pderiv_X, smul_eq_mul, hp]
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [Pi.single_eq_of_ne hlj]

private lemma normalizedJacobianDet_eq_scaled_jacDet {K : Type*} [Field K] [CharZero K]
    {m k : ℕ} (hk : 1 ≤ k) (G : Fin m → MvPolynomial (Fin m) K) :
    normalizedJacobianDet k G =
      (∏ i : Fin m, PowerSeries.C
          ((k : K)⁻¹ • AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1)) *
        toLaurentPS (jacMatrix k G).det *
        ∏ j : Fin m, PowerSeries.C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) := by
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let dL : Fin m → LaurentPS K m := fun i ↦
    PowerSeries.C ((k : K)⁻¹ • AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1)
  let dR : Fin m → LaurentPS K m := fun j ↦
    PowerSeries.C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1)
  let N : Matrix (Fin m) (Fin m) (LaurentPS K m) := Matrix.of fun i j ↦
    (if i = j then (1 : LaurentPS K m) else 0) - PowerSeries.X * PowerSeries.C ((k : K)⁻¹ •
      (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
        MvPowerSeries.mvPolyToLaurent (MvPolynomial.pderiv j (G i))))
  have hN_eq : Matrix.diagonal dL * (jacMatrix k G).map toLaurentPS * Matrix.diagonal dR = N := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, jacMatrix,
      Matrix.of_apply, N, dL, dR, defPoly, map_sub, pderiv_C, Derivation.leibniz,
      pderiv_map_ringHom, smul_eq_mul, mul_zero, add_zero]
    have hpxk : MvPolynomial.pderiv j ((X i : PolyPS K m) ^ k) =
        if i = j then (k : PowerSeries K) • (X i) ^ (k - 1) else 0 := by
      rw [Derivation.leibniz_pow, pderiv_X, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [nsmul_eq_mul, smul_eq_C_mul]
      · simp [hij]
    rw [hpxk, map_mul, toLaurentPS_C, PowerSeries.map_X, toLaurentPS_map_C, mul_sub, sub_mul]
    congr 1
    · by_cases hij : i = j
      · subst hij; simp only [ite_true]
        rw [smul_eq_C_mul, map_mul, toLaurentPS_C, map_pow, toLaurentPS_X, map_natCast, ← map_pow,
          single_pow_eq, show (k : LaurentPS K m) =
            PowerSeries.C (AddMonoidAlgebra.single (0 : Fin m → ℤ) (k : K)) by
            rw [← map_natCast PowerSeries.C, AddMonoidAlgebra.natCast_def],
          ← map_mul, ← map_mul, ← map_mul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single]
        have hexp : -(k • (Pi.single i (1 : ℤ) : Fin m → ℤ)) +
            (0 + (k - 1) • (Pi.single i (1 : ℤ) : Fin m → ℤ)) +
            (Pi.single i (1 : ℤ) : Fin m → ℤ) = 0 := by
          ext l; by_cases h : l = i
          · subst h; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply,
              Pi.single_eq_same, zero_add]; simp only [nsmul_eq_mul, mul_one]; omega
          · simp [Pi.single_eq_of_ne h]
        rw [hexp, mul_one, mul_one, inv_mul_cancel₀ hk_ne, ← AddMonoidAlgebra.one_def, map_one]
      · simp [hij]
    · have hexp : -(k • (Pi.single i (1 : ℤ) : Fin m → ℤ)) + (Pi.single j (1 : ℤ) : Fin m → ℤ) =
          (Pi.single j (1 : ℤ) : Fin m → ℤ) - k • (Pi.single i (1 : ℤ) : Fin m → ℤ) := by abel
      rw [show PowerSeries.C ((k : K)⁻¹ • AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1) *
          (PowerSeries.X * PowerSeries.C (MvPowerSeries.mvPolyToLaurent (pderiv j (G i)))) *
          PowerSeries.C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) =
          PowerSeries.X * PowerSeries.C
            (((k : K)⁻¹ • AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1) *
              AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1 *
              MvPowerSeries.mvPolyToLaurent (pderiv j (G i))) by rw [map_mul, map_mul]; ac_rfl,
        smul_mul_assoc, smul_mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, hexp]
  rw [normalizedJacobianDet_def]; change N.det = _
  rw [← hN_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    RingHom.map_det]; rfl

private lemma resForm_map_C_mul_jacDet {K : Type*} [Field K] [CharZero K] {m k : ℕ} (hk : 1 ≤ k)
    (G : Fin m → MvPolynomial (Fin m) K) (P : MvPolynomial (Fin m) K) :
    resForm k G (MvPolynomial.map PowerSeries.C P * (jacMatrix k G).det) =
      ((k : K) ^ m) • MvPowerSeries.powerSeriesLaurentConstCoeff
        (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P) *
          normalizedJacobianDet k G * deformDenomProd k G) := by
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let dL : Fin m → LaurentPS K m := fun i ↦
    PowerSeries.C ((k : K)⁻¹ • AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1)
  let dR : Fin m → LaurentPS K m := fun j ↦
    PowerSeries.C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1)
  have hprodL : (∏ i, dL i) * deformDenomProd k G =
      PowerSeries.C (AddMonoidAlgebra.single (0 : Fin m → ℤ) (((k : K)⁻¹) ^ m)) *
        ∏ i : Fin m, hInv k G i := by
    rw [deformDenomProd_def]
    have hsplit : ∀ i, dL i = PowerSeries.C (AddMonoidAlgebra.single (0 : Fin m → ℤ) (k : K)⁻¹) *
        PowerSeries.C (AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1) := fun i ↦ by
      simp only [dL, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
        AddMonoidAlgebra.smul_single, smul_eq_mul]
    simp_rw [hsplit, Finset.prod_mul_distrib, mul_assoc]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow]
    have hpow : ∀ n : ℕ, (AddMonoidAlgebra.single (0 : Fin m → ℤ) (k : K)⁻¹) ^ n =
        AddMonoidAlgebra.single (0 : Fin m → ℤ) (((k : K)⁻¹) ^ n) := fun n ↦ by
      induction n with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ n ih => rw [pow_succ, pow_succ, ih, AddMonoidAlgebra.single_mul_single, zero_add]
    rw [hpow m]; congr 1; rw [← Finset.prod_mul_distrib]; rfl
  have hprodR : (∏ j, dR j) = PowerSeries.C (AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) 1) := by
    change ∏ j, PowerSeries.C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : K)) = _
    rw [prod_C_single_eq]; congr 2; ext l; simp [Finset.sum_apply, Pi.single_apply]
  have hcomb : PowerSeries.C (MvPowerSeries.mvPolyToLaurent P) *
      normalizedJacobianDet k G * deformDenomProd k G =
      PowerSeries.C (AddMonoidAlgebra.single (0 : Fin m → ℤ) (((k : K)⁻¹) ^ m)) *
        (PowerSeries.C (AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) 1) *
          (toLaurentPS (MvPolynomial.map PowerSeries.C P * (jacMatrix k G).det) *
            ∏ i : Fin m, hInv k G i)) := by
    rw [normalizedJacobianDet_eq_scaled_jacDet hk G, map_mul, toLaurentPS_map_C]
    change PowerSeries.C (MvPowerSeries.mvPolyToLaurent P) *
        ((∏ i, dL i) * toLaurentPS (jacMatrix k G).det * ∏ j, dR j) * deformDenomProd k G = _
    rw [show PowerSeries.C (MvPowerSeries.mvPolyToLaurent P) *
        ((∏ i, dL i) * toLaurentPS (jacMatrix k G).det * ∏ j, dR j) * deformDenomProd k G =
        ((∏ i, dL i) * deformDenomProd k G) * ((∏ j, dR j) *
          (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P) * toLaurentPS (jacMatrix k G).det)) by
      ac_rfl, hprodL, hprodR]; ring
  rw [show MvPowerSeries.powerSeriesLaurentConstCoeff
      (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P) * normalizedJacobianDet k G *
        deformDenomProd k G) = laurentCoeff 0 _ by
    ext d; rw [coeff_laurentCoeff, MvPowerSeries.coeff_powerSeriesLaurentConstCoeff], hcomb,
    show PowerSeries.C (AddMonoidAlgebra.single (0 : Fin m → ℤ) (((k : K)⁻¹) ^ m)) =
      PowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := Fin m → ℤ) (R := K))
        (PowerSeries.C (((k : K)⁻¹) ^ m)) by simp, laurentCoeff_singleZero_mul,
    show (0 : Fin m → ℤ) = (fun _ ↦ (1 : ℤ)) + negOnes m by ext i; simp [negOnes],
    laurentCoeff_C_single_mul]
  change resForm k G (MvPolynomial.map PowerSeries.C P * (jacMatrix k G).det) =
    ((k : K) ^ m) • (PowerSeries.C (((k : K)⁻¹) ^ m) *
      resForm k G (MvPolynomial.map PowerSeries.C P * (jacMatrix k G).det))
  ext d; simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_C_mul]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hk_ne, one_pow, one_mul]

private noncomputable def homogLast {K : Type*} [CommSemiring K] {m : ℕ} (k : ℕ)
    (g : MvPolynomial (Fin m) K) : MvPolynomial (Fin (m + 1)) K :=
  ∑ α ∈ g.support, monomial (Finsupp.embDomain Fin.castSuccEmb α +
    Finsupp.single (Fin.last m) (k - α.sum fun _ n ↦ n)) (g.coeff α)

private lemma isHomogeneous_homogLast {K : Type*} [CommSemiring K] {m k : ℕ}
    {g : MvPolynomial (Fin m) K} (hg : g.totalDegree ≤ k) : (homogLast k g).IsHomogeneous k := by
  rw [homogLast]; refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hle : (α.sum fun _ n ↦ n) ≤ k :=
    le_trans (by simpa [MvPolynomial.totalDegree] using
      Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) hα) hg
  refine isHomogeneous_monomial (g.coeff α) ?_
  change (Finsupp.embDomain Fin.castSuccEmb α +
      Finsupp.single (Fin.last m) (k - α.sum fun _ n ↦ n)).sum (fun _ n ↦ n) = k
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_embDomain,
    Finsupp.sum_single_index rfl]; omega

private lemma aeval_lastCases_homogLast {K : Type*} [CommSemiring K] {m k : ℕ}
    (g : MvPolynomial (Fin m) K) :
    MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) K) X) (homogLast k g) = g := by
  rw [homogLast, map_sum]; conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [show monomial (Finsupp.embDomain Fin.castSuccEmb α +
        Finsupp.single (Fin.last m) (k - α.sum fun _ n ↦ n)) (g.coeff α) =
      monomial (Finsupp.embDomain Fin.castSuccEmb α) (g.coeff α) *
        X (Fin.last m) ^ (k - α.sum fun _ n ↦ n) by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one], map_mul, map_pow, aeval_X,
    Fin.lastCases_last, one_pow, mul_one, aeval_monomial, algebraMap_eq, Finsupp.prod_embDomain,
    monomial_eq]
  congr 1; exact Finsupp.prod_congr fun i _ ↦ by rw [Fin.castSuccEmb_apply, Fin.lastCases_castSucc]

private lemma powerSeriesLaurentConstCoeff_normalizedJacobianDet_mul_deformDenomProd
    {K : Type*} [Field K] [CharZero K] {m k : ℕ} (hk : 1 ≤ k)
    {G : Fin m → MvPolynomial (Fin m) K} (hG : ∀ i, (G i).totalDegree ≤ k) :
    MvPowerSeries.powerSeriesLaurentConstCoeff
      (normalizedJacobianDet k G * deformDenomProd k G) = 1 := by
  let F : Fin m → MvPolynomial (Fin (m + 1)) K := fun i ↦ homogLast k (G i)
  ext d
  have hlag := MvPowerSeries.rowDiffOp_affineLagrange hk F
    (fun i ↦ isHomogeneous_homogLast (hG i)) (fun _ ↦ 0) d
  have h1 : AddMonoidAlgebra.single (fun _ : Fin m ↦ ((0 : ℕ) : ℤ)) (1 : K) = 1 := by
    simp [AddMonoidAlgebra.one_def]; rfl
  simp only [pow_zero, Finset.prod_const_one] at hlag
  simp_rw [show ∀ i, MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) K) X) (F i) = G i
    from fun i ↦ aeval_lastCases_homogLast (G i), h1, map_one, one_mul] at hlag
  rw [← normalizedJacobianDet_def, ← deformDenomProd_def] at hlag
  rw [← hlag, PowerSeries.coeff_one]
  cases d with
  | zero =>
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single (0 : Fin m → ℕ)]
    · rw [show (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ (0 : Fin m → ℕ) i * k) = 0 by
        ext i; simp, MvPowerSeries.coeff_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [Pi.zero_apply, zero_mul, Nat.factorial_zero, Nat.cast_one, inv_one,
        Finset.prod_const_one, one_smul, pow_zero]
      rw [Finset.noncommProd_induction (s := Finset.univ)
        (f := fun _ : Fin m ↦ (1 : Module.End K (MvPolynomial (Fin m × Fin (m + 1)) K)))
        (comm := fun _ _ _ _ _ ↦ Commute.one_left _) (p := fun x ↦ x = 1)
        (fun _ _ ha hb ↦ by rw [ha, hb, mul_one]) rfl (fun _ _ ↦ rfl), one_apply_eq_self, map_one]
    · intro ν hν hne; exfalso
      have hsum : ∑ i : Fin m, ν i = 0 := Finset.Nat.mem_antidiagonalTuple.mp hν
      exact hne (funext fun i ↦ Nat.eq_zero_of_le_zero
        (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))
    · exact fun h ↦ absurd (by simp [Finset.Nat.mem_antidiagonalTuple]) h
  | succ d =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero d)]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hne : (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ ν i * k) ≠ 0 := fun h0 ↦ by
      have hsum : ∑ i : Fin m, ν i = d + 1 := Finset.Nat.mem_antidiagonalTuple.mp hν
      have hall : ∀ i : Fin m, ν i = 0 := fun i ↦ (mul_eq_zero.mp (by
        simpa using congrFun (congrArg Finsupp.equivFunOnFinite h0) i)).resolve_right (by omega)
      simp [hall] at hsum
    rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      map_zero, map_zero, smul_zero]

end ScalingHomog

/-! ### 8. Main residue-trace theorem -/

/-- Algebraic residue-trace formula: for a field `K` of characteristic `0`, `1 ≤ k`, and
polynomials `G : Fin m → MvPolynomial (Fin m) K` of total degree at most `k`, the trace of
multiplication by `P(z)` on the formal quotient modulo
`(z_0^k - t G_0(z), ..., z_{m-1}^k - t G_{m-1}(z))` equals `(k : K)^m` times the `[z^0]` Laurent
series of `P(z)` times `normalizedJacobianDet k G` times `deformDenomProd k G`. -/
theorem trace_formalQuotMulMatrix_eq_laurentConstCoeff
    {K : Type*} [Field K] [CharZero K] {m k : ℕ} (hk : 1 ≤ k)
    {G : Fin m → MvPolynomial (Fin m) K} (hG : ∀ i, (G i).totalDegree ≤ k)
    (P : MvPolynomial (Fin m) K) :
    (formalQuotMulMatrix k G (MvPolynomial.map PowerSeries.C P)).trace =
      ((k : K) ^ m) •
        MvPowerSeries.powerSeriesLaurentConstCoeff
          (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P) *
            normalizedJacobianDet k G * deformDenomProd k G) := by
  have h1 := scalar_mul_trace_eq_resForm_jacDet hk hG (1 : MvPolynomial (Fin m) (PowerSeries K))
  have h1_rhs := resForm_map_C_mul_jacDet hk G (1 : MvPolynomial (Fin m) K)
  rw [map_one] at h1_rhs
  rw [h1_rhs, map_one, map_one, one_mul,
    powerSeriesLaurentConstCoeff_normalizedJacobianDet_mul_deformDenomProd hk hG,
    formalQuotMulMatrix_one, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← nsmul_one, ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow, mul_smul_comm, mul_one] at h1
  have hc : resForm k G ((bezoutMatrix k G).det.coeff 0) = 1 := by
    have hkm_ne : ((k : K) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
    ext d; exact mul_left_cancel₀ hkm_ne (by simpa using congrArg (PowerSeries.coeff d) h1)
  have hP := scalar_mul_trace_eq_resForm_jacDet hk hG (MvPolynomial.map PowerSeries.C P)
  rw [hc, one_mul] at hP; rw [hP, resForm_map_C_mul_jacDet hk G P]

end

end MvPolynomial
