module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.Algebra.TemperleyLieb.QuantumDimension
public import PaperLib.CategoryTheory.ModularTensorExtension.EnvelopeRibbon
public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import PaperLib.CategoryTheory.ModularTensorExtension.SpinSpherical

/-!
# Semisimplified Level-$k$ Temperley--Lieb Category and Jones--Wenzl Splitting

Constructs the negligible tensor ideal of `CategoryTheory.SpinTL A`, specializes to the root of
unity `sl2A k = exp(i π / (2(k + 2)))`, develops the Jones--Wenzl projections `jwProj k j`
(Schur orthogonality, quantum dimension, negligibility at `j = k + 1`, ribbon twist eigenvalue
`sl2Twist k j`), and establishes the Wenzl biproduct splitting `jwObj k hk j ⊗ jwObj k hk 1` inside
the Karoubi--matrix quotient `Sl2TL k`.

## Main declarations

* `CategoryTheory.SpinTL.negligibleIdeal`: the negligible tensor ideal of `SpinTL A`.
* `CategoryTheory.SpinTL.sl2A`, `CategoryTheory.SpinTL.jwProj`: level-$k$ root of unity and
  Jones--Wenzl idempotents in `SpinTL (sl2A k)`.
* `CategoryTheory.Sl2Quot`, `CategoryTheory.Sl2Mat`, `CategoryTheory.Sl2TL`,
  `CategoryTheory.jwObj`: the semisimplified level-$k$ Temperley--Lieb category and its simple
  Jones--Wenzl objects.
* `CategoryTheory.quantumDim_jwObj`, `CategoryTheory.twist_jwObj`: categorical quantum dimensions
  and ribbon twist eigenvalues of `jwObj k hk j`.
* `CategoryTheory.jwObjZeroIso`, `CategoryTheory.jwObjOneIso`, `CategoryTheory.jwTensorOneIso`,
  `CategoryTheory.jwTensorOneTopIso`: unit, generator, and Pieri splitting isomorphisms.
-/

public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory Idempotents
open TauCeti TauCeti.TemperleyLieb
open scoped Matrix
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

namespace SpinTL

/-! ### Part A: Negligible Tensor Ideal on `SpinTL A` -/

/-- Any endomorphism of the tensor unit `𝟙_ (SpinTL A)` is a scalar multiple of the identity. -/
lemma hom_unit_eq_smul_id {A : ℂˣ} (f : 𝟙_ (SpinTL A) ⟶ 𝟙_ (SpinTL A)) :
    f = ((f.val : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) Fin.elim0 Fin.elim0) •
      𝟙 (𝟙_ (SpinTL A)) := by
  ext : 1
  ext s t
  have hs : s = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  have ht : t = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst hs; subst ht
  simp

/-- The tensor ideal of negligible morphisms in `SpinTL A`: morphisms `f : X ⟶ Y` such that
`rightTrace (f ≫ g) = 0` for every `g : Y ⟶ X`. -/
noncomputable def negligibleIdeal (A : ℂˣ) : TauCeti.MonoidalIdeal (SpinTL A) where
  hom X Y :=
    { carrier := {f : X ⟶ Y | ∀ g : Y ⟶ X, TauCeti.rightTrace (f ≫ g) = 0}
      zero_mem' := fun g ↦ by simp [TauCeti.rightTrace_zero]
      add_mem' := fun {f₁ f₂} h₁ h₂ g ↦ by
        rw [Preadditive.add_comp, TauCeti.rightTrace_add, h₁ g, h₂ g, add_zero]
      neg_mem' := fun {f} hf g ↦ by
        rw [Preadditive.neg_comp, TauCeti.rightTrace_neg, hf g, neg_zero] }
  comp_mem_left {X Y Z} f {g} hg h := by
    rw [Category.assoc, TauCeti.rightTrace_comm, Category.assoc]
    exact hg (h ≫ f)
  comp_mem_right {X Y Z} {f} g hf h := by
    rw [Category.assoc]
    exact hf (g ≫ h)
  whiskerRight_mem {X Y} {f} W hf g := by
    rw [← rightTrace_rightPartialTrace, rightPartialTrace_whiskerRight_comp]
    exact hf (rightPartialTrace g)
  whiskerLeft_mem W {X Y} {f} hf g := by
    have hconj : W ◁ f = (β_ W X).hom ≫ (f ▷ W) ≫ (β_ W Y).inv := by
      rw [← braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hconj, Category.assoc, Category.assoc, TauCeti.rightTrace_comm]
    simp only [Category.assoc]
    rw [← rightTrace_rightPartialTrace, rightPartialTrace_whiskerRight_comp]
    exact hf (rightPartialTrace ((β_ W Y).inv ≫ g ≫ (β_ W X).hom))

@[simp]
lemma mem_negligibleIdeal_hom {A : ℂˣ} {X Y : SpinTL A} {f : X ⟶ Y} :
    f ∈ (negligibleIdeal A).hom X Y ↔ ∀ g : Y ⟶ X, TauCeti.rightTrace (f ≫ g) = 0 := Iff.rfl

/-! ### Part B: Level-$k$ Root of Unity `sl2A k` and Chebyshev Quantum Integers -/

/-- The level-$k$ Kauffman parameter `A = exp(i π / (2(k + 2)))` as a unit of `ℂ`. -/
@[expose] noncomputable def sl2A (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * ((k : ℂ) + 2)))) (Complex.exp_ne_zero _)

@[simp]
lemma sl2A_coe (k : ℕ) :
    (sl2A k : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * ((k : ℂ) + 2))) := rfl

private lemma sl2A_sq_coe (k : ℕ) :
    ((sl2A k ^ 2 : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I / ((k : ℂ) + 2)) := by
  rw [Units.val_pow_eq_pow_val, sl2A_coe, ← Complex.exp_natCast_mul]
  congr 1
  have hden : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  push_cast
  field_simp [hden]

private lemma sl2A_sq_inv_coe (k : ℕ) :
    (((sl2A k ^ 2 : ℂˣ)⁻¹ : ℂˣ) : ℂ) =
      Complex.exp (-(Real.pi * Complex.I / ((k : ℂ) + 2))) := by
  have h : ((sl2A k ^ 2 : ℂˣ) : ℂ) * Complex.exp (-(Real.pi * Complex.I / ((k : ℂ) + 2))) = 1 := by
    rw [sl2A_sq_coe, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  exact mul_left_cancel₀ (Units.ne_zero (sl2A k ^ 2)) ((Units.mul_inv (sl2A k ^ 2)).trans h.symm)

/-- The loop parameter at `sl2A k` is `-2 cos(π / (k + 2))`. -/
theorem delta_sl2A (k : ℕ) :
    delta (sl2A k) = (-2 * Real.cos (Real.pi / ((k : ℝ) + 2)) : ℝ) := by
  rw [delta_eq_spin, sl2A_sq_coe, sl2A_sq_inv_coe]
  have hcos : Complex.cos ((Real.pi / ((k : ℝ) + 2) : ℝ) : ℂ) =
      (Complex.exp (Real.pi * Complex.I / ((k : ℂ) + 2)) +
        Complex.exp (-(Real.pi * Complex.I / ((k : ℂ) + 2)))) / 2 := by
    rw [Complex.cos]
    have h1 : ((Real.pi / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I / ((k : ℂ) + 2) := by push_cast; ring
    have h2 : -((Real.pi / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I =
        -(Real.pi * Complex.I / ((k : ℂ) + 2)) := by push_cast; ring
    rw [h1, h2]
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_cos, hcos]
  ring

private lemma sin_sl2_angle_pos (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    0 < Real.sin (Real.pi * (m : ℝ) / ((k : ℝ) + 2)) := by
  have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_lt : (m : ℝ) < (k : ℝ) + 2 := by exact_mod_cast (by omega : m < k + 2)
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hm_pos) hden) ?_
  rw [div_lt_iff₀ hden]
  nlinarith [Real.pi_pos]

/-- Closed sine-ratio formula for the Chebyshev quantum integers at `delta (sl2A k)`. -/
theorem qInt_delta_sl2A (k n : ℕ) :
    TauCeti.qInt ℂ (delta (sl2A k)) n =
      ((-1 : ℂ) ^ (n - 1) *
        ((Real.sin (Real.pi * (n : ℝ) / ((k : ℝ) + 2)) /
          Real.sin (Real.pi / ((k : ℝ) + 2)) : ℝ) : ℂ)) := by
  have hsin0 : Real.sin (Real.pi / ((k : ℝ) + 2)) ≠ 0 := by
    have h := sin_sl2_angle_pos k (m := 1) le_rfl (by omega)
    simpa only [Nat.cast_one, mul_one] using h.ne'
  suffices hall : ∀ m : ℕ,
      TauCeti.qInt ℂ (delta (sl2A k)) m =
        ((-1 : ℂ) ^ (m - 1) *
          ((Real.sin (Real.pi * (m : ℝ) / ((k : ℝ) + 2)) /
            Real.sin (Real.pi / ((k : ℝ) + 2)) : ℝ) : ℂ)) ∧
      TauCeti.qInt ℂ (delta (sl2A k)) (m + 1) =
        ((-1 : ℂ) ^ m *
          ((Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) / ((k : ℝ) + 2)) /
            Real.sin (Real.pi / ((k : ℝ) + 2)) : ℝ) : ℂ)) from (hall n).1
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [TauCeti.qInt_zero]
    · simp [TauCeti.qInt_one, div_self hsin0]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [TauCeti.qInt_add_two, ih.2, ih.1, delta_sl2A]
    set θ : ℝ := Real.pi / ((k : ℝ) + 2)
    have hmul : ∀ r : ℕ, Real.pi * (r : ℝ) / ((k : ℝ) + 2) = (r : ℝ) * θ := fun r ↦ by
      simp only [θ]; ring
    have htrig : Real.sin (((m + 2 : ℕ) : ℝ) * θ) + Real.sin ((m : ℝ) * θ) =
        2 * Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
      have h1 : (((m + 2 : ℕ) : ℝ) * θ + (m : ℝ) * θ) / 2 = ((m + 1 : ℕ) : ℝ) * θ := by
        push_cast; ring
      have h2 : (((m + 2 : ℕ) : ℝ) * θ - (m : ℝ) * θ) / 2 = θ := by push_cast; ring
      rw [Real.sin_add_sin, h1, h2]
    have hsin_eq :
        Real.sin (((m + 2 : ℕ) : ℝ) * θ) / Real.sin θ =
          2 * Real.cos θ * (Real.sin (((m + 1 : ℕ) : ℝ) * θ) / Real.sin θ) -
            Real.sin ((m : ℝ) * θ) / Real.sin θ := by
      rw [← mul_div_assoc (2 * Real.cos θ), ← sub_div]
      congr 1
      linarith [htrig]
    cases m with
    | zero =>
      simp only [hmul, Nat.cast_zero, Real.sin_zero, zero_div, Complex.ofReal_zero,
        mul_zero, sub_zero, pow_zero, one_mul]
      have h2 : Real.sin (((0 + 2 : ℕ) : ℝ) * θ) / Real.sin θ =
          2 * Real.cos θ * (Real.sin (((0 + 1 : ℕ) : ℝ) * θ) / Real.sin θ) := by
        simpa using hsin_eq
      rw [h2]
      push_cast
      ring
    | succ r =>
      have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      rw [hsub]
      simp only [hmul]
      rw [hsin_eq]
      push_cast
      rw [pow_succ, pow_succ]
      ring

/-- Every quantum integer `[m]` for `1 ≤ m ≤ k + 1` at `delta (sl2A k)` is a unit in `ℂ`. -/
theorem isUnit_qInt_sl2A (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    IsUnit (TauCeti.qInt ℂ (delta (sl2A k)) m) := by
  rw [isUnit_iff_ne_zero, qInt_delta_sl2A]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.ofReal_ne_zero.mpr ?_)
  have h1 := (sin_sl2_angle_pos k hm1 hmk).ne'
  have h2 : Real.sin (Real.pi / ((k : ℝ) + 2)) ≠ 0 := by
    simpa only [Nat.cast_one, mul_one] using (sin_sl2_angle_pos k (m := 1) le_rfl (by omega)).ne'
  exact div_ne_zero h1 h2

lemma isUnit_qInt_sl2A_Icc (k n : ℕ) (hn : n ≤ k + 1) :
    ∀ m ∈ Finset.Icc 1 n, IsUnit (TauCeti.qInt ℂ (delta (sl2A k)) m) := fun _ hm ↦
  isUnit_qInt_sl2A k (Finset.mem_Icc.mp hm).1 (le_trans (Finset.mem_Icc.mp hm).2 hn)

/-- The loop parameter `delta (sl2A k)` is nonzero whenever `1 ≤ k`. -/
theorem delta_sl2A_ne_zero {k : ℕ} (hk : 1 ≤ k) : delta (sl2A k) ≠ 0 := by
  have hu := isUnit_qInt_sl2A k (m := 2) (by omega) (by omega)
  rw [TauCeti.qInt_two, isUnit_iff_ne_zero] at hu
  exact hu

/-- The `(k + 2)`-th quantum integer vanishes at `delta (sl2A k)`. -/
theorem qInt_delta_sl2A_top (k : ℕ) :
    TauCeti.qInt ℂ (delta (sl2A k)) (k + 2) = 0 := by
  rw [qInt_delta_sl2A]
  have harg : Real.pi * ((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 2) = Real.pi := by
    have hden : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [hden]
  rw [harg, Real.sin_pi, zero_div, Complex.ofReal_zero, mul_zero]

/-- For every weight `j : sl2Alcove k`, `(-1)^j * [j + 1] = sl2QDim k j`. -/
theorem sign_mul_qInt_eq_sl2QDim (k : ℕ) (j : sl2Alcove k) :
    (-1 : ℂ) ^ j.val * TauCeti.qInt ℂ (delta (sl2A k)) (j.val + 1) = (sl2QDim k j : ℂ) := by
  rw [qInt_delta_sl2A, Nat.add_sub_cancel, ← mul_assoc, ← mul_pow,
    show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul, sl2QDim_eq_div_sin]
  push_cast
  rfl

/-! ### Part C: Jones--Wenzl Projections `jwProj k j` in `SpinTL (sl2A k)` -/

/-- The `j`-th Jones--Wenzl projection `jwProj k j : of (sl2A k) j ⟶ of (sl2A k) j`. -/
@[expose] noncomputable def jwProj (k j : ℕ) : of (sl2A k) j ⟶ of (sl2A k) j :=
  (tlToSpinTL (sl2A k) j (jonesWenzl (delta (sl2A k)) j)).asHom

lemma jwProj_def (k j : ℕ) :
    jwProj k j = (tlToSpinTL (sl2A k) j (jonesWenzl (delta (sl2A k)) j)).asHom := rfl

private abbrev homMat {A : ℂˣ} {n m : ℕ} (f : of A n ⟶ of A m) :
    Matrix (Fin m → Bool) (Fin n → Bool) ℂ := f.val

private lemma homMat_comp {A : ℂˣ} {n m r : ℕ} (f : of A n ⟶ of A m) (g : of A m ⟶ of A r) :
    homMat (f ≫ g) = homMat g * homMat f := rfl

private lemma homMat_zero {A : ℂˣ} {n m : ℕ} :
    homMat (0 : of A n ⟶ of A m) = 0 := rfl

private noncomputable abbrev jwMat (k j : ℕ) : Matrix (Fin j → Bool) (Fin j → Bool) ℂ :=
  homMat (jwProj k j)

@[simp]
lemma jwProj_zero (k : ℕ) : jwProj k 0 = 𝟙 (of (sl2A k) 0) := by
  rw [jwProj_def, jonesWenzl_zero, map_one]; rfl

@[simp]
lemma jwProj_one (k : ℕ) : jwProj k 1 = 𝟙 (of (sl2A k) 1) := by
  rw [jwProj_def, jonesWenzl_one, map_one]; rfl

lemma jwProj_idem {k j : ℕ} (hj : j ≤ k + 1) : jwProj k j ≫ jwProj k j = jwProj k j := by
  have hid := (isIdempotentElem_jonesWenzl (isUnit_qInt_sl2A_Icc k j hj)).eq
  have h := congrArg (fun x ↦ (tlToSpinTL (sl2A k) j x).asHom) hid
  rw [map_mul] at h
  exact h

lemma genAt_comp_jwProj {k j : ℕ} (hj : j ≤ k + 1) (i : Fin (j - 1)) :
    genAt (sl2A k) j i ≫ jwProj k j = 0 := by
  have h := congrArg (fun x ↦ (tlToSpinTL (sl2A k) j x).asHom)
    (jonesWenzl_mul_e (isUnit_qInt_sl2A_Icc k j hj) i)
  rw [map_mul, map_zero, End.mul_asHom, tlToSpinTL_e] at h
  exact h

lemma jwProj_comp_genAt {k j : ℕ} (hj : j ≤ k + 1) (i : Fin (j - 1)) :
    jwProj k j ≫ genAt (sl2A k) j i = 0 := by
  have h := congrArg (fun x ↦ (tlToSpinTL (sl2A k) j x).asHom)
    (e_mul_jonesWenzl (isUnit_qInt_sl2A_Icc k j hj) i)
  rw [map_mul, map_zero, End.mul_asHom, tlToSpinTL_e] at h
  exact h

/-- The `(m + 1)`-strand endomorphism obtained by placing `jwProj k m` on the first `m` strands
with one free strand on the right, typed strictly on `of (sl2A k) (m + 1)`. -/
private noncomputable def jwLeft (k m : ℕ) : of (sl2A k) (m + 1) ⟶ of (sl2A k) (m + 1) :=
  eqToHom (SpinTL.ext (by simp only [tensorObj_len, len_of])) ≫
    (jwProj k m ▷ of (sl2A k) 1) ≫
    eqToHom (SpinTL.ext (by simp only [tensorObj_len, len_of]))

private lemma homMat_jwLeft (k m : ℕ) :
    homMat (jwLeft k m) =
      matTensor (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  have h1 : (jwLeft k m).val =
      (matCast (rfl : m + 1 = m + 1) * matTensor (jwMat k m) 1) *
        matCast (rfl : m + 1 = m + 1) := by
    unfold jwLeft
    rw [comp_val, comp_val, eqToHom_val, eqToHom_val, whiskerRight_val]
    rfl
  have h2 : (matCast (rfl : m + 1 = m + 1) * matTensor (jwMat k m) 1) *
      matCast (rfl : m + 1 = m + 1) = matTensor (jwMat k m) 1 := by
    rw [matCast_rfl, Matrix.one_mul, Matrix.mul_one]
  exact h1.trans h2

private lemma jwLeft_eq_strandIncl (k r : ℕ) :
    jwLeft k (r + 1) =
      (tlToSpinTL (sl2A k) (r + 2) (strandIncl (jonesWenzl (delta (sl2A k)) (r + 1)))).asHom := by
  ext : 1
  have h := congrArg homMat
    (tlToSpinTL_strandIncl (sl2A k) r (jonesWenzl (delta (sl2A k)) (r + 1)))
  exact (homMat_jwLeft k (r + 1)).trans h.symm

private lemma jwLeft_idem {k m : ℕ} (hm : m ≤ k + 1) :
    jwLeft k m ≫ jwLeft k m = jwLeft k m := by
  unfold jwLeft
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (jwProj k m ▷ of (sl2A k) 1), ← MonoidalCategory.comp_whiskerRight,
    jwProj_idem hm]

private lemma jwLeft_comp_jwProj {k m : ℕ} (hm : m + 1 ≤ k + 1) :
    jwLeft k m ≫ jwProj k (m + 1) = jwProj k (m + 1) := by
  cases m with
  | zero =>
    unfold jwLeft
    simp only [jwProj_zero, id_whiskerRight, Category.assoc, Category.id_comp, eqToHom_trans_assoc,
      eqToHom_refl]
  | succ r =>
    rw [jwLeft_eq_strandIncl]
    have h := congrArg (fun x ↦ (tlToSpinTL (sl2A k) (r + 2) x).asHom)
      (jonesWenzl_mul_strandIncl_jonesWenzl (isUnit_qInt_sl2A_Icc k (r + 1) (by omega)))
    rw [map_mul] at h
    exact h

private lemma jwProj_comp_jwLeft {k m : ℕ} (hm : m + 1 ≤ k + 1) :
    jwProj k (m + 1) ≫ jwLeft k m = jwProj k (m + 1) := by
  cases m with
  | zero =>
    unfold jwLeft
    simp only [jwProj_zero, id_whiskerRight, Category.id_comp, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  | succ r =>
    rw [jwLeft_eq_strandIncl]
    have h := congrArg (fun x ↦ (tlToSpinTL (sl2A k) (r + 2) x).asHom)
      (strandIncl_jonesWenzl_mul_jonesWenzl (isUnit_qInt_sl2A_Icc k (r + 1) (by omega)))
    rw [map_mul] at h
    exact h

private lemma cupAt_mul_capAt_eq_genAt_val (A : ℂˣ) (a b : ℕ) :
    cupAt (A ^ 2) a b * capAt (A ^ 2) a b =
      homMat (genAt A (a + 2 + b) ⟨a, by omega⟩) := by
  have ha : a + 1 < a + 2 + b := by omega
  rw [cupAt_def, capAt_def, matTensor_mul, matTensor_mul, Matrix.one_mul, Matrix.one_mul]
  change _ = (genAt A (a + 2 + b) ⟨a, by omega⟩).val
  rw [genAt_val]
  ext s t
  simp only [matTensor_apply, Matrix.one_apply, Matrix.mul_apply, cupMat_apply, capMat_apply,
    spinGenerator_apply, Finset.univ_unique, Finset.sum_singleton]
  have hiff :
      ((fun j : Fin a ↦ s (Fin.castAdd b (Fin.castAdd 2 j))) =
          (fun j : Fin a ↦ t (Fin.castAdd b (Fin.castAdd 2 j))) ∧
        (fun j : Fin b ↦ s (Fin.natAdd (a + 2) j)) =
          (fun j : Fin b ↦ t (Fin.natAdd (a + 2) j))) ↔
      (∀ l ∉ ({(⟨a, by omega⟩ : Fin (a + 2 + b)), ⟨a + 1, ha⟩} : Finset (Fin (a + 2 + b))),
        s l = t l) := by
    constructor
    · rintro ⟨h1, h2⟩ l hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      have hl1 : l.val ≠ a := fun h ↦ hl.1 (Fin.ext h)
      have hl2 : l.val ≠ a + 1 := fun h ↦ hl.2 (Fin.ext h)
      by_cases hlt : l.val < a
      · have h := congr_fun h1 ⟨l.val, hlt⟩
        convert h using 2 <;> exact Fin.ext (by simp)
      · have hgt : a + 2 ≤ l.val := by omega
        have h := congr_fun h2 ⟨l.val - (a + 2), by omega⟩
        convert h using 2 <;> exact Fin.ext (by simp; omega)
    · intro h
      refine ⟨funext fun j ↦ h _ ?_, funext fun j ↦ h _ ?_⟩
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
  by_cases hall :
      ∀ l ∉ ({(⟨a, by omega⟩ : Fin (a + 2 + b)), ⟨a + 1, ha⟩} : Finset (Fin (a + 2 + b))),
        s l = t l
  · obtain ⟨h1, h2⟩ := hiff.mpr hall
    simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
    exact (ite_eq_left hall).symm ▸ congrArg₂ (· * ·)
      (congrArg₂ (spinCup (A ^ 2)) (congrArg s (Fin.ext (by simp)))
        (congrArg s (Fin.ext (by simp))))
      (congrArg₂ (spinCap (A ^ 2)) (congrArg t (Fin.ext (by simp)))
        (congrArg t (Fin.ext (by simp))))
  · have hnot : ¬ ((fun j : Fin a ↦ s (Fin.castAdd b (Fin.castAdd 2 j))) =
        (fun j : Fin a ↦ t (Fin.castAdd b (Fin.castAdd 2 j))) ∧
        (fun j : Fin b ↦ s (Fin.natAdd (a + 2) j)) =
        (fun j : Fin b ↦ t (Fin.natAdd (a + 2) j))) :=
      fun hp ↦ hall (hiff.mp hp)
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · simp only [h1, ↓reduceIte, zero_mul]
      exact (ite_eq_right hall).symm
    · simp only [h2, ↓reduceIte, mul_zero]
      exact (ite_eq_right hall).symm

private lemma capAt_mul_jwProj_val {k a b : ℕ} (hk : 1 ≤ k) (h : a + 2 + b ≤ k + 1) :
    capAt ((sl2A k) ^ 2) a b * jwMat k (a + 2 + b) = 0 := by
  have hgen :
      homMat (genAt (sl2A k) (a + 2 + b) ⟨a, by omega⟩) * jwMat k (a + 2 + b) = 0 := by
    simpa only [homMat_comp, homMat_zero] using
      congrArg homMat (jwProj_comp_genAt h ⟨a, by omega⟩)
  rw [← cupAt_mul_capAt_eq_genAt_val] at hgen
  have hmul := congrArg (capAt ((sl2A k) ^ 2) a b * ·) hgen
  simp only [Matrix.mul_zero, ← Matrix.mul_assoc, capAt_mul_cupAt_same, ← delta_eq_spin,
    Matrix.smul_mul, Matrix.one_mul] at hmul
  exact (smul_eq_zero.mp hmul).resolve_left (delta_sl2A_ne_zero hk)

private lemma jwProj_val_mul_cupAt {k a b : ℕ} (hk : 1 ≤ k) (h : a + 2 + b ≤ k + 1) :
    jwMat k (a + 2 + b) * cupAt ((sl2A k) ^ 2) a b = 0 := by
  have hgen :
      jwMat k (a + 2 + b) * homMat (genAt (sl2A k) (a + 2 + b) ⟨a, by omega⟩) = 0 := by
    simpa only [homMat_comp, homMat_zero] using
      congrArg homMat (genAt_comp_jwProj h ⟨a, by omega⟩)
  rw [← cupAt_mul_capAt_eq_genAt_val] at hgen
  have hmul := congrArg (· * cupAt ((sl2A k) ^ 2) a b) hgen
  simp only [Matrix.zero_mul, Matrix.mul_assoc, capAt_mul_cupAt_same, ← delta_eq_spin,
    Matrix.mul_smul, Matrix.mul_one] at hmul
  exact (smul_eq_zero.mp hmul).resolve_left (delta_sl2A_ne_zero hk)

private lemma goodMem_sandwich {k : ℕ} (hk : 1 ≤ k) {n m : ℕ}
    {M : Matrix (Fin m → Bool) (Fin n → Bool) ℂ} (hM : GoodMem ((sl2A k) ^ 2) M) :
    (n ≤ k + 1 → m ≤ k + 1 → n ≠ m → jwMat k m * M * jwMat k n = 0) ∧
    (∀ hnm : n = m, n ≤ k + 1 → ∃ c : ℂ,
      jwMat k m * M * jwMat k n = c • (matCast hnm * jwMat k n)) := by
  induction hM with
  | id r =>
    refine ⟨fun _ _ hne ↦ (hne rfl).elim, fun hnm hr ↦ ⟨1, ?_⟩⟩
    have hid : jwMat k r * jwMat k r = jwMat k r := congrArg homMat (jwProj_idem hr)
    simp only [Matrix.mul_one, matCast_rfl, Matrix.one_mul, one_smul, hid]
  | zero =>
    exact ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ ⟨0, by simp⟩⟩
  | add _ _ ih1 ih2 =>
    refine ⟨fun hn hm hne ↦ by
      rw [Matrix.mul_add, Matrix.add_mul, ih1.1 hn hm hne, ih2.1 hn hm hne, add_zero],
      fun hnm hn ↦ ?_⟩
    obtain ⟨c1, hc1⟩ := ih1.2 hnm hn
    obtain ⟨c2, hc2⟩ := ih2.2 hnm hn
    exact ⟨c1 + c2, by rw [Matrix.mul_add, Matrix.add_mul, hc1, hc2, add_smul]⟩
  | smul c _ ih =>
    refine ⟨fun hn hm hne ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, ih.1 hn hm hne, smul_zero],
      fun hnm hn ↦ ?_⟩
    obtain ⟨c1, hc1⟩ := ih.2 hnm hn
    exact ⟨c * c1, by rw [Matrix.mul_smul, Matrix.smul_mul, hc1, smul_smul]⟩
  | @capLeft a b m' h _ _ =>
    refine ⟨fun hn _ _ ↦ ?_, fun _ hn ↦ ⟨0, ?_⟩⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, capAt_mul_jwProj_val hk hn, Matrix.mul_zero,
        Matrix.mul_zero]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, capAt_mul_jwProj_val hk hn, Matrix.mul_zero,
        Matrix.mul_zero, zero_smul]
  | @cupRight n' a b h _ _ =>
    refine ⟨fun _ hm _ ↦ ?_, fun hnm hn ↦ ⟨0, ?_⟩⟩
    · rw [← Matrix.mul_assoc, jwProj_val_mul_cupAt hk hm, Matrix.zero_mul, Matrix.zero_mul]
    · have hm : a + 2 + b ≤ k + 1 := hnm ▸ hn
      rw [← Matrix.mul_assoc, jwProj_val_mul_cupAt hk hm, Matrix.zero_mul, Matrix.zero_mul,
        zero_smul]

/-- Schur orthogonality: no nonzero morphism between distinct Jones--Wenzl projections for
`n, m ≤ k + 1`. -/
theorem jwProj_comp_hom_comp_jwProj_eq_zero {k n m : ℕ} (hk : 1 ≤ k)
    (hn : n ≤ k + 1) (hm : m ≤ k + 1) (hnm : n ≠ m) (f : of (sl2A k) n ⟶ of (sl2A k) m) :
    jwProj k n ≫ f ≫ jwProj k m = 0 := by
  have hf : GoodMem ((sl2A k) ^ 2) (homMat f) := f.mem.toGoodMem
  ext : 1
  change jwMat k m * homMat f * jwMat k n = 0
  exact (goodMem_sandwich hk hf).1 hn hm hnm

/-- Schur's lemma: every endomorphism of a Jones--Wenzl projection (`n ≤ k + 1`) is a scalar
multiple of `jwProj k n`. -/
theorem jwProj_comp_end_comp_jwProj_eq_smul {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k + 1)
    (f : of (sl2A k) n ⟶ of (sl2A k) n) :
    ∃ c : ℂ, jwProj k n ≫ f ≫ jwProj k n = c • jwProj k n := by
  have hf : GoodMem ((sl2A k) ^ 2) (homMat f) := f.mem.toGoodMem
  obtain ⟨c, hc⟩ := (goodMem_sandwich hk hf).2 rfl hn
  refine ⟨c, ?_⟩
  ext : 1
  change jwMat k n * homMat f * jwMat k n = c • jwMat k n
  simpa only [matCast_rfl, Matrix.one_mul] using hc

/-- The scalar value of the categorical right trace of `jwProj k j` (`j ≤ k + 1`). -/
theorem rightTrace_jwProj_val {k j : ℕ} (hj : j ≤ k + 1) :
    ((TauCeti.rightTrace (jwProj k j)).val :
        Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) Fin.elim0 Fin.elim0 =
      (-1 : ℂ) ^ j * TauCeti.qInt ℂ (delta (sl2A k)) (j + 1) := by
  rw [jwProj_def, rightTrace_tlToSpinTL_eq_markovTrace,
    markovTrace_jonesWenzl _ _ (isUnit_qInt_sl2A_Icc k j hj)]

/-- The categorical right trace of `jwProj k j.1` equals the positive quantum dimension
`sl2QDim k j` for every weight `j : sl2Alcove k`. -/
theorem rightTrace_jwProj (k : ℕ) (j : sl2Alcove k) :
    TauCeti.rightTrace (jwProj k j.val) = (sl2QDim k j : ℂ) • 𝟙 (𝟙_ (SpinTL (sl2A k))) := by
  rw [hom_unit_eq_smul_id (TauCeti.rightTrace (jwProj k j.val)),
    rightTrace_jwProj_val (by omega), sign_mul_qInt_eq_sl2QDim]

/-- For every weight `j : sl2Alcove k`, `jwProj k j.1` is NOT negligible. -/
theorem jwProj_not_mem_negligible (k : ℕ) (j : sl2Alcove k) :
    jwProj k j.val ∉ (negligibleIdeal (sl2A k)).hom _ _ := by
  intro hmem
  have h0 : TauCeti.rightTrace (jwProj k j.val ≫ 𝟙 (of (sl2A k) j.val)) = 0 :=
    (mem_negligibleIdeal_hom.mp hmem) (𝟙 (of (sl2A k) j.val))
  rw [Category.comp_id, rightTrace_jwProj] at h0
  have hv := congrArg
    (fun f : 𝟙_ (SpinTL (sl2A k)) ⟶ 𝟙_ (SpinTL (sl2A k)) ↦
      (f.val : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) Fin.elim0 Fin.elim0) h0
  simp only [smul_val, id_val, zero_val, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply,
    smul_eq_mul, mul_one] at hv
  exact (sl2QDim_pos k j).ne' (Complex.ofReal_eq_zero.mp hv)

/-- The top Jones--Wenzl projection `jwProj k (k + 1)` belongs to the negligible ideal. -/
theorem jwProj_top_mem_negligible {k : ℕ} (hk : 1 ≤ k) :
    jwProj k (k + 1) ∈ (negligibleIdeal (sl2A k)).hom _ _ := by
  rw [mem_negligibleIdeal_hom]
  intro g
  have hid : jwProj k (k + 1) ≫ jwProj k (k + 1) = jwProj k (k + 1) := jwProj_idem le_rfl
  obtain ⟨c, hc⟩ := jwProj_comp_end_comp_jwProj_eq_smul hk le_rfl g
  have htr : TauCeti.rightTrace (jwProj k (k + 1)) = 0 := by
    rw [hom_unit_eq_smul_id (TauCeti.rightTrace (jwProj k (k + 1))),
      rightTrace_jwProj_val le_rfl, qInt_delta_sl2A_top, mul_zero, zero_smul]
  calc TauCeti.rightTrace (jwProj k (k + 1) ≫ g)
      = TauCeti.rightTrace (jwProj k (k + 1) ≫ jwProj k (k + 1) ≫ g) := by
          rw [← Category.assoc, hid]
    _ = TauCeti.rightTrace (jwProj k (k + 1) ≫ g ≫ jwProj k (k + 1)) := by
          rw [TauCeti.rightTrace_comm, Category.assoc]
    _ = TauCeti.rightTrace (c • jwProj k (k + 1)) := by rw [hc]
    _ = c • TauCeti.rightTrace (jwProj k (k + 1)) := TauCeti.rightTrace_smul c _
    _ = 0 := by rw [htr, smul_zero]

/-! ### Part C2: Ribbon Twist Eigenvalue on `jwProj k j` -/

private lemma associator_hom_eq {A : ℂˣ} (X Y Z : SpinTL A) :
    (α_ X Y Z).hom = eqToHom (SpinTL.ext (Nat.add_assoc X.len Y.len Z.len)) := rfl

private lemma associator_inv_eq {A : ℂˣ} (X Y Z : SpinTL A) :
    (α_ X Y Z).inv = eqToHom (SpinTL.ext (Nat.add_assoc X.len Y.len Z.len).symm) := rfl

private lemma leftUnitor_hom_eq {A : ℂˣ} (X : SpinTL A) :
    (λ_ X).hom = eqToHom (SpinTL.ext (Nat.zero_add X.len)) := rfl

private lemma leftUnitor_inv_eq {A : ℂˣ} (X : SpinTL A) :
    (λ_ X).inv = eqToHom (SpinTL.ext (Nat.zero_add X.len).symm) := rfl

private lemma rightUnitor_hom_eq {A : ℂˣ} (X : SpinTL A) :
    (ρ_ X).hom = eqToHom (SpinTL.ext (Nat.add_zero X.len)) := rfl

private lemma rightUnitor_inv_eq {A : ℂˣ} (X : SpinTL A) :
    (ρ_ X).inv = eqToHom (SpinTL.ext (Nat.add_zero X.len).symm) := rfl

private lemma whiskerRight_eq_of_eq {A : ℂˣ} {X Y Z W : SpinTL A} (f : X ⟶ Y) (h : Z = W) :
    f ▷ Z = eqToHom (congrArg (X ⊗ ·) h) ≫ (f ▷ W) ≫ eqToHom (congrArg (Y ⊗ ·) h.symm) := by
  subst h; simp

private lemma whiskerLeft_eq_of_eq {A : ℂˣ} {X Y Z W : SpinTL A} (h : X = Y) (f : Z ⟶ W) :
    X ◁ f = eqToHom (congrArg (· ⊗ Z) h) ≫ (Y ◁ f) ≫ eqToHom (congrArg (· ⊗ W) h.symm) := by
  subst h; simp

private lemma whisker_reassoc_right {A : ℂˣ} (a b : ℕ) {X Y : SpinTL A} (f : X ⟶ Y)
    (hL : (of A a ⊗ (X ⊗ of A 1)) ⊗ of A b = (of A a ⊗ X) ⊗ of A (1 + b))
    (hR : (of A a ⊗ Y) ⊗ of A (1 + b) = (of A a ⊗ (Y ⊗ of A 1)) ⊗ of A b) :
    (of A a ◁ (f ▷ of A 1)) ▷ of A b =
      eqToHom hL ≫ ((of A a ◁ f) ▷ of A (1 + b)) ≫ eqToHom hR := by
  have h1 := MonoidalCategory.associator_naturality (𝟙 (of A a)) f (𝟙 (of A 1))
  simp only [id_tensorHom, tensorHom_id] at h1
  have h1' : of A a ◁ (f ▷ of A 1) =
      (α_ (of A a) X (of A 1)).inv ≫ ((of A a ◁ f) ▷ of A 1) ≫ (α_ (of A a) Y (of A 1)).hom := by
    rw [Iso.eq_inv_comp, ← h1]
  have h2 := MonoidalCategory.associator_naturality (of A a ◁ f) (𝟙 (of A 1)) (𝟙 (of A b))
  simp only [tensorHom_id, id_whiskerRight] at h2
  have h2' : ((of A a ◁ f) ▷ of A 1) ▷ of A b =
      (α_ (of A a ⊗ X) (of A 1) (of A b)).hom ≫
        ((of A a ◁ f) ▷ (of A 1 ⊗ of A b)) ≫
        (α_ (of A a ⊗ Y) (of A 1) (of A b)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, h2]
  have h1b : of A 1 ⊗ of A b = of A (1 + b) := SpinTL.ext (by simp only [tensorObj_len, len_of])
  rw [h1', MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight, h2',
    whiskerRight_eq_of_eq (of A a ◁ f) h1b, associator_hom_eq, associator_inv_eq,
    associator_hom_eq, associator_inv_eq]
  simp only [eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma whisker_reassoc_left {A : ℂˣ} (a m b : ℕ) {X Y : SpinTL A} (f : X ⟶ Y)
    (hL : (of A a ⊗ (of A m ⊗ X)) ⊗ of A b = (of A (a + m) ⊗ X) ⊗ of A b)
    (hR : (of A (a + m) ⊗ Y) ⊗ of A b = (of A a ⊗ (of A m ⊗ Y)) ⊗ of A b) :
    (of A a ◁ (of A m ◁ f)) ▷ of A b =
      eqToHom hL ≫ ((of A (a + m) ◁ f) ▷ of A b) ≫ eqToHom hR := by
  have h1 := MonoidalCategory.associator_naturality (𝟙 (of A a)) (𝟙 (of A m)) f
  simp only [id_tensorHom, whiskerLeft_id] at h1
  have h1' : of A a ◁ (of A m ◁ f) =
      (α_ (of A a) (of A m) X).inv ≫ ((of A a ⊗ of A m) ◁ f) ≫ (α_ (of A a) (of A m) Y).hom := by
    rw [Iso.eq_inv_comp, ← h1]
  have ham : of A a ⊗ of A m = of A (a + m) := SpinTL.ext (by simp only [tensorObj_len, len_of])
  rw [h1', whiskerLeft_eq_of_eq ham f, associator_hom_eq, associator_inv_eq]
  simp only [MonoidalCategory.comp_whiskerRight, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]

private lemma whisker_braid11_comp_jwProj {k n a b : ℕ} (hn : n ≤ k + 1)
    (h : (of (sl2A k) a ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b = of (sl2A k) n) :
    ((of (sl2A k) a ◁ (β_ (of (sl2A k) 1) (of (sl2A k) 1)).hom) ▷ of (sl2A k) b) ≫
        eqToHom h ≫ jwProj k n =
      (sl2A k : ℂ) • (eqToHom h ≫ jwProj k n) := by
  have hab : a + 2 + b = n := by
    simpa only [tensorObj_len, len_of] using congrArg SpinTL.len h
  rw [braiding_one_one, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    whiskerLeft_eqToHom, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_whiskerRight,
    braid11_def]
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, whiskerLeft_id,
    id_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.assoc, Category.id_comp, eqToHom_trans_assoc]
  have hgen : ((of (sl2A k) a ◁ gen2 (sl2A k)) ▷ of (sl2A k) b) ≫
      eqToHom (SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)) ≫ jwProj k n = 0 := by
    have hkill : jwMat k n * homMat (genAt (sl2A k) n ⟨a, by omega⟩) = 0 := by
      simpa only [homMat_comp, homMat_zero] using
        congrArg homMat (genAt_comp_jwProj hn ⟨a, by omega⟩)
    have hgen_cast :
        homMat (genAt (sl2A k) n ⟨a, by omega⟩) =
          matCast hab * (cupAt ((sl2A k) ^ 2) a b * capAt ((sl2A k) ^ 2) a b) *
            matCast hab.symm := by
      rw [cupAt_mul_capAt_eq_genAt_val]
      subst hab
      simp only [matCast_rfl, Matrix.one_mul, Matrix.mul_one]
    let M : Matrix (Fin (a + 2 + b) → Bool) (Fin (a + 2 + b) → Bool) ℂ :=
      ((of (sl2A k) a ◁ gen2 (sl2A k)) ▷ of (sl2A k) b).val
    have hval : M = cupAt ((sl2A k) ^ 2) a b * capAt ((sl2A k) ^ 2) a b := by
      dsimp only [M]
      rw [whiskerRight_val, whiskerLeft_val, gen2_def, comp_val, cup_val, cap_val,
        cupAt_def, capAt_def, matTensor_mul, matTensor_mul, Matrix.one_mul, Matrix.one_mul]
      rfl
    ext : 1
    simp only [comp_val, eqToHom_val, zero_val]
    change jwMat k n * matCast hab * M = 0
    rw [hval]
    have hmul := congrArg (· * matCast hab) hkill
    rw [hgen_cast, Matrix.zero_mul] at hmul
    simpa only [Matrix.mul_assoc, matCast_mul_matCast, matCast_rfl, Matrix.mul_one] using hmul
  rw [hgen, Limits.comp_zero, smul_zero, add_zero]

private lemma braiding_hom_eq_of_eq {A : ℂˣ} {X₁ X₂ Y₁ Y₂ : SpinTL A}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) :
    (β_ X₁ Y₁).hom =
      eqToHom (congrArg₂ (· ⊗ ·) hX hY) ≫ (β_ X₂ Y₂).hom ≫
        eqToHom (congrArg₂ (· ⊗ ·) hY.symm hX.symm) := by
  subst hX; subst hY; simp

private lemma whisker_braid_one_left_comp_jwProj {k n : ℕ} (hn : n ≤ k + 1) :
    ∀ (m a b : ℕ)
      (h : (of (sl2A k) a ⊗ (of (sl2A k) m ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b = of (sl2A k) n)
      (h' : (of (sl2A k) a ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) m)) ⊗ of (sl2A k) b = of (sl2A k) n),
      ((of (sl2A k) a ◁ (β_ (of (sl2A k) 1) (of (sl2A k) m)).hom) ▷ of (sl2A k) b) ≫
          eqToHom h ≫ jwProj k n =
        (sl2A k : ℂ) ^ m • (eqToHom h' ≫ jwProj k n)
  | 0, a, b, h, h' => by
    have h0 : of (sl2A k) 0 = 𝟙_ (SpinTL (sl2A k)) := rfl
    have h10 : of (sl2A k) 1 ⊗ of (sl2A k) 0 = of (sl2A k) 0 ⊗ of (sl2A k) 1 :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have hβ : (β_ (of (sl2A k) 1) (of (sl2A k) 0)).hom = eqToHom h10 := by
      rw [braiding_hom_eq_of_eq rfl h0, braiding_tensorUnit_right, rightUnitor_hom_eq,
        leftUnitor_inv_eq]
      simp only [eqToHom_trans]
    rw [hβ, whiskerLeft_eqToHom, eqToHom_whiskerRight, pow_zero, one_smul, eqToHom_trans_assoc]
  | m + 1, a, b, h, h' => by
    have hlen : a + (m + 1 + 1) + b = n := by
      simpa only [tensorObj_len, len_of] using congrArg SpinTL.len h
    have hm1 : of (sl2A k) (m + 1) = of (sl2A k) m ⊗ of (sl2A k) 1 :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have he1 : of (sl2A k) 1 ⊗ of (sl2A k) (m + 1) =
        (of (sl2A k) 1 ⊗ of (sl2A k) m) ⊗ of (sl2A k) 1 :=
      SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have he2 : (of (sl2A k) m ⊗ of (sl2A k) 1) ⊗ of (sl2A k) 1 =
        of (sl2A k) m ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1) :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have he3 : of (sl2A k) m ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1) =
        of (sl2A k) (m + 1) ⊗ of (sl2A k) 1 :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have hhex : (β_ (of (sl2A k) 1) (of (sl2A k) (m + 1))).hom =
        eqToHom he1 ≫
          ((β_ (of (sl2A k) 1) (of (sl2A k) m)).hom ▷ of (sl2A k) 1) ≫
          eqToHom he2 ≫
          (of (sl2A k) m ◁ (β_ (of (sl2A k) 1) (of (sl2A k) 1)).hom) ≫
          eqToHom he3 := by
      rw [braiding_hom_eq_of_eq rfl hm1]
      have hh := BraidedCategory.hexagon_forward (of (sl2A k) 1) (of (sl2A k) m) (of (sl2A k) 1)
      have h2 := congrArg
        (fun f ↦ (α_ (of (sl2A k) 1) (of (sl2A k) m) (of (sl2A k) 1)).inv ≫ f ≫
          (α_ (of (sl2A k) m) (of (sl2A k) 1) (of (sl2A k) 1)).inv) hh
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h2
      rw [h2, associator_inv_eq, associator_hom_eq, associator_inv_eq]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hhex]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
    have hrL : (of (sl2A k) a ⊗ ((of (sl2A k) 1 ⊗ of (sl2A k) m) ⊗ of (sl2A k) 1)) ⊗
        of (sl2A k) b = (of (sl2A k) a ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) m)) ⊗ of (sl2A k) (1 + b) :=
      SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hrR : (of (sl2A k) a ⊗ (of (sl2A k) m ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) (1 + b) =
        (of (sl2A k) a ⊗ ((of (sl2A k) m ⊗ of (sl2A k) 1) ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b :=
      SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hlL : (of (sl2A k) a ⊗ (of (sl2A k) m ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1))) ⊗
        of (sl2A k) b = (of (sl2A k) (a + m) ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b :=
      SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    rw [whisker_reassoc_right a b _ hrL hrR, whisker_reassoc_left a m b _ hlL hlL.symm]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have h1 : (of (sl2A k) (a + m) ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b =
        of (sl2A k) n := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hstep1 := whisker_braid11_comp_jwProj hn (a := a + m) (b := b) h1
    rw [hstep1, Linear.comp_smul, Linear.comp_smul, eqToHom_trans_assoc]
    have h2 : (of (sl2A k) a ⊗ (of (sl2A k) m ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) (1 + b) =
        of (sl2A k) n := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have h2' : (of (sl2A k) a ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) m)) ⊗ of (sl2A k) (1 + b) =
        of (sl2A k) n := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hstep2 := whisker_braid_one_left_comp_jwProj hn m a (1 + b) h2 h2'
    rw [hstep2, smul_smul, Linear.comp_smul, eqToHom_trans_assoc, pow_succ, mul_comm]

private lemma whisker_braid_one_right_comp_jwProj {k n : ℕ} (hn : n ≤ k + 1) :
    ∀ (m a b : ℕ)
      (h : (of (sl2A k) a ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) m)) ⊗ of (sl2A k) b = of (sl2A k) n)
      (h' : (of (sl2A k) a ⊗ (of (sl2A k) m ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b = of (sl2A k) n),
      ((of (sl2A k) a ◁ (β_ (of (sl2A k) m) (of (sl2A k) 1)).hom) ▷ of (sl2A k) b) ≫
          eqToHom h ≫ jwProj k n =
        (sl2A k : ℂ) ^ m • (eqToHom h' ≫ jwProj k n)
  | 0, a, b, h, h' => by
    have h0 : of (sl2A k) 0 = 𝟙_ (SpinTL (sl2A k)) := rfl
    have h01 : of (sl2A k) 0 ⊗ of (sl2A k) 1 = of (sl2A k) 1 ⊗ of (sl2A k) 0 :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have hβ : (β_ (of (sl2A k) 0) (of (sl2A k) 1)).hom = eqToHom h01 := by
      rw [braiding_hom_eq_of_eq h0 rfl, braiding_tensorUnit_left, leftUnitor_hom_eq,
        rightUnitor_inv_eq]
      simp only [eqToHom_trans]
    rw [hβ, whiskerLeft_eqToHom, eqToHom_whiskerRight, pow_zero, one_smul, eqToHom_trans_assoc]
  | m + 1, a, b, h, h' => by
    have hlen : a + (1 + (m + 1)) + b = n := by
      simpa only [tensorObj_len, len_of] using congrArg SpinTL.len h
    have hm1 : of (sl2A k) (m + 1) = of (sl2A k) m ⊗ of (sl2A k) 1 :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have he1 : of (sl2A k) (m + 1) ⊗ of (sl2A k) 1 =
        of (sl2A k) m ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1) :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have he2 : of (sl2A k) m ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1) =
        (of (sl2A k) m ⊗ of (sl2A k) 1) ⊗ of (sl2A k) 1 :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have he3 : (of (sl2A k) 1 ⊗ of (sl2A k) m) ⊗ of (sl2A k) 1 =
        of (sl2A k) 1 ⊗ of (sl2A k) (m + 1) :=
      SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hhex : (β_ (of (sl2A k) (m + 1)) (of (sl2A k) 1)).hom =
        eqToHom he1 ≫
          (of (sl2A k) m ◁ (β_ (of (sl2A k) 1) (of (sl2A k) 1)).hom) ≫
          eqToHom he2 ≫
          ((β_ (of (sl2A k) m) (of (sl2A k) 1)).hom ▷ of (sl2A k) 1) ≫
          eqToHom he3 := by
      rw [braiding_hom_eq_of_eq hm1 rfl]
      have hh := BraidedCategory.hexagon_reverse (of (sl2A k) m) (of (sl2A k) 1) (of (sl2A k) 1)
      have h2 := congrArg
        (fun f ↦ (α_ (of (sl2A k) m) (of (sl2A k) 1) (of (sl2A k) 1)).hom ≫ f ≫
          (α_ (of (sl2A k) 1) (of (sl2A k) m) (of (sl2A k) 1)).hom) hh
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h2
      rw [h2, associator_hom_eq, associator_inv_eq, associator_hom_eq]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hhex]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
    have hlL : (of (sl2A k) a ⊗ (of (sl2A k) m ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1))) ⊗
        of (sl2A k) b = (of (sl2A k) (a + m) ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b :=
      SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hrL : (of (sl2A k) a ⊗ ((of (sl2A k) m ⊗ of (sl2A k) 1) ⊗ of (sl2A k) 1)) ⊗
        of (sl2A k) b = (of (sl2A k) a ⊗ (of (sl2A k) m ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) (1 + b) :=
      SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hrR : (of (sl2A k) a ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) m)) ⊗ of (sl2A k) (1 + b) =
        (of (sl2A k) a ⊗ ((of (sl2A k) 1 ⊗ of (sl2A k) m) ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b :=
      SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    rw [whisker_reassoc_left a m b _ hlL hlL.symm, whisker_reassoc_right a b _ hrL hrR]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have h1 : (of (sl2A k) a ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) m)) ⊗ of (sl2A k) (1 + b) =
        of (sl2A k) n := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have h1' : (of (sl2A k) a ⊗ (of (sl2A k) m ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) (1 + b) =
        of (sl2A k) n := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hstep1 := whisker_braid_one_right_comp_jwProj hn m a (1 + b) h1 h1'
    rw [hstep1, Linear.comp_smul, Linear.comp_smul, eqToHom_trans_assoc]
    have h2 : (of (sl2A k) (a + m) ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) b =
        of (sl2A k) n := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
    have hstep2 := whisker_braid11_comp_jwProj hn (a := a + m) (b := b) h2
    rw [hstep2, smul_smul, Linear.comp_smul, eqToHom_trans_assoc, pow_succ]

private lemma doubleBraiding_one_comp_jwProj {k j : ℕ} (hj : j + 1 ≤ k + 1) :
    eqToHom (SpinTL.ext (by simp only [tensorObj_len, len_of])) ≫
      (β_ (of (sl2A k) j) (of (sl2A k) 1)).hom ≫
      (β_ (of (sl2A k) 1) (of (sl2A k) j)).hom ≫
      eqToHom (SpinTL.ext (by simp only [tensorObj_len, len_of])) ≫ jwProj k (j + 1) =
      (sl2A k : ℂ) ^ (2 * j) • jwProj k (j + 1) := by
  have hun : ∀ {X Y : SpinTL (sl2A k)} (f : X ⟶ Y)
      (hX : (of (sl2A k) 0 ⊗ X) ⊗ of (sl2A k) 0 = X)
      (hY : Y = (of (sl2A k) 0 ⊗ Y) ⊗ of (sl2A k) 0),
      (of (sl2A k) 0 ◁ f) ▷ of (sl2A k) 0 = eqToHom hX ≫ f ≫ eqToHom hY := by
    intro X Y f hX hY
    have h0 : of (sl2A k) 0 = 𝟙_ (SpinTL (sl2A k)) := rfl
    have h1 : ((𝟙_ (SpinTL (sl2A k))) ◁ f) ▷ 𝟙_ (SpinTL (sl2A k)) =
        (ρ_ (𝟙_ (SpinTL (sl2A k)) ⊗ X)).hom ≫ ((𝟙_ (SpinTL (sl2A k))) ◁ f) ≫
          (ρ_ (𝟙_ (SpinTL (sl2A k)) ⊗ Y)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact MonoidalCategory.rightUnitor_naturality (𝟙_ (SpinTL (sl2A k)) ◁ f)
    have h2 : (𝟙_ (SpinTL (sl2A k))) ◁ f = (λ_ X).hom ≫ f ≫ (λ_ Y).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact MonoidalCategory.leftUnitor_naturality f
    rw [whiskerRight_eq_of_eq _ h0, whiskerLeft_eq_of_eq h0 f, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.comp_whiskerRight, eqToHom_whiskerRight, eqToHom_whiskerRight, h1, h2,
      rightUnitor_hom_eq, leftUnitor_hom_eq, leftUnitor_inv_eq, rightUnitor_inv_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have heL : (of (sl2A k) 0 ⊗ (of (sl2A k) j ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) 0 =
      of (sl2A k) (j + 1) := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
  have heR : (of (sl2A k) 0 ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) j)) ⊗ of (sl2A k) 0 =
      of (sl2A k) (j + 1) := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
  have hX1 : (of (sl2A k) 0 ⊗ (of (sl2A k) 1 ⊗ of (sl2A k) j)) ⊗ of (sl2A k) 0 =
      of (sl2A k) 1 ⊗ of (sl2A k) j := SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
  have hY1 : of (sl2A k) j ⊗ of (sl2A k) 1 =
      (of (sl2A k) 0 ⊗ (of (sl2A k) j ⊗ of (sl2A k) 1)) ⊗ of (sl2A k) 0 :=
    SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
  have h1 := whisker_braid_one_left_comp_jwProj hj j 0 0 heL heR
  rw [hun _ hX1 hY1] at h1
  have h1j : of (sl2A k) j ⊗ of (sl2A k) 1 = of (sl2A k) (j + 1) :=
    SpinTL.ext (by simp only [tensorObj_len, len_of])
  have hj1 : of (sl2A k) 1 ⊗ of (sl2A k) j = of (sl2A k) (j + 1) :=
    SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)
  have h1' : (β_ (of (sl2A k) 1) (of (sl2A k) j)).hom ≫ eqToHom h1j ≫ jwProj k (j + 1) =
      (sl2A k : ℂ) ^ j • (eqToHom hj1 ≫ jwProj k (j + 1)) := by
    have hc := congrArg (eqToHom hX1.symm ≫ ·) h1
    simpa only [Category.assoc, Linear.comp_smul, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] using hc
  have h2 := whisker_braid_one_right_comp_jwProj hj j 0 0 heR heL
  rw [hun _ hY1.symm hX1.symm] at h2
  have h2' : eqToHom h1j.symm ≫ (β_ (of (sl2A k) j) (of (sl2A k) 1)).hom ≫
      eqToHom hj1 ≫ jwProj k (j + 1) =
      (sl2A k : ℂ) ^ j • jwProj k (j + 1) := by
    have hc := congrArg (eqToHom heL.symm ≫ ·) h2
    simpa only [Category.assoc, Linear.comp_smul, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] using hc
  rw [h1', Linear.comp_smul, Linear.comp_smul, h2', smul_smul, ← pow_add, two_mul]

/-- The induced balanced twist on `of (sl2A k) j` acts on `jwProj k j` by the scalar
`A ^ (j * (j + 2))`. -/
theorem twist_comp_jwProj_pow (k : ℕ) :
    ∀ j : ℕ, j ≤ k + 1 →
      (TauCeti.balancedOfBraidedPivotal (SpinTL (sl2A k))).twist.hom.app (of (sl2A k) j) ≫
          jwProj k j =
        (sl2A k : ℂ) ^ (j * (j + 2)) • jwProj k j
  | 0, _ => by
    let _ : BalancedCategory (SpinTL (sl2A k)) := TauCeti.balancedOfBraidedPivotal (SpinTL (sl2A k))
    have hu : BalancedCategory.twist.hom.app (of (sl2A k) 0) = 𝟙 (of (sl2A k) 0) :=
      BalancedCategory.twist_hom_app_unit
    dsimp only [Functor.id_obj] at hu ⊢
    rw [hu, Category.id_comp]
    simp
  | j + 1, hj => by
    let _ : BalancedCategory (SpinTL (sl2A k)) := TauCeti.balancedOfBraidedPivotal (SpinTL (sl2A k))
    let θ (m : ℕ) : of (sl2A k) m ⟶ of (sl2A k) m :=
      BalancedCategory.twist.hom.app (of (sl2A k) m)
    have heq : of (sl2A k) (j + 1) = of (sl2A k) j ⊗ of (sl2A k) 1 :=
      SpinTL.ext (by simp only [tensorObj_len, len_of])
    have htw : θ (j + 1) =
        eqToHom heq ≫ (θ j ⊗ₘ θ 1) ≫
          (β_ (of (sl2A k) j) (of (sl2A k) 1)).hom ≫
          (β_ (of (sl2A k) 1) (of (sl2A k) j)).hom ≫ eqToHom heq.symm := by
      have hnat := BalancedCategory.twist.hom.naturality (eqToHom heq)
      simp only [Functor.id_obj, Functor.id_map] at hnat
      have h' := congrArg (· ≫ eqToHom heq.symm) hnat.symm
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
      change BalancedCategory.twist.hom.app (of (sl2A k) (j + 1)) = _
      rw [h']
      have ht := BalancedCategory.twist_tensor (of (sl2A k) j) (of (sl2A k) 1)
      change BalancedCategory.twist.hom.app (of (sl2A k) j ⊗ of (sl2A k) 1) =
        (θ j ⊗ₘ θ 1) ≫ (β_ (of (sl2A k) j) (of (sl2A k) 1)).hom ≫
          (β_ (of (sl2A k) 1) (of (sl2A k) j)).hom at ht
      rw [ht]
      simp only [Category.assoc]
    have hconj : eqToHom heq ≫ (θ j ⊗ₘ θ 1) ≫ eqToHom heq.symm ≫ jwProj k (j + 1) =
        ((sl2A k : ℂ) ^ (j * (j + 2)) * (sl2A k : ℂ) ^ 3) • jwProj k (j + 1) := by
      have hθ1 : θ 1 = (sl2A k : ℂ) ^ 3 • 𝟙 (of (sl2A k) 1) :=
        balancedOfBraidedPivotal_twist_one (sl2A k)
      rw [hθ1, tensorHom_def, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
        Linear.comp_smul, Category.comp_id, Linear.smul_comp, Linear.comp_smul]
      have hstep : eqToHom heq ≫ (θ j ▷ of (sl2A k) 1) ≫ eqToHom heq.symm ≫ jwProj k (j + 1) =
          (sl2A k : ℂ) ^ (j * (j + 2)) • jwProj k (j + 1) := by
        rw [← jwLeft_comp_jwProj hj]
        unfold jwLeft
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (θ j ▷ of (sl2A k) 1), ← MonoidalCategory.comp_whiskerRight,
          twist_comp_jwProj_pow k j (by omega), MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, Linear.comp_smul]
      rw [hstep, smul_smul, mul_comm]
    change θ (j + 1) ≫ jwProj k (j + 1) = _
    rw [htw]
    simp only [Category.assoc]
    have hdb : (β_ (of (sl2A k) j) (of (sl2A k) 1)).hom ≫
        (β_ (of (sl2A k) 1) (of (sl2A k) j)).hom ≫ eqToHom heq.symm ≫ jwProj k (j + 1) =
        (sl2A k : ℂ) ^ (2 * j) • (eqToHom heq.symm ≫ jwProj k (j + 1)) := by
      have hc := congrArg (eqToHom heq.symm ≫ ·) (doubleBraiding_one_comp_jwProj hj)
      simpa only [Category.assoc, Linear.comp_smul, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp] using hc
    rw [hdb, Linear.comp_smul, Linear.comp_smul, hconj, smul_smul, ← pow_add, ← pow_add]
    congr 2
    ring

/-- On every alcove weight `j : sl2Alcove k`, the balanced twist acts on `jwProj k j.1` by the
Kac--Peterson ribbon twist `sl2Twist k j`. -/
theorem jwProj_comp_twist (k : ℕ) (j : sl2Alcove k) :
    jwProj k j.val ≫
        (TauCeti.balancedOfBraidedPivotal (SpinTL (sl2A k))).twist.hom.app (of (sl2A k) j.val) =
      sl2Twist k j • jwProj k j.val := by
  have hnat :=
    (TauCeti.balancedOfBraidedPivotal (SpinTL (sl2A k))).twist.hom.naturality (jwProj k j.val)
  simp only [Functor.id_obj, Functor.id_map] at hnat
  rw [hnat, twist_comp_jwProj_pow k j.val
      (by omega), sl2Twist_def, sl2A_coe, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-! ### Part C3: Wenzl Recurrence and Trace Splitting in `SpinTL (sl2A k)` -/

/-- Strict-typed last-pair cap `of A (m + 2) ⟶ of A m`. -/
private def capLast (A : ℂˣ) (m : ℕ) : of A (m + 2) ⟶ of A m :=
  ⟨capAt (A ^ 2) m 0, by
    rw [capAt_def]
    exact TLMem.tensor (TLMem.tensor (TLMem.id m) TLMem.cap) (TLMem.id 0)⟩

/-- Strict-typed last-pair cup `of A m ⟶ of A (m + 2)`. -/
private def cupLast (A : ℂˣ) (m : ℕ) : of A m ⟶ of A (m + 2) :=
  ⟨cupAt (A ^ 2) m 0, by
    rw [cupAt_def]
    exact TLMem.tensor (TLMem.tensor (TLMem.id m) TLMem.cup) (TLMem.id 0)⟩

private lemma capLast_comp_cupLast (A : ℂˣ) (m : ℕ) :
    capLast A m ≫ cupLast A m = genAt A (m + 2) (Fin.last m) := by
  ext : 1
  exact cupAt_mul_capAt_eq_genAt_val A m 0

private noncomputable def jwDown (k m : ℕ) : of (sl2A k) (m + 2) ⟶ of (sl2A k) m :=
  jwLeft k (m + 1) ≫ capLast (sl2A k) m ≫ jwProj k m

private noncomputable def jwUp (k m : ℕ) : of (sl2A k) m ⟶ of (sl2A k) (m + 2) :=
  (TauCeti.qInt ℂ (delta (sl2A k)) (m + 1) *
    Ring.inverse (TauCeti.qInt ℂ (delta (sl2A k)) (m + 2))) •
    (jwProj k m ≫ cupLast (sl2A k) m ≫ jwLeft k (m + 1))

private lemma jwDown_left_absorb {k m : ℕ} (hm : m + 1 ≤ k + 1) :
    jwLeft k (m + 1) ≫ jwDown k m = jwDown k m := by
  dsimp only [jwDown]; rw [← Category.assoc, jwLeft_idem hm]

private lemma jwDown_right_absorb {k m : ℕ} (hm : m ≤ k + 1) :
    jwDown k m ≫ jwProj k m = jwDown k m := by
  dsimp only [jwDown]; rw [Category.assoc, Category.assoc, jwProj_idem hm]

private lemma jwUp_left_absorb {k m : ℕ} (hm : m ≤ k + 1) :
    jwProj k m ≫ jwUp k m = jwUp k m := by
  dsimp only [jwUp]; rw [Linear.comp_smul, ← Category.assoc, jwProj_idem hm]

private lemma jwUp_right_absorb {k m : ℕ} (hm : m + 1 ≤ k + 1) :
    jwUp k m ≫ jwLeft k (m + 1) = jwUp k m := by
  dsimp only [jwUp]; rw [Linear.smul_comp, Category.assoc, Category.assoc, jwLeft_idem hm]

private lemma jwProj_wenzl_split {k m : ℕ} (hk : 1 ≤ k) (hm : m + 2 ≤ k + 1) :
    jwProj k (m + 2) + jwDown k m ≫ jwUp k m = jwLeft k (m + 1) ∧
      jwUp k m ≫ jwDown k m = jwProj k m ∧
      jwProj k (m + 2) ≫ jwDown k m = 0 ∧
      jwUp k m ≫ jwProj k (m + 2) = 0 := by
  let A := sl2A k
  let c : ℂ := TauCeti.qInt ℂ (delta A) (m + 1) *
    Ring.inverse (TauCeti.qInt ℂ (delta A) (m + 2))
  have hcap_slide : jwLeft k (m + 1) ≫ capLast A m ≫ jwProj k m =
      jwLeft k (m + 1) ≫ capLast A m := by
    ext : 1
    change jwMat k m * capAt (A ^ 2) m 0 * homMat (jwLeft k (m + 1)) =
      capAt (A ^ 2) m 0 * homMat (jwLeft k (m + 1))
    have hcomm : jwMat k m * capAt (A ^ 2) m 0 =
        capAt (A ^ 2) m 0 *
          matTensor (matTensor (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
            (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      have ha : matTensor (jwMat k m) (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
          matTensor (matTensor (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
            (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
        have h := matTensor_assoc_right (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        simpa only [matTensor_one_one, matCast_rfl, Matrix.one_mul, Matrix.mul_one] using h
      rw [← ha, capAt_def, matTensor_rightUnitor, matTensor_mul, Matrix.one_mul, Matrix.mul_one]
      have h3 := matTensor_mul (jwMat k m) (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
        (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (capMat (A ^ 2))
      rw [Matrix.mul_one, Matrix.one_mul, matTensor_rightUnitor] at h3
      exact h3
    have habs : matTensor (matTensor (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
        (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * homMat (jwLeft k (m + 1)) =
        homMat (jwLeft k (m + 1)) := by
      have habs1 : homMat (jwLeft k m) * jwMat k (m + 1) = jwMat k (m + 1) := by
        simpa only [homMat_comp] using
          congrArg homMat (jwProj_comp_jwLeft (k := k) (m := m) (by omega))
      rw [homMat_jwLeft k (m + 1), ← homMat_jwLeft k m, matTensor_mul, Matrix.one_mul, habs1]
    rw [hcomm, Matrix.mul_assoc, habs]
  have hcup_slide : jwProj k m ≫ cupLast A m ≫ jwLeft k (m + 1) =
      cupLast A m ≫ jwLeft k (m + 1) := by
    ext : 1
    change homMat (jwLeft k (m + 1)) * cupAt (A ^ 2) m 0 * jwMat k m =
      homMat (jwLeft k (m + 1)) * cupAt (A ^ 2) m 0
    have hcomm : cupAt (A ^ 2) m 0 * jwMat k m =
        matTensor (matTensor (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * cupAt (A ^ 2) m 0 := by
      have ha : matTensor (jwMat k m) (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
          matTensor (matTensor (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
            (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
        have h := matTensor_assoc_right (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        simpa only [matTensor_one_one, matCast_rfl, Matrix.one_mul, Matrix.mul_one] using h
      rw [← ha, cupAt_def, matTensor_rightUnitor, matTensor_mul, Matrix.mul_one, Matrix.one_mul]
      have h3 := matTensor_mul (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (cupMat (A ^ 2))
        (jwMat k m) (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
      rw [Matrix.one_mul, Matrix.mul_one, matTensor_rightUnitor] at h3
      exact h3
    have habs : homMat (jwLeft k (m + 1)) *
        matTensor (matTensor (jwMat k m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = homMat (jwLeft k (m + 1)) := by
      have habs1 : jwMat k (m + 1) * homMat (jwLeft k m) = jwMat k (m + 1) := by
        simpa only [homMat_comp] using
          congrArg homMat (jwLeft_comp_jwProj (k := k) (m := m) (by omega))
      rw [homMat_jwLeft k (m + 1), ← homMat_jwLeft k m, matTensor_mul, Matrix.one_mul, habs1]
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, habs]
  have hpDown_simp : jwDown k m = jwLeft k (m + 1) ≫ capLast A m := hcap_slide
  have hiUp_simp : jwUp k m = c • (cupLast A m ≫ jwLeft k (m + 1)) := by
    dsimp only [jwUp, c, A]; rw [hcup_slide]
  have hsum : jwProj k (m + 2) + jwDown k m ≫ jwUp k m = jwLeft k (m + 1) := by
    have hw := congrArg (fun x ↦ (tlToSpinTL A (m + 2) x).asHom)
      (jonesWenzl_add_two (δ := delta A) m)
    rw [map_sub, map_smul, map_mul, map_mul] at hw
    simp only [End.sub_asHom, End.smul_asHom, End.mul_asHom, tlToSpinTL_e] at hw
    rw [← jwProj_def, ← jwLeft_eq_strandIncl, ← capLast_comp_cupLast] at hw
    have hprod : jwDown k m ≫ jwUp k m =
        c • (jwLeft k (m + 1) ≫ (capLast A m ≫ cupLast A m) ≫ jwLeft k (m + 1)) := by
      rw [hpDown_simp, hiUp_simp, Linear.comp_smul]
      simp only [Category.assoc]
    rw [← hprod] at hw
    exact add_eq_of_eq_sub hw
  have hcomp : jwUp k m ≫ jwDown k m = jwProj k m := by
    have hsand : jwProj k m ≫ (jwUp k m ≫ jwDown k m) ≫ jwProj k m = jwUp k m ≫ jwDown k m := by
      rw [Category.assoc, jwDown_right_absorb (by omega), ← Category.assoc,
        jwUp_left_absorb (by omega)]
    obtain ⟨μ, hμ⟩ := jwProj_comp_end_comp_jwProj_eq_smul hk (by omega) (jwUp k m ≫ jwDown k m)
    rw [hsand] at hμ
    have htr1 : TauCeti.rightTrace (jwUp k m ≫ jwDown k m) =
        TauCeti.rightTrace (jwLeft k (m + 1)) - TauCeti.rightTrace (jwProj k (m + 2)) := by
      rw [TauCeti.rightTrace_comm]
      have hp : jwDown k m ≫ jwUp k m = jwLeft k (m + 1) - jwProj k (m + 2) :=
        eq_sub_of_add_eq' hsum
      rw [hp, TauCeti.rightTrace_sub]
    have htr_lval :
        ((TauCeti.rightTrace (jwLeft k (m + 1))).val :
            Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) Fin.elim0 Fin.elim0 =
          (-1 : ℂ) ^ (m + 2) * (delta A * TauCeti.qInt ℂ (delta A) (m + 2)) := by
      rw [jwLeft_eq_strandIncl, rightTrace_tlToSpinTL_eq_markovTrace,
        (isMarkovTrace_markovTrace _ _).map_strandIncl,
        markovTrace_jonesWenzl _ _ (isUnit_qInt_sl2A_Icc k (m + 1) (by omega))]
    have htr_val :
        ((TauCeti.rightTrace (jwUp k m ≫ jwDown k m)).val :
            Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) Fin.elim0 Fin.elim0 =
          (-1 : ℂ) ^ m * TauCeti.qInt ℂ (delta A) (m + 1) := by
      rw [htr1, sub_val, Matrix.sub_apply, htr_lval, rightTrace_jwProj_val hm,
        TauCeti.qInt_add_two (delta A) (m + 1)]
      have hsign : (-1 : ℂ) ^ (m + 2) = (-1 : ℂ) ^ m := by rw [pow_add]; norm_num
      rw [hsign]
      ring
    have htr_rhs :
        ((TauCeti.rightTrace (jwUp k m ≫ jwDown k m)).val :
            Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) Fin.elim0 Fin.elim0 =
          μ * ((-1 : ℂ) ^ m * TauCeti.qInt ℂ (delta A) (m + 1)) := by
      rw [hμ, TauCeti.rightTrace_smul, smul_val, Matrix.smul_apply, smul_eq_mul,
        rightTrace_jwProj_val (by omega)]
    have hne : (-1 : ℂ) ^ m * TauCeti.qInt ℂ (delta A) (m + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (isUnit_iff_ne_zero.mp (isUnit_qInt_sl2A k (by omega) (by omega)))
    have hμ1 : μ = 1 := mul_right_cancel₀ hne (by rw [one_mul, ← htr_rhs, htr_val])
    rw [hμ, hμ1, one_smul]
  have hkill1 : jwProj k (m + 2) ≫ jwDown k m = 0 := by
    rw [hpDown_simp, ← Category.assoc, jwProj_comp_jwLeft hm]
    ext : 1
    exact capAt_mul_jwProj_val hk (a := m) (b := 0) hm
  have hkill2 : jwUp k m ≫ jwProj k (m + 2) = 0 := by
    rw [hiUp_simp, Linear.smul_comp, Category.assoc, jwLeft_comp_jwProj hm]
    suffices h0 : cupLast A m ≫ jwProj k (m + 2) = 0 by rw [h0, smul_zero]
    ext : 1
    exact jwProj_val_mul_cupAt hk (a := m) (b := 0) hm
  exact ⟨hsum, hcomp, hkill1, hkill2⟩

end SpinTL

/-! ### Part D: Semisimplified Category `Sl2TL k`, `jwObj`, and Pieri Splitting -/

/-- The quotient of `SpinTL (sl2A k)` by its negligible tensor ideal. -/
abbrev Sl2Quot (k : ℕ) : Type := TauCeti.MonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))

/-- The finite-biproduct (matrix) envelope of `Sl2Quot k`. -/
abbrev Sl2Mat (k : ℕ) : Type 1 := Mat_ (Sl2Quot k)

/-- The semisimplified level-$k$ Temperley--Lieb category `Karoubi (Mat_ (SpinTL / negligible))`. -/
abbrev Sl2TL (k : ℕ) : Type 1 := Karoubi (Sl2Mat k)

/-- `Sl2TL k` has binary biproducts inherited from its finite biproducts. -/
instance instHasBinaryBiproductsSl2TL (k : ℕ) : HasBinaryBiproducts (Sl2TL k) :=
  hasBinaryBiproducts_of_finite_biproducts (Sl2TL k)

/-- Canonical monoidal braided pivotal functor from `SpinTL (sl2A k)` into `Sl2Mat k`. -/
@[expose] noncomputable def toSl2Mat (k : ℕ) : SpinTL (SpinTL.sl2A k) ⥤ Sl2Mat k :=
  TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k)) ⋙
    Mat_.embedding (Sl2Quot k)

/-- Canonical monoidal braided pivotal functor from `SpinTL (sl2A k)` into `Sl2TL k`. -/
@[expose] noncomputable def toSl2TL (k : ℕ) : SpinTL (SpinTL.sl2A k) ⥤ Sl2TL k :=
  toSl2Mat k ⋙ toKaroubi (Sl2Mat k)

/-- `toSl2Mat k` is an additive functor. -/
noncomputable instance instAdditiveToSl2Mat (k : ℕ) : (toSl2Mat k).Additive :=
  inferInstanceAs
    ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k)) ⋙
      Mat_.embedding (Sl2Quot k)).Additive)

/-- `toSl2Mat k` is a `ℂ`-linear functor. -/
noncomputable instance instLinearToSl2Mat (k : ℕ) : (toSl2Mat k).Linear ℂ :=
  inferInstanceAs
    ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k)) ⋙
      Mat_.embedding (Sl2Quot k)).Linear ℂ)

/-- `toSl2Mat k` is a monoidal functor. -/
noncomputable instance instMonoidalToSl2Mat (k : ℕ) : (toSl2Mat k).Monoidal :=
  inferInstanceAs
    ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k)) ⋙
      Mat_.embedding (Sl2Quot k)).Monoidal)

/-- `toSl2TL k` is a monoidal functor. -/
noncomputable instance instMonoidalToSl2TL (k : ℕ) : (toSl2TL k).Monoidal :=
  inferInstanceAs ((toSl2Mat k ⋙ toKaroubi (Sl2Mat k)).Monoidal)

/-- The simple Jones--Wenzl object `jwObj k hk j` in `Sl2TL k` attached to `j : sl2Alcove k`. -/
@[expose] noncomputable def jwObj (k : ℕ) (_hk : 1 ≤ k) (j : sl2Alcove k) : Sl2TL k where
  X := (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) j.val)
  p := (toSl2Mat k).map (SpinTL.jwProj k j.val)
  idem := by
    rw [← Functor.map_comp, SpinTL.jwProj_idem (by omega)]

@[simp]
lemma jwObj_X (k : ℕ) (hk : 1 ≤ k) (j : sl2Alcove k) :
    (jwObj k hk j).X = (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) j.val) := rfl

@[simp]
lemma jwObj_p (k : ℕ) (hk : 1 ≤ k) (j : sl2Alcove k) :
    (jwObj k hk j).p = (toSl2Mat k).map (SpinTL.jwProj k j.val) := rfl

private lemma toSl2Mat_map_surjective (k : ℕ) {X Y : SpinTL (SpinTL.sl2A k)}
    (f : (toSl2Mat k).obj X ⟶ (toSl2Mat k).obj Y) :
    ∃ g : X ⟶ Y, (toSl2Mat k).map g = f := by
  obtain ⟨q, hq⟩ := (Mat_.embedding (Sl2Quot k)).map_surjective f
  obtain ⟨g, hg⟩ :=
    (TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map_surjective q
  refine ⟨g, ?_⟩
  change (Mat_.embedding (Sl2Quot k)).map
    ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map g) = f
  rw [hg, hq]

/-- Schur orthogonality in `Sl2TL k`: distinct `jwObj` objects have zero Hom space. -/
theorem hom_jwObj_eq_zero {k : ℕ} (hk : 1 ≤ k) {i j : sl2Alcove k} (hij : i ≠ j)
    (f : jwObj k hk i ⟶ jwObj k hk j) : f = 0 := by
  rw [Karoubi.hom_eq_zero_iff]
  obtain ⟨g, hg⟩ := toSl2Mat_map_surjective k f.f
  have hcomm : (jwObj k hk i).p ≫ f.f ≫ (jwObj k hk j).p = f.f := by
    rw [Karoubi.comp_p, Karoubi.p_comp]
  dsimp only [jwObj] at hcomm ⊢
  rw [← hcomm, ← hg, ← Functor.map_comp, ← Functor.map_comp,
    SpinTL.jwProj_comp_hom_comp_jwProj_eq_zero hk (by omega) (by omega)
      (fun h ↦ hij (Fin.ext h)) g, Functor.map_zero]
  rfl

/-- Schur's lemma in `Sl2TL k`: every endomorphism of `jwObj k hk i` is a scalar multiple of the
identity. -/
theorem hom_jwObj_eq_smul_id {k : ℕ} (hk : 1 ≤ k) (i : sl2Alcove k)
    (f : jwObj k hk i ⟶ jwObj k hk i) : ∃ c : ℂ, f = c • 𝟙 (jwObj k hk i) := by
  obtain ⟨g, hg⟩ := toSl2Mat_map_surjective k f.f
  obtain ⟨c, hc⟩ := SpinTL.jwProj_comp_end_comp_jwProj_eq_smul hk (by omega) g
  refine ⟨c, ?_⟩
  apply Karoubi.hom_ext
  have hcomm : (jwObj k hk i).p ≫ f.f ≫ (jwObj k hk i).p = f.f := by
    rw [Karoubi.comp_p, Karoubi.p_comp]
  change f.f = c • (toSl2Mat k).map (SpinTL.jwProj k i.val)
  dsimp only [jwObj] at hcomm
  rw [← hcomm, ← hg, ← Functor.map_comp, ← Functor.map_comp, hc, Functor.map_smul]

/-- Every `jwObj k hk i` is nonzero (`𝟙 (jwObj k hk i) ≠ 0`). -/
theorem id_jwObj_ne_zero {k : ℕ} (hk : 1 ≤ k) (i : sl2Alcove k) : 𝟙 (jwObj k hk i) ≠ 0 := by
  intro h0
  have hf :
      (Mat_.embedding (Sl2Quot k)).map
        ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map
          (SpinTL.jwProj k i.val)) = 0 := congrArg Karoubi.Hom.f h0
  rw [← (Mat_.embedding (Sl2Quot k)).map_zero] at hf
  have hq :
      (TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map
        (SpinTL.jwProj k i.val) = 0 := (Mat_.embedding (Sl2Quot k)).map_injective hf
  exact SpinTL.jwProj_not_mem_negligible k i
    (((SpinTL.negligibleIdeal (SpinTL.sl2A k)).toMorphismIdeal.quotientFunctor_map_eq_zero_iff).1
      hq)

/-- Scalar multiples of `𝟙 (jwObj k hk i)` vanish if and only if the scalar is zero. -/
theorem smul_id_jwObj_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (i : sl2Alcove k) (c : ℂ) :
    c • 𝟙 (jwObj k hk i) = 0 ↔ c = 0 := by
  constructor
  · intro hc
    by_contra hne
    have h1 := congrArg (c⁻¹ • ·) hc
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h1
    exact id_jwObj_ne_zero hk i h1
  · rintro rfl; simp

/-- The categorical quantum dimension of `jwObj k hk j` is `(sl2QDim k j : ℂ) • 𝟙 _`. -/
theorem quantumDim_jwObj {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) :
    TauCeti.quantumDim (jwObj k hk j) = (sl2QDim k j : ℂ) • 𝟙 (𝟙_ (Sl2TL k)) := by
  rw [TauCeti.quantumDim_eq_rightDim, ← TauCeti.rightTrace_id]
  apply Karoubi.hom_ext
  rw [Karoubi.rightTrace_f]
  funext u v
  change (TauCeti.rightTrace ((Mat_.embedding (Sl2Quot k)).map
    ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map
      (SpinTL.jwProj k j.val)))) u v = _
  rw [Mat_.rightTrace_apply]
  change ∑ i : PUnit, TauCeti.rightTrace (((Mat_.embedding (Sl2Quot k)).map
    ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map
      (SpinTL.jwProj k j.val))) i i) = _
  rw [Fintype.sum_unique]
  change TauCeti.rightTrace
    ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map
      (SpinTL.jwProj k j.val)) = _
  rw [PaperLib.CategoryTheory.MonoidalQuotient.rightTrace_toMonoidalQuotient_map,
    SpinTL.rightTrace_jwProj, Functor.map_smul, Functor.map_id]
  change (sl2QDim k j : ℂ) • 𝟙 (𝟙_ (Sl2Quot k)) =
    (sl2QDim k j : ℂ) • ((𝟙 (𝟙_ (Sl2Mat k))) u v)
  obtain rfl : u = PUnit.unit := rfl
  obtain rfl : v = PUnit.unit := rfl
  simp

/-- The induced balanced twist of `Sl2TL k` acts on `jwObj k hk j` by `sl2Twist k j`. -/
theorem twist_jwObj {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) :
    (TauCeti.balancedOfBraidedPivotal (Sl2TL k)).twist.hom.app (jwObj k hk j) =
      sl2Twist k j • 𝟙 (jwObj k hk j) := by
  apply Karoubi.hom_ext
  dsimp only [Functor.id_obj]
  rw [Karoubi.balancedOfBraidedPivotal_twist_hom_app_f]
  change (toSl2Mat k).map (SpinTL.jwProj k j.val) ≫
      (TauCeti.balancedOfBraidedPivotal (Sl2Mat k)).twist.hom.app
        ((Mat_.embedding (Sl2Quot k)).obj
          ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).obj
            (SpinTL.of (SpinTL.sl2A k) j.val))) = _
  rw [← Mat_.embedding_map_twist, ← TauCeti.MonoidalQuotient.toMonoidalQuotient_map_twist]
  change (toSl2Mat k).map (SpinTL.jwProj k j.val) ≫
      (toSl2Mat k).map
        ((TauCeti.balancedOfBraidedPivotal (SpinTL (SpinTL.sl2A k))).twist.hom.app
          (SpinTL.of (SpinTL.sl2A k) j.val)) = _
  dsimp only [Functor.id_obj]
  rw [← Functor.map_comp, SpinTL.jwProj_comp_twist, Functor.map_smul]
  rfl

/-- The vacuum Jones--Wenzl object `jwObj k hk 0` is isomorphic to `𝟙_ (Sl2TL k)`. -/
noncomputable def jwObjZeroIso (k : ℕ) (hk : 1 ≤ k) : jwObj k hk 0 ≅ 𝟙_ (Sl2TL k) := by
  have h0 : (jwObj k hk 0).p = 𝟙 ((toSl2Mat k).obj (𝟙_ (SpinTL (SpinTL.sl2A k)))) := by
    change (toSl2Mat k).map (SpinTL.jwProj k 0) = _
    rw [SpinTL.jwProj_zero, Functor.map_id]; rfl
  let ε := Functor.Monoidal.εIso (toSl2Mat k)
  have h1 : 𝟙 ((toSl2Mat k).obj (𝟙_ (SpinTL (SpinTL.sl2A k)))) ≫ ε.inv ≫ 𝟙 (𝟙_ (Sl2Mat k)) =
      ε.inv := by rw [Category.id_comp, Category.comp_id]
  have h2 : 𝟙 (𝟙_ (Sl2Mat k)) ≫ ε.hom ≫ 𝟙 ((toSl2Mat k).obj (𝟙_ (SpinTL (SpinTL.sl2A k)))) =
      ε.hom := by rw [Category.id_comp, Category.comp_id]
  exact
    { hom := ⟨ε.inv, (congrArg (fun f ↦ f ≫ ε.inv ≫ 𝟙 (𝟙_ (Sl2Mat k))) h0).trans h1⟩
      inv := ⟨ε.hom, (congrArg (fun f ↦ 𝟙 (𝟙_ (Sl2Mat k)) ≫ ε.hom ≫ f) h0).trans h2⟩
      hom_inv_id := by
        apply Karoubi.hom_ext
        exact ε.inv_hom_id.trans h0.symm
      inv_hom_id := by apply Karoubi.hom_ext; exact ε.hom_inv_id }

/-- The spin-`1/2` Jones--Wenzl object `jwObj k hk ⟨1, _⟩` is isomorphic to
`(toSl2TL k).obj (of (sl2A k) 1)`. -/
noncomputable def jwObjOneIso (k : ℕ) (hk : 1 ≤ k) :
    jwObj k hk ⟨1, by omega⟩ ≅ (toSl2TL k).obj (SpinTL.of (SpinTL.sl2A k) 1) := by
  have h1 : (toSl2Mat k).map (SpinTL.jwProj k 1) =
      𝟙 ((toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) 1)) := by
    rw [SpinTL.jwProj_one, Functor.map_id]
  exact
    { hom := ⟨𝟙 _, by change (toSl2Mat k).map (SpinTL.jwProj k 1) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
                      rw [h1, Category.id_comp, Category.id_comp]⟩
      inv := ⟨𝟙 _, by change 𝟙 _ ≫ 𝟙 _ ≫ (toSl2Mat k).map (SpinTL.jwProj k 1) = 𝟙 _
                      rw [h1, Category.id_comp, Category.id_comp]⟩
      hom_inv_id := by
        apply Karoubi.hom_ext; change 𝟙 _ ≫ 𝟙 _ = (toSl2Mat k).map (SpinTL.jwProj k 1)
        rw [h1, Category.id_comp]
      inv_hom_id := by apply Karoubi.hom_ext; change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; rw [Category.id_comp] }

private noncomputable def toSl2MatTensorOneIso (k m : ℕ) :
    (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) (m + 1)) ⊗
        (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) 1) ≅
      (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) (m + 2)) :=
  Functor.Monoidal.μIso (toSl2Mat k) (SpinTL.of (SpinTL.sl2A k) (m + 1))
    (SpinTL.of (SpinTL.sl2A k) 1) ≪≫
    (toSl2Mat k).mapIso (eqToIso (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])))

private lemma toSl2MatTensorOneIso_jwProj (k m : ℕ) :
    let μ := toSl2MatTensorOneIso k m
    (toSl2Mat k).map (SpinTL.jwProj k (m + 1)) ▷
        (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) 1) ≫ μ.hom =
      μ.hom ≫ (toSl2Mat k).map (SpinTL.jwLeft k (m + 1)) ∧
    μ.inv ≫ (toSl2Mat k).map (SpinTL.jwProj k (m + 1)) ▷
        (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) 1) =
      (toSl2Mat k).map (SpinTL.jwLeft k (m + 1)) ≫ μ.inv := by
  intro μ
  have hnat := Functor.LaxMonoidal.μ_natural (toSl2Mat k)
    (SpinTL.jwProj k (m + 1)) (𝟙 (SpinTL.of (SpinTL.sl2A k) 1))
  simp only [Functor.map_id, tensorHom_id] at hnat
  have hhom :
      (toSl2Mat k).map (SpinTL.jwProj k (m + 1)) ▷
          (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) 1) ≫ μ.hom =
        μ.hom ≫ (toSl2Mat k).map (SpinTL.jwLeft k (m + 1)) := by
    dsimp only [μ, toSl2MatTensorOneIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
      Functor.Monoidal.μIso_hom]
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
    congr 2
    unfold SpinTL.jwLeft
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hinv :
      μ.inv ≫ (toSl2Mat k).map (SpinTL.jwProj k (m + 1)) ▷
          (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) 1) =
        (toSl2Mat k).map (SpinTL.jwLeft k (m + 1)) ≫ μ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hhom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨hhom, hinv⟩

private noncomputable def jwDownHom {k m : ℕ} (hk : 1 ≤ k) (hm : m + 1 ≤ k) :
    jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ ⟶ jwObj k hk ⟨m, by omega⟩ where
  f := (toSl2MatTensorOneIso k m).hom ≫ (toSl2Mat k).map (SpinTL.jwDown k m)
  comm := by
    have hμ := (toSl2MatTensorOneIso_jwProj k m).1
    dsimp only [Karoubi.tensorObj_X, Karoubi.tensorObj_p, jwObj]
    rw [SpinTL.jwProj_one, Functor.map_id, tensorHom_id, ← Category.assoc, ← Category.assoc, hμ,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      SpinTL.jwDown_right_absorb (by omega), SpinTL.jwDown_left_absorb (by omega)]

private noncomputable def jwUpHom {k m : ℕ} (hk : 1 ≤ k) (hm : m + 1 ≤ k) :
    jwObj k hk ⟨m, by omega⟩ ⟶ jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ where
  f := (toSl2Mat k).map (SpinTL.jwUp k m) ≫ (toSl2MatTensorOneIso k m).inv
  comm := by
    have hμ := (toSl2MatTensorOneIso_jwProj k m).2
    dsimp only [Karoubi.tensorObj_X, Karoubi.tensorObj_p, jwObj]
    rw [SpinTL.jwProj_one, Functor.map_id, tensorHom_id, Category.assoc, hμ, ← Category.assoc,
      ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      SpinTL.jwUp_left_absorb (by omega), SpinTL.jwUp_right_absorb (by omega)]

private lemma jwUpHom_comp_jwDownHom {k m : ℕ} (hk : 1 ≤ k) (hm : m + 1 ≤ k) :
    jwUpHom hk hm ≫ jwDownHom hk hm = 𝟙 (jwObj k hk ⟨m, by omega⟩) := by
  have hcomp := (SpinTL.jwProj_wenzl_split hk (m := m) (by omega)).2.1
  apply Karoubi.hom_ext
  dsimp only [Karoubi.comp_f, Karoubi.id_f, jwUpHom, jwDownHom, jwObj]
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, hcomp]

/-- Pieri splitting for interior weights: for `m + 2 ≤ k`,
`jwObj k hk (m + 1) ⊗ jwObj k hk 1 ≅ jwObj k hk m ⊞ jwObj k hk (m + 2)`. -/
noncomputable def jwTensorOneIso {k m : ℕ} (hk : 1 ≤ k) (hm : m + 2 ≤ k) :
    jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ ≅
      jwObj k hk ⟨m, by omega⟩ ⊞ jwObj k hk ⟨m + 2, by omega⟩ := by
  obtain ⟨hsum, _, hkill1, hkill2⟩ := SpinTL.jwProj_wenzl_split hk (by omega : m + 2 ≤ k + 1)
  obtain ⟨hμhom, hμinv⟩ := toSl2MatTensorOneIso_jwProj k m
  let p₁ : jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ ⟶ jwObj k hk ⟨m, by omega⟩ :=
    jwDownHom hk (by omega)
  let i₁ : jwObj k hk ⟨m, by omega⟩ ⟶ jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ :=
    jwUpHom hk (by omega)
  let p₂ :
      jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ ⟶ jwObj k hk ⟨m + 2, by omega⟩ :=
    { f := (toSl2MatTensorOneIso k m).hom ≫ (toSl2Mat k).map (SpinTL.jwProj k (m + 2))
      comm := by
        dsimp only [Karoubi.tensorObj_X, Karoubi.tensorObj_p, jwObj]
        rw [SpinTL.jwProj_one, Functor.map_id, tensorHom_id, ← Category.assoc, ← Category.assoc,
          hμhom, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          SpinTL.jwProj_idem (by omega), SpinTL.jwLeft_comp_jwProj (by omega)] }
  let i₂ :
      jwObj k hk ⟨m + 2, by omega⟩ ⟶ jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ :=
    { f := (toSl2Mat k).map (SpinTL.jwProj k (m + 2)) ≫ (toSl2MatTensorOneIso k m).inv
      comm := by
        dsimp only [Karoubi.tensorObj_X, Karoubi.tensorObj_p, jwObj]
        rw [SpinTL.jwProj_one, Functor.map_id, tensorHom_id, Category.assoc, hμinv,
          ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          SpinTL.jwProj_idem (by omega), SpinTL.jwProj_comp_jwLeft (by omega)] }
  have hi1p1 : i₁ ≫ p₁ = 𝟙 _ := jwUpHom_comp_jwDownHom hk (by omega)
  have hi2p2 : i₂ ≫ p₂ = 𝟙 _ := by
    apply Karoubi.hom_ext
    dsimp only [Karoubi.comp_f, Karoubi.id_f, i₂, p₂, jwObj]
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
      SpinTL.jwProj_idem (k := k) (j := m + 2) (by omega)]
  have hi1p2 : i₁ ≫ p₂ = 0 := by
    rw [Karoubi.hom_eq_zero_iff]
    dsimp only [Karoubi.comp_f, i₁, p₂, jwUpHom, jwObj]
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, hkill2, Functor.map_zero]; rfl
  have hi2p1 : i₂ ≫ p₁ = 0 := by
    rw [Karoubi.hom_eq_zero_iff]
    dsimp only [Karoubi.comp_f, i₂, p₁, jwDownHom, jwObj]
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, hkill1, Functor.map_zero]; rfl
  have htotal : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
    apply Karoubi.hom_ext
    have hadd :
        ((toSl2MatTensorOneIso k m).hom ≫ (toSl2Mat k).map (SpinTL.jwDown k m)) ≫
            ((toSl2Mat k).map (SpinTL.jwUp k m) ≫ (toSl2MatTensorOneIso k m).inv) +
          ((toSl2MatTensorOneIso k m).hom ≫ (toSl2Mat k).map (SpinTL.jwProj k (m + 2))) ≫
            ((toSl2Mat k).map (SpinTL.jwProj k (m + 2)) ≫ (toSl2MatTensorOneIso k m).inv) =
          (toSl2Mat k).map (SpinTL.jwProj k (m + 1)) ▷
            (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) 1) := by
      rw [Category.assoc, Category.assoc, ← Category.assoc ((toSl2Mat k).map (SpinTL.jwDown k m)),
        ← Functor.map_comp, ← Category.assoc ((toSl2Mat k).map (SpinTL.jwProj k (m + 2))),
        ← Functor.map_comp, ← Preadditive.comp_add, ← Preadditive.add_comp,
        SpinTL.jwProj_idem (k := k) (j := m + 2) (by omega), ← Functor.map_add,
        add_comm (SpinTL.jwDown k m ≫ SpinTL.jwUp k m), hsum,
        ← Category.assoc, ← hμhom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hp : (jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩).p =
        (toSl2Mat k).map (SpinTL.jwProj k (m + 1)) ▷
          (toSl2Mat k).obj (SpinTL.of (SpinTL.sl2A k) 1) := by
      change (toSl2Mat k).map (SpinTL.jwProj k (m + 1)) ⊗ₘ
          (toSl2Mat k).map (SpinTL.jwProj k 1) = _
      rw [SpinTL.jwProj_one, Functor.map_id, tensorHom_id]
    exact hadd.trans hp.symm
  exact
    { hom := biprod.lift p₁ p₂
      inv := biprod.desc i₁ i₂
      hom_inv_id := by rw [biprod.lift_desc, htotal]
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [hi1p1, hi1p2]
        · apply biprod.hom_ext <;> simp [hi2p1, hi2p2] }

/-- Truncated Pieri rule at the top alcove weight `k`:
`jwObj k hk k ⊗ jwObj k hk 1 ≅ jwObj k hk (k - 1)`. -/
noncomputable def jwTensorOneTopIso {k : ℕ} (hk : 1 ≤ k) :
    jwObj k hk ⟨k, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ ≅ jwObj k hk ⟨k - 1, by omega⟩ := by
  let m := k - 1
  have hm1 : m + 1 = k := by omega
  have hm2 : m + 2 = k + 1 := by omega
  have hsum := (SpinTL.jwProj_wenzl_split hk (m := m) (by omega)).1
  have htop0 : (toSl2Mat k).map (SpinTL.jwProj k (m + 2)) = 0 := by
    have hq0 : (TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map
        (SpinTL.jwProj k (m + 2)) = 0 := by
      rw [(SpinTL.negligibleIdeal (SpinTL.sl2A k)).toMorphismIdeal.quotientFunctor_map_eq_zero_iff]
      exact hm2.symm ▸ SpinTL.jwProj_top_mem_negligible hk
    change (Mat_.embedding (Sl2Quot k)).map
      ((TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (SpinTL.sl2A k))).map
        (SpinTL.jwProj k (m + 2))) = 0
    rw [hq0, Functor.map_zero]
  have hp_eq :
      (toSl2Mat k).map (SpinTL.jwDown k m ≫ SpinTL.jwUp k m) =
        (toSl2Mat k).map (SpinTL.jwLeft k (m + 1)) := by
    have h := congrArg (toSl2Mat k).map hsum
    rw [Functor.map_add, htop0, zero_add] at h
    exact h
  have hμhom := (toSl2MatTensorOneIso_jwProj k m).1
  let e : jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ ≅
      jwObj k hk ⟨m, by omega⟩ :=
    { hom := jwDownHom hk (by omega)
      inv := jwUpHom hk (by omega)
      hom_inv_id := by
        apply Karoubi.hom_ext
        dsimp only [Karoubi.comp_f, Karoubi.id_f, Karoubi.tensorObj_X, Karoubi.tensorObj_p,
          jwDownHom, jwUpHom, jwObj]
        rw [SpinTL.jwProj_one, Functor.map_id, tensorHom_id, Category.assoc,
          ← Category.assoc ((toSl2Mat k).map (SpinTL.jwDown k m)), ← Functor.map_comp, hp_eq,
          ← Category.assoc, ← hμhom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := jwUpHom_comp_jwDownHom hk (by omega) }
  exact eqToIso (by congr 2; exact Fin.ext hm1.symm) ≪≫ e

end CategoryTheory
