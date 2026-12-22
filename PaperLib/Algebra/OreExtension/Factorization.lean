module

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Algebra.OreExtension.EulerQuotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Divisibility, Ore Unique Factorization, and Dual Skew Evaluation

Noncommutative factorization theory and dual left Lam–Leroy skew evaluation for Ore extensions
`R[X; σ, δ]` (`TauCeti.OreExtension σ δ`).

## Main declarations

- `TauCeti.OreExtension.RightDvd`, `TauCeti.OreExtension.LeftDvd`,
  `TauCeti.OreExtension.quotSpanEquivFin`, `TauCeti.OreExtension.finrank_quotient_span_singleton`,
  `TauCeti.OreExtension.IsRightGcd`, `TauCeti.OreExtension.rgcd`, `TauCeti.OreExtension.IsLclm`,
  `TauCeti.OreExtension.lclm`, `TauCeti.OreExtension.natDegree_add_natDegree_eq_lclm_add_rgcd`.
- `TauCeti.OreExtension.IsSimilar`, `TauCeti.OreExtension.IsIrreducible`,
  `TauCeti.OreExtension.isIrreducible_iff_irreducible`,
  `TauCeti.OreExtension.isIrreducible_iff_isSimpleModule`,
  `TauCeti.OreExtension.exists_prod_isIrreducible`, `TauCeti.OreExtension.ore_unique_factorization`.
- `TauCeti.OreExtension.leftNormPower`, `TauCeti.OreExtension.leftSkewEval`,
  `TauCeti.OreExtension.leftDvd_X_sub_C_iff`, `TauCeti.OreExtension.leftDvd_X_pow_sub_C_iff`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. Right and left divisibility, `rgcd`, `lclm`, and Jacobson's degree identity -/

section DivisibilitySemiring
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- `d` is a *right divisor* of `f` in `OreExtension σ δ` if `f = q * d` for some `q`. -/
def RightDvd (d f : OreExtension σ δ) : Prop := ∃ q : OreExtension σ δ, f = q * d

/-- `d` is a *left divisor* of `f` in `OreExtension σ δ` if `f = d * q` for some `q`. -/
def LeftDvd (d f : OreExtension σ δ) : Prop := ∃ q : OreExtension σ δ, f = d * q

theorem rightDvd_def {d f : OreExtension σ δ} : RightDvd d f ↔ ∃ q, f = q * d := Iff.rfl

theorem leftDvd_def {d f : OreExtension σ δ} : LeftDvd d f ↔ ∃ q, f = d * q := Iff.rfl

/-- Right divisibility `RightDvd d f` holds iff `f` lies in `Ideal.span {d}`. -/
theorem rightDvd_iff_mem_span {d f : OreExtension σ δ} :
    RightDvd d f ↔ f ∈ Ideal.span ({d} : Set (OreExtension σ δ)) := by
  rw [rightDvd_def, Ideal.mem_span_singleton']
  exact ⟨fun ⟨q, h⟩ ↦ ⟨q, h.symm⟩, fun ⟨q, h⟩ ↦ ⟨q, h.symm⟩⟩

@[simp] theorem rightDvd_refl (f : OreExtension σ δ) : RightDvd f f := ⟨1, (one_mul f).symm⟩

@[simp] theorem rightDvd_zero (d : OreExtension σ δ) : RightDvd d 0 := ⟨0, (zero_mul d).symm⟩

@[simp] theorem one_rightDvd (f : OreExtension σ δ) : RightDvd 1 f := ⟨f, (mul_one f).symm⟩

@[simp, grind =] theorem zero_rightDvd_iff {f : OreExtension σ δ} : RightDvd 0 f ↔ f = 0 := by
  simp [rightDvd_def]

/-- Left multiplication yields a right multiple: `RightDvd d (q * d)`. -/
theorem rightDvd_mul_left (q d : OreExtension σ δ) : RightDvd d (q * d) := ⟨q, rfl⟩

/-- Right divisibility is transitive. -/
theorem RightDvd.trans {a b c : OreExtension σ δ} : RightDvd a b → RightDvd b c → RightDvd a c :=
  fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₂ * q₁, by rw [h₂, h₁, mul_assoc]⟩

@[simp] theorem leftDvd_refl (f : OreExtension σ δ) : LeftDvd f f := ⟨1, (mul_one f).symm⟩

@[simp] theorem leftDvd_zero (d : OreExtension σ δ) : LeftDvd d 0 := ⟨0, (mul_zero d).symm⟩

@[simp] theorem one_leftDvd (f : OreExtension σ δ) : LeftDvd 1 f := ⟨f, (one_mul f).symm⟩

@[simp, grind =] theorem zero_leftDvd_iff {f : OreExtension σ δ} : LeftDvd 0 f ↔ f = 0 := by
  simp [leftDvd_def]

/-- Right multiplication yields a left multiple: `LeftDvd d (d * q)`. -/
theorem leftDvd_mul_right (d q : OreExtension σ δ) : LeftDvd d (d * q) := ⟨q, rfl⟩

/-- Left divisibility is transitive. -/
theorem LeftDvd.trans {a b c : OreExtension σ δ} : LeftDvd a b → LeftDvd b c → LeftDvd a c :=
  fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ * q₂, by rw [h₂, h₁, mul_assoc]⟩

end DivisibilitySemiring

section DivisibilityRing
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- **Right Linear Factor Theorem**: `X - C a` right-divides `f` iff `skewEval a f = 0`. -/
@[simp, grind =] theorem rightDvd_X_sub_C_iff {a : R} {f : OreExtension σ δ} :
    RightDvd (X - C a) f ↔ skewEval a f = 0 := by
  rw [rightDvd_iff_mem_span, skewEval_eq_zero_iff_mem_span]

end DivisibilityRing

section DivisionRingStructure
variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- A right divisor of a nonzero Ore polynomial is nonzero. -/
theorem RightDvd.ne_zero_of_ne_zero {d f : OreExtension σ δ} (h : RightDvd d f) (hf : f ≠ 0) :
    d ≠ 0 := by rintro rfl; exact hf (zero_rightDvd_iff.mp h)

/-- A left divisor of a nonzero Ore polynomial is nonzero. -/
theorem LeftDvd.ne_zero_of_ne_zero {d f : OreExtension σ δ} (h : LeftDvd d f) (hf : f ≠ 0) :
    d ≠ 0 := by rintro rfl; exact hf (zero_leftDvd_iff.mp h)

/-- Over a division ring, right divisibility of a nonzero polynomial is monotone in degree. -/
theorem RightDvd.natDegree_le {d f : OreExtension σ δ} (h : RightDvd d f) (hf : f ≠ 0) :
    d.natDegree ≤ f.natDegree := by
  rcases h with ⟨q, rfl⟩
  rw [natDegree_mul σ.toRingHom.injective (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)]; omega

/-- Over a division ring, left divisibility of a nonzero polynomial is monotone in degree. -/
theorem LeftDvd.natDegree_le {d f : OreExtension σ δ} (h : LeftDvd d f) (hf : f ≠ 0) :
    d.natDegree ≤ f.natDegree := by
  rcases h with ⟨q, rfl⟩
  rw [natDegree_mul σ.toRingHom.injective (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)]; omega

/-- Over a division ring, an Ore polynomial is a unit iff it is nonzero of degree `0`. -/
theorem isUnit_iff_ne_zero_and_natDegree_eq_zero {f : OreExtension σ δ} :
    IsUnit f ↔ f ≠ 0 ∧ f.natDegree = 0 := by
  rw [isUnit_iff_eq_C_and_isUnit σ.toRingHom.injective]
  refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨fun h0 ↦ ha.ne_zero (C_injective (by simpa using h0)),
    natDegree_C a⟩, fun ⟨hf, hdeg⟩ ↦ ?_⟩
  have hfC := eq_C_coeff_zero_of_natDegree_eq_zero hdeg
  exact ⟨coeff f 0, isUnit_iff_ne_zero.mpr fun h0 ↦ hf (by rw [hfC, h0, map_zero]), hfC⟩

/-- Over a division ring, `Ideal.span {f} = ⊤` holds iff `f` is nonzero of degree `0`. -/
theorem span_singleton_eq_top_iff {f : OreExtension σ δ} :
    Ideal.span ({f} : Set (OreExtension σ δ)) = ⊤ ↔ f ≠ 0 ∧ f.natDegree = 0 := by
  rw [← isUnit_iff_ne_zero_and_natDegree_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ eq_top_iff.mpr fun x _ ↦
    hu ▸ Ideal.mem_span_singleton'.mpr ⟨x * ↑u⁻¹, by rw [mul_assoc, Units.inv_mul, mul_one]⟩⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (h ▸ (trivial : (1 : OreExtension σ δ) ∈ ⊤))
  have hdeg := natDegree_mul σ.toRingHom.injective (left_ne_zero_of_mul (hq.symm ▸ one_ne_zero))
    (right_ne_zero_of_mul (hq.symm ▸ one_ne_zero))
  rw [hq, natDegree_one] at hdeg
  exact isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr
    ⟨right_ne_zero_of_mul (hq.symm ▸ one_ne_zero), by omega⟩

/-- Two monic Ore polynomials generating the same principal left ideal are equal. -/
theorem eq_of_monic_span_singleton_eq {f g : OreExtension σ δ} (hf : f.Monic) (hg : g.Monic)
    (h : Ideal.span ({f} : Set (OreExtension σ δ)) = Ideal.span {g}) : f = g := by
  have hgf : RightDvd g f := rightDvd_iff_mem_span.mpr (h ▸ Ideal.mem_span_singleton_self f)
  have hfg : RightDvd f g := rightDvd_iff_mem_span.mpr (h.symm ▸ Ideal.mem_span_singleton_self g)
  have h1 := hgf.natDegree_le hf.ne_zero; have h2 := hfg.natDegree_le hg.ne_zero
  rcases hgf with ⟨q, hq⟩
  have hdeg := natDegree_mul σ.toRingHom.injective (left_ne_zero_of_mul (hq ▸ hf.ne_zero))
    hg.ne_zero
  rw [← hq] at hdeg
  have hqC := eq_C_coeff_zero_of_natDegree_eq_zero (by omega : q.natDegree = 0)
  have hlc : coeff q 0 = 1 := by
    have := hg.leadingCoeff_mul q; rw [← hq, monic_iff.mp hf, hqC, leadingCoeff_C] at this
    exact this.symm
  rw [hq, hqC, hlc, C_one, one_mul]

/-- Left `D`-linear isomorphism `(OreExtension σ δ ⧸ Ideal.span {f}) ≃ₗ[D] (Fin f.natDegree → D)`
for every nonzero Ore polynomial `f` over a division ring `D`. -/
def quotSpanEquivFin {f : OreExtension σ δ} (hf : f ≠ 0) :
    (OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) ≃ₗ[D] (Fin f.natDegree → D) :=
  let φ : (Fin f.natDegree → D) →ₗ[D]
      (OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) :=
    { toFun := fun c ↦ Submodule.Quotient.mk (∑ i : Fin f.natDegree, monomial (i : ℕ) (c i))
      map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_C_mul, C_mul_monomial] }
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun c hc ↦ by
    ext i; have hdvd := rightDvd_iff_mem_span.mpr ((Submodule.Quotient.mk_eq_zero _).mp hc)
    have hlt : (∑ j : Fin f.natDegree, monomial (σ := σ) (δ := δ) (j : ℕ) (c j)).natDegree <
        f.natDegree := lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ by
          rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun m _ ↦ by
            rw [coeff_monomial]; simp [show (m : ℕ) ≠ j by omega])
        (Nat.sub_lt (Fin.pos i) Nat.one_pos)
    have h0 : (∑ j : Fin f.natDegree, monomial (σ := σ) (δ := δ) (j : ℕ) (c j)) = 0 :=
      by_contra fun hne ↦ by have := hdvd.natDegree_le hne; omega
    have hci := congrArg (fun p ↦ coeff p (i : ℕ)) h0
    rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [coeff_monomial]; simp [show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hji (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)] at hci; simpa using hci
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective
      (p := Ideal.span ({f} : Set (OreExtension σ δ))) x
    have hu : IsUnit f.leadingCoeff := isUnit_iff_ne_zero.mpr (leadingCoeff_eq_zero.not.mpr hf)
    refine ⟨fun i ↦ coeff (modByUnit p hu) (i : ℕ), ?_⟩
    have hrem : modByUnit p hu =
        ∑ i : Fin f.natDegree, monomial (i : ℕ) (coeff (modByUnit p hu) (i : ℕ)) := by
      ext j; rw [finsetSum_coeff]; by_cases hj : j < f.natDegree
      · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hij ↦ by
            rw [coeff_monomial]; simp [show (i : ℕ) ≠ j from fun h ↦ hij (Fin.ext h)])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
      · rw [Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial]; simp [show (i : ℕ) ≠ j by omega]]
        exact (modByUnit_eq_zero_or_natDegree_lt p hu).elim (fun h0 ↦ by simp [h0]) fun hlt ↦
          coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hj))
    have hsub : modByUnit p hu - p = -(divByUnit p hu * f) :=
      eq_neg_of_add_eq_zero_left (by
        rw [sub_add_eq_add_sub, add_comm, divByUnit_mul_add_modByUnit p hu, sub_self])
    change Submodule.Quotient.mk _ = _; rw [← hrem, Submodule.Quotient.eq, hsub]
    exact (Ideal.span ({f} : Set _)).neg_mem (Ideal.mem_span_singleton'.mpr ⟨divByUnit p hu, rfl⟩)
  (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

@[simp, grind =] theorem quotSpanEquivFin_symm_apply {f : OreExtension σ δ} (hf : f ≠ 0)
    (c : Fin f.natDegree → D) :
    (quotSpanEquivFin hf).symm c =
      Submodule.Quotient.mk (∑ i : Fin f.natDegree, monomial (i : ℕ) (c i)) := rfl

/-- Left quotient `OreExtension σ δ ⧸ Ideal.span {f}` is finite-dimensional over `D` for `f ≠ 0`. -/
theorem finite_quotient_span_singleton {f : OreExtension σ δ} (hf : f ≠ 0) :
    Module.Finite D (OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) :=
  Module.Finite.equiv (quotSpanEquivFin hf).symm

/-- For nonzero `f`, `Module.finrank D (OreExtension σ δ ⧸ Ideal.span {f}) = f.natDegree`. -/
@[simp] theorem finrank_quotient_span_singleton {f : OreExtension σ δ} (hf : f ≠ 0) :
    Module.finrank D (OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) =
      f.natDegree := by rw [(quotSpanEquivFin hf).finrank_eq, Module.finrank_fin_fun]

/-- `d` is a *right greatest common divisor* of `a, b` if
`Ideal.span {a} ⊔ Ideal.span {b} = Ideal.span {d}`. -/
def IsRightGcd (a b d : OreExtension σ δ) : Prop :=
  Ideal.span ({a} : Set (OreExtension σ δ)) ⊔ Ideal.span {b} = Ideal.span {d}

theorem isRightGcd_def {a b d : OreExtension σ δ} :
    IsRightGcd a b d ↔
      Ideal.span ({a} : Set (OreExtension σ δ)) ⊔ Ideal.span {b} = Ideal.span {d} := Iff.rfl

/-- A right greatest common divisor `d` of `a, b` right-divides `a`. -/
theorem IsRightGcd.rightDvd_left {a b d : OreExtension σ δ} (h : IsRightGcd a b d) : RightDvd d a :=
  rightDvd_iff_mem_span.mpr (h ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))

/-- A right greatest common divisor `d` of `a, b` right-divides `b`. -/
theorem IsRightGcd.rightDvd_right {a b d : OreExtension σ δ} (h : IsRightGcd a b d) :
    RightDvd d b :=
  rightDvd_iff_mem_span.mpr (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))

/-- Bézout identity for a right greatest common divisor: `∃ u v, u * a + v * b = d`. -/
theorem IsRightGcd.exists_mul_add_mul {a b d : OreExtension σ δ} (h : IsRightGcd a b d) :
    ∃ u v : OreExtension σ δ, u * a + v * b = d := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (h ▸ Ideal.mem_span_singleton_self d)
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hy; exact ⟨u, v, hxy⟩

/-- Universal property of a right gcd: any common right divisor right-divides `d`. -/
theorem IsRightGcd.rightDvd_of_rightDvd {a b d c : OreExtension σ δ} (h : IsRightGcd a b d) :
    RightDvd c a → RightDvd c b → RightDvd c d := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦
  let ⟨u, v, huv⟩ := h.exists_mul_add_mul
  ⟨u * q₁ + v * q₂, by rw [← huv, h₁, h₂, add_mul, mul_assoc, mul_assoc]⟩

/-- Any pair `(a, b)` with `a ≠ 0 ∨ b ≠ 0` admits a monic right greatest common divisor. -/
theorem exists_monic_isRightGcd {a b : OreExtension σ δ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ d : OreExtension σ δ, d.Monic ∧ IsRightGcd a b d :=
  exists_monic_span_singleton_of_ne_bot fun hbot ↦ h.elim
    (fun ha ↦ ha ((Submodule.mem_bot _).mp
      (hbot ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))))
    (fun hb ↦ hb ((Submodule.mem_bot _).mp
      (hbot ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))))

/-- Canonical monic right greatest common divisor of `a` and `b` (`0` when `a = b = 0`). -/
def rgcd (a b : OreExtension σ δ) : OreExtension σ δ := by
  classical exact if h : a ≠ 0 ∨ b ≠ 0 then (exists_monic_isRightGcd h).choose else 0

/-- `rgcd a b` is always a right greatest common divisor of `a` and `b`. -/
theorem isRightGcd_rgcd (a b : OreExtension σ δ) : IsRightGcd a b (rgcd a b) := by
  classical unfold rgcd; split_ifs with h
  · exact (exists_monic_isRightGcd h).choose_spec.2
  · push Not at h; rcases h with ⟨rfl, rfl⟩; simp [isRightGcd_def]

/-- `rgcd a b` is monic whenever `a ≠ 0 ∨ b ≠ 0`. -/
theorem monic_rgcd {a b : OreExtension σ δ} (h : a ≠ 0 ∨ b ≠ 0) : (rgcd a b).Monic := by
  classical unfold rgcd; rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_monic_isRightGcd h).choose_spec.1

@[simp, grind =] theorem rgcd_eq_zero_iff {a b : OreExtension σ δ} :
    rgcd a b = 0 ↔ a = 0 ∧ b = 0 := by
  classical unfold rgcd; split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (exists_monic_isRightGcd h).choose_spec.1.ne_zero,
      fun ⟨ha, hb⟩ ↦ absurd h (by simp [ha, hb])⟩
  · push Not at h; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `m` is a *least common left multiple* of `a, b` if
`Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {m}`. -/
def IsLclm (a b m : OreExtension σ δ) : Prop :=
  Ideal.span ({a} : Set (OreExtension σ δ)) ⊓ Ideal.span {b} = Ideal.span {m}

theorem isLclm_def {a b m : OreExtension σ δ} :
    IsLclm a b m ↔ Ideal.span ({a} : Set (OreExtension σ δ)) ⊓ Ideal.span {b} = Ideal.span {m} :=
  Iff.rfl

/-- A least common left multiple `m` of `a, b` has `a` as a right divisor. -/
theorem IsLclm.rightDvd_left {a b m : OreExtension σ δ} (h : IsLclm a b m) : RightDvd a m :=
  rightDvd_iff_mem_span.mpr ((h ▸ Ideal.mem_span_singleton_self m).1)

/-- A least common left multiple `m` of `a, b` has `b` as a right divisor. -/
theorem IsLclm.rightDvd_right {a b m : OreExtension σ δ} (h : IsLclm a b m) : RightDvd b m :=
  rightDvd_iff_mem_span.mpr ((h ▸ Ideal.mem_span_singleton_self m).2)

/-- Universal property of an lclm: any common left multiple has `m` as a right divisor. -/
theorem IsLclm.rightDvd_of_rightDvd {a b m c : OreExtension σ δ} (h : IsLclm a b m)
    (hac : RightDvd a c) (hbc : RightDvd b c) : RightDvd m c :=
  rightDvd_iff_mem_span.mpr (h ▸ ⟨rightDvd_iff_mem_span.mp hac, rightDvd_iff_mem_span.mp hbc⟩)

private theorem not_finite_oreExtension : ¬ Module.Finite D (OreExtension σ δ) := fun _ ↦
  let _ : Finite ℕ := Module.Finite.finite_basis (monomialBasis (σ := σ) (δ := δ))
  not_finite ℕ

/-- Over a division ring `D`, the intersection of any two nonzero principal left ideals is
nonzero. -/
theorem span_singleton_inf_ne_bot {a b : OreExtension σ δ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Ideal.span ({a} : Set (OreExtension σ δ)) ⊓ Ideal.span {b} ≠ ⊥ := fun hbot ↦ by
  let Ia : Ideal (OreExtension σ δ) := Ideal.span {a}
  let Ib : Ideal (OreExtension σ δ) := Ideal.span {b}
  let φ : OreExtension σ δ →ₗ[D] (OreExtension σ δ ⧸ Ia) × (OreExtension σ δ ⧸ Ib) :=
    ((Submodule.mkQ Ia).restrictScalars D).prod ((Submodule.mkQ Ib).restrictScalars D)
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr
    fun x hx ↦ by
      have hmem : x ∈ Ia ⊓ Ib :=
        ⟨(Submodule.Quotient.mk_eq_zero Ia).mp (congrArg Prod.fst (LinearMap.mem_ker.mp hx)),
         (Submodule.Quotient.mk_eq_zero Ib).mp (congrArg Prod.snd (LinearMap.mem_ker.mp hx))⟩
      rw [show Ia ⊓ Ib = ⊥ from hbot] at hmem
      exact (Submodule.mem_bot _).mp hmem
  have := finite_quotient_span_singleton ha; have := finite_quotient_span_singleton hb
  exact not_finite_oreExtension (σ := σ) (δ := δ) (Module.Finite.of_injective φ hinj)

/-- Any two nonzero Ore polynomials over a division ring admit a monic least common left
multiple. -/
theorem exists_monic_isLclm {a b : OreExtension σ δ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ m : OreExtension σ δ, m.Monic ∧ IsLclm a b m :=
  exists_monic_span_singleton_of_ne_bot (span_singleton_inf_ne_bot ha hb)

/-- Canonical monic least common left multiple of `a` and `b` (`0` when `a = 0 ∨ b = 0`). -/
def lclm (a b : OreExtension σ δ) : OreExtension σ δ := by
  classical exact if h : a ≠ 0 ∧ b ≠ 0 then (exists_monic_isLclm h.1 h.2).choose else 0

/-- `lclm a b` is always a least common left multiple of `a` and `b`. -/
theorem isLclm_lclm (a b : OreExtension σ δ) : IsLclm a b (lclm a b) := by
  classical unfold lclm; split_ifs with h
  · exact (exists_monic_isLclm h.1 h.2).choose_spec.2
  · rw [not_and_or, not_not, not_not] at h; rcases h with rfl | rfl <;> simp [isLclm_def]

/-- `lclm a b` is monic whenever `a ≠ 0` and `b ≠ 0`. -/
theorem monic_lclm {a b : OreExtension σ δ} (ha : a ≠ 0) (hb : b ≠ 0) : (lclm a b).Monic := by
  classical unfold lclm; rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hb⟩)]
  exact (exists_monic_isLclm ha hb).choose_spec.1

@[simp, grind =] theorem lclm_eq_zero_iff {a b : OreExtension σ δ} :
    lclm a b = 0 ↔ a = 0 ∨ b = 0 := by
  classical unfold lclm; split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (exists_monic_isLclm h.1 h.2).choose_spec.1.ne_zero,
      fun hab ↦ by rcases hab with rfl | rfl <;> simp at h⟩
  · rw [not_and_or, not_not, not_not] at h; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- **Jacobson's Degree Identity**: for nonzero `a, b` with right gcd `d` and lclm `m`,
`a.natDegree + b.natDegree = m.natDegree + d.natDegree`. -/
theorem natDegree_add_natDegree_eq_lclm_add_rgcd {a b d m : OreExtension σ δ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : IsRightGcd a b d) (hm : IsLclm a b m) :
    a.natDegree + b.natDegree = m.natDegree + d.natDegree := by
  let Ia : Ideal (OreExtension σ δ) := Ideal.span {a}
  let Ib : Ideal (OreExtension σ δ) := Ideal.span {b}
  let Im : Ideal (OreExtension σ δ) := Ideal.span {m}
  have hd_ne : d ≠ 0 := hd.rightDvd_left.ne_zero_of_ne_zero ha
  have hm_ne : m ≠ 0 := fun h0 ↦ span_singleton_inf_ne_bot ha hb (by rw [hm, h0]; simp)
  let φ : OreExtension σ δ →ₗ[D] (OreExtension σ δ ⧸ Ia) × (OreExtension σ δ ⧸ Ib) :=
    ((Submodule.mkQ Ia).restrictScalars D).prod ((Submodule.mkQ Ib).restrictScalars D)
  let ψ := ((Submodule.mapQ Ia (Ia ⊔ Ib) LinearMap.id (by simp)).restrictScalars D).comp
      (LinearMap.fst D _ _) -
    ((Submodule.mapQ Ib (Ia ⊔ Ib) LinearMap.id (by simp)).restrictScalars D).comp
      (LinearMap.snd D _ _)
  have hψ_surj : Function.Surjective ψ := fun z ↦
    let ⟨p, hp⟩ := Submodule.Quotient.mk_surjective (p := Ia ⊔ Ib) z
    ⟨(Submodule.Quotient.mk p, 0), by simp [ψ, hp]⟩
  have hker_ψ : LinearMap.ker ψ = LinearMap.range φ := by
    ext ⟨x, y⟩; obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective (p := Ia) x
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (p := Ib) y
    refine ⟨fun hxy ↦ ?_, fun ⟨r, hr⟩ ↦ LinearMap.mem_ker.mpr ?_⟩
    · have hpq : Submodule.Quotient.mk (p := Ia ⊔ Ib) p = Submodule.Quotient.mk q :=
        sub_eq_zero.mp (LinearMap.mem_ker.mp hxy)
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.eq _).mp hpq)
      refine ⟨p - u, Prod.ext
        ((Submodule.Quotient.eq Ia).mpr (by simpa [sub_sub_cancel_left] using Ia.neg_mem hu))
        ((Submodule.Quotient.eq Ib).mpr ?_)⟩
      rwa [show p - u - q = v by rw [sub_sub, add_comm u q, ← sub_sub, ← huv, add_sub_cancel_left]]
    · change Submodule.Quotient.mk (p := Ia ⊔ Ib) p - Submodule.Quotient.mk q = 0
      rw [sub_eq_zero, Submodule.Quotient.eq, show p - q = -(r - p) + (r - q) by abel]
      exact Submodule.add_mem_sup
        (Ia.neg_mem ((Submodule.Quotient.eq Ia).mp (congrArg Prod.fst hr)))
        ((Submodule.Quotient.eq Ib).mp (congrArg Prod.snd hr))
  have := finite_quotient_span_singleton ha; have := finite_quotient_span_singleton hb
  have hrank := LinearMap.finrank_range_add_finrank_ker ψ
  have hkerφ : LinearMap.ker φ = Im.restrictScalars D := by
    ext x
    change (Submodule.Quotient.mk (p := Ia) x, Submodule.Quotient.mk (p := Ib) x) = (0, 0) ↔ x ∈ Im
    rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      show Im = Ia ⊓ Ib from hm.symm]; rfl
  let eIm : (OreExtension σ δ ⧸ Im) ≃ₗ[D] LinearMap.range φ :=
    (Submodule.Quotient.restrictScalarsEquiv D Im).symm.trans
      ((Submodule.quotEquivOfEq _ _ hkerφ.symm).trans φ.quotKerEquivRange)
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hker_ψ, ← eIm.finrank_eq,
    finrank_quotient_span_singleton hm_ne, Module.finrank_prod,
    finrank_quotient_span_singleton ha, finrank_quotient_span_singleton hb,
    show Ia ⊔ Ib = Ideal.span {d} from hd, finrank_quotient_span_singleton hd_ne] at hrank; omega

end DivisionRingStructure

/-! ### 2. Similarity, irreducibility, and Ore's unique factorization theorem -/

section SimilarityAndUFD
variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- Two Ore polynomials `f, g` are *similar* if `R ⧸ Rf ≃ₗ[R] R ⧸ Rg`. -/
def IsSimilar (f g : OreExtension σ δ) : Prop :=
  Nonempty ((OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) ≃ₗ[OreExtension σ δ]
    (OreExtension σ δ ⧸ Ideal.span ({g} : Set (OreExtension σ δ))))

theorem isSimilar_def {f g : OreExtension σ δ} :
    IsSimilar f g ↔
      Nonempty ((OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) ≃ₗ[OreExtension σ δ]
        (OreExtension σ δ ⧸ Ideal.span ({g} : Set (OreExtension σ δ)))) := Iff.rfl

@[simp] theorem IsSimilar.refl (f : OreExtension σ δ) : IsSimilar f f := ⟨LinearEquiv.refl _ _⟩

/-- Symmetry of similarity. -/
theorem IsSimilar.symm {f g : OreExtension σ δ} (h : IsSimilar f g) : IsSimilar g f := ⟨h.some.symm⟩

/-- Transitivity of similarity. -/
theorem IsSimilar.trans {f g h : OreExtension σ δ} (hfg : IsSimilar f g) (hgh : IsSimilar g h) :
    IsSimilar f h := ⟨hfg.some.trans hgh.some⟩

/-- Similarity is an equivalence relation on `OreExtension σ δ`. -/
theorem isSimilar_equivalence : Equivalence (IsSimilar (σ := σ) (δ := δ)) :=
  ⟨IsSimilar.refl, IsSimilar.symm, IsSimilar.trans⟩

/-- Equal principal left ideals give similar generators. -/
theorem isSimilar_of_span_eq {f g : OreExtension σ δ}
    (h : Ideal.span ({f} : Set (OreExtension σ δ)) = Ideal.span {g}) : IsSimilar f g :=
  ⟨Submodule.quotEquivOfEq _ _ h⟩

/-- Left multiplication by a unit preserves similarity. -/
theorem isSimilar_mul_unit_left {u : OreExtension σ δ} (hu : IsUnit u) (f : OreExtension σ δ) :
    IsSimilar (u * f) f := by
  rcases hu with ⟨u, rfl⟩
  exact isSimilar_of_span_eq (le_antisymm
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩))
    ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨↑u⁻¹, by rw [← mul_assoc, Units.inv_mul, one_mul]⟩)))

/-- Right multiplication by a unit preserves similarity. -/
theorem isSimilar_mul_unit_right (f : OreExtension σ δ) {u : OreExtension σ δ} (hu : IsUnit u) :
    IsSimilar (f * u) f := by
  rcases hu with ⟨u, rfl⟩
  let mulU : OreExtension σ δ ≃ₗ[OreExtension σ δ] OreExtension σ δ :=
    { toFun := (· * u), invFun := (· * ↑u⁻¹),
      left_inv := fun x ↦ by simp [mul_assoc], right_inv := fun x ↦ by simp [mul_assoc],
      map_add' := fun x y ↦ add_mul x y u, map_smul' := fun r x ↦ by simp [smul_eq_mul, mul_assoc] }
  refine ⟨(Submodule.Quotient.equiv _ _ mulU ?_).symm⟩
  ext x; simp only [Submodule.mem_map, Ideal.mem_span_singleton', mulU]
  exact ⟨fun ⟨_, ⟨q, rfl⟩, h⟩ ↦ ⟨q, (mul_assoc q f u).symm.trans h⟩,
    fun ⟨q, h⟩ ↦ ⟨q * f, ⟨q, rfl⟩, (mul_assoc q f u).trans h⟩⟩

/-- Similar Ore polynomials over a division ring vanish simultaneously. -/
theorem IsSimilar.eq_zero_iff {f g : OreExtension σ δ} (h : IsSimilar f g) : f = 0 ↔ g = 0 := by
  have haux : ∀ {p q : OreExtension σ δ}, IsSimilar p q → p = 0 → q = 0 := fun hpq hp0 ↦ by
    by_contra hq0; subst hp0; have := finite_quotient_span_singleton hq0
    exact not_finite_oreExtension (σ := σ) (δ := δ) (Module.Finite.equiv
      (((Submodule.quotEquivOfEqBot _ Ideal.span_singleton_zero).symm.trans
        hpq.some).restrictScalars D).symm)
  exact ⟨haux h, haux h.symm⟩

/-- Similar Ore polynomials over a division ring have equal natural degrees. -/
theorem IsSimilar.natDegree_eq {f g : OreExtension σ δ} (h : IsSimilar f g) :
    f.natDegree = g.natDegree := by
  by_cases hf : f = 0
  · rw [hf, h.eq_zero_iff.mp hf]
  · rw [← finrank_quotient_span_singleton hf,
      ← finrank_quotient_span_singleton (mt h.eq_zero_iff.mpr hf)]
    exact (h.some.restrictScalars D).finrank_eq

/-- **Second Isomorphism Similarity Lemma**: if `IsRightGcd a b 1` and `IsLclm a b (a' * b)` with
`b ≠ 0`, then `a'` is similar to `a`. -/
theorem isSimilar_of_isRightGcd_one_isLclm {a b a' : OreExtension σ δ} (hb : b ≠ 0)
    (hgcd : IsRightGcd a b 1) (hlclm : IsLclm a b (a' * b)) : IsSimilar a' a := by
  let Ia : Submodule (OreExtension σ δ) (OreExtension σ δ) := Ideal.span {a}
  let Ib : Submodule (OreExtension σ δ) (OreExtension σ δ) := Ideal.span {b}
  let Im : Submodule (OreExtension σ δ) (OreExtension σ δ) := Ideal.span {a' * b}
  have hinf : Ia ⊓ Ib = Im := hlclm
  have hsup : Ia ⊔ Ib = ⊤ := by
    rw [show Ia ⊔ Ib = Ideal.span {1} from hgcd, Ideal.span_singleton_one]
  let mulB : OreExtension σ δ ≃ₗ[OreExtension σ δ] Ib := LinearEquiv.ofBijective
    { toFun := fun r ↦ ⟨r * b, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ b)
      map_smul' := fun r x ↦ Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
    ⟨fun _ _ h ↦ mul_right_cancel₀ hb (congrArg Subtype.val h),
      fun ⟨_, hx⟩ ↦ let ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx; ⟨r, Subtype.ext hr⟩⟩
  let e1 : (OreExtension σ δ ⧸ Ideal.span ({a'} : Set _)) ≃ₗ[OreExtension σ δ]
      (Ib ⧸ Im.comap Ib.subtype) := Submodule.Quotient.equiv _ _ mulB <| by
    ext ⟨x, hx⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Im,
      Ideal.mem_span_singleton']
    exact ⟨fun ⟨_, ⟨s, rfl⟩, hrx⟩ ↦ ⟨s, by rw [← mul_assoc]; exact congrArg Subtype.val hrx⟩,
      fun ⟨s, hs⟩ ↦ ⟨s * a', ⟨s, rfl⟩, Subtype.ext (by change s * a' * b = x; rw [mul_assoc, hs])⟩⟩
  let e2 : (Ib ⧸ Im.comap Ib.subtype) ≃ₗ[OreExtension σ δ]
      (Ib ⧸ (Ib.comap Ib.subtype ⊓ Ia.comap Ib.subtype)) := Submodule.quotEquivOfEq _ _ (by
    ext ⟨x, hx⟩; simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype, ← hinf]
    exact ⟨fun h ↦ ⟨hx, h.1⟩, fun h ↦ ⟨h.2, hx⟩⟩)
  let e4 : ((Ib ⊔ Ia : Submodule _ _) ⧸ Ia.comap (Ib ⊔ Ia).subtype) ≃ₗ[OreExtension σ δ]
      (OreExtension σ δ ⧸ Ia) := Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq (Ib ⊔ Ia) ⊤ (by rw [sup_comm, hsup]) ≪≫ₗ Submodule.topEquiv)
    (by ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, by rw [sup_comm, hsup]; trivial⟩,
      hx, rfl⟩⟩)
  exact ⟨e1.trans (e2.trans ((LinearMap.quotientInfEquivSupQuotient Ib Ia).trans e4))⟩

/-- An Ore polynomial `f` is *irreducible* if `1 ≤ f.natDegree` and every factorization `f = g * h`
has `g.natDegree = 0 ∨ h.natDegree = 0`. -/
def IsIrreducible (f : OreExtension σ δ) : Prop :=
  1 ≤ f.natDegree ∧ ∀ g h : OreExtension σ δ, f = g * h → g.natDegree = 0 ∨ h.natDegree = 0

theorem isIrreducible_def {f : OreExtension σ δ} :
    IsIrreducible f ↔
      1 ≤ f.natDegree ∧ ∀ g h : OreExtension σ δ, f = g * h → g.natDegree = 0 ∨ h.natDegree = 0 :=
  Iff.rfl

/-- Every irreducible Ore polynomial has degree at least `1`. -/
theorem IsIrreducible.one_le_natDegree {f : OreExtension σ δ} (hf : IsIrreducible f) :
    1 ≤ f.natDegree := hf.1

/-- Every irreducible Ore polynomial is nonzero. -/
theorem IsIrreducible.ne_zero {f : OreExtension σ δ} (hf : IsIrreducible f) : f ≠ 0 := by
  rintro rfl; exact absurd hf.1 (by simp)

/-- Every degree-`1` Ore polynomial over a division ring is irreducible. -/
theorem isIrreducible_of_natDegree_eq_one {f : OreExtension σ δ} (hf : f.natDegree = 1) :
    IsIrreducible f := ⟨by omega, fun g h hgh ↦ by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hdeg := natDegree_mul σ.toRingHom.injective
    (left_ne_zero_of_mul (hgh ▸ hf_ne)) (right_ne_zero_of_mul (hgh ▸ hf_ne))
  rw [← hgh, hf] at hdeg; omega⟩

/-- Every linear Ore polynomial `X - C a` over a division ring is irreducible. -/
theorem isIrreducible_X_sub_C (a : D) : IsIrreducible (X (σ := σ) (δ := δ) - C a) :=
  isIrreducible_of_natDegree_eq_one (natDegree_X_sub_C a)

/-- `IsIrreducible f` coincides with Mathlib's `Irreducible f` over a division ring. -/
theorem isIrreducible_iff_irreducible {f : OreExtension σ δ} : IsIrreducible f ↔ Irreducible f := by
  refine ⟨fun hf ↦ ⟨by rw [isUnit_iff_ne_zero_and_natDegree_eq_zero]; have := hf.1; omega,
    fun g h hgh ↦ (hf.2 g h hgh).imp
      (fun h0 ↦ isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr
        ⟨left_ne_zero_of_mul (hgh ▸ hf.ne_zero), h0⟩)
      (fun h0 ↦ isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr
        ⟨right_ne_zero_of_mul (hgh ▸ hf.ne_zero), h0⟩)⟩, fun hf ↦ ?_⟩
  have hnu := hf.not_isUnit; rw [isUnit_iff_ne_zero_and_natDegree_eq_zero] at hnu; push Not at hnu
  have := hnu hf.ne_zero
  exact ⟨by omega, fun g h hgh ↦ (hf.isUnit_or_isUnit hgh).imp
    (fun hu ↦ (isUnit_iff_ne_zero_and_natDegree_eq_zero.mp hu).2)
    (fun hu ↦ (isUnit_iff_ne_zero_and_natDegree_eq_zero.mp hu).2)⟩

/-- An Ore polynomial `f` over a division ring is irreducible iff `R ⧸ Rf` is a simple left
module. -/
theorem isIrreducible_iff_isSimpleModule (f : OreExtension σ δ) :
    IsIrreducible f ↔ IsSimpleModule (OreExtension σ δ)
        (OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨fun hf ↦ ⟨by rw [ne_eq, span_singleton_eq_top_iff]; have := hf.1; omega, fun I hI ↦ ?_⟩,
    fun ⟨hne_top, hmax⟩ ↦ ?_⟩
  · have hI_ne : I ≠ ⊥ := fun hbot ↦
      hf.ne_zero ((Submodule.mem_bot _).mp (hbot ▸ hI.le (Ideal.mem_span_singleton_self f)))
    obtain ⟨d, hd_monic, rfl⟩ := exists_monic_span_singleton_of_ne_bot hI_ne
    obtain ⟨q, hq⟩ := rightDvd_iff_mem_span.mpr (hI.le (Ideal.mem_span_singleton_self f))
    rcases hf.2 q d hq with hq0 | hd0
    · rcases isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr
          ⟨left_ne_zero_of_mul (hq ▸ hf.ne_zero), hq0⟩ with ⟨u, rfl⟩
      exact absurd (le_antisymm hI.le ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton'.mpr ⟨↑u⁻¹, by rw [hq, ← mul_assoc, Units.inv_mul, one_mul]⟩)))
        hI.ne
    · exact span_singleton_eq_top_iff.mpr ⟨hd_monic.ne_zero, hd0⟩
  · have hf_ne : f ≠ 0 := by
      rintro rfl
      have hX_gt : Ideal.span ({(0 : OreExtension σ δ)} : Set _) < Ideal.span {X} := by
        rw [Ideal.span_singleton_zero, bot_lt_iff_ne_bot]
        exact fun hbot ↦ monic_X.ne_zero
          ((Submodule.mem_bot _).mp (hbot ▸ Ideal.mem_span_singleton_self X))
      have := (span_singleton_eq_top_iff.mp (hmax _ hX_gt)).2; rw [natDegree_X] at this; omega
    rw [ne_eq, span_singleton_eq_top_iff] at hne_top; push Not at hne_top; have := hne_top hf_ne
    refine ⟨by omega, fun g h hgh ↦ ?_⟩
    rcases eq_or_lt_of_le ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton'.mpr ⟨g, hgh.symm⟩) : Ideal.span ({f} : Set _) ≤ Ideal.span {h})
      with heq | hlt
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (heq.symm ▸ Ideal.mem_span_singleton_self h)
      have hrg : r * g = 1 := mul_right_cancel₀ (right_ne_zero_of_mul (hgh ▸ hf_ne))
        (by rw [mul_assoc, ← hgh, hr, one_mul])
      have hdeg := natDegree_mul σ.toRingHom.injective (left_ne_zero_of_mul (hrg ▸ one_ne_zero))
        (right_ne_zero_of_mul (hrg ▸ one_ne_zero))
      rw [hrg, natDegree_one] at hdeg; left; omega
    · right; exact (span_singleton_eq_top_iff.mp (hmax _ hlt)).2

/-- Irreducibility is invariant under similarity. -/
theorem IsIrreducible.of_isSimilar {f g : OreExtension σ δ} (hf : IsIrreducible f)
    (hfg : IsSimilar f g) : IsIrreducible g := by
  rw [isIrreducible_iff_isSimpleModule, isSimpleModule_iff] at hf ⊢
  exact OrderIso.isSimpleOrder (Submodule.orderIsoMapComap hfg.some.symm)

/-- **Existence of Irreducible Factorization**: every `f` with `1 ≤ f.natDegree` over a division
ring is a product of irreducible Ore polynomials. -/
theorem exists_prod_isIrreducible {f : OreExtension σ δ} (hf : 1 ≤ f.natDegree) :
    ∃ L : List (OreExtension σ δ), (∀ p ∈ L, IsIrreducible p) ∧ L.prod = f := by
  suffices ∀ n (f : OreExtension σ δ), f.natDegree = n → 1 ≤ n →
      ∃ L : List (OreExtension σ δ), (∀ p ∈ L, IsIrreducible p) ∧ L.prod = f from
    this f.natDegree f rfl hf
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hfn hn; by_cases hirr : IsIrreducible f
    · exact ⟨[f], by simp [hirr], by simp⟩
    · rw [isIrreducible_def, hfn] at hirr; push Not at hirr
      obtain ⟨g, h, hgh, hg0, hh0⟩ := hirr hn
      have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hfn; omega
      have hdeg := natDegree_mul σ.toRingHom.injective
        (left_ne_zero_of_mul (hgh ▸ hf_ne)) (right_ne_zero_of_mul (hgh ▸ hf_ne))
      rw [← hgh, hfn] at hdeg
      obtain ⟨L₁, hL₁, hp₁⟩ := ih g.natDegree (by omega) g rfl (by omega)
      obtain ⟨L₂, hL₂, hp₂⟩ := ih h.natDegree (by omega) h rfl (by omega)
      exact ⟨L₁ ++ L₂, fun p hp ↦ (List.mem_append.mp hp).elim (hL₁ p) (hL₂ p),
        by rw [List.prod_append, hp₁, hp₂, hgh]⟩

private theorem prod_ne_zero_and_natDegree_eq_sum {L : List (OreExtension σ δ)}
    (hL : ∀ p ∈ L, IsIrreducible p) :
    L.prod ≠ 0 ∧ L.prod.natDegree = (L.map natDegree).sum := by
  induction L with | nil => simp | cons p t ih =>
    have hp := hL p (List.mem_cons_self ..)
    obtain ⟨ht_ne, ht_deg⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    exact ⟨mul_ne_zero hp.ne_zero ht_ne, by
      rw [List.prod_cons, natDegree_mul σ.toRingHom.injective hp.ne_zero ht_ne, ht_deg]; simp⟩

private theorem list_eq_nil_of_prod_natDegree_eq_zero {L : List (OreExtension σ δ)}
    (hL : ∀ p ∈ L, IsIrreducible p) (hdeg : L.prod.natDegree = 0) : L = [] := by
  cases L with | nil => rfl | cons p t =>
    have hp := (hL p (List.mem_cons_self ..)).1
    have hsum := (prod_ne_zero_and_natDegree_eq_sum hL).2
    rw [hdeg, List.map_cons, List.sum_cons] at hsum; omega

private def ListSim (L₁ L₂ : List (OreExtension σ δ)) : Prop :=
  L₁.length = L₂.length ∧ ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i, IsSimilar (L₁[i]) (L₂[e i])

private theorem ListSim.trans {L₁ L₂ L₃ : List (OreExtension σ δ)}
    (h₁₂ : ListSim L₁ L₂) (h₂₃ : ListSim L₂ L₃) : ListSim L₁ L₃ :=
  ⟨h₁₂.1.trans h₂₃.1, let ⟨e₁, he₁⟩ := h₁₂.2; let ⟨e₂, he₂⟩ := h₂₃.2;
    ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩⟩

private theorem list_getElem_append_singleton {α : Type*} (t : List α) (x : α)
    (h : (t ++ [x]).length = t.length + 1) (i : Fin (t ++ [x]).length) :
    (t ++ [x])[i] = Fin.lastCases x (fun k : Fin t.length ↦ t[k]) (i.cast h) := by
  rcases eq_or_lt_of_le (show i.val ≤ t.length by have := i.isLt; omega) with hlast | hlt
  · rw [show i.cast h = Fin.last t.length from Fin.ext hlast, Fin.lastCases_last]; simp [hlast]
  · rw [show i.cast h = (⟨i.val, hlt⟩ : Fin t.length).castSucc from rfl, Fin.lastCases_castSucc]
    exact List.getElem_append_left hlt

private theorem listSim_append_singleton {t₁ t₂ : List (OreExtension σ δ)} {p q : OreExtension σ δ}
    (ht : ListSim t₁ t₂) (hpq : IsSimilar p q) : ListSim (t₁ ++ [p]) (t₂ ++ [q]) := by
  obtain ⟨hlen, e, he⟩ := ht
  have h1 : (t₁ ++ [p]).length = t₁.length + 1 := by simp
  have h2 : (t₂ ++ [q]).length = t₂.length + 1 := by simp
  let extE : Fin (t₁.length + 1) ≃ Fin (t₂.length + 1) :=
    { toFun := Fin.lastCases (Fin.last _) fun i ↦ (e i).castSucc
      invFun := Fin.lastCases (Fin.last _) fun j ↦ (e.symm j).castSucc
      left_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
      right_inv := fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j }
  let e' := (Fin.castOrderIso h1).toEquiv.trans (extE.trans (Fin.castOrderIso h2.symm).toEquiv)
  refine ⟨by simp [hlen], e', fun i ↦ ?_⟩
  rw [list_getElem_append_singleton t₁ p h1, list_getElem_append_singleton t₂ q h2,
    show (e' i).cast h2 = extE (i.cast h1) by simp [e']]
  exact Fin.lastCases (by simpa [extE] using hpq) (fun k ↦ by simpa [extE] using he k) (i.cast h1)

private theorem listSim_swap_last_two (Lg : List (OreExtension σ δ))
    {p p' q q' : OreExtension σ δ} (hp : IsSimilar p p') (hq : IsSimilar q' q) :
    ListSim ((Lg ++ [q']) ++ [p]) ((Lg ++ [p']) ++ [q]) := by
  have h1 : ((Lg ++ [q']) ++ [p]).length = Lg.length + 1 + 1 := by simp
  have h2 : ((Lg ++ [p']) ++ [q]).length = Lg.length + 1 + 1 := by simp
  let sw := Equiv.swap (Fin.castSucc (Fin.last Lg.length)) (Fin.last (Lg.length + 1))
  let e := (Fin.castOrderIso h1).toEquiv.trans (sw.trans (Fin.castOrderIso h2.symm).toEquiv)
  have hget : ∀ (x y : OreExtension σ δ) (hl : ((Lg ++ [x]) ++ [y]).length = Lg.length + 1 + 1)
      (j : Fin ((Lg ++ [x]) ++ [y]).length), ((Lg ++ [x]) ++ [y])[j] =
        Fin.lastCases y (Fin.lastCases x fun r : Fin Lg.length ↦ Lg[r]) (j.cast hl) := by
    intro x y hl j
    have hl' : (Lg ++ [x]).length = Lg.length + 1 := by simp
    have hl1 : ((Lg ++ [x]) ++ [y]).length = (Lg ++ [x]).length + 1 := by simp
    rw [list_getElem_append_singleton (Lg ++ [x]) y hl1,
      show j.cast hl1 = (j.cast hl).cast (by omega) from rfl]
    refine Fin.lastCases (by simp) (fun m ↦ ?_) (j.cast hl)
    rw [show m.castSucc.cast (by omega) = (m.cast hl'.symm).castSucc from rfl,
      Fin.lastCases_castSucc, Fin.lastCases_castSucc, list_getElem_append_singleton Lg x hl']; rfl
  refine ⟨by simp, e, fun i ↦ ?_⟩
  rw [hget q' p h1 i, hget p' q h2 (e i), show (e i).cast h2 = sw (i.cast h1) by simp [e]]
  refine Fin.lastCases (by simpa [sw] using hp) (Fin.lastCases (by simpa [sw] using hq) fun r ↦ ?_)
    (i.cast h1)
  rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]; simp

/-- **Ore's Unique Factorization Theorem**: any two irreducible factorizations of the same Ore
polynomial over a division ring have the same length and pairwise similar factors up to
permutation. -/
theorem ore_unique_factorization {L₁ L₂ : List (OreExtension σ δ)}
    (h₁ : ∀ p ∈ L₁, IsIrreducible p) (h₂ : ∀ p ∈ L₂, IsIrreducible p) (hprod : L₁.prod = L₂.prod) :
    L₁.length = L₂.length ∧
      ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, IsSimilar (L₁[i]) (L₂[e i]) := by
  suffices ∀ n (L₁ L₂ : List (OreExtension σ δ)), L₁.length = n →
      (∀ p ∈ L₁, IsIrreducible p) → (∀ p ∈ L₂, IsIrreducible p) → L₁.prod = L₂.prod →
      ListSim L₁ L₂ from this L₁.length L₁ L₂ rfl h₁ h₂ hprod
  intro n; induction n with
  | zero =>
    intro L₁ L₂ hlen _ h₂ hprod
    have hL₁ := List.eq_nil_of_length_eq_zero hlen; subst hL₁
    have hL₂ := list_eq_nil_of_prod_natDegree_eq_zero h₂
      (by rw [← hprod, List.prod_nil, natDegree_one])
    subst hL₂; exact ⟨rfl, Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro L₁ L₂ hlen h₁ h₂ hprod
    rcases List.eq_nil_or_concat L₁ with rfl | ⟨t₁, p, rfl⟩
    · simp at hlen
    rw [List.concat_eq_append] at hlen h₁ hprod ⊢
    have ht₁_len : t₁.length = n := by simpa using hlen
    have hp : IsIrreducible p := h₁ p (by simp)
    have ht₁ : ∀ r ∈ t₁, IsIrreducible r := fun r hr ↦ h₁ r (List.mem_append_left _ hr)
    rcases List.eq_nil_or_concat L₂ with rfl | ⟨t₂, q, rfl⟩
    · exfalso; have hdeg := (prod_ne_zero_and_natDegree_eq_sum h₁).2
      rw [hprod, List.prod_nil, natDegree_one, List.map_append, List.sum_append] at hdeg
      have := hp.1; simp at hdeg; omega
    rw [List.concat_eq_append] at h₂ hprod ⊢
    have hq : IsIrreducible q := h₂ q (by simp)
    have ht₂ : ∀ r ∈ t₂, IsIrreducible r := fun r hr ↦ h₂ r (List.mem_append_left _ hr)
    rw [List.prod_append, List.prod_singleton, List.prod_append, List.prod_singleton] at hprod
    by_cases hspan : Ideal.span ({p} : Set (OreExtension σ δ)) = Ideal.span {q}
    · have hpq := isSimilar_of_span_eq hspan
      obtain ⟨u, hu_eq⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ Ideal.mem_span_singleton_self p)
      have hu_ne : u ≠ 0 := left_ne_zero_of_mul (hu_eq ▸ hp.ne_zero)
      have hu_deg : u.natDegree = 0 := by
        have hdeg := natDegree_mul σ.toRingHom.injective hu_ne hq.ne_zero
        rw [hu_eq, hpq.natDegree_eq] at hdeg; omega
      have hu_unit := isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hu_ne, hu_deg⟩
      have ht_eq : t₁.prod * u = t₂.prod :=
        mul_right_cancel₀ hq.ne_zero (by rw [mul_assoc, hu_eq, hprod])
      rcases List.eq_nil_or_concat t₁ with rfl | ⟨s₁, r, rfl⟩
      · have ht₂_nil := list_eq_nil_of_prod_natDegree_eq_zero ht₂
          (by rw [← ht_eq, List.prod_nil, one_mul, hu_deg])
        subst ht₂_nil; exact listSim_append_singleton ⟨rfl, Equiv.refl _, fun i ↦ Fin.elim0 i⟩ hpq
      · rw [List.concat_eq_append] at ht₁_len ht₁ ht_eq ⊢
        have hru_sim := isSimilar_mul_unit_right r hu_unit
        have hru := (ht₁ r (by simp)).of_isSimilar hru_sim.symm
        have ht₁'_irr : ∀ x ∈ s₁ ++ [r * u], IsIrreducible x := fun x hx ↦
          (List.mem_append.mp hx).elim (fun hx' ↦ ht₁ x (List.mem_append_left _ hx'))
            (fun hx' ↦ List.mem_singleton.mp hx' ▸ hru)
        have ht₁'_prod : (s₁ ++ [r * u]).prod = t₂.prod := by
          rw [List.prod_append, List.prod_singleton, ← mul_assoc, ← List.prod_singleton (x := r),
            ← List.prod_append, ht_eq]
        exact listSim_append_singleton
          ((listSim_append_singleton ⟨rfl, Equiv.refl _, fun _ ↦ IsSimilar.refl _⟩
            hru_sim.symm).trans (ih _ t₂ (by simpa using ht₁_len) ht₁'_irr ht₂ ht₁'_prod)) hpq
    · have hp_coat := isSimpleModule_iff_isCoatom.mp ((isIrreducible_iff_isSimpleModule p).mp hp)
      have hq_coat := isSimpleModule_iff_isCoatom.mp ((isIrreducible_iff_isSimpleModule q).mp hq)
      have hgcd : IsRightGcd p q 1 := by
        rw [isRightGcd_def, Ideal.span_singleton_one]
        refine hp_coat.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ hspan ?_)
        exact (eq_or_lt_of_le (le_sup_right.trans heq.symm.le)).elim Eq.symm fun hLt ↦
          absurd (hq_coat.2 _ hLt) hp_coat.1
      obtain ⟨m, _, hm_lclm⟩ := exists_monic_isLclm hp.ne_zero hq.ne_zero
      obtain ⟨p', hp'⟩ := hm_lclm.rightDvd_right; obtain ⟨q', hq'⟩ := hm_lclm.rightDvd_left
      have hp'_sim := isSimilar_of_isRightGcd_one_isLclm hq.ne_zero hgcd (hp' ▸ hm_lclm)
      have hq'_sim := isSimilar_of_isRightGcd_one_isLclm hp.ne_zero
        (by rwa [isRightGcd_def, sup_comm] at hgcd)
        (by rw [← hq', isLclm_def, inf_comm]; exact hm_lclm)
      obtain ⟨g, hg⟩ := hm_lclm.rightDvd_of_rightDvd (rightDvd_mul_left t₁.prod p)
        (by rw [hprod]; exact rightDvd_mul_left t₂.prod q)
      have hg_ne := left_ne_zero_of_mul
        (hg ▸ mul_ne_zero (prod_ne_zero_and_natDegree_eq_sum ht₁).1 hp.ne_zero)
      have hdecomp : ∃ (Lg : List (OreExtension σ δ)) (p'' q'' : OreExtension σ δ),
          (∀ x ∈ Lg, IsIrreducible x) ∧ IsIrreducible p'' ∧ IsIrreducible q'' ∧
            IsSimilar p'' p ∧ IsSimilar q'' q ∧
            t₁.prod = (Lg ++ [q'']).prod ∧ t₂.prod = (Lg ++ [p'']).prod := by
        by_cases hg0 : g.natDegree = 0
        · have hgu := isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hg_ne, hg0⟩
          exact ⟨[], g * p', g * q', by simp,
            (hp.of_isSimilar hp'_sim.symm).of_isSimilar (isSimilar_mul_unit_left hgu p').symm,
            (hq.of_isSimilar hq'_sim.symm).of_isSimilar (isSimilar_mul_unit_left hgu q').symm,
            (isSimilar_mul_unit_left hgu p').trans hp'_sim,
            (isSimilar_mul_unit_left hgu q').trans hq'_sim,
            mul_right_cancel₀ hp.ne_zero (by simp [mul_assoc, ← hq', hg]),
            mul_right_cancel₀ hq.ne_zero (by simp [mul_assoc, ← hp', ← hprod, hg])⟩
        · obtain ⟨Lg, hLg, hLg_prod⟩ := exists_prod_isIrreducible (by omega : 1 ≤ g.natDegree)
          exact ⟨Lg, p', q', hLg, hp.of_isSimilar hp'_sim.symm, hq.of_isSimilar hq'_sim.symm,
            hp'_sim, hq'_sim, mul_right_cancel₀ hp.ne_zero
              (by rw [List.prod_append, List.prod_singleton, hLg_prod, mul_assoc, ← hq', hg]),
            mul_right_cancel₀ hq.ne_zero
              (by rw [List.prod_append, List.prod_singleton, hLg_prod, mul_assoc, ← hp', ← hprod,
                hg])⟩
      obtain ⟨Lg, p'', q'', hLg, hp'', hq'', hp''_sim, hq''_sim, ht₁_eq, ht₂_eq⟩ := hdecomp
      have hsim₁ := ih t₁ (Lg ++ [q'']) ht₁_len ht₁
        (fun x hx ↦ (List.mem_append.mp hx).elim (hLg x)
          (fun hx' ↦ List.mem_singleton.mp hx' ▸ hq'')) ht₁_eq
      have hsim₂ := ih (Lg ++ [p'']) t₂ (by have := hsim₁.1; simp at this ⊢; omega)
        (fun x hx ↦ (List.mem_append.mp hx).elim (hLg x)
          (fun hx' ↦ List.mem_singleton.mp hx' ▸ hp'')) ht₂ ht₂_eq.symm
      exact (listSim_append_singleton hsim₁ (IsSimilar.refl p)).trans
        ((listSim_swap_last_two Lg hp''_sim.symm hq''_sim).trans
          (listSim_append_singleton hsim₂ (IsSimilar.refl q)))

end SimilarityAndUFD

/-! ### 3. Dual left Lam–Leroy evaluation (`leftNormPower`, `leftSkewEval`) -/

section LeftSkewEval
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The dual (left) Lam–Leroy `(σ, δ)`-powers `M_n(b)` for a bijective twist `σ : R →ₐ[k] R`,
defined by `M_0(b) = 1` and `M_{n+1}(b) = b * σ⁻¹(M_n(b)) - δ(σ⁻¹(M_n(b)))`. -/
def leftNormPower {σ : R →ₐ[k] R} (hσ : Function.Bijective σ) (δ : SigmaDerivation σ) (b : R) :
    ℕ → R
  | 0 => 1
  | n + 1 =>
      let σinv := (Equiv.ofBijective σ hσ).symm
      b * σinv (leftNormPower hσ δ b n) - δ (σinv (leftNormPower hσ δ b n))

theorem leftNormPower_def {σ : R →ₐ[k] R} (hσ : Function.Bijective σ) (δ : SigmaDerivation σ)
    (b : R) :
    leftNormPower hσ δ b 0 = 1 ∧ ∀ n, leftNormPower hσ δ b (n + 1) =
      b * (Equiv.ofBijective σ hσ).symm (leftNormPower hσ δ b n) -
        δ ((Equiv.ofBijective σ hσ).symm (leftNormPower hσ δ b n)) := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem leftNormPower_zero {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) (b : R) : leftNormPower hσ δ b 0 = 1 := rfl

@[simp, grind =] theorem leftNormPower_succ {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) (b : R) (n : ℕ) :
    leftNormPower hσ δ b (n + 1) =
      b * (Equiv.ofBijective σ hσ).symm (leftNormPower hσ δ b n) -
        δ ((Equiv.ofBijective σ hσ).symm (leftNormPower hσ δ b n)) := rfl

@[grind =] theorem leftNormPower_one {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) (b : R) : leftNormPower hσ δ b 1 = b := by
  have h1 : (Equiv.ofBijective σ hσ).symm (1 : R) = 1 :=
    (Equiv.ofBijective σ hσ).injective (by simp)
  simp [h1]

/-- For zero derivation `δ = 0`, `M_{n+1}(b) = b * σ⁻¹(M_n(b))`. -/
@[grind =] theorem leftNormPower_zero_derivation_succ {σ : R →ₐ[k] R}
    (hσ : Function.Bijective σ) (b : R) (n : ℕ) :
    leftNormPower hσ 0 b (n + 1) =
      b * (Equiv.ofBijective σ hσ).symm (leftNormPower hσ 0 b n) := by simp

private theorem leftNormPower_zero_map_sigma {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (b : R) (n : ℕ) : leftNormPower hσ 0 (σ b) n = σ (leftNormPower hσ 0 b n) := by
  induction n with | zero => simp | succ n ih =>
    rw [leftNormPower_zero_derivation_succ, leftNormPower_zero_derivation_succ, ih,
      show (Equiv.ofBijective σ hσ).symm (σ _) = _ from (Equiv.ofBijective σ hσ).symm_apply_apply _,
      map_mul,
      show σ ((Equiv.ofBijective σ hσ).symm _) = _ from (Equiv.ofBijective σ hσ).apply_symm_apply _]

private theorem leftNormPower_zero_succ_right {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (b : R) (n : ℕ) :
    leftNormPower hσ 0 b (n + 1) =
      leftNormPower hσ 0 b n * ((Equiv.ofBijective σ hσ).symm^[n] b) := by
  induction n with
  | zero => rw [leftNormPower_one, leftNormPower_zero, Function.iterate_zero_apply, one_mul]
  | succ n ih =>
    have hmul : ∀ x y, (Equiv.ofBijective σ hσ).symm (x * y) =
        (Equiv.ofBijective σ hσ).symm x * (Equiv.ofBijective σ hσ).symm y := fun x y ↦
      (Equiv.ofBijective σ hσ).injective <| by
        change σ _ = σ _; rw [map_mul σ]
        exact ((Equiv.ofBijective σ hσ).apply_symm_apply (x * y)).trans
          (congrArg₂ (· * ·) ((Equiv.ofBijective σ hσ).apply_symm_apply x).symm
            ((Equiv.ofBijective σ hσ).apply_symm_apply y).symm)
    rw [leftNormPower_zero_derivation_succ, ih, hmul, ← mul_assoc,
      ← leftNormPower_zero_derivation_succ, Function.iterate_succ_apply', ← ih]

/-- For `δ = 0` and bijective `σ`, `M_{n+1}(σ^n(b)) = N_{n+1}(b)`. -/
theorem leftNormPower_zero_derivation_iterate {σ : R →ₐ[k] R} (hσ : Function.Bijective σ) (b : R)
    (n : ℕ) :
    leftNormPower hσ 0 ((σ : R → R)^[n] b) (n + 1) = normPower σ 0 b (n + 1) := by
  have hiter : ∀ m x, (Equiv.ofBijective σ hσ).symm^[m] ((σ : R → R)^[m] x) = x := fun m ↦ by
    induction m with | zero => intro _; rfl | succ m ih =>
      intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        show (Equiv.ofBijective σ hσ).symm (σ _) = _ from
          (Equiv.ofBijective σ hσ).symm_apply_apply _, ih]
  induction n with
  | zero => rw [Function.iterate_zero_apply, leftNormPower_one, normPower_one]
  | succ n ih =>
    rw [leftNormPower_zero_succ_right, Function.iterate_succ_apply', leftNormPower_zero_map_sigma,
      ih, ← Function.iterate_succ_apply' (σ : R → R), hiter (n + 1) b]; simp

private theorem op_leftNormPower_eq_normPower_opposite {σ : R →ₐ[k] R}
    (hσ : Function.Bijective σ) (δ : SigmaDerivation σ) (b : R) (n : ℕ) :
    MulOpposite.op (leftNormPower hσ δ b n) =
      normPower (oppositeTwist (AlgEquiv.ofBijective σ hσ))
        (oppositeSigmaDerivation (AlgEquiv.ofBijective σ hσ) δ) (MulOpposite.op b) n := by
  induction n with | zero => simp | succ n ih =>
    rw [normPower_succ, ← ih, oppositeTwist_op,
      oppositeSigmaDerivation_op (AlgEquiv.ofBijective σ hσ) δ, leftNormPower_succ]
    change MulOpposite.op (b * (AlgEquiv.ofBijective σ hσ).symm _ -
        δ ((AlgEquiv.ofBijective σ hσ).symm _)) =
      MulOpposite.op ((AlgEquiv.ofBijective σ hσ).symm _) * MulOpposite.op b +
        MulOpposite.op (-δ ((AlgEquiv.ofBijective σ hσ).symm _))
    rw [← MulOpposite.op_mul, ← MulOpposite.op_add, sub_eq_add_neg]

section FixedBijectiveTwist
variable {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Dual (left) Lam–Leroy skew evaluation `f ↦ ∑ i, leftNormPower hσ δ b i * rightCoeff f i`
for a bijective twist `σ : R →ₐ[k] R`. -/
def leftSkewEval (hσ : Function.Bijective σ) (b : R) : OreExtension σ δ →ₗ[k] R :=
  (Finsupp.lsum k fun n ↦ LinearMap.mulLeft k (leftNormPower hσ δ b n)).comp
    (rightCoeffLinearEquiv hσ).toLinearMap

theorem leftSkewEval_def (hσ : Function.Bijective σ) (b : R) (f : OreExtension σ δ) :
    leftSkewEval hσ b f = ∑ i ∈ (rightCoeffLinearEquiv hσ f).support,
      leftNormPower hσ δ b i * rightCoeffLinearEquiv hσ f i := by simp [leftSkewEval, Finsupp.sum]

@[simp, grind =] theorem leftSkewEval_C (hσ : Function.Bijective σ) (b a : R) :
    leftSkewEval (δ := δ) hσ b (C a) = a := by simp [leftSkewEval]

@[simp, grind =] theorem leftSkewEval_one (hσ : Function.Bijective σ) (b : R) :
    leftSkewEval (δ := δ) hσ b 1 = 1 := by rw [← C_one, leftSkewEval_C]

@[simp, grind =] theorem leftSkewEval_X_pow (hσ : Function.Bijective σ) (b : R) (n : ℕ) :
    leftSkewEval (δ := δ) hσ b (X ^ n) = leftNormPower hσ δ b n := by simp [leftSkewEval]

@[simp, grind =] theorem leftSkewEval_X (hσ : Function.Bijective σ) (b : R) :
    leftSkewEval (δ := δ) hσ b X = b := by rw [← pow_one X, leftSkewEval_X_pow, leftNormPower_one]

/-- Right `R`-linearity of `leftSkewEval hσ b`. -/
@[simp, grind =] theorem leftSkewEval_mul_C (hσ : Function.Bijective σ) (b a : R)
    (f : OreExtension σ δ) : leftSkewEval hσ b (f * C a) = leftSkewEval hσ b f * a := by
  conv_lhs => rw [(ofRightCoeff_rightCoeffLinearEquiv hσ f).symm, ← ofRightCoeff_op_smul]
  simp only [leftSkewEval, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    rightCoeffLinearEquiv_ofRightCoeff]
  generalize rightCoeffLinearEquiv hσ f = c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [smul_add, map_add, map_add, add_mul, ih₁, ih₂]
  | single n r => simp [mul_assoc]

private theorem op_leftSkewEval_eq_skewEval_opposite (hσ : Function.Bijective σ) (b : R)
    (f : OreExtension σ δ) :
    MulOpposite.op (leftSkewEval hσ b f) =
      skewEval (MulOpposite.op b) (mulOppositeAlgEquivOfBijective hσ δ (MulOpposite.op f)) := by
  have hf := (ofRightCoeff_rightCoeffLinearEquiv hσ f).symm
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  generalize rightCoeffLinearEquiv hσ f = c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ =>
    rw [map_add, map_add, MulOpposite.op_add, MulOpposite.op_add, map_add, map_add, ih₁, ih₂]
  | single n r =>
    rw [ofRightCoeff_single, leftSkewEval_mul_C, leftSkewEval_X_pow, MulOpposite.op_mul,
      MulOpposite.op_mul, MulOpposite.op_pow, map_mul, map_pow,
      mulOppositeAlgEquivOfBijective_op_C, mulOppositeAlgEquivOfBijective_op_X,
      skewEval_C_mul, skewEval_X_pow, op_leftNormPower_eq_normPower_opposite]

/-- **Dual (Left) Lam–Leroy Skew Remainder Formula**: for bijective `σ`, every `f` has a unique
right quotient `s` with `f = (X - C b) * s + C (leftSkewEval hσ b f)`. -/
theorem existsUnique_X_sub_C_mul_add_C_leftSkewEval (hσ : Function.Bijective σ) (b : R)
    (f : OreExtension σ δ) :
    ∃! s : OreExtension σ δ, f = (X - C b) * s + C (leftSkewEval hσ b f) := by
  let Φ := mulOppositeAlgEquivOfBijective hσ δ
  have hΦ_lin : Φ (MulOpposite.op (X - C b)) = X - C (MulOpposite.op b) := by
    rw [MulOpposite.op_sub, map_sub, mulOppositeAlgEquivOfBijective_op_X,
      mulOppositeAlgEquivOfBijective_op_C]
  obtain ⟨s', hs', huniq⟩ :=
    existsUnique_mul_X_sub_C_add_C_skewEval (MulOpposite.op b) (Φ (MulOpposite.op f))
  refine ⟨(Φ.symm s').unop, ?_, fun s hs ↦ ?_⟩
  · apply MulOpposite.op_injective; apply Φ.injective
    rw [MulOpposite.op_add, MulOpposite.op_mul, map_add, map_mul,
      mulOppositeAlgEquivOfBijective_op_C, op_leftSkewEval_eq_skewEval_opposite,
      show Φ (MulOpposite.op (Φ.symm s').unop) = s' by simp [Φ], hΦ_lin, ← hs']
  · have hs_op : Φ (MulOpposite.op f) =
        Φ (MulOpposite.op s) * (X - C (MulOpposite.op b)) +
          C (skewEval (MulOpposite.op b) (Φ (MulOpposite.op f))) := by
      rw [← hΦ_lin, ← op_leftSkewEval_eq_skewEval_opposite, ← mulOppositeAlgEquivOfBijective_op_C,
        ← map_mul, ← map_add, ← MulOpposite.op_mul, ← MulOpposite.op_add, ← hs]
    simpa [Φ] using congrArg (fun z ↦ (Φ.symm z).unop) (huniq (Φ (MulOpposite.op s)) hs_op)

/-- **Left Linear Factor Theorem**: for bijective `σ`, `X - C b` left-divides `f` iff
`leftSkewEval hσ b f = 0`. -/
@[simp, grind =] theorem leftDvd_X_sub_C_iff (hσ : Function.Bijective σ) {b : R}
    {f : OreExtension σ δ} : LeftDvd (X - C b) f ↔ leftSkewEval hσ b f = 0 := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h0 ↦
    let ⟨s, hs, _⟩ := existsUnique_X_sub_C_mul_add_C_leftSkewEval hσ b f
    ⟨s, by simpa [h0] using hs⟩⟩
  let Φ := mulOppositeAlgEquivOfBijective hσ δ
  have h0 := (skewEval_eq_zero_iff_exists_mul_X_sub_C (MulOpposite.op b)
    (Φ (MulOpposite.op f))).mpr ⟨Φ (MulOpposite.op s), by
      rw [hs, MulOpposite.op_mul, map_mul, MulOpposite.op_sub, map_sub,
        mulOppositeAlgEquivOfBijective_op_X, mulOppositeAlgEquivOfBijective_op_C]⟩
  exact MulOpposite.op_injective (by
    rw [op_leftSkewEval_eq_skewEval_opposite, h0, MulOpposite.op_zero])

/-- Binomial left linear factor criterion:
`LeftDvd (X - C b) (X ^ m - C a) ↔ leftNormPower hσ δ b m = a`. -/
theorem leftDvd_X_pow_sub_C_iff (hσ : Function.Bijective σ) {b a : R} (m : ℕ) :
    LeftDvd (X (σ := σ) (δ := δ) - C b) (X ^ m - C a) ↔ leftNormPower hσ δ b m = a := by
  rw [leftDvd_X_sub_C_iff hσ, map_sub, leftSkewEval_X_pow, leftSkewEval_C, sub_eq_zero]

end FixedBijectiveTwist
end LeftSkewEval

/-! ### 4. Nontrivial positive and negative witnesses -/

section FactorizationWitnesses

/-- Positive and negative witnesses for `RightDvd`, `LeftDvd`, `IsSimilar`, and `IsIrreducible` in
`ℚ[X; id, 0]`: `X - C 1` is irreducible and both right- and left-divides `X ^ 2 - C 1`, while
`X - C 2` neither right- nor left-divides `X ^ 2 - C 1`, `X ^ 2 - C 1` is reducible, and `X` is
similar to `X` but not to `X ^ 2`. -/
theorem factorization_witnesses_rat :
    let σ : ℚ →ₐ[ℚ] ℚ := AlgHom.id ℚ ℚ
    let δ : SigmaDerivation σ := 0
    let Xq : OreExtension σ δ := X
    RightDvd (Xq - C 1) (Xq ^ 2 - C 1) ∧ ¬ RightDvd (Xq - C 2) (Xq ^ 2 - C 1) ∧
    LeftDvd (Xq - C 1) (Xq ^ 2 - C 1) ∧ ¬ LeftDvd (Xq - C 2) (Xq ^ 2 - C 1) ∧
    IsIrreducible (Xq - C 1) ∧ ¬ IsIrreducible (Xq ^ 2 - C 1) ∧
    IsSimilar Xq Xq ∧ ¬ IsSimilar Xq (Xq ^ 2) := by
  intro σ δ Xq
  have hσ : Function.Bijective σ := Function.bijective_id
  have hσinv : ∀ q : ℚ, (Equiv.ofBijective σ hσ).symm q = q := fun q ↦
    (Equiv.ofBijective σ hσ).injective (by simp [σ])
  have hfac : Xq ^ 2 - C 1 = (Xq + C 1) * (Xq - C 1) := by
    rw [add_mul, mul_sub, mul_sub, sq, C_one, one_mul, mul_one, mul_one]; abel
  refine ⟨⟨Xq + C 1, hfac⟩, ?_, ?_, ?_, isIrreducible_X_sub_C 1, ?_, IsSimilar.refl Xq, ?_⟩
  · rw [rightDvd_X_sub_C_iff, map_sub, skewEval_X_pow, skewEval_C,
      normPower_succ, normPower_one]
    simp only [AlgHom.id_apply, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
    norm_num
  · rw [leftDvd_X_pow_sub_C_iff hσ, leftNormPower_zero_derivation_succ, leftNormPower_one, hσinv]
    norm_num
  · rw [leftDvd_X_pow_sub_C_iff hσ, leftNormPower_zero_derivation_succ, leftNormPower_one, hσinv]
    norm_num
  · intro hirr
    rcases hirr.2 (Xq + C 1) (Xq - C 1) hfac with h1 | h2
    · have hadd : (Xq + C 1).natDegree = 1 := by
        simpa [sub_neg_eq_add] using natDegree_X_sub_C (σ := σ) (δ := δ) (-1 : ℚ)
      omega
    · rw [natDegree_X_sub_C] at h2; omega
  · intro hsim
    have hdeg := hsim.natDegree_eq
    rw [natDegree_X, natDegree_X_pow] at hdeg; omega

end FactorizationWitnesses

end TauCeti.OreExtension
