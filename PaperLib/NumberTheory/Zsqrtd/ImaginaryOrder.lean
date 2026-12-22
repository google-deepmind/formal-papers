module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.Algebra.QuadraticAlgebra.Int
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

/-!
# Conductor Suborders and Imaginary Quadratic Orders

Arithmetic and factorization foundations of quadratic suborders and imaginary quadratic orders:
1. **Conductor suborders of `ℤ√d`**: `PaperLib.Zsqrtd.orderEmbedding`,
   `PaperLib.Zsqrtd.conductorSubring`, `PaperLib.Zsqrtd.conductorUnitSubgroup`, and
   `PaperLib.Zsqrtd.conductorUnitIndex`.
2. **Imaginary quadratic orders**: domain and `WfDvdMonoid` structures (for `QuadraticAlgebra ℤ`
   and `ℤ√d`), `PaperLib.QuadraticAlgebra.OmegaOrder`, `PaperLib.QuadraticAlgebra.ImaginaryOrder`,
   equivalences with `QuadraticAlgebra ℤ` and `ℤ√(n ^ 2 * d)`, class number one bridge, and
   `normGen` identities.
3. **Norm bounds and inert primes**: norm lower bounds, irreducibility of small primes, and failure
   of unique factorization in `ℤ√d` for $d < -2$.

## Main declarations

- `PaperLib.Zsqrtd.orderEmbedding`, `PaperLib.Zsqrtd.conductorSubring`,
  `PaperLib.Zsqrtd.range_orderEmbedding`, `PaperLib.Zsqrtd.sqrtd_mem_conductorSubring_iff`,
  `PaperLib.Zsqrtd.conductorUnitSubgroup`, `PaperLib.Zsqrtd.conductorUnitIndex`,
  `PaperLib.Zsqrtd.unitOfNormEqOne`.
- `PaperLib.QuadraticAlgebra.isUnit_iff_norm_eq_one_of_discr_nonpos`,
  `PaperLib.QuadraticAlgebra.isDomain_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.wfDvdMonoid_of_discr_neg`,
  `PaperLib.QuadraticAlgebra.irreducible_of_prime_norm`.
- `PaperLib.QuadraticAlgebra.OmegaOrder`, `PaperLib.QuadraticAlgebra.OmegaOrder.toMaximal`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.equivOmega`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.equivZsqrtd`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.toMaximal`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.classNumber_eq_one_iff_uniqueFactorizationMonoid`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.paramA`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.paramB`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.absDiscr`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.normGen`.
- `PaperLib.Zsqrtd.isDomain_iff_not_isSquare`, `PaperLib.Zsqrtd.isDomain_of_lt_zero`,
  `PaperLib.Zsqrtd.norm_pos_iff_of_neg`, `PaperLib.Zsqrtd.neg_le_norm_of_im_ne_zero`,
  `PaperLib.Zsqrtd.irreducible_intCast_of_prime_of_lt_neg`,
  `PaperLib.Zsqrtd.not_uniqueFactorizationMonoid_of_prime_dvd_sq_sub`,
  `PaperLib.Zsqrtd.not_uniqueFactorizationMonoid_of_lt_neg_two`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.one_sub_le_four_mul_norm_of_im_ne_zero`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.irreducible_intCast_of_prime_of_lt`.

## References

* William Gasarch, *Fermat's Last Theorem, Schur's Theorem (in Ramsey Theory), and the
  infinitude of the primes*, arXiv:2302.04755 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

private lemma wfDvdMonoid_of_norm_lt {R : Type*} [CommMonoidWithZero R] (f : R → ℕ)
    (h : ∀ {a b : R}, b ≠ 0 → DvdNotUnit a b → f a < f b) : WfDvdMonoid R := by
  have hacc : ∀ (n : ℕ) (x : R), x ≠ 0 → f x = n → Acc DvdNotUnit x := fun n ↦
    Nat.strong_induction_on n fun n ih x hx0 hxn ↦
      Acc.intro x fun y hyx ↦ ih (f y) (hxn ▸ h hx0 hyx) y hyx.1 rfl
  refine ⟨fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; exact Acc.intro 0 fun y hy ↦ hacc (f y) y hy.1 rfl
  · exact hacc (f x) x hx0 rfl

private lemma surjective_iff_eq_one_of_im_scale {α β : Type*} {n : ℤ} (hn : 0 ≤ n)
    (f : α → β) (imA : α → ℤ) (imB : β → ℤ) (w : β) (hw : imB w = 1)
    (him : ∀ z, imB (f z) = n * imA z) (h1 : n = 1 → Function.Surjective f) :
    Function.Surjective f ↔ n = 1 := by
  refine ⟨fun hsurj ↦ ?_, h1⟩
  rcases hsurj w with ⟨z, hz⟩
  have hmul : n * imA z = 1 := by rw [← him z, hz, hw]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h <;> omega

section ZsqrtdConductorOrders

namespace Zsqrtd

open _root_.Zsqrtd

/-- Ring map `ℤ√(n ^ 2 * d) →+* ℤ√d` sending `⟨x, y⟩ ↦ ⟨x, n * y⟩`. -/
@[expose] def orderEmbedding (n d : ℤ) : ℤ√(n ^ 2 * d) →+* ℤ√d :=
  _root_.Zsqrtd.lift ⟨⟨0, n⟩, by rw [sq]; ext <;> simp; ring⟩

/-- Coordinate action of `PaperLib.Zsqrtd.orderEmbedding n d` on `⟨x, y⟩`. -/
@[simp, grind =] lemma orderEmbedding_apply (n d x y : ℤ) :
    orderEmbedding n d ⟨x, y⟩ = ⟨x, n * y⟩ := by ext <;> simp [orderEmbedding, mul_comm]

/-- `PaperLib.Zsqrtd.orderEmbedding n d` preserves the real coordinate. -/
@[simp] lemma re_orderEmbedding (n d : ℤ) (z : ℤ√(n ^ 2 * d)) :
    (orderEmbedding n d z).re = z.re := by cases z; simp

/-- `PaperLib.Zsqrtd.orderEmbedding n d` scales the imaginary coordinate by $n$. -/
@[simp] lemma im_orderEmbedding (n d : ℤ) (z : ℤ√(n ^ 2 * d)) :
    (orderEmbedding n d z).im = n * z.im := by cases z; simp

/-- Image of the radical generator $\sqrt{n^2 d}$ under `PaperLib.Zsqrtd.orderEmbedding n d`. -/
@[simp] lemma orderEmbedding_sqrtd (n d : ℤ) : orderEmbedding n d sqrtd = ⟨0, n⟩ := by ext <;> simp

/-- `PaperLib.Zsqrtd.orderEmbedding n d` preserves the algebraic norm. -/
@[simp] lemma norm_orderEmbedding (n d : ℤ) (z : ℤ√(n ^ 2 * d)) :
    (orderEmbedding n d z).norm = z.norm := by
  simp only [norm_def, re_orderEmbedding, im_orderEmbedding]; ring

/-- For $n \ne 0$, `PaperLib.Zsqrtd.orderEmbedding n d` is injective. -/
theorem orderEmbedding_injective {n : ℤ} (d : ℤ) (hn : n ≠ 0) :
    Function.Injective (orderEmbedding n d) := fun _ _ h ↦ by
  ext
  · simpa using congrArg re h
  · exact mul_left_cancel₀ hn (by simpa using congrArg im h)

/-- For $n \ge 0$, `PaperLib.Zsqrtd.orderEmbedding n d` is surjective if and only if $n = 1$. -/
theorem orderEmbedding_surjective_iff (d : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    Function.Surjective (orderEmbedding n d) ↔ n = 1 :=
  surjective_iff_eq_one_of_im_scale hn (orderEmbedding n d) im im ⟨0, 1⟩ rfl (im_orderEmbedding n d)
    (by rintro rfl ⟨x, y⟩; exact ⟨⟨x, y⟩, by simp [orderEmbedding_apply 1 d x y]⟩)

/-- In $\mathbb{Z}[\sqrt{n^2 d}]$ ($d < 0, n \ne 0$), any integer $m \ne \pm 1$ is a nonunit. -/
theorem not_isUnit_intCast_order {n d m : ℤ} (hd : d < 0) (hn : n ≠ 0)
    (hm1 : m ≠ 1) (hm2 : m ≠ -1) : ¬ IsUnit (m : ℤ√(n ^ 2 * d)) := by
  have hnd : n ^ 2 * d ≤ 0 := by have := sq_pos_of_ne_zero hn; nlinarith
  rw [← norm_eq_one_iff' hnd, norm_intCast]
  exact fun h ↦ (Int.eq_one_or_neg_one_of_mul_eq_one h).elim hm1 hm2

/-- Conductor-$f$ suborder $\mathbb{Z} + f\mathbb{Z}[\sqrt{d}]$ bundled as a subring of `ℤ√d`. -/
@[expose] def conductorSubring (d f : ℤ) : Subring (ℤ√d) where
  carrier := {z : ℤ√d | f ∣ z.im}
  mul_mem' {z w} hz hw := by
    change f ∣ (z * w).im
    rw [im_mul]
    exact dvd_add (dvd_mul_of_dvd_right hw z.re) (dvd_mul_of_dvd_left hz w.re)
  one_mem' := by simp
  add_mem' hz hw := dvd_add hz hw
  zero_mem' := by simp
  neg_mem' hz := dvd_neg.mpr hz

/-- Membership characterization for `PaperLib.Zsqrtd.conductorSubring d f`. -/
@[simp, grind =] lemma mem_conductorSubring_iff {d f : ℤ} {z : ℤ√d} :
    z ∈ conductorSubring d f ↔ f ∣ z.im := Iff.rfl

/-- `PaperLib.Zsqrtd.conductorSubring d f` is closed under quadratic conjugation `star`. -/
theorem star_mem_conductorSubring {d f : ℤ} {z : ℤ√d} (hz : z ∈ conductorSubring d f) :
    star z ∈ conductorSubring d f := dvd_neg.mpr hz

/-- The range of `PaperLib.Zsqrtd.orderEmbedding f d` equals `conductorSubring d f`. -/
@[simp] theorem range_orderEmbedding (f d : ℤ) :
    (orderEmbedding f d).range = conductorSubring d f := by
  ext z; simp only [RingHom.mem_range, mem_conductorSubring_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.im, hw ▸ im_orderEmbedding f d w⟩,
    fun ⟨y, hy⟩ ↦ ⟨⟨z.re, y⟩, by ext <;> simp [hy]⟩⟩

/-- Antitone divisibility of `conductorSubring` under $f_1 \mid f_2$. -/
theorem conductorSubring_le_of_dvd (d : ℤ) {f₁ f₂ : ℤ} (hf : f₁ ∣ f₂) :
    conductorSubring d f₂ ≤ conductorSubring d f₁ := fun _ hz ↦ dvd_trans hf hz

/-- At conductor $f = 1$, `PaperLib.Zsqrtd.conductorSubring d 1` is the full ring `⊤`. -/
@[simp] theorem conductorSubring_one (d : ℤ) : conductorSubring d 1 = ⊤ := by ext; simp

/-- The generator $\sqrt{d}$ belongs to `conductorSubring d f` iff $f$ is a unit in $\mathbb{Z}$. -/
theorem sqrtd_mem_conductorSubring_iff (d f : ℤ) :
    (sqrtd : ℤ√d) ∈ conductorSubring d f ↔ IsUnit f := by
  simp [isUnit_iff_dvd_one]

/-- The generator $\sqrt{d}$ does not belong to `conductorSubring d f` iff $f$ is a nonunit. -/
theorem sqrtd_notMem_conductorSubring_iff (d f : ℤ) :
    (sqrtd : ℤ√d) ∉ conductorSubring d f ↔ ¬ IsUnit f :=
  not_congr (sqrtd_mem_conductorSubring_iff d f)

private lemma norm_units_mul_inv {d : ℤ} (u : (ℤ√d)ˣ) :
    (u : ℤ√d).norm * ((↑u⁻¹ : ℤ√d)).norm = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]

/-- For $u \in (\mathbb{Z}[\sqrt{d}])^\times$, $u^{-1} = \mathrm{N}(u^{-1})\bar{u}$. -/
theorem val_inv_eq_norm_inv_mul_star {d : ℤ} (u : (ℤ√d)ˣ) :
    (↑u⁻¹ : ℤ√d) = (((↑u⁻¹ : ℤ√d)).norm : ℤ√d) * star (u : ℤ√d) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [mul_left_comm, ← norm_eq_mul_conj, ← Int.cast_mul, mul_comm, norm_units_mul_inv, Int.cast_one]

/-- If $u \in \mathbb{Z}[\sqrt{d}]^\times$ lies in $\mathcal{O}_f(d)$, so does $u^{-1}$. -/
theorem val_inv_mem_conductorSubring {d f : ℤ} {u : (ℤ√d)ˣ}
    (hu : (u : ℤ√d) ∈ conductorSubring d f) : (↑u⁻¹ : ℤ√d) ∈ conductorSubring d f := by
  rw [val_inv_eq_norm_inv_mul_star]
  exact (conductorSubring d f).mul_mem (by simp) (star_mem_conductorSubring hu)

/-- The unit subgroup $U_f(d) \le \mathbb{Z}[\sqrt{d}]^\times$ of units in $\mathcal{O}_f(d)$. -/
@[expose] def conductorUnitSubgroup (d f : ℤ) : Subgroup (ℤ√d)ˣ where
  carrier := {u : (ℤ√d)ˣ | (u : ℤ√d) ∈ conductorSubring d f}
  mul_mem' hu hw := (conductorSubring d f).mul_mem hu hw
  one_mem' := (conductorSubring d f).one_mem
  inv_mem' hu := val_inv_mem_conductorSubring hu

/-- Membership characterization for `PaperLib.Zsqrtd.conductorUnitSubgroup d f`. -/
@[simp, grind =] lemma mem_conductorUnitSubgroup_iff {d f : ℤ} {u : (ℤ√d)ˣ} :
    u ∈ conductorUnitSubgroup d f ↔ f ∣ (u : ℤ√d).im := Iff.rfl

/-- Antitone divisibility of `conductorUnitSubgroup` under $f_1 \mid f_2$. -/
theorem conductorUnitSubgroup_le_of_dvd (d : ℤ) {f₁ f₂ : ℤ} (hf : f₁ ∣ f₂) :
    conductorUnitSubgroup d f₂ ≤ conductorUnitSubgroup d f₁ := fun _ hu ↦ dvd_trans hf hu

/-- At conductor $f = 1$, `PaperLib.Zsqrtd.conductorUnitSubgroup d 1` is `⊤`. -/
@[simp] theorem conductorUnitSubgroup_one (d : ℤ) : conductorUnitSubgroup d 1 = ⊤ := by ext; simp

/-- The conductor unit index $e_f(d) = [\mathbb{Z}[\sqrt{d}]^\times : U_f(d)] \in \mathbb{N}$. -/
@[expose] noncomputable def conductorUnitIndex (d f : ℤ) : ℕ := (conductorUnitSubgroup d f).index

/-- At conductor $f = 1$, `PaperLib.Zsqrtd.conductorUnitIndex d 1` equals $1$. -/
@[simp] theorem conductorUnitIndex_one (d : ℤ) : conductorUnitIndex d 1 = 1 := by
  simp [conductorUnitIndex]

/-- Any $z \in \mathbb{Z}[\sqrt{d}]$ of norm $1$ defines a unit with inverse $\bar{z}$. -/
@[expose] def unitOfNormEqOne {d : ℤ} {z : ℤ√d} (hz : z.norm = 1) : (ℤ√d)ˣ :=
  ⟨z, star z, by rw [← norm_eq_mul_conj, hz, Int.cast_one],
    by rw [mul_comm, ← norm_eq_mul_conj, hz, Int.cast_one]⟩

/-- Underlying element of `PaperLib.Zsqrtd.unitOfNormEqOne hz` in $\mathbb{Z}[\sqrt{d}]$. -/
@[simp] lemma coe_unitOfNormEqOne {d : ℤ} {z : ℤ√d} (hz : z.norm = 1) :
    (unitOfNormEqOne hz : ℤ√d) = z := rfl

/-- Underlying element of `(PaperLib.Zsqrtd.unitOfNormEqOne hz)⁻¹` is `star z`. -/
@[simp] lemma coe_inv_unitOfNormEqOne {d : ℤ} {z : ℤ√d} (hz : z.norm = 1) :
    (↑(unitOfNormEqOne hz)⁻¹ : ℤ√d) = star z := rfl

end Zsqrtd

end ZsqrtdConductorOrders

section NegativeDiscriminantOrders

namespace QuadraticAlgebra

open _root_.QuadraticAlgebra

private lemma norm_nonneg_of_discr_nonpos {a b : ℤ} (hd : discr a b ≤ 0)
    (z : QuadraticAlgebra ℤ a b) : 0 ≤ z.norm := by
  have h4 := four_mul_norm_eq z
  nlinarith [sq_nonneg z.trace, sq_nonneg z.im]

/-- Over $\mathbb{Z}$ with `discr a b ≤ 0`, $z$ is a unit if and only if $N(z) = 1$. -/
theorem isUnit_iff_norm_eq_one_of_discr_nonpos {a b : ℤ} (hd : discr a b ≤ 0)
    (z : QuadraticAlgebra ℤ a b) : IsUnit z ↔ z.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonneg_of_discr_nonpos hd z; omega

/-- Over $\mathbb{Z}$ with `discr a b < 0`, $N(z) = 0$ if and only if $z = 0$. -/
theorem norm_eq_zero_iff_of_discr_neg {a b : ℤ} (hd : discr a b < 0)
    (z : QuadraticAlgebra ℤ a b) : z.norm = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, _root_.QuadraticAlgebra.norm_zero]⟩
  have h4 : (2 * z.re + b * z.im) ^ 2 - discr a b * z.im ^ 2 = 0 := by
    rw [← trace_def, ← four_mul_norm_eq, hz, mul_zero]
  have him : z.im = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (2 * z.re + b * z.im), sq_nonneg z.im])
  have hre : z.re = 0 := by rw [him] at h4; nlinarith
  exact QuadraticAlgebra.ext hre him

/-- Over $\mathbb{Z}$ with `discr a b < 0`, $0 < N(z)$ if and only if $z \ne 0$. -/
theorem norm_pos_iff_of_discr_neg {a b : ℤ} (hd : discr a b < 0)
    (z : QuadraticAlgebra ℤ a b) : 0 < z.norm ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (norm_nonneg_of_discr_nonpos hd.le z), ne_comm, Ne,
    norm_eq_zero_iff_of_discr_neg hd]

/-- Over $\mathbb{Z}$ (`discr a b < 0`), a nonzero $z$ has $1 < N(z)$ iff $z$ is a nonunit. -/
theorem one_lt_norm_iff_of_discr_neg {a b : ℤ} (hd : discr a b < 0) {z : QuadraticAlgebra ℤ a b}
    (hz : z ≠ 0) : 1 < z.norm ↔ ¬ IsUnit z := by
  rw [isUnit_iff_norm_eq_one_of_discr_nonpos hd.le]
  have := (norm_pos_iff_of_discr_neg hd z).mpr hz; omega

/-- Over $\mathbb{Z}$, `discr a b < 0` implies `IsDomain (QuadraticAlgebra ℤ a b)`. -/
theorem isDomain_of_discr_neg {a b : ℤ} (hd : discr a b < 0) :
    IsDomain (QuadraticAlgebra ℤ a b) :=
  Int.isDomain_iff.mpr fun ⟨_, hr⟩ ↦ by nlinarith

/-- Over $\mathbb{Z}$, `discr a b < 0` implies `NoZeroDivisors (QuadraticAlgebra ℤ a b)`. -/
theorem noZeroDivisors_of_discr_neg {a b : ℤ} (hd : discr a b < 0) :
    NoZeroDivisors (QuadraticAlgebra ℤ a b) :=
  (isDomain_of_discr_neg hd).to_noZeroDivisors

/-- Over $\mathbb{Z}$ (`discr a b < 0`), `DvdNotUnit x y` into $y \ne 0$ gives $|N(x)| < |N(y)|$. -/
theorem natAbs_norm_lt_of_dvdNotUnit {a b : ℤ} (hd : discr a b < 0)
    {x y : QuadraticAlgebra ℤ a b} (hy : y ≠ 0) (h : DvdNotUnit x y) :
    x.norm.natAbs < y.norm.natAbs := by
  rcases h with ⟨hx0, c, hc_not_unit, rfl⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact hy (mul_zero x)
  have hx_pos : 0 < x.norm := (norm_pos_iff_of_discr_neg hd x).mpr hx0
  have hc_gt : 1 < c.norm := (one_lt_norm_iff_of_discr_neg hd hc0).mpr hc_not_unit
  have hlt : x.norm < (x * c).norm := by rw [map_mul]; nlinarith
  zify; rwa [abs_of_nonneg hx_pos.le, abs_of_nonneg (norm_nonneg_of_discr_nonpos hd.le (x * c))]

/-- Over $\mathbb{Z}$, `discr a b < 0` implies `WfDvdMonoid (QuadraticAlgebra ℤ a b)`. -/
theorem wfDvdMonoid_of_discr_neg {a b : ℤ} (hd : discr a b < 0) :
    WfDvdMonoid (QuadraticAlgebra ℤ a b) :=
  wfDvdMonoid_of_norm_lt (fun z ↦ z.norm.natAbs) (natAbs_norm_lt_of_dvdNotUnit hd)

/-- Over any commutative domain $R$, any $z$ with prime norm in $R$ is irreducible. -/
theorem irreducible_of_prime_norm {R : Type*} [CommRing R] [IsCancelMulZero R] {a b : R}
    {z : QuadraticAlgebra R a b} (hp : Prime z.norm) : Irreducible z :=
  ⟨fun hu ↦ hp.not_isUnit (isUnit_iff_norm_isUnit.mp hu), fun _ _ hxy ↦
    (hp.irreducible.isUnit_or_isUnit (by rw [hxy, map_mul])).imp
      isUnit_iff_norm_isUnit.mpr isUnit_iff_norm_isUnit.mpr⟩

/-- The $\omega$-order $\mathbb{Z}[n\omega_d]$ (`QuadraticAlgebra ℤ (n ^ 2 * ((d - 1) / 4)) n`). -/
abbrev OmegaOrder (n d : ℤ) : Type := QuadraticAlgebra ℤ (n ^ 2 * ((d - 1) / 4)) n

namespace OmegaOrder

variable {n d : ℤ}

/-- When $d \equiv 1 \pmod 4$, `OmegaOrder n d` has discriminant $n^2 d$. -/
theorem discr_eq (hd : d % 4 = 1) : discr (n ^ 2 * ((d - 1) / 4)) n = n ^ 2 * d := by
  rw [discr_def]
  linear_combination n ^ 2 * Int.mul_ediv_cancel' (by omega : (4 : ℤ) ∣ d - 1)

private lemma discr_neg (hn : n ≠ 0) (hd0 : d < 0) (hd : d % 4 = 1) :
    discr (n ^ 2 * ((d - 1) / 4)) n < 0 := by
  rw [discr_eq hd]; have := sq_pos_of_ne_zero hn; nlinarith

/-- When $d \equiv 1 \pmod 4$, $N(x + y(n\omega_d)) = x^2 + n x y + n^2 ((1 - d) / 4) y^2$. -/
theorem norm_eq (hd : d % 4 = 1) (z : OmegaOrder n d) :
    z.norm = z.re ^ 2 + n * z.re * z.im + n ^ 2 * ((1 - d) / 4) * z.im ^ 2 := by
  have hdiv : (1 - d) / 4 = -((d - 1) / 4) := by omega
  rw [norm_def, hdiv]; ring

/-- For $d \equiv 1 \pmod 4$, `4 * z.norm = (2 * z.re + n * z.im) ^ 2 - d * n ^ 2 * z.im ^ 2`. -/
theorem four_mul_norm (hd : d % 4 = 1) (z : OmegaOrder n d) :
    4 * z.norm = (2 * z.re + n * z.im) ^ 2 - d * n ^ 2 * z.im ^ 2 := by
  rw [four_mul_norm_eq, trace_def, discr_eq hd]; ring

/-- When $d \equiv 1 \pmod 4$, $\omega \in \mathrm{OmegaOrder}\,n\,d$ has norm $n^2(1-d)/4$. -/
theorem norm_omega (hd : d % 4 = 1) :
    (ω : OmegaOrder n d).norm = n ^ 2 * ((1 - d) / 4) := by rw [norm_eq hd]; simp

/-- Canonical $\mathbb{Z}$-algebra embedding $\mathbb{Z}[n\omega_d] \to \mathbb{Z}[\omega_d]$. -/
@[expose] def toMaximal (n d : ℤ) : OmegaOrder n d →ₐ[ℤ] OmegaOrder 1 d :=
  changeGenerator (1 ^ 2 * ((d - 1) / 4)) 1 n 0 (by ring) (by ring)

/-- Coordinate formula for `OmegaOrder.toMaximal`. -/
@[simp, grind =] lemma toMaximal_apply (n d x y : ℤ) : toMaximal n d ⟨x, y⟩ = ⟨x, n * y⟩ := by
  rw [← re_smul_add_im_smul ⟨x, y⟩, map_add, map_smul, map_smul, map_one, toMaximal,
    changeGenerator_omega]
  ext <;> simp [mul_comm]

/-- `OmegaOrder.toMaximal` preserves the real coordinate. -/
@[simp] lemma re_toMaximal (n d : ℤ) (z : OmegaOrder n d) : (toMaximal n d z).re = z.re := by
  cases z; simp

/-- `OmegaOrder.toMaximal` multiplies the imaginary coordinate by $n$. -/
@[simp] lemma im_toMaximal (n d : ℤ) (z : OmegaOrder n d) : (toMaximal n d z).im = n * z.im := by
  cases z; simp

/-- `OmegaOrder.toMaximal` sends the generator $\omega$ to $\langle 0, n \rangle$. -/
@[simp] lemma toMaximal_omega (n d : ℤ) : toMaximal n d ω = ⟨0, n⟩ := by ext <;> simp

/-- `OmegaOrder.toMaximal` preserves the quadratic norm. -/
@[simp] lemma norm_toMaximal (n d : ℤ) (z : OmegaOrder n d) : (toMaximal n d z).norm = z.norm := by
  simp only [norm_def, re_toMaximal, im_toMaximal]; ring

/-- For $n \ne 0$, `OmegaOrder.toMaximal n d` is injective. -/
theorem toMaximal_injective {n : ℤ} (d : ℤ) (hn : n ≠ 0) : Function.Injective (toMaximal n d) :=
  changeGenerator_injective _ _ n 0 (by ring) (by ring) (IsRegular.of_ne_zero hn)

/-- For $n \ge 0$, `OmegaOrder.toMaximal n d` is surjective if and only if $n = 1$. -/
theorem toMaximal_surjective_iff (d : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    Function.Surjective (toMaximal n d) ↔ n = 1 :=
  surjective_iff_eq_one_of_im_scale hn (toMaximal n d) im im ⟨0, 1⟩ rfl (im_toMaximal n d)
    (by rintro rfl ⟨x, y⟩; exact ⟨⟨x, y⟩, by simp⟩)

/-- When $n \ne 0$, $d < 0$, and $d \equiv 1 \pmod 4$, `OmegaOrder n d` has no zero divisors. -/
theorem noZeroDivisors (hn : n ≠ 0) (hd0 : d < 0) (hd : d % 4 = 1) :
    NoZeroDivisors (OmegaOrder n d) := noZeroDivisors_of_discr_neg (discr_neg hn hd0 hd)

/-- When $n \ne 0$, $d < 0$, and $d \equiv 1 \pmod 4$, `OmegaOrder n d` is an integral domain. -/
theorem isDomain (hn : n ≠ 0) (hd0 : d < 0) (hd : d % 4 = 1) :
    IsDomain (OmegaOrder n d) := isDomain_of_discr_neg (discr_neg hn hd0 hd)

/-- When $n \ne 0$, $d < 0$, and $d \equiv 1 \pmod 4$, `OmegaOrder n d` is a `WfDvdMonoid`. -/
theorem wfDvdMonoid (hn : n ≠ 0) (hd0 : d < 0) (hd : d % 4 = 1) :
    WfDvdMonoid (OmegaOrder n d) := wfDvdMonoid_of_discr_neg (discr_neg hn hd0 hd)

/-- In `OmegaOrder n d` ($n \ne 0, d < 0, d \equiv 1 \pmod 4$), $m \ne \pm 1$ is a nonunit. -/
theorem not_isUnit_intCast (hn : n ≠ 0) (hd0 : d < 0) (hd : d % 4 = 1) {m : ℤ}
    (hm1 : m ≠ 1) (hm2 : m ≠ -1) : ¬ IsUnit (m : OmegaOrder n d) := by
  rw [isUnit_iff_norm_eq_one_of_discr_nonpos (discr_neg hn hd0 hd).le, norm_intCast, sq]
  exact fun h ↦ (Int.eq_one_or_neg_one_of_mul_eq_one h).elim hm1 hm2

end OmegaOrder

/-- The unified imaginary quadratic order $\mathbb{Z}[n\xi_d]$ of conductor $n$ associated to a
radicand $d \in \mathbb{Z}$, where $\xi_d = (1 + \sqrt{d})/2$ when $d \equiv 1 \pmod 4$ and
$\xi_d = \sqrt{d}$ when $d \not\equiv 1 \pmod 4$. -/
abbrev ImaginaryOrder (n d : ℤ) : Type :=
  QuadraticAlgebra ℤ (if d % 4 = 1 then n ^ 2 * ((d - 1) / 4) else n ^ 2 * d)
    (if d % 4 = 1 then n else 0)

namespace ImaginaryOrder

variable {n d : ℤ}

private def quadAlgEquivOfEq {a₁ b₁ a₂ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    QuadraticAlgebra ℤ a₁ b₁ ≃ₐ[ℤ] QuadraticAlgebra ℤ a₂ b₂ :=
  { toFun z := ⟨z.re, z.im⟩, invFun w := ⟨w.re, w.im⟩
    left_inv z := by cases z; rfl, right_inv w := by cases w; rfl
    map_mul' z w := by subst ha hb; ext <;> simp [re_mul, im_mul]
    map_add' _ _ := by ext <;> rfl, map_smul' _ _ := by subst ha hb; ext <;> rfl }

private lemma norm_quadAlgEquivOfEq {a₁ b₁ a₂ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (z : QuadraticAlgebra ℤ a₁ b₁) : (quadAlgEquivOfEq ha hb z).norm = z.norm := by subst ha hb; rfl

private def quadRingEquivZsqrtdOfEq {a b d : ℤ} (ha : a = d) (hb : b = 0) :
    QuadraticAlgebra ℤ a b ≃+* ℤ√d :=
  { toFun z := ⟨z.re, z.im⟩, invFun w := ⟨w.re, w.im⟩
    left_inv z := by cases z; rfl, right_inv w := by cases w; rfl
    map_mul' z w := by
      subst ha hb; ext <;> simp [re_mul, im_mul, _root_.Zsqrtd.re_mul, _root_.Zsqrtd.im_mul]
    map_add' _ _ := by ext <;> rfl }

private lemma norm_quadRingEquivZsqrtdOfEq {a b d : ℤ} (ha : a = d) (hb : b = 0)
    (z : QuadraticAlgebra ℤ a b) : (quadRingEquivZsqrtdOfEq ha hb z).norm = z.norm := by
  subst ha hb; simp [quadRingEquivZsqrtdOfEq, norm_def, _root_.Zsqrtd.norm_def]

/-- For $d \equiv 1 \pmod 4$, `ImaginaryOrder n d` is `ℤ`-isomorphic to `OmegaOrder n d`. -/
def equivOmega (n : ℤ) {d : ℤ} (hd : d % 4 = 1) : ImaginaryOrder n d ≃ₐ[ℤ] OmegaOrder n d :=
  quadAlgEquivOfEq (by simp [hd]) (by simp [hd])

/-- Coordinate formula for `ImaginaryOrder.equivOmega`. -/
@[simp, grind =] lemma equivOmega_apply (n : ℤ) {d : ℤ} (hd : d % 4 = 1) (x y : ℤ) :
    equivOmega n hd ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- Coordinate formula for `(ImaginaryOrder.equivOmega n hd).symm`. -/
@[simp, grind =] lemma equivOmega_symm_apply (n : ℤ) {d : ℤ} (hd : d % 4 = 1) (x y : ℤ) :
    (equivOmega n hd).symm ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- `ImaginaryOrder.equivOmega` preserves the real coordinate. -/
@[simp] lemma re_equivOmega (n : ℤ) {d : ℤ} (hd : d % 4 = 1) (z : ImaginaryOrder n d) :
    (equivOmega n hd z).re = z.re := by rfl

/-- `ImaginaryOrder.equivOmega` preserves the imaginary coordinate. -/
@[simp] lemma im_equivOmega (n : ℤ) {d : ℤ} (hd : d % 4 = 1) (z : ImaginaryOrder n d) :
    (equivOmega n hd z).im = z.im := by rfl

/-- `(ImaginaryOrder.equivOmega n hd).symm` preserves the real coordinate. -/
@[simp] lemma re_equivOmega_symm (n : ℤ) {d : ℤ} (hd : d % 4 = 1) (w : OmegaOrder n d) :
    ((equivOmega n hd).symm w).re = w.re := by rfl

/-- `(ImaginaryOrder.equivOmega n hd).symm` preserves the imaginary coordinate. -/
@[simp] lemma im_equivOmega_symm (n : ℤ) {d : ℤ} (hd : d % 4 = 1) (w : OmegaOrder n d) :
    ((equivOmega n hd).symm w).im = w.im := by rfl

/-- `ImaginaryOrder.equivOmega` preserves the quadratic norm. -/
@[simp] lemma norm_equivOmega (n : ℤ) {d : ℤ} (hd : d % 4 = 1) (z : ImaginaryOrder n d) :
    (equivOmega n hd z).norm = z.norm := norm_quadAlgEquivOfEq _ _ z

/-- `(ImaginaryOrder.equivOmega n hd).symm` preserves the quadratic norm. -/
@[simp] lemma norm_equivOmega_symm (n : ℤ) {d : ℤ} (hd : d % 4 = 1) (w : OmegaOrder n d) :
    ((equivOmega n hd).symm w).norm = w.norm := by
  rw [← norm_equivOmega n hd, AlgEquiv.apply_symm_apply]

/-- When $d \equiv 1 \pmod 4$, `ImaginaryOrder 1 d` is $\mathbb{Z}$-algebra isomorphic to
`QuadraticAlgebra ℤ ((d - 1) / 4) 1`. -/
def equivModelOfModFourEqOne {d : ℤ} (hd : d % 4 = 1) :
    ImaginaryOrder 1 d ≃ₐ[ℤ] QuadraticAlgebra ℤ ((d - 1) / 4) 1 :=
  quadAlgEquivOfEq (by simp [hd]) (by simp [hd])

/-- Coordinate formula for `ImaginaryOrder.equivModelOfModFourEqOne`. -/
@[simp, grind =] lemma equivModelOfModFourEqOne_apply {d : ℤ} (hd : d % 4 = 1) (x y : ℤ) :
    equivModelOfModFourEqOne hd ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- Coordinate formula for `(ImaginaryOrder.equivModelOfModFourEqOne hd).symm`. -/
@[simp, grind =] lemma equivModelOfModFourEqOne_symm_apply {d : ℤ} (hd : d % 4 = 1) (x y : ℤ) :
    (equivModelOfModFourEqOne hd).symm ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- `ImaginaryOrder.equivModelOfModFourEqOne` preserves the quadratic norm. -/
@[simp] lemma norm_equivModelOfModFourEqOne {d : ℤ} (hd : d % 4 = 1) (z : ImaginaryOrder 1 d) :
    (equivModelOfModFourEqOne hd z).norm = z.norm := norm_quadAlgEquivOfEq _ _ z

/-- When $d \not\equiv 1 \pmod 4$, `ImaginaryOrder 1 d` is $\mathbb{Z}$-algebra isomorphic to
`QuadraticAlgebra ℤ d 0`. -/
def equivModelOfModFourNeOne {d : ℤ} (hd : d % 4 ≠ 1) :
    ImaginaryOrder 1 d ≃ₐ[ℤ] QuadraticAlgebra ℤ d 0 :=
  quadAlgEquivOfEq (by simp [hd]) (by simp [hd])

/-- Coordinate formula for `ImaginaryOrder.equivModelOfModFourNeOne`. -/
@[simp, grind =] lemma equivModelOfModFourNeOne_apply {d : ℤ} (hd : d % 4 ≠ 1) (x y : ℤ) :
    equivModelOfModFourNeOne hd ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- Coordinate formula for `(ImaginaryOrder.equivModelOfModFourNeOne hd).symm`. -/
@[simp, grind =] lemma equivModelOfModFourNeOne_symm_apply {d : ℤ} (hd : d % 4 ≠ 1) (x y : ℤ) :
    (equivModelOfModFourNeOne hd).symm ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- `ImaginaryOrder.equivModelOfModFourNeOne` preserves the quadratic norm. -/
@[simp] lemma norm_equivModelOfModFourNeOne {d : ℤ} (hd : d % 4 ≠ 1) (z : ImaginaryOrder 1 d) :
    (equivModelOfModFourNeOne hd z).norm = z.norm := norm_quadAlgEquivOfEq _ _ z

/-- When $d \not\equiv 1 \pmod 4$, `ImaginaryOrder n d` is ring-isomorphic to `ℤ√(n ^ 2 * d)`. -/
def equivZsqrtd (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) : ImaginaryOrder n d ≃+* ℤ√(n ^ 2 * d) :=
  quadRingEquivZsqrtdOfEq (by simp [hd]) (by simp [hd])

/-- Coordinate formula for `ImaginaryOrder.equivZsqrtd`. -/
@[simp, grind =] lemma equivZsqrtd_apply (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) (x y : ℤ) :
    equivZsqrtd n hd ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- Coordinate formula for `(ImaginaryOrder.equivZsqrtd n hd).symm`. -/
@[simp, grind =] lemma equivZsqrtd_symm_apply (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) (x y : ℤ) :
    (equivZsqrtd n hd).symm ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- `ImaginaryOrder.equivZsqrtd` preserves the real coordinate. -/
@[simp] lemma re_equivZsqrtd (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) (z : ImaginaryOrder n d) :
    (equivZsqrtd n hd z).re = z.re := by rfl

/-- `ImaginaryOrder.equivZsqrtd` preserves the imaginary coordinate. -/
@[simp] lemma im_equivZsqrtd (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) (z : ImaginaryOrder n d) :
    (equivZsqrtd n hd z).im = z.im := by rfl

/-- `(ImaginaryOrder.equivZsqrtd n hd).symm` preserves the real coordinate. -/
@[simp] lemma re_equivZsqrtd_symm (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) (w : ℤ√(n ^ 2 * d)) :
    ((equivZsqrtd n hd).symm w).re = w.re := by rfl

/-- `(ImaginaryOrder.equivZsqrtd n hd).symm` preserves the imaginary coordinate. -/
@[simp] lemma im_equivZsqrtd_symm (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) (w : ℤ√(n ^ 2 * d)) :
    ((equivZsqrtd n hd).symm w).im = w.im := by rfl

/-- `ImaginaryOrder.equivZsqrtd` preserves the quadratic norm. -/
@[simp] lemma norm_equivZsqrtd (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) (z : ImaginaryOrder n d) :
    (equivZsqrtd n hd z).norm = z.norm := norm_quadRingEquivZsqrtdOfEq _ _ z

/-- `(ImaginaryOrder.equivZsqrtd n hd).symm` preserves the quadratic norm. -/
@[simp] lemma norm_equivZsqrtd_symm (n : ℤ) {d : ℤ} (hd : d % 4 ≠ 1) (w : ℤ√(n ^ 2 * d)) :
    ((equivZsqrtd n hd).symm w).norm = w.norm := by
  rw [← norm_equivZsqrtd n hd, RingEquiv.apply_symm_apply]

/-- When $d \not\equiv 1 \pmod 4$, `ImaginaryOrder 1 d` is canonically ring-isomorphic to `ℤ√d`. -/
def equivMaximalZsqrtd {d : ℤ} (hd : d % 4 ≠ 1) : ImaginaryOrder 1 d ≃+* ℤ√d :=
  quadRingEquivZsqrtdOfEq (by simp [hd]) (by simp [hd])

/-- Coordinate formula for `ImaginaryOrder.equivMaximalZsqrtd`. -/
@[simp, grind =] lemma equivMaximalZsqrtd_apply {d : ℤ} (hd : d % 4 ≠ 1) (x y : ℤ) :
    equivMaximalZsqrtd hd ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- Coordinate formula for `(ImaginaryOrder.equivMaximalZsqrtd hd).symm`. -/
@[simp, grind =] lemma equivMaximalZsqrtd_symm_apply {d : ℤ} (hd : d % 4 ≠ 1) (x y : ℤ) :
    (equivMaximalZsqrtd hd).symm ⟨x, y⟩ = ⟨x, y⟩ := by rfl

/-- `ImaginaryOrder.equivMaximalZsqrtd` preserves the real coordinate. -/
@[simp] lemma re_equivMaximalZsqrtd {d : ℤ} (hd : d % 4 ≠ 1) (z : ImaginaryOrder 1 d) :
    (equivMaximalZsqrtd hd z).re = z.re := by rfl

/-- `ImaginaryOrder.equivMaximalZsqrtd` preserves the imaginary coordinate. -/
@[simp] lemma im_equivMaximalZsqrtd {d : ℤ} (hd : d % 4 ≠ 1) (z : ImaginaryOrder 1 d) :
    (equivMaximalZsqrtd hd z).im = z.im := by rfl

/-- `(ImaginaryOrder.equivMaximalZsqrtd hd).symm` preserves the real coordinate. -/
@[simp] lemma re_equivMaximalZsqrtd_symm {d : ℤ} (hd : d % 4 ≠ 1) (w : ℤ√d) :
    ((equivMaximalZsqrtd hd).symm w).re = w.re := by rfl

/-- `(ImaginaryOrder.equivMaximalZsqrtd hd).symm` preserves the imaginary coordinate. -/
@[simp] lemma im_equivMaximalZsqrtd_symm {d : ℤ} (hd : d % 4 ≠ 1) (w : ℤ√d) :
    ((equivMaximalZsqrtd hd).symm w).im = w.im := by rfl

/-- `ImaginaryOrder.equivMaximalZsqrtd` preserves the quadratic norm. -/
@[simp] lemma norm_equivMaximalZsqrtd {d : ℤ} (hd : d % 4 ≠ 1) (z : ImaginaryOrder 1 d) :
    (equivMaximalZsqrtd hd z).norm = z.norm := norm_quadRingEquivZsqrtdOfEq _ _ z

/-- `(ImaginaryOrder.equivMaximalZsqrtd hd).symm` preserves the quadratic norm. -/
@[simp] lemma norm_equivMaximalZsqrtd_symm {d : ℤ} (hd : d % 4 ≠ 1) (w : ℤ√d) :
    ((equivMaximalZsqrtd hd).symm w).norm = w.norm := by
  rw [← norm_equivMaximalZsqrtd hd, RingEquiv.apply_symm_apply]

/-- Canonical `ℤ`-algebra embedding `ImaginaryOrder n d →ₐ[ℤ] ImaginaryOrder 1 d`. -/
@[expose] def toMaximal (n d : ℤ) : ImaginaryOrder n d →ₐ[ℤ] ImaginaryOrder 1 d :=
  changeGenerator (if d % 4 = 1 then 1 ^ 2 * ((d - 1) / 4) else 1 ^ 2 * d)
    (if d % 4 = 1 then 1 else 0) n 0 (by split_ifs <;> ring) (by split_ifs <;> ring)

/-- Coordinate formula for `ImaginaryOrder.toMaximal`. -/
@[simp, grind =] lemma toMaximal_apply (n d x y : ℤ) : toMaximal n d ⟨x, y⟩ = ⟨x, n * y⟩ := by
  rw [← re_smul_add_im_smul ⟨x, y⟩, map_add, map_smul, map_smul, map_one, toMaximal,
    changeGenerator_omega]
  ext <;> simp [mul_comm]

/-- `ImaginaryOrder.toMaximal` preserves the real coordinate. -/
@[simp] lemma re_toMaximal (n d : ℤ) (z : ImaginaryOrder n d) : (toMaximal n d z).re = z.re := by
  cases z; simp

/-- `ImaginaryOrder.toMaximal` multiplies the imaginary coordinate by $n$. -/
@[simp] lemma im_toMaximal (n d : ℤ) (z : ImaginaryOrder n d) :
    (toMaximal n d z).im = n * z.im := by cases z; simp

/-- `ImaginaryOrder.toMaximal` sends the generator $\omega$ to $\langle 0, n \rangle$. -/
@[simp] lemma toMaximal_omega (n d : ℤ) : toMaximal n d ω = ⟨0, n⟩ := by ext <;> simp

/-- `ImaginaryOrder.toMaximal` preserves the quadratic norm. -/
@[simp] lemma norm_toMaximal (n d : ℤ) (z : ImaginaryOrder n d) :
    (toMaximal n d z).norm = z.norm := by
  simp only [norm_def, re_toMaximal, im_toMaximal]; split_ifs <;> ring

/-- For $n \ne 0$, `ImaginaryOrder.toMaximal n d` is injective. -/
theorem toMaximal_injective {n : ℤ} (d : ℤ) (hn : n ≠ 0) : Function.Injective (toMaximal n d) :=
  changeGenerator_injective _ _ n 0 (by split_ifs <;> ring) (by split_ifs <;> ring)
    (IsRegular.of_ne_zero hn)

/-- For $n \ge 0$, `ImaginaryOrder.toMaximal n d` is surjective if and only if $n = 1$. -/
theorem toMaximal_surjective_iff (d : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    Function.Surjective (toMaximal n d) ↔ n = 1 :=
  surjective_iff_eq_one_of_im_scale hn (toMaximal n d) im im ⟨0, 1⟩ rfl (im_toMaximal n d)
    (by rintro rfl ⟨x, y⟩; exact ⟨⟨x, y⟩, by simp⟩)

/-- When $n \ne 0$ and $d < 0$, `ImaginaryOrder n d` has strictly negative discriminant. -/
theorem discr_neg (hn : n ≠ 0) (hd0 : d < 0) : discr
      (if d % 4 = 1 then n ^ 2 * ((d - 1) / 4) else n ^ 2 * d)
      (if d % 4 = 1 then n else 0) < 0 := by
  by_cases hd : d % 4 = 1
  · simp only [hd, ↓reduceIte]; exact OmegaOrder.discr_neg hn hd0 hd
  · simp only [hd, ↓reduceIte, discr_def]; have := sq_pos_of_ne_zero hn; nlinarith

/-- When $n \ne 0$ and $d < 0$, every element of `ImaginaryOrder n d` has nonnegative norm. -/
theorem norm_nonneg (hn : n ≠ 0) (hd0 : d < 0) (z : ImaginaryOrder n d) : 0 ≤ z.norm :=
  norm_nonneg_of_discr_nonpos (discr_neg hn hd0).le z

/-- When $n \ne 0$ and $d < 0$, $N(z) = 0$ in `ImaginaryOrder n d` iff $z = 0$. -/
theorem norm_eq_zero_iff (hn : n ≠ 0) (hd0 : d < 0) (z : ImaginaryOrder n d) :
    z.norm = 0 ↔ z = 0 := norm_eq_zero_iff_of_discr_neg (discr_neg hn hd0) z

/-- When $n \ne 0$ and $d < 0$, $0 < N(z)$ in `ImaginaryOrder n d` iff $z \ne 0$. -/
theorem norm_pos_iff (hn : n ≠ 0) (hd0 : d < 0) (z : ImaginaryOrder n d) :
    0 < z.norm ↔ z ≠ 0 := norm_pos_iff_of_discr_neg (discr_neg hn hd0) z

/-- When $n \ne 0$ and $d < 0$, $z \in (\mathrm{ImaginaryOrder}\,n\,d)^\times$ iff $N(z) = 1$. -/
theorem isUnit_iff_norm_eq_one (hn : n ≠ 0) (hd0 : d < 0) (z : ImaginaryOrder n d) :
    IsUnit z ↔ z.norm = 1 := isUnit_iff_norm_eq_one_of_discr_nonpos (discr_neg hn hd0).le z

/-- When $n \ne 0$ and $d < 0$, a nonzero $z$ satisfies $1 < N(z)$ iff $z$ is not a unit. -/
theorem one_lt_norm_iff (hn : n ≠ 0) (hd0 : d < 0) {z : ImaginaryOrder n d} (hz : z ≠ 0) :
    1 < z.norm ↔ ¬ IsUnit z := one_lt_norm_iff_of_discr_neg (discr_neg hn hd0) hz

/-- When $n \ne 0$ and $d < 0$, `ImaginaryOrder n d` has no zero divisors. -/
theorem noZeroDivisors (hn : n ≠ 0) (hd0 : d < 0) : NoZeroDivisors (ImaginaryOrder n d) :=
  noZeroDivisors_of_discr_neg (discr_neg hn hd0)

/-- When $n \ne 0$ and $d < 0$, `ImaginaryOrder n d` is an integral domain. -/
theorem isDomain (hn : n ≠ 0) (hd0 : d < 0) : IsDomain (ImaginaryOrder n d) :=
  isDomain_of_discr_neg (discr_neg hn hd0)

/-- When $n \ne 0$ and $d < 0$, `DvdNotUnit x y` into $y \ne 0$ implies $|N(x)| < |N(y)|$. -/
theorem natAbs_norm_lt_of_dvdNotUnit (hn : n ≠ 0) (hd0 : d < 0)
    {x y : ImaginaryOrder n d} (hy : y ≠ 0) (h : DvdNotUnit x y) : x.norm.natAbs < y.norm.natAbs :=
  QuadraticAlgebra.natAbs_norm_lt_of_dvdNotUnit (discr_neg hn hd0) hy h

/-- When $n \ne 0$ and $d < 0$, `ImaginaryOrder n d` is a `WfDvdMonoid`. -/
theorem wfDvdMonoid (hn : n ≠ 0) (hd0 : d < 0) : WfDvdMonoid (ImaginaryOrder n d) :=
  wfDvdMonoid_of_discr_neg (discr_neg hn hd0)

/-- In `ImaginaryOrder n d` ($n \ne 0, d < 0$), any integer $m \ne \pm 1$ casts to a nonunit. -/
theorem not_isUnit_intCast (hn : n ≠ 0) (hd0 : d < 0) {m : ℤ} (hm1 : m ≠ 1) (hm2 : m ≠ -1) :
    ¬ IsUnit (m : ImaginaryOrder n d) := by
  rw [isUnit_iff_norm_eq_one hn hd0, norm_intCast, sq]
  exact fun h ↦ (Int.eq_one_or_neg_one_of_mul_eq_one h).elim hm1 hm2

/-- In `ImaginaryOrder n d` ($n \ne 0, d < 0$), any integer $m$ with $|m| \ge 2$ is a nonunit. -/
theorem not_isUnit_intCast_of_two_le_abs (hn : n ≠ 0) (hd0 : d < 0) {m : ℤ} (hm : 2 ≤ |m|) :
    ¬ IsUnit (m : ImaginaryOrder n d) :=
  not_isUnit_intCast hn hd0 (by rintro rfl; norm_num at hm) (by rintro rfl; norm_num at hm)

/-- In `ImaginaryOrder 1 d` ($d < 0$), any integer $m \ge 2$ is a nonunit. -/
theorem not_isUnit_intCast_of_two_le (hd0 : d < 0) {m : ℤ} (hm : 2 ≤ m) :
    ¬ IsUnit (m : ImaginaryOrder 1 d) :=
  not_isUnit_intCast_of_two_le_abs one_ne_zero hd0 (le_trans hm (le_abs_self m))

/-- For squarefree nonsquare $d \in \mathbb{Z}$, $\mathbb{Q}(\sqrt{d})$ has class number $1$ iff
`ImaginaryOrder 1 d` is a UFD. -/
theorem classNumber_eq_one_iff_uniqueFactorizationMonoid
    {d : ℤ} [Fact (¬ IsSquare d)] (hsf : Squarefree d) :
    NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 ↔
      UniqueFactorizationMonoid (ImaginaryOrder 1 d) := by
  by_cases hd : d % 4 = 1
  · rw [classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_eq_one hsf hd]
    exact ⟨(equivModelOfModFourEqOne hd).symm.toMulEquiv.uniqueFactorizationMonoid,
      (equivModelOfModFourEqOne hd).toMulEquiv.uniqueFactorizationMonoid⟩
  · rw [classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_ne_one hsf hd]
    exact ⟨(equivModelOfModFourNeOne hd).symm.toMulEquiv.uniqueFactorizationMonoid,
      (equivModelOfModFourNeOne hd).toMulEquiv.uniqueFactorizationMonoid⟩

/-- Constant-term parameter $A_d$ presenting $\mathcal{O}_{1,d}$ over $\mathbb{Z}$. -/
@[expose] def paramA (d : ℤ) : ℤ := if d % 4 = 1 then (d - 1) / 4 else d

/-- When $d \equiv 1 \pmod 4$, `paramA d = (d - 1) / 4`. -/
@[simp] lemma paramA_of_mod_four_eq_one (hd : d % 4 = 1) : paramA d = (d - 1) / 4 := by
  simp [paramA, hd]

/-- When $d \not\equiv 1 \pmod 4$, `paramA d = d`. -/
@[simp] lemma paramA_of_mod_four_ne_one (hd : d % 4 ≠ 1) : paramA d = d := by simp [paramA, hd]

/-- Linear-term parameter $B_d \in \{0, 1\}$ presenting $\mathcal{O}_{1,d}$ over $\mathbb{Z}$. -/
@[expose] def paramB (d : ℤ) : ℤ := if d % 4 = 1 then 1 else 0

/-- When $d \equiv 1 \pmod 4$, `paramB d = 1`. -/
@[simp] lemma paramB_of_mod_four_eq_one (hd : d % 4 = 1) : paramB d = 1 := by simp [paramB, hd]

/-- When $d \not\equiv 1 \pmod 4$, `paramB d = 0`. -/
@[simp] lemma paramB_of_mod_four_ne_one (hd : d % 4 ≠ 1) : paramB d = 0 := by simp [paramB, hd]

/-- Absolute field discriminant $|\Delta_d|$ ($-d$ if $d \equiv 1 \pmod 4$, else $-4d$). -/
@[expose] def absDiscr (d : ℤ) : ℤ := if d % 4 = 1 then -d else -4 * d

/-- When $d \equiv 1 \pmod 4$, `absDiscr d = -d`. -/
@[simp] lemma absDiscr_of_mod_four_eq_one (hd : d % 4 = 1) : absDiscr d = -d := by
  simp [absDiscr, hd]

/-- When $d \not\equiv 1 \pmod 4$, `absDiscr d = -4 * d`. -/
@[simp] lemma absDiscr_of_mod_four_ne_one (hd : d % 4 ≠ 1) : absDiscr d = -4 * d := by
  simp [absDiscr, hd]

/-- Generator norm $\mathcal{N}_d(r) = N(r + \xi_d) = r^2 + B_d r - A_d$ in `ImaginaryOrder 1 d`. -/
@[expose] def normGen (d r : ℤ) : ℤ := r ^ 2 + paramB d * r - paramA d

/-- Definitional formula for `PaperLib.QuadraticAlgebra.ImaginaryOrder.normGen`. -/
lemma normGen_def (d r : ℤ) : normGen d r = r ^ 2 + paramB d * r - paramA d := rfl

/-- In `ImaginaryOrder 1 d`, the norm of `⟨r, 1⟩` equals `normGen d r`. -/
@[simp] theorem norm_mk_one_eq_normGen (d r : ℤ) :
    (⟨r, 1⟩ : ImaginaryOrder 1 d).norm = normGen d r := by
  rw [norm_def, normGen_def]
  by_cases hd : d % 4 = 1
  · simp only [hd, ↓reduceIte, paramA_of_mod_four_eq_one hd, paramB_of_mod_four_eq_one hd]; ring
  · simp only [hd, ↓reduceIte, paramA_of_mod_four_ne_one hd, paramB_of_mod_four_ne_one hd]; ring

/-- Product identity `(⟨r, 1⟩ : ImaginaryOrder 1 d) * star ⟨r, 1⟩ = normGen d r`. -/
theorem mk_one_mul_star_mk_one (d r : ℤ) :
    (⟨r, 1⟩ : ImaginaryOrder 1 d) * star (⟨r, 1⟩ : ImaginaryOrder 1 d) =
      (normGen d r : ImaginaryOrder 1 d) := by
  rw [← algebraMap_norm_eq_mul_star, norm_mk_one_eq_normGen]; rfl

/-- In `ImaginaryOrder 1 d`, $\overline{\langle r, 1 \rangle} = -\langle -r - B_d, 1 \rangle$. -/
theorem star_mk_one_eq_neg (d r : ℤ) :
    star (⟨r, 1⟩ : ImaginaryOrder 1 d) = -⟨-r - paramB d, 1⟩ := by
  ext
  · simp only [re_star, re_neg, paramB]; split_ifs <;> ring
  · rfl

/-- Conjugate symmetry `normGen d (-r - paramB d) = normGen d r`. -/
@[simp] theorem normGen_neg_sub_paramB (d r : ℤ) :
    normGen d (-r - paramB d) = normGen d r := by rw [normGen_def, normGen_def]; ring

/-- In `ImaginaryOrder 1 d`, $\langle r, 1 \rangle + \overline{\langle r, 1 \rangle} = 2r + B_d$. -/
theorem mk_one_add_star_mk_one (d r : ℤ) :
    (⟨r, 1⟩ : ImaginaryOrder 1 d) + star (⟨r, 1⟩ : ImaginaryOrder 1 d) =
      ((2 * r + paramB d : ℤ) : ImaginaryOrder 1 d) := by
  rw [← algebraMap_trace_eq_add_star, trace_def]; simp [paramB]

/-- Four times `normGen d r` satisfies $4\,\mathcal{N}_d(r) = (2r + B_d)^2 + |\Delta_d|$. -/
theorem four_mul_normGen_eq (d r : ℤ) : 4 * normGen d r = (2 * r + paramB d) ^ 2 + absDiscr d := by
  rw [normGen_def]; by_cases hd : d % 4 = 1
  · simp only [paramA_of_mod_four_eq_one hd, paramB_of_mod_four_eq_one hd,
      absDiscr_of_mod_four_eq_one hd]
    linarith [Int.mul_ediv_cancel' (by omega : (4 : ℤ) ∣ d - 1)]
  · simp only [paramA_of_mod_four_ne_one hd, paramB_of_mod_four_ne_one hd,
      absDiscr_of_mod_four_ne_one hd]; ring

/-- Every $z \in \mathrm{ImaginaryOrder}\,1\,d$ satisfies
$4 N(z) = (2\mathrm{re}(z) + B_d\,\mathrm{im}(z))^2 + |\Delta_d|\,\mathrm{im}(z)^2$. -/
theorem four_mul_norm_one_eq (d : ℤ) (z : ImaginaryOrder 1 d) :
    4 * z.norm = (2 * z.re + paramB d * z.im) ^ 2 + absDiscr d * z.im ^ 2 := by
  rw [four_mul_norm_eq, trace_def, discr_def]; by_cases hd : d % 4 = 1
  · simp only [hd, ↓reduceIte, paramB_of_mod_four_eq_one hd, absDiscr_of_mod_four_eq_one hd]
    linear_combination -z.im ^ 2 * Int.mul_ediv_cancel' (by omega : (4 : ℤ) ∣ d - 1)
  · simp only [hd, ↓reduceIte, paramB_of_mod_four_ne_one hd, absDiscr_of_mod_four_ne_one hd]; ring

/-- For $d < 0$, `absDiscr d > 0`. -/
theorem absDiscr_pos (hd0 : d < 0) : 0 < absDiscr d := by
  by_cases hd : d % 4 = 1 <;> simp only [absDiscr, hd, ↓reduceIte] <;> omega

/-- For $d < 0$ and any $r \in \mathbb{Z}$, `normGen d r > 0`. -/
theorem normGen_pos (hd0 : d < 0) (r : ℤ) : 0 < normGen d r := by
  linarith [four_mul_normGen_eq d r, sq_nonneg (2 * r + paramB d), absDiscr_pos hd0]

end ImaginaryOrder

end QuadraticAlgebra

end NegativeDiscriminantOrders

section NormBoundsAndInertPrimes

private lemma int_two_le_of_prime_of_pos {p : ℤ} (hp : Prime p) (hp0 : 0 < p) : 2 ≤ p := by
  have := (Int.prime_iff_natAbs_prime.mp hp).two_le; omega

private lemma mul_self_ne_of_prime {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M]
    (x : M) {p : M} (hp : Prime p) : x * x ≠ p := fun h ↦
  have hu : IsUnit x := (hp.irreducible.isUnit_or_isUnit h.symm).elim id id
  hp.not_isUnit (h ▸ hu.mul hu)

private lemma int_eq_prime_of_mul_eq_sq {p x y : ℤ} (hp : Prime p) (hp0 : 0 < p) (hx : 1 < x)
    (hy : 1 < y) (hmul : x * y = p * p) : x = p := by
  have aux {a b : ℤ} (hb : 1 < b) (h : a * b = p * p) : p ∣ a → a = p := by
    rintro ⟨k, rfl⟩
    rcases hp.irreducible.isUnit_or_isUnit (by nlinarith : p = k * b) with hk | hbu
    · rcases Int.isUnit_iff.mp hk with rfl | rfl <;> nlinarith
    · rcases Int.isUnit_iff.mp hbu with rfl | rfl <;> omega
  rcases hp.dvd_or_dvd ⟨p, hmul⟩ with h | h
  · exact aux hy hmul h
  · have := aux hx (mul_comm x y ▸ hmul) h; nlinarith

namespace Zsqrtd

open _root_.Zsqrtd

/-- If $\mathbb{Z}[\sqrt{d}]$ is an integral domain, then $d$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_of_isDomain {d : ℤ} [IsDomain (ℤ√d)] : ¬ IsSquare d := by
  rintro ⟨r, rfl⟩
  have h0 : (⟨r, 1⟩ : ℤ√(r * r)) * ⟨r, -1⟩ = 0 := by ext <;> simp
  rcases mul_eq_zero.mp h0 with h | h <;> (have := congrArg im h; simp at this)

/-- If $d \in \mathbb{Z}$ is not a square, then $\mathbb{Z}[\sqrt{d}]$ is an integral domain. -/
theorem isDomain_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) : IsDomain (ℤ√d) := by
  have : NoZeroDivisors (ℤ√d) := ⟨fun {a b} hab ↦ by
    rcases mul_eq_zero.mp (by rw [← norm_mul, hab, norm_zero] : a.norm * b.norm = 0) with ha | hb
    · exact Or.inl ((norm_eq_zero (fun r hr ↦ hd ⟨r, hr⟩) a).mp ha)
    · exact Or.inr ((norm_eq_zero (fun r hr ↦ hd ⟨r, hr⟩) b).mp hb)⟩
  exact NoZeroDivisors.to_isDomain (ℤ√d)

/-- The ring `ℤ√d` is an integral domain if and only if $d$ is not a square in $\mathbb{Z}$. -/
theorem isDomain_iff_not_isSquare {d : ℤ} : IsDomain (ℤ√d) ↔ ¬ IsSquare d :=
  ⟨fun _ ↦ not_isSquare_of_isDomain, isDomain_of_not_isSquare⟩

/-- For $d < 0$, the quadratic ring $\mathbb{Z}[\sqrt{d}]$ is an integral domain. -/
theorem isDomain_of_lt_zero {d : ℤ} (hd : d < 0) : IsDomain (ℤ√d) :=
  isDomain_of_not_isSquare (fun ⟨_, hr⟩ ↦ by nlinarith)

variable {d p : ℤ}

/-- For $d < 0$, every $z \in \mathbb{Z}[\sqrt{d}]$ with $\mathrm{im}(z) \ne 0$ satisfies
$\mathrm{re}(z)^2 - d \le N(z)$. -/
theorem re_sq_sub_self_le_norm_of_im_ne_zero (hd : d < 0) {z : ℤ√d} (hy : z.im ≠ 0) :
    z.re ^ 2 - d ≤ z.norm := by
  rw [norm_def]
  have hy2 : 1 ≤ z.im * z.im := by linarith [sq_pos_of_ne_zero hy, sq z.im]
  nlinarith [sq z.re]

/-- For $d < 0$ and $z \in \mathbb{Z}[\sqrt{d}]$, $\mathrm{im}(z) \ne 0$ implies $-d \le N(z)$. -/
theorem neg_le_norm_of_im_ne_zero (hd : d < 0) {z : ℤ√d} (hy : z.im ≠ 0) : -d ≤ z.norm := by
  linarith [re_sq_sub_self_le_norm_of_im_ne_zero hd hy, sq_nonneg z.re]

/-- For $d \le -2$, every $z \in \mathbb{Z}[\sqrt{d}]$ with $\mathrm{im}(z) \ne 0$ is a nonunit. -/
theorem not_isUnit_of_im_ne_zero (hd : d ≤ -2) {z : ℤ√d} (hy : z.im ≠ 0) : ¬ IsUnit z := by
  rw [← norm_eq_one_iff' (by omega : d ≤ 0)]
  have := neg_le_norm_of_im_ne_zero (by omega : d < 0) hy; omega

/-- For $d < 0$ and prime $p < -d$ in $\mathbb{Z}$, no $z \in \mathbb{Z}[\sqrt{d}]$ has norm $p$. -/
theorem norm_ne_prime_of_lt_neg (hd : d < 0) (hp : Prime p) (hlt : p < -d) (z : ℤ√d) :
    z.norm ≠ p := by
  intro hz
  by_cases hy : z.im = 0
  · exact mul_self_ne_of_prime z.re hp (by rw [norm_def, hy] at hz; linarith)
  · have := neg_le_norm_of_im_ne_zero hd hy; omega

/-- For $d < 0$ and prime $0 < p < -d$ in $\mathbb{Z}$, $p$ is irreducible in `ℤ√d`. -/
theorem irreducible_intCast_of_prime_of_lt_neg (hd : d < 0) (hp : Prime p) (hp_pos : 0 < p)
    (hlt : p < -d) : Irreducible (p : ℤ√d) := by
  have hp2 := int_two_le_of_prime_of_pos hp hp_pos
  refine ⟨by rw [← norm_eq_one_iff' hd.le, norm_intCast]; nlinarith, fun a b hab ↦ ?_⟩
  by_contra! hnot
  rcases hnot with ⟨ha, hb⟩
  have hmul : a.norm * b.norm = p * p := by rw [← norm_mul, ← hab, norm_intCast]
  have ha0 : a.norm ≠ 0 := fun h ↦ by rw [h, zero_mul] at hmul; nlinarith
  have hb0 : b.norm ≠ 0 := fun h ↦ by rw [h, mul_zero] at hmul; nlinarith
  have ha_gt : 1 < a.norm := by
    have := mt (norm_eq_one_iff' hd.le a).mp ha; have := norm_nonneg hd.le a; omega
  have hb_gt : 1 < b.norm := by
    have := mt (norm_eq_one_iff' hd.le b).mp hb; have := norm_nonneg hd.le b; omega
  exact norm_ne_prime_of_lt_neg hd hp hlt a (int_eq_prime_of_mul_eq_sq hp hp_pos ha_gt hb_gt hmul)

/-- If $d < 0$ and a prime $0 < p < -d$ divides $k^2 - d$, then `ℤ√d` is not a UFD. -/
theorem not_uniqueFactorizationMonoid_of_prime_dvd_sq_sub {d k p : ℤ} (hd0 : d < 0) (hp : Prime p)
    (hp_pos : 0 < p) (hlt : p < -d) (hdvd : p ∣ k ^ 2 - d) : ¬ UniqueFactorizationMonoid (ℤ√d) := by
  intro hufm
  have : IsDomain (ℤ√d) := isDomain_of_lt_zero hd0
  have hprime : Prime (p : ℤ√d) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_intCast_of_prime_of_lt_neg hd0 hp hp_pos hlt)
  have hprod : (p : ℤ√d) ∣ (⟨k, 1⟩ : ℤ√d) * ⟨k, -1⟩ := by
    rw [intCast_dvd]; exact ⟨by simpa [sq, sub_eq_add_neg] using hdvd, by simp⟩
  have hp2 := int_two_le_of_prime_of_pos hp hp_pos
  rcases hprime.dvd_or_dvd hprod with h | h
  · have := Int.le_of_dvd zero_lt_one ((intCast_dvd p ⟨k, 1⟩).mp h).2; omega
  · have := Int.le_of_dvd zero_lt_one (dvd_neg.mp ((intCast_dvd p ⟨k, -1⟩).mp h).2); omega

/-- For $d < 0$ and $z \in \mathbb{Z}[\sqrt{d}]$, $0 < \mathrm{Nm}(z)$ if and only if $z \ne 0$. -/
theorem norm_pos_iff_of_neg {d : ℤ} (hd : d < 0) (z : ℤ√d) : 0 < z.norm ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (norm_nonneg hd.le z), ne_comm, Ne, norm_eq_zero_iff hd]

/-- For $d < 0$ and $z \ne 0$ in `ℤ√d`, $1 < \mathrm{Nm}(z)$ iff $z$ is not a unit. -/
theorem one_lt_norm_iff_of_neg {d : ℤ} (hd : d < 0) {z : ℤ√d} (hz : z ≠ 0) :
    1 < z.norm ↔ ¬ IsUnit z := by
  rw [← norm_eq_one_iff' hd.le]
  have hpos : 0 < z.norm := (norm_pos_iff_of_neg hd z).mpr hz; omega

/-- For $d < 0$, `DvdNotUnit a b` with $b \ne 0$ strictly decreases $|\mathrm{Nm}(\cdot)|$. -/
theorem natAbs_norm_lt_of_dvdNotUnit_of_neg {d : ℤ} (hd : d < 0) {a b : ℤ√d} (hb : b ≠ 0)
    (h : DvdNotUnit a b) : a.norm.natAbs < b.norm.natAbs := by
  rcases h with ⟨ha0, c, hc_not_unit, rfl⟩; have hc0 : c ≠ 0 := fun h0 ↦ hb (by rw [h0, mul_zero])
  have ha_pos : 0 < a.norm := (norm_pos_iff_of_neg hd a).mpr ha0
  have hc_gt : 1 < c.norm := (one_lt_norm_iff_of_neg hd hc0).mpr hc_not_unit
  have hlt : a.norm < (a * c).norm := by rw [norm_mul]; nlinarith
  zify; rwa [abs_of_nonneg ha_pos.le, abs_of_nonneg (norm_nonneg hd.le (a * c))]

/-- For $d < 0$, the quadratic ring $\mathbb{Z}[\sqrt{d}]$ has well-founded strict divisibility. -/
theorem wfDvdMonoid_of_neg {d : ℤ} (hd : d < 0) : WfDvdMonoid (ℤ√d) :=
  wfDvdMonoid_of_norm_lt (fun z ↦ z.norm.natAbs) (natAbs_norm_lt_of_dvdNotUnit_of_neg hd)

/-- For every integer $d < -2$, $\mathbb{Z}[\sqrt{d}]$ is not a UFD. -/
theorem not_uniqueFactorizationMonoid_of_lt_neg_two {d : ℤ} (hd2 : d < -2) :
    ¬ UniqueFactorizationMonoid (ℤ√d) := by
  rcases Int.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact not_uniqueFactorizationMonoid_of_prime_dvd_sq_sub (k := 0) (p := 2)
      (by omega) Int.prime_two (by omega) (by omega) ⟨-m, by omega⟩
  · exact not_uniqueFactorizationMonoid_of_prime_dvd_sq_sub (k := 1) (p := 2)
      (by omega) Int.prime_two (by omega) (by omega) ⟨-m, by omega⟩

end Zsqrtd

namespace QuadraticAlgebra

open _root_.QuadraticAlgebra

namespace OmegaOrder

variable {d : ℤ}

/-- In `OmegaOrder 1 d` ($d < 0, d \equiv 1 \pmod 4$), `z.im ≠ 0` gives $1 - d \le 4 N(z)$. -/
theorem one_sub_le_four_mul_norm_of_im_ne_zero (hd0 : d < 0) (hd : d % 4 = 1)
    {z : OmegaOrder 1 d} (hy : z.im ≠ 0) : 1 - d ≤ 4 * z.norm := by
  rw [four_mul_norm hd]
  rcases Int.even_or_odd z.im with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : 1 ≤ k ^ 2 := by have := sq_pos_of_ne_zero (by omega : k ≠ 0); omega
    have hy4 : 4 ≤ z.im ^ 2 := by rw [hk]; nlinarith
    nlinarith [sq_nonneg (2 * z.re + 1 * z.im)]
  · have hre1 : 1 ≤ (2 * z.re + 1 * z.im) ^ 2 := by
      have := sq_pos_of_ne_zero (by omega : 2 * z.re + 1 * z.im ≠ 0); omega
    have hy1 : 1 ≤ z.im ^ 2 := by have := sq_pos_of_ne_zero hy; omega
    nlinarith

/-- In `OmegaOrder 1 d` ($d < 0, d \equiv 1 \pmod 4$), `z.im ≠ 0` gives $(1 - d) / 4 \le N(z)$. -/
theorem ediv_four_le_norm_of_im_ne_zero (hd0 : d < 0) (hd : d % 4 = 1)
    {z : OmegaOrder 1 d} (hy : z.im ≠ 0) : (1 - d) / 4 ≤ z.norm := by
  have := one_sub_le_four_mul_norm_of_im_ne_zero hd0 hd hy; omega

end OmegaOrder

namespace ImaginaryOrder

variable {d p : ℤ}

/-- When $d \equiv 1 \pmod 4$, $4 N(z) = (2\mathrm{re}(z) + \mathrm{im}(z))^2 - d\,\mathrm{im}(z)^2$
in `ImaginaryOrder 1 d`. -/
theorem four_mul_norm_maximal_of_mod_four_eq_one (hd : d % 4 = 1) (z : ImaginaryOrder 1 d) :
    4 * z.norm = (2 * z.re + z.im) ^ 2 - d * z.im ^ 2 := by
  rw [← norm_equivOmega 1 hd, OmegaOrder.four_mul_norm hd]; simp

/-- In `ImaginaryOrder 1 d` ($d < 0, d \equiv 1 \pmod 4$), `z.im ≠ 0` gives $1 - d \le 4 N(z)$. -/
theorem one_sub_le_four_mul_norm_of_im_ne_zero (hd0 : d < 0) (hd : d % 4 = 1)
    {z : ImaginaryOrder 1 d} (hy : z.im ≠ 0) : 1 - d ≤ 4 * z.norm := by
  rw [← norm_equivOmega 1 hd]
  exact OmegaOrder.one_sub_le_four_mul_norm_of_im_ne_zero hd0 hd (by simpa using hy)

/-- In `ImaginaryOrder 1 d` ($d < 0, d \equiv 1 \pmod 4$), `z.im ≠ 0` gives $(1-d)/4 \le N(z)$. -/
theorem ediv_four_le_norm_of_im_ne_zero (hd0 : d < 0) (hd : d % 4 = 1)
    {z : ImaginaryOrder 1 d} (hy : z.im ≠ 0) : (1 - d) / 4 ≤ z.norm := by
  have := one_sub_le_four_mul_norm_of_im_ne_zero hd0 hd hy; omega

/-- In `ImaginaryOrder 1 d` ($d \le -7, d \equiv 1 \pmod 4$), any $z$ with `z.im ≠ 0` is nonunit. -/
theorem not_isUnit_of_im_ne_zero_of_mod_four_eq_one (hd7 : d ≤ -7) (hd : d % 4 = 1)
    {z : ImaginaryOrder 1 d} (hy : z.im ≠ 0) : ¬ IsUnit z := by
  rw [isUnit_iff_norm_eq_one one_ne_zero (by omega : d < 0)]
  have := ediv_four_le_norm_of_im_ne_zero (by omega : d < 0) hd hy; omega

/-- In `ImaginaryOrder 1 d` ($d < 0, d \equiv 1 \pmod 4$), no $z$ has prime norm $p < (1-d)/4$. -/
theorem norm_ne_prime_of_lt (hd0 : d < 0) (hd : d % 4 = 1) (hp : Prime p)
    (hlt : p < (1 - d) / 4) (z : ImaginaryOrder 1 d) : z.norm ≠ p := by
  intro hz
  by_cases hy : z.im = 0
  · exact mul_self_ne_of_prime z.re hp (by rw [norm_def, hy] at hz; linarith)
  · have := ediv_four_le_norm_of_im_ne_zero hd0 hd hy; omega

/-- If $d < 0$, $d \equiv 1 \pmod 4$, and $0 < p < (1-d)/4$ is prime, `(p : ImaginaryOrder 1 d)`
is irreducible. -/
theorem irreducible_intCast_of_prime_of_lt (hd0 : d < 0) (hd : d % 4 = 1) (hp : Prime p)
    (hp_pos : 0 < p) (hlt : p < (1 - d) / 4) : Irreducible (p : ImaginaryOrder 1 d) := by
  have hp2 := int_two_le_of_prime_of_pos hp hp_pos
  have := noZeroDivisors one_ne_zero hd0
  have hnorm_p : (p : ImaginaryOrder 1 d).norm = p ^ 2 := norm_intCast p
  refine ⟨by rw [isUnit_iff_norm_eq_one one_ne_zero hd0, hnorm_p]; nlinarith, fun a b hab ↦ ?_⟩
  by_contra! hnot
  rcases hnot with ⟨ha, hb⟩
  have hp0 : (p : ImaginaryOrder 1 d) ≠ 0 := Int.cast_ne_zero.mpr hp_pos.ne'
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp0)
  have hmul : a.norm * b.norm = p * p := by rw [← map_mul, ← hab, hnorm_p, sq]
  exact norm_ne_prime_of_lt hd0 hd hp hlt a (int_eq_prime_of_mul_eq_sq hp hp_pos
    ((one_lt_norm_iff one_ne_zero hd0 ha0).mpr ha)
    ((one_lt_norm_iff one_ne_zero hd0 hb0).mpr hb) hmul)

/-- In `ImaginaryOrder 1 d` ($d < 0, d \not\equiv 1 \pmod 4$), no $z$ has prime norm $p < -d$. -/
theorem norm_ne_prime_of_lt_neg (hd0 : d < 0) (hd : d % 4 ≠ 1) (hp : Prime p)
    (hlt : p < -d) (z : ImaginaryOrder 1 d) : z.norm ≠ p := by
  rw [← norm_equivMaximalZsqrtd hd z]
  exact Zsqrtd.norm_ne_prime_of_lt_neg hd0 hp hlt (equivMaximalZsqrtd hd z)

/-- In `ImaginaryOrder 1 d` ($d < 0, d \not\equiv 1 \pmod 4$), prime $0 < p < -d$ is irreducible. -/
theorem irreducible_intCast_of_prime_of_lt_neg (hd0 : d < 0) (hd : d % 4 ≠ 1) (hp : Prime p)
    (hp_pos : 0 < p) (hlt : p < -d) : Irreducible (p : ImaginaryOrder 1 d) := by
  rw [← MulEquiv.irreducible_iff (equivMaximalZsqrtd hd), map_intCast]
  exact Zsqrtd.irreducible_intCast_of_prime_of_lt_neg hd0 hp hp_pos hlt

end ImaginaryOrder

end QuadraticAlgebra

end NormBoundsAndInertPrimes

end PaperLib
