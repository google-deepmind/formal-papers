module

public import PaperLib.NumberTheory.Kloosterman.Defs

import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod

/-!
# Carlitz's Kloosterman Polynomial Character and Exact Degree-Sum Collapse

This module defines the multiplicative submonoid $\mathcal{M}^\times(R) \subseteq R[X]$ of monic
polynomials with nonzero constant term, Carlitz's multiplicative polynomial character
$\Lambda : \mathcal{M}^\times(F) \to S$ (extended by $0$ outside $\mathcal{M}^\times(F)$ and
packaged as a `MonoidHom`), and the degree-$m$ polynomial character sums
$S_m = \sum_{f \in \mathcal{M}^\times(F),\, \deg f = m} \Lambda(f)$ over a finite field $F$,
establishing their exact collapse $S_0 = 1$, $S_1 = K(\psi; a, b)$, $S_2 = |F|$, and $S_m = 0$
for all $m \ge 3$, together with concrete `[Nontrivial]` witnesses over `ZMod 5`.

## Main declarations

- `Polynomial.monicNonzeroConstSubmonoid`, `Polynomial.mem_monicNonzeroConstSubmonoid_iff`,
  `Polynomial.X_sub_C_mem_monicNonzeroConstSubmonoid_iff`,
  `Polynomial.exists_zmod_five_monicNonzeroConstSubmonoid_witness`: submonoid
  $\mathcal{M}^\times(R)$ and membership API.
- `Polynomial.carlitzKloostermanChar`, `Polynomial.carlitzKloostermanChar_def`,
  `Polynomial.carlitzKloostermanChar_mul`, `Polynomial.carlitzKloostermanCharHom`: Carlitz's
  multiplicative Kloosterman polynomial character $\Lambda$.
- `Polynomial.monicNonzeroConstDegreeFinset`, `Polynomial.carlitzDegreeSum`,
  `Polynomial.carlitzDegreeSum_zero`, `Polynomial.carlitzDegreeSum_one`,
  `Polynomial.carlitzDegreeSum_two`, `Polynomial.carlitzDegreeSum_of_three_le`,
  `Polynomial.exists_zmod_five_carlitzDegreeSum_witness`: exact degree-sum collapse and witnesses.
-/

public section

open Finset

namespace Polynomial

/-! ### Monic nonzero-constant polynomials, Carlitz's character, and degree sums -/

section Submonoid

/-- Multiplicative submonoid $\mathcal{M}^\times(R) \subseteq R[X]$ of monic polynomials with
nonzero constant term over a nontrivial semiring without zero divisors. -/
def monicNonzeroConstSubmonoid (R : Type*) [Semiring R] [NoZeroDivisors R] [Nontrivial R] :
    Submonoid R[X] where
  carrier := {f : R[X] | f.Monic ∧ f.coeff 0 ≠ 0}
  one_mem' := ⟨monic_one, by simp⟩
  mul_mem' := fun hf hg ↦ ⟨hf.1.mul hg.1, by simp [mul_coeff_zero, hf.2, hg.2]⟩

variable {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R]

/-- Membership criterion for `Polynomial.monicNonzeroConstSubmonoid R`: a polynomial lies in
$\mathcal{M}^\times(R)$ if and only if it is monic and has nonzero constant coefficient. -/
@[simp, grind =]
theorem mem_monicNonzeroConstSubmonoid_iff {f : R[X]} :
    f ∈ monicNonzeroConstSubmonoid R ↔ f.Monic ∧ f.coeff 0 ≠ 0 := Iff.rfl

/-- `X` does not lie in `Polynomial.monicNonzeroConstSubmonoid R`. -/
theorem X_notMem_monicNonzeroConstSubmonoid :
    (X : R[X]) ∉ monicNonzeroConstSubmonoid R := by simp

/-- `0` does not lie in `Polynomial.monicNonzeroConstSubmonoid R`. -/
theorem zero_notMem_monicNonzeroConstSubmonoid :
    (0 : R[X]) ∉ monicNonzeroConstSubmonoid R := by simp

end Submonoid

section SubmonoidRing

variable {R : Type*} [Ring R] [NoZeroDivisors R] [Nontrivial R]

/-- A linear monic polynomial `X - C u` lies in `Polynomial.monicNonzeroConstSubmonoid R` if
and only if `u ≠ 0` over a nontrivial ring without zero divisors. -/
theorem X_sub_C_mem_monicNonzeroConstSubmonoid_iff {u : R} :
    X - C u ∈ monicNonzeroConstSubmonoid R ↔ u ≠ 0 := by simp [monic_X_sub_C]

/-- Concrete `[Nontrivial]` positive (`1`, `X - C 1`) and negative (`X`, `C 0`) witnesses for
`Polynomial.monicNonzeroConstSubmonoid` over `ZMod 5`. -/
theorem exists_zmod_five_monicNonzeroConstSubmonoid_witness :
    ∃ _ : Fact (Nat.Prime 5),
      Nontrivial (ZMod 5) ∧
        (1 : (ZMod 5)[X]) ∈ monicNonzeroConstSubmonoid (ZMod 5) ∧
        (X - C (1 : ZMod 5) : (ZMod 5)[X]) ∈ monicNonzeroConstSubmonoid (ZMod 5) ∧
        (X : (ZMod 5)[X]) ∉ monicNonzeroConstSubmonoid (ZMod 5) ∧
        (C (0 : ZMod 5) : (ZMod 5)[X]) ∉ monicNonzeroConstSubmonoid (ZMod 5) := by
  let hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨hp, inferInstance, Submonoid.one_mem _, ?_, X_notMem_monicNonzeroConstSubmonoid, ?_⟩
  · exact X_sub_C_mem_monicNonzeroConstSubmonoid_iff.mpr one_ne_zero
  · rw [C_0]; exact zero_notMem_monicNonzeroConstSubmonoid

end SubmonoidRing

section CarlitzChar

variable {F S : Type*} [Field F] [CommSemiring S]

/-- Carlitz's Kloosterman polynomial character $\Lambda : F[X] \to S$ on $\mathcal{M}^\times(F)$,
mapping $1$ to $1$, monic $f(T) = T^m + c_1 T^{m-1} + \dots + c_{m-1} T + c_m$ ($m \ge 1$,
$c_m \neq 0$) to $\psi(-a c_1 - b c_{m-1} c_m^{-1})$, and polynomials outside
$\mathcal{M}^\times(F)$ to the clean guard value $0$. -/
noncomputable def carlitzKloostermanChar (ψ : AddChar F S) (a b : F) (f : F[X]) : S := by
  classical
  exact if f.Monic ∧ f.coeff 0 ≠ 0 then
    if f.natDegree = 0 then 1
    else ψ (-a * f.coeff (f.natDegree - 1) - b * f.coeff 1 * (f.coeff 0)⁻¹)
  else 0

/-- Defining conditional evaluation of `Polynomial.carlitzKloostermanChar`. -/
theorem carlitzKloostermanChar_def [DecidableEq F] (ψ : AddChar F S) (a b : F) (f : F[X]) :
    carlitzKloostermanChar ψ a b f =
      if f.Monic ∧ f.coeff 0 ≠ 0 then
        if f.natDegree = 0 then 1
        else ψ (-a * f.coeff (f.natDegree - 1) - b * f.coeff 1 * (f.coeff 0)⁻¹)
      else 0 := by rw [carlitzKloostermanChar]; congr 1

/-- Formula for `Polynomial.carlitzKloostermanChar` on positive-degree polynomials in
`Polynomial.monicNonzeroConstSubmonoid F`. -/
theorem carlitzKloostermanChar_of_mem (ψ : AddChar F S) (a b : F) {f : F[X]}
    (hf : f ∈ monicNonzeroConstSubmonoid F) (hdeg : 1 ≤ f.natDegree) :
    carlitzKloostermanChar ψ a b f =
      ψ (-a * f.coeff (f.natDegree - 1) - b * f.coeff 1 * (f.coeff 0)⁻¹) := by
  classical
  rw [carlitzKloostermanChar_def, ite_eq_left (mem_monicNonzeroConstSubmonoid_iff.mp hf),
    ite_eq_right (Nat.ne_of_gt hdeg)]

/-- Guard value $0$ of `Polynomial.carlitzKloostermanChar` outside
`Polynomial.monicNonzeroConstSubmonoid F`. -/
theorem carlitzKloostermanChar_of_notMem (ψ : AddChar F S) (a b : F) {f : F[X]}
    (hf : f ∉ monicNonzeroConstSubmonoid F) : carlitzKloostermanChar ψ a b f = 0 := by
  classical
  rw [carlitzKloostermanChar_def, ite_eq_right (mt mem_monicNonzeroConstSubmonoid_iff.mpr hf)]

/-- Normalization $\Lambda(1) = 1$ for `Polynomial.carlitzKloostermanChar`. -/
@[simp, grind =]
theorem carlitzKloostermanChar_one (ψ : AddChar F S) (a b : F) :
    carlitzKloostermanChar ψ a b 1 = 1 := by
  classical
  rw [carlitzKloostermanChar_def, ite_eq_left ⟨monic_one, by simp⟩, ite_eq_left natDegree_one]

/-- Guard value $\Lambda(0) = 0$ for `Polynomial.carlitzKloostermanChar`. -/
@[simp, grind =]
theorem carlitzKloostermanChar_zero (ψ : AddChar F S) (a b : F) :
    carlitzKloostermanChar ψ a b 0 = 0 :=
  carlitzKloostermanChar_of_notMem ψ a b zero_notMem_monicNonzeroConstSubmonoid

/-- Guard value $\Lambda(X) = 0$ for `Polynomial.carlitzKloostermanChar`. -/
@[simp, grind =]
theorem carlitzKloostermanChar_X (ψ : AddChar F S) (a b : F) :
    carlitzKloostermanChar ψ a b X = 0 :=
  carlitzKloostermanChar_of_notMem ψ a b X_notMem_monicNonzeroConstSubmonoid

/-- Linear evaluation $\Lambda(X - u) = \psi(a u + b u^{-1})$ of
`Polynomial.carlitzKloostermanChar` for nonzero $u \in F$. -/
@[simp, grind =]
theorem carlitzKloostermanChar_X_sub_C (ψ : AddChar F S) (a b : F) {u : F} (hu : u ≠ 0) :
    carlitzKloostermanChar ψ a b (X - C u) = ψ (a * u + b * u⁻¹) := by
  rw [carlitzKloostermanChar_of_mem ψ a b (X_sub_C_mem_monicNonzeroConstSubmonoid_iff.mpr hu)
    (by rw [natDegree_X_sub_C]), natDegree_X_sub_C, Nat.sub_self]
  have h0 : (X - C u).coeff 0 = -u := by simp
  have h1 : (X - C u).coeff 1 = 1 := by simp [coeff_X]
  rw [h0, h1]; congr 1; field_simp [hu]; ring

private lemma coeff_natDegree_sub_one_mul_of_monic {R : Type*} [CommRing R] {g h : R[X]}
    (hg : g.Monic) (hh : h.Monic) (hr : 1 ≤ g.natDegree) (hs : 1 ≤ h.natDegree) :
    (g * h).coeff (g.natDegree + h.natDegree - 1) =
      g.coeff (g.natDegree - 1) + h.coeff (h.natDegree - 1) := by
  rw [coeff_mul]
  let r := g.natDegree; let s := h.natDegree
  have hzero : ∀ ij ∈ Finset.antidiagonal (r + s - 1),
      ij ≠ (r, s - 1) ∧ ij ≠ (r - 1, s) → g.coeff ij.1 * h.coeff ij.2 = 0 := by
    intro ⟨i, j⟩ hij ⟨h1, h2⟩; rw [Finset.mem_antidiagonal] at hij
    by_cases hgt1 : r < i
    · rw [coeff_eq_zero_of_natDegree_lt hgt1, zero_mul]
    · by_cases hgt2 : s < j
      · rw [coeff_eq_zero_of_natDegree_lt hgt2, mul_zero]
      · simp only [ne_eq, Prod.mk.injEq] at h1 h2; omega
  rw [Finset.sum_eq_add (r, s - 1) (r - 1, s) (by intro h; injection h; omega) hzero
    (fun h ↦ (h (Finset.mem_antidiagonal.mpr (by omega))).elim)
    (fun h ↦ (h (Finset.mem_antidiagonal.mpr (by omega))).elim),
    show g.coeff r = 1 from hg.coeff_natDegree, show h.coeff s = 1 from hh.coeff_natDegree,
    one_mul, mul_one, add_comm]

/-- **Multiplicativity of Carlitz's Kloosterman polynomial character**: for any
$g, h \in \mathcal{M}^\times(F)$, $\Lambda(g h) = \Lambda(g)\,\Lambda(h)$. -/
theorem carlitzKloostermanChar_mul (ψ : AddChar F S) (a b : F) {g h : F[X]}
    (hg : g ∈ monicNonzeroConstSubmonoid F) (hh : h ∈ monicNonzeroConstSubmonoid F) :
    carlitzKloostermanChar ψ a b (g * h) =
      carlitzKloostermanChar ψ a b g * carlitzKloostermanChar ψ a b h := by
  rcases Nat.eq_zero_or_pos g.natDegree with hg0 | hgpos
  · obtain rfl := eq_one_of_monic_natDegree_zero (mem_monicNonzeroConstSubmonoid_iff.mp hg).1 hg0
    rw [one_mul, carlitzKloostermanChar_one, one_mul]
  · rcases Nat.eq_zero_or_pos h.natDegree with hh0 | hhpos
    · obtain rfl := eq_one_of_monic_natDegree_zero (mem_monicNonzeroConstSubmonoid_iff.mp hh).1 hh0
      rw [mul_one, carlitzKloostermanChar_one, mul_one]
    · have hg' := mem_monicNonzeroConstSubmonoid_iff.mp hg
      have hh' := mem_monicNonzeroConstSubmonoid_iff.mp hh
      rw [carlitzKloostermanChar_of_mem ψ a b (Submonoid.mul_mem _ hg hh)
          (by rw [hg'.1.natDegree_mul hh'.1]; omega),
        carlitzKloostermanChar_of_mem ψ a b hg hgpos,
        carlitzKloostermanChar_of_mem ψ a b hh hhpos, ← ψ.map_add_eq_mul]
      congr 1
      have h1 : (g * h).coeff 1 = g.coeff 0 * h.coeff 1 + g.coeff 1 * h.coeff 0 := by
        rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
          Finset.sum_pair (by decide)]
      rw [hg'.1.natDegree_mul hh'.1,
        coeff_natDegree_sub_one_mul_of_monic hg'.1 hh'.1 hgpos hhpos, mul_coeff_zero, h1]
      have hg0_ne : g.coeff 0 ≠ 0 := hg'.2; have hh0_ne : h.coeff 0 ≠ 0 := hh'.2
      field_simp [hg0_ne, hh0_ne]; ring

/-- Carlitz's Kloosterman polynomial character packaged as a `MonoidHom`
$\mathcal{M}^\times(F) \to^* S$. -/
noncomputable def carlitzKloostermanCharHom (ψ : AddChar F S) (a b : F) :
    monicNonzeroConstSubmonoid F →* S where
  toFun f := carlitzKloostermanChar ψ a b f
  map_one' := carlitzKloostermanChar_one ψ a b
  map_mul' f g := carlitzKloostermanChar_mul ψ a b f.property g.property

/-- Underlying evaluation of `Polynomial.carlitzKloostermanCharHom` via
`Polynomial.carlitzKloostermanChar`. -/
@[simp, grind =]
theorem carlitzKloostermanCharHom_apply (ψ : AddChar F S) (a b : F)
    (f : monicNonzeroConstSubmonoid F) :
    carlitzKloostermanCharHom ψ a b f = carlitzKloostermanChar ψ a b f := by
  rw [carlitzKloostermanCharHom]; rfl

/-- Defining function coercion of `Polynomial.carlitzKloostermanCharHom`. -/
theorem carlitzKloostermanCharHom_def (ψ : AddChar F S) (a b : F) :
    (carlitzKloostermanCharHom ψ a b : monicNonzeroConstSubmonoid F → S) =
      fun f : monicNonzeroConstSubmonoid F ↦ carlitzKloostermanChar ψ a b (f : F[X]) := by
  ext f; exact carlitzKloostermanCharHom_apply ψ a b f

end CarlitzChar

section DegreeSum

/-- Finite set of all monic polynomials of degree `m` over a finite field `F` with nonzero
constant coefficient. -/
noncomputable def monicNonzeroConstDegreeFinset (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Finset F[X] := by
  classical
  exact ((Finset.univ : Finset (Fin m → F)).image TauCeti.Polynomial.monicOfCoeff).filter
    fun f ↦ f.coeff 0 ≠ 0

variable {F : Type*} [Field F] [Fintype F]

private lemma monicNonzeroConstDegreeFinset_def [DecidableEq F] (m : ℕ) :
    monicNonzeroConstDegreeFinset F m =
      ((Finset.univ : Finset (Fin m → F)).image TauCeti.Polynomial.monicOfCoeff).filter
        fun f ↦ f.coeff 0 ≠ 0 := by
  rw [monicNonzeroConstDegreeFinset]; congr 1; ext f
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Membership criterion for `Polynomial.monicNonzeroConstDegreeFinset F m`: $f$ belongs if and
only if it lies in `Polynomial.monicNonzeroConstSubmonoid F` and has `natDegree` equal to `m`. -/
@[simp, grind =]
theorem mem_monicNonzeroConstDegreeFinset_iff {m : ℕ} {f : F[X]} :
    f ∈ monicNonzeroConstDegreeFinset F m ↔
      f ∈ monicNonzeroConstSubmonoid F ∧ f.natDegree = m := by
  classical
  rw [monicNonzeroConstDegreeFinset_def]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    mem_monicNonzeroConstSubmonoid_iff]
  refine ⟨fun ⟨⟨c, hc⟩, hc0⟩ ↦ ⟨⟨hc ▸ TauCeti.Polynomial.monic_monicOfCoeff c, hc0⟩,
      hc ▸ TauCeti.Polynomial.natDegree_monicOfCoeff c⟩,
    fun ⟨⟨hmon, hc0⟩, hdeg⟩ ↦ ⟨⟨fun i : Fin m ↦ f.coeff (i : ℕ),
      TauCeti.Polynomial.monicOfCoeff_coeff hmon hdeg⟩, hc0⟩⟩

/-- The degree-$0$ slice `Polynomial.monicNonzeroConstDegreeFinset F 0` is `{1}`. -/
@[simp, grind =]
theorem monicNonzeroConstDegreeFinset_zero : monicNonzeroConstDegreeFinset F 0 = {1} := by
  ext f; simp only [mem_monicNonzeroConstDegreeFinset_iff, mem_monicNonzeroConstSubmonoid_iff,
    Finset.mem_singleton]
  exact ⟨fun ⟨⟨hmon, _⟩, hdeg⟩ ↦ eq_one_of_monic_natDegree_zero hmon hdeg,
    fun h ↦ h ▸ ⟨⟨monic_one, by simp⟩, natDegree_one⟩⟩

/-- Carlitz's degree-$m$ Kloosterman polynomial character sum
$S_m = \sum_{f \in \mathcal{M}^\times(F),\, \deg f = m} \Lambda(f)$ over a finite field $F$. -/
noncomputable def carlitzDegreeSum {S : Type*} [CommSemiring S]
    (ψ : AddChar F S) (a b : F) (m : ℕ) : S :=
  ∑ f ∈ monicNonzeroConstDegreeFinset F m, carlitzKloostermanChar ψ a b f

/-- Defining sum expansion of `Polynomial.carlitzDegreeSum`. -/
theorem carlitzDegreeSum_def {S : Type*} [CommSemiring S]
    (ψ : AddChar F S) (a b : F) (m : ℕ) :
    carlitzDegreeSum ψ a b m =
      ∑ f ∈ monicNonzeroConstDegreeFinset F m, carlitzKloostermanChar ψ a b f := by
  rw [carlitzDegreeSum]

/-- Degree-$0$ polynomial character sum identity $S_0 = 1$ over any finite field `F` and
commutative semiring `S`. -/
@[simp, grind =]
theorem carlitzDegreeSum_zero {S : Type*} [CommSemiring S] (ψ : AddChar F S) (a b : F) :
    carlitzDegreeSum ψ a b 0 = 1 := by simp [carlitzDegreeSum_def]

/-- Degree-$1$ polynomial character sum identity $S_1 = K(\psi; a, b)$ over any finite field `F`
and commutative semiring `S`. -/
@[simp, grind =]
theorem carlitzDegreeSum_one [Fintype Fˣ] {S : Type*} [CommSemiring S]
    (ψ : AddChar F S) (a b : F) :
    carlitzDegreeSum ψ a b 1 = AddChar.kloostermanSum ψ a b := by
  rw [carlitzDegreeSum_def, AddChar.kloostermanSum_def]
  refine Finset.sum_bij (fun f hf ↦ Units.mk0 (-f.coeff 0)
      (neg_ne_zero.mpr (mem_monicNonzeroConstDegreeFinset_iff.mp hf).1.2))
    (fun _ _ ↦ Finset.mem_univ _) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) (fun u _ ↦ ?_) (fun f hf ↦ ?_)
  · have hf₁' := mem_monicNonzeroConstDegreeFinset_iff.mp hf₁
    have hf₂' := mem_monicNonzeroConstDegreeFinset_iff.mp hf₂
    have hc : f₁.coeff 0 = f₂.coeff 0 := by
      have hv := congrArg (fun u : Fˣ ↦ -(u : F)) heq; simpa using hv
    rw [hf₁'.1.1.eq_X_add_C hf₁'.2, hf₂'.1.1.eq_X_add_C hf₂'.2, hc]
  · exact ⟨X - C (u : F), mem_monicNonzeroConstDegreeFinset_iff.mpr
      ⟨X_sub_C_mem_monicNonzeroConstSubmonoid_iff.mpr u.ne_zero, natDegree_X_sub_C _⟩,
      Units.ext (by simp)⟩
  · have hf' := mem_monicNonzeroConstDegreeFinset_iff.mp hf
    have hX : f = X - C (-f.coeff 0) := by
      rw [C_neg, sub_neg_eq_add]; exact hf'.1.1.eq_X_add_C hf'.2
    conv_lhs => rw [hX]
    rw [carlitzKloostermanChar_X_sub_C ψ a b (neg_ne_zero.mpr hf'.1.2)]; rfl

private lemma sum_monicNonzeroConstDegreeFinset {S : Type*} [CommSemiring S] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (g : F[X] → S) :
    ∑ f ∈ monicNonzeroConstDegreeFinset F m, g f =
      ∑ c ∈ (Finset.univ : Finset (Fin m → F)).filter (fun c ↦ c ⟨0, hm⟩ ≠ 0),
        g (TauCeti.Polynomial.monicOfCoeff c) :=
  (Finset.sum_bij (fun c _ ↦ TauCeti.Polynomial.monicOfCoeff c)
    (fun c hc ↦ mem_monicNonzeroConstDegreeFinset_iff.mpr ⟨⟨TauCeti.Polynomial.monic_monicOfCoeff _,
      by simpa [TauCeti.Polynomial.coeff_monicOfCoeff c ⟨0, hm⟩] using
        (Finset.mem_filter.mp hc).2⟩, TauCeti.Polynomial.natDegree_monicOfCoeff _⟩)
    (fun _ _ _ _ heq ↦ (TauCeti.Polynomial.monicOfCoeff_inj _ _).mp heq)
    (fun f hf ↦ ⟨fun i ↦ f.coeff (i : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_monicNonzeroConstDegreeFinset_iff.mp hf).1.2⟩,
      TauCeti.Polynomial.monicOfCoeff_coeff (mem_monicNonzeroConstDegreeFinset_iff.mp hf).1.1
        (mem_monicNonzeroConstDegreeFinset_iff.mp hf).2⟩)
    fun _ _ ↦ rfl).symm

/-- Exact collapse $S_2 = |F|$ of the degree-$2$ polynomial character sum for nontrivial
$\psi \neq 1$ valued in an integral domain and $a, b \in F^\times$. -/
theorem carlitzDegreeSum_two {S : Type*} [CommRing S] [IsDomain S]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    carlitzDegreeSum ψ a b 2 = (Fintype.card F : S) := by
  classical
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  rw [carlitzDegreeSum_def, sum_monicNonzeroConstDegreeFinset (by decide : 1 ≤ 2)]
  let g2 : F × Fˣ → (Fin 2 → F) := fun p i ↦ if (i : ℕ) = 0 then (p.2 : F) else p.1
  have hsum : ∑ c ∈ (Finset.univ : Finset (Fin 2 → F)).filter (fun c ↦ c ⟨0, by decide⟩ ≠ 0),
      carlitzKloostermanChar ψ a b (TauCeti.Polynomial.monicOfCoeff c) =
      ∑ p : F × Fˣ, carlitzKloostermanChar ψ a b (TauCeti.Polynomial.monicOfCoeff (g2 p)) :=
    (Finset.sum_bij (fun p _ ↦ g2 p)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.ne_zero⟩)
      (fun p₁ _ p₂ _ heq ↦ Prod.ext (by simpa [g2] using congrFun heq ⟨1, by decide⟩)
        (Units.ext (by simpa [g2] using congrFun heq ⟨0, by decide⟩)))
      (fun c hc ↦ ⟨(c ⟨1, by decide⟩, Units.mk0 (c ⟨0, by decide⟩) (Finset.mem_filter.mp hc).2),
        Finset.mem_univ _, _root_.funext fun i : Fin 2 ↦ by fin_cases i <;> rfl⟩)
      fun _ _ ↦ rfl).symm
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  let c₀ : Fˣ := -(Units.mk0 b hb * (Units.mk0 a ha)⁻¹)
  have heval (c₁ : F) (c₂ : Fˣ) :
      carlitzKloostermanChar ψ a b (TauCeti.Polynomial.monicOfCoeff (g2 (c₁, c₂))) =
        ψ ((-(a + b * (c₂ : F)⁻¹)) * c₁) := by
    have h0 : (TauCeti.Polynomial.monicOfCoeff (g2 (c₁, c₂))).coeff 0 = (c₂ : F) :=
      TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨0, by decide⟩
    have h1 : (TauCeti.Polynomial.monicOfCoeff (g2 (c₁, c₂))).coeff 1 = c₁ :=
      TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨1, by decide⟩
    have hmem : TauCeti.Polynomial.monicOfCoeff (g2 (c₁, c₂)) ∈ monicNonzeroConstSubmonoid F :=
      mem_monicNonzeroConstSubmonoid_iff.mpr
        ⟨TauCeti.Polynomial.monic_monicOfCoeff _, h0 ▸ c₂.ne_zero⟩
    rw [carlitzKloostermanChar_of_mem ψ a b hmem (by simp),
      TauCeti.Polynomial.natDegree_monicOfCoeff, show 2 - 1 = 1 from rfl, h0, h1]
    congr 1; ring
  simp_rw [heval]
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  rw [Finset.sum_eq_single c₀ _ fun h ↦ (h (Finset.mem_univ c₀)).elim]
  · have hc₀ : -(a + b * (c₀ : F)⁻¹) = 0 := by
      have : (c₀ : F) = -(b * a⁻¹) := rfl; rw [this]; field_simp [ha, hb]; ring
    simp [hc₀]
  · intro c₂ _ hne
    have hne0 : -(a + b * (c₂ : F)⁻¹) ≠ 0 := by
      intro h0; apply hne; apply Units.ext
      have h' : a + b * (c₂ : F)⁻¹ = 0 := neg_eq_zero.mp h0
      have h'' : a * (c₂ : F) + b = 0 := by
        have hm := congrArg (· * (c₂ : F)) h'
        simpa [add_mul, mul_assoc, inv_mul_cancel₀ c₂.ne_zero] using hm
      have hm := congrArg (· * a⁻¹) h''
      simp only [zero_mul, add_mul] at hm
      rw [mul_right_comm a (c₂ : F) a⁻¹, mul_inv_cancel₀ ha, one_mul] at hm
      change (c₂ : F) = -(b * a⁻¹)
      exact eq_neg_of_add_eq_zero_left hm
    simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one (hprim hne0)

/-- Vanishing $S_m = 0$ of the degree-$m$ polynomial character sums for all $m \ge 3$ when
$\psi \neq 1$ is valued in an integral domain and $a \neq 0$. -/
theorem carlitzDegreeSum_of_three_le {S : Type*} [CommRing S] [IsDomain S]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) (b : F) {m : ℕ} (hm : 3 ≤ m) :
    carlitzDegreeSum ψ a b m = 0 := by
  classical
  rw [carlitzDegreeSum_def, sum_monicNonzeroConstDegreeFinset (by omega : 1 ≤ m)]
  let T : Finset (Fin (m - 1) → F) := Finset.univ.filter fun c₀ ↦ c₀ ⟨0, by omega⟩ ≠ 0
  let comb : (Fin (m - 1) → F) × F → (Fin m → F) :=
    fun p i ↦ if h : (i : ℕ) < m - 1 then p.1 ⟨i, h⟩ else p.2
  have hsum : ∑ c ∈ (Finset.univ : Finset (Fin m → F)).filter (fun c ↦ c ⟨0, by omega⟩ ≠ 0),
      carlitzKloostermanChar ψ a b (TauCeti.Polynomial.monicOfCoeff c) =
      ∑ p ∈ T ×ˢ (Finset.univ : Finset F),
        carlitzKloostermanChar ψ a b (TauCeti.Polynomial.monicOfCoeff (comb p)) :=
    (Finset.sum_bij (fun p _ ↦ comb p)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [comb, show (0 : ℕ) < m - 1 by omega] using
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩)
      (fun p₁ _ p₂ _ heq ↦ Prod.ext
        (_root_.funext fun i : Fin (m - 1) ↦ by
          simpa [comb, i.isLt] using congrFun heq ⟨i.val, by omega⟩)
        (by simpa [comb] using congrFun heq ⟨m - 1, by omega⟩))
      (fun c hc ↦ ⟨(fun i : Fin (m - 1) ↦ c ⟨i.val, by omega⟩, c ⟨m - 1, by omega⟩),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _⟩,
        _root_.funext fun i : Fin m ↦ by
          dsimp only [comb]; split_ifs with hi
          · rfl
          · exact congrArg c (Fin.ext (by dsimp; have := i.isLt; omega))⟩)
      fun _ _ ↦ rfl).symm
  rw [hsum, Finset.sum_product]
  refine Finset.sum_eq_zero fun c₀ hc₀ ↦ ?_
  have hc₀_ne : c₀ ⟨0, by omega⟩ ≠ 0 := (Finset.mem_filter.mp hc₀).2
  have heval (c₁ : F) :
      carlitzKloostermanChar ψ a b (TauCeti.Polynomial.monicOfCoeff (comb (c₀, c₁))) =
        ψ (-b * c₀ ⟨1, by omega⟩ * (c₀ ⟨0, by omega⟩)⁻¹) * ψ (-a * c₁) := by
    have h0 : (TauCeti.Polynomial.monicOfCoeff (comb (c₀, c₁))).coeff 0 = c₀ ⟨0, by omega⟩ := by
      simpa [comb, show (0 : ℕ) < m - 1 by omega] using
        TauCeti.Polynomial.coeff_monicOfCoeff (comb (c₀, c₁)) ⟨0, by omega⟩
    have h1 : (TauCeti.Polynomial.monicOfCoeff (comb (c₀, c₁))).coeff 1 = c₀ ⟨1, by omega⟩ := by
      simpa [comb, show (1 : ℕ) < m - 1 by omega] using
        TauCeti.Polynomial.coeff_monicOfCoeff (comb (c₀, c₁)) ⟨1, by omega⟩
    have hlast : (TauCeti.Polynomial.monicOfCoeff (comb (c₀, c₁))).coeff (m - 1) = c₁ := by
      simpa [comb] using TauCeti.Polynomial.coeff_monicOfCoeff (comb (c₀, c₁)) ⟨m - 1, by omega⟩
    have hmem : TauCeti.Polynomial.monicOfCoeff (comb (c₀, c₁)) ∈ monicNonzeroConstSubmonoid F :=
      mem_monicNonzeroConstSubmonoid_iff.mpr
        ⟨TauCeti.Polynomial.monic_monicOfCoeff _, h0 ▸ hc₀_ne⟩
    rw [carlitzKloostermanChar_of_mem ψ a b hmem (by simp; omega),
      TauCeti.Polynomial.natDegree_monicOfCoeff, hlast, h0, h1, ← ψ.map_add_eq_mul]
    congr 1; ring
  simp_rw [heval, ← Finset.mul_sum]
  have h0 : ∑ c₁ : F, ψ (-a * c₁) = 0 := by
    simpa [AddChar.mulShift_apply] using
      AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) (neg_ne_zero.mpr ha))
  rw [h0, mul_zero]

/-- Concrete `[Nontrivial]` witness over `ZMod 5` exhibiting the degree-sum collapse
$S_0 = 1$, $S_1 = K(\psi_5; 1, 1)$, $S_2 = 5$, and $S_3 = 0$. -/
theorem exists_zmod_five_carlitzDegreeSum_witness :
    ∃ _ : Fact (Nat.Prime 5),
      Nontrivial (ZMod 5) ∧
        carlitzDegreeSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) 1 0 = 1 ∧
        carlitzDegreeSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) 1 1 =
          AddChar.kloostermanSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) 1 ∧
        carlitzDegreeSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) 1 2 = 5 ∧
        carlitzDegreeSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) 1 3 = 0 := by
  let hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hψ : (ZMod.stdAddChar (N := 5) : AddChar (ZMod 5) ℂ) ≠ 1 := fun h ↦ by
    have h1 := ZMod.isPrimitive_stdAddChar 5 one_ne_zero
    rw [h, AddChar.mulShift_one] at h1; exact h1 rfl
  refine ⟨hp, inferInstance, carlitzDegreeSum_zero _ _ _, carlitzDegreeSum_one _ _ _, ?_, ?_⟩
  · simpa [ZMod.card] using carlitzDegreeSum_two hψ (one_ne_zero : (1 : ZMod 5) ≠ 0) one_ne_zero
  · exact carlitzDegreeSum_of_three_le hψ (one_ne_zero : (1 : ZMod 5) ≠ 0) 1 (by omega)

end DegreeSum

end Polynomial

end
