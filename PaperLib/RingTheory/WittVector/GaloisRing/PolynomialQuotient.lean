module

public import PaperLib.RingTheory.WittVector.ArtinSchreierWitt
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.WittVector.Frobenius
import TauCeti.RingTheory.WittVector.Units

/-!
# Polynomial-Quotient Realization of Galois Rings

This module develops basic irreducible and basic primitive polynomials over `ZMod (p ^ n)`,
Hensel lifting of simple roots in truncated Witt rings `TruncatedWittVector p n k`, existence of
monic basic primitive lifts dividing `X ^ (p ^ s - 1) - 1`, polynomial-quotient ring
isomorphisms `AdjoinRoot h ≃+* TruncatedWittVector p n (GaloisField p s)` (and
`(ZMod (p ^ n))[X] ⧸ Ideal.span {h} ≃+* TruncatedWittVector p n (GaloisField p s)`), the
`(ZMod (p ^ n))`-power basis expansion, and the Teichmüller, multiplicative-order (`p ^ s - 1`),
and Frobenius (`σ ξ = ξ ^ p`) properties of the adjoined root.

## Main declarations

* `PaperLib.Polynomial.IsBasicIrreducible`, `PaperLib.Polynomial.isBasicIrreducible_def`,
  `PaperLib.Polynomial.isBasicIrreducible_iff`,
  `PaperLib.Polynomial.IsBasicIrreducible.map_castHom`:
  monic polynomials over `ZMod (p ^ n)` (`1 ≤ n`) whose modulo-`p` reduction is irreducible.
* `PaperLib.Polynomial.IsBasicPrimitive`, `PaperLib.Polynomial.isBasicPrimitive_def`,
  `PaperLib.Polynomial.isBasicPrimitive_iff`,
  `PaperLib.Polynomial.isBasicPrimitive_iff_orderOf_aeval`,
  `PaperLib.Polynomial.isBasicPrimitive_iff_orderOf_root`,
  `PaperLib.Polynomial.IsBasicPrimitive.map_castHom`:
  basic irreducible polynomials of degree `s ≥ 1` whose modulo-`p` reduction is primitive.
* `PaperLib.TruncatedWittVector.eq_of_eval_eq_zero_of_coeff_zero_eq`,
  `PaperLib.TruncatedWittVector.exists_root_of_simple_residue_root`,
  `PaperLib.TruncatedWittVector.existsUnique_root_of_simple_residue_root`:
  Hensel existence and uniqueness for simple-root lifts in `TruncatedWittVector p n k`.
* `PaperLib.TruncatedWittVector.exists_root_of_isBasicIrreducible`,
  `PaperLib.TruncatedWittVector.lift_bijective_of_root`,
  `PaperLib.TruncatedWittVector.adjoinRootRingEquivOfRoot`,
  `PaperLib.TruncatedWittVector.adjoinRootRingEquivTruncatedWittVector`,
  `PaperLib.TruncatedWittVector.quotientSpanRingEquivTruncatedWittVector`,
  `PaperLib.TruncatedWittVector.existsUnique_sum_primeWittHom_mul_pow`:
  root existence in `TruncatedWittVector p n (GaloisField p s)`, polynomial-quotient ring
  isomorphisms, and unique `(ZMod (p ^ n))`-power basis representations.
* `PaperLib.TruncatedWittVector.isUnit_adjoinRoot_root_image`,
  `PaperLib.TruncatedWittVector.orderOf_unit_adjoinRoot_root_image`,
  `PaperLib.TruncatedWittVector.adjoinRoot_root_image_eq_teichmuller`,
  `PaperLib.TruncatedWittVector.frobeniusEquiv_adjoinRoot_root_image`,
  `PaperLib.TruncatedWittVector.frobeniusEquiv_sum_primeWittHom_mul_pow`:
  unit, exact order `p ^ s - 1`, Teichmüller, and Frobenius properties of the adjoined root when
  `h ∣ X ^ (p ^ s - 1) - 1`.
* `PaperLib.Polynomial.exists_isBasicPrimitive_dvd_X_pow_sub_one`,
  `PaperLib.Polynomial.exists_isBasicIrreducible`:
  existence of monic basic primitive polynomials of degree `s ≥ 1` dividing `X ^ (p ^ s - 1) - 1`.

## References

* Deng-Ming Xu, Chen Meng, Gang Wang, Fang-Wei Fu, *The Jacobi sums over Galois rings of
  arbitrary characters and their applications in constructing asymptotically optimal codebooks*,
  arXiv:2105.14177 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Basic Irreducible and Basic Primitive Polynomials over `ZMod (p ^ n)` -/

namespace Polynomial

open _root_.Polynomial

section BasicDefinitions

/-- A polynomial `h` over `ZMod (p ^ n)` is **basic irreducible** if `1 ≤ n`, `h` is monic, and
its reduction modulo `p` in `(ZMod p)[X]` is irreducible. -/
def IsBasicIrreducible (p n : ℕ) (h : Polynomial (ZMod (p ^ n))) : Prop :=
  ∃ hn : 1 ≤ n, h.Monic ∧
    Irreducible (h.map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)))

/-- Definitional unfolding of `PaperLib.Polynomial.IsBasicIrreducible`. -/
theorem isBasicIrreducible_def (p n : ℕ) (h : Polynomial (ZMod (p ^ n))) :
    IsBasicIrreducible p n h =
      ∃ hn : 1 ≤ n, h.Monic ∧
        Irreducible (h.map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p))) := by
  rfl

/-- Characterization of `PaperLib.Polynomial.IsBasicIrreducible p n h` when `1 ≤ n` is given. -/
theorem isBasicIrreducible_iff {p n : ℕ} (hn : 1 ≤ n) (h : Polynomial (ZMod (p ^ n))) :
    IsBasicIrreducible p n h ↔
      h.Monic ∧ Irreducible (h.map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p))) :=
  ⟨fun ⟨_, hm, hi⟩ ↦ ⟨hm, hi⟩, fun ⟨hm, hi⟩ ↦ ⟨hn, hm, hi⟩⟩

/-- Every basic irreducible polynomial over `ZMod (p ^ n)` satisfies `1 ≤ n`. -/
theorem IsBasicIrreducible.one_le {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicIrreducible p n h) : 1 ≤ n :=
  hh.1

/-- Every basic irreducible polynomial is monic. -/
theorem IsBasicIrreducible.monic {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicIrreducible p n h) : h.Monic :=
  hh.2.1

/-- The modulo-`p` reduction of a basic irreducible polynomial is irreducible in `(ZMod p)[X]`. -/
theorem IsBasicIrreducible.irreducible_map {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicIrreducible p n h)
    (hdvd : p ∣ p ^ n := dvd_pow_self p (Nat.ne_of_gt hh.one_le)) :
    Irreducible (h.map (ZMod.castHom hdvd (ZMod p))) :=
  hh.2.2

/-- Constructor for `PaperLib.Polynomial.IsBasicIrreducible` from monicity and modulo-`p`
irreducibility. -/
theorem IsBasicIrreducible.of_monic_irreducible {p n : ℕ} (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hm : h.Monic)
    (hi : Irreducible (h.map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)))) :
    IsBasicIrreducible p n h :=
  ⟨hn, hm, hi⟩

/-- A polynomial `h` over `ZMod (p ^ n)` is **basic primitive** if it is basic irreducible of
degree `s ≥ 1` and its reduction `h_bar` modulo `p` is primitive over `ZMod p`, meaning `h_bar`
divides `X ^ (p ^ s - 1) - 1` and does not divide `X ^ d - 1` for any `1 ≤ d < p ^ s - 1`. -/
def IsBasicPrimitive (p n : ℕ) (h : Polynomial (ZMod (p ^ n))) : Prop :=
  ∃ hn : 1 ≤ n,
    let π := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
    h.Monic ∧ 1 ≤ h.natDegree ∧ Irreducible (h.map π) ∧
      (h.map π ∣ X ^ (p ^ h.natDegree - 1) - 1) ∧
      ∀ d : ℕ, 1 ≤ d → d < p ^ h.natDegree - 1 → ¬ (h.map π ∣ X ^ d - 1)

/-- Definitional unfolding of `PaperLib.Polynomial.IsBasicPrimitive`. -/
theorem isBasicPrimitive_def (p n : ℕ) (h : Polynomial (ZMod (p ^ n))) :
    IsBasicPrimitive p n h =
      ∃ hn : 1 ≤ n,
        let π := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
        h.Monic ∧ 1 ≤ h.natDegree ∧ Irreducible (h.map π) ∧
          (h.map π ∣ X ^ (p ^ h.natDegree - 1) - 1) ∧
          ∀ d : ℕ, 1 ≤ d → d < p ^ h.natDegree - 1 → ¬ (h.map π ∣ X ^ d - 1) := by
  rfl

/-- Characterization of `PaperLib.Polynomial.IsBasicPrimitive p n h` when `1 ≤ n` is given. -/
theorem isBasicPrimitive_iff {p n : ℕ} (hn : 1 ≤ n) (h : Polynomial (ZMod (p ^ n))) :
    IsBasicPrimitive p n h ↔
      let π := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
      h.Monic ∧ 1 ≤ h.natDegree ∧ Irreducible (h.map π) ∧
        (h.map π ∣ X ^ (p ^ h.natDegree - 1) - 1) ∧
        ∀ d : ℕ, 1 ≤ d → d < p ^ h.natDegree - 1 → ¬ (h.map π ∣ X ^ d - 1) :=
  ⟨fun ⟨_, hrest⟩ ↦ hrest, fun hrest ↦ ⟨hn, hrest⟩⟩

/-- Every basic primitive polynomial is basic irreducible. -/
theorem IsBasicPrimitive.isBasicIrreducible {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicPrimitive p n h) : IsBasicIrreducible p n h :=
  let ⟨hn, hm, _, hi, _, _⟩ := hh
  ⟨hn, hm, hi⟩

/-- Every basic primitive polynomial over `ZMod (p ^ n)` satisfies `1 ≤ n`. -/
theorem IsBasicPrimitive.one_le {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicPrimitive p n h) : 1 ≤ n :=
  hh.1

/-- Every basic primitive polynomial is monic. -/
theorem IsBasicPrimitive.monic {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicPrimitive p n h) : h.Monic :=
  hh.2.1

/-- Every basic primitive polynomial has degree at least `1`. -/
theorem IsBasicPrimitive.one_le_natDegree {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicPrimitive p n h) : 1 ≤ h.natDegree :=
  hh.2.2.1

/-- The modulo-`p` reduction of a basic primitive polynomial is irreducible in `(ZMod p)[X]`. -/
theorem IsBasicPrimitive.irreducible_map {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicPrimitive p n h)
    (hdvd : p ∣ p ^ n := dvd_pow_self p (Nat.ne_of_gt hh.one_le)) :
    Irreducible (h.map (ZMod.castHom hdvd (ZMod p))) :=
  hh.2.2.2.1

/-- The modulo-`p` reduction of a basic primitive polynomial of degree `s` divides
`X ^ (p ^ s - 1) - 1`. -/
theorem IsBasicPrimitive.dvd_X_pow_sub_one_map {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicPrimitive p n h)
    (hdvd : p ∣ p ^ n := dvd_pow_self p (Nat.ne_of_gt hh.one_le)) :
    h.map (ZMod.castHom hdvd (ZMod p)) ∣ X ^ (p ^ h.natDegree - 1) - 1 :=
  hh.2.2.2.2.1

/-- The modulo-`p` reduction of a basic primitive polynomial of degree `s` does not divide
`X ^ d - 1` for any `1 ≤ d < p ^ s - 1`. -/
theorem IsBasicPrimitive.not_dvd_X_pow_sub_one_map {p n : ℕ} {h : Polynomial (ZMod (p ^ n))}
    (hh : IsBasicPrimitive p n h)
    (hdvd : p ∣ p ^ n := dvd_pow_self p (Nat.ne_of_gt hh.one_le))
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < p ^ h.natDegree - 1) :
    ¬ (h.map (ZMod.castHom hdvd (ZMod p)) ∣ X ^ d - 1) :=
  hh.2.2.2.2.2 d hd1 hd2

private theorem zmod_castHom_comp {a b c : ℕ} [NeZero c] (hab : a ∣ b) (hbc : b ∣ c) :
    (ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hbc (ZMod b)) =
      ZMod.castHom (dvd_trans hab hbc) (ZMod a) := by
  ext x
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
  simp

/-- Reduction modulo `p ^ m` (`1 ≤ m ≤ n`) preserves `PaperLib.Polynomial.IsBasicIrreducible`. -/
theorem IsBasicIrreducible.map_castHom {p n m : ℕ} [Fact p.Prime] (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : IsBasicIrreducible p n h) :
    IsBasicIrreducible p m (h.map (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  refine ⟨hm1, hh.monic.map _, ?_⟩
  rw [Polynomial.map_map, zmod_castHom_comp]
  exact hh.irreducible_map

/-- Reduction modulo `p ^ m` (`1 ≤ m ≤ n`) preserves `PaperLib.Polynomial.IsBasicPrimitive`. -/
theorem IsBasicPrimitive.map_castHom {p n m : ℕ} [Fact p.Prime] (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : IsBasicPrimitive p n h) :
    IsBasicPrimitive p m (h.map (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have : Nontrivial (ZMod (p ^ m)) :=
    ZMod.nontrivial_iff.mpr (Nat.ne_of_gt (Nat.one_lt_pow (Nat.ne_of_gt hm1)
      (Fact.out : p.Prime).one_lt))
  have hdeg : (h.map (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))).natDegree = h.natDegree :=
    hh.monic.natDegree_map _
  refine ⟨hm1, hh.monic.map _, ?_, ?_, ?_, ?_⟩
  · rw [hdeg]; exact hh.one_le_natDegree
  · rw [Polynomial.map_map, zmod_castHom_comp]; exact hh.irreducible_map
  · rw [hdeg, Polynomial.map_map, zmod_castHom_comp]; exact hh.dvd_X_pow_sub_one_map
  · intro d hd1 hd2
    rw [hdeg] at hd2
    rw [Polynomial.map_map, zmod_castHom_comp]
    exact hh.not_dvd_X_pow_sub_one_map _ hd1 hd2

/-- Over any field `K` extending `ZMod p`, a basic irreducible polynomial `h` of degree `s ≥ 1`
is basic primitive if and only if any root `α : K` of its modulo-`p` reduction is nonzero and has
multiplicative order `p ^ s - 1` in `Kˣ`. -/
theorem isBasicPrimitive_iff_orderOf_aeval {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : IsBasicIrreducible p n h) (hs : 1 ≤ h.natDegree)
    {K : Type*} [Field K] [Algebra (ZMod p) K] (α : K)
    (hα : aeval α (h.map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p))) = 0) :
    IsBasicPrimitive p n h ↔
      ∃ hα0 : α ≠ 0, orderOf (Units.mk0 α hα0) = p ^ h.natDegree - 1 := by
  set π := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
  set hbar := h.map π
  have hbar_monic : hbar.Monic := hh.monic.map π
  have hbar_irred : Irreducible hbar := hh.irreducible_map
  have hmin : minpoly (ZMod p) α = hbar :=
    (minpoly.eq_of_irreducible_of_monic hbar_irred hα hbar_monic).symm
  have hdvd_iff : ∀ d : ℕ, hbar ∣ X ^ d - 1 ↔ α ^ d = 1 := fun d ↦ by
    rw [← hmin, minpoly.dvd_iff, map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
  have hps_pos : 0 < p ^ h.natDegree - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.ne_of_gt hs) hp.out.one_lt)
  constructor
  · intro hprim
    have hpow : α ^ (p ^ h.natDegree - 1) = 1 :=
      (hdvd_iff (p ^ h.natDegree - 1)).mp hprim.dvd_X_pow_sub_one_map
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt hps_pos)] at hpow
      exact zero_ne_one hpow
    refine ⟨hα0, (orderOf_eq_iff hps_pos).mpr ⟨?_, fun d hd_lt hd_pos ↦ ?_⟩⟩
    · ext; simpa using hpow
    · intro hpow_d
      have hαd : α ^ d = 1 := by simpa [Units.ext_iff] using hpow_d
      exact hprim.not_dvd_X_pow_sub_one_map _ hd_pos hd_lt ((hdvd_iff d).mpr hαd)
  · rintro ⟨hα0, hord⟩
    refine (isBasicPrimitive_iff hn h).mpr ⟨hh.monic, hs, hbar_irred, ?_, fun d hd1 hd2 hdvd ↦ ?_⟩
    · refine (hdvd_iff (p ^ h.natDegree - 1)).mpr ?_
      have hu : (Units.mk0 α hα0) ^ (p ^ h.natDegree - 1) = 1 := by
        rw [← hord]; exact pow_orderOf_eq_one _
      simpa [Units.ext_iff] using hu
    · have hu : (Units.mk0 α hα0) ^ d = 1 := by
        ext; simpa using (hdvd_iff d).mp hdvd
      have hdvd_ord : p ^ h.natDegree - 1 ∣ d := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one hu
      exact Nat.not_le_of_lt hd2 (Nat.le_of_dvd hd1 hdvd_ord)

/-- Specialization of `PaperLib.Polynomial.isBasicPrimitive_iff_orderOf_aeval` to
`GaloisField p s` where `s = h.natDegree`. -/
theorem isBasicPrimitive_iff_orderOf_root {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : IsBasicIrreducible p n h) (hs : 1 ≤ h.natDegree)
    (α : GaloisField p h.natDegree)
    (hα : aeval α (h.map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p))) = 0) :
    IsBasicPrimitive p n h ↔
      ∃ hα0 : α ≠ 0, orderOf (Units.mk0 α hα0) = p ^ h.natDegree - 1 :=
  isBasicPrimitive_iff_orderOf_aeval hn hh hs α hα

end BasicDefinitions

end Polynomial

/-! ### 2. Hensel Lifting of Simple Roots in `TruncatedWittVector p n k` -/

namespace TruncatedWittVector

open _root_.TruncatedWittVector

section HenselLifting

variable {p n : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p]

omit [CharP k p] in
private theorem coeff_zero_truncate_of_le {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hm : m₁ ≤ m₂)
    (x : TruncatedWittVector p m₂ k) :
    (truncate hm x).coeff 0 = x.coeff 0 := by
  change (truncate hm x).coeff ⟨0, NeZero.pos m₁⟩ = x.coeff ⟨0, NeZero.pos m₂⟩
  rw [coeff_truncate]
  rfl

omit [CharP k p] in
private lemma eval_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Polynomial R) (x : R) :
    (g.map f).eval (f x) = f (g.eval x) := by
  rw [Polynomial.eval_map]
  change g.eval₂ f (f x) = f (g.eval₂ (RingHom.id R) x)
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

omit [CharP k p] in
private theorem coeff_zero_eval_map_truncate {m : ℕ} [NeZero m] [NeZero n] (hm : m ≤ n)
    (g : Polynomial (TruncatedWittVector p n k)) (x : TruncatedWittVector p n k) :
    ((g.map (truncate hm)).eval (truncate hm x)).coeff 0 = (g.eval x).coeff 0 := by
  rw [eval_map_ringHom, coeff_zero_truncate_of_le hm]

/-- **Hensel uniqueness for simple roots in `TruncatedWittVector p n k`**: if `x` and `y` are both
roots of `g : Polynomial (TruncatedWittVector p n k)` with `x.coeff 0 = y.coeff 0` and
`(g.derivative.eval x).coeff 0 ≠ 0`, then `x = y`. -/
theorem eq_of_eval_eq_zero_of_coeff_zero_eq [NeZero n]
    (g : Polynomial (TruncatedWittVector p n k)) {x y : TruncatedWittVector p n k}
    (hx : g.eval x = 0) (hy : g.eval y = 0) (h0 : x.coeff 0 = y.coeff 0)
    (hderiv : (g.derivative.eval x).coeff 0 ≠ 0) :
    x = y := by
  have htrunc : ∀ m : ℕ, (hm : m ≤ n) → truncate hm x = truncate hm y := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Subsingleton.elim _ _
    | succ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · ext i
        rw [Fin.eq_zero i, coeff_truncate, coeff_truncate]
        exact h0
      · have hm1 : 1 ≤ m := hm_pos
        have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
        let x' := truncate hm x
        let y' := truncate hm y
        let δ := y' - x'
        have hδ_ker : δ ∈ RingHom.ker (truncate (p := p) (R := k) (Nat.le_add_right m 1)) := by
          rw [RingHom.mem_ker, map_sub, truncate_truncate, truncate_truncate,
            ih (Nat.le_of_succ_le hm), sub_self]
        have hsq_bot :
            RingHom.ker (truncate (p := p) (R := k) (Nat.le_add_right m 1)) ^ 2 = ⊥ :=
          ker_truncate_sq_eq_bot_of_le (p := p) (n := m) (k := 1) (R := k) hm1
        have hδ_sq : δ ^ 2 = 0 := by
          rw [← Ideal.mem_bot, ← hsq_bot]
          exact Ideal.pow_mem_pow hδ_ker 2
        let g' := g.map (truncate hm)
        have hx' : g'.eval x' = 0 := by
          dsimp only [g', x']
          rw [eval_map_ringHom, hx, map_zero]
        have hy' : g'.eval y' = 0 := by
          dsimp only [g', y']
          rw [eval_map_ringHom, hy, map_zero]
        have hy_add : y' = x' + δ := (add_sub_cancel x' y').symm
        have htaylor := Polynomial.eval_add_of_sq_eq_zero g' x' δ hδ_sq
        rw [← hy_add, hy', hx', zero_add] at htaylor
        have hderiv_unit : IsUnit (g'.derivative.eval x') := by
          rw [isUnit_iff_isUnit_coeff_zero, isUnit_iff_ne_zero]
          have hcd : (g'.derivative.eval x').coeff 0 = (g.derivative.eval x).coeff 0 := by
            dsimp only [g', x']
            rw [Polynomial.derivative_map, coeff_zero_eval_map_truncate hm]
          rw [hcd]
          exact hderiv
        have hδ0 : δ = 0 := hderiv_unit.mul_right_eq_zero.mp htaylor.symm
        exact (sub_eq_zero.mp hδ0).symm
  ext i
  have hfull := congrArg (coeff i) (htrunc n le_rfl)
  rw [coeff_truncate, coeff_truncate] at hfull
  exact hfull

omit [CharP k p] in
private theorem truncate_succ_surjective (m : ℕ) :
    Function.Surjective (truncate (p := p) (R := k) (Nat.le_succ m)) := fun x ↦
  ⟨WittVector.truncate (m + 1) x.out, by
    ext i
    rw [coeff_truncate, WittVector.coeff_truncate, Fin.val_castLE, coeff_out]⟩

/-- **Hensel existence for simple roots in `TruncatedWittVector p n k`**: for `n ≠ 0` and any
polynomial `g : Polynomial (TruncatedWittVector p n k)`, every simple root `α₀ : k` of the
residue polynomial `g.map constantCoeff` lifts to a root `ξ : TruncatedWittVector p n k`
with `ξ.coeff 0 = α₀` and `g.eval ξ = 0`. -/
theorem exists_root_of_simple_residue_root [NeZero n]
    (g : Polynomial (TruncatedWittVector p n k)) (α₀ : k)
    (hα₀ : (g.map constantCoeff).eval α₀ = 0)
    (hderiv : (g.map constantCoeff).derivative.eval α₀ ≠ 0) :
    ∃ ξ : TruncatedWittVector p n k, ξ.coeff 0 = α₀ ∧ g.eval ξ = 0 := by
  have hn : 1 ≤ n := NeZero.one_le
  have hlift : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm : m ≤ n) →
      ∃ ξ : TruncatedWittVector p m k,
        ξ.coeff ⟨0, hm1⟩ = α₀ ∧ (g.map (truncate hm)).eval ξ = 0 := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro h1n
      let ξ₁ : TruncatedWittVector p 1 k := (oneEquiv p k).symm α₀
      have hξ₁0 : ξ₁.coeff ⟨0, Nat.zero_lt_one⟩ = α₀ :=
        oneEquiv_symm_apply_coeff α₀
      have hcomp :
          (oneEquiv p k).toRingHom.comp (truncate (p := p) (R := k) h1n) =
            constantCoeff := by
        ext x
        rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, oneEquiv_apply,
          constantCoeff_apply]
        change (truncate h1n x).coeff ⟨0, Nat.zero_lt_one⟩ = x.coeff ⟨0, NeZero.pos n⟩
        rw [coeff_truncate]
        rfl
      refine ⟨ξ₁, hξ₁0, ?_⟩
      apply (oneEquiv p k).injective
      have harg : oneEquiv p k ξ₁ = α₀ := (oneEquiv p k).apply_symm_apply α₀
      rw [map_zero]
      change (oneEquiv p k).toRingHom ((g.map (truncate h1n)).eval ξ₁) = 0
      rw [← eval_map_ringHom, Polynomial.map_map, hcomp]
      change Polynomial.eval (oneEquiv p k ξ₁) (Polynomial.map constantCoeff g) = 0
      rw [harg]
      exact hα₀
    | succ m hm1 ih =>
      intro hm_succ
      have hm_le : m ≤ n := Nat.le_of_succ_le hm_succ
      obtain ⟨ξm, hξm0, hξm_eval⟩ := ih hm_le
      have : NeZero m := ⟨Nat.ne_of_gt hm1⟩
      have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
      obtain ⟨y, hy_trunc⟩ := truncate_succ_surjective (p := p) (k := k) m ξm
      have hy0 : y.coeff 0 = α₀ := by
        rw [← coeff_zero_truncate_of_le (Nat.le_succ m) y, hy_trunc]
        exact hξm0
      let gm := g.map (truncate hm_succ)
      let e := gm.eval y
      have he_ker : e ∈ RingHom.ker (truncate (p := p) (R := k) (Nat.le_add_right m 1)) := by
        rw [RingHom.mem_ker]
        change truncate (Nat.le_succ m) (gm.eval y) = 0
        have htr_comp :
            (truncate (p := p) (R := k) (Nat.le_succ m)).comp (truncate hm_succ) =
              truncate hm_le := by
          ext z i
          simp [coeff_truncate]
        rw [← eval_map_ringHom, Polynomial.map_map, htr_comp, hy_trunc]
        exact hξm_eval
      have hcomp_m1 :
          (constantCoeff (p := p) (A := k) (n := m + 1)).comp
              (truncate (p := p) (R := k) hm_succ) =
            constantCoeff := by
        ext x
        rw [RingHom.comp_apply, constantCoeff_apply, constantCoeff_apply]
        exact coeff_zero_truncate_of_le hm_succ x
      let d := gm.derivative.eval y
      have hd_unit : IsUnit d := by
        rw [isUnit_iff_isUnit_coeff_zero, isUnit_iff_ne_zero]
        have hd0 : d.coeff 0 = (g.map constantCoeff).derivative.eval α₀ := by
          dsimp only [d, gm]
          rw [← constantCoeff_apply, ← eval_map_ringHom, ← Polynomial.derivative_map,
            Polynomial.map_map, hcomp_m1, Polynomial.derivative_map, constantCoeff_apply, hy0]
        rw [hd0]
        exact hderiv
      let δ := -(e * ↑hd_unit.unit⁻¹)
      have hδ_ker : δ ∈ RingHom.ker (truncate (p := p) (R := k) (Nat.le_add_right m 1)) :=
        Submodule.neg_mem _ (Ideal.mul_mem_right _ _ he_ker)
      have hsq_bot :
          RingHom.ker (truncate (p := p) (R := k) (Nat.le_add_right m 1)) ^ 2 = ⊥ :=
        ker_truncate_sq_eq_bot_of_le (p := p) (n := m) (k := 1) (R := k) hm1
      have hδ_sq : δ ^ 2 = 0 := by
        rw [← Ideal.mem_bot, ← hsq_bot]
        exact Ideal.pow_mem_pow hδ_ker 2
      refine ⟨y + δ, ?_, ?_⟩
      · have hδ0 : δ.coeff 0 = 0 := by
          rw [← coeff_zero_truncate_of_le (Nat.le_succ m) δ]
          have htr0 : truncate (p := p) (R := k) (Nat.le_succ m) δ = 0 :=
            RingHom.mem_ker.mp hδ_ker
          rw [htr0, coeff_zero]
        change (y + δ).coeff 0 = α₀
        rw [← constantCoeff_apply, map_add, constantCoeff_apply, constantCoeff_apply,
          hy0, hδ0, add_zero]
      · rw [Polynomial.eval_add_of_sq_eq_zero gm y δ hδ_sq]
        change e + d * -(e * ↑hd_unit.unit⁻¹) = 0
        rw [mul_neg, ← mul_assoc, mul_comm d e, mul_assoc, IsUnit.mul_val_inv, mul_one,
          add_neg_cancel]
  obtain ⟨ξ, hξ0, hξ_eval⟩ := hlift n hn le_rfl
  have hmap_id : g.map (truncate (p := p) (R := k) (le_refl n)) = g := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    ext j
    simp
  rw [hmap_id] at hξ_eval
  refine ⟨ξ, ?_, hξ_eval⟩
  exact (congrArg (fun i ↦ ξ.coeff i) (Fin.ext rfl)).trans hξ0

/-- **Unique Hensel lifting of simple roots in `TruncatedWittVector p n k`**: for `n ≠ 0` and any
polynomial `g : Polynomial (TruncatedWittVector p n k)`, every simple root `α₀ : k` of
`g.map constantCoeff` lifts uniquely to a root `ξ : TruncatedWittVector p n k` with
`ξ.coeff 0 = α₀` and `g.eval ξ = 0`. -/
theorem existsUnique_root_of_simple_residue_root [NeZero n]
    (g : Polynomial (TruncatedWittVector p n k)) (α₀ : k)
    (hα₀ : (g.map constantCoeff).eval α₀ = 0)
    (hderiv : (g.map constantCoeff).derivative.eval α₀ ≠ 0) :
    ∃! ξ : TruncatedWittVector p n k, ξ.coeff 0 = α₀ ∧ g.eval ξ = 0 := by
  obtain ⟨ξ, hξ0, hξ_eval⟩ := exists_root_of_simple_residue_root g α₀ hα₀ hderiv
  refine ⟨ξ, ⟨hξ0, hξ_eval⟩, fun η ⟨hη0, hη_eval⟩ ↦ ?_⟩
  refine (eq_of_eval_eq_zero_of_coeff_zero_eq g hξ_eval hη_eval (hξ0.trans hη0.symm) ?_).symm
  rw [← constantCoeff_apply, ← eval_map_ringHom, ← Polynomial.derivative_map,
    constantCoeff_apply, hξ0]
  exact hderiv

end HenselLifting

/-! ### 3. Polynomial-Quotient Ring Isomorphism for Galois Rings -/

section PolynomialQuotientIso

private theorem zmod_ringHom_ext {M : ℕ} [NeZero M] {R : Type*} [NonAssocSemiring R]
    (f g : ZMod M →+* R) : f = g := by
  ext x
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
  simp

private theorem constantCoeff_comp_primeWittHom {p n : ℕ} [hp : Fact p.Prime] [NeZero n]
    (R : Type*) [CommRing R] [CharP R p] [Algebra (ZMod p) R] :
    (constantCoeff (p := p) (A := R) (n := n)).comp (primeWittHom p n R) =
      (algebraMap (ZMod p) R).comp (ZMod.castHom (dvd_pow_self p (NeZero.ne n)) (ZMod p)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  exact zmod_ringHom_ext _ _

/-- Existence of a root in `TruncatedWittVector p n (GaloisField p s)` (`s = h.natDegree`) for any
basic irreducible polynomial `h` over `ZMod (p ^ n)` with `1 ≤ n` and `1 ≤ s`. -/
theorem exists_root_of_isBasicIrreducible {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) :
    ∃ ξ : TruncatedWittVector p n (GaloisField p h.natDegree),
      Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  set s := h.natDegree
  set k := GaloisField p s
  set π₀ := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
  set hbar := h.map π₀
  have hbar_monic : hbar.Monic := hh.monic.map π₀
  have hbar_irred : Irreducible hbar := hh.irreducible_map
  have hbar_deg : hbar.natDegree = s := hh.monic.natDegree_map π₀
  have : Fact (Irreducible hbar) := ⟨hbar_irred⟩
  let e_fin : AdjoinRoot hbar ≃ (Fin (AdjoinRoot.powerBasis' hbar_monic).dim → ZMod p) :=
    (AdjoinRoot.powerBasis' hbar_monic).basis.repr.toEquiv.trans Finsupp.equivFunOnFinite
  have : Finite (AdjoinRoot hbar) := Finite.of_equiv _ e_fin.symm
  let instF_adj : Fintype (AdjoinRoot hbar) := Fintype.ofFinite _
  let instF_k : Fintype k := Fintype.ofFinite k
  have hcard_eq : @Fintype.card (AdjoinRoot hbar) instF_adj = @Fintype.card k instF_k := by
    have h1 : @Fintype.card (AdjoinRoot hbar) instF_adj = p ^ s := by
      rw [← @Nat.card_eq_fintype_card (AdjoinRoot hbar) instF_adj, Nat.card_congr e_fin,
        Nat.card_fun, Nat.card_zmod, Nat.card_fin, AdjoinRoot.powerBasis'_dim, hbar_deg]
    have h2 : @Fintype.card k instF_k = p ^ s := by
      rw [← @Nat.card_eq_fintype_card k instF_k, GaloisField.card p s (Nat.ne_of_gt hs)]
    exact h1.trans h2.symm
  let e : AdjoinRoot hbar ≃ₐ[ZMod p] k :=
    @FiniteField.algEquivOfCardEq (AdjoinRoot hbar) k _ _ instF_adj instF_k p _ _ _ hcard_eq
  let α₀ : k := e (AdjoinRoot.root hbar)
  have hα₀ : Polynomial.aeval α₀ hbar = 0 := by
    change Polynomial.aeval (e.toAlgHom (AdjoinRoot.root hbar)) hbar = 0
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hsep : hbar.Separable := PerfectField.separable_of_irreducible hbar_irred
  have hderiv : Polynomial.aeval α₀ hbar.derivative ≠ 0 := by
    intro hd0
    have hmin : minpoly (ZMod p) α₀ = hbar :=
      (minpoly.eq_of_irreducible_of_monic hbar_irred hα₀ hbar_monic).symm
    have hdvd : hbar ∣ hbar.derivative := by
      rw [← hmin] at hd0 ⊢
      exact minpoly.dvd (ZMod p) α₀ hd0
    obtain ⟨u, v, huv⟩ := hsep
    have hdvd1 : hbar ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_left hbar u) (dvd_trans hdvd (dvd_mul_left hbar.derivative v))
    exact hbar_irred.not_isUnit (isUnit_of_dvd_one hdvd1)
  let g := h.map (primeWittHom p n k)
  have hg_map : g.map constantCoeff = hbar.map (algebraMap (ZMod p) k) := by
    dsimp only [g, hbar]
    rw [Polynomial.map_map, Polynomial.map_map, constantCoeff_comp_primeWittHom k]
  have hg_α₀ : (g.map constantCoeff).eval α₀ = 0 := by
    rw [hg_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hα₀
  have hg_deriv : (g.map constantCoeff).derivative.eval α₀ ≠ 0 := by
    rw [hg_map, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hderiv
  obtain ⟨ξ, _, hξ_eval⟩ := exists_root_of_simple_residue_root g α₀ hg_α₀ hg_deriv
  refine ⟨ξ, ?_⟩
  rw [← Polynomial.eval_map]
  exact hξ_eval

private theorem coeff_zero_surjective_of_root {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    ∀ b : GaloisField p h.natDegree,
      ∃ a : AdjoinRoot h,
        (AdjoinRoot.lift (primeWittHom p n (GaloisField p h.natDegree)) ξ hξ a).coeff
          ⟨0, hn⟩ = b := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let s := h.natDegree
  let k := GaloisField p s
  let π₀ := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
  let hbar := h.map π₀
  have hbar_monic : hbar.Monic := hh.monic.map π₀
  have hbar_irred : Irreducible hbar := hh.irreducible_map
  have hbar_deg : hbar.natDegree = s := hh.monic.natDegree_map π₀
  have : Fact (Irreducible hbar) := ⟨hbar_irred⟩
  let α₀ : k := ξ.coeff ⟨0, hn⟩
  have hα₀ : Polynomial.aeval α₀ hbar = 0 := by
    have h0 := congrArg (constantCoeff (p := p) (A := k) (n := n)) hξ
    rw [map_zero, Polynomial.hom_eval₂, constantCoeff_comp_primeWittHom k,
      ← Polynomial.eval₂_map, ← Polynomial.aeval_def, constantCoeff_apply] at h0
    exact h0
  let e₀ : AdjoinRoot hbar →ₐ[ZMod p] k :=
    AdjoinRoot.liftAlgHom hbar (Algebra.ofId (ZMod p) k) α₀ hα₀
  have he₀_inj : Function.Injective e₀ := e₀.toRingHom.injective
  let e_fin : AdjoinRoot hbar ≃ (Fin (AdjoinRoot.powerBasis' hbar_monic).dim → ZMod p) :=
    (AdjoinRoot.powerBasis' hbar_monic).basis.repr.toEquiv.trans Finsupp.equivFunOnFinite
  have : Finite (AdjoinRoot hbar) := Finite.of_equiv _ e_fin.symm
  let instF_adj : Fintype (AdjoinRoot hbar) := Fintype.ofFinite _
  let instF_k : Fintype k := Fintype.ofFinite k
  have hcard_adj : @Fintype.card (AdjoinRoot hbar) instF_adj = p ^ s := by
    rw [← @Nat.card_eq_fintype_card (AdjoinRoot hbar) instF_adj, Nat.card_congr e_fin,
      Nat.card_fun, Nat.card_zmod, Nat.card_fin, AdjoinRoot.powerBasis'_dim, hbar_deg]
  have hcard_k : @Fintype.card k instF_k = p ^ s := by
    rw [← @Nat.card_eq_fintype_card k instF_k, GaloisField.card p s (Nat.ne_of_gt hs)]
  have he₀_surj : Function.Surjective e₀ :=
    ((@Fintype.bijective_iff_injective_and_card _ _ instF_adj instF_k e₀).mpr
      ⟨he₀_inj, hcard_adj.trans hcard_k.symm⟩).2
  have he₀_mk : ∀ g : Polynomial (ZMod p), e₀ (AdjoinRoot.mk hbar g) = Polynomial.aeval α₀ g :=
    fun g ↦ AdjoinRoot.liftAlgHom_mk hbar (Algebra.ofId (ZMod p) k) α₀ hα₀ g
  have hπ₀_surj : Function.Surjective π₀ := ZMod.castHom_surjective _
  intro b
  obtain ⟨z, rfl⟩ := he₀_surj b
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective π₀ hπ₀_surj g
  refine ⟨AdjoinRoot.mk h G, ?_⟩
  change (AdjoinRoot.lift (primeWittHom p n k) ξ hξ (AdjoinRoot.mk h G)).coeff 0 = _
  rw [AdjoinRoot.lift_mk, ← constantCoeff_apply, Polynomial.hom_eval₂,
    constantCoeff_comp_primeWittHom k, ← Polynomial.eval₂_map, ← Polynomial.aeval_def,
    he₀_mk, constantCoeff_apply]
  rfl

private theorem exists_p_mul_of_coeff_zero_eq_zero {p n : ℕ} [Fact p.Prime] [NeZero n]
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (z : TruncatedWittVector p n k)
    (hz : z.coeff 0 = 0) :
    ∃ w : TruncatedWittVector p n k, z = (p : TruncatedWittVector p n k) * w := by
  have hu := WittVector.eq_teichmuller_add_verschiebung_shift z.out
  have hu0 : z.out.coeff 0 = 0 := by
    rw [← Fin.val_zero (n := n), coeff_out]
    exact hz
  rw [hu0, WittVector.teichmuller_zero, zero_add] at hu
  obtain ⟨v, hv⟩ := (WittVector.frobenius_bijective p k).surjective (z.out.shift 1)
  rw [← hv, WittVector.verschiebung_frobenius] at hu
  refine ⟨WittVector.truncate n v, ?_⟩
  have htr : WittVector.truncate n z.out = WittVector.truncate n (v * (p : WittVector p k)) :=
    congrArg (WittVector.truncate n) hu
  have htr_z : WittVector.truncate n z.out = z := truncateFun_out z
  rw [htr_z, map_mul, map_natCast, mul_comm] at htr
  exact htr

private theorem lift_surjective_of_root {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    Function.Surjective (AdjoinRoot.lift (primeWittHom p n (GaloisField p h.natDegree)) ξ hξ) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let k := GaloisField p h.natDegree
  let Φ := AdjoinRoot.lift (primeWittHom p n k) ξ hξ
  have happrox : ∀ j : ℕ, j ≤ n → ∀ y : TruncatedWittVector p n k,
      ∃ a : AdjoinRoot h, ∃ w : TruncatedWittVector p n k,
        y - Φ a = (p : TruncatedWittVector p n k) ^ j * w := by
    intro j
    induction j with
    | zero =>
      intro _ y
      exact ⟨0, y, by simp⟩
    | succ j ih =>
      intro hj y
      obtain ⟨a, w, haw⟩ := ih (Nat.le_of_succ_le hj) y
      obtain ⟨c, hc⟩ := coeff_zero_surjective_of_root hn hh hs ξ hξ (w.coeff 0)
      have hwc0 : (w - Φ c).coeff 0 = 0 := by
        rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply]
        exact sub_eq_zero.mpr hc.symm
      obtain ⟨w', hw'⟩ := exists_p_mul_of_coeff_zero_eq_zero (w - Φ c) hwc0
      refine ⟨a + (p : AdjoinRoot h) ^ j * c, w', ?_⟩
      have hΦp : Φ (p : AdjoinRoot h) = (p : TruncatedWittVector p n k) := map_natCast Φ p
      rw [map_add, map_mul, map_pow, hΦp, ← sub_sub, haw, ← mul_sub, hw', pow_succ, mul_assoc]
  intro y
  obtain ⟨a, w, haw⟩ := happrox n le_rfl y
  have hpn : (p : TruncatedWittVector p n k) ^ n = 0 := by
    rw [← Nat.cast_pow]
    exact natCast_pow_char_eq_zero p n k
  rw [hpn, zero_mul, sub_eq_zero] at haw
  exact ⟨a, haw.symm⟩

/-- Bijectivity of `AdjoinRoot.lift (primeWittHom p n (GaloisField p s)) ξ hξ` for any root `ξ`
of a basic irreducible polynomial `h` of degree `s ≥ 1`. -/
theorem lift_bijective_of_root {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    Function.Bijective (AdjoinRoot.lift (primeWittHom p n (GaloisField p h.natDegree)) ξ hξ) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  let s := h.natDegree
  let k := GaloisField p s
  let e_fin : AdjoinRoot h ≃ (Fin (AdjoinRoot.powerBasis' hh.monic).dim → ZMod (p ^ n)) :=
    (AdjoinRoot.powerBasis' hh.monic).basis.repr.toEquiv.trans Finsupp.equivFunOnFinite
  have : Finite (AdjoinRoot h) := Finite.of_equiv _ e_fin.symm
  let instF_adj : Fintype (AdjoinRoot h) := Fintype.ofFinite _
  let instF_k : Fintype k := Fintype.ofFinite k
  let instF_witt : Fintype (TruncatedWittVector p n k) :=
    @TruncatedWittVector.instFintype p hp n k instF_k _
  have hcard : @Fintype.card (AdjoinRoot h) instF_adj =
      @Fintype.card (TruncatedWittVector p n k) instF_witt := by
    have h1 : @Fintype.card (AdjoinRoot h) instF_adj = (p ^ n) ^ s := by
      rw [← @Nat.card_eq_fintype_card (AdjoinRoot h) instF_adj, Nat.card_congr e_fin,
        Nat.card_fun, Nat.card_zmod, Nat.card_fin, AdjoinRoot.powerBasis'_dim]
    have h2 : @Fintype.card (TruncatedWittVector p n k) instF_witt = (p ^ s) ^ n := by
      rw [@TruncatedWittVector.card p hp n k instF_k _,
        ← @Nat.card_eq_fintype_card k instF_k, GaloisField.card p s (Nat.ne_of_gt hs)]
    rw [h1, h2, ← pow_mul, ← pow_mul, mul_comm]
  exact (@Fintype.bijective_iff_surjective_and_card _ _ instF_adj instF_witt _).mpr
    ⟨lift_surjective_of_root hn hh hs ξ hξ, hcard⟩

/-- Canonical ring isomorphism `AdjoinRoot h ≃+* TruncatedWittVector p n (GaloisField p s)`
induced by a prescribed root `ξ` of `h` in `TruncatedWittVector p n (GaloisField p s)`. -/
noncomputable def adjoinRootRingEquivOfRoot {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    AdjoinRoot h ≃+* TruncatedWittVector p n (GaloisField p h.natDegree) :=
  RingEquiv.ofBijective
    (AdjoinRoot.lift (primeWittHom p n (GaloisField p h.natDegree)) ξ hξ)
    (lift_bijective_of_root hn hh hs ξ hξ)

/-- Definitional unfolding of `PaperLib.TruncatedWittVector.adjoinRootRingEquivOfRoot`. -/
theorem adjoinRootRingEquivOfRoot_def {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    (adjoinRootRingEquivOfRoot hn hh hs ξ hξ).toRingHom =
      AdjoinRoot.lift (primeWittHom p n (GaloisField p h.natDegree)) ξ hξ := by
  rfl

/-- Evaluation of `PaperLib.TruncatedWittVector.adjoinRootRingEquivOfRoot` on
`AdjoinRoot.root h`. -/
@[simp, grind =] theorem adjoinRootRingEquivOfRoot_root {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    adjoinRootRingEquivOfRoot hn hh hs ξ hξ (AdjoinRoot.root h) = ξ :=
  AdjoinRoot.lift_root hξ

/-- Evaluation of `PaperLib.TruncatedWittVector.adjoinRootRingEquivOfRoot` on
`AdjoinRoot.of h c`. -/
@[simp, grind =] theorem adjoinRootRingEquivOfRoot_of {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0)
    (c : ZMod (p ^ n)) :
    adjoinRootRingEquivOfRoot hn hh hs ξ hξ (AdjoinRoot.of h c) =
      primeWittHom p n (GaloisField p h.natDegree) c :=
  AdjoinRoot.lift_of hξ

/-- **Polynomial-quotient realization of Galois rings**: for any prime `p`, `1 ≤ n`, and basic
irreducible polynomial `h` over `ZMod (p ^ n)` of degree `s ≥ 1`, `AdjoinRoot h` is isomorphic
as a ring to `TruncatedWittVector p n (GaloisField p s)` (via a chosen root of `h`). -/
noncomputable def adjoinRootRingEquivTruncatedWittVector {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) :
    AdjoinRoot h ≃+* TruncatedWittVector p n (GaloisField p h.natDegree) :=
  adjoinRootRingEquivOfRoot hn hh hs
    (Classical.choose (exists_root_of_isBasicIrreducible hn hh hs))
    (Classical.choose_spec (exists_root_of_isBasicIrreducible hn hh hs))

/-- `adjoinRootRingEquivTruncatedWittVector` restricts to `primeWittHom` on `ZMod (p ^ n)`. -/
@[simp, grind =] theorem adjoinRootRingEquivTruncatedWittVector_of {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) (c : ZMod (p ^ n)) :
    adjoinRootRingEquivTruncatedWittVector hn hh hs (AdjoinRoot.of h c) =
      primeWittHom p n (GaloisField p h.natDegree) c :=
  adjoinRootRingEquivOfRoot_of hn hh hs _ _ c

/-- The image of `AdjoinRoot.root h` under `adjoinRootRingEquivTruncatedWittVector` is a root of
`h` in `TruncatedWittVector p n (GaloisField p h.natDegree)`. -/
theorem eval₂_adjoinRootRingEquivTruncatedWittVector_root {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) :
    Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree))
      (adjoinRootRingEquivTruncatedWittVector hn hh hs (AdjoinRoot.root h)) h = 0 := by
  dsimp only [adjoinRootRingEquivTruncatedWittVector]
  rw [adjoinRootRingEquivOfRoot_root]
  exact Classical.choose_spec (exists_root_of_isBasicIrreducible hn hh hs)

/-- Evaluation of `adjoinRootRingEquivTruncatedWittVector` on a polynomial coset
`AdjoinRoot.mk h g`. -/
@[simp, grind =] theorem adjoinRootRingEquivTruncatedWittVector_mk {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) (g : Polynomial (ZMod (p ^ n))) :
    adjoinRootRingEquivTruncatedWittVector hn hh hs (AdjoinRoot.mk h g) =
      Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree))
        (adjoinRootRingEquivTruncatedWittVector hn hh hs (AdjoinRoot.root h)) g := by
  dsimp only [adjoinRootRingEquivTruncatedWittVector]
  rw [adjoinRootRingEquivOfRoot_root]
  exact AdjoinRoot.lift_mk (Classical.choose_spec (exists_root_of_isBasicIrreducible hn hh hs)) g

/-- Ring isomorphism `(ZMod (p ^ n))[X] ⧸ Ideal.span {h} ≃+* TruncatedWittVector p n
(GaloisField p s)` for any basic irreducible polynomial `h` of degree `s ≥ 1`. -/
@[expose] noncomputable def quotientSpanRingEquivTruncatedWittVector {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree) :
    (Polynomial (ZMod (p ^ n)) ⧸ Ideal.span {h}) ≃+*
      TruncatedWittVector p n (GaloisField p h.natDegree) :=
  adjoinRootRingEquivTruncatedWittVector hn hh hs

/-- **Unique power-basis representation**: for any root `ξ` of a basic irreducible polynomial `h`
of degree `s ≥ 1`, every element of `TruncatedWittVector p n (GaloisField p s)` expands uniquely
as `∑ i : Fin s, primeWittHom p n k (a i) * ξ ^ (i : ℕ)`. -/
theorem existsUnique_sum_primeWittHom_mul_pow {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicIrreducible p n h)
    (hs : 1 ≤ h.natDegree)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0)
    (x : TruncatedWittVector p n (GaloisField p h.natDegree)) :
    ∃! a : Fin h.natDegree → ZMod (p ^ n),
      x = ∑ i : Fin h.natDegree,
        primeWittHom p n (GaloisField p h.natDegree) (a i) * ξ ^ (i : ℕ) := by
  let e := adjoinRootRingEquivOfRoot hn hh hs ξ hξ
  let b : Module.Basis (Fin h.natDegree) (ZMod (p ^ n)) (AdjoinRoot h) :=
    (AdjoinRoot.powerBasis' hh.monic).basis
  have hmap_sum : ∀ a : Fin h.natDegree → ZMod (p ^ n),
      e (∑ i : Fin h.natDegree, a i • b i) =
        ∑ i : Fin h.natDegree,
          primeWittHom p n (GaloisField p h.natDegree) (a i) * ξ ^ (i : ℕ) := by
    intro a
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b i = AdjoinRoot.root h ^ (i : ℕ) :=
      (AdjoinRoot.powerBasis' hh.monic).basis_eq_pow i
    rw [hbi, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow]
    simp [e]
  refine ⟨fun i ↦ b.repr (e.symm x) i, ?_, fun a ha ↦ ?_⟩
  · change x = ∑ i : Fin h.natDegree,
      primeWittHom p n (GaloisField p h.natDegree) (b.repr (e.symm x) i) * ξ ^ (i : ℕ)
    rw [← hmap_sum, b.sum_repr (e.symm x), e.apply_symm_apply]
  · have hinj : e.symm x = ∑ j : Fin h.natDegree, a j • b j := by
      apply e.injective
      rw [e.apply_symm_apply, hmap_sum, ← ha]
    have hrepr : b.equivFun (∑ j : Fin h.natDegree, a j • b j) = a := by
      rw [← b.equivFun_symm_apply]
      exact b.equivFun.apply_symm_apply a
    ext i
    rw [hinj]
    exact (congrFun hrepr i).symm

end PolynomialQuotientIso

/-! ### 4. Basic Primitive Polynomials: Order, Teichmüller, Frobenius, and Existence -/

section BasicPrimitiveProperties

private theorem aeval_coeff_zero_map_castHom {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))}
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    Polynomial.aeval (ξ.coeff ⟨0, hn⟩)
      (h.map (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p))) = 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have h0 := congrArg (constantCoeff (p := p) (A := GaloisField p h.natDegree) (n := n)) hξ
  rw [map_zero, Polynomial.hom_eval₂, constantCoeff_comp_primeWittHom,
    ← Polynomial.eval₂_map, ← Polynomial.aeval_def, constantCoeff_apply] at h0
  exact h0

private theorem pow_sub_one_eq_one_of_dvd_of_eval₂_eq_zero {p n : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ n))}
    (hdvd : h ∣ Polynomial.X ^ (p ^ h.natDegree - 1) - 1)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    ξ ^ (p ^ h.natDegree - 1) = 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hev := congrArg
    (Polynomial.eval₂RingHom (primeWittHom p n (GaloisField p h.natDegree)) ξ) hq
  simp only [Polynomial.coe_eval₂RingHom, map_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_one, map_mul] at hev
  rw [hξ, zero_mul] at hev
  exact sub_eq_zero.mp hev

/-- Any root `ξ` in `TruncatedWittVector p n (GaloisField p s)` of a basic primitive polynomial `h`
is a unit. -/
theorem isUnit_of_eval₂_eq_zero {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    IsUnit ξ := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hξ0, _⟩ :=
    (Polynomial.isBasicPrimitive_iff_orderOf_root hn hh.isBasicIrreducible
      hh.one_le_natDegree (ξ.coeff 0) (aeval_coeff_zero_map_castHom hn ξ hξ)).mp hh
  exact isUnit_iff_isUnit_coeff_zero.mpr (Ne.isUnit hξ0)

/-- If `h` is basic primitive of degree `s` dividing `X ^ (p ^ s - 1) - 1`, then any root `ξ` of
`h` in `TruncatedWittVector p n (GaloisField p s)` has exact multiplicative order `p ^ s - 1`. -/
theorem orderOf_unit_of_eval₂_eq_zero {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h)
    (hdvd : h ∣ Polynomial.X ^ (p ^ h.natDegree - 1) - 1)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0)
    (hξ_unit : IsUnit ξ) :
    orderOf hξ_unit.unit = p ^ h.natDegree - 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let s := h.natDegree
  let k := GaloisField p s
  obtain ⟨hξ0, hord0⟩ :=
    (Polynomial.isBasicPrimitive_iff_orderOf_root hn hh.isBasicIrreducible
      hh.one_le_natDegree (ξ.coeff 0) (aeval_coeff_zero_map_castHom hn ξ hξ)).mp hh
  have hpow : ξ ^ (p ^ s - 1) = 1 :=
    pow_sub_one_eq_one_of_dvd_of_eval₂_eq_zero hdvd ξ hξ
  have hdvd1 : orderOf hξ_unit.unit ∣ p ^ s - 1 := by
    refine orderOf_dvd_of_pow_eq_one ?_
    ext1
    simpa [Units.ext_iff] using hpow
  have hdvd2 : p ^ s - 1 ∣ orderOf hξ_unit.unit := by
    rw [← hord0]
    refine orderOf_dvd_of_pow_eq_one ?_
    have hmap_unit :
        Units.map (constantCoeff (p := p) (A := k) (n := n)).toMonoidHom hξ_unit.unit =
          Units.mk0 (ξ.coeff 0) hξ0 := by
      ext
      simp [constantCoeff_apply]
    rw [← hmap_unit, ← map_pow, pow_orderOf_eq_one, map_one]
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- If `h` is basic primitive of degree `s` dividing `X ^ (p ^ s - 1) - 1`, then any root `ξ` of
`h` in `TruncatedWittVector p n (GaloisField p s)` equals the Teichmüller lift
`TruncatedWittVector.teichmuller (ξ.coeff ⟨0, hn⟩)`. -/
theorem eq_teichmuller_of_eval₂_eq_zero {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h)
    (hdvd : h ∣ Polynomial.X ^ (p ^ h.natDegree - 1) - 1)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    ξ = teichmuller (ξ.coeff ⟨0, hn⟩) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let s := h.natDegree
  let k := GaloisField p s
  obtain ⟨hξ0, _⟩ :=
    (Polynomial.isBasicPrimitive_iff_orderOf_root hn hh.isBasicIrreducible
      hh.one_le_natDegree (ξ.coeff 0) (aeval_coeff_zero_map_castHom hn ξ hξ)).mp hh
  have hpow : ξ ^ (p ^ s - 1) = 1 :=
    pow_sub_one_eq_one_of_dvd_of_eval₂_eq_zero hdvd ξ hξ
  let g : Polynomial (TruncatedWittVector p n k) := Polynomial.X ^ (p ^ s - 1) - 1
  have hgξ : g.eval ξ = 0 := by
    simp [g, hpow]
  have hgη : g.eval (teichmuller (ξ.coeff 0)) = 0 := by
    have hα_pow : (ξ.coeff 0) ^ (p ^ s - 1) = 1 := by
      have h0 := congrArg (constantCoeff (p := p) (A := k) (n := n)) hpow
      rw [map_pow, map_one, constantCoeff_apply] at h0
      exact h0
    simp only [g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← map_pow, hα_pow, map_one, sub_self]
  have hderiv : (g.derivative.eval ξ).coeff 0 ≠ 0 := by
    have hdg : g.derivative =
        Polynomial.C ((p ^ s - 1 : ℕ) : TruncatedWittVector p n k) *
          Polynomial.X ^ (p ^ s - 1 - 1) := by
      dsimp only [g]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        sub_zero, Polynomial.C_eq_natCast]
    rw [hdg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← constantCoeff_apply, map_mul, map_natCast, map_pow, constantCoeff_apply]
    have hcast : ((p ^ s - 1 : ℕ) : k) ≠ 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow s p hp.out.pos), Nat.cast_pow, Nat.cast_one,
        CharP.cast_eq_zero, zero_pow (Nat.ne_of_gt hh.one_le_natDegree), zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    exact mul_ne_zero hcast (pow_ne_zero _ hξ0)
  exact eq_of_eval_eq_zero_of_coeff_zero_eq g hgξ hgη (coeff_teichmuller_zero (ξ.coeff 0)).symm
    hderiv

/-- If `h` is basic primitive of degree `s` dividing `X ^ (p ^ s - 1) - 1`, then any root `ξ` of
`h` in `TruncatedWittVector p n (GaloisField p s)` satisfies `frobeniusEquiv ξ = ξ ^ p`. -/
theorem frobeniusEquiv_of_eval₂_eq_zero {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h)
    (hdvd : h ∣ Polynomial.X ^ (p ^ h.natDegree - 1) - 1)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0) :
    frobeniusEquiv ξ = ξ ^ p := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hteich : ξ = teichmuller (ξ.coeff 0) :=
    eq_teichmuller_of_eval₂_eq_zero hn hh hdvd ξ hξ
  conv_lhs => rw [hteich]
  conv_rhs => rw [hteich]
  rw [TruncatedWittVector.frobeniusEquiv_def, mapEquiv_apply, map_teichmuller, ← map_pow]
  rfl

/-- For a basic primitive polynomial `h`, the image of `AdjoinRoot.root h` under
`adjoinRootRingEquivTruncatedWittVector` is a unit. -/
theorem isUnit_adjoinRoot_root_image {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h) :
    IsUnit (adjoinRootRingEquivTruncatedWittVector hn hh.isBasicIrreducible
      hh.one_le_natDegree (AdjoinRoot.root h)) :=
  isUnit_of_eval₂_eq_zero hn hh _
    (eval₂_adjoinRootRingEquivTruncatedWittVector_root hn hh.isBasicIrreducible
      hh.one_le_natDegree)

/-- For a basic primitive polynomial `h` of degree `s` dividing `X ^ (p ^ s - 1) - 1`, the unit
image of `AdjoinRoot.root h` under `adjoinRootRingEquivTruncatedWittVector` has multiplicative
order `p ^ s - 1`. -/
theorem orderOf_unit_adjoinRoot_root_image {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h)
    (hdvd : h ∣ Polynomial.X ^ (p ^ h.natDegree - 1) - 1)
    (hξ_unit : IsUnit (adjoinRootRingEquivTruncatedWittVector hn hh.isBasicIrreducible
      hh.one_le_natDegree (AdjoinRoot.root h))) :
    orderOf hξ_unit.unit = p ^ h.natDegree - 1 :=
  orderOf_unit_of_eval₂_eq_zero hn hh hdvd _
    (eval₂_adjoinRootRingEquivTruncatedWittVector_root hn hh.isBasicIrreducible
      hh.one_le_natDegree)
    hξ_unit

/-- For a basic primitive polynomial `h` of degree `s` dividing `X ^ (p ^ s - 1) - 1`, the image
`ξ` of `AdjoinRoot.root h` under `adjoinRootRingEquivTruncatedWittVector` equals
`TruncatedWittVector.teichmuller (ξ.coeff ⟨0, hn⟩)`. -/
theorem adjoinRoot_root_image_eq_teichmuller {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h)
    (hdvd : h ∣ Polynomial.X ^ (p ^ h.natDegree - 1) - 1) :
    let ξ := adjoinRootRingEquivTruncatedWittVector hn hh.isBasicIrreducible
      hh.one_le_natDegree (AdjoinRoot.root h)
    ξ = teichmuller (ξ.coeff ⟨0, hn⟩) :=
  eq_teichmuller_of_eval₂_eq_zero hn hh hdvd _
    (eval₂_adjoinRootRingEquivTruncatedWittVector_root hn hh.isBasicIrreducible
      hh.one_le_natDegree)

/-- For a basic primitive polynomial `h` of degree `s` dividing `X ^ (p ^ s - 1) - 1`, the image
`ξ` of `AdjoinRoot.root h` under `adjoinRootRingEquivTruncatedWittVector` satisfies
`frobeniusEquiv ξ = ξ ^ p`. -/
theorem frobeniusEquiv_adjoinRoot_root_image {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h)
    (hdvd : h ∣ Polynomial.X ^ (p ^ h.natDegree - 1) - 1) :
    let ξ := adjoinRootRingEquivTruncatedWittVector hn hh.isBasicIrreducible
      hh.one_le_natDegree (AdjoinRoot.root h)
    frobeniusEquiv ξ = ξ ^ p :=
  frobeniusEquiv_of_eval₂_eq_zero hn hh hdvd _
    (eval₂_adjoinRootRingEquivTruncatedWittVector_root hn hh.isBasicIrreducible
      hh.one_le_natDegree)

/-- Action of `TruncatedWittVector.frobeniusEquiv` on `(ZMod (p ^ n))`-power-basis expansions
with respect to a Teichmüller root `ξ` of a basic primitive polynomial dividing
`X ^ (p ^ s - 1) - 1`. -/
theorem frobeniusEquiv_sum_primeWittHom_mul_pow {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {h : Polynomial (ZMod (p ^ n))} (hh : Polynomial.IsBasicPrimitive p n h)
    (hdvd : h ∣ Polynomial.X ^ (p ^ h.natDegree - 1) - 1)
    (ξ : TruncatedWittVector p n (GaloisField p h.natDegree))
    (hξ : Polynomial.eval₂ (primeWittHom p n (GaloisField p h.natDegree)) ξ h = 0)
    (a : Fin h.natDegree → ZMod (p ^ n)) :
    frobeniusEquiv (∑ i : Fin h.natDegree,
      primeWittHom p n (GaloisField p h.natDegree) (a i) * ξ ^ (i : ℕ)) =
      ∑ i : Fin h.natDegree,
        primeWittHom p n (GaloisField p h.natDegree) (a i) * ξ ^ ((i : ℕ) * p) := by
  have hσξ := frobeniusEquiv_of_eval₂_eq_zero hn hh hdvd ξ hξ
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, hσξ, TruncatedWittVector.frobeniusEquiv_apply, frobeniusEnd_primeWittHom,
    ← pow_mul, mul_comm p]

end BasicPrimitiveProperties

end TruncatedWittVector

/-! ### 5. Existence of Basic Primitive Polynomials Dividing `X ^ (p ^ s - 1) - 1` -/

namespace Polynomial

open _root_.Polynomial

section Existence

private theorem isCoprime_X_sub_C_of_unit_sub {R : Type*} [CommRing R] {a b : R}
    (hab : IsUnit (a - b)) : IsCoprime (X - C a) (X - C b) := by
  refine ⟨-C ↑hab.unit⁻¹, C ↑hab.unit⁻¹, ?_⟩
  have hmul : C (↑hab.unit⁻¹ : R) * C (a - b) = 1 := by
    rw [← C_mul, IsUnit.val_inv_mul, C_1]
  calc
    (-C ↑hab.unit⁻¹) * (X - C a) + C ↑hab.unit⁻¹ * (X - C b)
        = C ↑hab.unit⁻¹ * (C a - C b) := by ring
    _ = C ↑hab.unit⁻¹ * C (a - b) := by rw [← map_sub]
    _ = 1 := hmul

private theorem pow_prime_pow_injective_on_range {p s : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s)
    {K : Type*} [Field K] {u : Kˣ} (hord : orderOf u = p ^ s - 1) :
    Set.InjOn (fun j : ℕ ↦ (u : K) ^ (p ^ j)) (Finset.range s : Set ℕ) := by
  have hlt_ord : ∀ i j : ℕ, i < j → j < s → (u : K) ^ (p ^ i) ≠ (u : K) ^ (p ^ j) := by
    intro i j hij hjs heq
    have hu_eq : u ^ (p ^ i) = u ^ (p ^ j) := by
      ext
      simpa using heq
    have hpow_sub : u ^ (p ^ j - p ^ i) = 1 := by
      apply mul_right_cancel (b := u ^ (p ^ i))
      rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right hp.out.pos hij.le),
        one_mul, hu_eq]
    have hdvd : p ^ s - 1 ∣ p ^ j - p ^ i := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hpow_sub
    have hfac : p ^ j - p ^ i = p ^ i * (p ^ (j - i) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hij.le]
    have hcop : Nat.Coprime (p ^ s - 1) (p ^ i) := by
      refine Nat.Coprime.pow_right i ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
      intro hp_dvd
      have hps_dvd : p ∣ p ^ s := dvd_pow_self p (Nat.ne_of_gt hs)
      have h1 : p ∣ 1 := by
        have hsub := Nat.dvd_sub hps_dvd hp_dvd
        rwa [Nat.sub_sub_self (Nat.one_le_pow s p hp.out.pos)] at hsub
      exact hp.out.not_dvd_one h1
    rw [hfac] at hdvd
    have hdvd2 : p ^ s - 1 ∣ p ^ (j - i) - 1 := hcop.dvd_of_dvd_mul_left hdvd
    have hji_pos : 1 ≤ p ^ (j - i) - 1 :=
      Nat.le_sub_one_of_lt (Nat.one_lt_pow (by omega) hp.out.one_lt)
    have hlt : p ^ (j - i) - 1 < p ^ s - 1 := by
      have hp_lt : p ^ (j - i) < p ^ s := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      have h1 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.out.pos
      omega
    exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hji_pos hdvd2)
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (hlt_ord i j hij hj)
  · rfl
  · exact absurd heq.symm (hlt_ord j i hji hi)

/-- **Existence of monic basic primitive polynomials dividing `X ^ (p ^ s - 1) - 1`**: for any
prime `p` and integers `n ≥ 1`, `s ≥ 1`, there exists a monic basic primitive polynomial
`h : Polynomial (ZMod (p ^ n))` of degree `s` such that `h ∣ X ^ (p ^ s - 1) - 1`. -/
theorem exists_isBasicPrimitive_dvd_X_pow_sub_one {p : ℕ} [hp : Fact p.Prime] {n s : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) :
    ∃ h : Polynomial (ZMod (p ^ n)),
      IsBasicPrimitive p n h ∧ h.natDegree = s ∧ h ∣ X ^ (p ^ s - 1) - 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  let k := GaloisField p s
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype kˣ := Fintype.ofFinite kˣ
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord_u : orderOf u = p ^ s - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units,
      GaloisField.card p s (Nat.ne_of_gt hs)]
  let α₀ : k := (u : k)
  have hα₀_ne : α₀ ≠ 0 := u.ne_zero
  let f : Polynomial (ZMod p) := minpoly (ZMod p) α₀
  have hint : IsIntegral (ZMod p) α₀ := Algebra.IsIntegral.isIntegral α₀
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_irred : Irreducible f := minpoly.irreducible hint
  have hf_aeval : aeval α₀ f = 0 := minpoly.aeval (ZMod p) α₀
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  have hf_deg : f.natDegree = s := by
    let e : AdjoinRoot f →ₐ[ZMod p] k :=
      AdjoinRoot.liftAlgHom f (Algebra.ofId (ZMod p) k) α₀ hf_aeval
    have he_root : e (AdjoinRoot.root f) = α₀ :=
      AdjoinRoot.liftAlgHom_root f (Algebra.ofId (ZMod p) k) α₀ hf_aeval
    have he_inj : Function.Injective e := e.toRingHom.injective
    have he_surj : Function.Surjective e := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨0, map_zero e⟩
      · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hu (Units.mk0 y hy))
        rcases m with d | d
        · refine ⟨AdjoinRoot.root f ^ d, ?_⟩
          rw [map_pow, he_root]
          exact congrArg Units.val hm
        · refine ⟨(AdjoinRoot.root f)⁻¹ ^ (d + 1), ?_⟩
          rw [map_pow, map_inv₀, he_root, inv_pow]
          have hval := congrArg Units.val hm
          rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
            Units.val_mk0] at hval
          exact hval
    have hfin := LinearEquiv.finrank_eq (AlgEquiv.ofBijective e ⟨he_inj, he_surj⟩).toLinearEquiv
    rw [(AdjoinRoot.powerBasis' hf_monic).finrank, AdjoinRoot.powerBasis'_dim,
      GaloisField.finrank p (Nat.ne_of_gt hs)] at hfin
    exact hfin
  let ξ : TruncatedWittVector p n k := TruncatedWittVector.teichmuller α₀
  have hξ_pow : ξ ^ (p ^ s - 1) = 1 := by
    have hα_pow : α₀ ^ (p ^ s - 1) = 1 := by
      have hu_pow : u ^ (p ^ s - 1) = 1 := by
        rw [← hord_u]; exact pow_orderOf_eq_one u
      simpa [α₀, Units.ext_iff] using hu_pow
    dsimp only [ξ]
    rw [← map_pow, hα_pow, map_one]
  have hξ_ps : ξ ^ (p ^ s) = ξ := by
    have hps_eq : p ^ s = p ^ s - 1 + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_pow s p hp.out.pos)).symm
    rw [hps_eq, pow_succ, hξ_pow, one_mul]
  let HW : Polynomial (TruncatedWittVector p n k) :=
    ∏ j ∈ Finset.range s, (X - C (ξ ^ (p ^ j)))
  have hHW_monic : HW.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
  have hHW_deg : HW.natDegree = s := by
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _),
      Finset.sum_const_nat (fun j _ ↦ natDegree_X_sub_C _), Finset.card_range, mul_one]
  have hHW_frob : HW.map TruncatedWittVector.frobeniusEquiv.toRingHom = HW := by
    have hσξ : TruncatedWittVector.frobeniusEquiv ξ = ξ ^ p := by
      dsimp only [ξ]
      rw [TruncatedWittVector.frobeniusEquiv_def, TruncatedWittVector.mapEquiv_apply,
        TruncatedWittVector.map_teichmuller, ← map_pow]
      rfl
    have hterm : ∀ j : ℕ,
        (X - C (ξ ^ (p ^ j))).map TruncatedWittVector.frobeniusEquiv.toRingHom =
          X - C (ξ ^ (p ^ (j + 1))) := fun j ↦ by
      rw [Polynomial.map_sub, map_X, Polynomial.map_C, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, map_pow, hσξ, ← pow_mul, mul_comm p, ← pow_succ]
    have hrange : Finset.range s = Finset.range (s - 1 + 1) := by
      rw [Nat.sub_add_cancel hs]
    have h0 : (X - C ξ : Polynomial (TruncatedWittVector p n k)) = X - C (ξ ^ (p ^ 0)) := by
      simp
    dsimp only [HW]
    rw [Polynomial.map_prod]
    simp_rw [hterm]
    rw [hrange, Finset.prod_range_succ, Nat.sub_add_cancel hs, hξ_ps, h0,
      ← Finset.prod_range_succ' (fun j ↦ (X - C (ξ ^ (p ^ j)))) (s - 1), ← hrange]
  let ι := TruncatedWittVector.primeWittHom p n k
  have hι_inj : Function.Injective ι := TruncatedWittVector.primeWittHom_injective p n k
  have hcoeff_mem : ∀ i : ℕ, HW.coeff i ∈ ι.range := fun i ↦ by
    rw [TruncatedWittVector.range_primeWittHom_eq_frobeniusFixedSubring,
      TruncatedWittVector.mem_frobeniusFixedSubring_iff,
      ← TruncatedWittVector.frobeniusEquiv_apply]
    have hc := congrArg (fun P : Polynomial (TruncatedWittVector p n k) ↦ P.coeff i) hHW_frob
    simpa [coeff_map] using hc
  let h : Polynomial (ZMod (p ^ n)) :=
    ∑ i ∈ Finset.range (s + 1),
      monomial i (hcoeff_mem i).choose
  have hh_map : h.map ι = HW := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    rw [coeff_map]
    by_cases hi : i < s + 1
    · have hci : h.coeff i = (hcoeff_mem i).choose := by
        dsimp only [h]
        rw [finsetSum_coeff, Finset.sum_eq_single i]
        · rw [coeff_monomial_apply]
          split_ifs with h1
          · rfl
          · exact absurd rfl h1
        · intro j _ hji
          rw [coeff_monomial_apply]
          split_ifs with h1
          · exact absurd h1.symm hji
          · rfl
        · intro hnot
          exact absurd (Finset.mem_range.mpr hi) hnot
      rw [hci]
      exact (hcoeff_mem i).choose_spec
    · have hci : h.coeff i = 0 := by
        dsimp only [h]
        rw [finsetSum_coeff, Finset.sum_eq_zero]
        intro j hj
        rw [coeff_monomial_apply]
        split_ifs with h1
        · subst h1
          have hjlt := Finset.mem_range.mp hj
          omega
        · rfl
      have hHWi : HW.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hci, map_zero, hHWi]
  have hh_deg : h.natDegree = s := by
    rw [← natDegree_map_eq_of_injective hι_inj, hh_map, hHW_deg]
  have hh_monic : h.Monic := by
    rw [Monic, leadingCoeff, hh_deg]
    apply hι_inj
    have hc := congrArg (fun P : Polynomial (TruncatedWittVector p n k) ↦ P.coeff s) hh_map
    rw [coeff_map] at hc
    have hlead : HW.coeff s = HW.leadingCoeff := by
      dsimp only [leadingCoeff]
      congr 1
      exact hHW_deg.symm
    rw [hc, hlead, hHW_monic.leadingCoeff, map_one]
  let π₀ := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hn)) (ZMod p)
  have hcomp : (TruncatedWittVector.constantCoeff (p := p) (A := k) (n := n)).comp ι =
      (algebraMap (ZMod p) k).comp π₀ := by
    ext x
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
    simp
  have hbar_eq : h.map π₀ = f := by
    apply Polynomial.map_injective (algebraMap (ZMod p) k) (algebraMap (ZMod p) k).injective
    have h1 : (h.map π₀).map (algebraMap (ZMod p) k) =
        ∏ j ∈ Finset.range s, (X - C (α₀ ^ (p ^ j))) := by
      have hc := congrArg
        (Polynomial.map (TruncatedWittVector.constantCoeff (p := p) (A := k) (n := n))) hh_map
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map] at hc
      rw [hc]
      dsimp only [HW]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_sub, map_X, Polynomial.map_C, map_pow,
        TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.coeff_teichmuller_zero]
    have h2 : ∏ j ∈ Finset.range s, (X - C (α₀ ^ (p ^ j))) = f.map (algebraMap (ZMod p) k) := by
      have hdvd_f : (∏ j ∈ Finset.range s, (X - C (α₀ ^ (p ^ j)))) ∣
          f.map (algebraMap (ZMod p) k) := by
        refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ ?_
        · intro i hi j hj hij
          refine isCoprime_X_sub_C_of_unit_sub (Ne.isUnit (sub_ne_zero.mpr ?_))
          exact fun heq ↦ hij (pow_prime_pow_injective_on_range hs hord_u hi hj heq)
        · rw [dvd_iff_isRoot, IsRoot, eval_map, ← aeval_def]
          have hiter : aeval (α₀ ^ (p ^ j)) f = (aeval α₀ f) ^ (p ^ j) := by
            clear * - hp
            induction j with
            | zero => simp
            | succ j ih =>
              rw [pow_succ, pow_mul]
              have hmap : ∀ x : k, aeval (x ^ p) f = (aeval x f) ^ p := by
                intro x
                induction f using Polynomial.induction_on with
                | C a =>
                  simp only [aeval_C, ← map_pow, ZMod.pow_card]
                | add f₁ f₂ ih₁ ih₂ =>
                  rw [map_add, map_add, ih₁, ih₂, ← add_pow_char]
                | monomial m a ih_m =>
                  rw [show C a * X ^ (m + 1) = X * (C a * X ^ m) by ring]
                  simp only [map_mul, aeval_X, mul_pow, ih_m]
              rw [hmap, ih, ← pow_mul]
          rw [hiter, hf_aeval, zero_pow (pow_ne_zero j hp.out.ne_zero)]
      have hprod_monic : (∏ j ∈ Finset.range s, (X - C (α₀ ^ (p ^ j)))).Monic :=
        monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
      have hprod_deg : (∏ j ∈ Finset.range s, (X - C (α₀ ^ (p ^ j)))).natDegree = s := by
        rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _),
          Finset.sum_const_nat (fun j _ ↦ natDegree_X_sub_C _), Finset.card_range, mul_one]
      exact (eq_of_monic_of_dvd_of_natDegree_le hprod_monic (hf_monic.map _) hdvd_f
        (by rw [natDegree_map, hf_deg, hprod_deg])).symm
    exact h1.trans h2
  have hh_irred : IsBasicIrreducible p n h :=
    IsBasicIrreducible.of_monic_irreducible hn hh_monic (hbar_eq.symm ▸ hf_irred)
  have hh_prim : IsBasicPrimitive p n h := by
    refine (isBasicPrimitive_iff_orderOf_aeval hn hh_irred (hh_deg.symm ▸ hs) α₀
      (by simpa [π₀, hbar_eq] using hf_aeval)).mpr ⟨hα₀_ne, ?_⟩
    have hu_eq : Units.mk0 α₀ hα₀_ne = u := by
      ext
      rfl
    rw [hu_eq, hh_deg]
    exact hord_u
  have hh_dvd : h ∣ X ^ (p ^ s - 1) - 1 := by
    have hsub_coeff : ∀ u v : TruncatedWittVector p n k,
        (u - v).coeff 0 = u.coeff 0 - v.coeff 0 := fun u v ↦ by
      rw [← TruncatedWittVector.constantCoeff_apply, map_sub,
        TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.constantCoeff_apply]
    have hHW_dvd : HW ∣ (X ^ (p ^ s - 1) - 1 : Polynomial (TruncatedWittVector p n k)) := by
      refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ ?_
      · intro i hi j hj hij
        refine isCoprime_X_sub_C_of_unit_sub ?_
        rw [TruncatedWittVector.isUnit_iff_isUnit_coeff_zero, isUnit_iff_ne_zero,
          hsub_coeff, ← map_pow, ← map_pow,
          TruncatedWittVector.coeff_teichmuller_zero, TruncatedWittVector.coeff_teichmuller_zero]
        exact sub_ne_zero.mpr fun heq ↦
          hij (pow_prime_pow_injective_on_range hs hord_u hi hj heq)
      · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
          ← pow_mul, mul_comm (p ^ j), pow_mul, hξ_pow, one_pow, sub_self]
    have hmod_W :
        (X ^ (p ^ s - 1) - 1 : Polynomial (TruncatedWittVector p n k)) %ₘ (h.map ι) = 0 := by
      rw [modByMonic_eq_zero_iff_dvd (hh_monic.map ι), hh_map]
      exact hHW_dvd
    have hmod_map : ((X ^ (p ^ s - 1) - 1 : Polynomial (ZMod (p ^ n))) %ₘ h).map ι = 0 := by
      rw [Polynomial.map_modByMonic ι hh_monic, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_one]
      exact hmod_W
    have hmod0 : (X ^ (p ^ s - 1) - 1 : Polynomial (ZMod (p ^ n))) %ₘ h = 0 := by
      apply Polynomial.map_injective ι hι_inj
      rwa [Polynomial.map_zero]
    exact (modByMonic_eq_zero_iff_dvd hh_monic).mp hmod0
  exact ⟨h, hh_prim, hh_deg, hh_dvd⟩

/-- **Existence of monic basic irreducible polynomials**: for any prime `p` and integers
`n ≥ 1`, `s ≥ 1`, there exists a monic basic irreducible polynomial `h : Polynomial (ZMod (p ^ n))`
of degree `s`. -/
theorem exists_isBasicIrreducible {p : ℕ} [Fact p.Prime] {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    ∃ h : Polynomial (ZMod (p ^ n)), IsBasicIrreducible p n h ∧ h.natDegree = s := by
  obtain ⟨h, hh_prim, hh_deg, _⟩ := exists_isBasicPrimitive_dvd_X_pow_sub_one (p := p) hn hs
  exact ⟨h, hh_prim.isBasicIrreducible, hh_deg⟩

end Existence

end Polynomial

end PaperLib
