module

public import PaperLib.Algebra.KTheory.SteinbergGroup.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Unstable Steinberg Groups and Special Linear Groups over $\mathbb{F}_2$

Over the two-element field $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$, every Steinberg generator
$x_{ij}(r)$ is either $x_{ij}(0) = 1$ or the involution $x_{ij}(1)$. Consequently, group
homomorphisms out of `PaperLib.Algebra.KTheory.UnstableSteinbergGroup n (ZMod 2)` are completely
determined by
families of involutions `x hij` satisfying the non-chaining commutation relation and the type-`A`
Chevalley commutator relation (`liftModTwo`).

Sending `x_{ij}(r)` to the elementary transvection `transvection hij r` defines the canonical
surjective homomorphism `toSLModTwo n : St_n(\mathbb{F}_2) →* SL_n(\mathbb{F}_2)`. On the matrix
side, `SL_n(\mathbb{F}_2)` has trivial center for every `n`, has exact order
$\prod_{i=0}^{n-1} (2^n - 2^i)$, and is a simple group for all $n \ge 3$ (since
`SL_n(\mathbb{F}_2) ≃* PSL_n(\mathbb{F}_2)`). In particular,
$(2^n - 1) \mid |\mathrm{SL}_n(\mathbb{F}_2)|$ for $n \ge 1$, giving an arithmetic obstruction to
nontrivial homomorphisms from $\mathrm{SL}_n(\mathbb{F}_2)$ into alternating groups $A_m$ whenever
$(2^n - 1) \nmid m!$.

For $n \ge 3$, a constructive Weyl-element representation `Perm (Fin n) →* St_n(\mathbb{F}_2)` and
the Bruhat decomposition `St_n(\mathbb{F}_2) = \bigcup_{\sigma \in S_n} U_\sigma^- w_\sigma U`
yield the sharp cardinality bound $|\mathrm{St}_n(\mathbb{F}_2)| \le |\mathrm{SL}_n(\mathbb{F}_2)|$,
proving that `toSLModTwo n` is a group isomorphism `St_n(\mathbb{F}_2) ≃* SL_n(\mathbb{F}_2)`.
At $n = 2$, by contrast, `toSLModTwo 2` fails to be injective because $(x_{01} x_{10})^3 \neq 1$ in
$\mathrm{St}_2(\mathbb{F}_2) \cong D_\infty$.

## Main declarations

- `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSLModTwo`,
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSLModTwo_gen`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSLModTwo_surjective`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.liftModTwo`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.liftModTwo_gen_one`:
  canonical surjection `St_n(\mathbb{F}_2) →* SL_n(\mathbb{F}_2)` and simplified universal
  property over $\mathbb{F}_2$.
- `Matrix.SpecialLinearGroup.center_eq_bot_modTwo`,
  `Matrix.SpecialLinearGroup.isSimpleGroup_modTwo`, `Matrix.SpecialLinearGroup.card_modTwo`,
  `Matrix.SpecialLinearGroup.card_modTwo_three`, `Matrix.SpecialLinearGroup.card_modTwo_four`,
  `Matrix.SpecialLinearGroup.pow_sub_one_dvd_card_modTwo`,
  `Matrix.SpecialLinearGroup.thirtyOne_dvd_card_modTwo_five`,
  `Matrix.SpecialLinearGroup.hom_modTwo_eq_one_of_card_not_dvd`,
  `Matrix.SpecialLinearGroup.hom_modTwo_to_alternating_eq_one`: center, simplicity for $n \ge 3$,
  exact order, divisibility, and homomorphism obstructions for $\mathrm{SL}_n(\mathbb{F}_2)$.
- `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSLModTwo_injective`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSLModTwoEquiv`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSLModTwoEquiv_apply`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.isSimpleGroup_unstableSteinbergGroup_modTwo`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.card_unstableSteinbergGroup_modTwo`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.not_injective_toSLModTwo_two`: isomorphism
  `St_n(\mathbb{F}_2) ≃* SL_n(\mathbb{F}_2)` for $n \ge 3$, simplicity and cardinality of
  `St_n(\mathbb{F}_2)`, and non-injectivity witness at $n = 2$.

## References

* Reemon Spector, *On the Smallest Non-trivial Action of SAut(Fn) for Small n*, arXiv:2108.13152
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped commutatorElement

namespace PaperLib.Algebra.KTheory.UnstableSteinbergGroup

/-! ## Canonical surjection and universal property over $\mathbb{F}_2$ -/

/-- Canonical homomorphism `St_n(𝔽₂) →* SL_n(𝔽₂)` sending each Steinberg generator `gen hij r`
to the elementary transvection `Matrix.SpecialLinearGroup.transvection hij r`. -/
def toSLModTwo (n : ℕ) :
    UnstableSteinbergGroup n (ZMod 2) →* Matrix.SpecialLinearGroup (Fin n) (ZMod 2) :=
  IndexedSteinbergGroup.lift (fun {_ _} hij r ↦ Matrix.SpecialLinearGroup.transvection hij r)
    (fun hij r s ↦ (Matrix.SpecialLinearGroup.transvection_add hij r s).symm)
    (fun hij hkl hjk hil r s ↦
      Matrix.SpecialLinearGroup.commute_transvection hij hkl hjk hil.symm r s)
    (fun hij hjk hik r s ↦
      Matrix.SpecialLinearGroup.commutatorElement_transvection hij hjk hik r s)

/-- `toSLModTwo n` sends an elementary generator `gen hij r` to `transvection hij r`. -/
@[simp]
theorem toSLModTwo_gen {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ZMod 2) :
    toSLModTwo n (IndexedSteinbergGroup.gen hij r) =
      Matrix.SpecialLinearGroup.transvection hij r :=
  IndexedSteinbergGroup.lift_gen
    (x := fun {_ _} hij r ↦ Matrix.SpecialLinearGroup.transvection hij r)
    (h_add := fun hij r s ↦ (Matrix.SpecialLinearGroup.transvection_add hij r s).symm)
    (h_comm := fun hij hkl hjk hil r s ↦
      Matrix.SpecialLinearGroup.commute_transvection hij hkl hjk hil.symm r s)
    (h_chevalley := fun hij hjk hik r s ↦
      Matrix.SpecialLinearGroup.commutatorElement_transvection hij hjk hik r s)
    hij r

/-- The canonical homomorphism `toSLModTwo n : St_n(𝔽₂) →* SL_n(𝔽₂)` is surjective. -/
theorem toSLModTwo_surjective (n : ℕ) : Function.Surjective (toSLModTwo n) := by
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field
      (ι := Fin n) (K := ZMod 2),
    Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩; refine ⟨IndexedSteinbergGroup.gen t.hij t.c, ?_⟩
  rw [toSLModTwo_gen, Matrix.TransvectionStruct.toSpecialLinearGroup_mk]

/-- Universal property of `UnstableSteinbergGroup n (ZMod 2)`: any family of involutions `x hij`
satisfying the non-chaining commutation relation and the Chevalley relation extends uniquely to a
homomorphism `UnstableSteinbergGroup n (ZMod 2) →* G` sending `gen hij 1` to `x hij`. -/
def liftModTwo {n : ℕ} {G : Type*} [Group G] (x : ∀ {i j : Fin n}, i ≠ j → G)
    (h_sq : ∀ {i j : Fin n} (hij : i ≠ j), x hij * x hij = 1)
    (h_comm : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → Commute (x hij) (x hkl))
    (h_chevalley : ∀ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      ⁅x hij, x hjk⁆ = x hik) :
    UnstableSteinbergGroup n (ZMod 2) →* G :=
  IndexedSteinbergGroup.lift (fun {_ _} hij r ↦ if r = 0 then 1 else x hij)
    (fun hij r s ↦ by
      have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases hz r with rfl | rfl <;> rcases hz s with rfl | rfl <;> simp [h10, h11, h_sq hij])
    (fun hij hkl hjk hil r s ↦ by
      have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases hz r with rfl | rfl <;> rcases hz s with rfl | rfl <;>
        simp [h10, h_comm hij hkl hjk hil])
    (fun hij hjk hik r s ↦ by
      have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases hz r with rfl | rfl <;> rcases hz s with rfl | rfl <;>
        simp [h10, h_chevalley hij hjk hik])

/-- Evaluation of `liftModTwo` on an arbitrary elementary generator `gen hij r`. -/
theorem liftModTwo_gen {n : ℕ} {G : Type*} [Group G] (x : ∀ {i j : Fin n}, i ≠ j → G)
    (h_sq : ∀ {i j : Fin n} (hij : i ≠ j), x hij * x hij = 1)
    (h_comm : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → Commute (x hij) (x hkl))
    (h_chevalley : ∀ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      ⁅x hij, x hjk⁆ = x hik)
    {i j : Fin n} (hij : i ≠ j) (r : ZMod 2) :
    liftModTwo x h_sq h_comm h_chevalley (IndexedSteinbergGroup.gen hij r) =
      if r = 0 then 1 else x hij :=
  IndexedSteinbergGroup.lift_gen hij r

/-- `liftModTwo` sends `gen hij 1` to `x hij`. -/
@[simp]
theorem liftModTwo_gen_one {n : ℕ} {G : Type*} [Group G] (x : ∀ {i j : Fin n}, i ≠ j → G)
    (h_sq : ∀ {i j : Fin n} (hij : i ≠ j), x hij * x hij = 1)
    (h_comm : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → Commute (x hij) (x hkl))
    (h_chevalley : ∀ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      ⁅x hij, x hjk⁆ = x hik)
    {i j : Fin n} (hij : i ≠ j) :
    liftModTwo x h_sq h_comm h_chevalley (IndexedSteinbergGroup.gen hij 1) = x hij := by
  rw [liftModTwo_gen, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]

end PaperLib.Algebra.KTheory.UnstableSteinbergGroup

namespace Matrix.SpecialLinearGroup

/-! ## Structure, cardinality, and simplicity of `SL (Fin n) (ZMod 2)` -/

/-- The center of `SL_n(𝔽₂)` is trivial for every `n : ℕ`. -/
theorem center_eq_bot_modTwo (n : ℕ) :
    Subgroup.center (SpecialLinearGroup (Fin n) (ZMod 2)) = ⊥ := by
  rcases n with _ | m
  · exact center_eq_bot_of_subsingleton
  · rw [eq_bot_iff]; intro A hA; rw [Subgroup.mem_bot]
    obtain ⟨r, hr_pow, hr_eq⟩ := mem_center_iff.mp hA
    have hr1 : r = 1 := by
      by_contra hr; have hr0 : r = 0 := (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) r hr
      subst hr0; simp [Fintype.card_fin] at hr_pow
    subst hr1; ext i j; rw [← hr_eq]; simp

/-- For `n ≥ 3`, `SL_n(𝔽₂)` is a simple group. -/
theorem isSimpleGroup_modTwo {n : ℕ} (hn : 3 ≤ n) :
    IsSimpleGroup (SpecialLinearGroup (Fin n) (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpsl : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin n) (ZMod 2)) :=
    ProjectiveSpecialLinearGroup.isSimpleGroup_of_three_le_card (by simpa using hn)
  exact (QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.quotientMulEquivOfEq (center_eq_bot_modTwo n).symm)).isSimpleGroup

/-- Exact cardinality of `SL_n(𝔽₂)`: `|SL_n(𝔽₂)| = ∏_{i < n} (2^n - 2^i)`. -/
theorem card_modTwo (n : ℕ) :
    Nat.card (SpecialLinearGroup (Fin n) (ZMod 2)) = ∏ i : Fin n, (2 ^ n - 2 ^ i.val) := by
  rcases n with _ | m
  · have : Unique (SpecialLinearGroup (Fin 0) (ZMod 2)) := ⟨⟨1⟩, fun A ↦ Subsingleton.elim A 1⟩
    simp
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [card_SL, card_GL_field, Nat.card_unique, Nat.div_one, ZMod.card]

/-- `|SL_3(𝔽₂)| = 168`. -/
theorem card_modTwo_three : Nat.card (SpecialLinearGroup (Fin 3) (ZMod 2)) = 168 := by
  rw [card_modTwo]; decide

/-- `|SL_4(𝔽₂)| = 20160`. -/
theorem card_modTwo_four : Nat.card (SpecialLinearGroup (Fin 4) (ZMod 2)) = 20160 := by
  rw [card_modTwo]; decide

/-- For `n ≥ 1`, `2^n - 1` divides `|SL_n(𝔽₂)|`. -/
theorem pow_sub_one_dvd_card_modTwo {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ n - 1) ∣ Nat.card (SpecialLinearGroup (Fin n) (ZMod 2)) := by
  have : NeZero n := ⟨by omega⟩; rw [card_modTwo]
  refine ⟨∏ i ∈ Finset.univ.erase (0 : Fin n), (2 ^ n - 2 ^ i.val), ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ 2 ^ n - 2 ^ i.val)
    (Finset.mem_univ (0 : Fin n))]; simp

/-- `31` divides `|SL_5(𝔽₂)|`. -/
theorem thirtyOne_dvd_card_modTwo_five :
    31 ∣ Nat.card (SpecialLinearGroup (Fin 5) (ZMod 2)) := by
  simpa using pow_sub_one_dvd_card_modTwo (n := 5) (by omega)

private lemma trivial_hom_of_simple_card_not_dvd {G H : Type*} [Group G] [Group H]
    [IsSimpleGroup G] {d : ℕ} (hd : d ∣ Nat.card G)
    (hndvd : ¬ d ∣ Nat.card H) (φ : G →* H) : φ = 1 := by
  rcases Subgroup.Normal.eq_bot_or_eq_top φ.ker with hker | hker
  · exfalso; have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun x hx ↦ by
      rw [← Subgroup.mem_bot, ← hker]; exact hx
    have hbij : Function.Bijective φ.rangeRestrict :=
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    have hcard_range := Nat.card_congr (Equiv.ofBijective _ hbij)
    exact hndvd (hd.trans (hcard_range ▸ Subgroup.card_subgroup_dvd_card φ.range))
  · ext g; have hg : g ∈ φ.ker := hker ▸ Subgroup.mem_top g; simpa using hg

/-- If `3 ≤ n` and `d ∣ |SL_n(𝔽₂)|` does not divide `Nat.card H`, every homomorphism
`SL_n(𝔽₂) →* H` is trivial. -/
theorem hom_modTwo_eq_one_of_card_not_dvd {n : ℕ} (hn : 3 ≤ n) {H : Type*} [Group H] {d : ℕ}
    (hd : d ∣ Nat.card (SpecialLinearGroup (Fin n) (ZMod 2))) (hndvd : ¬ d ∣ Nat.card H)
    (φ : SpecialLinearGroup (Fin n) (ZMod 2) →* H) : φ = 1 :=
  have := isSimpleGroup_modTwo hn; trivial_hom_of_simple_card_not_dvd hd hndvd φ

/-- If `3 ≤ n` and `(2^n - 1) ∤ m!`, every homomorphism `SL_n(𝔽₂) →* alternatingGroup (Fin m)`
is trivial. -/
theorem hom_modTwo_to_alternating_eq_one {n m : ℕ} (hn : 3 ≤ n)
    (hndvd : ¬ (2 ^ n - 1) ∣ Nat.factorial m)
    (φ : SpecialLinearGroup (Fin n) (ZMod 2) →* alternatingGroup (Fin m)) : φ = 1 := by
  have hd := pow_sub_one_dvd_card_modTwo (n := n) (by omega)
  have hdvd_perm : Nat.card (alternatingGroup (Fin m)) ∣ Nat.factorial m := by
    have h := Subgroup.card_subgroup_dvd_card (alternatingGroup (Fin m))
    rwa [Nat.card_perm, Nat.card_fin] at h
  exact hom_modTwo_eq_one_of_card_not_dvd hn hd (fun h ↦ hndvd (h.trans hdvd_perm)) φ

/-- Every homomorphism from `SL_5(𝔽₂)` to `alternatingGroup (Fin m)` with `m ≤ 30` is trivial. -/
theorem hom_modTwo_five_to_alternating_eq_one {m : ℕ} (hm : m ≤ 30)
    (φ : SpecialLinearGroup (Fin 5) (ZMod 2) →* alternatingGroup (Fin m)) : φ = 1 := by
  refine hom_modTwo_to_alternating_eq_one (n := 5) (by omega) ?_ φ
  have h31 : Nat.Prime 31 := by decide
  rw [show 2 ^ 5 - 1 = 31 by decide, h31.dvd_factorial]; omega

end Matrix.SpecialLinearGroup

namespace PaperLib.Algebra.KTheory.UnstableSteinbergGroup

/-! ## Bruhat decomposition and unstable Steinberg isomorphism over $\mathbb{F}_2$ ($n \ge 3$) -/

private def xGen {n : ℕ} {i j : Fin n} (hij : i ≠ j) : UnstableSteinbergGroup n (ZMod 2) :=
  IndexedSteinbergGroup.gen hij (1 : ZMod 2)

private lemma xGen_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) : xGen hij * xGen hij = 1 := by
  rw [xGen, IndexedSteinbergGroup.gen_mul_gen, show (1 : ZMod 2) + 1 = 0 by decide,
    IndexedSteinbergGroup.gen_zero]

private lemma xGen_inv {n : ℕ} {i j : Fin n} (hij : i ≠ j) : (xGen hij)⁻¹ = xGen hij :=
  inv_eq_of_mul_eq_one_right (xGen_mul_self hij)

private lemma xGen_comm {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hil : i ≠ l) : Commute (xGen hij) (xGen hkl) :=
  IndexedSteinbergGroup.commute_gen hij hkl hjk hil 1 1

private lemma xGen_commutator {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : ⁅xGen hij, xGen hjk⁆ = xGen hik := by
  change ⁅IndexedSteinbergGroup.gen hij (1 : ZMod 2),
    IndexedSteinbergGroup.gen hjk (1 : ZMod 2)⁆ = IndexedSteinbergGroup.gen hik (1 : ZMod 2)
  rw [IndexedSteinbergGroup.commutatorElement_gen hij hjk hik, one_mul]

private lemma xGen_conj_left {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    xGen hij * xGen hjk * xGen hij = xGen hik * xGen hjk := by
  have hc : xGen hij * xGen hjk * xGen hij * xGen hjk = xGen hik := by
    have h := xGen_commutator hij hjk hik
    rwa [commutatorElement_def, xGen_inv hij, xGen_inv hjk] at h
  calc xGen hij * xGen hjk * xGen hij
      = (xGen hij * xGen hjk * xGen hij * xGen hjk) * xGen hjk := by
        rw [mul_assoc (xGen hij * xGen hjk * xGen hij), xGen_mul_self hjk, mul_one]
    _ = xGen hik * xGen hjk := by rw [hc]

private lemma xGen_conj_right {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    xGen hjk * xGen hij * xGen hjk = xGen hik * xGen hij := by
  have hcinv : xGen hjk * xGen hij * xGen hjk * xGen hij = xGen hik := by
    have h : (⁅xGen hij, xGen hjk⁆)⁻¹ = xGen hik := by rw [xGen_commutator hij hjk hik, xGen_inv]
    simpa [commutatorElement_def, xGen_inv hij, xGen_inv hjk, mul_assoc] using h
  calc xGen hjk * xGen hij * xGen hjk
      = (xGen hjk * xGen hij * xGen hjk * xGen hij) * xGen hij := by
        rw [mul_assoc (xGen hjk * xGen hij * xGen hjk), xGen_mul_self hij, mul_one]
    _ = xGen hik * xGen hij := by rw [hcinv]

private def wGen {n : ℕ} {i j : Fin n} (hij : i ≠ j) : UnstableSteinbergGroup n (ZMod 2) :=
  xGen hij * xGen hij.symm * xGen hij

private lemma wGen_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) : wGen hij * wGen hij = 1 := by
  calc wGen hij * wGen hij
      = xGen hij * xGen hij.symm * (xGen hij * xGen hij) * xGen hij.symm * xGen hij := by
        simp only [wGen, mul_assoc]
    _ = xGen hij * (xGen hij.symm * xGen hij.symm) * xGen hij := by
        rw [xGen_mul_self hij, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [xGen_mul_self hij.symm, mul_one, xGen_mul_self hij]

private lemma wGen_inv {n : ℕ} {i j : Fin n} (hij : i ≠ j) : (wGen hij)⁻¹ = wGen hij :=
  inv_eq_of_mul_eq_one_right (wGen_mul_self hij)

private lemma exists_third_ne {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra h; push Not at h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun k _ ↦
    if hki : k = i then by simp [hki] else by simp [h k hki]
  have hcard : n ≤ ({i, j} : Finset (Fin n)).card := by simpa using Finset.card_le_card hsub
  have hle2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two; omega

private lemma wGen_conj_xGen_left_ne {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : wGen hij * xGen hik * wGen hij = xGen hjk := by
  have hx {a b : Fin n} (hab : a ≠ b) (u) : MulAut.conj (xGen hab) u = xGen hab * u * xGen hab := by
    simp [MulAut.conj_apply, xGen_inv hab]
  have h1 : MulAut.conj (xGen hij) (xGen hik) = xGen hik := by
    rw [hx, (xGen_comm hij hik hij.symm hik).eq, mul_assoc, xGen_mul_self hij, mul_one]
  have h2 : MulAut.conj (xGen hij.symm) (xGen hik) = xGen hjk * xGen hik := by
    rw [hx]; exact xGen_conj_left hij.symm hik hjk
  have h3 : MulAut.conj (xGen hij) (xGen hjk) = xGen hik * xGen hjk := by
    rw [hx]; exact xGen_conj_left hij hjk hik
  have hw : MulAut.conj (wGen hij) (xGen hik) = wGen hij * xGen hik * wGen hij := by
    simp [MulAut.conj_apply, wGen_inv hij]
  have hsplit : wGen hij = xGen hij * xGen hij.symm * xGen hij := rfl
  rw [← hw, hsplit, map_mul, map_mul]; dsimp only [MulAut.mul_apply]
  rw [h1, h2, map_mul, h3, h1, (xGen_comm hik hjk hjk.symm hik).eq, mul_assoc,
    xGen_mul_self hik, mul_one]

private lemma wGen_conj_xGen_right_ne {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : wGen hij * xGen hkj * wGen hij = xGen hki := by
  have hx {a b : Fin n} (hab : a ≠ b) (u) : MulAut.conj (xGen hab) u = xGen hab * u * xGen hab := by
    simp [MulAut.conj_apply, xGen_inv hab]
  have h1 : MulAut.conj (xGen hij) (xGen hkj) = xGen hkj := by
    rw [hx, (xGen_comm hij hkj hkj.symm hij).eq, mul_assoc, xGen_mul_self hij, mul_one]
  have h2 : MulAut.conj (xGen hij.symm) (xGen hkj) = xGen hki * xGen hkj := by
    rw [hx]; exact xGen_conj_right hkj hij.symm hki
  have h3 : MulAut.conj (xGen hij) (xGen hki) = xGen hkj * xGen hki := by
    rw [hx]; exact xGen_conj_right hki hij hkj
  have hw : MulAut.conj (wGen hij) (xGen hkj) = wGen hij * xGen hkj * wGen hij := by
    simp [MulAut.conj_apply, wGen_inv hij]
  have hsplit : wGen hij = xGen hij * xGen hij.symm * xGen hij := rfl
  rw [← hw, hsplit, map_mul, map_mul]; dsimp only [MulAut.mul_apply]
  rw [h1, h2, map_mul, h3, h1, (xGen_comm hkj hki hkj.symm hki).eq, mul_assoc,
    xGen_mul_self hkj, mul_one]

private lemma wGen_conj_xGen_self {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    wGen hij * xGen hij * wGen hij = xGen hij.symm := by
  obtain ⟨k, hki, hkj⟩ := exists_third_ne hn i j
  have hw (u) : MulAut.conj (wGen hij) u = wGen hij * u * wGen hij := by
    simp [MulAut.conj_apply, wGen_inv hij]
  rw [← hw (xGen hij), ← xGen_commutator hki.symm hkj hij, map_commutatorElement, hw, hw,
    wGen_conj_xGen_left_ne hij hki.symm hkj.symm, wGen_conj_xGen_right_ne hij hki hkj,
    xGen_commutator hkj.symm hki hij.symm]

private lemma wGen_symm {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    wGen hij = wGen hij.symm := by
  have h2 : wGen hij * xGen hij = xGen hij.symm * wGen hij := by
    calc wGen hij * xGen hij = (wGen hij * xGen hij * wGen hij) * wGen hij := by
          rw [mul_assoc, wGen_mul_self hij, mul_one]
      _ = xGen hij.symm * wGen hij := by rw [wGen_conj_xGen_self hn hij]
  have h3 : xGen hij * xGen hij.symm = xGen hij.symm * wGen hij := by
    simpa [wGen, mul_assoc, xGen_mul_self hij] using h2
  calc wGen hij = (xGen hij * xGen hij.symm) * xGen hij := rfl
    _ = (xGen hij.symm * wGen hij) * xGen hij := by rw [h3]
    _ = xGen hij.symm * xGen hij * xGen hij.symm := by
        simp only [wGen, mul_assoc, xGen_mul_self hij, mul_one]

private lemma wGen_conj_xGen {n : ℕ} (hn : 3 ≤ n) {i j a b : Fin n}
    (hij : i ≠ j) (hab : a ≠ b) :
    wGen hij * xGen hab * wGen hij = xGen ((Equiv.swap i j).injective.ne hab) := by
  have hcongr {i' j' : Fin n} (hi' : i' = Equiv.swap i j a) (hj' : j' = Equiv.swap i j b)
      (hi'j' : i' ≠ j') : xGen hi'j' = xGen ((Equiv.swap i j).injective.ne hab) :=
    IndexedSteinbergGroup.gen_congr hi' hj' hi'j' _ 1
  by_cases hai : a = i
  · subst hai; by_cases hbj : b = j
    · subst hbj; exact (wGen_conj_xGen_self hn hij).trans
        (hcongr (Equiv.swap_apply_left a b).symm (Equiv.swap_apply_right a b).symm _)
    · exact (wGen_conj_xGen_left_ne hij hab (Ne.symm hbj)).trans (hcongr
        (Equiv.swap_apply_left a j).symm (Equiv.swap_apply_of_ne_of_ne hab.symm hbj).symm _)
  · by_cases haj : a = j
    · subst haj; by_cases hbi : b = i
      · subst hbi; rw [wGen_symm hn hij]; exact (wGen_conj_xGen_self hn hij.symm).trans
          (hcongr (Equiv.swap_apply_right b a).symm (Equiv.swap_apply_left b a).symm _)
      · rw [wGen_symm hn hij]; exact (wGen_conj_xGen_left_ne hij.symm hab (Ne.symm hbi)).trans
          (hcongr (Equiv.swap_apply_right i a).symm
            (Equiv.swap_apply_of_ne_of_ne hbi hab.symm).symm _)
    · by_cases hbi : b = i
      · subst hbi; rw [wGen_symm hn hij]
        exact (wGen_conj_xGen_right_ne hij.symm haj hai).trans (hcongr
          (Equiv.swap_apply_of_ne_of_ne hai haj).symm (Equiv.swap_apply_left b j).symm _)
      · by_cases hbj : b = j
        · subst hbj; exact (wGen_conj_xGen_right_ne hij hai haj).trans (hcongr
            (Equiv.swap_apply_of_ne_of_ne hai haj).symm (Equiv.swap_apply_right i b).symm _)
        · have h1 : MulAut.conj (xGen hij) (xGen hab) = xGen hab := by
            rw [MulAut.conj_apply, xGen_inv hij, (xGen_comm hij hab (Ne.symm haj) (Ne.symm hbi)).eq,
              mul_assoc, xGen_mul_self hij, mul_one]
          have h2 : MulAut.conj (xGen hij.symm) (xGen hab) = xGen hab := by
            rw [MulAut.conj_apply, xGen_inv hij.symm,
              (xGen_comm hij.symm hab (Ne.symm hai) (Ne.symm hbj)).eq, mul_assoc,
              xGen_mul_self hij.symm, mul_one]
          have hnoop : wGen hij * xGen hab * wGen hij = xGen hab := by
            have hw : MulAut.conj (wGen hij) (xGen hab) = wGen hij * xGen hab * wGen hij := by
              simp [MulAut.conj_apply, wGen_inv hij]
            have hsplit : wGen hij = xGen hij * xGen hij.symm * xGen hij := rfl
            rw [← hw, hsplit, map_mul, map_mul]; dsimp only [MulAut.mul_apply]; rw [h1, h2, h1]
          exact hnoop.trans (hcongr (Equiv.swap_apply_of_ne_of_ne hai haj).symm
            (Equiv.swap_apply_of_ne_of_ne hbi hbj).symm _)

private lemma wGen_congr {n : ℕ} {i i' j j' : Fin n} (hi : i = i') (hj : j = j')
    (hij : i ≠ j) (hi'j' : i' ≠ j') : wGen hij = wGen hi'j' := by subst hi; subst hj; rfl

private lemma wGen_conj_wGen {n : ℕ} (hn : 3 ≤ n) {i j a b : Fin n}
    (hij : i ≠ j) (hab : a ≠ b) :
    wGen hij * wGen hab * wGen hij = wGen ((Equiv.swap i j).injective.ne hab) := by
  have hm (u) : MulAut.conj (wGen hij) u = wGen hij * u * wGen hij := by
    simp [MulAut.conj_apply, wGen_inv hij]
  have hsplit : wGen hab = xGen hab * xGen hab.symm * xGen hab := rfl
  rw [← hm (wGen hab), hsplit, map_mul, map_mul, hm, hm, wGen_conj_xGen hn hij hab,
    wGen_conj_xGen hn hij hab.symm]; rfl

/-! ### Weyl-group homomorphism `Equiv.Perm (Fin n) →* UnstableSteinbergGroup n (ZMod 2)` -/

private def extendSuccPerm {m : ℕ} : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) where
  toFun e := Equiv.Perm.decomposeFin.symm (0, e)
  map_one' := by ext i; cases i using Fin.cases <;> simp
  map_mul' e₁ e₂ := by ext i; cases i using Fin.cases <;> simp

@[simp]
private lemma extendSuccPerm_zero {m : ℕ} (e : Equiv.Perm (Fin m)) :
    extendSuccPerm e 0 = 0 := by simp [extendSuccPerm]

@[simp]
private lemma extendSuccPerm_succ {m : ℕ} (e : Equiv.Perm (Fin m)) (i : Fin m) :
    extendSuccPerm e i.succ = (e i).succ := by simp [extendSuccPerm]

private lemma extendSuccPerm_swap {m : ℕ} (i j : Fin m) :
    extendSuccPerm (Equiv.swap i j) = Equiv.swap i.succ j.succ := by
  ext x; cases x using Fin.cases with
  | zero =>
    simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
  | succ y => simp only [extendSuccPerm_succ, Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl

private lemma decomposeFin_symm_eq_swap_mul_extendSucc {m : ℕ} (p : Fin (m + 1))
    (e : Equiv.Perm (Fin m)) :
    Equiv.Perm.decomposeFin.symm (p, e) = Equiv.swap 0 p * extendSuccPerm e := by
  ext x; cases x using Fin.cases <;> simp [extendSuccPerm]

private lemma permLiftAux_congr {m : ℕ} {G : Type*} (w : ∀ {i j : Fin m}, i ≠ j → G)
    {i i' j j' : Fin m} (hi : i = i') (hj : j = j') (hij : i ≠ j) (hi'j' : i' ≠ j') :
    w hij = w hi'j' := by subst hi; subst hj; rfl

private lemma swap0_mul_swap0 {m : ℕ} {b p : Fin (m + 1)} (hb : 0 ≠ b) (hp : p ≠ 0) (hpb : p ≠ b) :
    Equiv.swap 0 b * Equiv.swap 0 p = Equiv.swap 0 p * Equiv.swap p b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

private lemma swap_mul_swap0_eq {m : ℕ} {a b p : Fin (m + 1)} (ha : a ≠ 0) (hb : b ≠ 0) :
    Equiv.swap a b * Equiv.swap 0 p = Equiv.swap 0 (Equiv.swap a b p) * Equiv.swap a b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

private def permLiftSpec : (m : ℕ) → {G : Type*} → [Group G] →
    (w : ∀ {i j : Fin m}, i ≠ j → G) →
    (∀ {i j : Fin m} (hij : i ≠ j), w hij = w hij.symm) →
    (∀ {i j : Fin m} (hij : i ≠ j), w hij * w hij = 1) →
    (∀ {i j a b : Fin m} (hij : i ≠ j) (hab : a ≠ b),
      w hij * w hab * w hij = w ((Equiv.swap i j).injective.ne hab)) →
    { φ : Equiv.Perm (Fin m) →* G //
      ∀ {i j : Fin m} (hij : i ≠ j), φ (Equiv.swap i j) = w hij }
  | 0, _, _, _, _, _, _ => ⟨1, fun {i} _ _ ↦ Fin.elim0 i⟩
  | m + 1, G, _, w, h_symm, h_sq, h_conj => by
    let w' : ∀ {i j : Fin m}, i ≠ j → G := fun {i j} hij ↦ w ((Fin.succ_injective m).ne hij)
    have h'_conj : ∀ {i j a b : Fin m} (hij : i ≠ j) (hab : a ≠ b),
        w' hij * w' hab * w' hij = w' ((Equiv.swap i j).injective.ne hab) := by
      intro i j a b hij hab
      have hsub := h_conj ((Fin.succ_injective m).ne hij) ((Fin.succ_injective m).ne hab)
      have hswap (k : Fin m) : Equiv.swap i.succ j.succ k.succ = (Equiv.swap i j k).succ := by
        simp only [Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl
      exact hsub.trans (permLiftAux_congr w (hswap a) (hswap b) _ _)
    obtain ⟨φ', hφ'⟩ := permLiftSpec m w' (fun h ↦ h_symm _) (fun h ↦ h_sq _) h'_conj
    let w0 : Fin (m + 1) → G := fun p ↦ if h : (0 : Fin (m + 1)) = p then 1 else w h
    have hw0_zero : w0 0 = 1 := by simp [w0]
    have hw0_ne {p : Fin (m + 1)} (hp : 0 ≠ p) : w0 p = w hp := dite_eq_right hp
    let f : Equiv.Perm (Fin (m + 1)) → G :=
      fun σ ↦ w0 (Equiv.Perm.decomposeFin σ).1 * φ' (Equiv.Perm.decomposeFin σ).2
    have hf_decomp (p : Fin (m + 1)) (e : Equiv.Perm (Fin m)) :
        f (Equiv.swap 0 p * extendSuccPerm e) = w0 p * φ' e := by
      simp [f, ← decomposeFin_symm_eq_swap_mul_extendSucc]
    have hconj_mul {a b c d : Fin (m + 1)} (hab : a ≠ b) (hcd : c ≠ d) {c' d' : Fin (m + 1)}
        (hc' : c' = Equiv.swap a b c) (hd' : d' = Equiv.swap a b d) (hc'd' : c' ≠ d') :
        w hab * w hcd = w hc'd' * w hab := by
      calc w hab * w hcd = (w hab * w hcd * w hab) * w hab := by rw [mul_assoc, h_sq hab, mul_one]
        _ = w hc'd' * w hab := by
            rw [h_conj hab hcd, permLiftAux_congr w hc'.symm hd'.symm _ hc'd']
    have hf_swap0 {b : Fin (m + 1)} (hb : (0 : Fin (m + 1)) ≠ b) (σ : Equiv.Perm (Fin (m + 1))) :
        f (Equiv.swap 0 b * σ) = w hb * f σ := by
      obtain ⟨p, e, hpe⟩ : ∃ p e, Equiv.Perm.decomposeFin σ = (p, e) := ⟨_, _, rfl⟩
      have hσ : σ = Equiv.swap 0 p * extendSuccPerm e := by
        rw [← decomposeFin_symm_eq_swap_mul_extendSucc, ← hpe,
          Equiv.Perm.decomposeFin.symm_apply_apply]
      rw [hσ, hf_decomp p e]
      by_cases hp0 : p = 0
      · subst hp0; rw [show Equiv.swap 0 b * (Equiv.swap 0 0 * extendSuccPerm e) =
          Equiv.swap 0 b * extendSuccPerm e by ext x; simp, hf_decomp b e,
          hw0_zero, hw0_ne hb, one_mul]
      · by_cases hpb : p = b
        · subst hpb; rw [show Equiv.swap 0 p * (Equiv.swap 0 p * extendSuccPerm e) =
            Equiv.swap 0 0 * extendSuccPerm e by ext x; simp,
            hf_decomp 0 e, hw0_zero, hw0_ne hb, ← mul_assoc, h_sq hb, one_mul]
        · obtain ⟨p', rfl⟩ := Fin.exists_succ_eq.mpr hp0
          obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb.symm
          have hp'b' : p' ≠ b' := fun h ↦ hpb (congrArg Fin.succ h)
          have hperm : Equiv.swap 0 b'.succ * (Equiv.swap 0 p'.succ * extendSuccPerm e) =
              Equiv.swap 0 p'.succ * extendSuccPerm (Equiv.swap p' b' * e) := by
            rw [map_mul, extendSuccPerm_swap, ← mul_assoc, ← mul_assoc, swap0_mul_swap0 hb hp0 hpb,
              mul_assoc]
          rw [hperm, hf_decomp p'.succ (Equiv.swap p' b' * e), map_mul, hφ' hp'b',
            hw0_ne (Fin.succ_ne_zero p').symm, ← mul_assoc, ← mul_assoc]
          exact congrArg (· * φ' e) (hconj_mul (Fin.succ_ne_zero p').symm
            ((Fin.succ_injective m).ne hp'b') (Equiv.swap_apply_right 0 p'.succ).symm
            (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b')
              ((Fin.succ_injective m).ne hp'b').symm).symm (Fin.succ_ne_zero b').symm)
    have hf_swap {a b : Fin (m + 1)} (hab : a ≠ b) (σ : Equiv.Perm (Fin (m + 1))) :
        f (Equiv.swap a b * σ) = w hab * f σ := by
      by_cases ha0 : a = 0
      · subst ha0; exact hf_swap0 hab σ
      · by_cases hb0 : b = 0
        · subst hb0; rw [Equiv.swap_comm, h_symm hab]; exact hf_swap0 hab.symm σ
        · obtain ⟨p, e, hpe⟩ : ∃ p e, Equiv.Perm.decomposeFin σ = (p, e) := ⟨_, _, rfl⟩
          have hσ : σ = Equiv.swap 0 p * extendSuccPerm e := by
            rw [← decomposeFin_symm_eq_swap_mul_extendSucc, ← hpe,
              Equiv.Perm.decomposeFin.symm_apply_apply]
          obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha0
          obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb0
          have ha'b' : a' ≠ b' := fun h ↦ hab (congrArg Fin.succ h)
          have hperm : Equiv.swap a'.succ b'.succ * (Equiv.swap 0 p * extendSuccPerm e) =
              Equiv.swap 0 (Equiv.swap a'.succ b'.succ p) *
                extendSuccPerm (Equiv.swap a' b' * e) := by
            rw [map_mul, extendSuccPerm_swap, ← mul_assoc, ← mul_assoc, swap_mul_swap0_eq ha0 hb0,
              mul_assoc]
          rw [hσ, hperm, hf_decomp _ (Equiv.swap a' b' * e), hf_decomp p e, map_mul, hφ' ha'b']
          by_cases hp0 : p = 0
          · subst hp0; rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) (Ne.symm hb0),
              hw0_zero, one_mul, one_mul]
          · have hsp0 : (0 : Fin (m + 1)) ≠ Equiv.swap a'.succ b'.succ p := by
              intro h; have h1 := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) (Ne.symm hb0)
              exact hp0 ((Equiv.swap a'.succ b'.succ).injective (h.symm.trans h1.symm))
            rw [hw0_ne hsp0, hw0_ne (Ne.symm hp0), ← mul_assoc, ← mul_assoc]
            exact congrArg (· * φ' e) (hconj_mul hab (Ne.symm hp0)
              (Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) (Ne.symm hb0)).symm rfl hsp0).symm
    have hf_one : f 1 = 1 := by
      have h1 : (1 : Equiv.Perm (Fin (m + 1))) = Equiv.swap 0 0 * extendSuccPerm 1 := by ext x; simp
      rw [h1, hf_decomp 0 1, hw0_zero, map_one, one_mul]
    have hf_mul (τ σ : Equiv.Perm (Fin (m + 1))) : f (τ * σ) = f τ * f σ := by
      induction τ using Equiv.Perm.swap_induction_on with
      | one => simp [hf_one]
      | swap_mul τ' a b hab ih =>
        rw [mul_assoc, hf_swap hab (τ' * σ), ih, hf_swap hab τ']; exact (mul_assoc _ _ _).symm
    exact ⟨{ toFun := f, map_one' := hf_one, map_mul' := hf_mul },
      fun {i j} hij ↦ by simpa [hf_one] using hf_swap hij 1⟩

private def wPerm {n : ℕ} (hn : 3 ≤ n) :
    Equiv.Perm (Fin n) →* UnstableSteinbergGroup n (ZMod 2) :=
  (permLiftSpec n (wGen (n := n)) (fun hij ↦ wGen_symm hn hij) wGen_mul_self
    (fun hij hab ↦ wGen_conj_wGen hn hij hab)).val

private lemma wPerm_swap {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    wPerm hn (Equiv.swap i j) = wGen hij :=
  (permLiftSpec n (wGen (n := n)) (fun hij ↦ wGen_symm hn hij) wGen_mul_self
    (fun hij hab ↦ wGen_conj_wGen hn hij hab)).property hij

private lemma wPerm_conj_xGen {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    wPerm hn σ * xGen hij * (wPerm hn σ)⁻¹ = xGen (σ.injective.ne hij) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing i j with
  | one => simp [xGen]
  | swap_mul σ a b hab ih =>
    rw [map_mul, wPerm_swap hn hab, mul_inv_rev, wGen_inv hab]
    calc wGen hab * wPerm hn σ * xGen hij * ((wPerm hn σ)⁻¹ * wGen hab)
        = wGen hab * (wPerm hn σ * xGen hij * (wPerm hn σ)⁻¹) * wGen hab := by group
      _ = wGen hab * xGen (σ.injective.ne hij) * wGen hab := by rw [ih hij]
      _ = xGen ((Equiv.swap a b * σ).injective.ne hij) := wGen_conj_xGen hn hab _

private lemma wPerm_inv_mul_xGen_mul_wPerm {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    (wPerm hn σ)⁻¹ * xGen hij * wPerm hn σ = xGen (σ.symm.injective.ne hij) := by
  have h := wPerm_conj_xGen hn σ.symm hij; simpa [← Equiv.Perm.inv_def, map_inv, inv_inv] using h

/-! ### Transitively closed upper-triangular subgroups and exact cardinality -/

private def IsTransUpper {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ S, p.1 < p.2) ∧ (∀ a b c : Fin n, (a, b) ∈ S → (b, c) ∈ S → (a, c) ∈ S)

private def upperSubgroup {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Subgroup (UnstableSteinbergGroup n (ZMod 2)) :=
  Subgroup.closure { g | ∃ (i j : Fin n) (hlt : i < j), (i, j) ∈ S ∧ g = xGen hlt.ne }

private lemma xGen_mem_upperSubgroup {n : ℕ} {S : Finset (Fin n × Fin n)}
    {i j : Fin n} (hlt : i < j) (hmem : (i, j) ∈ S) : xGen hlt.ne ∈ upperSubgroup S :=
  Subgroup.subset_closure ⟨i, j, hlt, hmem, rfl⟩

private lemma mem_two_elem_subgroup_of_involution {G : Type*} [Group G] {x : G} (hx : x * x = 1)
    {g : G} (hg : g ∈ Subgroup.closure {x}) : g = 1 ∨ g = x := by
  let K : Subgroup G :=
    { carrier := { y | y = 1 ∨ y = x }
      one_mem' := Or.inl rfl
      mul_mem' := fun {a b} ha hb ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      inv_mem' := fun {a} ha ↦ by
        rcases ha with rfl | rfl
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right hx) }
  have hle : Subgroup.closure {x} ≤ K := by rw [Subgroup.closure_le]; simp [K]
  exact hle hg

private lemma mul_mem_subgroup_sup_of_normalizes {G : Type*} [Group G] {H K : Subgroup G}
    (hnorm : ∀ u ∈ H, ∀ a ∈ K, u * a * u⁻¹ ∈ K) {g : G} (hg : g ∈ H ⊔ K) :
    ∃ u ∈ H, ∃ a ∈ K, u * a = g := by
  let HK : Subgroup G :=
    { carrier := { x | ∃ u ∈ H, ∃ a ∈ K, u * a = x }
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, a₁, ha₁, rfl⟩ ⟨u₂, hu₂, a₂, ha₂, rfl⟩
        refine ⟨u₁ * u₂, H.mul_mem hu₁ hu₂, (u₂⁻¹ * a₁ * u₂) * a₂, K.mul_mem ?_ ha₂, by group⟩
        simpa using hnorm u₂⁻¹ (H.inv_mem hu₂) a₁ ha₁
      inv_mem' := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        refine ⟨u⁻¹, H.inv_mem hu, u * a⁻¹ * u⁻¹, hnorm u hu a⁻¹ (K.inv_mem ha), by group⟩ }
  exact (sup_le (c := HK) (fun u hu ↦ ⟨u, hu, 1, K.one_mem, mul_one u⟩)
    (fun a ha ↦ ⟨1, H.one_mem, a, ha, one_mul a⟩)) hg

private lemma finite_and_card_le_sup_of_normalizes {G : Type*} [Group G] {H K : Subgroup G}
    (hH : Finite H) (hK : Finite K) (hnorm : ∀ u ∈ H, ∀ a ∈ K, u * a * u⁻¹ ∈ K) :
    Finite (↥(H ⊔ K)) ∧ Nat.card (↥(H ⊔ K)) ≤ Nat.card H * Nat.card K := by
  let prodMap : H × K → ↥(H ⊔ K) :=
    fun ⟨u, a⟩ ↦ ⟨u.val * a.val, (H ⊔ K).mul_mem (Subgroup.mem_sup_left u.property)
      (Subgroup.mem_sup_right a.property)⟩
  have hsurj : Function.Surjective prodMap := by
    rintro ⟨g, hg⟩; obtain ⟨u, hu, a, ha, rfl⟩ := mul_mem_subgroup_sup_of_normalizes hnorm hg
    exact ⟨⟨⟨u, hu⟩, ⟨a, ha⟩⟩, rfl⟩
  exact ⟨Finite.of_surjective prodMap hsurj, by
    simpa [Nat.card_prod] using Nat.card_le_card_of_surjective prodMap hsurj⟩

private lemma finite_and_card_le_upperSubgroup_col {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsTransUpper S) (j₀ : Fin n) :
    Finite (upperSubgroup (S.filter fun p ↦ p.2 = j₀)) ∧
      Nat.card (upperSubgroup (S.filter fun p ↦ p.2 = j₀)) ≤
        2 ^ (S.filter fun p ↦ p.2 = j₀).card := by
  suffices h : ∀ A : Finset (Fin n × Fin n), (∀ p ∈ A, p.1 < p.2 ∧ p.2 = j₀) →
      Finite (upperSubgroup A) ∧ Nat.card (upperSubgroup A) ≤ 2 ^ A.card from
    h _ fun p hp ↦ ⟨hS.1 p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  intro A; induction A using Finset.induction with
  | empty =>
    intro _; have hbot : upperSubgroup (∅ : Finset (Fin n × Fin n)) = ⊥ := by
      rw [upperSubgroup, Subgroup.closure_eq_bot_iff]
      rintro _ ⟨_, _, _, hmem, _⟩; exact absurd hmem (Finset.notMem_empty _)
    rw [hbot]; exact ⟨inferInstance, by simp⟩
  | @insert p A hpA ih =>
    intro hp_all; obtain ⟨i, j⟩ := p
    obtain ⟨hlt, rfl⟩ := hp_all (i, j) (Finset.mem_insert_self _ _)
    have ih' := ih fun q hq ↦ hp_all q (Finset.mem_insert_of_mem hq)
    have hsup : upperSubgroup (insert (i, j) A) =
        Subgroup.closure {xGen hlt.ne} ⊔ upperSubgroup A := by
      apply le_antisymm
      · rw [upperSubgroup, Subgroup.closure_le]; rintro _ ⟨a, b, hab, hmem, rfl⟩
        rcases Finset.mem_insert.mp hmem with hEq | hmemA
        · obtain ⟨rfl, rfl⟩ := hEq; exact Subgroup.mem_sup_left (Subgroup.subset_closure rfl)
        · exact Subgroup.mem_sup_right (xGen_mem_upperSubgroup hab hmemA)
      · refine sup_le ?_ ?_
        · rw [Subgroup.closure_le]
          simpa using xGen_mem_upperSubgroup hlt (Finset.mem_insert_self _ _)
        · rw [upperSubgroup, Subgroup.closure_le]; rintro _ ⟨a, b, hab, hmem, rfl⟩
          exact xGen_mem_upperSubgroup hab (Finset.mem_insert_of_mem hmem)
    let f : Bool → Subgroup.closure {xGen hlt.ne} :=
      fun b ↦ if b then ⟨xGen hlt.ne, Subgroup.subset_closure rfl⟩ else 1
    have hf_surj : Function.Surjective f := fun ⟨g, hg⟩ ↦ by
      rcases mem_two_elem_subgroup_of_involution (xGen_mul_self hlt.ne) hg with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hfin_z : Finite (Subgroup.closure {xGen hlt.ne}) := Finite.of_surjective f hf_surj
    have hcard_z : Nat.card (Subgroup.closure {xGen hlt.ne}) ≤ 2 := by
      simpa using Nat.card_le_card_of_surjective f hf_surj
    have hcomm_sub : ∀ u ∈ Subgroup.closure {xGen hlt.ne}, ∀ a ∈ upperSubgroup A,
        u * a * u⁻¹ ∈ upperSubgroup A := by
      have hx_comm : ∀ a ∈ upperSubgroup A, Commute (xGen hlt.ne) a := fun a ha ↦ by
        refine Subgroup.closure_induction (fun y hy ↦ ?_) (Commute.one_right _)
          (fun _ _ _ _ hu hv ↦ hu.mul_right hv) (fun _ _ hu ↦ hu.inv_right) ha
        rcases hy with ⟨i', j', hlt', hmemA, rfl⟩
        have hj' : j' = j := (hp_all (i', j') (Finset.mem_insert_of_mem hmemA)).2
        exact xGen_comm hlt.ne hlt'.ne
          (fun h ↦ hlt'.ne (h.symm.trans hj'.symm)) (fun h ↦ hlt.ne (h.trans hj'))
      intro u hu a ha
      rcases mem_two_elem_subgroup_of_involution (xGen_mul_self hlt.ne) hu with rfl | rfl
      · simpa using ha
      · rw [xGen_inv hlt.ne, (hx_comm a ha).eq, mul_assoc, xGen_mul_self hlt.ne, mul_one]; exact ha
    obtain ⟨hfin, hle⟩ := finite_and_card_le_sup_of_normalizes hfin_z ih'.1 hcomm_sub
    rw [hsup, Finset.card_insert_of_notMem hpA, pow_succ']
    exact ⟨hfin, hle.trans (Nat.mul_le_mul hcard_z ih'.2)⟩

private def filterLt {n : ℕ} (S : Finset (Fin n × Fin n)) (k : ℕ) : Finset (Fin n × Fin n) :=
  S.filter fun p ↦ p.2.val < k

private lemma finite_and_card_le_upperSubgroup_aux {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsTransUpper S) : ∀ k : ℕ,
    Finite (upperSubgroup (filterLt S k)) ∧
      Nat.card (upperSubgroup (filterLt S k)) ≤ 2 ^ (filterLt S k).card := by
  intro k; induction k with
  | zero =>
    have hSk : filterLt S 0 = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ h ↦ Nat.not_lt_zero _ h
    have hbot : upperSubgroup (filterLt S 0) = ⊥ := by
      rw [hSk, upperSubgroup, Subgroup.closure_eq_bot_iff]
      rintro _ ⟨_, _, _, hmem, _⟩; exact absurd hmem (Finset.notMem_empty _)
    rw [hbot, hSk, Finset.card_empty, pow_zero]; exact ⟨inferInstance, by simp⟩
  | succ k ih =>
    by_cases hk : k < n
    · let j₀ : Fin n := ⟨k, hk⟩
      let I := S.filter fun p ↦ p.2 = j₀
      have hcol := finite_and_card_le_upperSubgroup_col hS j₀
      have hdisj : Disjoint (filterLt S k) I := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
        rw [h2] at h1; exact lt_irrefl k h1
      have hunion : filterLt S (k + 1) = filterLt S k ∪ I := by
        ext p; simp only [filterLt, I, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hpS, hlt⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim
          (fun h ↦ Or.inl ⟨hpS, h⟩) (fun h ↦ Or.inr ⟨hpS, Fin.ext h⟩), ?_⟩
        rintro (⟨hpS, hlt⟩ | ⟨hpS, heq⟩)
        · exact ⟨hpS, Nat.lt_succ_of_lt hlt⟩
        · exact ⟨hpS, by simp [heq, j₀]⟩
      have hnorm : ∀ u ∈ upperSubgroup (filterLt S k), ∀ a ∈ upperSubgroup I,
          u * a * u⁻¹ ∈ upperSubgroup I := by
        have hle_norm : upperSubgroup (filterLt S k) ≤ Subgroup.normalizer (upperSubgroup I) := by
          rw [upperSubgroup, Subgroup.closure_le]; rintro _ ⟨a, b, hab, habSk, rfl⟩
          have hconj_le : upperSubgroup I ≤
              (upperSubgroup I).comap (MulAut.conj (xGen hab.ne)).toMonoidHom := by
            rw [upperSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hij, hijI, rfl⟩
            change xGen hab.ne * xGen hij.ne * (xGen hab.ne)⁻¹ ∈ upperSubgroup I
            rw [xGen_inv hab.ne]
            have hjj0 : j = j₀ := (Finset.mem_filter.mp hijI).2
            have haj_ne : a ≠ j := hjj0 ▸ (hab.trans (Fin.lt_def.mpr
              (Finset.mem_filter.mp habSk).2)).ne
            by_cases hbi : b = i
            · subst hbi; have hajI : (a, j) ∈ I := Finset.mem_filter.mpr
                ⟨hS.2 a b j (Finset.mem_filter.mp habSk).1 (Finset.mem_filter.mp hijI).1, hjj0⟩
              rw [xGen_conj_left hab.ne hij.ne haj_ne]
              exact (upperSubgroup I).mul_mem
                (xGen_mem_upperSubgroup (hab.trans hij) hajI) (xGen_mem_upperSubgroup hij hijI)
            · rw [(xGen_comm hab.ne hij.ne hbi haj_ne).eq, mul_assoc, xGen_mul_self hab.ne, mul_one]
              exact xGen_mem_upperSubgroup hij hijI
          rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
          refine fun y ↦ ⟨fun hy ↦ hconj_le hy, fun hy ↦ ?_⟩
          have hhy : xGen hab.ne * (xGen hab.ne * y * xGen hab.ne) * xGen hab.ne ∈
              upperSubgroup I := by
            simpa [Subgroup.mem_comap, MulAut.conj_apply, xGen_inv hab.ne] using hconj_le hy
          have hhy' : (xGen hab.ne * xGen hab.ne) * y * (xGen hab.ne * xGen hab.ne) ∈
              upperSubgroup I := by convert hhy using 1; group
          rwa [xGen_mul_self hab.ne, one_mul, mul_one] at hhy'
        exact fun u hu a ha ↦ (Subgroup.mem_normalizer_iff.mp (hle_norm hu) a).mp ha
      have hsup : upperSubgroup (filterLt S (k + 1)) =
          upperSubgroup (filterLt S k) ⊔ upperSubgroup I := by
        apply le_antisymm
        · rw [upperSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hlt, hmem, rfl⟩
          rcases Finset.mem_union.mp (hunion ▸ hmem) with h1 | h2
          · exact Subgroup.mem_sup_left (xGen_mem_upperSubgroup hlt h1)
          · exact Subgroup.mem_sup_right (xGen_mem_upperSubgroup hlt h2)
        · refine sup_le ?_ ?_ <;> rw [upperSubgroup, Subgroup.closure_le]
          · exact fun _ ⟨i, j, hlt, hmem, hg⟩ ↦
              hg ▸ xGen_mem_upperSubgroup hlt (hunion ▸ Finset.mem_union_left I hmem)
          · exact fun _ ⟨i, j, hlt, hmem, hg⟩ ↦
              hg ▸ xGen_mem_upperSubgroup hlt (hunion ▸ Finset.mem_union_right _ hmem)
      obtain ⟨hfin, hle⟩ := finite_and_card_le_sup_of_normalizes ih.1 hcol.1 hnorm
      rw [hsup, hunion, Finset.card_union_of_disjoint hdisj, pow_add]
      exact ⟨hfin, hle.trans (Nat.mul_le_mul ih.2 hcol.2)⟩
    · have heq : filterLt S (k + 1) = filterLt S k := by
        ext p; simp only [filterLt, Finset.mem_filter]
        exact ⟨fun ⟨hp, _⟩ ↦ ⟨hp, lt_of_lt_of_le p.2.isLt (Nat.le_of_not_lt hk)⟩,
          fun ⟨hp, hlt⟩ ↦ ⟨hp, Nat.lt_succ_of_lt hlt⟩⟩
      simpa [heq] using ih

private lemma finite_and_card_le_upperSubgroup {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsTransUpper S) :
    Finite (upperSubgroup S) ∧ Nat.card (upperSubgroup S) ≤ 2 ^ S.card := by
  have hSn : filterLt S n = S := Finset.filter_true_of_mem fun p _ ↦ p.2.isLt
  simpa [hSn] using finite_and_card_le_upperSubgroup_aux hS n

private def colScore {n : ℕ} (M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) (j : Fin n) : ℕ :=
  ∑ i : Fin n, if i < j ∧ M i j ≠ 0 then 2 ^ i.val else 0

private def matScore {n : ℕ} (M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) : ℕ :=
  ∑ j : Fin n, colScore M j

private lemma sum_Iio_two_pow_lt {n : ℕ} (i₀ : Fin n) :
    ∑ i ∈ Finset.Iio i₀, 2 ^ i.val < 2 ^ i₀.val := by
  have hsum : ∑ i ∈ Finset.Iio i₀, 2 ^ i.val = ∑ m ∈ Finset.range i₀.val, 2 ^ m :=
    Finset.sum_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi)))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i₀.isLt⟩,
        Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_range.mp hm)), rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum]; induction i₀.val with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega

private lemma mem_toSLModTwo_upperSubgroup_of_support {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsTransUpper S) :
    ∀ M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2),
      (∀ i, M i i = 1) → (∀ i j, i ≠ j → M i j ≠ 0 → (i, j) ∈ S) →
      ∃ u ∈ upperSubgroup S, toSLModTwo n u = M := by
  suffices h : ∀ k : ℕ, ∀ M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2),
      matScore M ≤ k → (∀ i, M i i = 1) → (∀ i j, i ≠ j → M i j ≠ 0 → (i, j) ∈ S) →
      ∃ u ∈ upperSubgroup S, toSLModTwo n u = M from fun M hd hs ↦ h (matScore M) M le_rfl hd hs
  intro k; induction k using Nat.strongRecOn with
  | _ k ih =>
    intro M hk hdiag hsupp
    by_cases hz : matScore M = 0
    · have hM1 : M = 1 := by
        ext i j; rcases eq_or_ne i j with rfl | hij
        · simp [hdiag i]
        · rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne hij]; by_contra hne
          have hlt : i < j := hS.1 (i, j) (hsupp i j hij hne)
          have h1 : 2 ^ i.val ≤ colScore M j :=
            (Finset.single_le_sum (f := fun x : Fin n ↦ if x < j ∧ M x j ≠ 0 then 2 ^ x.val else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq' (by simp [hlt, hne])
          have h2 : colScore M j ≤ matScore M :=
            Finset.single_le_sum (f := colScore M) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have hpos : 0 < 2 ^ i.val := pow_pos (by decide) i.val; omega
      subst hM1; exact ⟨1, (upperSubgroup S).one_mem, map_one _⟩
    · have hex : ∃ j₀ i₀ : Fin n, i₀ < j₀ ∧ M i₀ j₀ ≠ 0 := by
        by_contra! hall; exact hz (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          by_cases hlt : i < j <;> simp [hlt, hall j i])
      obtain ⟨j₀, i₀, hlt, hne⟩ := hex
      let T := Matrix.SpecialLinearGroup.transvection hlt.ne (1 : ZMod 2)
      let M' := M * T
      have hT_sq : T * T = 1 := by
        rw [← Matrix.SpecialLinearGroup.transvection_add,
          show (1 : ZMod 2) + 1 = 0 by decide, Matrix.SpecialLinearGroup.transvection_coeff_zero]
      have hM'_entry (r c : Fin n) :
          M' r c = if c = j₀ then M r j₀ + M r i₀ else M r c := by
        change (M.val * Matrix.transvection i₀ j₀ (1 : ZMod 2)) r c = _; split_ifs with hcj
        · subst hcj; simp [Matrix.mul_transvection_apply_same]
        · exact Matrix.mul_transvection_apply_of_ne i₀ j₀ r c hcj (1 : ZMod 2) M.val
      have hM_upper (r c : Fin n) (hrc : c < r) : M r c = 0 := by
        by_contra hne'; exact absurd (lt_trans hrc (hS.1 (r, c) (hsupp r c hrc.ne' hne')))
          (lt_irrefl c)
      have hM'_diag (r : Fin n) : M' r r = 1 := by
        rw [hM'_entry]; split_ifs with hrj
        · rw [hrj, hdiag j₀, hM_upper j₀ i₀ hlt, add_zero]
        · exact hdiag r
      have hM'_supp (r c : Fin n) (hrc : r ≠ c) (hrc_ne : M' r c ≠ 0) : (r, c) ∈ S := by
        rw [hM'_entry] at hrc_ne; split_ifs at hrc_ne with hcj
        · rw [hcj]; by_cases hr0 : M r j₀ ≠ 0
          · exact hsupp r j₀ (hcj ▸ hrc) hr0
          · rw [not_ne_iff.mp hr0, zero_add] at hrc_ne
            have hri : r ≠ i₀ := by rintro rfl; exact hr0 hne
            exact hS.2 r i₀ j₀ (hsupp r i₀ hri hrc_ne) (hsupp i₀ j₀ hlt.ne hne)
        · exact hsupp r c hrc hrc_ne
      have hz2 : M i₀ j₀ = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hne
      have hM'i0j0 : M' i₀ j₀ = 0 := by rw [hM'_entry, ite_eq_left rfl, hdiag i₀, hz2]; decide
      have hcol_j0 : colScore M' j₀ < colScore M j₀ := by
        let f' : Fin n → ℕ := fun i ↦ if i < j₀ ∧ M' i j₀ ≠ 0 then 2 ^ i.val else 0
        let f : Fin n → ℕ := fun i ↦ if i < j₀ ∧ M i j₀ ≠ 0 then 2 ^ i.val else 0
        have huniv : Finset.univ.erase i₀ = Finset.Iio i₀ ∪ Finset.Ioi i₀ := by
          ext x; rw [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
            and_iff_left (Finset.mem_univ x)]; exact ne_iff_lt_or_gt
        have hdisj : Disjoint (Finset.Iio i₀) (Finset.Ioi i₀) := Finset.disjoint_left.mpr fun x hx
          hy ↦ lt_irrefl x (lt_trans (Finset.mem_Iio.mp hx) (Finset.mem_Ioi.mp hy))
        have hsplit (g : Fin n → ℕ) :
            ∑ i : Fin n, g i = g i₀ + ∑ i ∈ Finset.Iio i₀, g i + ∑ i ∈ Finset.Ioi i₀, g i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), huniv, Finset.sum_union hdisj,
            add_assoc]
        have hgt_sum : ∑ i ∈ Finset.Ioi i₀, f' i = ∑ i ∈ Finset.Ioi i₀, f i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have h0 : M' i j₀ = M i j₀ := by
              rw [hM'_entry, ite_eq_left rfl, hM_upper i i₀ (Finset.mem_Ioi.mp hi), add_zero]
            simp [f', f, h0]
        have hlt_sum : ∑ i ∈ Finset.Iio i₀, f' i < 2 ^ i₀.val :=
          lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ by simp only [f']; split_ifs <;> simp)
            (sum_Iio_two_pow_lt i₀)
        have hfi0 : f i₀ = 2 ^ i₀.val := by simp [f, hlt, hne]
        have hf'i0 : f' i₀ = 0 := by simp [f', hM'i0j0]
        change ∑ i : Fin n, f' i < ∑ i : Fin n, f i
        rw [hsplit f', hsplit f, hf'i0, hfi0, hgt_sum]; omega
      have hscore_lt : matScore M' < matScore M := by
        simp only [matScore]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hrest : ∑ j ∈ Finset.univ.erase j₀, colScore M' j =
            ∑ j ∈ Finset.univ.erase j₀, colScore M j := Finset.sum_congr rfl fun j hj ↦
          Finset.sum_congr rfl fun i _ ↦ by rw [hM'_entry, ite_eq_right (Finset.mem_erase.mp hj).1]
        rw [hrest]; omega
      obtain ⟨u', hu', hu'_eq⟩ := ih (matScore M') (lt_of_lt_of_le hscore_lt hk) M' le_rfl
        hM'_diag hM'_supp
      refine ⟨u' * xGen hlt.ne, (upperSubgroup S).mul_mem hu'
        (xGen_mem_upperSubgroup hlt (hsupp i₀ j₀ hlt.ne hne)), ?_⟩
      rw [map_mul, hu'_eq, xGen, toSLModTwo_gen, mul_assoc, hT_sq, mul_one]

private def upperMat {n : ℕ} (S : Finset (Fin n × Fin n)) (hS : IsTransUpper S)
    (v : S → ZMod 2) : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) :=
  ⟨Matrix.of (fun i j ↦ if i = j then 1 else if h : (i, j) ∈ S then v ⟨(i, j), h⟩ else 0), by
    have hut : (Matrix.of fun i j : Fin n ↦ if i = j then (1 : ZMod 2) else
        if h : (i, j) ∈ S then v ⟨(i, j), h⟩ else 0).IsUpperTriangular := by
      intro i j hij; have hne : i ≠ j := hij.ne'
      have hnot : (i, j) ∉ S := fun h ↦ absurd (lt_trans hij (hS.1 (i, j) h)) (lt_irrefl j)
      simp [hne, hnot]
    rw [Matrix.det_of_isUpperTriangular hut]; simp⟩

private lemma upperMat_injective {n : ℕ} (S : Finset (Fin n × Fin n)) (hS : IsTransUpper S) :
    Function.Injective (upperMat S hS) := fun v w hvw ↦ by
  ext ⟨⟨i, j⟩, hij⟩; simpa [upperMat, (hS.1 (i, j) hij).ne, hij] using
    congrFun (congrFun (congrArg Subtype.val hvw) i) j

private lemma card_upperSubgroup_eq {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : IsTransUpper S) :
    Nat.card (upperSubgroup S) = 2 ^ S.card := by
  have hle := (finite_and_card_le_upperSubgroup hS).2
  have : Finite (upperSubgroup S) := (finite_and_card_le_upperSubgroup hS).1
  have hmem (v : S → ZMod 2) : ∃ u ∈ upperSubgroup S, toSLModTwo n u = upperMat S hS v := by
    refine mem_toSLModTwo_upperSubgroup_of_support hS (upperMat S hS v)
      (fun i ↦ by simp [upperMat]) fun i j hij hne ↦ ?_
    by_contra hnot; simp [upperMat, hij, hnot] at hne
  let liftVec : (S → ZMod 2) → upperSubgroup S := fun v ↦ ⟨(hmem v).choose, (hmem v).choose_spec.1⟩
  have hlift_inj : Function.Injective liftVec := fun v w hvw ↦ by
    have hch : (hmem v).choose = (hmem w).choose := congrArg Subtype.val hvw
    exact upperMat_injective S hS (((hmem v).choose_spec.2.symm.trans
      (congrArg (toSLModTwo n) hch)).trans (hmem w).choose_spec.2)
  have hge : 2 ^ S.card ≤ Nat.card (upperSubgroup S) := by
    simpa [Nat.card_fun, ZMod.card, Nat.card_coe_set_eq, Set.ncard_coe_finset] using
      Nat.card_le_card_of_injective liftVec hlift_inj
  exact le_antisymm hle hge

private lemma mul_upperSupport {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : IsTransUpper S)
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)}
    (h1 : (∀ i, M₁.val i i = 1) ∧ (∀ i j, i ≠ j → M₁.val i j ≠ 0 → (i, j) ∈ S))
    (h2 : (∀ i, M₂.val i i = 1) ∧ (∀ i j, i ≠ j → M₂.val i j ≠ 0 → (i, j) ∈ S)) :
    (∀ i, (M₁ * M₂).val i i = 1) ∧ (∀ i j, i ≠ j → (M₁ * M₂).val i j ≠ 0 → (i, j) ∈ S) := by
  have hupper (M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2))
      (hs : ∀ a b, a ≠ b → M.val a b ≠ 0 →
        (a, b) ∈ S) {a b : Fin n} (hba : b < a) : M.val a b = 0 := by
    by_contra hne; exact absurd (lt_trans hba (hS.1 (a, b) (hs a b hba.ne' hne))) (lt_irrefl b)
  have hmul (a b : Fin n) : (M₁ * M₂).val a b = ∑ k : Fin n, M₁.val a k * M₂.val k b := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  refine ⟨fun i ↦ ?_, fun a b hab hne ↦ ?_⟩
  · rw [hmul, Finset.sum_eq_single i]
    · simp [h1.1 i, h2.1 i]
    · intro k _ hki; rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hupper M₁ h1.2 hlt, zero_mul]
      · rw [hupper M₂ h2.2 hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [hmul] at hne
    obtain ⟨k, hk⟩ : ∃ k : Fin n, M₁.val a k * M₂.val k b ≠ 0 := by
      by_contra! hz; exact hne (Finset.sum_eq_zero fun k _ ↦ hz k)
    by_cases hak : a = k
    · subst hak; exact h2.2 a b hab (right_ne_zero_of_mul hk)
    · by_cases hkb : k = b
      · subst hkb; exact h1.2 a k hab (left_ne_zero_of_mul hk)
      · exact hS.2 a k b (h1.2 a k hak (left_ne_zero_of_mul hk))
          (h2.2 k b hkb (right_ne_zero_of_mul hk))

private lemma toSLModTwo_upperSubgroup_support {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsTransUpper S) {u : UnstableSteinbergGroup n (ZMod 2)} (hu : u ∈ upperSubgroup S) :
    (∀ i, toSLModTwo n u i i = 1) ∧ (∀ i j, i ≠ j → toSLModTwo n u i j ≠ 0 → (i, j) ∈ S) := by
  let S₀ : Set (UnstableSteinbergGroup n (ZMod 2)) :=
    { g | ∃ (i j : Fin n) (hlt : i < j), (i, j) ∈ S ∧ g = xGen hlt.ne }
  have hsub_mon : u ∈ Submonoid.closure S₀ := by
    let H : Subgroup (UnstableSteinbergGroup n (ZMod 2)) :=
      { carrier := { g | g ∈ Submonoid.closure S₀ ∧ g⁻¹ ∈ Submonoid.closure S₀ }
        one_mem' := ⟨Submonoid.one_mem _, by simp⟩
        mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨Submonoid.mul_mem _ ha hb, by
          rw [mul_inv_rev]; exact Submonoid.mul_mem _ hb' ha'⟩
        inv_mem' := fun ⟨ha, ha'⟩ ↦ ⟨ha', by simpa using ha⟩ }
    have hle : upperSubgroup S ≤ H := by
      rw [upperSubgroup, Subgroup.closure_le]
      rintro g ⟨i, j, hlt, hmem, rfl⟩
      exact ⟨Submonoid.subset_closure ⟨i, j, hlt, hmem, rfl⟩,
        by rw [xGen_inv]; exact Submonoid.subset_closure ⟨i, j, hlt, hmem, rfl⟩⟩
    exact (hle hu).1
  suffices h : ∀ x ∈ Submonoid.closure S₀, (∀ i, (toSLModTwo n x).val i i = 1) ∧
      (∀ i j, i ≠ j → (toSLModTwo n x).val i j ≠ 0 → (i, j) ∈ S) from h u hsub_mon
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, hlt, hmem, rfl⟩ := hg
    refine ⟨fun a ↦ ?_, fun a b hab hne ↦ ?_⟩
    · simp only [xGen, toSLModTwo_gen, Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hlt.ne
      · simp
    · simp only [xGen, toSLModTwo_gen, Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.add_apply, Matrix.one_apply_ne hab, zero_add, Matrix.single_apply] at hne
      split_ifs at hne with h
      · rw [← h.1, ← h.2]; exact hmem
      · exact absurd rfl hne
  | one => exact ⟨fun i ↦ by simp, fun i j hij hne ↦ by exfalso; apply hne; simp [hij]⟩
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_upperSupport hS ha hb

private def upperAll (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2

private def invSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

private def nonInvSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ p.1 < σ p.2

private lemma isTransUpper_upperAll (n : ℕ) : IsTransUpper (upperAll n) :=
  ⟨fun _ hp ↦ (Finset.mem_filter.mp hp).2, fun _ _ _ hab hbc ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hab).2 (Finset.mem_filter.mp hbc).2⟩⟩

private lemma isTransUpper_invSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsTransUpper (invSet σ) :=
  ⟨fun _ hp ↦ (Finset.mem_filter.mp hp).2.1, fun _ _ _ hab hbc ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hab).2.1 (Finset.mem_filter.mp hbc).2.1,
      lt_trans (Finset.mem_filter.mp hbc).2.2 (Finset.mem_filter.mp hab).2.2⟩⟩

private lemma isTransUpper_nonInvSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsTransUpper (nonInvSet σ) :=
  ⟨fun _ hp ↦ (Finset.mem_filter.mp hp).2.1, fun _ _ _ hab hbc ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hab).2.1 (Finset.mem_filter.mp hbc).2.1,
      lt_trans (Finset.mem_filter.mp hab).2.2 (Finset.mem_filter.mp hbc).2.2⟩⟩

private lemma toSLModTwo_injOn_upperAll (n : ℕ) :
    Set.InjOn (toSLModTwo n) (upperSubgroup (upperAll n)) := by
  have : Finite (upperSubgroup (upperAll n)) :=
    (finite_and_card_le_upperSubgroup (isTransUpper_upperAll n)).1
  let toUpperVec : upperSubgroup (upperAll n) → (upperAll n → ZMod 2) :=
    fun u p ↦ toSLModTwo n u.val p.val.1 p.val.2
  have hsurj : Function.Surjective toUpperVec := fun v ↦ by
    obtain ⟨u, hu, hu_eq⟩ := mem_toSLModTwo_upperSubgroup_of_support (isTransUpper_upperAll n)
      (upperMat (upperAll n) (isTransUpper_upperAll n) v)
      (fun i ↦ by simp [upperMat]) fun i j hij hne ↦ by
        by_contra hnot; simp [upperMat, hij, hnot] at hne
    refine ⟨⟨u, hu⟩, funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_⟩
    simp [toUpperVec, hu_eq, upperMat, ((isTransUpper_upperAll n).1 (i, j) hij).ne, hij]
  have hcard : Nat.card (upperSubgroup (upperAll n)) = Nat.card (upperAll n → ZMod 2) := by
    rw [card_upperSubgroup_eq (isTransUpper_upperAll n), Nat.card_fun,
      Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
      Nat.card_eq_fintype_card (α := upperAll n), Fintype.card_coe]
  have hinj := ((Nat.bijective_iff_surjective_and_card toUpperVec).mpr ⟨hsurj, hcard⟩).1
  intro u₁ hu₁ u₂ hu₂ hEq
  exact congrArg Subtype.val (hinj (funext fun p ↦ by simp [toUpperVec, hEq]) :
    (⟨u₁, hu₁⟩ : upperSubgroup (upperAll n)) = ⟨u₂, hu₂⟩)

private lemma upperSubgroup_le_upperAll {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : ∀ p ∈ S, p.1 < p.2) : upperSubgroup S ≤ upperSubgroup (upperAll n) := by
  rw [upperSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hlt, hp, rfl⟩
  exact xGen_mem_upperSubgroup hlt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS _ hp⟩)

private lemma upperSubgroup_inv_inf_nonInv_eq_bot {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    upperSubgroup (invSet σ) ⊓ upperSubgroup (nonInvSet σ) = ⊥ := by
  rw [eq_bot_iff]; intro u ⟨hu1, hu2⟩; rw [Subgroup.mem_bot]
  have hcl := upperSubgroup_le_upperAll (fun _ hp ↦ (Finset.mem_filter.mp hp).2.1 :
    ∀ p ∈ invSet σ, p.1 < p.2)
  have hs1 := toSLModTwo_upperSubgroup_support (isTransUpper_invSet σ) hu1
  have hs2 := toSLModTwo_upperSubgroup_support (isTransUpper_nonInvSet σ) hu2
  have h1 : toSLModTwo n u = 1 := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp [hs1.1 i]
    · rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne hij]; by_contra hne
      exact absurd (lt_trans (Finset.mem_filter.mp (hs1.2 i j hij hne)).2.2
        (Finset.mem_filter.mp (hs2.2 i j hij hne)).2.2) (lt_irrefl _)
  exact toSLModTwo_injOn_upperAll n (hcl hu1) (upperSubgroup (upperAll n)).one_mem
    (h1.trans (map_one _).symm)

private lemma subgroup_mul_inj_of_inf_bot {G : Type*} [Group G] {H K L : Subgroup G}
    (hHL : H ≤ L) (hKL : K ≤ L) (hinf : H ⊓ K = ⊥) :
    Function.Injective (fun (p : H × K) ↦
      (⟨p.1.val * p.2.val, L.mul_mem (hHL p.1.property) (hKL p.2.property)⟩ : L)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have heq : a₁.val * b₁.val = a₂.val * b₂.val := congrArg Subtype.val h
  have hmem : a₂.val⁻¹ * a₁.val = b₂.val * b₁.val⁻¹ := by
    calc a₂.val⁻¹ * a₁.val = a₂.val⁻¹ * (a₁.val * b₁.val) * b₁.val⁻¹ := by group
      _ = a₂.val⁻¹ * (a₂.val * b₂.val) * b₁.val⁻¹ := by rw [heq]
      _ = b₂.val * b₁.val⁻¹ := by group
  have hbot : a₂.val⁻¹ * a₁.val ∈ (⊥ : Subgroup G) := by
    rw [← hinf]; refine ⟨H.mul_mem (H.inv_mem a₂.property) a₁.property, ?_⟩
    rw [hmem]; exact K.mul_mem b₂.property (K.inv_mem b₁.property)
  rw [Subgroup.mem_bot, inv_mul_eq_one] at hbot
  have ha : a₁ = a₂ := Subtype.ext hbot.symm; subst ha
  have hb : b₁ = b₂ := Subtype.ext (mul_left_cancel heq); subst hb; rfl

private lemma upperSubgroup_eq_mul_inv_nonInv {n : ℕ} (σ : Equiv.Perm (Fin n))
    {u : UnstableSteinbergGroup n (ZMod 2)} (hu : u ∈ upperSubgroup (upperAll n)) :
    (∃ u₁ ∈ upperSubgroup (invSet σ), ∃ u₂ ∈ upperSubgroup (nonInvSet σ), u₁ * u₂ = u) ∧
    (∃ u₂ ∈ upperSubgroup (nonInvSet σ), ∃ u₁ ∈ upperSubgroup (invSet σ), u₂ * u₁ = u) := by
  have hsub1 := upperSubgroup_le_upperAll (fun _ hp ↦ (Finset.mem_filter.mp hp).2.1 :
    ∀ p ∈ invSet σ, p.1 < p.2)
  have hsub2 := upperSubgroup_le_upperAll (fun _ hp ↦ (Finset.mem_filter.mp hp).2.1 :
    ∀ p ∈ nonInvSet σ, p.1 < p.2)
  have hdisj : Disjoint (invSet σ) (nonInvSet σ) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    lt_irrefl _ (lt_trans (Finset.mem_filter.mp hp1).2.2 (Finset.mem_filter.mp hp2).2.2)
  have hunion : invSet σ ∪ nonInvSet σ = upperAll n := by
    ext ⟨a, b⟩; simp only [invSet, nonInvSet, upperAll, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
      (lt_or_gt_of_ne (σ.injective.ne h.ne)).elim (fun g ↦ Or.inr ⟨h, g⟩) (fun g ↦ Or.inl ⟨h, g⟩)⟩
  have hcard_eq : (invSet σ).card + (nonInvSet σ).card = (upperAll n).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have := (finite_and_card_le_upperSubgroup (isTransUpper_invSet σ)).1
  have := (finite_and_card_le_upperSubgroup (isTransUpper_nonInvSet σ)).1
  have := (finite_and_card_le_upperSubgroup (isTransUpper_upperAll n)).1
  have hcard_prod : Nat.card (upperSubgroup (invSet σ) × upperSubgroup (nonInvSet σ)) =
      Nat.card (upperSubgroup (upperAll n)) := by
    rw [Nat.card_prod, card_upperSubgroup_eq (isTransUpper_invSet σ),
      card_upperSubgroup_eq (isTransUpper_nonInvSet σ),
      card_upperSubgroup_eq (isTransUpper_upperAll n), ← pow_add, hcard_eq]
  have hinf := upperSubgroup_inv_inf_nonInv_eq_bot σ
  let m₁ : upperSubgroup (invSet σ) × upperSubgroup (nonInvSet σ) → upperSubgroup (upperAll n) :=
    fun ⟨a, b⟩ ↦ ⟨a.val * b.val,
      (upperSubgroup (upperAll n)).mul_mem (hsub1 a.property) (hsub2 b.property)⟩
  let m₂ : upperSubgroup (nonInvSet σ) × upperSubgroup (invSet σ) → upperSubgroup (upperAll n) :=
    fun ⟨b, a⟩ ↦ ⟨b.val * a.val,
      (upperSubgroup (upperAll n)).mul_mem (hsub2 b.property) (hsub1 a.property)⟩
  obtain ⟨⟨a, b⟩, hab⟩ := ((Nat.bijective_iff_injective_and_card m₁).mpr
    ⟨subgroup_mul_inj_of_inf_bot hsub1 hsub2 hinf, hcard_prod⟩).2 ⟨u, hu⟩
  obtain ⟨⟨b', a'⟩, hba⟩ := ((Nat.bijective_iff_injective_and_card m₂).mpr
    ⟨subgroup_mul_inj_of_inf_bot hsub2 hsub1 (by rw [inf_comm]; exact hinf),
      by rw [Nat.card_prod, mul_comm, ← Nat.card_prod, hcard_prod]⟩).2 ⟨u, hu⟩
  exact ⟨⟨a.val, a.property, b.val, b.property, congrArg Subtype.val hab⟩,
    ⟨b'.val, b'.property, a'.val, a'.property, congrArg Subtype.val hba⟩⟩

/-! ### Bruhat decomposition and $q$-factorial identity -/

private lemma wPerm_inv_conj_nonInvSet_mem_upperAll {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    {u : UnstableSteinbergGroup n (ZMod 2)} (hu : u ∈ upperSubgroup (nonInvSet σ⁻¹)) :
    (wPerm hn σ)⁻¹ * u * wPerm hn σ ∈ upperSubgroup (upperAll n) := by
  have hle : upperSubgroup (nonInvSet σ⁻¹) ≤
      (upperSubgroup (upperAll n)).comap (MulAut.conj (wPerm hn σ)⁻¹).toMonoidHom := by
    rw [upperSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hlt, hmem, rfl⟩
    change (wPerm hn σ)⁻¹ * xGen hlt.ne * ((wPerm hn σ)⁻¹)⁻¹ ∈ upperSubgroup (upperAll n)
    rw [inv_inv, wPerm_inv_mul_xGen_mul_wPerm hn σ hlt.ne]
    have hord : σ.symm i < σ.symm j := (Finset.mem_filter.mp hmem).2.2
    exact xGen_mem_upperSubgroup hord (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord⟩)
  simpa [MulAut.conj_apply] using hle hu

private lemma wPerm_conj_nonInvSet_mem_upperAll {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    {u : UnstableSteinbergGroup n (ZMod 2)} (hu : u ∈ upperSubgroup (nonInvSet σ)) :
    wPerm hn σ * u * (wPerm hn σ)⁻¹ ∈ upperSubgroup (upperAll n) := by
  simpa [map_inv] using wPerm_inv_conj_nonInvSet_mem_upperAll hn σ⁻¹ (by simpa using hu)

private def BruhatSet {n : ℕ} (hn : 3 ≤ n) : Set (UnstableSteinbergGroup n (ZMod 2)) :=
  { g | ∃ σ : Equiv.Perm (Fin n), ∃ u ∈ upperSubgroup (upperAll n),
    ∃ v ∈ upperSubgroup (upperAll n), g = u * wPerm hn σ * v }

private lemma one_mem_BruhatSet {n : ℕ} (hn : 3 ≤ n) :
    (1 : UnstableSteinbergGroup n (ZMod 2)) ∈ BruhatSet hn :=
  ⟨1, 1, (upperSubgroup (upperAll n)).one_mem, 1, (upperSubgroup (upperAll n)).one_mem, by simp⟩

private lemma mul_mem_BruhatSet_of_mem_upperAll {n : ℕ} (hn : 3 ≤ n)
    {u₀ g : UnstableSteinbergGroup n (ZMod 2)} (hu₀ : u₀ ∈ upperSubgroup (upperAll n))
    (hg : g ∈ BruhatSet hn) : u₀ * g ∈ BruhatSet hn := by
  obtain ⟨σ, u, hu, v, hv, rfl⟩ := hg
  refine ⟨σ, u₀ * u, (upperSubgroup (upperAll n)).mul_mem hu₀ hu, v, hv, by group⟩

private lemma wGen_adj_mul_mem_BruhatSet {n : ℕ} (hn : 3 ≤ n) {k k1 : Fin n}
    (hk : k1.val = k.val + 1) {g : UnstableSteinbergGroup n (ZMod 2)} (hg : g ∈ BruhatSet hn) :
    wGen (Fin.ne_of_lt (show k < k1 from Fin.lt_def.mpr (by omega))) * g ∈ BruhatSet hn := by
  have hlt : k < k1 := Fin.lt_def.mpr (by omega)
  let hij : k ≠ k1 := hlt.ne; let s : Equiv.Perm (Fin n) := Equiv.swap k k1
  obtain ⟨σ, u, hu, v, hv, rfl⟩ := hg
  obtain ⟨u₂, hu₂, u₁, hu₁, hu_eq⟩ := (upperSubgroup_eq_mul_inv_nonInv s hu).2
  have hinv_eq : invSet s = {(k, k1)} := by
    ext ⟨a, b⟩; simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq, Fin.lt_def, s, Equiv.swap_apply_def]
    split_ifs <;> simp_all <;> omega
  have hconj_u2 : wGen hij * u₂ * wGen hij ∈ upperSubgroup (upperAll n) := by
    have hconj := wPerm_conj_nonInvSet_mem_upperAll hn s hu₂
    rwa [wPerm_swap hn hij, wGen_inv hij] at hconj
  have hstep1 : wGen hij * (u * wPerm hn σ * v) =
      (wGen hij * u₂ * wGen hij) * (wGen hij * u₁ * wPerm hn σ * v) := by
    rw [← hu_eq]
    calc wGen hij * (u₂ * u₁ * wPerm hn σ * v)
        = wGen hij * u₂ * (wGen hij * wGen hij) * u₁ * wPerm hn σ * v := by
          rw [wGen_mul_self hij]; group
      _ = (wGen hij * u₂ * wGen hij) * (wGen hij * u₁ * wPerm hn σ * v) := by group
  change wGen hij * (u * wPerm hn σ * v) ∈ BruhatSet hn
  rw [hstep1]; refine mul_mem_BruhatSet_of_mem_upperAll hn hconj_u2 ?_
  have hu₁_cases : u₁ = 1 ∨ u₁ = xGen hij := by
    have hle : upperSubgroup {(k, k1)} ≤ Subgroup.closure {xGen hij} := by
      rw [upperSubgroup, Subgroup.closure_le]; rintro _ ⟨i, j, hij', hmem, rfl⟩
      obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hmem; exact Subgroup.subset_closure rfl
    exact mem_two_elem_subgroup_of_involution (xGen_mul_self hij) (hle (hinv_eq ▸ hu₁))
  have hconj_perm (ρ : Equiv.Perm (Fin n)) :
      xGen hij * wPerm hn ρ = wPerm hn ρ * xGen (ρ.symm.injective.ne hij) := by
    calc xGen hij * wPerm hn ρ = wPerm hn ρ * ((wPerm hn ρ)⁻¹ * xGen hij * wPerm hn ρ) := by group
      _ = wPerm hn ρ * xGen (ρ.symm.injective.ne hij) := by
          rw [wPerm_inv_mul_xGen_mul_wPerm hn ρ hij]
  rcases hu₁_cases with rfl | rfl
  · refine ⟨s * σ, 1, (upperSubgroup (upperAll n)).one_mem, v, hv, ?_⟩
    rw [map_mul, wPerm_swap hn hij]; group
  · by_cases hord : σ.symm k < σ.symm k1
    · refine ⟨s * σ, 1, (upperSubgroup (upperAll n)).one_mem,
        xGen (σ.symm.injective.ne hij) * v, (upperSubgroup (upperAll n)).mul_mem
          (xGen_mem_upperSubgroup hord (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord⟩)) hv, ?_⟩
      calc wGen hij * xGen hij * wPerm hn σ * v = wGen hij * (xGen hij * wPerm hn σ) * v := by group
        _ = wGen hij * (wPerm hn σ * xGen (σ.symm.injective.ne hij)) * v := by rw [hconj_perm σ]
        _ = 1 * wPerm hn (s * σ) * (xGen (σ.symm.injective.ne hij) * v) := by
            rw [map_mul, wPerm_swap hn hij]; group
    · have hord' : σ.symm k1 < σ.symm k :=
        lt_of_le_of_ne (le_of_not_gt hord) (σ.symm.injective.ne hij).symm
      let τ : Equiv.Perm (Fin n) := s * σ
      have hτ_k : τ.symm k < τ.symm k1 := by
        change (s * σ)⁻¹ k < (s * σ)⁻¹ k1
        rw [mul_inv_rev, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
        simpa [s, Equiv.Perm.mul_apply, Equiv.swap_inv] using hord'
      have hσ_eq : wPerm hn σ = wGen hij * wPerm hn τ := by
        calc wPerm hn σ = wPerm hn (s * τ) := by simp [τ, s]
          _ = wGen hij * wPerm hn τ := by rw [map_mul, wPerm_swap hn hij]
      have hbraid : wGen hij * xGen hij * wGen hij = xGen hij * wGen hij * xGen hij := by
        calc wGen hij * xGen hij * wGen hij = xGen hij.symm := wGen_conj_xGen_self hn hij
          _ = (xGen hij * xGen hij) * xGen hij.symm * (xGen hij * xGen hij) := by
              rw [xGen_mul_self hij, one_mul, mul_one]
          _ = xGen hij * wGen hij * xGen hij := by simp only [wGen, mul_assoc]
      refine ⟨σ, xGen hij, xGen_mem_upperSubgroup hlt
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩),
        xGen (τ.symm.injective.ne hij) * v, (upperSubgroup (upperAll n)).mul_mem
          (xGen_mem_upperSubgroup hτ_k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_k⟩)) hv, ?_⟩
      calc wGen hij * xGen hij * wPerm hn σ * v
          = (wGen hij * xGen hij * wGen hij) * wPerm hn τ * v := by rw [hσ_eq]; group
        _ = xGen hij * wGen hij * (xGen hij * wPerm hn τ) * v := by rw [hbraid]; group
        _ = xGen hij * (wGen hij * wPerm hn τ) * xGen (τ.symm.injective.ne hij) * v := by
            rw [hconj_perm τ]; group
        _ = xGen hij * wPerm hn σ * (xGen (τ.symm.injective.ne hij) * v) := by rw [hσ_eq]; group

private lemma BruhatSet_eq_univ {n : ℕ} (hn : 3 ≤ n) : BruhatSet hn = Set.univ := by
  let Stab : Subgroup (UnstableSteinbergGroup n (ZMod 2)) :=
    { carrier := { g | ∀ b ∈ BruhatSet hn, g * b ∈ BruhatSet hn ∧ g⁻¹ * b ∈ BruhatSet hn }
      one_mem' := fun b hb ↦ by simpa using hb
      mul_mem' := fun ha hb c hc ↦ ⟨by rw [mul_assoc]; exact (ha _ (hb c hc).1).1,
        by rw [mul_inv_rev, mul_assoc]; exact (hb _ (ha c hc).2).2⟩
      inv_mem' := fun ha c hc ↦ by simpa using (ha c hc).symm }
  have hx_stab {i j : Fin n} (hlt : i < j) : xGen hlt.ne ∈ Stab := fun b hb ↦ by
    have hmem : (i, j) ∈ upperAll n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rw [xGen_inv hlt.ne]; exact ⟨mul_mem_BruhatSet_of_mem_upperAll hn
      (xGen_mem_upperSubgroup hlt hmem) hb, mul_mem_BruhatSet_of_mem_upperAll hn
      (xGen_mem_upperSubgroup hlt hmem) hb⟩
  have hw_adj_stab {k k1 : Fin n} (hk : k1.val = k.val + 1) :
      wGen (Fin.ne_of_lt (show k < k1 from Fin.lt_def.mpr (by omega))) ∈ Stab := fun b hb ↦ by
    have hlt : k < k1 := Fin.lt_def.mpr (by omega); rw [wGen_inv hlt.ne]
    exact ⟨wGen_adj_mul_mem_BruhatSet hn hk hb, wGen_adj_mul_mem_BruhatSet hn hk hb⟩
  have hw_lt_stab : ∀ d : ℕ, ∀ {a b : Fin n} (hab : a < b),
      b.val - a.val ≤ d → wGen hab.ne ∈ Stab := by
    intro d; induction d with
    | zero => intro a b hab _; exact absurd (Fin.lt_def.mp hab) (by omega)
    | succ d ih =>
      intro a b hab _; by_cases h1 : b.val = a.val + 1
      · exact hw_adj_stab h1
      · have hlt_ab : a.val + 1 < b.val := by have := Fin.lt_def.mp hab; omega
        let c : Fin n := ⟨a.val + 1, lt_trans hlt_ab b.isLt⟩
        have hac : a < c := Fin.lt_def.mpr (by simp [c]); have hcb : c < b := Fin.lt_def.mpr hlt_ab
        have hcongr := wGen_congr (Equiv.swap_apply_right a c)
          (Equiv.swap_apply_of_ne_of_ne hab.ne' hcb.ne')
          ((Equiv.swap a c).injective.ne hcb.ne) hab.ne
        rw [← hcongr, ← wGen_conj_wGen hn hac.ne hcb.ne]
        exact Stab.mul_mem (Stab.mul_mem (hw_adj_stab (by simp [c]))
          (ih hcb (by simp [c]; omega))) (hw_adj_stab (by simp [c]))
  have hw_stab {i j : Fin n} (hij : i ≠ j) : wGen hij ∈ Stab :=
    (lt_or_gt_of_ne hij).elim (fun h ↦ hw_lt_stab n h (by omega))
      (fun h ↦ by rw [wGen_symm hn hij]; exact hw_lt_stab n h (by omega))
  have hx_all_stab {i j : Fin n} (hij : i ≠ j) : xGen hij ∈ Stab := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hx_stab hlt
    · rw [← wGen_conj_xGen_self hn hij.symm]
      exact Stab.mul_mem (Stab.mul_mem (hw_stab hij.symm) (hx_stab hgt)) (hw_stab hij.symm)
  have htop : Stab = ⊤ := by
    rw [eq_top_iff, ← IndexedSteinbergGroup.closure_range_gen, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, r, rfl⟩
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hr with rfl | rfl
    · rw [IndexedSteinbergGroup.gen_zero]; exact Stab.one_mem
    · exact hx_all_stab hij
  ext g; simp only [Set.mem_univ, iff_true]
  have hmem := ((htop ▸ Subgroup.mem_top g) 1 (one_mem_BruhatSet hn)).1; rwa [mul_one] at hmem

private lemma card_invSet_decomposeFin' {m : ℕ} (i : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 1))) :
    (invSet (Equiv.Perm.decomposeFin'Symm i σ)).card = i.val + (invSet σ).card := by
  let τ := Equiv.Perm.decomposeFin'Symm i σ
  let f1 : Fin (m + 1) → Fin (m + 2) × Fin (m + 2) := fun x ↦ (0, x.succ)
  let f2 : Fin (m + 1) × Fin (m + 1) → Fin (m + 2) × Fin (m + 2) := fun p ↦ (p.1.succ, p.2.succ)
  let A : Finset (Fin (m + 1)) := Finset.univ.filter fun x ↦ τ x.succ < τ 0
  have hA_eq : A = Finset.univ.filter fun x ↦ (σ x).val < i.val := by
    ext x; dsimp only [A]; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, τ, Equiv.Perm.decomposeFin'Symm_zero,
      Equiv.Perm.decomposeFin'Symm_succ]
    refine ⟨fun h ↦ ?_, fun h ↦ by
      have hlt : (σ x).castSucc < i := Fin.lt_def.mpr h
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact Fin.lt_def.mpr h⟩
    by_cases hlt : (σ x).castSucc < i
    · exact Fin.lt_def.mp hlt
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)] at h
      have h1 : (σ x).val + 1 < i.val := Fin.lt_def.mp h
      have h2 : i.val ≤ (σ x).val := Fin.le_def.mp (le_of_not_gt hlt); omega
  have hA_card : A.card = i.val := by
    rw [hA_eq]; refine (Finset.card_bij (fun x _ ↦ (σ x).val)
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ σ.injective (Fin.ext h)) fun k hk ↦ ?_).trans (Finset.card_range i.val)
    have hlt : k < m + 1 := lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.lt_succ_iff.mp i.isLt)
    exact ⟨σ.symm ⟨k, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using Finset.mem_range.mp hk⟩, by simp⟩
  have hf1 : Function.Injective f1 := fun _ _ h ↦ Fin.succ_injective _ (Prod.ext_iff.mp h).2
  have hf2 : Function.Injective f2 := fun _ _ h ↦ Prod.ext
    (Fin.succ_injective _ (Prod.ext_iff.mp h).1) (Fin.succ_injective _ (Prod.ext_iff.mp h).2)
  have hsplit : invSet τ = A.image f1 ∪ (invSet σ).image f2 := by
    ext ⟨a, b⟩; simp only [invSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, f1, f2, A]
    constructor
    · rintro ⟨hab, hba⟩; cases a using Fin.cases with
      | zero => obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hab.ne'; exact Or.inl ⟨b', hba, rfl⟩
      | succ a' =>
        have hb0 : b ≠ 0 := fun h ↦ by rw [h] at hab; exact absurd hab (Fin.not_lt_zero _)
        obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb0
        exact Or.inr ⟨(a', b'), ⟨Fin.succ_lt_succ_iff.mp hab, by
          simpa [τ, Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_lt_succAbove_iff] using hba⟩,
          rfl⟩
    · rintro (⟨x, hx, hEq⟩ | ⟨⟨a', b'⟩, ⟨ha'b', hsb'a'⟩, hEq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq; exact ⟨Fin.succ_pos x, hx⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
        exact ⟨Fin.succ_lt_succ_iff.mpr ha'b', by
          simpa [τ, Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_lt_succAbove_iff] using hsb'a'⟩
  have hdisj : Disjoint (A.image f1) ((invSet σ).image f2) := by
    rw [Finset.disjoint_left]; rintro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨q, _, hq⟩
    exact absurd (Prod.ext_iff.mp hq).1 (Fin.succ_ne_zero _)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1,
    Finset.card_image_of_injective _ hf2, hA_card]

private lemma sum_perm_two_pow_invSet : ∀ n : ℕ,
    ∑ σ : Equiv.Perm (Fin n), 2 ^ (invSet σ).card = ∏ i : Fin n, (2 ^ (i.val + 1) - 1)
  | 0 => by
    have hinv : invSet (1 : Equiv.Perm (Fin 0)) = ∅ := by ext ⟨a, _⟩; exact Fin.elim0 a
    simp [hinv]
  | 1 => by
    have huniq : Unique (Equiv.Perm (Fin 1)) := inferInstance
    have hinv (σ : Equiv.Perm (Fin 1)) : invSet σ = ∅ :=
      Finset.eq_empty_of_forall_notMem fun ⟨a, b⟩ h ↦ by
        fin_cases a; fin_cases b; exact lt_irrefl 0 (Finset.mem_filter.mp h).2.1
    rw [Fintype.sum_unique, hinv _]; simp
  | m + 2 => by
    have ih := sum_perm_two_pow_invSet (m + 1)
    have hsum : ∑ τ : Equiv.Perm (Fin (m + 2)), 2 ^ (invSet τ).card =
        ∑ p : Fin (m + 2) × Equiv.Perm (Fin (m + 1)),
          2 ^ (invSet (Equiv.Perm.decomposeFin'Symm p.1 p.2)).card := by
      refine Fintype.sum_equiv Equiv.Perm.decomposeFin' _ _ fun τ ↦ ?_
      rw [← Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'.symm_apply_apply]
    have hinner (x : Fin (m + 2)) :
        ∑ y : Equiv.Perm (Fin (m + 1)), 2 ^ (invSet (Equiv.Perm.decomposeFin'Symm x y)).card =
          2 ^ x.val * ∏ i : Fin (m + 1), (2 ^ (i.val + 1) - 1) := by
      have h1 : ∀ y : Equiv.Perm (Fin (m + 1)),
          2 ^ (invSet (Equiv.Perm.decomposeFin'Symm x y)).card =
            2 ^ x.val * 2 ^ (invSet y).card :=
        fun y ↦ by rw [card_invSet_decomposeFin', pow_add]
      simp_rw [h1, ← Finset.mul_sum, ih]
    have hgeom : ∑ i : Fin (m + 2), 2 ^ i.val = 2 ^ (m + 2) - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hadd : ∑ k ∈ Finset.range (m + 2), 2 ^ k + 1 = 2 ^ (m + 2) := by
        clear ih hsum hinner; induction m + 2 with
        | zero => simp
        | succ k ihk => rw [Finset.sum_range_succ, add_right_comm, ihk, pow_succ']; omega
      omega
    have hrhs : ∏ i : Fin (m + 2), (2 ^ (i.val + 1) - 1) =
        (∏ i : Fin (m + 1), (2 ^ (i.val + 1) - 1)) * (2 ^ (m + 2) - 1) := by
      rw [Fin.prod_univ_castSucc]; simp
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [hinner]
    rw [← Finset.sum_mul, hgeom, hrhs, mul_comm]

private lemma card_upperAll_eq (n : ℕ) : (upperAll n).card = ∑ i : Fin n, i.val := by
  let fiber : Fin n → Finset (Fin n × Fin n) :=
    fun j ↦ (Finset.univ.filter fun i : Fin n ↦ i < j).image fun i ↦ (i, j)
  have hpart : upperAll n = (Finset.univ : Finset (Fin n)).biUnion fiber := by
    ext ⟨a, b⟩; simp [upperAll, fiber]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) fiber := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨i₂, _, hEq⟩; exact hne (Prod.ext_iff.mp hEq).2.symm
  rw [hpart, Finset.card_biUnion hdisj]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
    ← Finset.card_range j.val]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hk)⟩, rfl⟩

/-- For `3 ≤ n`, the canonical homomorphism `toSLModTwo n : St_n(𝔽₂) →* SL_n(𝔽₂)` is
injective. -/
theorem toSLModTwo_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (toSLModTwo n) := by
  let P := Σ σ : Equiv.Perm (Fin n), upperSubgroup (invSet σ⁻¹) × upperSubgroup (upperAll n)
  let bruhatMap : P → UnstableSteinbergGroup n (ZMod 2) :=
    fun ⟨σ, u1, v⟩ ↦ u1.val * wPerm hn σ * v.val
  have hsurj : Function.Surjective bruhatMap := by
    intro g; obtain ⟨σ, u, hu, v, hv, rfl⟩ := BruhatSet_eq_univ hn ▸ Set.mem_univ g
    obtain ⟨u1, hu1, u2, hu2, hu_eq⟩ := (upperSubgroup_eq_mul_inv_nonInv σ⁻¹ hu).1
    have hv' := wPerm_inv_conj_nonInvSet_mem_upperAll hn σ hu2
    refine ⟨⟨σ, ⟨u1, hu1⟩, ⟨((wPerm hn σ)⁻¹ * u2 * wPerm hn σ) * v,
      (upperSubgroup (upperAll n)).mul_mem hv' hv⟩⟩, ?_⟩
    simp only [bruhatMap, ← hu_eq]; group
  have : ∀ σ : Equiv.Perm (Fin n), Finite (upperSubgroup (invSet σ⁻¹)) :=
    fun σ ↦ (finite_and_card_le_upperSubgroup (isTransUpper_invSet σ⁻¹)).1
  have := (finite_and_card_le_upperSubgroup (isTransUpper_upperAll n)).1
  have : Finite (UnstableSteinbergGroup n (ZMod 2)) := Finite.of_surjective bruhatMap hsurj
  have hcard_le := Nat.card_le_card_of_surjective bruhatMap hsurj
  have hcard_P : Nat.card P = ∏ i : Fin n, (2 ^ n - 2 ^ i.val) := by
    rw [Nat.card_sigma]; simp_rw [Nat.card_prod, card_upperSubgroup_eq (isTransUpper_invSet _),
      card_upperSubgroup_eq (isTransUpper_upperAll n), ← Finset.sum_mul]
    have hsum_inv : ∑ σ : Equiv.Perm (Fin n), 2 ^ (invSet σ⁻¹).card =
        ∑ σ : Equiv.Perm (Fin n), 2 ^ (invSet σ).card :=
      Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun _ ↦ rfl
    rw [hsum_inv, sum_perm_two_pow_invSet, card_upperAll_eq, ← Finset.prod_pow_eq_pow_sum]
    have hrev : ∏ i : Fin n, (2 ^ (i.val + 1) - 1) = ∏ i : Fin n, (2 ^ (n - i.val) - 1) := by
      refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]; have hi := i.isLt; congr 2; omega
    rw [hrev, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := i.isLt; rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hi.le]
  have hle_sl : Nat.card (UnstableSteinbergGroup n (ZMod 2)) ≤
      Nat.card (Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) := by
    rw [Matrix.SpecialLinearGroup.card_modTwo]; exact hcard_le.trans_eq hcard_P
  exact ((Nat.bijective_iff_surjective_and_card (toSLModTwo n)).mpr ⟨toSLModTwo_surjective n,
    le_antisymm hle_sl (Nat.card_le_card_of_surjective _ (toSLModTwo_surjective n))⟩).1

/-- For `3 ≤ n`, the canonical surjection `toSLModTwo n` is a group isomorphism
`UnstableSteinbergGroup n (ZMod 2) ≃* Matrix.SpecialLinearGroup (Fin n) (ZMod 2)`. -/
def toSLModTwoEquiv {n : ℕ} (hn : 3 ≤ n) :
    UnstableSteinbergGroup n (ZMod 2) ≃* Matrix.SpecialLinearGroup (Fin n) (ZMod 2) :=
  MulEquiv.ofBijective (toSLModTwo n) ⟨toSLModTwo_injective hn, toSLModTwo_surjective n⟩

/-- `toSLModTwoEquiv hn` agrees definitionally with `toSLModTwo n`. -/
@[simp]
theorem toSLModTwoEquiv_apply {n : ℕ} (hn : 3 ≤ n) (x : UnstableSteinbergGroup n (ZMod 2)) :
    toSLModTwoEquiv hn x = toSLModTwo n x := rfl

/-- For `3 ≤ n`, the unstable Steinberg group `St_n(𝔽₂)` is simple. -/
theorem isSimpleGroup_unstableSteinbergGroup_modTwo {n : ℕ} (hn : 3 ≤ n) :
    IsSimpleGroup (UnstableSteinbergGroup n (ZMod 2)) :=
  have := Matrix.SpecialLinearGroup.isSimpleGroup_modTwo hn; (toSLModTwoEquiv hn).isSimpleGroup

/-- For `3 ≤ n`, `|St_n(𝔽₂)| = ∏_{i < n} (2^n - 2^i)`. -/
theorem card_unstableSteinbergGroup_modTwo {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (UnstableSteinbergGroup n (ZMod 2)) = ∏ i : Fin n, (2 ^ n - 2 ^ i.val) := by
  rw [Nat.card_congr (toSLModTwoEquiv hn).toEquiv, Matrix.SpecialLinearGroup.card_modTwo]

/-- `|St_3(𝔽₂)| = 168`. -/
theorem card_unstableSteinbergGroup_modTwo_three :
    Nat.card (UnstableSteinbergGroup 3 (ZMod 2)) = 168 := by
  rw [card_unstableSteinbergGroup_modTwo (by omega)]; decide

/-- For every `n : ℕ` and distinct indices `i ≠ j`, the generator `gen hij 1` in `St_n(𝔽₂)` is
not the identity. -/
theorem gen_one_ne_one_modTwo {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (IndexedSteinbergGroup.gen hij (1 : ZMod 2) : UnstableSteinbergGroup n (ZMod 2)) ≠ 1 := by
  intro h; have hM := congrArg (toSLModTwo n) h; rw [toSLModTwo_gen, map_one] at hM
  simpa [Matrix.SpecialLinearGroup.transvection_coe, hij] using
    congrFun (congrFun (congrArg Subtype.val hM) i) j

/-- At `n = 2`, the canonical homomorphism `toSLModTwo 2 : St_2(𝔽₂) →* SL_2(𝔽₂)` fails to be
injective, witnessing that the rank hypothesis `3 ≤ n` in `toSLModTwoEquiv` is sharp. -/
theorem not_injective_toSLModTwo_two : ¬ Function.Injective (toSLModTwo 2) := by
  intro hinj
  let h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  let h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  let w : UnstableSteinbergGroup 2 (ZMod 2) :=
    (IndexedSteinbergGroup.gen h01 (1 : ZMod 2) * IndexedSteinbergGroup.gen h10 (1 : ZMod 2)) ^ 3
  have hw_sl : toSLModTwo 2 w = 1 := by
    simp only [w, map_pow, map_mul, toSLModTwo_gen]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hw_one : w = 1 := hinj (hw_sl.trans (map_one _).symm)
  let s0 : Equiv.Perm ℤ := Equiv.neg ℤ
  let s1 : Equiv.Perm ℤ := Equiv.subLeft (1 : ℤ)
  have hs0_sq : s0 * s0 = 1 := by ext k; simp [s0]
  have hs1_sq : s1 * s1 = 1 := by ext k; simp [s1]
  let φ : UnstableSteinbergGroup 2 (ZMod 2) →* Equiv.Perm ℤ :=
    liftModTwo (fun {i j} _ ↦ if i = 0 then s0 else s1)
      (fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp [hs0_sq, hs1_sq])
      (fun {i j k l} hij hkl hjk hil ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all [Commute.refl])
      (fun {i j k} hij hjk hik ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> contradiction)
  have hφ_w := congrArg (fun g : Equiv.Perm ℤ ↦ g 0) (congrArg φ hw_one)
  have hval : φ w 0 = -3 := by simp only [w, φ, map_pow, map_mul, liftModTwo_gen_one]; decide
  rw [hval, map_one] at hφ_w; simp only [Equiv.Perm.coe_one, id_eq] at hφ_w; omega

end PaperLib.Algebra.KTheory.UnstableSteinbergGroup
